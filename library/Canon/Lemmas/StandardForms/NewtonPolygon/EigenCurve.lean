/-
A curve of representations over a component of the zero set of an A-polynomial.
-/
import Canon.APolynomial
import Canon.CharacterVariety.IdealPoint
import Canon.Lemmas.AlgebraicSet.CurveLift
import Canon.Lemmas.AlgebraicSet.PlaneCurve
import Canon.Lemmas.AlgebraicSet.PurePart
import Canon.Lemmas.APolynomial.LineFactor
import Canon.Lemmas.CharacterVariety.Cyclic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# Curves of triangular representations over the components of `A = 0`

The representations in which `ℓ` and `μ` are upper triangular map to the plane by the upper left
entries.  The polynomials that vanish on the image are those that vanish on the eigenvalue set, so
an irreducible factor of an A-polynomial generates a minimal prime over their ideal and is the
contraction of a prime of the representations.  One that is maximal with this contraction is the
ideal of a curve, whose function field is finite over that of the component.

## Main results

* `StandardForms.NewtonPolygon.exists_irreducible_ker_aeval_eq`: the component through a zero
  with a transcendental coordinate.
* `StandardForms.NewtonPolygon.exists_curve_comap_eigenMap_eq`: the curve over a component.
-/

noncomputable section

open MvPolynomial

namespace StandardForms.NewtonPolygon

/-- A zero with a transcendental coordinate of a non-zero polynomial in two variables is a generic
zero of one of its irreducible factors. -/
theorem exists_irreducible_ker_aeval_eq {K : Type*} [Field K] [Algebra ℂ K]
    {f : MvPolynomial (Fin 2) ℂ} (hf : f ≠ 0) {x : Fin 2 → K} (hfx : aeval x f = 0)
    (htr : ∃ i, Transcendental ℂ (x i)) :
    ∃ g, Irreducible g ∧ g ∣ f ∧ RingHom.ker (aeval (R := ℂ) x) = Ideal.span {g} := by
  have hker : (RingHom.ker (aeval (R := ℂ) x)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨F, hF, w, hw⟩ := WfDvdMonoid.exists_factors f hf
  have hmem : F.prod ∈ RingHom.ker (aeval (R := ℂ) x) :=
    ((hker.mem_or_mem (show F.prod * w ∈ RingHom.ker (aeval (R := ℂ) x) by
      rw [hw]; exact hfx)).resolve_right fun h0 =>
        hker.ne_top (Ideal.eq_top_of_isUnit_mem _ h0 w.isUnit))
  obtain ⟨g, hgF, hg0⟩ := (hker.multiset_prod_mem_iff_exists_mem F).1 hmem
  have hg := hF g hgF
  refine ⟨g, hg, (Multiset.dvd_prod hgF).trans ⟨_, hw.symm⟩, ?_⟩
  have hle : Ideal.span {g} ≤ RingHom.ker (aeval (R := ℂ) x) :=
    (Ideal.span_singleton_le_iff_mem _).2 hg0
  refine (hle.antisymm' ?_)
  by_contra hne
  have : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg.ne_zero).2 hg.prime
  have : Ring.KrullDimLE 1 (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {g}) :=
    Ring.krullDimLE_iff.2 (by
      simp [ringKrullDim_quotient_span_singleton_of_prime hg.prime])
  have hmax : (RingHom.ker (aeval (R := ℂ) x)).IsMaximal :=
    Ideal.isMaximal_of_lt_of_krullDimLE_one_quotient (Ideal.span {g})
      (lt_of_le_not_ge hle hne)
  obtain ⟨c, hc⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1 hmax
  obtain ⟨i, hi⟩ := htr
  refine hi ?_
  have hmemi : X i - C (c i) ∈ RingHom.ker (aeval (R := ℂ) x) := by
    rw [hc, mem_vanishingIdeal_singleton_iff]; simp
  rw [RingHom.mem_ker, map_sub, aeval_X, aeval_C, sub_eq_zero] at hmemi
  rw [hmemi]
  exact isAlgebraic_algebraMap _

variable {G : Type*} [Group G]

/-- An irreducible complex factor of an A-polynomial generates a minimal prime over the polynomials
that vanish on the eigenvalue set. -/
theorem span_mem_minimalPrimes {ℓ μ : G} {A : MvPolynomial (Fin 2) ℤ}
    (hA : IsAPolynomial G ℓ μ A) {g : MvPolynomial (Fin 2) ℂ} (hg : Irreducible g)
    (hgA : g ∣ map (Int.castRingHom ℂ) A) :
    Ideal.span {g} ∈
      (vanishingIdeal ℂ (APolynomial.eigenvalueSet G ℓ μ)).minimalPrimes := by
  have hgp : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg.ne_zero).2 hg.prime
  have hsub : zeroLocus ℂ (Ideal.span {g}) ⊆
      purePart ℂ 1 (APolynomial.eigenvalueSet G ℓ μ) := by
    intro y hy
    have : y ∈ zeroLocus ℂ (Ideal.span {map (Int.castRingHom ℂ) A}) := by
      refine zeroLocus_anti_mono ?_ hy
      exact (Ideal.span_singleton_le_span_singleton).2 hgA
    rw [hA.2.2] at this
    rwa [APolynomial.deformationVariety, purePart_zeroLocus_vanishingIdeal] at this
  obtain ⟨y, hy⟩ := zeroLocus_nonempty_of_ne_top (K := ℂ) hgp.ne_top
  obtain ⟨P, hP, hd, -⟩ := mem_purePart.1 (hsub hy)
  have hle : vanishingIdeal ℂ (APolynomial.eigenvalueSet G ℓ μ) ≤ Ideal.span {g} := by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (Ideal.span {g})]
    intro p hp z hz
    obtain ⟨Q, hQ, -, hzQ⟩ := mem_purePart.1 (hsub hz)
    exact hzQ p (hQ.1.2 hp)
  refine ⟨⟨hgp, hle⟩, fun Q hQ hQle => ?_⟩
  have hQ0 : Q ≠ ⊥ := fun h0 => by
    have hV : vanishingIdeal ℂ (APolynomial.eigenvalueSet G ℓ μ) = ⊥ :=
      eq_bot_iff.2 (h0 ▸ hQ.2)
    rw [hV, Ideal.minimalPrimes_eq_subsingleton_self] at hP
    rw [Set.mem_singleton_iff.1 hP, ringKrullDim_fin_two_quotient_bot] at hd
    exact absurd hd (by norm_num)
  obtain ⟨r, hrQ, hr⟩ := hQ.1.exists_mem_prime_of_ne_bot hQ0
  exact (Ideal.span_singleton_le_iff_mem _).2 (Q.mem_of_dvd
    ((hg.associated_of_dvd hr.irreducible (Ideal.mem_span_singleton.1 (hQle hrQ))).symm.dvd) hrQ)

/-- The upper left entries of `ℓ` and `μ` as a homomorphism from the polynomials of the plane to
the regular functions on the representations. -/
abbrev eigenMap (ℓ μ : G) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] CharacterVariety.coordinateRing G :=
  aeval ![(CharacterVariety.entryFunction ℓ 0 0 : CharacterVariety.coordinateRing G),
    CharacterVariety.entryFunction μ 0 0]

/-- The value of the eigenvalue map at a representation. -/
theorem eigenMap_apply (ℓ μ : G) (p : MvPolynomial (Fin 2) ℂ)
    (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (eigenMap ℓ μ p : (G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ =
      aeval ![(ρ ℓ).1 0 0, (ρ μ).1 0 0] p := by
  have key : ((Pi.evalAlgHom ℂ (fun _ => ℂ) ρ).comp (CharacterVariety.coordinateRing G).val).comp
      (eigenMap ℓ μ) = aeval ![(ρ ℓ).1 0 0, (ρ μ).1 0 0] :=
    MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> simp [CharacterVariety.entryFunction, Function.comp]
  exact DFunLike.congr_fun key p

/-- Over every irreducible factor `g` of an A-polynomial lies a curve of representations, at all of
whose points `ℓ` and `μ` are upper triangular, whose image under the upper left entries is dense
in the zero set of `g` and whose function field is finite over that of the zero set. -/
theorem exists_curve_comap_eigenMap_eq [Group.FG G] {ℓ μ : G} {A : MvPolynomial (Fin 2) ℤ}
    (hA : IsAPolynomial G ℓ μ A) {g : MvPolynomial (Fin 2) ℂ} (hg : Irreducible g)
    (hgA : g ∣ map (Int.castRingHom ℂ) A) [(Ideal.span {g}).IsPrime] :
    ∃ (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G))
      (h : Ideal.span {g} = (AlgebraicSet.vanishingIdeal (CharacterVariety.coordinateRing G)
        D.carrier).comap (eigenMap ℓ μ).toRingHom),
      (∀ ρ ∈ D.carrier, (ρ ℓ).1 1 0 = 0 ∧ (ρ μ).1 1 0 = 0) ∧
        (Ideal.ResidueField.map _ _ (eigenMap ℓ μ).toRingHom h).Finite := by
  let R := CharacterVariety.coordinateRing G
  set φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] R := eigenMap ℓ μ with hφ
  -- the triangular representations
  let Z : Set (G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
    {ρ | (ρ ℓ).1 1 0 = 0 ∧ (ρ μ).1 1 0 = 0}
  set J : Ideal R := AlgebraicSet.vanishingIdeal R Z with hJ
  have hJcomap : J.comap φ.toRingHom = vanishingIdeal ℂ (APolynomial.eigenvalueSet G ℓ μ) := by
    ext p
    constructor
    · rintro hp z ⟨ρ, h1, h2, h3, h4⟩
      have hz : z = ![(ρ ℓ).1 0 0, (ρ μ).1 0 0] := by
        funext i
        fin_cases i
        · exact h3.symm
        · exact h4.symm
      rw [hz, ← eigenMap_apply]
      exact hp ρ ⟨h1, h2⟩
    · rintro hp ρ ⟨h1, h2⟩
      exact (eigenMap_apply ℓ μ p ρ).trans (hp _ ⟨ρ, h1, h2, rfl, rfl⟩)
  obtain ⟨P, hP, hJP, hPc⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes φ.toRingHom
    (I := J) (Ideal.span {g}) (by rw [hJcomap]; exact span_mem_minimalPrimes hA hg hgA)
  -- a prime maximal over the component
  have hnoeth : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  obtain ⟨Q, ⟨hQ, hPQ, hQc⟩, hQmax⟩ := set_has_maximal_iff_noetherian.2 hnoeth
    {Q : Ideal R | Q.IsPrime ∧ P ≤ Q ∧ Q.comap φ.toRingHom = Ideal.span {g}}
    ⟨P, hP, le_rfl, hPc⟩
  have hQmax' : ∀ Q' : Ideal R, Q'.IsPrime → Q ≤ Q' → Q'.comap φ.toRingHom = Ideal.span {g} →
      Q' = Q := fun Q' hQ' hle hc =>
    (eq_of_le_of_not_lt hle (hQmax Q' ⟨hQ', hPQ.trans hle, hc⟩)).symm
  have hft : φ.toRingHom.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial (Fin 2) ℂ)) ?_
    have h1 : φ.toRingHom.comp (algebraMap ℂ (MvPolynomial (Fin 2) ℂ)) = algebraMap ℂ R :=
      φ.comp_algebraMap
    rw [h1]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have hfin := Ideal.ResidueField.finite_map_of_maximal φ.toRingHom hft (Ideal.span {g}) Q
    hQc.symm hQmax'
  have hdimg : ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {g}) = 1 := by
    simp [ringKrullDim_quotient_span_singleton_of_prime hg.prime]
  have : Ring.KrullDimLE 1 (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {g}) :=
    Ring.krullDimLE_iff.2 hdimg.le
  have : Ring.KrullDimLE 1 (R ⧸ Q) :=
    Ideal.krullDimLE_one_quotient_of_finite_residueField φ (Ideal.span {g}) Q hQc.symm hfin
  have hsurj := CharacterVariety.coordinateRing.exists_forall_eq_apply (G := G)
  have hQnot : ¬ Ideal.IsMaximal (Q : Ideal R) := fun hmax => by
    obtain ⟨ρ, hρ⟩ := AlgebraicSet.exists_vanishingIdeal_singleton_eq R hsurj Q
    have h1 : vanishingIdeal ℂ {![(ρ ℓ).1 0 0, (ρ μ).1 0 0]} = Ideal.span {g} := by
      rw [← hQc, ← hρ]
      ext p
      rw [Ideal.mem_comap, AlgebraicSet.mem_vanishingIdeal_singleton,
        mem_vanishingIdeal_singleton_iff]
      exact Iff.of_eq (congrArg (· = 0) (eigenMap_apply ℓ μ p ρ).symm)
    have hmax' : (Ideal.span {g}).IsMaximal := h1 ▸ inferInstance
    rw [ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 hmax')] at hdimg
    exact zero_ne_one hdimg
  obtain ⟨D, -, hD⟩ := AlgebraicSet.exists_curve_of_isPrime R hsurj
    CharacterVariety.coordinateRing.eq_of_forall_apply_eq Q hQnot
    fun Q' hQ' hlt => Ideal.isMaximal_of_lt_of_krullDimLE_one_quotient Q hlt
  subst hD
  have hmem : ∀ f ∈ J, ∀ ρ ∈ D.carrier, (f : (G →* _) → ℂ) ρ = 0 := fun f hf ρ hρ =>
    hPQ (hJP hf) ρ hρ
  exact ⟨D, hQc.symm, fun ρ hρ =>
    ⟨hmem (CharacterVariety.entryFunction ℓ 1 0) (fun _ h => h.1) ρ hρ,
      hmem (CharacterVariety.entryFunction μ 1 0) (fun _ h => h.2) ρ hρ⟩, hfin⟩

end StandardForms.NewtonPolygon
