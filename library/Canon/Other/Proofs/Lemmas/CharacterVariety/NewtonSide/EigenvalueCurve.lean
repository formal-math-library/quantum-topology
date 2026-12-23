import Canon.Other.Proofs.Lemmas.CharacterVariety.CurvePart
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.LiftExistence
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# Curves of representations over a point at infinity of the A-polynomial

A place of a component of the curve `A = 0` lifts to an ideal point of a curve of representations:
the representations with a marked common eigenvector of the meridian and longitude map onto a
dense part of each such component, so a curve in them maps dominantly to it, and the valuation
extends to its function field.
-/

noncomputable section

open Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety

universe u

/-- A matrix in `SL₂` with eigenvalue `a` has trace `a + a⁻¹`. -/
theorem trace_eq_add_inv_of_eigenvector {K : Type*} [Field K] (g : SL(2, K)) {v : Fin 2 → K}
    (hv : v ≠ 0) {a : K} (h : g.1.mulVec v = a • v) : a ≠ 0 ∧ g.1.trace = a + a⁻¹ := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.2
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  have key : a * a - g.1.trace * a + 1 = 0 := by
    by_contra hne
    have e0 : (a * a - g.1.trace * a + 1) * v 0 = 0 := by
      rw [Matrix.trace_fin_two]
      linear_combination (g.1 1 1 - a) * h0 - g.1 0 1 * h1 - v 0 * hdet
    have e1 : (a * a - g.1.trace * a + 1) * v 1 = 0 := by
      rw [Matrix.trace_fin_two]
      linear_combination (g.1 0 0 - a) * h1 - g.1 1 0 * h0 - v 1 * hdet
    exact hv (funext fun i => by
      fin_cases i
      · simpa [hne] using e0
      · simpa [hne] using e1)
  have ha : a ≠ 0 := fun ha => by simp [ha] at key
  exact ⟨ha, by field_simp; linear_combination -key⟩

/-- Powers of a group element act on an eigenvector by powers of the eigenvalue. -/
theorem zpow_mulVec_eigenvector {G : Type*} [Group G] {K : Type*} [Field K] (ρ : G →* SL(2, K))
    {v : Fin 2 → K} {g : G} {a : K} (ha : a ≠ 0) (h : (ρ g).1.mulVec v = a • v) (n : ℤ) :
    (ρ (g ^ n)).1.mulVec v = a ^ n • v := by
  have hinv : (ρ g⁻¹).1.mulVec v = a⁻¹ • v := by
    have h1 := congrArg (ρ g⁻¹).1.mulVec h
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel,
      map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    rw [eq_inv_smul_iff₀ ha]
    exact h1.symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, h,
      Matrix.mulVec_smul, ih, smul_smul, mul_comm, zpow_add_one₀ ha]
  | pred n ih =>
    rw [zpow_sub, zpow_one, map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      hinv, Matrix.mulVec_smul, ih, smul_smul, zpow_sub_one₀ ha, mul_comm]

/-! ### Two matrices with a marked eigenvector -/

section

variable {R : Type u} [CommRing R] (a b : Matrix (Fin 2) (Fin 2) R)

/-- The equations making `(l, m, v, c)`, the six variables in this order, two eigenvalues of `a`
and `b` with a common eigenvector `v` and a covector `c` with `c ⬝ v = 1`. -/
def eigenRelations : Set (MvPolynomial (Fin 6) R) :=
  {MvPolynomial.C (a 0 0) * MvPolynomial.X 2 + MvPolynomial.C (a 0 1) * MvPolynomial.X 3 -
      MvPolynomial.X 0 * MvPolynomial.X 2,
    MvPolynomial.C (a 1 0) * MvPolynomial.X 2 + MvPolynomial.C (a 1 1) * MvPolynomial.X 3 -
      MvPolynomial.X 0 * MvPolynomial.X 3,
    MvPolynomial.C (b 0 0) * MvPolynomial.X 2 + MvPolynomial.C (b 0 1) * MvPolynomial.X 3 -
      MvPolynomial.X 1 * MvPolynomial.X 2,
    MvPolynomial.C (b 1 0) * MvPolynomial.X 2 + MvPolynomial.C (b 1 1) * MvPolynomial.X 3 -
      MvPolynomial.X 1 * MvPolynomial.X 3,
    MvPolynomial.X 4 * MvPolynomial.X 2 + MvPolynomial.X 5 * MvPolynomial.X 3 - 1}

/-- The algebra of a marked common eigenvector of two matrices. It is not an abbreviation, so
that its instances are found for coefficient rings which are themselves quotients. -/
def eigenRing : Type u :=
  MvPolynomial (Fin 6) R ⧸ Ideal.span (eigenRelations a b)

instance : CommRing (eigenRing a b) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 6) R ⧸ Ideal.span (eigenRelations a b)))

instance {S : Type*} [CommSemiring S] [Algebra S R] : Algebra S (eigenRing a b) :=
  inferInstanceAs (Algebra S (MvPolynomial (Fin 6) R ⧸ Ideal.span (eigenRelations a b)))

instance [Algebra ℂ R] : IsScalarTower ℂ R (eigenRing a b) :=
  inferInstanceAs (IsScalarTower ℂ R (MvPolynomial (Fin 6) R ⧸ Ideal.span (eigenRelations a b)))

instance : Algebra.FiniteType R (eigenRing a b) :=
  inferInstanceAs
    (Algebra.FiniteType R (MvPolynomial (Fin 6) R ⧸ Ideal.span (eigenRelations a b)))

/-- The six coordinates. -/
def eigenCoord (i : Fin 6) : eigenRing a b :=
  Ideal.Quotient.mk (Ideal.span (eigenRelations a b)) (MvPolynomial.X i)

/-- The pair of eigenvalues as a map to the plane, the first matrix's the outer variable. -/
def eigenMap [Algebra ℂ R] : ℂ[X][X] →ₐ[ℂ] eigenRing a b :=
  aevalAeval (eigenCoord a b 1) (eigenCoord a b 0)

variable {a b}

/-- A field-valued point of the algebra has a common eigenvector. -/
theorem eigenvector_of_hom {K : Type*} [Field K] (χ : eigenRing a b →+* K) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧
      (a.map fun z => χ (algebraMap R (eigenRing a b) z)).mulVec v = χ (eigenCoord a b 0) • v ∧
      (b.map fun z => χ (algebraMap R (eigenRing a b) z)).mulVec v = χ (eigenCoord a b 1) • v := by
  let π : MvPolynomial (Fin 6) R →+* K :=
    χ.comp (Ideal.Quotient.mk (Ideal.span (eigenRelations a b)))
  have hX : ∀ i, π (MvPolynomial.X i) = χ (eigenCoord a b i) := fun _ => rfl
  have hC : ∀ z, π (MvPolynomial.C z) = χ (algebraMap R (eigenRing a b) z) := fun _ => rfl
  have hrel : ∀ z ∈ eigenRelations a b, π z = 0 := fun z hz =>
    (congrArg χ (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hz))).trans (map_zero χ)
  refine ⟨![χ (eigenCoord a b 2), χ (eigenCoord a b 3)], fun h => ?_, ?_, ?_⟩
  · have := hrel _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    simp [hX, h0, h1] at this
  · ext i
    fin_cases i
    · have := hrel _ (Or.inl rfl)
      simp [hX, hC, sub_eq_zero] at this
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have := hrel _ (Or.inr (Or.inl rfl))
      simp [hX, hC, sub_eq_zero] at this
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  · ext i
    fin_cases i
    · have := hrel _ (Or.inr (Or.inr (Or.inl rfl)))
      simp [hX, hC, sub_eq_zero] at this
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have := hrel _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      simp [hX, hC, sub_eq_zero] at this
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this

/-- A point of the coefficient algebra with a common eigenvector is a point of the algebra. -/
theorem exists_algHom_eigenMap [Algebra ℂ R] (e : R →ₐ[ℂ] ℂ) {v : Fin 2 → ℂ} (hv : v ≠ 0)
    {l m : ℂ} (hl : (a.map e).mulVec v = l • v) (hm : (b.map e).mulVec v = m • v) :
    ∃ χ : eigenRing a b →ₐ[ℂ] ℂ, ∀ f, χ (eigenMap a b f) = f.evalEval m l := by
  obtain ⟨c, hc⟩ : ∃ c : Fin 2 → ℂ, c 0 * v 0 + c 1 * v 1 = 1 := by
    rcases eq_or_ne (v 0) 0 with h0 | h0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
      exact ⟨![0, (v 1)⁻¹], by simp [h1]⟩
    · exact ⟨![(v 0)⁻¹, 0], by simp [h0]⟩
  let val : Fin 6 → ℂ := ![l, m, v 0, v 1, c 0, c 1]
  let χ₀ : MvPolynomial (Fin 6) R →ₐ[ℂ] ℂ := MvPolynomial.aevalTower e val
  have hl0 := congrFun hl 0
  have hl1 := congrFun hl 1
  have hm0 := congrFun hm 0
  have hm1 := congrFun hm 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Matrix.map_apply] at hl0 hl1 hm0 hm1
  have hker : ∀ z ∈ Ideal.span (eigenRelations a b), χ₀ z = 0 := fun z hz => by
    refine RingHom.mem_ker.1 ((Ideal.span_le.2 ?_ :
      Ideal.span (eigenRelations a b) ≤ RingHom.ker χ₀) hz)
    rintro z (rfl | rfl | rfl | rfl | rfl) <;> simp [χ₀, val, hl0, hl1, hm0, hm1, hc]
  let χ : eigenRing a b →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ _ χ₀ hker
  have key : χ.comp (eigenMap a b) = aevalAeval m l := by
    have hX : ∀ i, χ (eigenCoord a b i) = val i := fun i => MvPolynomial.aevalTower_X e val i
    refine Polynomial.algHom_ext' (Polynomial.algHom_ext ?_) ?_ <;> simp [eigenMap, hX, val]
  exact ⟨χ, fun f => (DFunLike.congr_fun key f).trans (congrFun (coe_aevalAeval_eq_evalEval m l) f)⟩

end

/-! ### Representations over the zero set of the A-polynomial -/

variable {G : Type u} [Group G] {μ lam : G}

variable [Group.FG G] {A : ℂ[X][X]}

/-- Every component of the zero set of the A-polynomial is hit by a prime of the algebra. -/
theorem exists_prime_comap_eigenMap (hA : IsAPolynomialOf μ lam A) {f : ℂ[X][X]}
    (hf : Irreducible f) (hfA : f ∣ A) :
    ∃ P : Ideal (eigenRing (universalMatrix G lam) (universalMatrix G μ)), P.IsPrime ∧
        P.comap (eigenMap (universalMatrix G lam) (universalMatrix G μ)) = Ideal.span {f} := by
  have : Algebra.FiniteType ℂ (representationRing G) := finiteType_representationRing_of_fg
  have : Algebra.FiniteType ℂ (eigenRing (universalMatrix G lam) (universalMatrix G μ)) :=
    Algebra.FiniteType.trans (S := representationRing G) ‹_› inferInstance
  have : IsJacobsonRing (eigenRing (universalMatrix G lam) (universalMatrix G μ)) :=
      isJacobsonRing_of_finiteType (A := ℂ)
  set J := (⊥ : Ideal (eigenRing (universalMatrix G lam) (universalMatrix G μ))).comap (eigenMap
      (universalMatrix G lam) (universalMatrix G μ)) with hJ
  have hJle : J ≤ Ideal.span {f} := fun z hz => by
    have hax := hA.not_dvd_axes_of_dvd hf hfA
    refine Ideal.mem_span_singleton.2 (PlaneCurve.dvd_of_torus_zeros_subset hf hax
      fun m l hm hl hml => ?_)
    refine (hA.2.2.2.1 f hf hax).1 hfA (show (l, m) ∈ torusZeroLocus f from ⟨hl, hm, hml⟩) z
      fun x hx => ?_
    obtain ⟨ρ, v, hv, hl, hm⟩ := hx
    obtain ⟨χ, hχ⟩ := exists_algHom_eigenMap (a := universalMatrix G lam) (b := universalMatrix G μ)
      (evalRepresentation ρ) hv (l := x.1) (m := x.2) (by
          convert hl using 2; ext i j; exact evalRepresentation_universalMatrix ρ lam i j)
      (by convert hm using 2; ext i j; exact evalRepresentation_universalMatrix ρ μ i j)
    rw [← hχ, (show eigenMap (universalMatrix G lam) (universalMatrix G μ) z = 0 from hz), map_zero]
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.planeVanishingIdeal_ne_bot
  have hnil : IsNilpotent (eigenMap (universalMatrix G lam) (universalMatrix G μ) g) := by
    rw [← mem_nilradical, nilradical, Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
    rintro N ⟨-, hN⟩
    obtain ⟨χ, hχN⟩ := exists_algHom_le_ker (k := ℂ) hN.ne_top
    have hker : RingHom.ker χ = N := (hN.eq_of_le (RingHom.ker_ne_top χ) hχN).symm
    rw [← hker, RingHom.mem_ker]
    set x : ℂ × ℂ := (χ (eigenCoord _ _ 0),
      χ (eigenCoord _ _ 1)) with hx
    obtain ⟨v, hv, hl, hm⟩ := eigenvector_of_hom χ.toRingHom
    have hxE : x ∈ eigenvalueSet μ lam :=
      ⟨(Matrix.SpecialLinearGroup.map ((χ.toRingHom).comp (algebraMap (representationRing G)
        (eigenRing (universalMatrix G lam) (universalMatrix G μ))))).comp (universalRepresentation
            G), v, hv, hl, hm⟩
    have key : χ.comp (eigenMap (universalMatrix G lam) (universalMatrix G μ)) =
        aevalAeval x.2 x.1 := by
      refine Polynomial.algHom_ext' (Polynomial.algHom_ext ?_) ?_ <;> simp [eigenMap, x]
    calc χ (eigenMap (universalMatrix G lam) (universalMatrix G μ) g) = aevalAeval x.2 x.1 g :=
        DFunLike.congr_fun key g
      _ = g.evalEval x.2 x.1 := congrFun (coe_aevalAeval_eq_evalEval x.2 x.1) g
      _ = 0 := hg x hxE
  obtain ⟨n, hn⟩ := hnil
  have hfp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf.prime
  have hmin : Ideal.span {f} ∈ J.minimalPrimes := by
    refine ⟨⟨hfp, hJle⟩, fun Q hQ hle => ?_⟩
    have hQp : Q.IsPrime := hQ.1
    have hQ0 : Q ≠ ⊥ := fun h => pow_ne_zero n hg0 (by
      have : g ^ n ∈ Q := hQ.2 (by rw [hJ, Ideal.mem_comap, map_pow, hn]; exact zero_mem _)
      rwa [h, Ideal.mem_bot] at this)
    obtain ⟨r, hrQ, hr⟩ := hQp.exists_mem_prime_of_ne_bot hQ0
    exact (Ideal.span_singleton_le_iff_mem _).2 (Q.mem_of_dvd ((hf.associated_of_dvd hr.irreducible
      (Ideal.mem_span_singleton.1 (hle hrQ))).symm.dvd) hrQ)
  obtain ⟨P, hP, -, hPc⟩ :=
    Ideal.exists_comap_eq_of_mem_minimalPrimes (eigenMap (universalMatrix G lam) (universalMatrix G
        μ)).toRingHom _ hmin
  exact ⟨P, hP, hPc⟩

/-- A place at which the eigenvalues of the meridian and longitude on a zero of the A-polynomial
have a unit combination `l ^ q * m ^ p`, but are not both units, gives an ideal point of a curve of
representations where the trace of `μ ^ p * lam ^ q` is regular and one of the two has a pole. -/
theorem exists_idealPoint_of_place (hA : IsAPolynomialOf μ lam A) {K : Type*} [Field K]
    [Algebra ℂ K] (O : ValuationSubring K) {l m : K} (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ O)
    (hl : l ≠ 0) (hm : m ≠ 0) (hAK : aevalAeval m l A = 0) {p q : ℤ}
    (hunit : O.valuation (l ^ q * m ^ p) = 1)
    (hnon : O.valuation l ≠ 1 ∨ O.valuation m ≠ 1) :
    ∃ (Q : Ideal (representationRing G)) (_ : Q.IsPrime) (y : ValuationSubring Q.ResidueField),
      IsIdealPoint Q y ∧
        (tautologicalRepresentation Q (μ ^ p * lam ^ q)).1.trace ∈ y ∧
        ((tautologicalRepresentation Q lam).1.trace ∉ y ∨
          (tautologicalRepresentation Q μ).1.trace ∉ y) := by
  classical
  have : Algebra.FiniteType ℂ (representationRing G) := finiteType_representationRing_of_fg
  have : Algebra.FiniteType ℂ (eigenRing (universalMatrix G lam) (universalMatrix G μ)) :=
    Algebra.FiniteType.trans (S := representationRing G) ‹_› inferInstance
  set ψ : ℂ[X][X] →ₐ[ℂ] K := aevalAeval m l with hψdef
  have hψp : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  -- the component through the point
  obtain ⟨f, hf, hfA, hfψ⟩ : ∃ f, Irreducible f ∧ f ∣ A ∧ ψ f = 0 := by
    obtain ⟨F, hF, w, hw⟩ := WfDvdMonoid.exists_factors A hA.1.ne_zero
    have hmem : F.prod ∈ RingHom.ker ψ :=
      ((Ideal.IsPrime.mem_or_mem hψp (show F.prod * w ∈ RingHom.ker ψ by
        rw [hw]; exact hAK)).resolve_right fun h =>
          hψp.ne_top (Ideal.eq_top_of_isUnit_mem _ h w.isUnit))
    obtain ⟨f, hfF, hf0⟩ := hψp.multiset_prod_mem_iff_exists_mem F |>.1 hmem
    exact ⟨f, hF f hfF, (Multiset.dvd_prod hfF).trans ⟨_, hw.symm⟩, hf0⟩
  have hfp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf.prime
  have hcurve : IsCurve (Ideal.span {f}) :=
    ⟨hfp, inferInstance, le_antisymm (ringKrullDim_quotient_span_le hf)
      (one_le_ringKrullDim_quotient_span hf)⟩
  have hψm : ψ (C X) = m := aevalAeval_X m l
  have hψl : ψ X = l := aevalAeval_Y m l
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ[X][X], Transcendental ℂ (ψ τ) := by
    have htr : ∀ z : K, z ≠ 0 → O.valuation z ≠ 1 → Transcendental ℂ z := fun z hz hv halg => by
      obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one ℂ z
        (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible halg.isIntegral))
      have hc : c ≠ 0 := fun h => hz (by simp [h])
      refine hv (le_antisymm ((O.valuation_le_one_iff _).2 (hC c)) ?_)
      have h2 : O.valuation (algebraMap ℂ K c) * O.valuation (algebraMap ℂ K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      calc (1 : O.ValueGroup) = _ := h2.symm
        _ ≤ O.valuation (algebraMap ℂ K c) :=
          mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hC c⁻¹))
    exact hnon.elim (fun h => ⟨X, hψl ▸ htr l hl h⟩) (fun h => ⟨C X, hψm ▸ htr m hm h⟩)
  have hmk : ∀ {S : Type} {T : Type _} [CommRing S] [Algebra ℂ S] [CommRing T] [Algebra ℂ T]
      (φ : S →ₐ[ℂ] T) (Q : Ideal S) (_ : ∀ z ∈ Q, φ z = 0) (z : S),
      Transcendental ℂ (φ z) → Transcendental ℂ (Ideal.Quotient.mk Q z) := by
    intro S T _ _ _ _ φ Q hQ z hz halg
    exact hz (halg.algHom (Ideal.Quotient.liftₐ Q φ hQ))
  have hkerψ : Ideal.span {f} = RingHom.ker ψ :=
    (Ideal.comap_id _).symm.trans (eq_comap_of_transcendental (φ := AlgHom.id ℂ ℂ[X][X])
      Function.surjective_id hcurve ((Ideal.span_singleton_le_iff_mem _).2 hfψ)
      (hmk ψ _ (fun z hz => hz) τ hτ))
  -- the residue field of the component inside `K`
  let ι : (Ideal.span {f}).ResidueField →ₐ[ℂ] K := Ideal.ResidueField.liftₐ _ ψ hkerψ.le
    fun z hz => (isUnit_iff_ne_zero.2 fun h0 => hz (hkerψ.symm.le h0) : IsUnit (ψ z))
  let O₁ := O.comap ι.toRingHom
  -- a curve in the algebra over the component
  obtain ⟨P, hP, hPc⟩ := exists_prime_comap_eigenMap hA hf hfA
  have hτP : Transcendental ℂ (Ideal.Quotient.mk P (eigenMap (universalMatrix G lam)
      (universalMatrix G μ) τ)) := by
    refine transcendental_iff.2 fun r hr => transcendental_iff.1 hτ r ?_
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, aeval_algHom_apply, aeval_algHom_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hr
    rw [aeval_algHom_apply]
    exact hkerψ.le (hPc.le hr)
  obtain ⟨Q', hQ', hPQ, hdim, hτQ⟩ := exists_prime_curve_ge P _ hτP
  have hQc : (Ideal.span {f}).comap (AlgHom.id ℂ ℂ[X][X]) =
      Q'.comap (eigenMap (universalMatrix G lam) (universalMatrix G μ)) := by
    refine eq_comap_of_transcendental Function.surjective_id hcurve ?_ (f := τ) ?_
    · exact fun z hz => hPQ (hPc.ge hz)
    · refine transcendental_iff.2 fun r hr => transcendental_iff.1 hτQ r ?_
      rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem] at hr
      rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, aeval_algHom_apply, aeval_algHom_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hr
  obtain ⟨i, hi⟩ := exists_residueField_algHom Function.surjective_id (eigenMap (universalMatrix G
      lam) (universalMatrix G μ)) hQc
  obtain ⟨y', hy'⟩ := exists_valuationSubring_mem_iff i.toRingHom O₁
  -- its image among the representations
  let β : representationRing G →ₐ[ℂ] eigenRing (universalMatrix G lam) (universalMatrix G μ) :=
      IsScalarTower.toAlgHom ℂ _ _
  set Q := Q'.comap β with hQdef
  have hQp : Q.IsPrime := Ideal.comap_isPrime β Q'
  obtain ⟨j, hj⟩ := exists_residueField_algHom (S := representationRing G)
    (φ := AlgHom.id ℂ _) Function.surjective_id β (P := Q) (Q := Q') rfl
  refine ⟨Q, hQp, y'.comap j.toRingHom, ?_⟩
  let χ : eigenRing (universalMatrix G lam) (universalMatrix G μ) →+* Q'.ResidueField :=
      algebraMap _ _
  obtain ⟨v, hv, hlv, hmv⟩ := eigenvector_of_hom χ
  set ρ : G →* SL(2, Q'.ResidueField) :=
    (Matrix.SpecialLinearGroup.map j.toRingHom).comp (tautologicalRepresentation Q)
  have hρ : ∀ g, (ρ g).1 = (universalMatrix G g).map fun z => χ (algebraMap _ _ z) := fun g => by
    ext a b
    exact hj (universalMatrix G g a b)
  rw [← hρ] at hlv hmv
  set L := χ (eigenCoord _ _ 0)
  set M := χ (eigenCoord _ _ 1)
  have hL : L = i (algebraMap _ _ (X : ℂ[X][X])) := by
    rw [show (X : ℂ[X][X]) = AlgHom.id ℂ _ X from rfl, hi]
    exact congrArg χ (aevalAeval_Y _ _).symm
  have hM : M = i (algebraMap _ _ (C X : ℂ[X][X])) := by
    rw [show (C X : ℂ[X][X]) = AlgHom.id ℂ _ (C X) from rfl, hi]
    exact congrArg χ (aevalAeval_X _ _).symm
  have hιz : ∀ z, ι (algebraMap _ _ z) = ψ z := fun z =>
    Ideal.ResidueField.liftₐ_algebraMap _ _ _ _ z
  have hin : ∀ z, i z ∈ y' ↔ ι z ∈ O := fun z => by
    rw [show i z = i.toRingHom z from rfl, hy', ValuationSubring.mem_comap]
    rfl
  have htrace : ∀ g, (tautologicalRepresentation Q g).1.trace ∈ y'.comap j.toRingHom ↔
      (ρ g).1.trace ∈ y' := fun g => by
    rw [ValuationSubring.mem_comap, Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
    rfl
  have hpole : ∀ (g : G) (z : (Ideal.span {f}).ResidueField),
      (ρ g).1.mulVec v = i z • v → O.valuation (ι z) ≠ 1 →
      (tautologicalRepresentation Q g).1.trace ∉ y'.comap j.toRingHom := by
    intro g z hgz hne hmem
    obtain ⟨hz0, htr⟩ := trace_eq_add_inv_of_eigenvector (ρ g) hv hgz
    have hιz0 : ι z ≠ 0 := by
      rw [Ne, map_eq_zero]
      exact fun h => hz0 (by rw [h, map_zero])
    rw [htrace, htr, ← map_inv₀ i, ← map_add, hin, map_add, map_inv₀] at hmem
    rw [← O.valuation_le_one_iff] at hmem
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 1 < O.valuation (ι z)⁻¹ := by
        rw [map_inv₀]
        exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hιz0)).2 hlt
      rw [Valuation.map_add_eq_of_lt_right _ (hlt.trans h1)] at hmem
      exact h1.not_ge hmem
    · have h1 : O.valuation (ι z)⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
      rw [Valuation.map_add_eq_of_lt_left _ (h1.trans hgt)] at hmem
      exact hgt.not_ge hmem
  have hor : (tautologicalRepresentation Q lam).1.trace ∉ y'.comap j.toRingHom ∨
      (tautologicalRepresentation Q μ).1.trace ∉ y'.comap j.toRingHom := hnon.imp
    (fun h => hpole lam _ (hL ▸ hlv) (by rwa [hιz, hψl]))
    (fun h => hpole μ _ (hM ▸ hmv) (by rwa [hιz, hψm]))
  have hCy : ∀ c : ℂ, algebraMap ℂ Q.ResidueField c ∈ y'.comap j.toRingHom := fun c => by
    rw [ValuationSubring.mem_comap, show j.toRingHom (algebraMap ℂ _ c) =
      i (algebraMap ℂ _ c) from (j.commutes c).trans (i.commutes c).symm, hin, ι.commutes]
    exact hC c
  obtain ⟨g₀, hg₀⟩ : ∃ g, (tautologicalRepresentation Q g).1.trace ∉ y'.comap j.toRingHom :=
    hor.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  have htrmap : ∀ g, (tautologicalRepresentation Q g).1.trace =
      algebraMap _ Q.ResidueField (traceElement G g : representationRing G) := fun g => by
    simp [tautologicalRepresentation, traceElement, Matrix.trace_fin_two]
    rfl
  refine ⟨⟨⟨⟨hQp, inferInstance, ?_⟩, hCy, fun h => hg₀ (h ▸ ValuationSubring.mem_top _)⟩,
    traceElement G g₀, fun h => hg₀ (htrmap g₀ ▸ h)⟩, ?_, hor⟩
  · refine ringKrullDim_eq_one_of_transcendental (A := representationRing G ⧸ Q) ?_
      (a := Ideal.Quotient.mk Q (traceElement G g₀)) ?_
    · refine le_trans (trdeg_le_of_injective (Ideal.quotientMapₐ Q' β le_rfl)
        (Ideal.quotientMap_injective' (H := le_rfl) le_rfl)) ?_
      exact trdeg_le_one_of_ringKrullDim_le hdim.le
    · intro halg
      have halg' := halg.algHom (IsScalarTower.toAlgHom ℂ (representationRing G ⧸ Q) Q.ResidueField)
      obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ _
        (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible halg'.isIntegral))
      exact hg₀ (by rw [htrmap]; exact hc ▸ hCy c)
  · have hL0 := (trace_eq_add_inv_of_eigenvector _ hv hlv).1
    have hM0 := (trace_eq_add_inv_of_eigenvector _ hv hmv).1
    set z := (algebraMap _ (Ideal.span {f}).ResidueField (C X : ℂ[X][X])) ^ p *
      (algebraMap _ (Ideal.span {f}).ResidueField (X : ℂ[X][X])) ^ q with hz
    have heig : (ρ (μ ^ p * lam ^ q)).1.mulVec v = i z • v := by
      rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
        zpow_mulVec_eigenvector ρ hL0 hlv, Matrix.mulVec_smul,
        zpow_mulVec_eigenvector ρ hM0 hmv, smul_smul, hz, map_mul, map_zpow₀, map_zpow₀, ← hM,
        ← hL, mul_comm]
    rw [htrace, (trace_eq_add_inv_of_eigenvector _ hv heig).2, ← map_inv₀ i, ← map_add, hin,
      map_add, map_inv₀]
    have hz1 : O.valuation (ι z) = 1 := by
      rw [hz, map_mul, map_zpow₀, map_zpow₀, hιz, hιz, hψm, hψl, mul_comm]
      exact hunit
    exact add_mem (O.mem_of_valuation_le_one _ hz1.le)
      (O.mem_of_valuation_le_one _ (by rw [map_inv₀, hz1, inv_one]))

end Canon.CharacterVariety
