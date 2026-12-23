import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.MainEquivalence.Higgs.GenericFrames
import Canon.Lemmas.MainEquivalence.Irregular.RationalFrames
import Canon.Lemmas.MainEquivalence.Irregular.RationalValues

/-!
# Powers of a covector at other points of the curve

A covector of a bundle under a reductive group is in a frame on the disc at a point a tangent vector
of the group over Laurent series.  If a power of its matrix is not zero, then so is that of the
value of the covector at some other point of the curve.

## Main results

* `HopfAlgebra.IsReductive.eq_of_forall_coeff`: tangent vectors are determined by residues.
* `SatakeTheory.MainEquivalence.exists_pow_ne_zero`
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicSet CategoryTheory ClassicalLanglands CurveField DerivedGeometry
  DerivedGeometry.ClassicalPrestack HopfAlgebra LanglandsStatement LaurentSeries MonoidalCategory
  Opposite TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open scoped LaurentSeries

/-- **Tangent vectors over Laurent series** are determined by the residues of their trace form. -/
theorem HopfAlgebra.IsReductive.eq_of_forall_coeff {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {ι Λ Y : Type u} [Finite ι]
    [AddCommGroup Λ] [AddCommGroup Y] [Module.Finite ℤ Λ] {D : CellDatum k H ι Λ Y} {n : ℕ}
    {V : WeightRep D.torus n}
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ V.c p.1 p.2) = ⊤) {L : Type u}
    [Field L] [Algebra k L] {v v' : tangentSpace k H L⸨X⸩}
    (h : ∀ u, (Matrix.trace (V.tangentMat v * V.tangentMat u)).coeff (-1) =
      (Matrix.trace (V.tangentMat v' * V.tangentMat u)).coeff (-1)) : v = v' := by
  obtain ⟨m, e, f, he⟩ := hG.exists_forall_sum_trace_smul_eq (D := D) hV L⸨X⸩
  rw [← he v, ← he v']
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) (HahnSeries.ext (funext fun j ↦ ?_))
  have h := h ((HahnSeries.single (-1 - j) 1 : L⸨X⸩) •
    tangentBaseChange (Algebra.ofId k L⸨X⸩) (f i))
  have hj : (-1 : ℤ) - (-1 - j) = j := by ring
  rwa [map_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul,
    one_mul, hj, Matrix.trace_mul_comm, Matrix.trace_mul_comm (V.tangentMat v')] at h

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι Λ Y : Type u} [Fintype ι] [AddCommGroup Λ] [AddCommGroup Y]
  [Module.Finite ℤ Λ] {D : CellDatum k H ι Λ Y} {L : Type u} [Field L] [IsAlgClosed L] [Algebra k L]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k L)))}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k L, T⟩ : BunPoint X (hopfGroup k H))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {n : ℕ} {V : WeightRep D.torus n}

/-- Powers of a covector at other points, in a function field. -/
theorem exists_pow_ne_zero_of_isFunctionField [Algebra.Smooth k H] [CharZero L]
    (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ V.c p.1 p.2) = ⊤) {F : Type u}
    [Field F] [Algebra L F] [Algebra k F] [IsScalarTower k L F] [IsCurveField L F]
    {C : TwoChartCover X.hom} {ψ : L ⊗[k] C.toTwoChartCurve.A →ₐ[L] F}
    (hψ : TwoChartCurve.IsFunctionField ψ) (B : Restriction C ⟨.of k L, T⟩)
    {r : DiscFrame ht ⟨.of k L, T⟩} {v : tangentSpace k H L⸨X⸩}
    (hv : ∀ u, loopForm r ξ u = (Matrix.trace (V.tangentMat v * V.tangentMat u)).coeff (-1))
    {m : ℕ} (hm : V.tangentMat v ^ m ≠ 0) :
    ∃ (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (s : X.left.presheaf.stalk (ratPointImage y)) (hs : IsUniformizerAt y s)
      (r' : DiscFrame hs ⟨.of k L, T⟩) (v' : tangentSpace k H L),
        (∀ u, loopForm r' ξ (pole u) = Matrix.trace (V.tangentMat v' * V.tangentMat u)) ∧
          V.tangentMat v' ^ m ≠ 0 := by
  obtain ⟨p, z, hp, hz, h⟩ := exists_rationalFrame (V := V) B hG hψ
  obtain ⟨w, hw⟩ := exists_forall_loopForm_eq_coeff hG hV hψ ξ hp hz
  -- at the first point the covector is a multiple of a translate of `w`
  have hw' : V.tangentMat w ^ m ≠ 0 := by
    obtain ⟨ε, hε⟩ := exists_fieldExpansion ht hψ
    obtain ⟨π, hπ⟩ := exists_fieldExpansion_eq hε
    obtain ⟨ε', hε'⟩ := exists_algHom_eq_expansion (k := k) ε
    have he (c : L) : (ε : F →+* L⸨X⸩) (algebraMap L F c) = HahnSeries.C c :=
      (ε.commutes c).trans ((HahnSeries.algebraMap_apply' _ _).trans (HahnSeries.ofPowerSeries_C c))
    obtain ⟨P, hPπ, hP⟩ := exists_place_of_expansion (e := (ε : F →+* L⸨X⸩)) he hπ
    obtain ⟨f, hf, -⟩ := exists_smul_D_eq_of_expansion he hπ hPπ hP (KaehlerDifferential.D L F z)
    obtain ⟨ρ, hρ, hρr⟩ := exists_genericFrame (B := B) r hε
    obtain ⟨g, hg, -⟩ := (B.family.generic ψ).existsUnique_act_eq (ε'.comp p) ρ fun a ↦
      (congrArg ε' (hp a)).trans ((hε' a).trans (hρ a).symm)
    have hv' : v = ε f • tangentAdjoint g⁻¹ (tangentBaseChange ε' w) := by
      refine hG.eq_of_forall_coeff hV fun u ↦ (hv u).symm.trans
        ((hw r hε hε' hρ hρr hg hπ hf u).trans (congrArg (HahnSeries.coeff · (-1)) ?_))
      rw [V.tangentMat.map_smul, V.tangentMat_tangentAdjoint, V.tangentMat_tangentAdjoint, inv_inv,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      simp only [mul_assoc]
      rw [Matrix.trace_mul_comm (V.mat g⁻¹)]
      simp only [mul_assoc]
    intro h0
    refine hm ?_
    rw [hv', V.tangentMat.map_smul, smul_pow, V.tangentMat_pow_eq g⁻¹⁻¹,
      tangentAdjoint_inv_tangentAdjoint, V.tangentMat_tangentBaseChange_pow, h0,
      Matrix.map_zero _ (map_zero ε'), mul_zero, zero_mul, smul_zero]
  obtain ⟨y, s, hs, r', ε, ε', c, v', hε, hε', hr, hc, hv', hm'⟩ := h hw'
  refine ⟨y, s, hs, r', _, fun u ↦ (hw r' hε hε' (fun a ↦ (congrArg ε' (hp a)).trans (hε' a)) hr
    ((B.family.generic ψ).act_one _) hc (f := 1) (by
      rw [one_smul, map_sub, Derivation.map_algebraMap, sub_zero]) (pole u)).trans ?_, hm'⟩
  rw [map_one, one_mul, tangentAdjoint_one, ← hv', LinearMap.id_apply, V.tangentMat_pole]
  exact LaurentSeries.coeff_neg_one_trace_mul _ _

/-- **A power of a covector that is not zero at one point** is not zero at the value of the covector
at some other one. -/
theorem exists_pow_ne_zero [Algebra.FiniteType k H] (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ V.c p.1 p.2) = ⊤)
    {r : DiscFrame ht ⟨.of k L, T⟩} {v : tangentSpace k H L⸨X⸩}
    (hv : ∀ u, loopForm r ξ u = (Matrix.trace (V.tangentMat v * V.tangentMat u)).coeff (-1))
    {m : ℕ} (hm : V.tangentMat v ^ m ≠ 0) :
    ∃ (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (s : X.left.presheaf.stalk (ratPointImage y)) (hs : IsUniformizerAt y s)
      (r' : DiscFrame hs ⟨.of k L, T⟩) (v' : tangentSpace k H L),
        (∀ u, loopForm r' ξ (pole u) = Matrix.trace (V.tangentMat v' * V.tangentMat u)) ∧
          V.tangentMat v' ^ m ≠ 0 := by
  have := HopfAlgebra.smooth_of_charZero (k := k) (H := H)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have := C.isDedekindDomain₀ L
  have := C.isDedekindDomain₁ L
  have := C.toTwoChartCurve.isDedekindDomain_tensor L
  have hψ : TwoChartCurve.IsFunctionField (IsScalarTower.toAlgHom L (L ⊗[k] C.toTwoChartCurve.A)
      (FractionRing (L ⊗[k] C.toTwoChartCurve.A))) :=
    { injective := IsFractionRing.injective _ _
      exists_eq_div := fun z ↦ by
        obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (L ⊗[k] C.toTwoChartCurve.A) z
        exact ⟨a, b, h.symm⟩ }
  have := hψ.isCurveField
  exact exists_pow_ne_zero_of_isFunctionField hG hV hψ (restriction C _) hv hm

end SatakeTheory.MainEquivalence
