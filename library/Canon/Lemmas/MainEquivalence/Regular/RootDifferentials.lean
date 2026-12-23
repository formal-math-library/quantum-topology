import Canon.Lemmas.ClassicalLanglands.CurveField.Differential
import Canon.Lemmas.MainEquivalence.Regular.OverlapResidues
import Canon.Lemmas.MainEquivalence.Regular.RootForms

/-!
# Differentials as coefficients of the root coordinates

## Main definitions

* `HopfAlgebra.CellDatum.rootDifferential`: the form on the Lie algebra over a field of functions
  with given differentials as coefficients of the coordinates at the roots.
* `HopfAlgebra.CellDatum.rootResidue`: its residue at a place.

## Main results

* `HopfAlgebra.CellDatum.forall_eq_rootResidue_iff`: the residues at one place determine the form.
-/

noncomputable section

universe u

open AlgebraicSet CurveField KaehlerDifferential TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped LaurentSeries

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k]

section

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) [Fintype ι] {F : Type*} [Field F]
  [Algebra k F]

/-- The combination of the coordinates at the roots with given differentials as coefficients. -/
def rootDifferential (η : ι → Ω[F⁄k]) : tangentSpace k H F →ₗ[F] Ω[F⁄k] :=
  { D.rootForm fun i ↦ (LinearMap.toSpanSingleton F _ (η i)).toAddMonoidHom with
    map_smul' a v := D.rootForm_smul (f := (LinearMap.lsmul F Ω[F⁄k] a).toAddMonoidHom)
      (fun i b ↦ mul_smul a b (η i)) v }

@[simp]
theorem rootDifferential_bigCellTangent (η : ι → Ω[F⁄k]) (c : X →+ F) (a : ι → F) :
    D.rootDifferential η (bigCellTangent D.isRootHom (c, a)) = ∑ i, a i • η i :=
  D.rootForm_bigCellTangent _ c a

/-- The residue of the combination of the coordinates at the roots with given coefficients. -/
def rootResidue (f : ι → k⸨X⸩) : tangentSpace k H k⸨X⸩ →+ k :=
  D.rootForm fun i ↦ (HahnSeries.coeff.addMonoidHom (-1)).comp (.mulRight (f i))

@[simp]
theorem rootResidue_bigCellTangent (f : ι → k⸨X⸩) (c : X →+ k⸨X⸩) (a : ι → k⸨X⸩) :
    D.rootResidue f (bigCellTangent D.isRootHom (c, a)) = ∑ i, (a i * f i).coeff (-1) :=
  D.rootForm_bigCellTangent _ c a

/-- Series are determined by the residues of their multiples. -/
theorem _root_.LaurentSeries.eq_of_forall_coeff_mul {f g : k⸨X⸩}
    (h : ∀ a : k⸨X⸩, (a * f).coeff (-1) = (a * g).coeff (-1)) : f = g := by
  ext n
  obtain ⟨m, hm⟩ : ∃ m : ℤ, -1 = n + m := ⟨-1 - n, by ring⟩
  have h' := h (HahnSeries.single m 1)
  rwa [hm, HahnSeries.coeff_single_mul_add, HahnSeries.coeff_single_mul_add, one_mul, one_mul] at h'

variable [CharZero k] [IsCurveField k F] [Module.Finite ℤ X]
  {θ : tangentSpace k H k⸨X⸩ →+ k} {Φ : tangentSpace k H F →ₗ[F] Ω[F⁄k]} (e : F →ₐ[k] k⸨X⸩)
  {δ : Ω[F⁄k]} (hδ : δ ≠ 0) (hΦ : ∀ v f, f • δ = Φ v → ∀ a : k⸨X⸩,
    θ (a • tangentBaseChange e v) = (a * e f).coeff (-1)) {η : ι → Ω[F⁄k]} {f : ι → F}
  (hf : ∀ i, f i • δ = η i)

include hδ hΦ hf in
/-- **A form with given residues** at one place. -/
theorem forall_eq_rootResidue_iff :
    (∀ v, θ v = D.rootResidue (fun i ↦ e (f i)) v) ↔ Φ = D.rootDifferential η := by
  have h (v : tangentSpace k H F) : ∃ g, g • δ = D.rootDifferential η v ∧ ∀ a : k⸨X⸩,
      D.rootResidue (fun i ↦ e (f i)) (a • tangentBaseChange e v) = (a * e g).coeff (-1) := by
    obtain ⟨c, b, rfl⟩ := D.exists_bigCellTangent_eq v
    refine ⟨∑ i, b i * f i, ?_, fun a ↦ ?_⟩
    · simp [Finset.sum_smul, mul_smul, hf]
    · rw [tangentMap_bigCellTangent, ← map_smul, Prod.smul_mk, rootResidue_bigCellTangent]
      simp [Finset.mul_sum, mul_assoc]
  refine ⟨fun hθ ↦ LinearMap.ext fun v ↦ ?_, ?_⟩
  · obtain ⟨g, hg⟩ := exists_smul_eq_of_ne_zero hδ (Φ v)
    obtain ⟨g', hg', h'⟩ := h v
    have he : e g = e g' := LaurentSeries.eq_of_forall_coeff_mul fun a ↦ by
      rw [← hΦ v g hg, hθ, h']
    rw [← hg, ← hg', e.injective he]
  · rintro rfl v
    have hv : v ∈ Submodule.span k⸨X⸩ (Set.range fun v : tangentSpace k H k ↦
        tangentBaseChange (Algebra.ofId k k⸨X⸩) v) :=
      D.span_tangentBaseChange k⸨X⸩ ▸ Submodule.mem_top
    suffices ∀ a : k⸨X⸩, θ (a • v) = D.rootResidue (fun i ↦ e (f i)) (a • v) by simpa using this 1
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨v, rfl⟩ := hv
      intro a
      obtain ⟨g, hg, h'⟩ := h (tangentBaseChange (Algebra.ofId k F) v)
      have hv' : tangentBaseChange (Algebra.ofId k k⸨X⸩) v =
          tangentBaseChange e (tangentBaseChange (Algebra.ofId k F) v) := by
        rw [tangentMap_tangentMap]
        exact congrArg (tangentBaseChange · v) (AlgHom.ext fun c ↦ (e.commutes c).symm)
      simp only [hv']
      rw [hΦ _ g hg, h']
    | zero => simp
    | add v w _ _ hv hw => intro a; rw [smul_add, map_add, map_add, hv, hw]
    | smul b v _ hv => intro a; rw [smul_smul, hv]

end

variable {H ι X Y F : Type u} [CommRing H] [HopfAlgebra k H] [AddCommGroup X] [AddCommGroup Y]
  [Fintype ι] (D : CellDatum k H ι X Y) (b : D.P.Base) [IsAlgClosed k] [Field F] [Algebra k F]
  [IsCurveField k F] {C : TwoChartCurve k}

/-- **Sums of residues** off the first of two charts are linear forms on the coordinates. -/
theorem exists_forall_eq_finsum_placeResidue (ψ : k ⊗[k] C.A →ₐ[k] F) (η : ι → Ω[F⁄k]) :
    ∃ ℓ : ι → Module.Dual k C.A,
      (∀ i a, ℓ i a = ∑ᶠ (y : Place k F) (_ : ψ (C.coord k) ∉ y.ring),
        placeResidue y (ψ (1 ⊗ₜ a) • η i)) ∧
      ∀ v : tangentSpace k H (k ⊗[k] C.A), ∑ᶠ (y : Place k F) (_ : ψ (C.coord k) ∉ y.ring),
        placeResidue y (D.rootDifferential η (tangentBaseChange ψ v)) =
          D.contractedForm b ℓ (1 : k) v := by
  have hS := finite_setOf_notMem (k := k) (ψ (C.coord k))
  let θ : Ω[F⁄k] →ₗ[k] k := ∑ y ∈ hS.toFinset, placeResidue y
  have hθ (ω) : ∑ᶠ (y : Place k F) (_ : ψ (C.coord k) ∉ y.ring), placeResidue y ω = θ ω := by
    rw [LinearMap.sum_apply]
    exact finsum_mem_eq_finite_toFinset_sum _ hS
  simp only [hθ]
  refine ⟨fun i ↦ θ ∘ₗ ((LinearMap.toSpanSingleton F _ (η i)).restrictScalars k) ∘ₗ
    (ψ.comp Algebra.TensorProduct.includeRight).toLinearMap, fun i a ↦ rfl, fun v ↦ ?_⟩
  obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq v
  rw [tangentMap_bigCellTangent, rootDifferential_bigCellTangent, contractedForm,
    rootForm_bigCellTangent, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨z, hz⟩ := (Algebra.TensorProduct.lid k C.A).symm.surjective (a i)
  simp [← hz]

end HopfAlgebra.CellDatum
