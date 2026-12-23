import Canon.BraidRep.Basic
import Canon.Lemmas.MainEquivalence.Groups.GeneralLinear
import Canon.Lemmas.MainEquivalence.Groups.GeneralLinearSubgroups
import Canon.Lemmas.MainEquivalence.HighestParts.CoefficientAlgebra

/-!
# Representations of the general linear group

Every finite-dimensional representation of the general linear group is a direct summand of a finite
sum of tensor products of copies of the standard representation and of the inverse of the
determinant.

## Main results

* `SatakeTheory.MainEquivalence.id_mem_closure_of_isGeneralLinear`.
-/

universe u

open CategoryTheory MonoidalCategory BraidRep FDComod HopfAlgebra

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k C₀ : Type u} [Field k] [CommRing C₀] [HopfAlgebra k C₀]

/-- Products of coefficients of a comodule are coefficients of its tensor powers. -/
theorem exists_mem_coeffSpan_tensorPow (V : FDComod.{u, u} k C₀) {x : C₀}
    (hx : x ∈ Submonoid.closure (coeffSpan V : Set C₀)) :
    ∃ e : ℕ, x ∈ coeffSpan (tensorPow V e) := by
  induction hx using Submonoid.closure_induction_left with
  | one =>
    have h : coeffMap (𝟙_ (FDComod.{u, u} k C₀)) (LinearMap.id : k →ₗ[k] k) (1 : k) = 1 := by
      rw [coeffMap_apply]
      exact (TensorProduct.lid_tmul _ _).trans (one_smul k 1)
    exact ⟨0, h ▸ coeffMap_mem_coeffSpan _ _ _⟩
  | mul_left x hx y _ hy =>
    obtain ⟨e, he⟩ := hy
    exact ⟨e + 1, coeffSpan_mul_le V (tensorPow V e) (Submodule.mul_mem_mul hx he)⟩

variable [CharZero k] [IsAlgClosed k] {n : ℕ} {u : Fin n → Fin n → C₀}
  (hu : _root_.MainEquivalence.IsGeneralLinear (k := k) u)

include hu

/-- Representations of the general linear group are semisimple. -/
theorem isActSemisimple_of_isGeneralLinear (U : FDComod.{u, u} k C₀) : IsActSemisimple U := by
  obtain ⟨C, _, _, v, hv, _, _, hC⟩ := _root_.MainEquivalence.exists_isGeneralLinear k n
  obtain ⟨φ, hφ⟩ := hu.exists_bialgHom hv.isComatrix
  obtain ⟨ψ, hψ⟩ := hv.exists_bialgHom hu.isComatrix
  have h : (ψ : C →ₐ[k] C₀).comp (φ : C₀ →ₐ[k] C) = .id k C₀ :=
    hu.algHom_ext fun i j => (congrArg ψ (hφ i j)).trans (hψ i j)
  exact isActSemisimple_of_corestrictObj (i := φ.toCoalgHom)
    (Function.LeftInverse.injective (g := ψ) (DFunLike.congr_fun h)) (hC.isActSemisimple _)

/-- **Representations of the general linear group** are direct summands of sums of products of the
standard representation `W` and the inverse `D` of the determinant. -/
theorem id_mem_closure_of_isGeneralLinear {W D : FDComod.{u, u} k C₀} (b : Module.Basis (Fin n) k W)
    (hb : ∀ i j, coeff W b i j = u i j) (d : Module.Basis (Fin 1) k D)
    (hd : coeff D d 0 0 = antipode k (Matrix.of u).det) (U : FDComod.{u, u} k C₀) :
    𝟙 U ∈ AddSubgroup.closure {f | ∃ (j e : ℕ) (g : U ⟶ tensorPow D j ⊗ tensorPow W e)
      (h : tensorPow D j ⊗ tensorPow W e ⟶ U), f = g ≫ h} := by
  have hW : Set.range (fun p : Fin n × Fin n => u p.1 p.2) ⊆ coeffSpan W := by
    rw [coeffSpan_eq_span_of_basis _ b _ (coact_basis _ b)]
    simpa only [hb] using Submodule.subset_span
  have hD : {antipode k (Matrix.of u).det} ⊆ (coeffSpan D : Set C₀) := by
    rintro _ rfl
    rw [← hd, coeffSpan_eq_span_of_basis _ d _ (coact_basis _ d)]
    exact Submodule.subset_span ⟨(0, 0), rfl⟩
  have hc : ⨆ p : ℕ × ℕ, coeffSpan (tensorPow D p.1 ⊗ tensorPow W p.2) = ⊤ := by
    have h : Algebra.adjoin k (insert (antipode k (Matrix.of u).det)
        (Set.range fun p : Fin n × Fin n => u p.1 p.2)) = ⊤ :=
      hu.adjoin_eq_top (φ := .id k C₀) Function.surjective_id
    rw [eq_top_iff, ← Algebra.top_toSubmodule, ← h, Algebra.adjoin_eq_span, Submodule.span_le,
      Set.insert_eq]
    intro x hx
    rw [SetLike.mem_coe, Submonoid.closure_union, Submonoid.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨j, hj⟩ := exists_mem_coeffSpan_tensorPow D (Submonoid.closure_mono hD hy)
    obtain ⟨e, he⟩ := exists_mem_coeffSpan_tensorPow W (Submonoid.closure_mono hW hz)
    exact Submodule.mem_iSup_of_mem (j, e) (coeffSpan_mul_le _ _ (Submodule.mul_mem_mul hj he))
  obtain ⟨m, S, c, hS, ⟨hc'⟩, ⟨i⟩⟩ := (isActSemisimple_of_isGeneralLinear hu U).isSemisimpleObject
  have h : 𝟙 U = ∑ a, (i.hom ≫ c.π a) ≫ c.ι a ≫ i.inv := by
    have h := congrArg (fun x => i.hom ≫ x ≫ i.inv) (Limits.IsBilimit.total hc')
    simpa [Preadditive.comp_sum, Preadditive.sum_comp] using h.symm
  refine h ▸ sum_mem fun a _ => AddSubgroup.subset_closure ?_
  have := hS a
  obtain ⟨⟨j, e⟩, s, r, hsr⟩ := exists_retract_of_iSup_coeffSpan_eq_top _
    (fun _ => isActSemisimple_of_isGeneralLinear hu _) hc (S a)
  refine ⟨j, e, (i.hom ≫ c.π a) ≫ s, r ≫ c.ι a ≫ i.inv, ?_⟩
  simp [reassoc_of% hsr]

end SatakeTheory.MainEquivalence

end
