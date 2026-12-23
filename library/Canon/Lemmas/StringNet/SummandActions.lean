/-
The labels of the edges of a surface as direct sums of simple objects.
-/
import Canon.Lemmas.StringNet.ActWord
import Canon.Lemmas.StringNet.Fusion
import Canon.Lemmas.StringNet.Project

/-!
# The simple summands of the labels of a surface

Let the edges of a combinatorial map have arbitrary labels in a pivotal fusion category. The
inclusions of the simple summands of these labels and the projections to them act on the colours of
the faces. The identity is the sum, over all choices of summands, of the projections to these
summands on one end of every strand, and the sums over the summands of given classes are the changes
of colours `StringNet.project`.

## Main results

* `StringNet.exists_inc_prj_actWord`: the inclusions and the projections and the three sums.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat TensorNetwork StateSum

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  {base : F → D} (hbase : ∀ f, M.face (base f) = f) [Fintype E] [DecidableEq E]
include hbase

/-- **The simple summands of the labels of a surface.**  The labels `X e` are direct sums of simple
objects with inclusions `inc` and projections `prj`. On the colours of the faces, the projections to
the summands on one end of every strand add up to the identity, and the inclusions of all summands
with given classes and the projections to them add up to changes of colours. -/
theorem exists_inc_prj_actWord [Fintype (SimpleClass C)] (X : E → C) :
    ∃ (inc : ∀ (e : E) (m : SimpleClass C), Fin (Module.finrank k (m.out ⟶ X e)) → (m.out ⟶ X e))
      (prj : ∀ (e : E) (m : SimpleClass C), Fin (Module.finrank k (m.out ⟶ X e)) → (X e ⟶ m.out)),
      (∀ e m a, inc e m a ≫ prj e m a = 𝟙 m.out) ∧
      (∑ l : E → SimpleClass C, ∑ α : ∀ e, Fin (Module.finrank k ((l e).out ⟶ X e)),
        PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C) (actWord M o base
          (fun _ e => prj e (l e) (α e) ≫ inc e (l e) (α e)) (fun _ e => 𝟙 (X e)) f)) =
        LinearMap.id) ∧
      ∀ l : E → SimpleClass C,
        (∑ α : ∀ e, Fin (Module.finrank k ((l e).out ⟶ X e)),
          PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C) (actWord M o base
            (fun _ e => inc e (l e) (α e)) (fun _ e => prj e (l e) (α e)) f)) =
          (∏ e, PivotalCategoryB.scalarDim k (l e).out) •
            project k M o base (fun e => (l e).out) X) ∧
        ∑ α : ∀ e, Fin (Module.finrank k ((l e).out ⟶ X e)),
          PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C) (actWord M o base
            (fun _ e => prj e (l e) (α e)) (fun _ e => inc e (l e) (α e)) f)) =
          (∏ e, PivotalCategoryB.scalarDim k (l e).out) •
            project k M o base X fun e => (l e).out := by
  choose inc prj h₁ h₂ h₃ using fun e => exists_inc_prj k (X e)
  have hd : ∀ l : E → SimpleClass C, (∏ e, PivotalCategoryB.scalarDim k (l e).out) *
      ∏ e, (PivotalCategoryB.scalarDim k (l e).out)⁻¹ = 1 := fun l => by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun e _ => mul_inv_cancel₀ (scalarDim_ne_zero_of_simple k ‹_› _)
  have hm : ∀ {X Y : E → C} (β : ∀ e, X e ⟶ Y e) (γ : ∀ e, Y e ⟶ X e),
      PiTensorProduct.map (fun f => Linear.rightComp k (𝟙_ C)
        (actWord M o base (fun _ => β) (fun _ => γ) f)) =
      (toMixedSpace k M o base Y).symm.toLinearMap ∘ₗ
        mixedSpaceMapMultilinear k M o base hbase X Y X Y β γ ∘ₗ
          (toMixedSpace k M o base X).toLinearMap := fun β γ =>
    map_rightComp_listMap_signedMap k M o base β γ
  refine ⟨inc, prj, fun e m a => (h₁ e m a a).trans (if_pos rfl), ?_, fun l => ⟨?_, ?_⟩⟩
  · have h := congrArg (fun T => T fun e => 𝟙 (X e))
      ((mixedSpaceMapMultilinear k M o base hbase X X X X).map_sum
        fun e m => ∑ a, prj e m a ≫ inc e m a)
    simp only [h₂, sum_apply, MultilinearMap.map_sum] at h
    refine LinearMap.ext fun x => ?_
    have h' := congrArg (fun T =>
        (toMixedSpace k M o base X).symm (T (toMixedSpace k M o base X x)))
      (h.symm.trans (mixedSpaceMap_id k M o base X X))
    simp only [LinearMap.sum_apply, map_sum, LinearMap.id_apply, LinearEquiv.symm_apply_apply]
      at h'
    simp only [hm, LinearMap.sum_apply]
    exact h'
  · rw [project_eq_sum k M o base hbase (fun e => (l e).out) X (fun e => inc e (l e))
      (fun e a => (PivotalCategoryB.scalarDim k (l e).out)⁻¹ • prj e (l e) a)
      fun e => h₃ e (l e), Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h := (mixedSpaceMapMultilinear k M o base hbase (fun e => (l e).out) X
      (fun e => (l e).out) X fun e => inc e (l e) (α e)).map_smul_univ
        (fun e => (PivotalCategoryB.scalarDim k (l e).out)⁻¹) fun e => prj e (l e) (α e)
    refine (hm _ _).trans (Eq.trans ?_ (congrArg _ (hm (fun e => inc e (l e) (α e)) fun e =>
      (PivotalCategoryB.scalarDim k (l e).out)⁻¹ • prj e (l e) (α e)).symm))
    rw [h, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hd, one_smul]
  · rw [project_eq_sum k M o base hbase X (fun e => (l e).out)
      (fun e a => (PivotalCategoryB.scalarDim k (l e).out)⁻¹ • prj e (l e) a)
      (fun e => inc e (l e)) fun e => isDualPair_tracePairing_symm k (h₃ e (l e)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h := congrArg (fun T => T fun e => inc e (l e) (α e))
      ((mixedSpaceMapMultilinear k M o base hbase X (fun e => (l e).out) X
        fun e => (l e).out).map_smul_univ
          (fun e => (PivotalCategoryB.scalarDim k (l e).out)⁻¹) fun e => prj e (l e) (α e))
    refine (hm _ _).trans (Eq.trans ?_ (congrArg _ (hm (fun e =>
      (PivotalCategoryB.scalarDim k (l e).out)⁻¹ • prj e (l e) (α e)) fun e =>
        inc e (l e) (α e)).symm))
    rw [h, smul_apply, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hd,
      one_smul]

end StringNet
