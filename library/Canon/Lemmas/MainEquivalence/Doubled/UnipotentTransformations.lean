import Canon.CategoryTheory.Triangulated.Subcategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Unipotent transformations

Let `α` be an endomorphism of the identity functor of a triangulated category and `V` a homological
functor to vector spaces that preserves coproducts.  The objects on whose values `α` is unipotent
form a localizing subcategory.

## Main results

* `CategoryTheory.Triangulated.maxGenEigenspace_eq_top`: reduction to generators.
-/

universe w v

namespace CategoryTheory.Triangulated

open Limits Pretriangulated Module.End ZeroObject

variable {k C : Type*} [Field k] [Category* C] (V : C ⥤ ModuleCat.{v} k) (α : 𝟭 C ⟶ 𝟭 C)

/-- The action of an endomorphism of the identity functor on the values of `V`. -/
def valueEnd (N : C) : Module.End k (V.obj N) :=
  (V.map (α.app N)).hom

variable {V α}

theorem valueEnd_map {M N : C} (f : M ⟶ N) (x : V.obj M) :
    valueEnd V α N (V.map f x) = V.map f (valueEnd V α M x) := by
  have h := congrArg (fun g => V.map g x) (α.naturality f)
  simp only [V.map_comp, ModuleCat.comp_apply] at h
  exact h

theorem pow_valueEnd_map {M N : C} (f : M ⟶ N) (m : ℕ) (x : V.obj M) :
    ((valueEnd V α N - 1) ^ m) (V.map f x) = V.map f (((valueEnd V α M - 1) ^ m) x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply, mul_apply, ih, LinearMap.sub_apply, LinearMap.sub_apply,
      valueEnd_map, map_sub]
    rfl

theorem map_mem_maxGenEigenspace {M N : C} (f : M ⟶ N) {x : V.obj M}
    (hx : x ∈ (valueEnd V α M).maxGenEigenspace 1) :
    V.map f x ∈ (valueEnd V α N).maxGenEigenspace 1 := by
  obtain ⟨m, hm⟩ := (mem_maxGenEigenspace _ _ _).1 hx
  refine (mem_maxGenEigenspace _ _ _).2 ⟨m, ?_⟩
  rw [one_smul] at hm ⊢
  rw [pow_valueEnd_map, hm, map_zero]

theorem maxGenEigenspace_eq_top_of_iso {M N : C} (e : M ≅ N)
    (h : (valueEnd V α M).maxGenEigenspace 1 = ⊤) : (valueEnd V α N).maxGenEigenspace 1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx := map_mem_maxGenEigenspace e.hom (h.ge (Submodule.mem_top (x := V.map e.inv x)))
  have h' : V.map e.hom (V.map e.inv x) = x := by
    rw [← ModuleCat.comp_apply, ← V.map_comp, e.inv_hom_id, V.map_id]
    rfl
  rwa [h'] at hx

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [V.IsHomological]

variable (V α) in
/-- The objects on the values of whose shifts the transformation is unipotent. -/
def unipotent : ObjectProperty C := fun N => ∀ j : ℤ,
  (valueEnd V α (N⟦j⟧)).maxGenEigenspace 1 = ⊤

instance : (unipotent V α).IsClosedUnderIsomorphisms where
  of_iso e h j := maxGenEigenspace_eq_top_of_iso ((shiftFunctor C j).mapIso e) (h j)

theorem maxGenEigenspace_obj₂ {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : (valueEnd V α T.obj₁).maxGenEigenspace 1 = ⊤)
    (h₃ : (valueEnd V α T.obj₃).maxGenEigenspace 1 = ⊤) :
    (valueEnd V α T.obj₂).maxGenEigenspace 1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨m, hm⟩ := (mem_maxGenEigenspace _ _ _).1
    (h₃.ge (Submodule.mem_top (x := V.map T.mor₂ x)))
  rw [one_smul, pow_valueEnd_map] at hm
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (V.map_distinguished_exact T hT) _ hm
  obtain ⟨l, hl⟩ := (mem_maxGenEigenspace _ _ _).1
    (map_mem_maxGenEigenspace T.mor₁ (h₁.ge (Submodule.mem_top (x := y))))
  refine (mem_maxGenEigenspace _ _ _).2 ⟨l + m, ?_⟩
  rw [one_smul] at hl ⊢
  rw [pow_add, mul_apply]
  exact (congrArg _ hy).symm.trans hl

instance : (unipotent V α).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun n => by
    have : Subsingleton (V.obj ((0 : C)⟦n⟧)) := ModuleCat.subsingleton_of_isZero
      ((shiftFunctor C n ⋙ V).map_isZero (isZero_zero C))
    exact Subsingleton.elim (α := Submodule k (V.obj ((0 : C)⟦n⟧))) _ _⟩
  toIsStableUnderShift := ⟨fun a => ⟨fun X hX b =>
    maxGenEigenspace_eq_top_of_iso ((shiftFunctorAdd C a b).app X) (hX (a + b))⟩⟩
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ n =>
    maxGenEigenspace_obj₂ (T := (Triangle.shiftFunctor C n).obj T)
      (Triangle.shift_distinguished T hT n) (h₁ n) (h₃ n)

theorem isLocalizing_unipotent [∀ J : Type w, PreservesColimitsOfShape (Discrete J) V] :
    (unipotent V α).IsLocalizing.{w} where
  isClosedUnderCoproducts J := ⟨fun N ⟨p⟩ j => by
    have hc := isColimitOfPreserves (shiftFunctor C j ⋙ V) p.isColimit
    let M := (valueEnd V α (N⟦j⟧)).maxGenEigenspace 1
    have h : ModuleCat.ofHom M.mkQ = 0 := hc.hom_ext fun i => by
      ext x
      exact (Submodule.Quotient.mk_eq_zero M).2 (map_mem_maxGenEigenspace _
        ((p.prop_diag_obj i j).ge (Submodule.mem_top (x := x))))
    refine eq_top_iff.2 fun x _ => (Submodule.Quotient.mk_eq_zero M).1 ?_
    exact congrArg (fun f => f.hom x) h⟩

/-- **Unipotent transformations**: a transformation is unipotent on all values if it is trivial on
the generators with values. -/
theorem maxGenEigenspace_eq_top [∀ J : Type w, PreservesColimitsOfShape (Discrete J) V]
    {S : ObjectProperty C} {N : C} (hN : S.localizingClosure.{w} N)
    (h : ∀ E, S E → ∀ j : ℤ, α.app (E⟦j⟧) = 𝟙 (E⟦j⟧) ∨ IsZero (V.obj (E⟦j⟧))) :
    (valueEnd V α N).maxGenEigenspace 1 = ⊤ := by
  refine maxGenEigenspace_eq_top_of_iso ((shiftFunctorZero C ℤ).app N)
    (hN _ (isLocalizing_unipotent (V := V) (α := α)) (fun E hE j => ?_) 0)
  obtain h | h := h E hE j
  · refine eq_top_iff.2 fun x _ => (mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩
    have h₁ : valueEnd V α (E⟦j⟧) = 1 := by
      rw [valueEnd, h]
      exact congrArg ModuleCat.Hom.hom (V.map_id _)
    simp [h₁]
  · have := ModuleCat.subsingleton_of_isZero h
    exact Subsingleton.elim (α := Submodule k (V.obj (E⟦j⟧))) _ _

end CategoryTheory.Triangulated
