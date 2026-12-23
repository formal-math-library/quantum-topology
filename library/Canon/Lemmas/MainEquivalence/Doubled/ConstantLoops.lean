import Canon.Lemmas.MainEquivalence.Doubled.Cylinders

/-!
# Constant objects along loops

Let `Y` be a cylinder on a space `T` and `m` a map from it to `T` that is the identity on both ends.
The transport of the inverse images along `m` is an endomorphism of the identity.  It is trivial on
an object if `m` factors, up to isomorphisms of inverse images, through spaces along which the
object is constant.

## Main results

* `SatakeTheory.MainEquivalence.Cylinder.isConstant_of_factors`: the criterion.
* `SatakeTheory.MainEquivalence.Cylinder.IsConstant.app_eq_id`: the endomorphism is trivial.
-/

universe v u

open CategoryTheory Opposite

namespace SatakeTheory.MainEquivalence

variable {O : Type*} [Category* O] {Φ : Oᵒᵖ ⥤ Cat.{v, u}}

theorem pull_obj_comp {A B C : O} (f : A ⟶ B) (g : B ⟶ C) (N) :
    (pull Φ (f ≫ g)).obj N = (pull Φ f).obj ((pull Φ g).obj N) :=
  congrArg (·.obj N) (pull_comp Φ f g)

/-- **Constant objects from a factorisation.**  A loop `u` followed by `t` is, up to isomorphisms of
inverse images, a loop `v` followed by a map `μ`, and `v` can be moved by `κ` to parameters along
which the object is constant. -/
theorem Cylinder.isConstant_of_factors {A C A₃ C₃ D D₃ T : O} {Y : Cylinder Φ A C}
    {Y₃ : Cylinder Φ A₃ C₃} {u : C ⟶ D} (hu : Y.i₀ ≫ u = Y.i₁ ≫ u) {t r : D ⟶ T} {E : Φ.obj (op T)}
    (e₁ : (pull Φ t).obj E ≅ (pull Φ r).obj E) {f₁ : A ⟶ A₃} {g₁ : C ⟶ C₃}
    (h₀ : Y.i₀ ≫ g₁ = f₁ ≫ Y₃.i₀) (h₁ : Y.i₁ ≫ g₁ = f₁ ≫ Y₃.i₁) (h₂ : g₁ ≫ Y₃.p = Y.p ≫ f₁)
    {v : C₃ ⟶ D₃} (hv : Y₃.i₀ ≫ v = Y₃.i₁ ≫ v) {μ : D₃ ⟶ T} (hr : u ≫ r = g₁ ≫ v ≫ μ)
    {f : A₃ ⟶ A₃} {g : C₃ ⟶ C₃} (h₀' : Y₃.i₀ ≫ g = f ≫ Y₃.i₀) (h₁' : Y₃.i₁ ≫ g = f ≫ Y₃.i₁)
    (h₂' : g ≫ Y₃.p = Y₃.p ≫ f) [(pull Φ f).Faithful] {κ : D₃ ⟶ D₃} (hκ : g ≫ v = v ≫ κ)
    {s : D₃ ⟶ T} (e₂ : (pull Φ (κ ≫ μ)).obj E ≅ (pull Φ s).obj E) {s' : A₃ ⟶ T}
    (hs : v ≫ s = Y₃.p ≫ s') : Y.IsConstant ((pull Φ (u ≫ t)).obj E) := by
  have key : Y₃.IsConstant ((pull Φ (v ≫ μ)).obj E) := by
    refine IsConstant.of_pull h₀' h₁' h₂' ?_ ?_
    · rw [pull_obj_comp]
      exact pull_square hv _
    · rw [← pull_obj_comp, ← Category.assoc, hκ, Category.assoc, pull_obj_comp]
      refine IsConstant.of_iso hv e₂ ?_
      rw [← pull_obj_comp, hs, pull_obj_comp]
      exact isConstant_pull _ _
  rw [pull_obj_comp]
  refine IsConstant.of_iso hu e₁ ?_
  rw [← pull_obj_comp, hr, pull_obj_comp]
  exact key.map h₀ h₁ h₂

/-- If an object is constant, the endomorphism of the transport is trivial. -/
theorem Cylinder.IsConstant.app_eq_id {A C : O} {Y : Cylinder Φ A C}
    {α : 𝟭 (Φ.obj (op A)) ⟶ 𝟭 _} {m : C ⟶ A} (hm : Y.i₀ ≫ m = 𝟙 A) {E : Φ.obj (op A)}
    (hα : HEq (α.app E) (Y.transport.hom.app ((pull Φ m).obj E)))
    (h : Y.IsConstant ((pull Φ m).obj E)) : α.app E = 𝟙 E := by
  obtain ⟨h, h'⟩ := h
  have e : (pull Φ Y.i₀).obj ((pull Φ m).obj E) = E := by
    rw [← pull_obj_comp, hm, pull_id]
    rfl
  rw [h'] at hα
  refine eq_of_heq (hα.trans ?_)
  exact (eqToHom_heq_id_dom _ _ h).trans (by rw [e])

end SatakeTheory.MainEquivalence
