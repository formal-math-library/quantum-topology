import Canon.LanglandsStatement.StackLine.Tensor

/-!
# Products with a generator of a line

A line and its tensor product with a second one agree at every point at which the second one has a
generator, and morphisms of points carry generators to generators.

## Main definitions and results

* `LanglandsStatement.StackLine.tensorGenerator`: the comparison.
* `LanglandsStatement.StackLine.alongGenerator`: for the inverse image of a line with a generator.
* `LanglandsStatement.StackLine.span_map_singleton`: generators go to generators.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry

namespace LanglandsStatement.StackLine

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} (L : StackLine X) {M : StackLine X}
  {a b : X.obj}

/-- Morphisms of points carry generators to generators. -/
theorem span_map_singleton (φ : a ⟶ b) {t : M.module a}
    (ht : Submodule.span (X.p.obj a) {t} = ⊤) :
    Submodule.span (X.p.obj b) {M.map φ t} = ⊤ := by
  refine top_unique ((M.span_range_map φ).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (ht.ge (Submodule.mem_top (x := x)))
  rw [M.map_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Products with a generator are all elements of the tensor product. -/
theorem surjective_mk_flip {t : M.module a} (ht : Submodule.span (X.p.obj a) {t} = ⊤) :
    Function.Surjective ((TensorProduct.mk (X.p.obj a) (L.module a) (M.module a)).flip t) := by
  refine LinearMap.range_eq_top.1 (top_unique ((TensorProduct.span_tmul_eq_top _ _ _).ge.trans
    (Submodule.span_le.2 ?_)))
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (ht.ge (Submodule.mem_top (x := y)))
  exact ⟨r • x, smul_tmul r x t⟩

/-- **The product with a generator of a second line.** -/
def tensorGenerator {t : M.module a} (ht : Submodule.span (X.p.obj a) {t} = ⊤) :
    L.module a ≃ₗ[X.p.obj a] (L.tensor M).module a :=
  LinearEquiv.ofBijective ((TensorProduct.mk (X.p.obj a) (L.module a) (M.module a)).flip t)
    (Module.Invertible.bijective_of_surjective (L.surjective_mk_flip ht))

variable {Y : ClassicalPrestack k} {F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {L₁ L₂ : StackLine Y} (i : Iso (L₁.tensor (M.pullback F)) L₂) {t : M.module a}
  (ht : Submodule.span (X.p.obj a) {t} = ⊤)

/-- **A line and its product with the inverse image of a second one** agree at the points that
receive a morphism from a point with a generator. -/
def alongGenerator {b : Y.obj} (u : a ⟶ F.obj b) : L₁.module b ≃ₗ[Y.p.obj b] L₂.module b :=
  (L₁.tensorGenerator (M := M.pullback F) (t := M.map u t)
    (span_transportModule_eq_top (F.w_obj b).symm _ (span_map_singleton u ht))).trans (i.app b)

/-- It commutes with morphisms of points. -/
theorem map_alongGenerator {b b' : Y.obj} {u : a ⟶ F.obj b} {u' : a ⟶ F.obj b'} (g : b ⟶ b')
    (h : u ≫ F.map g = u') (x : L₁.module b) :
    L₂.map g (alongGenerator i ht u x) = alongGenerator i ht u' (L₁.map g x) := by
  subst h
  refine (i.naturality g _).symm.trans (congrArg (i.app b') ?_)
  exact congrArg (fun y : (M.pullback F).module b' => L₁.map g x ⊗ₜ[Y.p.obj b'] y)
    (M.map_comp u (F.map g) t).symm

end LanglandsStatement.StackLine

end
