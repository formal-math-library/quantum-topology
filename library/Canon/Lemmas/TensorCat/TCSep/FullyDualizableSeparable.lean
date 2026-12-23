/-
The objects of a fully dualizable sub-3-category of the 3-category of finite tensor
categories are separable, and so are those of all classes of cells with duals and adjoints.
-/
import Canon.Lemmas.TensorCat.Dual.FullyDualizableSubThreeCat
import Canon.Lemmas.TensorCat.TCSep.ZigzagSeparable

/-!
# Fully dualizable sub-3-categories consist of separable tensor categories

Let `T` be a fully dualizable sub-3-category of the 3-category of finite tensor categories
over a perfect field. Every object `C` of `T` is a separable tensor category
(`TensorCat.SubThreeCat.IsFullyDualizable.isSeparable_obj`): it has a dual in `T`, the
evaluation and the coevaluation have adjoints in `T`, and the units of the adjunctions are
2-morphisms of `T`, which take projective objects to projective objects
(`TensorCat.SubThreeCat.IsFullyDualizable.projective_obj`); this is what
`TensorCat.FinTensorCat.isSeparable_of_zigzag_of_projective` asks.

No closure law of a sub-3-category enters: all classes of cells with duals and adjoints lie in the
sub-3-category of separable tensor categories
(`TensorCat.SubThreeCat.IsFullyDualizable.Cells.le_of_isTCSep`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w

variable {k : Type w} [Field k]

namespace SubThreeCat

section Cells

variable {obj : FinTensorCat.{w, w, w + 1} k → Prop}
  {one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D → Prop}
  {two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}, (M ⟶ N) → Prop}
  {three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
    (f ⟶ g) → Prop}

/-- In classes of cells with duals and adjoints, every object is a separable tensor category. -/
theorem IsFullyDualizable.Cells.isSeparable_obj [PerfectField k]
    (h : IsFullyDualizable.Cells obj one two three) {C : FinTensorCat.{w, w, w + 1} k}
    (hC : obj C) : IsSeparable k C.carrier := by
  obtain ⟨D, d, -, hev, hcoev⟩ := h.1 C hC
  obtain ⟨-, L, adj, -, hu, -⟩ := h.2.1 _ _ d.ev hev
  obtain ⟨⟨Rc, adjc, -, huc, -⟩, -⟩ := h.2.1 _ _ d.coev hcoev
  exact FinTensorCat.isSeparable_of_zigzag_of_projective adj
    (h.projective_obj hu (FinTensorCat.projective_tensorUnit_vect k)) adjc
    (h.projective_obj huc (FinTensorCat.projective_tensorUnit_vect k)) d.zigzag

/-- **`TC^sep` contains every family of cells with duals and adjoints.** Classes of objects, of
1-morphisms, of 2-morphisms and of 3-morphisms that contain the sources and the targets of their
cells, a dual of every object and both adjoints of every 1-morphism and of every 2-morphism lie
in `TC^sep`. They need not be closed under composition, Deligne tensor products or equivalences:
the greatest fully dualizable sub-3-category is the same for every notion of sub-3-category. -/
theorem IsFullyDualizable.Cells.le_of_isTCSep [PerfectField k]
    (h : IsFullyDualizable.Cells obj one two three)
    (h₁ : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D}, one M → obj C ∧ obj D)
    (h₂ : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f : M ⟶ N},
      two f → one M ∧ one N)
    (h₃ : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N}
      {η : f ⟶ g}, three η → two f ∧ two g) {S : SubThreeCat k} (hS : S.IsTCSep) :
    (∀ C, obj C → S.obj C) ∧ (∀ (C D) (M : FinBimodCat k C D), one M → S.one M) ∧
      (∀ (C D) (M N : FinBimodCat k C D) (f : M ⟶ N), two f → S.two f) ∧
        ∀ (C D) (M N : FinBimodCat k C D) (f g : M ⟶ N) (η : f ⟶ g), three η → S.three η := by
  have one' : ∀ (C D) (M : FinBimodCat k C D), one M → S.one M := fun C D M hM =>
    (hS.2.1 C D M).2 ⟨h.isSeparable_obj (h₁ hM).1, h.isSeparable_obj (h₁ hM).2,
      h.isSemisimple_one hM (h₁ hM).2⟩
  have two' : ∀ (C D) (M N : FinBimodCat k C D) (f : M ⟶ N), two f → S.two f :=
    fun C D M N f hf => (hS.2.2.1 C D M N f).2 ⟨one' C D M (h₂ hf).1, one' C D N (h₂ hf).2⟩
  exact ⟨fun C hC => (hS.1 C).2 (h.isSeparable_obj hC), one', two', fun C D M N f g η hη =>
    (hS.2.2.2 C D M N f g η).2 ⟨two' C D M N f (h₃ hη).1, two' C D M N g (h₃ hη).2⟩⟩

end Cells

variable {T : SubThreeCat k}

/-- Every object of a fully dualizable sub-3-category of the 3-category of finite tensor
categories over a perfect field is a separable tensor category. -/
theorem IsFullyDualizable.isSeparable_obj [PerfectField k] (hT : T.IsFullyDualizable)
    {C : FinTensorCat.{w, w, w + 1} k} (hC : T.obj C) : IsSeparable k C.carrier :=
  Cells.isSeparable_obj hT hC

end SubThreeCat

end TensorCat
