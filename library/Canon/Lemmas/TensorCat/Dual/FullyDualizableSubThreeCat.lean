/-
The objects and the 1-morphisms of a fully dualizable sub-3-category of the 3-category of
finite tensor categories are semisimple.
-/
import Canon.Lemmas.TensorCat.Dual.ZigzagSemisimple
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.TensorCat.TC.Subcategory

/-!
# Fully dualizable sub-3-categories consist of semisimple categories

Let `T` be a fully dualizable sub-3-category of the 3-category of finite tensor categories
over a perfect field: its objects have duals in `T`, and its 1-morphisms and 2-morphisms
have left and right adjoints in `T`.

* `TensorCat.SubThreeCat.IsFullyDualizable.projective_obj`: a 2-morphism of `T` takes
  projective objects to projective objects, because it has a right adjoint, which is right
  exact.
* `TensorCat.SubThreeCat.IsFullyDualizable.isSemisimple_obj`: every object of `T` is a
  semisimple category. The evaluation and the coevaluation of a dual have adjoints in `T`
  whose units take the unit object of `Vect` to projective objects, which is what
  `TensorCat.FinTensorCat.isSemisimple_of_zigzag_of_projective` asks.
* `TensorCat.SubThreeCat.IsFullyDualizable.isSemisimple_one`: every 1-morphism `M` of `T`,
  from `A` to `B`, is a semisimple category. It has a left adjoint `N` in `T`; the unit of
  `N ⊣ M` takes the unit object of `B`, projective because `B` is semisimple, to a projective
  object, and then every object of `M` is projective
  (`TensorCat.FinBimodCat.Adjunction.projective_right`).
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

/-- In classes of cells with duals and adjoints, a 2-morphism takes projective objects to
projective objects: it has a right adjoint, which is right exact. -/
theorem IsFullyDualizable.Cells.projective_obj (h : IsFullyDualizable.Cells obj one two three)
    {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f : M ⟶ N} (hf : two f)
    {m : M.carrier} (hm : Projective m) : Projective (f.toFunctor.obj m) := by
  obtain ⟨g, a, -, -, -⟩ := (h.2.2 C D M N f hf).1
  exact FinBimodCat.projective_obj_of_adjunction a hm

/-- In classes of cells with duals and adjoints, every object is a semisimple category. -/
theorem IsFullyDualizable.Cells.isSemisimple_obj [PerfectField k]
    (h : IsFullyDualizable.Cells obj one two three) {C : FinTensorCat.{w, w, w + 1} k}
    (hC : obj C) : IsSemisimple C.carrier := by
  obtain ⟨D, d, -, hev, hcoev⟩ := h.1 C hC
  obtain ⟨-, L, adj, -, hu, -⟩ := h.2.1 _ _ d.ev hev
  obtain ⟨⟨Rc, adjc, -, huc, -⟩, -⟩ := h.2.1 _ _ d.coev hcoev
  exact FinTensorCat.isSemisimple_of_zigzag_of_projective adj
    (h.projective_obj hu (FinTensorCat.projective_tensorUnit_vect k)) adjc
    (h.projective_obj huc (FinTensorCat.projective_tensorUnit_vect k)) d.zigzag

/-- In classes of cells with duals and adjoints, every 1-morphism whose target is one of the
objects is a semisimple category. -/
theorem IsFullyDualizable.Cells.isSemisimple_one [PerfectField k]
    (h : IsFullyDualizable.Cells obj one two three) {A B : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A B} (hM : one M) (hobj : obj B) : IsSemisimple M.carrier := by
  have hB : IsSemisimple B.carrier := h.isSemisimple_obj hobj
  obtain ⟨-, N, a, -, hu, -⟩ := h.2.1 A B M hM
  have h1 : Projective (𝟙_ B.carrier) :=
    ⟨fun f e _ => by
      obtain ⟨⟨s, hs⟩⟩ :=
        (IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k e).exists_splitEpi
      exact ⟨f ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩⟩
  exact IsFiniteAbelian.isSemisimple_of_forall_projective k _
    (a.projective_right (h.projective_obj hu h1))

end Cells

variable {T : SubThreeCat k}

/-- A 2-morphism of a fully dualizable sub-3-category takes projective objects to projective
objects: it has a right adjoint, which is right exact. -/
theorem IsFullyDualizable.projective_obj (hT : T.IsFullyDualizable)
    {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f : M ⟶ N} (hf : T.two f)
    {m : M.carrier} (hm : Projective m) : Projective (f.toFunctor.obj m) :=
  Cells.projective_obj hT hf hm

/-- Every object of a fully dualizable sub-3-category of the 3-category of finite tensor
categories over a perfect field is a semisimple category. -/
theorem IsFullyDualizable.isSemisimple_obj [PerfectField k] (hT : T.IsFullyDualizable)
    {C : FinTensorCat.{w, w, w + 1} k} (hC : T.obj C) : IsSemisimple C.carrier :=
  Cells.isSemisimple_obj hT hC

/-- Every 1-morphism of a fully dualizable sub-3-category of the 3-category of finite tensor
categories over a perfect field is a semisimple category. -/
theorem IsFullyDualizable.isSemisimple_one [PerfectField k] (hT : T.IsFullyDualizable)
    {A B : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A B} (hM : T.one M) :
    IsSemisimple M.carrier :=
  Cells.isSemisimple_one hT hM (T.obj_target hM)

end SubThreeCat

end TensorCat
