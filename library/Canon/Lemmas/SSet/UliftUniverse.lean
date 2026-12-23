import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.Logic.Small.Basic

/-!
# Simplicial sets in a larger universe

Lifting simplicial sets from a universe `u` to a universe `max u v` is fully faithful, commutes
with products, standard simplices and their subcomplexes, and reaches every simplicial set whose
sets of simplices are `u`-small.  So an extension property along a boundary, a horn or any lifted
map holds in the one universe exactly when it holds in the other.

## Main definitions

* `SSet.Ulift.fullyFaithful`, `SSet.Ulift.tensorIso`, `SSet.Ulift.simplexIso`,
  `SSet.Ulift.subcomplexArrowIso`.

## Main results

* `SSet.Ulift.forall_exists_extension_iff`: extension properties along lifted maps.
* `SSet.Ulift.quasicategory_iff`, `SSet.Ulift.kanComplex_iff`.
* `SSet.Ulift.exists_iso`: a simplicial set with small sets of simplices is a lifted one.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet.Ulift

/-- Lifting simplicial sets to a larger universe is fully faithful. -/
def fullyFaithful : (uliftFunctor.{v, u}).FullyFaithful :=
  fullyFaithfulULiftFunctor.{v, u}.whiskeringRight SimplexCategoryᵒᵖ

/-- Lifting commutes with products. -/
def tensorIso (X Y : SSet.{u}) :
    uliftFunctor.{v}.obj (X ⊗ Y) ≅ uliftFunctor.{v}.obj X ⊗ uliftFunctor.{v}.obj Y :=
  NatIso.ofComponents fun _ ↦ Equiv.toIso
    { toFun z := (⟨z.down.1⟩, ⟨z.down.2⟩)
      invFun z := ⟨(z.1.down, z.2.down)⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The lifted standard simplex is the standard simplex of the larger universe. -/
def simplexIso (n : SimplexCategory) :
    uliftFunctor.{v, u}.obj (stdSimplex.obj n) ≅ stdSimplex.{max u v}.obj n :=
  NatIso.ofComponents fun _ ↦ Equiv.toIso
    (Equiv.ulift.trans (stdSimplex.objEquiv.trans stdSimplex.objEquiv.symm))

/-- Maps out of lifted standard simplices are lifted simplices. -/
lemma yonedaEquiv_simplexIso_inv_map {X : SSet.{u}} {n : SimplexCategory}
    (f : stdSimplex.obj n ⟶ X) :
    yonedaEquiv ((simplexIso.{v} n).inv ≫ uliftFunctor.{v}.map f) = ⟨yonedaEquiv f⟩ :=
  rfl

/-- A subcomplex in a larger universe. -/
def subcomplexIso {X : SSet.{u}} {X' : SSet.{max u v}} (e : uliftFunctor.{v}.obj X ≅ X')
    (A : X.Subcomplex) (A' : X'.Subcomplex)
    (h : ∀ m (x : X.obj m), x ∈ A.obj m ↔ e.hom.app m ⟨x⟩ ∈ A'.obj m) :
    uliftFunctor.{v}.obj (A : SSet.{u}) ≅ (A' : SSet.{max u v}) :=
  NatIso.ofComponents
    (fun m ↦ Equiv.toIso
      { toFun x := ⟨e.hom.app m ⟨x.down.1⟩, (h m _).1 x.down.2⟩
        invFun x := ⟨⟨(e.inv.app m x.1).down, (h m _).2 (by
          convert x.2 using 1
          exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id m) x.1)⟩⟩
        left_inv x := ULift.ext _ _ (Subtype.ext (congrArg ULift.down
          (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id m) ⟨x.down.1⟩)))
        right_inv x := Subtype.ext
          (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id m) x.1) })
    fun g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
      (NatTrans.naturality_apply e.hom g ⟨x.down.1⟩)

/-- The inclusion of a subcomplex in a larger universe. -/
def subcomplexArrowIso {X : SSet.{u}} {X' : SSet.{max u v}} (e : uliftFunctor.{v}.obj X ≅ X')
    (A : X.Subcomplex) (A' : X'.Subcomplex)
    (h : ∀ m (x : X.obj m), x ∈ A.obj m ↔ e.hom.app m ⟨x⟩ ∈ A'.obj m) :
    Arrow.mk (uliftFunctor.{v}.map A.ι) ≅ Arrow.mk A'.ι :=
  Arrow.isoMk (subcomplexIso e A A' h) e rfl

/-- A horn inclusion in a larger universe. -/
def hornArrowIso {n : ℕ} (i : Fin (n + 1)) :
    Arrow.mk (uliftFunctor.{v, u}.map Λ[n, i].ι) ≅ Arrow.mk Λ[n, i].ι :=
  subcomplexArrowIso (simplexIso.{v} ⦋n⦌) _ _ fun _ _ ↦ Iff.rfl

/-- A boundary inclusion in a larger universe. -/
def boundaryArrowIso (n : ℕ) :
    Arrow.mk (uliftFunctor.{v, u}.map ∂Δ[n].ι) ≅ Arrow.mk ∂Δ[n].ι :=
  subcomplexArrowIso (simplexIso.{v} ⦋n⦌) _ _ fun _ _ ↦ Iff.rfl

/-- All maps out of `A` extend along `i` into a simplicial set exactly when all maps out of a
lift of `A` extend along a lift of `i` into its lift. -/
lemma forall_exists_extension_iff {A B X : SSet.{u}} {i : A ⟶ B} {A' B' : SSet.{max u v}}
    {i' : A' ⟶ B'} (e : Arrow.mk (uliftFunctor.{v}.map i) ≅ Arrow.mk i') :
    (∀ f : A' ⟶ uliftFunctor.{v}.obj X, ∃ g, f = i' ≫ g) ↔ ∀ f : A ⟶ X, ∃ g, f = i ≫ g := by
  have w : e.hom.left ≫ i' = uliftFunctor.{v}.map i ≫ e.hom.right := Arrow.w e.hom
  constructor
  · intro h f
    obtain ⟨g, hg⟩ := h (e.inv.left ≫ uliftFunctor.{v}.map f)
    refine ⟨fullyFaithful.preimage (e.hom.right ≫ g), fullyFaithful.map_injective ?_⟩
    rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, ← Category.assoc, ← w,
      Category.assoc, ← hg]
    simp
  · intro h f
    obtain ⟨g, hg⟩ := h (fullyFaithful.preimage (e.hom.left ≫ f))
    refine ⟨e.inv.right ≫ uliftFunctor.{v}.map g, ?_⟩
    have hg' := congrArg (fun k => uliftFunctor.{v}.map k) hg
    simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage] at hg'
    have w' : e.inv.left ≫ uliftFunctor.{v}.map i = i' ≫ e.inv.right := Arrow.w e.inv
    rw [← reassoc_of% w', ← hg']
    simp

/-- A simplicial set is a quasicategory exactly when its lift is one. -/
theorem quasicategory_iff (X : SSet.{u}) :
    Quasicategory (uliftFunctor.{v}.obj X) ↔ Quasicategory X := by
  have key : ∀ {n : ℕ} (i : Fin (n + 3)), _ := fun {n} i ↦
    forall_exists_extension_iff (X := X) (hornArrowIso.{v} i)
  constructor
  · exact fun h ↦ ⟨fun n i σ₀ h0 hn ↦ (key i).1 (fun f ↦ h.hornFilling' f h0 hn) σ₀⟩
  · exact fun h ↦ ⟨fun n i σ₀ h0 hn ↦ (key i).2 (fun f ↦ h.hornFilling' f h0 hn) σ₀⟩

instance (X : SSet.{u}) [Quasicategory X] : Quasicategory (uliftFunctor.{v}.obj X) :=
  (quasicategory_iff X).2 inferInstance

/-- A simplicial set in which every horn has a filler is a Kan complex. -/
lemma kanComplex_of_exists_filler {X : SSet.{u}}
    (h : ∀ (n : ℕ) (i : Fin (n + 2)) (f : (Λ[n + 1, i] : SSet.{u}) ⟶ X),
      ∃ g, f = Λ[n + 1, i].ι ≫ g) :
    KanComplex X := by
  refine KanComplex.iff.2 fun n i f hf ↦ ?_
  obtain ⟨σ, hσ⟩ := h n i hf.desc
  exact ⟨σ, fun j hj ↦ by rw [← hf.ι_desc j hj, hσ, horn.ι_ι_assoc]⟩

/-- A simplicial set is a Kan complex exactly when its lift is one. -/
theorem kanComplex_iff (X : SSet.{u}) :
    KanComplex (uliftFunctor.{v}.obj X) ↔ KanComplex X := by
  have key : ∀ {n : ℕ} (i : Fin (n + 2)), _ := fun {n} i ↦
    forall_exists_extension_iff (X := X) (hornArrowIso.{v} i)
  constructor
  · exact fun h ↦ kanComplex_of_exists_filler fun n i f ↦
      (key i).1 (fun f ↦ KanComplex.hornFilling f) f
  · exact fun h ↦ kanComplex_of_exists_filler fun n i f ↦
      (key i).2 (fun f ↦ KanComplex.hornFilling f) f

/-- A simplicial set whose sets of simplices are small is a lifted one. -/
theorem exists_iso (A : SSet.{max u v}) [∀ m, Small.{u} (A.obj m)] :
    ∃ K : SSet.{u}, Nonempty (uliftFunctor.{v}.obj K ≅ A) := by
  let K : SSet.{u} :=
    { obj m := Shrink.{u} (A.obj m)
      map φ := ↾fun x ↦ equivShrink _ (A.map φ ((equivShrink _).symm x))
      map_id m := ConcreteCategory.hom_ext _ _ fun x ↦ by simp
      map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun x ↦ by simp }
  exact ⟨K, ⟨NatIso.ofComponents
    (fun m ↦ (Equiv.ulift.trans (equivShrink (A.obj m)).symm).toIso)
    fun φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (equivShrink _).symm_apply_apply _⟩⟩

/-- Lifting keeps the sets of simplices small and reflects this. -/
lemma small_obj_iff (X : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    Small.{w} ((uliftFunctor.{v}.obj X).obj m) ↔ Small.{w} (X.obj m) :=
  small_congr Equiv.ulift

end SSet.Ulift
