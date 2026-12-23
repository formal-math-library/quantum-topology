import Canon.Lemmas.BraidRep.Basic
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Maps of negative degree between products of coordinate objects

In a triangulated monoidal category let `C I` be objects for the finite sets `I` of coordinates,
such that `C I` is the cofibre of a map from the unit to `C (insert i I)`.  If there are no maps of
negative degree from the powers of the largest object to those of the smallest one, then there are
none between any objects built from products of these objects.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.BuiltFrom`: the objects that are built from products.
* `SatakeTheory.CoarseFunctor.BuiltFrom.noNegativeMaps`: maps of negative degree vanish.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidRep Pretriangulated

namespace SatakeTheory.CoarseFunctor

variable {D : Type u} [Category.{v} D] [HasShift D ℤ]

/-- There are no maps of negative degree. -/
def NoNegativeMaps [HasZeroMorphisms D] (X Y : D) : Prop :=
  ∀ n : ℤ, 0 < n → ∀ f : X⟦n⟧ ⟶ Y, f = 0

namespace NoNegativeMaps

section

variable [HasZeroMorphisms D]

theorem of_retract {X X' Y Y' : D} (r : Retract X' X) (s : Retract Y' Y) (h : NoNegativeMaps X Y) :
    NoNegativeMaps X' Y' := fun n hn f => by
  have h₁ : f = r.i⟦n⟧' ≫ (r.r⟦n⟧' ≫ f ≫ s.i) ≫ s.r := by
    simp [← Functor.map_comp_assoc]
  rw [h₁, h n hn (r.r⟦n⟧' ≫ f ≫ s.i), zero_comp, comp_zero]

theorem of_iso {X X' Y Y' : D} (e : X' ≅ X) (e' : Y' ≅ Y) (h : NoNegativeMaps X Y) :
    NoNegativeMaps X' Y' :=
  h.of_retract (Retract.ofIso e) (Retract.ofIso e')

theorem shift {X Y : D} (h : NoNegativeMaps X Y) : NoNegativeMaps (X⟦(1 : ℤ)⟧) Y :=
  fun n hn f => by
    rw [← cancel_epi ((shiftFunctorAdd D 1 n).hom.app X), comp_zero]
    exact h (1 + n) (by omega) _

end

variable [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {T : Triangle D} (hT : T ∈ distTriang D) {W : D}
include hT

theorem of_triangle_left (h₁ : NoNegativeMaps T.obj₁ W) (h₃ : NoNegativeMaps T.obj₃ W) :
    NoNegativeMaps T.obj₂ W := fun n hn f => by
  obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ (Triangle.shift_distinguished T hT n) f (h₁ n hn _)
  exact (congrArg _ (h₃ n hn g)).trans comp_zero

theorem of_triangle_right (h₁ : NoNegativeMaps W T.obj₁) (h₃ : NoNegativeMaps W T.obj₃) :
    NoNegativeMaps W T.obj₂ := fun n hn f => by
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ hT f (h₃ n hn _)
  rw [h₁ n hn g, zero_comp]

end NoNegativeMaps

variable [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [MonoidalCategory D]

/-- The objects that are built from the products of the members of a family by retracts and
extensions. -/
inductive BuiltFrom {κ : Type*} (C : κ → D) : ObjectProperty D
  | unit : BuiltFrom C (𝟙_ D)
  | tensor (a : κ) {X : D} : BuiltFrom C X → BuiltFrom C (C a ⊗ X)
  | retract {X Y : D} : Retract X Y → BuiltFrom C Y → BuiltFrom C X
  | extension {T : Triangle D} : T ∈ distTriang D → BuiltFrom C T.obj₁ → BuiltFrom C T.obj₃ →
      BuiltFrom C T.obj₂

namespace BuiltFrom

variable [BraidedCategory D] [∀ M : D, (tensorRight M).CommShift ℤ]
  [∀ M : D, (tensorRight M).IsTriangulated] {ι : Type*} [DecidableEq ι] {C : Finset ι → D}
  (hC : ∀ i I, i ∉ I → ∃ (f : 𝟙_ D ⟶ C (insert i I)) (g : C (insert i I) ⟶ C I)
    (h : C I ⟶ (𝟙_ D)⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang D)

/-- One more factor of a power. -/
def tensorPowSuccIso (A X : D) (n : ℕ) : (A ⊗ X) ⊗ tensorPow A n ≅ X ⊗ tensorPow A (n + 1) :=
  whiskerRightIso (β_ A X) _ ≪≫ α_ X A (tensorPow A n)

include hC

theorem noNegativeMaps_tensor_left [Fintype ι] {X W : D}
    (h : ∀ a, NoNegativeMaps (X ⊗ tensorPow (C Finset.univ) a) W) (I : Finset ι) (a : ℕ) :
    NoNegativeMaps ((C I ⊗ X) ⊗ tensorPow (C Finset.univ) a) W := by
  induction hn : (Finset.univ \ I).card generalizing I with
  | zero =>
    obtain rfl : I = Finset.univ := by
      rwa [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Finset.univ_subset_iff] at hn
    exact (h (a + 1)).of_iso (tensorPowSuccIso _ _ _) (Iso.refl _)
  | succ n ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (n.succ_pos.trans_eq hn.symm)
    have hi := (Finset.mem_sdiff.1 hi).2
    obtain ⟨u, v, w, hT⟩ := hC i I hi
    let F := tensorRight (tensorPow (C Finset.univ) a)
    refine NoNegativeMaps.of_triangle_left (F.map_distinguished _
      ((tensorRight X).map_distinguished _ (rot_of_distTriang _ hT))) (ih (insert i I) ?_)
        ((h a).shift.of_iso (F.mapIso (((tensorRight X).commShiftIso (1 : ℤ)).app (𝟙_ D) ≪≫
          (shiftFunctor D (1 : ℤ)).mapIso (λ_ X)) ≪≫ (F.commShiftIso (1 : ℤ)).app X) (Iso.refl _))
    rw [Finset.sdiff_insert, Finset.card_erase_of_mem (by simpa using hi), hn, Nat.add_sub_cancel]

theorem noNegativeMaps_tensor_right {Y W : D} (h : ∀ b, NoNegativeMaps W (Y ⊗ tensorPow (C ∅) b))
    (I : Finset ι) (b : ℕ) : NoNegativeMaps W ((C I ⊗ Y) ⊗ tensorPow (C ∅) b) := by
  induction I using Finset.induction_on with
  | empty => exact (h (b + 1)).of_iso (Iso.refl _) (tensorPowSuccIso _ _ _)
  | @insert i I hi ih =>
    obtain ⟨u, v, w, hT⟩ := hC i I hi
    exact NoNegativeMaps.of_triangle_right ((tensorRight (tensorPow (C ∅) b)).map_distinguished _
      ((tensorRight Y).map_distinguished _ hT))
        ((h b).of_iso (Iso.refl _) (whiskerRightIso (λ_ Y) _)) ih

/-- **Maps of negative degree vanish.** -/
theorem noNegativeMaps [Fintype ι]
    (h : ∀ a b, NoNegativeMaps (tensorPow (C Finset.univ) a) (tensorPow (C ∅) b)) {X Y : D}
    (hX : BuiltFrom C X) (hY : BuiltFrom C Y) : NoNegativeMaps X Y := by
  suffices H : ∀ a b, NoNegativeMaps (X ⊗ tensorPow (C Finset.univ) a) (Y ⊗ tensorPow (C ∅) b) from
    (H 0 0).of_iso (ρ_ X).symm (ρ_ Y).symm
  induction hY with
  | unit =>
    intro a b
    induction hX generalizing a with
    | unit => exact (h a b).of_iso (λ_ _) (λ_ _)
    | tensor I _ ih => exact noNegativeMaps_tensor_left hC ih I a
    | retract r _ ih => exact (ih a).of_retract (r.map (tensorRight _)) (Retract.refl _)
    | @extension T hT _ _ ih₁ ih₃ =>
      exact NoNegativeMaps.of_triangle_left
        ((tensorRight (tensorPow (C Finset.univ) a)).map_distinguished T hT) (ih₁ a) (ih₃ a)
  | tensor I _ ih => exact fun a => noNegativeMaps_tensor_right hC (ih a) I
  | retract r _ ih => exact fun a b => (ih a b).of_retract (Retract.refl _) (r.map (tensorRight _))
  | @extension T hT _ _ ih₁ ih₃ =>
    exact fun a b => NoNegativeMaps.of_triangle_right
      ((tensorRight (tensorPow (C ∅) b)).map_distinguished T hT) (ih₁ a b) (ih₃ a b)

end BuiltFrom

end SatakeTheory.CoarseFunctor
