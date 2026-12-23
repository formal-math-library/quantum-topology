import Canon.Lemmas.InfinityCat.OrderedActionFunctor
import Canon.Models.FurtherNotions.InfinityCat.PowerSets.OperadMap
import Canon.Models.FoundationalLemmas.LeftModule.ActionModule
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Subsets of the families of a monoid action

For a monoid `P` that acts on a set `X`, a family of subsets of the members of `(P, …, P, X)` is a
family of subsets of `P` with a subset of `X`.  Its image under a morphism multiplies the subsets of
`P` and lets them act on the subset of `X`, as in the bar construction of the action of the ordered
monoid of the subsets of `P` on the subsets of `X`.

## Main definitions and results

* `InfinityCat.PowerSets.mem_segProd_iff`: the elements of an ordered product of subsets.
* `InfinityCat.PowerSets.split`: a family of subsets, as subsets of `P` and one of `X`.
* `InfinityCat.PowerSets.split_imageFamily`: images are products and actions of subsets.
-/

open CategoryTheory Opposite FoundationalLemmas.MonoidAction InfinityCat.MonoidBar
open scoped Pointwise

noncomputable section

namespace InfinityCat.PowerSets

variable {P X : Type} [Monoid P] [MulAction P X]

/-- The elements of an ordered product of subsets are the products of elements. -/
theorem mem_segProd_iff {k : ℕ} (s : Fin k → Set P) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) (m : P) :
    m ∈ segProd s a b ↔ ∃ g : ℕ → P, (∀ i : Fin k, a ≤ i → (i : ℕ) < b → g i ∈ s i) ∧
      intervalProd g a b = m := by
  induction b, hab using Nat.le_induction generalizing m with
  | base =>
    rw [segProd_self, Set.mem_one]
    exact ⟨fun h => ⟨fun _ => 1, fun i h₁ h₂ => absurd h₂ h₁.not_gt,
      (intervalProd_self _ _).trans h.symm⟩, fun ⟨g, _, h⟩ => h.symm.trans (intervalProd_self _ _)⟩
  | succ b hab ih =>
    rw [← segProd_mul s hab (Nat.le_succ b), segProd_succ s b hb, Set.mem_mul]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (ih (Nat.le_of_succ_le hb) x).1 hx
      refine ⟨Function.update g b y, fun i h₁ h₂ => ?_, ?_⟩
      · rcases (Nat.le_of_lt_succ h₂).lt_or_eq with h | h
        · rw [Function.update_of_ne h.ne]
          exact hg i h₁ h
        · obtain rfl : i = ⟨b, hb⟩ := Fin.ext h
          rw [Function.update_self]
          exact hy
      · rw [← intervalProd_mul _ hab (Nat.le_succ b), intervalProd_succ_self, Function.update_self]
        exact congrArg (· * y) (intervalProd_congr fun i _ h => Function.update_of_ne h.ne _ _)
    · rintro ⟨g, hg, rfl⟩
      exact ⟨_, (ih (Nat.le_of_succ_le hb) _).2 ⟨g, fun i h₁ h₂ => hg i h₁ (Nat.lt_succ_of_lt h₂),
        rfl⟩, g b, hg ⟨b, hb⟩ hab (Nat.lt_succ_self b), by
          rw [← intervalProd_mul _ hab (Nat.le_succ b), intervalProd_succ_self]⟩

variable (P X) in
/-- The families of subsets of the members of `(P, …, P, X)`. -/
abbrev Families (x : (DeltaN.{1} 1)ᵒᵖ) : Type :=
  ∀ i : Fin ((actionFam P X).obj x).card, Set (((actionFam P X).obj x).mem i)

/-- The cell of a member before the marked one. -/
abbrev plainCell (x : (DeltaN.{1} 1)ᵒᵖ) (l : Fin (len x)) :
    Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj x)).card :=
  cell _ l (Nat.lt_succ_of_lt l.2)

/-- A member lies before the marked one or is the marked one. -/
theorem lt_or_eq_markedCell (x : (DeltaN.{1} 1)ᵒᵖ)
    (i : Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj x)).card) :
    (i : ℕ) < len x ∨ i = markedCell x :=
  (Nat.le_of_lt_succ (cell_lt i)).lt_or_eq.imp_right Fin.ext

/-- A family of subsets, as subsets of `P` and one of `X`. -/
def split (x : (DeltaN.{1} 1)ᵒᵖ) : Families P X x ≃ (Fin (len x) → Set P) × Set X where
  toFun s := (fun l => {m | ∃ t ∈ s (plainCell x l), t.1 l.2 = m},
    {a | ∃ t ∈ s (markedCell x), t.2 rfl = a})
  invFun y i := {t | (∀ h, t.1 h ∈ y.1 ⟨i, h⟩) ∧ ∀ h, t.2 h ∈ y.2}
  left_inv s := by
    funext i
    ext t
    rcases lt_or_eq_markedCell x i with h | rfl
    · constructor
      · rintro ⟨ht, -⟩
        obtain ⟨t', ht', e⟩ := ht h
        exact (slotEquivFactor h).injective e ▸ ht'
      · exact fun ht => ⟨fun _ => ⟨t, ht, rfl⟩, fun h' => absurd h' h.ne⟩
    · constructor
      · rintro ⟨-, ht⟩
        obtain ⟨t', ht', e⟩ := ht rfl
        exact (slotEquivElement (len x)).injective e ▸ ht'
      · exact fun ht => ⟨fun h => absurd h (lt_irrefl _), fun _ => ⟨t, ht, rfl⟩⟩
  right_inv y := by
    refine Prod.ext (funext fun l => Set.ext fun m => ⟨?_, fun hm => ?_⟩)
      (Set.ext fun a => ⟨?_, fun ha => ?_⟩)
    · rintro ⟨t, ⟨ht, -⟩, rfl⟩
      exact ht l.2
    · exact ⟨(slotEquivFactor l.2).symm m, ⟨fun _ => hm, fun h => absurd h l.2.ne⟩, rfl⟩
    · rintro ⟨t, ⟨-, ht⟩, rfl⟩
      exact ht rfl
    · exact ⟨(slotEquivElement (len x)).symm a, ⟨fun h => absurd h (lt_irrefl _), fun _ => ha⟩, rfl⟩

/-- Larger families have larger subsets. -/
theorem monotone_split (x : (DeltaN.{1} 1)ᵒᵖ) : Monotone (split (P := P) (X := X) x) :=
  fun _ _ h => ⟨fun _ _ ⟨t, ht, e⟩ => ⟨t, h _ ht, e⟩, fun _ ⟨t, ht, e⟩ => ⟨t, h _ ht, e⟩⟩

/-- Larger subsets come from larger families. -/
theorem monotone_split_symm (x : (DeltaN.{1} 1)ᵒᵖ) : Monotone (split (P := P) (X := X) x).symm :=
  fun _ _ h _ _ ht => ⟨fun h' => h.1 _ (ht.1 h'), fun h' => h.2 (ht.2 h')⟩

variable {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y) (s : Families P X x)

/-- The images of the families of subsets. -/
def imageFamily : Families P X y :=
  fun j => image ((actionFam P X).map f) j fun i => s i.1

/-- Factors in given subsets and an element of the marked one come from members of the subsets. -/
theorem exists_slots {j : Fin ((actionFam P X).obj y).card} {g : ℕ → P}
    {r : (DeltaN.cut 1).map (marked f) (markedCell x) = some j → X}
    (hg : ∀ i : Fin (len x), (DeltaN.cut 1).map (marked f) (plainCell x i) =
      some j → g i ∈ (split x s).1 i) (hr : ∀ hi, r hi ∈ (split x s).2) :
    ∃ t : ∀ i, (DeltaN.cut 1).map (marked f) i = some j → Slot P X (len x) i,
      (∀ i hi, t i hi ∈ s i) ∧ (∀ i hi h, (t i hi).1 h = g i) ∧
        ∀ hi, (t (markedCell x) hi).2 rfl = r hi := by
  have key : ∀ i (hi : (DeltaN.cut 1).map (marked f) i = some j), ∃ t ∈ s i,
      (∀ h, t.1 h = g i) ∧ ∀ (h : i = markedCell x), t.2 (congrArg Fin.val h) = r (h ▸ hi) := by
    intro i hi
    rcases lt_or_eq_markedCell x i with h | rfl
    · obtain ⟨t, ht, e⟩ := hg ⟨i, h⟩ hi
      exact ⟨t, ht, fun _ => e, fun h' => absurd (congrArg Fin.val h') h.ne⟩
    · obtain ⟨t, ht, e⟩ := hr hi
      exact ⟨t, ht, fun h => absurd h (lt_irrefl _), fun _ => e⟩
  choose t ht h₁ h₂ using key
  exact ⟨t, ht, h₁, fun hi => h₂ _ hi rfl⟩

/-- The members that go to a member before the marked one. -/
theorem cut_plainCell_iff (i : Fin (len x)) (l : Fin (len y)) :
    (DeltaN.cut 1).map (marked f) (plainCell x i) = some (plainCell y l) ↔
      vert f l ≤ i ∧ (i : ℕ) < vert f (l + 1) := by
  refine (cut_map_eq_some_iff' _ _ _).trans ?_
  change vert (marked f) l ≤ i ∧ (i : ℕ) < vert (marked f) (l + 1) ↔ _
  rw [vert_marked f l.2.le, vert_marked f l.2]

/-- The members that go to the marked one. -/
theorem cut_plainCell_marked_iff (i : Fin (len x)) :
    (DeltaN.cut 1).map (marked f) (plainCell x i) = some (markedCell y) ↔
      vert f (len y) ≤ i := by
  refine (cut_map_eq_some_iff' _ _ _).trans ?_
  change vert (marked f) (len y) ≤ i ∧ (i : ℕ) < vert (marked f) (len y + 1) ↔ _
  rw [vert_marked f le_rfl, vert_marked_last]
  exact and_iff_left (Nat.lt_succ_of_lt i.2)

/-- **Images are products and actions of subsets.** -/
theorem split_imageFamily :
    split y (imageFamily f s) = OrderedAction.actMap (f.unop 0).toOrderHom (split x s) := by
  have hv : ∀ l : Fin (len y + 1), ((f.unop 0).toOrderHom l : ℕ) = vert f l := fun l =>
    (vert_eq f l).symm
  refine Prod.ext (funext fun l => Set.ext fun m => ?_) (Set.ext fun a => ?_)
  · refine Iff.trans ?_ (mem_segProd_iff (split x s).1
      (Fin.le_def.1 ((f.unop 0).toOrderHom.monotone l.castSucc_lt_succ.le)) (Fin.is_le _) m).symm
    rw [hv, hv]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨slotFactor f (plainCell y l) t, fun i h₁ h₂ => ?_, rfl⟩
      have hi := (cut_plainCell_iff f i l).2 ⟨h₁, h₂⟩
      exact (slotFactor_eq f _ t (plainCell x i) i.2 hi).symm ▸ ⟨_, ht _ hi, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨t, ht, h, -⟩ := exists_slots f s (j := plainCell y l) (g := g)
        (r := fun hi => absurd (congrArg Fin.val (Option.some.inj
          ((cut_marked_markedCell f).symm.trans hi))) l.2.ne')
        (fun i hi => hg i ((cut_plainCell_iff f i l).1 hi).1 ((cut_plainCell_iff f i l).1 hi).2)
        fun hi => absurd (congrArg Fin.val (Option.some.inj
          ((cut_marked_markedCell f).symm.trans hi))) l.2.ne'
      refine ⟨_, ⟨t, ht, rfl⟩, intervalProd_congr fun i h₁ h₂ => ?_⟩
      have hi' : i < len x := h₂.trans_le (vert_le f _)
      have hi := (cut_plainCell_iff f ⟨i, hi'⟩ l).2 ⟨h₁, h₂⟩
      exact (slotFactor_eq f _ t (plainCell x ⟨i, hi'⟩) hi' hi).trans (h _ hi hi')
  · refine Iff.trans ?_ Set.mem_smul.symm
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨_, (mem_segProd_iff (split x s).1 (Fin.is_le _) le_rfl _).2
        ⟨slotFactor f (markedCell y) t, fun i h₁ _ => ?_, rfl⟩, _,
          ⟨_, ht _ (cut_marked_markedCell f), rfl⟩, ?_⟩
      · have hi := (cut_plainCell_marked_iff f i).2 ((hv _).symm.trans_le h₁)
        exact (slotFactor_eq f _ t (plainCell x i) i.2 hi).symm ▸ ⟨_, ht _ hi, rfl⟩
      · rw [hv]
        rfl
    · rintro ⟨_, hm, r, hr, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (mem_segProd_iff (split x s).1 (Fin.is_le _) le_rfl _).1 hm
      obtain ⟨t, ht, h, h'⟩ := exists_slots f s (j := markedCell y) (g := g) (r := fun _ => r)
        (fun i hi => hg i ((hv _).trans_le ((cut_plainCell_marked_iff f i).1 hi)) i.2) fun _ => hr
      refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
      rw [hv]
      refine congrArg₂ (· • ·) (intervalProd_congr fun i h₁ h₂ => ?_) (h' _)
      have hi := (cut_plainCell_marked_iff f ⟨i, h₂⟩).2 h₁
      exact (slotFactor_eq f _ t (plainCell x ⟨i, h₂⟩) h₂ hi).trans (h _ hi h₂)

/-- Leaving out the marked member leaves out the subset of `X`. -/
theorem image_forgetX (l : Fin (len x)) :
    image ((forgetX P X).app x) (cell x l l.2) (fun i => s i.1) = (split x s).1 l := by
  refine Set.ext fun m => ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ht (plainCell x l) ((cut_skipMarked_eq_some_iff x _ _).2 rfl), rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have h : ∀ i, ((forgetX P X).app x).index i = some (cell x l l.2) → i = plainCell x l :=
      fun i hi => Fin.ext ((cut_skipMarked_eq_some_iff x i _).1 hi)
    refine ⟨fun i hi => h i hi ▸ t, fun i hi => ?_, rfl⟩
    obtain rfl := h i hi
    exact ht

/-- Images of families of subsets of a monoid are products of subsets. -/
theorem image_monoidFam (u : Fin ((monoidFam P).obj x).card → Set P) (l : Fin (len y)) :
    image ((monoidFam P).map f) (cell y l l.2) (fun i => u i.1) =
      barMap (f.unop 0).toOrderHom (fun l => u (cell x l l.2)) l := by
  let s : Families P P x := (split x).symm (fun l => u (cell x l l.2), ∅)
  have hu : u = fun c => image ((forgetX P P).app x) c fun i => s i.1 := funext fun c =>
    ((image_forgetX s ⟨c, cell_lt c⟩).trans
      (congrFun (congrArg Prod.fst ((split x).apply_symm_apply _)) _)).symm
  have key : ∀ {g g' : (actionFam P P).obj x ⟶ (monoidFam P).obj y}, g = g' → ∀ c,
      image g c (fun i => s i.1) = image g' c fun i => s i.1 := by
    rintro _ _ rfl _
    rfl
  have h := (image_forgetX (imageFamily f s) l).trans (congrFun (congrArg Prod.fst
    ((split_imageFamily f s).trans (congrArg _ ((split x).apply_symm_apply _)))) l)
  refine Eq.trans ?_ h
  rw [hu]
  exact (image_comp _ _ _ _).symm.trans ((key ((forgetX P P).naturality f).symm _).trans
    (image_comp _ _ _ _))

end InfinityCat.PowerSets
