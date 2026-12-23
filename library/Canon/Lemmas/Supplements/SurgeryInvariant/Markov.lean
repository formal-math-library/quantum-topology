/-
The coloured invariant of a closed braid with one more strand that crosses the first one.
-/
import Canon.Lemmas.Supplements.SurgeryInvariant.Conjugation
import Canon.Lemmas.TensorCat.Ambidexterity.PartialTrace

/-!
# The Markov moves for coloured closed braids

A closed braid with one more strand on the left, which crosses the first strand once, is the same
link with one more curl in the component of the first strand.  The labels of the strands return to
themselves when this component has degree `1`.  The invariant is then multiplied by the scalar of
the curl of the colour, the partial trace of its self-braiding or of the inverse.

## Main definitions

* `Supplements.stabilise`: a word with one more strand.
* `Supplements.collapse`: the components of its closure as those of the closure of the word.
* `Supplements.curl`: the curls of an object of degree `1`.

## Main results

* `Supplements.colouredBraidTrace_stabilise`: one more strand multiplies the invariant by the
  scalar of a curl.
* `Supplements.scalarDim_mul_colouredBraidTrace_stabilise`: the same with the trace of the
  self-braiding over the dimension of the colour.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open ReshetikhinTuraev (Component)

universe w w' v u

noncomputable section

namespace Supplements

section Words

variable {n : ℕ}

/-- A word on `n` strands, on the last `n` of `n + 1` strands. -/
def shiftWord (w : List (Fin (n - 1) × Bool)) : List (Fin (n + 1 - 1) × Bool) :=
  w.map fun l => (⟨l.1.val + 1, by omega⟩, l.2)

/-- The word with one more strand on the left, which crosses the first one after the word. -/
def stabilise (e : Bool) (w : List (Fin (n + 1 - 1) × Bool)) : List (Fin (n + 1 + 1 - 1) × Bool) :=
  (⟨0, by omega⟩, e) :: shiftWord w

/-- A word on the last strands keeps the first position. -/
theorem strandPerm_shiftWord_zero (w : List (Fin (n + 1 - 1) × Bool)) :
    Braid.strandPerm (shiftWord w) 0 = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    refine Eq.trans (congrArg (Braid.strandPerm (shiftWord w)) ?_) ih
    exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])

/-- A word on the last strands permutes them as the word does. -/
theorem strandPerm_shiftWord_succ (w : List (Fin (n + 1 - 1) × Bool)) (a : Fin (n + 1)) :
    Braid.strandPerm (shiftWord w) a.succ = (Braid.strandPerm w a).succ := by
  induction w generalizing a with
  | nil => rfl
  | cons l w ih =>
    refine Eq.trans (congrArg (Braid.strandPerm (shiftWord w)) ?_)
      (ih (Braid.BraidGroup.adjSwap _ l.1 a))
    simp only [Braid.BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all

/-- The new strand goes where the first one went. -/
theorem strandPerm_stabilise_zero (e : Bool) (w : List (Fin (n + 1 - 1) × Bool)) :
    Braid.strandPerm (stabilise e w) 0 = (Braid.strandPerm w 0).succ := by
  refine Eq.trans (congrArg (Braid.strandPerm (shiftWord w)) ?_) (strandPerm_shiftWord_succ w 0)
  exact Equiv.swap_apply_left _ _

/-- The first of the old strands goes to the new position. -/
theorem strandPerm_stabilise_one (e : Bool) (w : List (Fin (n + 1 - 1) × Bool)) :
    Braid.strandPerm (stabilise e w) (Fin.succ 0) = 0 := by
  refine Eq.trans (congrArg (Braid.strandPerm (shiftWord w)) ?_) (strandPerm_shiftWord_zero w)
  exact Equiv.swap_apply_right _ _

/-- The other strands go where they went. -/
theorem strandPerm_stabilise_succ (e : Bool) (w : List (Fin (n + 1 - 1) × Bool))
    {a : Fin (n + 1)} (ha : a ≠ 0) :
    Braid.strandPerm (stabilise e w) a.succ = (Braid.strandPerm w a).succ := by
  refine Eq.trans (congrArg (Braid.strandPerm (shiftWord w)) ?_) (strandPerm_shiftWord_succ w a)
  exact Equiv.swap_apply_of_ne_of_ne (fun h => Nat.succ_ne_zero a.val (congrArg Fin.val h))
    fun h => ha (Fin.ext (Nat.succ_injective (congrArg Fin.val h)))

/-- A map that sends every step of a permutation into an orbit of another one sends its orbits into
orbits. -/
theorem sameCycle_map {α β : Type*} {p : Equiv.Perm α} {q : Equiv.Perm β} (f : α → β)
    (h : ∀ x, q.SameCycle (f x) (f (p x))) {a b : α} (hab : p.SameCycle a b) :
    q.SameCycle (f a) (f b) := by
  obtain ⟨i, rfl⟩ := hab
  induction i using Int.induction_on with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ i ih =>
    refine ih.trans ?_
    rw [add_comm, zpow_add, zpow_one]
    exact h _
  | pred i ih =>
    refine ih.trans (Equiv.Perm.SameCycle.symm ?_)
    have := h ((p ^ (-(i : ℤ) - 1)) a)
    rwa [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at this

/-- The component of the closure of a word that a component of the closure with one more strand
becomes: the new strand belongs to the component of the first one. -/
def collapse (e : Bool) (w : List (Fin (n + 1 - 1) × Bool)) :
    Component (stabilise e w) → Component w :=
  Quotient.map (Fin.cons 0 id : Fin (n + 1 + 1) → Fin (n + 1)) fun a b h => by
    refine sameCycle_map _ (fun x => ?_) h
    induction x using Fin.cases with
    | zero =>
      rw [strandPerm_stabilise_zero]
      exact ⟨1, rfl⟩
    | succ x =>
      obtain rfl | hx := eq_or_ne x 0
      · rw [strandPerm_stabilise_one]
        exact Equiv.Perm.SameCycle.refl _ _
      · rw [strandPerm_stabilise_succ e w hx]
        exact ⟨1, rfl⟩

/-- Different components stay different. -/
theorem collapse_injective (e : Bool) (w : List (Fin (n + 1 - 1) × Bool)) :
    Function.Injective (collapse e w) := by
  have h1 : (Braid.strandPerm (stabilise e w)).SameCycle (Fin.succ 0) 0 :=
    ⟨1, strandPerm_stabilise_one e w⟩
  have h2 : ∀ a : Fin (n + 1 + 1), (Braid.strandPerm (stabilise e w)).SameCycle
      (Fin.succ ((Fin.cons 0 id : Fin (n + 1 + 1) → Fin (n + 1)) a)) a := fun a => by
    induction a using Fin.cases with
    | zero => exact h1
    | succ a => exact Equiv.Perm.SameCycle.refl _ _
  intro a b h
  obtain ⟨a, rfl⟩ := Component.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Component.mk_surjective _ b
  refine (Component.mk_eq_mk_iff _ _ _).2 ((h2 a).symm.trans (Equiv.Perm.SameCycle.trans ?_ (h2 b)))
  refine sameCycle_map Fin.succ (fun x => ?_) ((Component.mk_eq_mk_iff w _ _).1 h)
  obtain rfl | hx := eq_or_ne x 0
  · rw [← strandPerm_stabilise_zero e w]
    exact h1.trans ⟨1, rfl⟩
  · rw [← strandPerm_stabilise_succ e w hx]
    exact ⟨1, rfl⟩

/-- The labels of the closure with one more strand, as labels of the closure without it. -/
theorem map_slotRow_stabilise {G : Type w'} (e : Bool) (w : List (Fin (n + 1 - 1) × Bool)) (a : G)
    (t : Fin (n + 1) → G) :
    (slotRow (stabilise e w) (Fin.cons a t : Fin (n + 1 + 1) → G)).map
        (Prod.map id (collapse e w)) = (a, Component.mk w 0) :: slotRow w t :=
  List.map_ofFn.trans List.ofFn_succ

end Words

section Rows

variable {G : Type w'} [Group G] {ι : Type} (d : ι → G) {n : ℕ}

/-- A word on the last strands keeps the first one. -/
theorem wordRow_shiftWord (x : G × ι) : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    wordRow d (shiftWord w) (x :: r) = x :: wordRow d w r
  | [], _ => rfl
  | a :: w, r => congrArg (crossRow d (a.1.val + 1) a.2) (wordRow_shiftWord x w r)

/-- The row of a word with one more strand. -/
theorem wordRow_stabilise_cons (e : Bool) (w : List (Fin (n + 1 - 1) × Bool)) (x : G × ι)
    {r r' : List (G × ι)} (h : wordRow d w r = r') :
    wordRow d (stabilise e w) (x :: r) = crossRow d 0 e (x :: r') :=
  congrArg (crossRow d 0 e) ((wordRow_shiftWord d x w r).trans (congrArg (x :: ·) h))

/-- A crossing of two strands with one label of degree `1` keeps the row. -/
theorem crossRow_self (e : Bool) (x : G × ι) (q : List (G × ι)) (hx : strandDegree d x = 1) :
    crossRow d 0 e (x :: x :: q) = x :: x :: q := by
  cases e <;> simp [crossRow, hx]

/-- If the labels of a closed braid return to themselves, so do those of the closure with one more
strand that crosses a component of degree `1`. -/
theorem wordRow_stabilise (e : Bool) (w : List (Fin (n + 1 - 1) × Bool)) (t : Fin (n + 1) → G)
    (d : Component w → G) (ht : wordRow d w (slotRow w t) = slotRow w t)
    (h1 : d (Component.mk w 0) = 1) :
    wordRow (d ∘ collapse e w) (stabilise e w) (slotRow _ (Fin.cons (t 0) t)) =
      slotRow (stabilise e w) (Fin.cons (t 0) t) := by
  refine List.map_injective_iff.2 (Function.injective_id.prodMap (collapse_injective e w)) ?_
  rw [wordRow_map, map_slotRow_stabilise, wordRow_stabilise_cons d e w _ ht, slotRow,
    List.ofFn_succ]
  exact crossRow_self d e _ _ (by simp [strandDegree, h1])

end Rows

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- A positive crossing over an object of degree `1` is its braiding. -/
theorem crossOver_of_eq_one {g : G} (hg : g = 1) (X : C) (hX : S.grading.component g X)
    (hX' : S.grading.component 1 X) (b : G) (U : C) :
    crossOver S g X hX b U ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj U) (by rw [hg, one_mul] : g * b = b)) ▷ X =
      (S.trivialBraiding X hX' ((S.action.F b).obj U)).hom := by
  subst hg
  rw [BraidedGCrossed.trivialBraiding_hom, GroupAction.unitIso_hom_app_F, crossOver, Category.assoc,
    ← comp_whiskerRight]

/-- A negative crossing over an object of degree `1` is the inverse of its braiding. -/
theorem inv_crossOver_of_eq_one {g : G} (hg : g = 1) (X : C) (hX : S.grading.component g X)
    (hX' : S.grading.component 1 X) (b m : G) (U : C) (hm : b = g * m) :
    ((eqToHom (congrArg (fun m => (S.action.F m).obj U) hm) ≫ (S.action.γ g m).inv.app U) ▷ X ≫
        (S.braiding g X hX ((S.action.F m).obj U)).inv) ≫
        X ◁ eqToHom (congrArg (fun m => (S.action.F m).obj U) (by rw [hm, hg, one_mul] : m = b)) =
      (S.trivialBraiding X hX' ((S.action.F b).obj U)).inv := by
  obtain rfl : m = b := by rw [hm, hg, one_mul]
  rw [← Category.comp_id ((S.trivialBraiding X hX' ((S.action.F m).obj U)).inv), Iso.eq_inv_comp,
    ← crossOver_of_eq_one S hg X hX hX']
  subst hg
  simp [crossOver]

omit [Preadditive C] in
/-- A morphism of the first strand of a row. -/
theorem first_of_row {A A' B R : C} (f : A ⟶ A') :
    (α_ A B R).inv ≫ (f ▷ B) ▷ R ≫ (α_ A' B R).hom = f ▷ (B ⊗ R) := by
  simp

section Labels

variable {ι : Type} {n : ℕ} (d : ι → G) (V : ι → C) (hV : ∀ c, S.grading.component (d c) (V c))

/-- The morphism of a word on the last strands. -/
theorem wordHom_shiftWord (x : G × ι) : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    wordHom S d V hV (shiftWord w) (x :: r) ≫
        eqToHom (congrArg (rowObj S V) (wordRow_shiftWord d x w r)) =
      (S.action.F x.1).obj (V x.2) ◁ wordHom S d V hV w r
  | [], _ => (Category.comp_id _).trans (MonoidalCategory.whiskerLeft_id _ _).symm
  | a :: w, r => by
    have key : ∀ {r₁ r₂ : List (G × ι)} (e : r₁ = r₂),
        crossHom S d V hV (a.1.val + 1) a.2 r₁ ≫
            eqToHom (congrArg (fun r => rowObj S V (crossRow d (a.1.val + 1) a.2 r)) e) =
          eqToHom (congrArg (rowObj S V) e) ≫ crossHom S d V hV (a.1.val + 1) a.2 r₂ := by
      rintro _ _ rfl
      simp
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (key (wordRow_shiftWord d x w r))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (wordHom_shiftWord x w r)).trans ?_)
    exact (MonoidalCategory.whiskerLeft_comp _ _ _).symm

/-- The morphism of a word with one more strand. -/
theorem wordHom_stabilise_cons (e : Bool) (w : List (Fin (n + 1 - 1) × Bool)) (x : G × ι)
    {r r' : List (G × ι)} (h : wordRow d w r = r') :
    wordHom S d V hV (stabilise e w) (x :: r) ≫
        eqToHom (congrArg (rowObj S V) (wordRow_stabilise_cons d e w x h)) =
      (S.action.F x.1).obj (V x.2) ◁ (wordHom S d V hV w r ≫ eqToHom (congrArg (rowObj S V) h)) ≫
        crossHom S d V hV 0 e (x :: r') := by
  subst h
  have key : ∀ {r₁ r₂ : List (G × ι)} (e₁ : r₁ = r₂), crossHom S d V hV 0 e r₁ ≫
      eqToHom (congrArg (fun r => rowObj S V (crossRow d 0 e r)) e₁) =
        eqToHom (congrArg (rowObj S V) e₁) ≫ crossHom S d V hV 0 e r₂ := by
    rintro _ _ rfl
    simp
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (key (wordRow_shiftWord d x w r))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (wordHom_shiftWord S d V hV x w r)).trans ?_)
  exact congrArg (fun f => (S.action.F x.1).obj (V x.2) ◁ f ≫ _) (Category.comp_id _).symm

/-- The crossing of two strands with one label of degree `1` is the braiding of the colour, or its
inverse. -/
theorem crossHom_self (e : Bool) (x : G × ι) (q : List (G × ι)) (hx : strandDegree d x = 1)
    (hX : S.grading.component 1 ((S.action.F x.1).obj (V x.2))) :
    crossHom S d V hV 0 e (x :: x :: q) ≫
        eqToHom (congrArg (rowObj S V) (crossRow_self d e x q hx)) =
      (α_ _ _ _).inv ≫ (bif e then (S.trivialBraiding _ hX ((S.action.F x.1).obj (V x.2))).hom
        else (S.trivialBraiding _ hX ((S.action.F x.1).obj (V x.2))).inv) ▷ rowObj S V q ≫
          (α_ _ _ _).hom := by
  cases e
  · rw [cond_false, ← inv_crossOver_of_eq_one S hx _ (S.map_component x.1 (d x.2) _ (hV x.2)) hX x.1
      ((strandDegree d x)⁻¹ * x.1) (V x.2) (mul_inv_cancel_left _ _).symm]
    have hrow : (((strandDegree d x)⁻¹ * x.1, x.2) : G × ι) = x :=
      Prod.ext (by simp [hx]) rfl
    have e1 := (congrArg ((S.action.F x.1).obj (V x.2) ◁ ·)
      (eqToHom_rowObj_cons S V hrow q)).symm.trans
        (whiskerLeft_eqToHom_rowObj S V x (congrArg (· :: q) hrow))
    refine (congrArg (_ ≫ ·) e1.symm).trans ?_
    exact (congrArg (_ ≫ ·) (second_of_row _).symm).trans (comp_rows _ _)
  · rw [cond_true, ← crossOver_of_eq_one S hx _ (S.map_component x.1 (d x.2) _ (hV x.2)) hX x.1
      (V x.2)]
    have hrow : ((strandDegree d x * x.1, x.2) : G × ι) = x := Prod.ext (by simp [hx]) rfl
    refine (congrArg (_ ≫ ·) (eqToHom_rowObj_cons S V hrow (x :: q))).trans ?_
    exact (congrArg (_ ≫ ·) (first_of_row _).symm).trans (comp_rows _ _)

end Labels

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The curl of an object of degree `1`: its braiding with itself, or the inverse, closed on the
left. -/
def curl (e : Bool) (X : C) (hX : S.grading.component 1 X) : X ⟶ X :=
  PivotalCategoryB.ptrLeft X
    (bif e then (S.trivialBraiding X hX X).hom else (S.trivialBraiding X hX X).inv)

/-- One more strand that crosses the first one puts a curl on the first strand. -/
theorem scalarTrace_stabilise {ι : Type} {n : ℕ} (d : ι → G) (V : ι → C)
    (hV : ∀ c, S.grading.component (d c) (V c)) (e : Bool) (w : List (Fin (n + 1 - 1) × Bool))
    (x : G × ι) (q : List (G × ι)) (hx : strandDegree d x = 1)
    (hX : S.grading.component 1 ((S.action.F x.1).obj (V x.2)))
    (h : wordRow d w (x :: q) = x :: q)
    (h' : wordRow d (stabilise e w) (x :: x :: q) = x :: x :: q) :
    PivotalCategoryB.scalarTrace k (wordHom S d V hV (stabilise e w) (x :: x :: q) ≫
        eqToHom (congrArg (rowObj S V) h')) =
      PivotalCategoryB.scalarTrace k (wordHom S d V hV w (x :: q) ≫
        eqToHom (congrArg (rowObj S V) h) ≫ curl S e _ hX ▷ rowObj S V q) := by
  have h2 : wordHom S d V hV (stabilise e w) (x :: x :: q) ≫ eqToHom (congrArg (rowObj S V) h') =
      (S.action.F x.1).obj (V x.2) ◁ (wordHom S d V hV w (x :: q) ≫
        eqToHom (congrArg (rowObj S V) h)) ≫ (α_ _ _ _).inv ≫
          (bif e then (S.trivialBraiding _ hX ((S.action.F x.1).obj (V x.2))).hom
            else (S.trivialBraiding _ hX ((S.action.F x.1).obj (V x.2))).inv) ▷ rowObj S V q ≫
          (α_ _ _ _).hom := by
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (crossHom_self S d V hV e x q hx hX))
    refine Eq.trans ?_ ((congrArg (· ≫ _) (wordHom_stabilise_cons S d V hV e w x h)).trans
      (Category.assoc _ _ _))
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).symm
  rw [h2]
  refine congrArg (endScalar k) ((PivotalCategoryB.leftTrace_tensor _).trans
    (congrArg PivotalCategoryB.leftTrace ?_))
  refine (PivotalCategoryB.ptrLeft_comp_left _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) (PivotalCategoryB.ptrLeft_whiskerRight _ _ _)).trans
    (Category.assoc _ _ _)

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {n : ℕ} (e : Bool)
  (w : List (Fin (n + 1 - 1) × Bool)) (t : Fin (n + 1) → G) (d : Component w → G)
  (V : Component w → C) (hV : ∀ c, S.grading.component (d c) (V c))
  (ht : wordRow d w (slotRow w t) = slotRow w t) (h1 : d (Component.mk w 0) = 1)

include hunit

/-- The scalar trace is `k`-linear. -/
theorem scalarTrace_smul {X : C} (a : k) (f : X ⟶ X) :
    PivotalCategoryB.scalarTrace k (a • f) = a * PivotalCategoryB.scalarTrace k f := by
  refine (congrArg (endScalar k) ?_).trans (endScalar_smul hunit _ _)
  simp [PivotalCategoryB.leftTrace]

/-- **The Markov moves.**  One more strand with a crossing of either sign beside a component of
degree `1` multiplies the invariant by the scalar `q` of the curl of the colour. -/
theorem colouredBraidTrace_stabilise
    (hX : S.grading.component 1 ((S.action.F (t 0)).obj (V (Component.mk w 0)))) (q : k)
    (hq : curl S e _ hX = q • 𝟙 _) :
    colouredBraidTrace S (stabilise e w) (Fin.cons (t 0) t) (d ∘ collapse e w) (V ∘ collapse e w)
        (fun c => hV (collapse e w c)) (wordRow_stabilise e w t d ht h1) =
      q * colouredBraidTrace S w t d V hV ht := by
  let x : G × Component w := (t 0, Component.mk w 0)
  let r : List (G × Component w) := List.ofFn fun a : Fin n => (t a.succ, Component.mk w a.succ)
  have hr : slotRow w t = x :: r := List.ofFn_succ
  have h : wordRow d w (x :: r) = x :: r := hr ▸ ht
  have hx : strandDegree d x = 1 := by simp [strandDegree, x, h1]
  have h' : wordRow d (stabilise e w) (x :: x :: r) = x :: x :: r :=
    (congrArg (crossRow d 0 e) ((wordRow_shiftWord d x w (x :: r)).trans
      (congrArg (x :: ·) h))).trans (crossRow_self d e x r hx)
  have gen : ∀ {A B : C} (f : A ⟶ B) (g : B ⟶ A) {c : A ⟶ A}, c = q • 𝟙 A →
      f ≫ g ≫ c = q • (f ≫ g) := by
    rintro A B f g _ rfl
    simp
  refine (scalarTrace_wordHom_map S d V hV (collapse e w) (stabilise e w) _
    (wordRow_stabilise e w t d ht h1)).trans ?_
  refine (scalarTrace_wordHom_congr S d V hV (stabilise e w)
    ((map_slotRow_stabilise e w (t 0) t).trans (congrArg (x :: ·) hr)) h').trans ?_
  refine (scalarTrace_stabilise S d V hV e w x r hx hX h h').trans ?_
  refine (congrArg (PivotalCategoryB.scalarTrace k) (gen (wordHom S d V hV w (x :: r))
    (eqToHom (congrArg (rowObj S V) h)) ((congrArg (· ▷ rowObj S V r) hq).trans
      ((MonoidalLinear.smul_whiskerRight _ _ _).trans
        (congrArg (q • ·) (id_whiskerRight _ _)))))).trans ?_
  refine (scalarTrace_smul hunit _ _).trans (congrArg (q * ·) ?_)
  exact (scalarTrace_wordHom_congr S d V hV w hr h).symm

/-- **The Markov moves**, without the scalar of a curl: the invariant of the closure with one more
strand, times the dimension of the colour `X` of the first strand, is that of the closure without it
times the trace of the self-braiding of `X`, or of its inverse. -/
theorem scalarDim_mul_colouredBraidTrace_stabilise {X : C}
    (hXV : X = (S.action.F (t 0)).obj (V (Component.mk w 0))) (hX : S.grading.component 1 X)
    (hend : Function.Surjective (algebraMap k (End X))) :
    PivotalCategoryB.scalarDim k X *
        colouredBraidTrace S (stabilise e w) (Fin.cons (t 0) t) (d ∘ collapse e w)
          (V ∘ collapse e w) (fun c => hV (collapse e w c)) (wordRow_stabilise e w t d ht h1) =
      PivotalCategoryB.scalarTrace k
          (bif e then (S.trivialBraiding X hX X).hom else (S.trivialBraiding X hX X).inv) *
        colouredBraidTrace S w t d V hV ht := by
  subst hXV
  obtain ⟨q, hq⟩ := hend (curl S e _ hX)
  rw [algebraMap_end_apply] at hq
  rw [colouredBraidTrace_stabilise S hunit e w t d V hV ht h1 hX q hq.symm, ← mul_assoc]
  refine congrArg (· * _) ((mul_comm _ _).trans (Eq.symm ?_))
  refine (congrArg (endScalar k) ((PivotalCategoryB.leftTrace_tensor _).trans
    (congrArg PivotalCategoryB.leftTrace hq.symm))).trans ?_
  exact scalarTrace_smul hunit q (𝟙 _)

end Supplements
