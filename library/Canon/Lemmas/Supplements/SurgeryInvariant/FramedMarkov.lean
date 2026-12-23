/-
The coloured invariant of a closed braid with two more strands that cross it with opposite signs.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Curl
import Canon.Lemmas.Supplements.SurgeryInvariant.Markov
import Canon.Lemmas.Supplements.SurgeryInvariant.OppositeCurls

/-!
# The framed Markov moves for coloured closed braids

Two more strands on the left of a closed braid, with opposite crossings, put two opposite curls into
the component of the first strand.  The framed link stays the same, and so does the invariant.  This
holds for a component of any degree, in every ribbon crossed category.

## Main definitions

* `Supplements.selfUnder`: the label of a strand behind a strand with the same label.
* `Supplements.slotsTwice`: the labels of the closure with two more strands.
* `Supplements.collapseTwice`: its components as those of the closure without them.

## Main results

* `Supplements.colouredBraidTrace_stabilise_twice`: two more strands with opposite crossings do
  not change the invariant.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FurtherTheory.GraphHQFT
open ReshetikhinTuraev (Component)

universe w w' v u

noncomputable section

namespace Supplements

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  [RightRigidCategory C] [PivotalCategoryB C]

section Rows

variable {ι : Type} (d : ι → G) (V : ι → C) (hV : ∀ c, S.grading.component (d c) (V c))

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The morphism of a positive crossing over a strand of a given degree. -/
theorem crossHom_true_of_degree {g : G} {a : G × ι} (b : G × ι) (r : List (G × ι))
    (hg : strandDegree d a = g) (ha : S.grading.component g ((S.action.F a.1).obj (V a.2)))
    (h : crossRow d 0 true (a :: b :: r) = (g * b.1, b.2) :: a :: r) :
    crossHom S d V hV 0 true (a :: b :: r) ≫ eqToHom (congrArg (rowObj S V) h) =
      (α_ _ _ _).inv ≫ ((S.braiding g _ ha ((S.action.F b.1).obj (V b.2))).hom ≫
        ((S.action.γ g b.1).app (V b.2)).hom ▷ _) ▷ rowObj S V r ≫ (α_ _ _ _).hom := by
  subst hg
  exact Category.comp_id _

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The morphism of a negative crossing under a strand of a given degree. -/
theorem crossHom_false_of_degree {g : G} {a : G × ι} (b : G × ι) (r : List (G × ι))
    (hg : strandDegree d a = g) (ha : S.grading.component g ((S.action.F a.1).obj (V a.2)))
    (h : crossRow d 0 false ((g * b.1, b.2) :: a :: r) = a :: b :: r) :
    crossHom S d V hV 0 false ((g * b.1, b.2) :: a :: r) ≫ eqToHom (congrArg (rowObj S V) h) =
      (α_ _ _ _).inv ≫ (((S.action.γ g b.1).app (V b.2)).inv ▷ _ ≫
        (S.braiding g _ ha ((S.action.F b.1).obj (V b.2))).inv) ▷ rowObj S V r ≫
          (α_ _ _ _).hom := by
  subst hg
  have hb : (((strandDegree d a)⁻¹ * (strandDegree d a * b.1), b.2) : G × ι) = b :=
    Prod.ext (inv_mul_cancel_left _ _) rfl
  have e1 := (congrArg ((S.action.F a.1).obj (V a.2) ◁ ·)
    (eqToHom_rowObj_cons S V hb r)).symm.trans
      (whiskerLeft_eqToHom_rowObj S V a (congrArg (· :: r) hb))
  have key : ∀ {m : G} (hm : strandDegree d a * b.1 = strandDegree d a * m),
      ((eqToHom (congrArg (fun m => (S.action.F m).obj (V b.2)) hm) ≫
          (S.action.γ (strandDegree d a) m).inv.app (V b.2)) ▷ (S.action.F a.1).obj (V a.2) ≫
        (S.braiding _ _ ha ((S.action.F m).obj (V b.2))).inv) ≫
          (S.action.F a.1).obj (V a.2) ◁ eqToHom (congrArg (fun m => (S.action.F m).obj (V b.2))
            (mul_left_cancel hm).symm) =
        ((S.action.γ (strandDegree d a) b.1).app (V b.2)).inv ▷ _ ≫
          (S.braiding _ _ ha ((S.action.F b.1).obj (V b.2))).inv := fun hm => by
    obtain rfl := mul_left_cancel hm
    simp
  refine (congrArg (_ ≫ ·) e1.symm).trans ?_
  refine ((congrArg (_ ≫ ·) (second_of_row _).symm).trans (comp_rows _ _)).trans ?_
  exact congrArg (fun f => (α_ _ _ _).inv ≫ f ▷ rowObj S V r ≫ (α_ _ _ _).hom)
    (key (mul_inv_cancel_left _ _).symm)

end Rows

section Twice

variable {ι : Type} (d : ι → G) (V : ι → C) (hV : ∀ c, S.grading.component (d c) (V c)) {n : ℕ}

/-- The label of a strand that has passed under a strand with the same label. -/
def selfUnder {G : Type w'} [Group G] {ι : Type} (d : ι → G) (x : G × ι) : G × ι :=
  (strandDegree d x * x.1, x.2)

/-- The strand keeps its degree. -/
theorem strandDegree_selfUnder {G : Type w'} [Group G] {ι : Type} (d : ι → G) (x : G × ι) :
    strandDegree d (selfUnder d x) = strandDegree d x := by
  simp [selfUnder, strandDegree, mul_assoc]

include hV in
/-- The left and the right curl of a strand agree. -/
theorem ptrLeft_braiding_selfUnder (hS : S.IsGRibbon) (x : G × ι)
    (hA : S.grading.component (strandDegree d x) ((S.action.F x.1).obj (V x.2)))
    (hB : S.grading.component (strandDegree d x)
      ((S.action.F (selfUnder d x).1).obj (V (selfUnder d x).2))) :
    PivotalCategoryB.ptrLeft ((S.action.F (selfUnder d x).1).obj (V (selfUnder d x).2))
      ((S.braiding (strandDegree d x) _ hB ((S.action.F x.1).obj (V x.2))).hom ≫
        ((S.action.γ (strandDegree d x) x.1).app (V x.2)).hom ▷ _) =
      S.crossedTwist (strandDegree d x) _ hA ≫
        ((S.action.γ (strandDegree d x) x.1).app (V x.2)).hom := by
  let U : FurtherTheory.GraphHQFT.Colour S := (x.1, ⟨d x.2, ⟨V x.2, hV x.2⟩⟩)
  exact GraphDiagram.coevaluation_braiding_evaluation hS hB (U.moveIso (strandDegree d x)) _
    (GraphDiagram.crossedTwist_move_degree hS.isPivotalFunctor U)

/-- **Two strands with opposite crossings** do not change the trace of a closed braid. -/
theorem scalarTrace_stabilise_twice (hS : S.IsGRibbon) (e : Bool)
    (w : List (Fin (n + 1 - 1) × Bool)) (x : G × ι) (q : List (G × ι))
    (h : wordRow d w (x :: q) = x :: q)
    (h' : wordRow d (stabilise (!e) (stabilise e w))
        (selfUnder d x :: (bif e then x else selfUnder d x) :: x :: q) =
      selfUnder d x :: (bif e then x else selfUnder d x) :: x :: q) :
    PivotalCategoryB.scalarTrace k (wordHom S d V hV (stabilise (!e) (stabilise e w))
        (selfUnder d x :: (bif e then x else selfUnder d x) :: x :: q) ≫
          eqToHom (congrArg (rowObj S V) h')) =
      PivotalCategoryB.scalarTrace k (wordHom S d V hV w (x :: q) ≫
        eqToHom (congrArg (rowObj S V) h)) := by
  have hA := S.map_component x.1 (d x.2) _ (hV x.2)
  have hB : S.grading.component (strandDegree d x)
      ((S.action.F (selfUnder d x).1).obj (V (selfUnder d x).2)) := by
    have := S.map_component (selfUnder d x).1 (d x.2) _ (hV x.2)
    rwa [show (selfUnder d x).1 * d x.2 * (selfUnder d x).1⁻¹ = strandDegree d x from
      strandDegree_selfUnder d x] at this
  have hF := hS.isPivotalFunctor (strandDegree d x)
  have hv := ptrLeft_braiding_selfUnder S d V hV hS x hA hB
  cases e
  · have h0 : crossRow d 0 false (selfUnder d x :: x :: q) = x :: x :: q := by
      simp [crossRow, selfUnder]
    have h1 := (wordRow_stabilise_cons d false w (selfUnder d x) h).trans h0
    have h2 : crossRow d 0 true (selfUnder d x :: x :: x :: q) =
        selfUnder d x :: selfUnder d x :: x :: q := by
      simp [crossRow, selfUnder, strandDegree, mul_assoc]
    have e1 : wordHom S d V hV (stabilise false w) (selfUnder d x :: x :: q) ≫
        eqToHom (congrArg (rowObj S V) h1) = _ :=
      ((congrArg (_ ≫ ·) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _).symm).trans
        ((congrArg (· ≫ eqToHom (congrArg (rowObj S V) h0))
          (wordHom_stabilise_cons S d V hV false w (selfUnder d x) h)).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
              (crossHom_false_of_degree S d V hV x q rfl hA h0))))
    have e2 : wordHom S d V hV (stabilise true (stabilise false w))
        (selfUnder d x :: selfUnder d x :: x :: q) ≫ eqToHom (congrArg (rowObj S V) h') = _ :=
      ((congrArg (_ ≫ ·) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _).symm).trans
        ((congrArg (· ≫ eqToHom (congrArg (rowObj S V) h2))
          (wordHom_stabilise_cons S d V hV true (stabilise false w) (selfUnder d x) h1)).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
              (crossHom_true_of_degree S d V hV x (x :: q) (strandDegree_selfUnder d x) hB h2))))
    refine congrArg (endScalar k) ((congrArg PivotalCategoryB.leftTrace (e2.trans
      (congrArg (fun f => _ ◁ f ≫ _) e1))).trans ?_)
    exact leftTrace_two_strands _ _ _ (ptrLeft_under_over S hA hB _ hF hv)
  · have h0 : crossRow d 0 false (selfUnder d x :: selfUnder d x :: x :: q) =
        selfUnder d x :: x :: x :: q := by
      simp [crossRow, selfUnder, strandDegree, mul_assoc]
    have h1 : wordRow d (stabilise true w) (x :: x :: q) = selfUnder d x :: x :: q :=
      wordRow_stabilise_cons d true w x h
    have e1 : wordHom S d V hV (stabilise true w) (x :: x :: q) ≫
        eqToHom (congrArg (rowObj S V) h1) = _ :=
      wordHom_stabilise_cons S d V hV true w x h
    have e2 : wordHom S d V hV (stabilise false (stabilise true w))
        (selfUnder d x :: x :: x :: q) ≫ eqToHom (congrArg (rowObj S V) h') = _ :=
      ((congrArg (_ ≫ ·) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _).symm).trans
        ((congrArg (· ≫ eqToHom (congrArg (rowObj S V) h0))
          (wordHom_stabilise_cons S d V hV false (stabilise true w) (selfUnder d x) h1)).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
              (crossHom_false_of_degree S d V hV x (x :: q) (strandDegree_selfUnder d x) hB h0))))
    refine congrArg (endScalar k) ((congrArg PivotalCategoryB.leftTrace (e2.trans
      (congrArg (fun f => _ ◁ f ≫ _) e1))).trans ?_)
    exact leftTrace_two_strands _ _ _ (ptrLeft_over_under S hA hB _ hF hv)

end Twice

section Closed

variable {n : ℕ}

/-- The row of the closure with two more strands. -/
theorem wordRow_stabilise_twice {ι : Type} (d : ι → G) (e : Bool)
    (w : List (Fin (n + 1 - 1) × Bool)) (x : G × ι) (q : List (G × ι))
    (h : wordRow d w (x :: q) = x :: q) :
    wordRow d (stabilise (!e) (stabilise e w))
        (selfUnder d x :: (bif e then x else selfUnder d x) :: x :: q) =
      selfUnder d x :: (bif e then x else selfUnder d x) :: x :: q := by
  refine (wordRow_stabilise_cons d (!e) (stabilise e w) _
    (wordRow_stabilise_cons d e w _ h)).trans ?_
  cases e <;> simp [crossRow, selfUnder, strandDegree, mul_assoc]

/-- The labels of the slots of the closure with two more strands. -/
def slotsTwice (e : Bool) (w : List (Fin (n + 1 - 1) × Bool)) (d : Component w → G)
    (t : Fin (n + 1) → G) : Fin (n + 1 + 1 + 1) → G :=
  Fin.cons (selfUnder d (t 0, Component.mk w 0)).1
    (Fin.cons (bif e then t 0 else (selfUnder d (t 0, Component.mk w 0)).1) t)

/-- The component of the closure of a word that a component of the closure with two more strands
becomes. -/
def collapseTwice (e : Bool) (w : List (Fin (n + 1 - 1) × Bool)) :
    Component (stabilise (!e) (stabilise e w)) → Component w :=
  collapse e w ∘ collapse (!e) (stabilise e w)

/-- The labels of the closure with two more strands, as labels of the closure without them. -/
theorem map_slotRow_slotsTwice (e : Bool) (w : List (Fin (n + 1 - 1) × Bool)) (d : Component w → G)
    (t : Fin (n + 1) → G) :
    (slotRow (stabilise (!e) (stabilise e w)) (slotsTwice e w d t)).map
        (Prod.map id (collapseTwice e w)) =
      selfUnder d (t 0, Component.mk w 0) ::
        (bif e then (t 0, Component.mk w 0) else selfUnder d (t 0, Component.mk w 0)) ::
          slotRow w t := by
  have h1 := congrArg (List.map (Prod.map id (collapse e w))) (map_slotRow_stabilise (!e)
    (stabilise e w) (selfUnder d (t 0, Component.mk w 0)).1
      (Fin.cons (bif e then t 0 else (selfUnder d (t 0, Component.mk w 0)).1) t))
  refine Eq.trans ?_ (h1.trans ?_)
  · rw [List.map_map]
    rfl
  · refine congrArg (_ :: ·) ((map_slotRow_stabilise e w _ t).trans ?_)
    cases e <;> rfl

/-- If the labels of a closed braid return to themselves, so do those of the closure with two more
strands. -/
theorem wordRow_slotsTwice (e : Bool) (w : List (Fin (n + 1 - 1) × Bool)) (t : Fin (n + 1) → G)
    (d : Component w → G) (ht : wordRow d w (slotRow w t) = slotRow w t) :
    wordRow (d ∘ collapseTwice e w) (stabilise (!e) (stabilise e w))
        (slotRow _ (slotsTwice e w d t)) = slotRow _ (slotsTwice e w d t) := by
  refine List.map_injective_iff.2 (Function.injective_id.prodMap
    ((collapse_injective e w).comp (collapse_injective (!e) (stabilise e w)))) ?_
  have hr : slotRow w t = (t 0, Component.mk w 0) ::
    List.ofFn fun a : Fin n => (t a.succ, Component.mk w a.succ) := List.ofFn_succ
  rw [hr] at ht
  refine (wordRow_map d (collapseTwice e w) _ _).trans ?_
  refine ((congrArg (wordRow d _) (map_slotRow_slotsTwice e w d t)).trans ?_).trans
    (map_slotRow_slotsTwice e w d t).symm
  rw [hr]
  exact wordRow_stabilise_twice d e w _ _ ht

/-- **The framed Markov moves.**  Two more strands with opposite crossings beside the first strand
of a closed braid do not change the invariant, whatever the degree of the strand. -/
theorem colouredBraidTrace_stabilise_twice (hS : S.IsGRibbon) (e : Bool)
    (w : List (Fin (n + 1 - 1) × Bool)) (t : Fin (n + 1) → G) (d : Component w → G)
    (V : Component w → C) (hV : ∀ c, S.grading.component (d c) (V c))
    (ht : wordRow d w (slotRow w t) = slotRow w t) :
    colouredBraidTrace S (stabilise (!e) (stabilise e w)) (slotsTwice e w d t)
        (d ∘ collapseTwice e w) (V ∘ collapseTwice e w) (fun c => hV (collapseTwice e w c))
        (wordRow_slotsTwice e w t d ht) =
      colouredBraidTrace S w t d V hV ht := by
  let x : G × Component w := (t 0, Component.mk w 0)
  let q : List (G × Component w) := List.ofFn fun a : Fin n => (t a.succ, Component.mk w a.succ)
  have hr : slotRow w t = x :: q := List.ofFn_succ
  have h : wordRow d w (x :: q) = x :: q := hr ▸ ht
  have h' := wordRow_stabilise_twice d e w x q h
  refine (scalarTrace_wordHom_map S d V hV (collapseTwice e w) _ _
    (wordRow_slotsTwice e w t d ht)).trans ?_
  refine (scalarTrace_wordHom_congr S d V hV _ ((map_slotRow_slotsTwice e w d t).trans
    (congrArg (fun r => selfUnder d x :: (bif e then x else selfUnder d x) :: r) hr)) h').trans ?_
  refine (scalarTrace_stabilise_twice S d V hV hS e w x q h h').trans ?_
  exact (scalarTrace_wordHom_congr S d V hV w hr h).symm

end Closed

end Supplements
