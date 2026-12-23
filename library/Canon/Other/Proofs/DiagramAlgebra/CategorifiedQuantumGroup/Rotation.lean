import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Relations
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence

/-!
# Rotation of diagrams

Nested cups and caps straighten out by the zigzag relations, so rotating a diagram by half a turn
reverses products, moves added strands to the other side and respects the relations. The rotation
of a dot or a crossing of upward strands is the dot or crossing of downward strands.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace SignedIndex

/-- The signed sequence read backwards with all signs changed. -/
def swapReverse (x : SignedSequence I) : SignedSequence I := (x.map swap).reverse

@[simp] lemma swapReverse_nil : swapReverse ([] : SignedSequence I) = [] := rfl

@[simp] lemma swapReverse_cons (s : SignedIndex I) (x : SignedSequence I) :
    swapReverse (s :: x) = swapReverse x ++ [s.swap] := by
  simp [swapReverse]

@[simp] lemma swapReverse_append (x y : SignedSequence I) :
    swapReverse (x ++ y) = swapReverse y ++ swapReverse x := by
  simp [swapReverse]

@[simp] lemma swapReverse_swapReverse (x : SignedSequence I) :
    swapReverse (swapReverse x) = x := by
  simp [swapReverse, Function.comp_def]

@[simp] lemma seqWeight_swapReverse (x : SignedSequence I) :
    R.seqWeight (swapReverse x) = -R.seqWeight x := by
  induction x with
  | nil => simp
  | cons s x ih => simp [ih, add_comm]

end SignedIndex

namespace CategorifiedQuantumGroup

open SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {lam : X} {x y z : SignedSequence I}
  {a b c d : (quiver R).DiagramAlgebra k}

/-- Two diagrams separated by the strands `m` slide past each other inside the strands `u`, `v`. -/
lemma slide_strands {p p' q q' u m v : SignedSequence I} (ha : a ∈ (quiver R).diagrams k p p')
    (hb : b ∈ (quiver R).diagrams k q q') :
    (presentation R P).Congr lam (u ++ p ++ m ++ q ++ v) (u ++ p' ++ m ++ q' ++ v)
      ((quiver R).whisker k u (m ++ q ++ v) a * (quiver R).whisker k (u ++ p' ++ m) v b)
      ((quiver R).whisker k (u ++ p ++ m) v b * (quiver R).whisker k u (m ++ q' ++ v) a) :=
  slide (S := presentation R P) ha hb

/-- A local relation holds modulo the relations. -/
lemma congr_of_localRelation {s t : SignedSequence I} (h : LocalRelation R P lam s t a b) :
    (presentation R P).Congr lam s t a b :=
  TwoPresentation.Congr.of_relation_sub h.relation

lemma generator_mem_diagrams (l : SignedSequence I) (g : Generator I) (r : SignedSequence I) :
    (quiver R).slice k l g r ∈ (quiver R).diagrams k (l ++ g.source ++ r) (l ++ g.target ++ r) :=
  slice_mem_diagrams (Q := quiver R) l g r

variable (k R) in
/-- Cups nested inside each other, creating `x` followed by its reversed opposite. -/
def nestedCup : SignedSequence I → (quiver R).DiagramAlgebra k
  | [] => 1
  | s :: x => (quiver R).slice k [] (Generator.cup s) [] * (quiver R).whisker k [s] [s.swap]
        (nestedCup x)

variable (k R) in
/-- Caps nested inside each other, closing `x` followed by its reversed opposite. -/
def nestedCap : SignedSequence I → (quiver R).DiagramAlgebra k
  | [] => 1
  | s :: x => (quiver R).whisker k [s] [s.swap] (nestedCap x) * (quiver R).slice k []
        (Generator.cap s) []

lemma nestedCup_mem (x : SignedSequence I) :
    nestedCup k R x ∈ (quiver R).diagrams k [] (x ++ swapReverse x) := by
  induction x with
  | nil => exact one_mem_diagrams []
  | cons s x ih =>
    refine mul_mem_diagrams (generator_mem_diagrams [] (Generator.cup s) []) ?_
    simpa [Generator.target] using whisker_mem_diagrams [s] [s.swap] ih

lemma nestedCap_mem (x : SignedSequence I) :
    nestedCap k R x ∈ (quiver R).diagrams k (x ++ swapReverse x) [] := by
  induction x with
  | nil => exact one_mem_diagrams []
  | cons s x ih =>
    refine mul_mem_diagrams ?_ (generator_mem_diagrams [] (Generator.cap s) [])
    simpa [Generator.source] using whisker_mem_diagrams [s] [s.swap] ih

lemma nestedCup_append (x y : SignedSequence I) :
    nestedCup k R (x ++ y) = nestedCup k R x * (quiver R).whisker k x (swapReverse x)
        (nestedCup k R y) := by
  induction x with
  | nil => simp [nestedCup]
  | cons s x ih => simp [nestedCup, ih, whisker_whisker, mul_assoc]

lemma nestedCap_append (x y : SignedSequence I) :
    nestedCap k R (x ++ y) = (quiver R).whisker k x (swapReverse x) (nestedCap k R y) * nestedCap k
        R x := by
  induction x with
  | nil => simp [nestedCap]
  | cons s x ih => simp [nestedCap, ih, whisker_whisker, mul_assoc]

lemma nestedCap_swapReverse_mem (x : SignedSequence I) :
    nestedCap k R (swapReverse x) ∈ (quiver R).diagrams k (swapReverse x ++ x) [] := by
  simpa using nestedCap_mem (k := k) (swapReverse x)

/-- The first zigzag of nested cups and caps. -/
lemma zigzag_reverse (lam : X) (x : SignedSequence I) :
    (presentation R P).Congr lam (swapReverse x) (swapReverse x)
      ((quiver R).whisker k (swapReverse x) [] (nestedCup k R x) *
        (quiver R).whisker k [] (swapReverse x) (nestedCap k R (swapReverse x))) 1 := by
  induction x generalizing lam with
  | nil => exact Congr.of_eq (by simp [nestedCup, nestedCap])
  | cons s x ih =>
    have hx := swapReverse_swapReverse x
    set x' := swapReverse x with hx'
    have h1 : nestedCap k R (swapReverse (s :: x)) =
        (quiver R).whisker k x' x ((quiver R).slice k [] (Generator.cap s.swap) []) * nestedCap k R
            x' := by
      rw [swapReverse_cons, nestedCap_append, hx]
      simp [nestedCap, hx']
    have hcup : (quiver R).whisker k (x' ++ [s.swap]) []
        ((quiver R).slice k [] (Generator.cup s) []) ∈
        (quiver R).diagrams k (x' ++ [s.swap]) (x' ++ [s.swap, s, s.swap]) := by
      simpa [Generator.source, Generator.target] using
        whisker_mem_diagrams (x' ++ [s.swap]) [] (generator_mem_diagrams (k := k) []
            (Generator.cup s) [])
    have hcap : (quiver R).whisker k [] (x' ++ [s.swap]) (nestedCap k R x') ∈
        (quiver R).diagrams k (x' ++ x ++ x' ++ [s.swap]) (x' ++ [s.swap]) := by
      simpa [hx'] using
        whisker_mem_diagrams [] (x' ++ [s.swap]) (nestedCap_swapReverse_mem (k := k) x)
    have hslide : (presentation R P).Congr lam (x' ++ [s.swap, s, s.swap])
        (x' ++ x ++ x' ++ [s.swap])
        ((quiver R).whisker k x' [s.swap] ((quiver R).slice k [] (Generator.cap s.swap) []) *
          (quiver R).whisker k x' [s.swap] (nestedCup k R x))
        ((quiver R).whisker k (x' ++ [s.swap, s]) [s.swap] (nestedCup k R x) *
          (quiver R).whisker k x' (x ++ x' ++ [s.swap])
              ((quiver R).slice k [] (Generator.cap s.swap) [])) := by
      simpa [Generator.source, Generator.target, hx'] using
        slide_strands (R := R) (P := P) (lam := lam) (u := x') (m := []) (v := [s.swap])
          (generator_mem_diagrams (k := k) [] (Generator.cap s.swap) []) (nestedCup_mem (k := k) x)
    have hzig : (presentation R P).Congr lam (x' ++ [s.swap]) (x' ++ [s.swap])
        ((quiver R).whisker k (x' ++ [s.swap]) [] ((quiver R).slice k [] (Generator.cup s) []) *
          (quiver R).whisker k x' [s.swap] ((quiver R).slice k [] (Generator.cap s.swap) [])) 1 :=
              by
      have hr : (presentation R P).Congr (lam + R.seqWeight []) [s.swap] [s.swap]
          ((quiver R).slice k [s.swap] (Generator.cup s) [] * (quiver R).slice k []
              (Generator.cap s.swap) [s.swap]) 1 := by
        simpa using congr_of_localRelation
          (LocalRelation.zigzagRight (R := R) (P := P) (lam + R.seqWeight []) s.swap)
      simpa [whisker_slice] using hr.whisker x' []
    have hih : (presentation R P).Congr lam (x' ++ [s.swap]) (x' ++ [s.swap])
        ((quiver R).whisker k x' [s.swap] (nestedCup k R x) *
          (quiver R).whisker k [] (x' ++ [s.swap]) (nestedCap k R x')) 1 := by
      have := (ih (lam + R.seqWeight [s.swap])).whisker [] [s.swap]
      simpa [whisker_whisker] using this
    have hmid : (quiver R).whisker k x' [s.swap] (nestedCup k R x) ∈
        (quiver R).diagrams k (x' ++ [s.swap]) (x' ++ x ++ x' ++ [s.swap]) := by
      simpa [hx'] using whisker_mem_diagrams x' [s.swap] (nestedCup_mem (k := k) x)
    rw [h1, show swapReverse (s :: x) = x' ++ [s.swap] by simp [hx']]
    refine (Congr.of_eq ?_).trans
      ((Congr.mul_left (S := presentation R P) hcup (hslide.symm.mul_right hcap)).trans ?_)
    · simp [nestedCup, whisker_whisker, mul_assoc, hx']
    · refine Congr.trans ?_ hih
      have hrest := (hzig.mul_right hmid).mul_right hcap
      simpa [mul_assoc, hx'] using hrest

/-- The second zigzag of nested cups and caps. -/
lemma zigzag (lam : X) (x : SignedSequence I) :
    (presentation R P).Congr lam x x ((quiver R).whisker k [] x (nestedCup k R x) *
      (quiver R).whisker k x [] (nestedCap k R (swapReverse x))) 1 := by
  induction x generalizing lam with
  | nil => exact Congr.of_eq (by simp [nestedCup, nestedCap])
  | cons s x ih =>
    have hx := swapReverse_swapReverse x
    set x' := swapReverse x with hx'
    have h1 : nestedCap k R (swapReverse (s :: x)) =
        (quiver R).whisker k x' x ((quiver R).slice k [] (Generator.cap s.swap) []) * nestedCap k R
            x' := by
      rw [swapReverse_cons, nestedCap_append, hx]
      simp [nestedCap, hx']
    have hcup : (quiver R).whisker k [] (s :: x) ((quiver R).slice k [] (Generator.cup s) []) ∈
        (quiver R).diagrams k (s :: x) ([s, s.swap, s] ++ x) := by
      simpa [Generator.source, Generator.target] using
        whisker_mem_diagrams [] (s :: x) (generator_mem_diagrams (k := k) [] (Generator.cup s) [])
    have hcap : (quiver R).whisker k (s :: x) [] (nestedCap k R x') ∈
        (quiver R).diagrams k ([s] ++ x ++ x' ++ x) (s :: x) := by
      simpa [hx'] using whisker_mem_diagrams (s :: x) [] (nestedCap_swapReverse_mem (k := k) x)
    have hslide : (presentation R P).Congr lam ([s, s.swap, s] ++ x) ([s] ++ x ++ x' ++ x)
        ((quiver R).whisker k [s] ([s.swap, s] ++ x) (nestedCup k R x) *
          (quiver R).whisker k ([s] ++ x ++ x') x ((quiver R).slice k [] (Generator.cap s.swap) []))
        ((quiver R).whisker k [s] x ((quiver R).slice k [] (Generator.cap s.swap) []) *
          (quiver R).whisker k [s] x (nestedCup k R x)) := by
      simpa [Generator.source, Generator.target, hx'] using
        slide_strands (R := R) (P := P) (lam := lam) (u := [s]) (m := []) (v := x)
            (nestedCup_mem (k := k) x)
          (generator_mem_diagrams (k := k) [] (Generator.cap s.swap) [])
    have hzig : (presentation R P).Congr lam (s :: x) (s :: x)
        ((quiver R).whisker k [] (s :: x) ((quiver R).slice k [] (Generator.cup s) []) *
          (quiver R).whisker k [s] x ((quiver R).slice k [] (Generator.cap s.swap) [])) 1 := by
      have hr := (congr_of_localRelation
        (LocalRelation.zigzagLeft (R := R) (P := P) (lam + R.seqWeight x) s)).whisker [] x
      simpa [whisker_slice] using hr
    have hih : (presentation R P).Congr lam (s :: x) (s :: x)
        ((quiver R).whisker k [s] x (nestedCup k R x) * (quiver R).whisker k (s :: x) []
            (nestedCap k R x')) 1 := by
      have := (ih (lam + R.seqWeight [])).whisker [s] []
      simpa [whisker_whisker] using this
    have hmid : (quiver R).whisker k [s] x (nestedCup k R x) ∈
        (quiver R).diagrams k (s :: x) ([s] ++ x ++ x' ++ x) := by
      simpa [hx'] using whisker_mem_diagrams [s] x (nestedCup_mem (k := k) x)
    refine (Congr.of_eq ?_).trans
      (((Congr.mul_left (S := presentation R P) hcup (hslide.mul_right hcap))).trans ?_)
    · rw [h1]
      simp [nestedCup, whisker_whisker, mul_assoc, hx']
    · refine Congr.trans ?_ hih
      have hrest := (hzig.mul_right hmid).mul_right hcap
      simpa [mul_assoc, hx'] using hrest

variable (k R) in
/-- Rotation of diagrams from `x` to `y` by half a turn: bend the bottom to the top on the right
and the top to the bottom on the left. -/
def rotate (x y : SignedSequence I) : (quiver R).DiagramAlgebra k →ₗ[k] (quiver R).DiagramAlgebra k
    :=
  LinearMap.mulLeft k ((quiver R).whisker k (swapReverse y) [] (nestedCup k R x)) ∘ₗ
    LinearMap.mulRight k ((quiver R).whisker k [] (swapReverse x) (nestedCap k R (swapReverse y)))
        ∘ₗ
      ((quiver R).whisker k (swapReverse y) (swapReverse x)).toLinearMap

lemma rotate_apply (x y : SignedSequence I) (a : (quiver R).DiagramAlgebra k) :
    rotate k R x y a = (quiver R).whisker k (swapReverse y) [] (nestedCup k R x) *
      ((quiver R).whisker k (swapReverse y) (swapReverse x) a *
        (quiver R).whisker k [] (swapReverse x) (nestedCap k R (swapReverse y))) :=
  rfl

lemma rotate_one (lam : X) (x : SignedSequence I) :
    (presentation R P).Congr lam (swapReverse x) (swapReverse x) (rotate k R x x 1) 1 := by
  simpa [rotate_apply] using zigzag_reverse (R := R) (P := P) lam x

lemma rotate_mem (ha : a ∈ (quiver R).diagrams k x y) :
    rotate k R x y a ∈ (quiver R).diagrams k (swapReverse y) (swapReverse x) := by
  rw [rotate_apply]
  refine mul_mem_diagrams (y := swapReverse y ++ x ++ swapReverse x) ?_
    (mul_mem_diagrams (whisker_mem_diagrams _ _ ha) ?_)
  · simpa using whisker_mem_diagrams (swapReverse y) [] (nestedCup_mem (k := k) x)
  · simpa using whisker_mem_diagrams [] (swapReverse x) (nestedCap_swapReverse_mem (k := k) y)

lemma congr_rotate (h : (presentation R P).Congr (lam + R.seqWeight (swapReverse x)) x y a b) :
    (presentation R P).Congr lam (swapReverse y) (swapReverse x) (rotate k R x y a)
      (rotate k R x y b) := by
  simp only [rotate_apply]
  refine Congr.mul_left (S := presentation R P) (y := swapReverse y ++ x ++ swapReverse x) ?_
      (Congr.mul_right (y := swapReverse y ++ y ++ swapReverse x) ?_ ?_)
  · simpa using whisker_mem_diagrams (swapReverse y) [] (nestedCup_mem (k := k) x)
  · exact h.whisker (swapReverse y) (swapReverse x)
  · simpa using whisker_mem_diagrams [] (swapReverse x) (nestedCap_swapReverse_mem (k := k) y)

/-- Rotation reverses products. -/
lemma rotate_mul (ha : a ∈ (quiver R).diagrams k x y) (hb : b ∈ (quiver R).diagrams k y z) :
    (presentation R P).Congr lam (swapReverse z) (swapReverse x)
        (rotate k R y z b * rotate k R x y a)
      (rotate k R x z (a * b)) := by
  set x' := swapReverse x with hx'
  set y' := swapReverse y with hy'
  set z' := swapReverse z with hz'
  have hcy : (quiver R).whisker k z' [] (nestedCup k R y) ∈ (quiver R).diagrams k z' (z' ++ y ++ y')
      := by
    simpa [hy'] using whisker_mem_diagrams z' [] (nestedCup_mem (k := k) y)
  -- the upper half of the rotation of `b`
  set h := (quiver R).whisker k z' [] b * nestedCap k R z' with hh
  have hhm : h ∈ (quiver R).diagrams k (z' ++ y) [] :=
    mul_mem_diagrams (by simpa using whisker_mem_diagrams z' [] hb)
      (by simpa [hz'] using nestedCap_swapReverse_mem (k := k) z)
  -- the lower half of the rotation of `a`
  set g := nestedCup k R x * (quiver R).whisker k [] x' a with hg
  have hgm : g ∈ (quiver R).diagrams k [] (y ++ x') :=
    mul_mem_diagrams (nestedCup_mem x) (by simpa [hx'] using whisker_mem_diagrams [] x' ha)
  have hcap : (quiver R).whisker k [] x' (nestedCap k R y') ∈ (quiver R).diagrams k (y' ++ y ++ x')
      x' := by
    simpa [hy'] using whisker_mem_diagrams [] x' (nestedCap_swapReverse_mem (k := k) y)
  have e₁ : rotate k R y z b * rotate k R x y a =
      (quiver R).whisker k z' [] (nestedCup k R y) * (((quiver R).whisker k [] y' h *
          (quiver R).whisker k y' [] g) *
        (quiver R).whisker k [] x' (nestedCap k R y')) := by
    simp [rotate_apply, hh, hg, hy', hx', hz', mul_assoc, whisker_whisker]
  have e₂ : rotate k R x z (a * b) =
      (quiver R).whisker k z' [] g * (quiver R).whisker k [] x' h := by
    simp [rotate_apply, hh, hg, hx', hz', mul_assoc, whisker_whisker]
  have s₁ : (presentation R P).Congr lam (z' ++ y ++ y') (y' ++ y ++ x')
      ((quiver R).whisker k [] y' h * (quiver R).whisker k y' [] g)
      ((quiver R).whisker k (z' ++ y ++ y') [] g * (quiver R).whisker k [] (y' ++ y ++ x') h) := by
    simpa using slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := y') (v := []) hhm hgm
  have s₂ : (presentation R P).Congr lam (z' ++ y ++ y' ++ y ++ x') x'
      ((quiver R).whisker k [] (y' ++ y ++ x') h * (quiver R).whisker k [] x' (nestedCap k R y'))
      ((quiver R).whisker k (z' ++ y) x' (nestedCap k R y') * (quiver R).whisker k [] x' h) := by
    simpa [hy'] using slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := x') hhm
      (nestedCap_swapReverse_mem (k := k) y)
  have s₃ : (presentation R P).Congr lam z' (z' ++ y ++ y' ++ y ++ x')
      ((quiver R).whisker k z' [] (nestedCup k R y) * (quiver R).whisker k (z' ++ y ++ y') [] g)
      ((quiver R).whisker k z' [] g * (quiver R).whisker k z' (y ++ x') (nestedCup k R y)) := by
    simpa [hy'] using slide_strands (R := R) (P := P) (lam := lam) (u := z') (m := []) (v := [])
      (nestedCup_mem (k := k) y) hgm
  have hz : (presentation R P).Congr lam (z' ++ y ++ x') (z' ++ y ++ x')
      ((quiver R).whisker k z' (y ++ x') (nestedCup k R y) * (quiver R).whisker k (z' ++ y) x'
          (nestedCap k R y')) 1 := by
    simpa [whisker_whisker, hy'] using
      (zigzag (R := R) (P := P) (lam + R.seqWeight x') y).whisker z' x'
  have hgw : (quiver R).whisker k z' [] g ∈ (quiver R).diagrams k z' (z' ++ y ++ x') := by
    simpa using whisker_mem_diagrams z' [] hgm
  have hgw' : (quiver R).whisker k (z' ++ y ++ y') [] g ∈
      (quiver R).diagrams k (z' ++ y ++ y') (z' ++ y ++ y' ++ y ++ x') := by
    simpa using whisker_mem_diagrams (z' ++ y ++ y') [] hgm
  have hhw : (quiver R).whisker k [] x' h ∈ (quiver R).diagrams k (z' ++ y ++ x') x' := by
    simpa using whisker_mem_diagrams [] x' hhm
  have hcw : (quiver R).whisker k (z' ++ y) x' (nestedCap k R y') * (quiver R).whisker k [] x' h ∈
      (quiver R).diagrams k (z' ++ y ++ y' ++ y ++ x') x' :=
    mul_mem_diagrams (y := z' ++ y ++ x') (by
      simpa [hy'] using
        whisker_mem_diagrams (z' ++ y) x' (nestedCap_swapReverse_mem (k := k) y)) hhw
  rw [e₁, e₂]
  refine (Congr.mul_left (S := presentation R P) hcy (s₁.mul_right hcap)).trans ?_
  refine (Congr.of_eq (by rw [mul_assoc])).trans
    ((Congr.mul_left (S := presentation R P) hcy (Congr.mul_left (S := presentation R P) hgw'
        s₂)).trans
        ?_)
  refine (Congr.of_eq (by rw [← mul_assoc])).trans ((s₃.mul_right hcw).trans ?_)
  have := Congr.mul_left (S := presentation R P) hgw (hz.mul_right hhw)
  simpa [mul_assoc] using this

/-- Rotation moves strands added on the left to the right. -/
lemma rotate_whisker_left (u : SignedSequence I) (ha : a ∈ (quiver R).diagrams k x y) :
    (presentation R P).Congr lam (swapReverse (u ++ y)) (swapReverse (u ++ x))
      (rotate k R (u ++ x) (u ++ y) ((quiver R).whisker k u [] a))
      ((quiver R).whisker k [] (swapReverse u) (rotate k R x y a)) := by
  set x' := swapReverse x with hx'
  set y' := swapReverse y with hy'
  set u' := swapReverse u with hu'
  have e : rotate k R (u ++ x) (u ++ y) ((quiver R).whisker k u [] a) =
      (quiver R).whisker k (y' ++ u') [] (nestedCup k R u) *
        (((quiver R).whisker k (y' ++ u' ++ u) u' (nestedCup k R x * (quiver R).whisker k [] x' a) *
            (quiver R).whisker k y' (y ++ x' ++ u') (nestedCap k R u')) *
          (quiver R).whisker k [] (x' ++ u') (nestedCap k R y')) := by
    simp [rotate_apply, nestedCup_append, nestedCap_append, whisker_whisker, hx', hy', hu',
      mul_assoc]
  have hg : nestedCup k R x * (quiver R).whisker k [] x' a ∈ (quiver R).diagrams k [] (y ++ x') :=
    mul_mem_diagrams (nestedCup_mem x) (by simpa [hx'] using whisker_mem_diagrams [] x' ha)
  have s : (presentation R P).Congr lam (y' ++ u' ++ u ++ u') (y' ++ y ++ x' ++ u')
      ((quiver R).whisker k (y' ++ u' ++ u) u' (nestedCup k R x * (quiver R).whisker k [] x' a) *
        (quiver R).whisker k y' (y ++ x' ++ u') (nestedCap k R u'))
      ((quiver R).whisker k y' u' (nestedCap k R u') *
        (quiver R).whisker k y' u' (nestedCup k R x * (quiver R).whisker k [] x' a)) := by
    simpa [hu'] using (slide_strands (R := R) (P := P) (lam := lam) (u := y') (m := []) (v := u')
      (nestedCap_swapReverse_mem (k := k) u) hg).symm
  have hz : (presentation R P).Congr lam (y' ++ u') (y' ++ u')
      ((quiver R).whisker k (y' ++ u') [] (nestedCup k R u) * (quiver R).whisker k y' u'
          (nestedCap k R u')) 1 := by
    simpa [whisker_whisker, hu'] using
      (zigzag_reverse (R := R) (P := P) (lam + R.seqWeight []) u).whisker y' []
  have hcu : (quiver R).whisker k (y' ++ u') [] (nestedCup k R u) ∈
      (quiver R).diagrams k (y' ++ u') (y' ++ u' ++ u ++ u') := by
    simpa [hu'] using whisker_mem_diagrams (y' ++ u') [] (nestedCup_mem (k := k) u)
  have hcy : (quiver R).whisker k [] (x' ++ u') (nestedCap k R y') ∈
      (quiver R).diagrams k (y' ++ y ++ x' ++ u') (x' ++ u') := by
    simpa [hy'] using
      whisker_mem_diagrams [] (x' ++ u') (nestedCap_swapReverse_mem (k := k) y)
  have hgw : (quiver R).whisker k y' u' (nestedCup k R x * (quiver R).whisker k [] x' a) ∈
      (quiver R).diagrams k (y' ++ u') (y' ++ y ++ x' ++ u') := by
    simpa using whisker_mem_diagrams y' u' hg
  rw [swapReverse_append, swapReverse_append, e]
  refine (Congr.mul_left (S := presentation R P) hcu (s.mul_right hcy)).trans ?_
  have := hz.mul_right (mul_mem_diagrams hgw hcy)
  simpa [rotate_apply, whisker_whisker, mul_assoc, hx', hy', hu'] using this

/-- Rotation moves strands added on the right to the left. -/
lemma rotate_whisker_right (v : SignedSequence I) (ha : a ∈ (quiver R).diagrams k x y) :
    (presentation R P).Congr lam (swapReverse (y ++ v)) (swapReverse (x ++ v))
      (rotate k R (x ++ v) (y ++ v) ((quiver R).whisker k [] v a))
      ((quiver R).whisker k (swapReverse v) [] (rotate k R x y a)) := by
  set x' := swapReverse x with hx'
  set y' := swapReverse y with hy'
  set v' := swapReverse v with hv'
  have e : rotate k R (x ++ v) (y ++ v) ((quiver R).whisker k [] v a) =
      (quiver R).whisker k (v' ++ y') [] (nestedCup k R x) *
        (((quiver R).whisker k (v' ++ y' ++ x) x' (nestedCup k R v) *
            (quiver R).whisker k v' x' ((quiver R).whisker k y' (v ++ v') a *
              (quiver R).whisker k [] (v ++ v') (nestedCap k R y'))) *
          (quiver R).whisker k [] (v' ++ x') (nestedCap k R v')) := by
    simp [rotate_apply, nestedCup_append, nestedCap_append, whisker_whisker, hx', hy', hv',
      mul_assoc]
  set f := (quiver R).whisker k y' [] a * nestedCap k R y' with hf
  have hfm : f ∈ (quiver R).diagrams k (y' ++ x) [] :=
    mul_mem_diagrams (by simpa using whisker_mem_diagrams y' [] ha)
      (by simpa [hy'] using nestedCap_swapReverse_mem (k := k) y)
  have e' : (quiver R).whisker k v' x' ((quiver R).whisker k y' (v ++ v') a *
      (quiver R).whisker k [] (v ++ v') (nestedCap k R y')) = (quiver R).whisker k v'
          (v ++ v' ++ x') f := by
    simp [hf, whisker_whisker]
  have s : (presentation R P).Congr lam (v' ++ y' ++ x ++ x') (v' ++ v ++ v' ++ x')
      ((quiver R).whisker k (v' ++ y' ++ x) x' (nestedCup k R v) * (quiver R).whisker k v'
          (v ++ v' ++ x') f)
      ((quiver R).whisker k v' x' f * (quiver R).whisker k v' x' (nestedCup k R v)) := by
    simpa [hv'] using (slide_strands (R := R) (P := P) (lam := lam) (u := v') (m := []) (v := x')
        hfm
      (nestedCup_mem (k := k) v)).symm
  have hz : (presentation R P).Congr lam (v' ++ x') (v' ++ x')
      ((quiver R).whisker k v' x' (nestedCup k R v) * (quiver R).whisker k [] (v' ++ x')
          (nestedCap k R v')) 1 := by
    simpa [whisker_whisker, hv'] using
      (zigzag_reverse (R := R) (P := P) (lam + R.seqWeight x') v).whisker [] x'
  have hcx : (quiver R).whisker k (v' ++ y') [] (nestedCup k R x) ∈
      (quiver R).diagrams k (v' ++ y') (v' ++ y' ++ x ++ x') := by
    simpa [hx'] using whisker_mem_diagrams (v' ++ y') [] (nestedCup_mem (k := k) x)
  have hcv : (quiver R).whisker k [] (v' ++ x') (nestedCap k R v') ∈
      (quiver R).diagrams k (v' ++ v ++ v' ++ x') (v' ++ x') := by
    simpa [hv'] using
      whisker_mem_diagrams [] (v' ++ x') (nestedCap_swapReverse_mem (k := k) v)
  have hfw : (quiver R).whisker k v' x' f ∈ (quiver R).diagrams k (v' ++ y' ++ x ++ x') (v' ++ x')
      := by
    simpa using whisker_mem_diagrams v' x' hfm
  rw [swapReverse_append, swapReverse_append, e, e']
  refine (Congr.mul_left (S := presentation R P) hcx (s.mul_right hcv)).trans ?_
  have := Congr.mul_left (S := presentation R P) hcx (Congr.mul_left (S := presentation R P) hfw hz)
  simpa [rotate_apply, hf, whisker_whisker, mul_assoc, hx', hy', hv'] using this

end CategorifiedQuantumGroup

end Canon
