import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.MeetsOnce
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.VertexMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Mathlib.CategoryTheory.Groupoid

/-!
# The groupoid of paths of cut systems

Paths of cut systems modulo homotopy are the morphisms of a groupoid on the systems. Each step
gives a morphism, every morphism is a composite of these, and each face gives an equation.

## Main definitions

* `CutVertex.PathClass x y`: classes of paths from `x` to `y`; they form a groupoid;
* `CutVertex.ofStep`: the class of one step.

## Main results

* `CutVertex.isHomotopic_of_mk_eq`: paths of one class are homotopic;
* `CutVertex.PathClass.induction`: every class is a composite of steps.
-/

noncomputable section

open Set CategoryTheory
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

namespace CutVertex

variable {n : ℕ} {x y z : CutVertex n F}

/-- A disjoint step may be reversed. -/
theorem IsDisjointStepAt.symm {i : Fin n} (h : IsDisjointStepAt i x y) : IsDisjointStepAt i y x :=
  ⟨h.1.symm, fun j hj => (h.2 j hj).symm⟩

/-- A simple step may be reversed. -/
theorem IsSimpleStepAt.symm {i : Fin n} (h : IsSimpleStepAt i x y) : IsSimpleStepAt i y x :=
  ⟨h.1.symm, fun j hj => (h.2 j hj).symm⟩

/-- A step at a place may be reversed. -/
theorem IsStepAt.symm {i : Fin n} (h : IsStepAt i x y) : IsStepAt i y x :=
  h.imp IsDisjointStepAt.symm IsSimpleStepAt.symm

/-- A disjoint step is neutral. -/
theorem IsDisjointStepAt.isNeutralStep {i : Fin n} (h : IsDisjointStepAt i x y) :
    x.IsNeutralStep y :=
  .inr ⟨i, Equiv.refl _, h.1, h.2⟩

/-- A step at a place is a step. -/
theorem IsStepAt.isStep {i : Fin n} (h : IsStepAt i x y) : x.IsStep y :=
  h.elim (fun h => .inl h.isNeutralStep) fun h => .inr ⟨i, h⟩

/-- A simple step at a place is a step. -/
theorem IsSimpleStepAt.isStep {i : Fin n} (h : IsSimpleStepAt i x y) : x.IsStep y := .inr ⟨i, h⟩

/-- A neutral step may be reversed. -/
theorem IsNeutralStep.symm (h : x.IsNeutralStep y) : y.IsNeutralStep x := by
  rcases h with h | ⟨i, σ, hd, hk⟩
  · exact .inl h.symm
  · refine .inr ⟨σ i, σ.symm, ?_, fun j hj => ?_⟩
    · rw [σ.symm_apply_apply]
      exact hd.symm
    · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h, σ.apply_symm_apply])
      rw [hk _ hne, σ.apply_symm_apply]

/-- A step may be reversed. -/
theorem IsStep.symm (h : x.IsStep y) : y.IsStep x :=
  h.imp IsNeutralStep.symm fun ⟨i, hi⟩ => ⟨i, hi.symm⟩

/-- A reversed path is a path. -/
theorem IsPath.reverse {p : List (CutVertex n F)} (h : IsPath p) : IsPath p.reverse :=
  (List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm) :)

/-- A path from `x` to `y`. -/
def IsPathBetween (x y : CutVertex n F) (p : List (CutVertex n F)) : Prop :=
  IsPath p ∧ p.head? = some x ∧ p.getLast? = some y

/-- A path from `x` to `y` is `x` followed by the rest. -/
theorem IsPathBetween.exists_cons {p : List (CutVertex n F)} (h : IsPathBetween x y p) :
    ∃ r, p = x :: r := by
  obtain ⟨-, hx, -⟩ := h
  cases p with
  | nil => simp at hx
  | cons a r => exact ⟨r, by simp_all⟩

/-- A path from `y` to `z` is joined to one from `x` to `y`. -/
theorem IsPathBetween.append {p q : List (CutVertex n F)} (hp : IsPathBetween x y p)
    (hq : IsPathBetween y z q) : IsPathBetween x z (p ++ q.tail) := by
  obtain ⟨r, rfl⟩ := hq.exists_cons
  obtain ⟨hp, hpx, hpy⟩ := hp
  obtain ⟨hq, -, hqz⟩ := hq
  obtain ⟨s, rfl⟩ : ∃ s, p = s ++ [y] := List.getLast?_eq_some_iff.1 hpy
  refine ⟨?_, ?_, ?_⟩
  · show IsPath ((s ++ [y]) ++ r)
    rw [List.append_assoc, List.singleton_append]
    exact List.isChain_split.2 ⟨hp, hq⟩
  · show ((s ++ [y]) ++ r).head? = _
    rw [List.head?_append, hpx]
    rfl
  · show ((s ++ [y]) ++ r).getLast? = _
    rw [List.append_assoc, List.singleton_append, List.getLast?_append, hqz]
    rfl

/-- Equal paths are homotopic. -/
theorem isHomotopic_of_eq {p q : List (CutVertex n F)} (h : p = q) : IsHomotopic p q :=
  h ▸ .refl _

/-- The two sides of a face have the same ends, and both have one. -/
theorem Face.ends {s t : List (CutVertex n F)} (h : Face s t) :
    s.head? = t.head? ∧ s.getLast? = t.getLast? ∧ s ≠ [] ∧ t ≠ [] := by
  cases h <;> simp

/-- A change inside a path keeps its ends. -/
theorem IsMove.ends {p q : List (CutVertex n F)} (h : IsMove p q) :
    p.head? = q.head? ∧ p.getLast? = q.getLast? := by
  obtain ⟨u, v, s, t, hst, rfl, rfl, -⟩ := h
  obtain ⟨hh, hl, -⟩ := hst.ends
  simp only [List.head?_append, List.getLast?_append, hh, hl, and_self]

/-- Homotopic lists are both paths or neither is. -/
theorem IsHomotopic.isPath_iff {p q : List (CutVertex n F)} (h : IsHomotopic p q) :
    IsPath p ↔ IsPath q := by
  induction h with
  | rel a b h => obtain ⟨u, v, s, t, -, -, -, ha, hb⟩ := h; exact iff_of_true ha hb
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Homotopic lists have the same ends. -/
theorem IsHomotopic.ends {p q : List (CutVertex n F)} (h : IsHomotopic p q) :
    p.head? = q.head? ∧ p.getLast? = q.getLast? := by
  induction h with
  | rel a b h => exact h.ends
  | refl => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

/-- A homotopy between paths stays inside a longer path. -/
theorem IsHomotopic.append_append {p q a b : List (CutVertex n F)} (h : IsHomotopic p q)
    (hpath : IsPath (a ++ p ++ b)) : IsHomotopic (a ++ p ++ b) (a ++ q ++ b) := by
  suffices key : ∀ p q, IsHomotopic p q → IsPath (a ++ p ++ b) ∨ IsPath (a ++ q ++ b) →
      IsHomotopic (a ++ p ++ b) (a ++ q ++ b) ∧ IsPath (a ++ p ++ b) ∧ IsPath (a ++ q ++ b) from
    (key p q h (.inl hpath)).1
  intro p q h
  induction h with
  | rel s t h =>
    intro hor
    obtain ⟨hh, hl⟩ := h.ends
    obtain ⟨u, v, s', t', hst, rfl, rfl, hp, hq⟩ := h
    have hiff : IsPath (a ++ (u ++ s' ++ v) ++ b) ↔ IsPath (a ++ (u ++ t' ++ v) ++ b) := by
      simp only [IsPath, List.isChain_append, List.getLast?_append, hl] at hp hq hh ⊢
      have := iff_of_true hp hq
      simp only [hh, this]
    have hboth : IsPath (a ++ (u ++ s' ++ v) ++ b) ∧ IsPath (a ++ (u ++ t' ++ v) ++ b) :=
      hor.elim (fun h => ⟨h, hiff.1 h⟩) fun h => ⟨hiff.2 h, h⟩
    exact ⟨.rel _ _ ⟨a ++ u, v ++ b, s', t', hst, by simp, by simp, hboth⟩, hboth⟩
  | refl => exact fun h => ⟨.refl _, h.elim id id, h.elim id id⟩
  | symm _ _ _ ih =>
    intro h
    obtain ⟨hh, h₁, h₂⟩ := ih h.symm
    exact ⟨hh.symm, h₂, h₁⟩
  | trans _ _ _ _ _ ih ih' =>
    rintro (h | h)
    · obtain ⟨hh, h₁, h₂⟩ := ih (.inl h)
      obtain ⟨hh', -, h₃⟩ := ih' (.inl h₂)
      exact ⟨hh.trans _ _ _ hh', h₁, h₃⟩
    · obtain ⟨hh', h₂, h₃⟩ := ih' (.inr h)
      obtain ⟨hh, h₁, -⟩ := ih (.inr h₂)
      exact ⟨hh.trans _ _ _ hh', h₁, h₃⟩

/-- Classes of paths from `x` to `y` up to homotopy. -/
def PathClass (x y : CutVertex n F) : Type :=
  Quot fun p q : {p // IsPathBetween x y p} => IsHomotopic p.1 q.1

/-- The class of a path. -/
def PathClass.mk (p : List (CutVertex n F)) (hp : IsPathBetween x y p) : PathClass x y :=
  Quot.mk _ ⟨p, hp⟩

/-- Homotopic paths are of one class. -/
theorem PathClass.mk_eq_mk {p q : List (CutVertex n F)} {hp : IsPathBetween x y p}
    {hq : IsPathBetween x y q} (h : IsHomotopic p q) : mk p hp = mk q hq :=
  Quot.sound h

/-- Paths of one class are homotopic. -/
theorem isHomotopic_of_mk_eq {p q : List (CutVertex n F)} {hp : IsPathBetween x y p}
    {hq : IsPathBetween x y q} (h : PathClass.mk p hp = PathClass.mk q hq) : IsHomotopic p q := by
  suffices key : ∀ a b, Relation.EqvGen
      (fun p q : {p // IsPathBetween x y p} => IsHomotopic p.1 q.1) a b →
      IsHomotopic a.1 b.1 from
    key ⟨p, hp⟩ ⟨q, hq⟩ (Quot.eqvGen_exact h)
  intro a b h
  induction h with
  | rel _ _ h => exact h
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Concatenation of classes. -/
def PathClass.comp (f : PathClass x y) (g : PathClass y z) : PathClass x z :=
  Quot.liftOn₂ f g (fun p q => mk _ (p.2.append q.2))
    (fun p q q' h => mk_eq_mk (by
      obtain ⟨r, hr⟩ := q.2.exists_cons
      obtain ⟨r', hr'⟩ := q'.2.exists_cons
      obtain ⟨s, hs⟩ : ∃ s, p.1 = s ++ [y] := List.getLast?_eq_some_iff.1 p.2.2.2
      have hp := (p.2.append q.2).1
      rw [hr, hr'] at h
      rw [hs, hr, hr'] at *
      simp only [List.tail_cons, List.append_assoc, List.singleton_append] at hp ⊢
      simpa using h.append_append (a := s) (b := []) (by simpa using hp)))
    (fun p p' q h => mk_eq_mk (by
      simpa using h.append_append (a := []) (b := q.1.tail)
        (by simpa using (p.2.append q.2).1)))

/-- The class of the constant path. -/
def PathClass.one (x : CutVertex n F) : PathClass x x :=
  mk [x] ⟨List.isChain_singleton x, rfl, rfl⟩

/-- The classes of paths form a category. -/
instance instCategory : Category.{0} (CutVertex n F) where
  Hom := PathClass
  id := PathClass.one
  comp := PathClass.comp
  id_comp f := by
    induction f using Quot.ind with
    | _ p =>
      obtain ⟨r, hr⟩ := p.2.exists_cons
      exact PathClass.mk_eq_mk (isHomotopic_of_eq (by simp [hr]))
  comp_id f := by
    induction f using Quot.ind with
    | _ p => exact PathClass.mk_eq_mk (isHomotopic_of_eq (by simp))
  assoc f g h := by
    induction f using Quot.ind with
    | _ p => induction g using Quot.ind with
      | _ q => induction h using Quot.ind with
        | _ r =>
          obtain ⟨s, hs⟩ := q.2.exists_cons
          exact PathClass.mk_eq_mk (isHomotopic_of_eq (by simp [hs]))

/-- The class of one step. -/
def ofStep (h : x.IsStep y) : x ⟶ y :=
  PathClass.mk [x, y] ⟨List.IsChain.cons_cons h (List.isChain_singleton y), rfl, rfl⟩

/-- The class of a path is that of its first step followed by that of the rest. -/
theorem mk_cons_cons {w : CutVertex n F} {r : List (CutVertex n F)}
    (hp : IsPathBetween x y (x :: w :: r)) :
    (PathClass.mk _ hp : x ⟶ y) = ofStep (List.isChain_cons_cons.1 hp.1).1 ≫
      PathClass.mk (w :: r) ⟨(List.isChain_cons_cons.1 hp.1).2, rfl, by simpa using hp.2.2⟩ :=
  PathClass.mk_eq_mk (isHomotopic_of_eq (by simp))

/-- What holds for the identities and is kept by a step in front holds for every class. -/
theorem PathClass.induction {P : ∀ {x y : CutVertex n F}, (x ⟶ y) → Prop}
    (one : ∀ x, P (𝟙 x)) (step : ∀ {x y z : CutVertex n F} (h : x.IsStep y) (f : y ⟶ z),
      P f → P (ofStep h ≫ f))
    {x y : CutVertex n F} (f : x ⟶ y) : P f := by
  induction f using Quot.ind with
  | _ p =>
    obtain ⟨p, hp⟩ := p
    obtain ⟨r, rfl⟩ := hp.exists_cons
    induction r generalizing x with
    | nil =>
      obtain rfl : x = y := by simpa using hp.2.2
      exact one x
    | cons w r ih =>
      change P (PathClass.mk _ hp)
      rw [mk_cons_cons hp]
      exact step _ _ (ih _)

/-- A path followed by its reverse is homotopic to the constant path. -/
theorem isHomotopic_append_reverse : ∀ (r : List (CutVertex n F)) (x : CutVertex n F),
    IsPath (x :: r) → IsHomotopic (x :: r ++ (x :: r).reverse.tail) [x]
  | [], x, _ => isHomotopic_of_eq (by simp)
  | w :: r, x, h => by
    obtain ⟨hxw, hr⟩ := List.isChain_cons_cons.1 h
    have ih := isHomotopic_append_reverse r w hr
    have hz : IsPath [x, w, x] :=
      List.IsChain.cons_cons hxw (List.IsChain.cons_cons hxw.symm (List.isChain_singleton x))
    have hsplit : x :: w :: r ++ (x :: w :: r).reverse.tail =
        [x] ++ (w :: r ++ (w :: r).reverse.tail) ++ [x] := by
      obtain ⟨a, s, hs⟩ : ∃ a s, (w :: r).reverse = a :: s := by
        cases hrev : (w :: r).reverse with
        | nil => simp at hrev
        | cons a s => exact ⟨a, s, rfl⟩
      rw [List.reverse_cons (a := x), hs]
      simp
    rw [hsplit]
    refine .trans _ _ _ ?_ (.rel _ _ ⟨[], [], _, _, .backtrack hxw hxw.symm, by simp, by simp,
      hz, List.isChain_singleton x⟩)
    have hrev := ih.ends
    simpa using (IsHomotopic.append_append (a := [x]) (b := [x]) ih.symm (by simpa using hz)).symm

/-- The reversed path runs backwards. -/
theorem IsPathBetween.reverse {p : List (CutVertex n F)} (h : IsPathBetween x y p) :
    IsPathBetween y x p.reverse :=
  ⟨h.1.reverse, by rw [List.head?_reverse, h.2.2], by rw [List.getLast?_reverse, h.2.1]⟩

/-- The class of a path and of its reverse cancel. -/
theorem mk_comp_mk_reverse {p : List (CutVertex n F)} (hp : IsPathBetween x y p) :
    (PathClass.mk p hp : x ⟶ y) ≫ PathClass.mk p.reverse hp.reverse = 𝟙 x := by
  obtain ⟨r, rfl⟩ := hp.exists_cons
  exact PathClass.mk_eq_mk (isHomotopic_append_reverse r x hp.1)

/-- The class of the reverse and of the path cancel. -/
theorem mk_reverse_comp_mk {p : List (CutVertex n F)} (hp : IsPathBetween x y p) :
    (PathClass.mk p.reverse hp.reverse : y ⟶ x) ≫ PathClass.mk p hp = 𝟙 y := by
  have h := mk_comp_mk_reverse hp.reverse
  simpa only [List.reverse_reverse] using h

/-- The classes of paths form a groupoid. -/
instance instGroupoid : Groupoid (CutVertex n F) where
  inv {x y} f := Quot.lift
    (fun p : {p // IsPathBetween x y p} => (PathClass.mk p.1.reverse p.2.reverse : y ⟶ x))
    (fun p q h => by
      have hpq : (PathClass.mk p.1 p.2 : x ⟶ y) = PathClass.mk q.1 q.2 := PathClass.mk_eq_mk h
      change (PathClass.mk p.1.reverse p.2.reverse : y ⟶ x) = PathClass.mk q.1.reverse q.2.reverse
      rw [← Category.comp_id (X := y) (Y := x) (PathClass.mk p.1.reverse p.2.reverse)]
      rw [← mk_comp_mk_reverse q.2, ← Category.assoc, ← hpq, mk_reverse_comp_mk,
        Category.id_comp]) f
  inv_comp f := by
    induction f using Quot.ind with
    | _ p => exact mk_reverse_comp_mk p.2
  comp_inv f := by
    induction f using Quot.ind with
    | _ p => exact mk_comp_mk_reverse p.2

/-- A step followed by the step back is trivial. -/
@[simp] theorem ofStep_comp_ofStep_symm (h : x.IsStep y) (h' : y.IsStep x) :
    ofStep h ≫ ofStep h' = 𝟙 x :=
  Groupoid.comp_inv (ofStep h)

/-- A face gives an equation of the classes of its sides. -/
theorem mk_eq_mk_of_face {s t : List (CutVertex n F)} (h : Face s t)
    {hs : IsPathBetween x y s} {ht : IsPathBetween x y t} :
    (PathClass.mk s hs : x ⟶ y) = PathClass.mk t ht :=
  PathClass.mk_eq_mk (.rel _ _ ⟨[], [], s, t, h, by simp, by simp, hs.1, ht.1⟩)

/-- A step from a system to itself is trivial. -/
@[simp] theorem ofStep_self (h : x.IsStep x) : ofStep h = 𝟙 x :=
  mk_eq_mk_of_face .trivial

/-- Two neutral steps make one. -/
theorem ofStep_comp_neutral {h₁ : x.IsStep y} {h₂ : y.IsStep z} {h₃ : x.IsStep z}
    (n₁ : x.IsNeutralStep y) (n₂ : y.IsNeutralStep z) (n₃ : x.IsNeutralStep z) :
    ofStep h₁ ≫ ofStep h₂ = ofStep h₃ :=
  mk_eq_mk_of_face (.neutral n₁ n₂ n₃)

/-- An isotopy commutes with a simple step. -/
theorem ofStep_comp_transport {x' y' : CutVertex n F} {h₁ : x.IsStep x'} {h₂ : x'.IsStep y'}
    {h₃ : x.IsStep y} {h₄ : y.IsStep y'} (h : F → F) (σ : Equiv.Perm (Fin n))
    (hh : IsCompactlyIsotopicToId (𝓡 2) h)
    (hx : ∀ i, h '' (x.curve i).range = (x'.curve (σ i)).range)
    (hy : ∀ i, h '' (y.curve i).range = (y'.curve (σ i)).range) (s : x.IsSimpleStep y)
    (s' : x'.IsSimpleStep y') :
    ofStep h₁ ≫ ofStep h₂ = ofStep h₃ ≫ ofStep h₄ :=
  mk_eq_mk_of_face (.transport h σ hh hx hy s s')

/-- Across a triangle of three curves crossing once, the third the twisted first. -/
theorem ofStep_comp_triangle {i : Fin n} {e : ℝ × ℝ → F} (ε : ℤˣ) {h : F → F}
    (h₁ : IsSimpleStepAt i x y) (h₂ : IsSimpleStepAt i y z) (h₃ : IsSimpleStepAt i x z)
    (he : IsAnnularBand (𝓡 2) e) (hcore : range (fun t => e (t, 0)) = (y.curve i).range)
    (hh : IsCompactlyIsotopicToId (𝓡 2) h)
    (him : h '' (Band.twist e (ε : ℤ) '' (x.curve i).range) = (z.curve i).range) :
    ofStep h₁.isStep ≫ ofStep h₂.isStep = ofStep h₃.isStep :=
  mk_eq_mk_of_face (.triangle i ε h₁ h₂ h₃ he hcore hh him)

/-- Across two disjoint curves crossed once by a third. -/
theorem ofStep_comp_slide {i : Fin n} (h₁ : IsDisjointStepAt i x y) (h₂ : IsSimpleStepAt i y z)
    (h₃ : IsSimpleStepAt i x z) :
    ofStep (IsStepAt.isStep (.inl h₁)) ≫ ofStep h₂.isStep = ofStep h₃.isStep :=
  mk_eq_mk_of_face (.slide i h₁ h₂ h₃)

/-- Replacements in different places commute. -/
theorem ofStep_comp_square {y' : CutVertex n F} {i j : Fin n} (hij : i ≠ j)
    (h₁ : IsStepAt i x y) (h₂ : IsStepAt j y z) (h₃ : IsStepAt j x y') (h₄ : IsStepAt i y' z) :
    ofStep h₁.isStep ≫ ofStep h₂.isStep = ofStep h₃.isStep ≫ ofStep h₄.isStep :=
  mk_eq_mk_of_face (.square i j hij h₁ h₂ h₃ h₄)

/-- Paths with the same ends are homotopic when their classes agree. -/
theorem isHomotopic_of_classes_eq (h : ∀ {x y : CutVertex n F} (f g : x ⟶ y), f = g)
    {p q : List (CutVertex n F)} (hp : IsPath p) (hq : IsPath q) (hhead : p.head? = q.head?)
    (hlast : p.getLast? = q.getLast?) : IsHomotopic p q := by
  cases p with
  | nil =>
    obtain rfl : q = [] := List.head?_eq_none_iff.1 hhead.symm
    exact .refl _
  | cons x p =>
    set y := (x :: p).getLast (List.cons_ne_nil x p)
    have hy : (x :: p).getLast? = some y := List.getLast?_eq_some_getLast _
    exact isHomotopic_of_mk_eq (hp := ⟨hp, rfl, hy⟩)
      (hq := ⟨hq, hhead.symm, hlast.symm.trans hy⟩) (h _ _)

end CutVertex

end Canon
