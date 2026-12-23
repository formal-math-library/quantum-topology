import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Pairings with windings

An annular diagram lifts to the universal cover; it is recorded by the other end of each curve
together with the number of periods that the curve crosses.  Gluing is done one pair of points at
a time, counting the closed curves with winding zero and with non-zero winding.  The main result
is that the order of the gluings does not matter.
-/

namespace AnnularTL.Winding
variable {W : Type*} [DecidableEq W]

/-- Two points `y`, `y'` of a pairing with windings are glued: they leave the pairing and their partners are joined, the windings adding up. -/
def glueArc (σ : W → W × ℤ) (y y' : W) : W → W × ℤ := fun z =>
  if z = y ∨ z = y' then (z, 0)
  else if (σ z).1 = y then ((σ y').1, (σ z).2 + (σ y').2)
  else if (σ z).1 = y' then ((σ y).1, (σ z).2 + (σ y).2)
  else σ z

/-- One gluing together with the numbers of closed curves of winding zero and of non-zero winding that it closes. -/
def glueStep (s : (W → W × ℤ) × ℕ × ℕ) (yy : W × W) : (W → W × ℤ) × ℕ × ℕ :=
  (glueArc s.1 yy.1 yy.2,
    if (s.1 yy.1).1 = yy.2 then
      (if (s.1 yy.1).2 = 0 then (s.2.1 + 1, s.2.2) else (s.2.1, s.2.2 + 1))
    else s.2)

/-- A pairing with windings whose fixed points are the points of `S`. -/
structure IsPartial (σ : W → W × ℤ) (S : Set W) : Prop where
  symm : ∀ x, σ (σ x).1 = (x, -(σ x).2)
  fixed : ∀ x, (σ x).1 = x ↔ x ∈ S

/-- Gluing two points of a pairing with windings gives a pairing in which they are fixed. -/
theorem IsPartial.glueArc {σ : W → W × ℤ} {S : Set W} (h : IsPartial σ S) {y y' : W}
    (hy : y ∉ S) (hy' : y' ∉ S) (hne : y ≠ y') :
    IsPartial (glueArc σ y y') (insert y (insert y' S)) := by
  constructor
  · intro x
    have h1 := h.symm x
    have h2 := h.symm y
    have h3 := h.symm y'
    have h4 := h.fixed y
    have h5 := h.fixed y'
    have h6 := h.symm (σ x).1
    simp only [AnnularTL.Winding.glueArc]
    grind
  · intro x
    have h1 := h.symm x
    have h2 := h.symm y
    have h3 := h.symm y'
    have h4 := h.fixed y
    have h5 := h.fixed y'
    have h6 := h.fixed x
    simp only [AnnularTL.Winding.glueArc, Set.mem_insert_iff]
    grind

/-- Gluings of disjoint pairs of points commute, with their counts. -/
theorem glueStep_comm {σ : W → W × ℤ} {S : Set W} (h : IsPartial σ S) {c e : ℕ} {y y' u u' : W}
    (hne : y ≠ y') (hne' : u ≠ u')
    (h1 : y ≠ u) (h2 : y ≠ u') (h3 : y' ≠ u) (h4 : y' ≠ u') :
    glueStep (glueStep (σ, c, e) (y, y')) (u, u') = glueStep (glueStep (σ, c, e) (u, u')) (y, y') := by
  have s1 := h.symm y
  have s2 := h.symm y'
  have s3 := h.symm u
  have s4 := h.symm u'
  have f1 := h.fixed y
  have f2 := h.fixed y'
  have f3 := h.fixed u
  have f4 := h.fixed u'
  refine Prod.ext ?_ ?_
  · funext z
    have s5 := h.symm z
    simp only [glueStep, glueArc]
    grind
  · simp only [glueStep, glueArc]
    grind


/-- The pairs of a list are glued one after the other. -/
def glueList (s : (W → W × ℤ) × ℕ × ℕ) (l : List (W × W)) : (W → W × ℤ) × ℕ × ℕ := l.foldl glueStep s

/-- The points that occur in a list of pairs. -/
def ends (l : List (W × W)) : List W := l.flatMap fun p => [p.1, p.2]

omit [DecidableEq W] in
/-- The points of a list with a first pair. -/
theorem ends_cons (a : W × W) (l : List (W × W)) : ends (a :: l) = a.1 :: a.2 :: ends l := rfl

omit [DecidableEq W] in
/-- The points of a concatenation of lists of pairs. -/
theorem ends_append (l l' : List (W × W)) : ends (l ++ l') = ends l ++ ends l' := by simp [ends]

/-- A gluing adds to the counts what it adds to zero counts. -/
theorem glueStep_counts_add (σ : W → W × ℤ) (c e : ℕ) (yy : W × W) :
    glueStep (σ, c, e) yy = ((glueStep (σ, 0, 0) yy).1,
      c + (glueStep (σ, 0, 0) yy).2.1, e + (glueStep (σ, 0, 0) yy).2.2) := by
  simp only [glueStep]; split_ifs <;> simp

/-- Gluing a list adds to the counts what it adds to zero counts. -/
theorem glueList_counts_add (l : List (W × W)) (σ : W → W × ℤ) (c e : ℕ) :
    glueList (σ, c, e) l = ((glueList (σ, 0, 0) l).1,
      c + (glueList (σ, 0, 0) l).2.1, e + (glueList (σ, 0, 0) l).2.2) := by
  induction l generalizing σ c e with
  | nil => simp [glueList]
  | cons a l ih =>
    have h1 := glueStep_counts_add σ c e a
    simp only [glueList, List.foldl_cons] at ih ⊢
    rw [h1, ih]
    generalize hg : glueStep (σ, 0, 0) a = g
    obtain ⟨g1, g2, g3⟩ := g
    rw [ih g1 g2 g3]
    simp [Nat.add_assoc]

/-- Gluing a list of disjoint pairs gives a pairing whose new fixed points are their points. -/
theorem IsPartial.glueList {σ : W → W × ℤ} {S : Set W} (h : IsPartial σ S) {l : List (W × W)}
    (hl : (ends l).Nodup) (hS : ∀ x ∈ ends l, x ∉ S) (c e : ℕ) :
    IsPartial (glueList (σ, c, e) l).1 (S ∪ {x | x ∈ ends l}) := by
  induction l generalizing σ S c e with
  | nil => simpa [AnnularTL.Winding.glueList, ends] using h
  | cons a l ih =>
    obtain ⟨y, y'⟩ := a
    simp only [ends_cons, List.nodup_cons, List.mem_cons, not_or, forall_eq_or_imp] at hl hS
    have h' := h.glueArc (y := y) (y' := y') hS.1 hS.2.1 hl.1.1
    have := ih h' hl.2.2 (fun x hx => by
      simp only [Set.mem_insert_iff, not_or]
      exact ⟨fun e => hl.1.2 (e ▸ hx), fun e => hl.2.1 (e ▸ hx), hS.2.2 x hx⟩)
      (glueStep (σ, c, e) (y, y')).2.1 (glueStep (σ, c, e) (y, y')).2.2
    have hset : S ∪ {x | x ∈ ends ((y, y') :: l)} = insert y (insert y' S) ∪ {x | x ∈ ends l} := by
      ext x
      show (x ∈ S ∨ x ∈ ends ((y, y') :: l)) ↔ (x = y ∨ x = y' ∨ x ∈ S) ∨ x ∈ ends l
      simp only [ends_cons, List.mem_cons]
      tauto
    rw [hset]
    exact this

/-- The first pair of a list is glued first. -/
theorem glueList_cons (s : (W → W × ℤ) × ℕ × ℕ) (a : W × W) (l : List (W × W)) :
    glueList s (a :: l) = glueList (glueStep s a) l := rfl

/-- A concatenated list is glued in two rounds. -/
theorem glueList_append (s : (W → W × ℤ) × ℕ × ℕ) (l l' : List (W × W)) :
    glueList s (l ++ l') = glueList (glueList s l) l' := List.foldl_append ..

/-- The result of gluing disjoint pairs does not depend on their order. -/
theorem glueList_perm {l l' : List (W × W)} (hp : l.Perm l') : ∀ {σ : W → W × ℤ} {S : Set W},
    IsPartial σ S → (ends l).Nodup → (∀ x ∈ ends l, x ∉ S) → ∀ c e,
      glueList (σ, c, e) l = glueList (σ, c, e) l' := by
  induction hp with
  | nil => intros; rfl
  | cons a _ ih =>
    intro σ S h hl hS c e
    obtain ⟨y, y'⟩ := a
    simp only [ends_cons, List.nodup_cons, List.mem_cons, not_or, forall_eq_or_imp] at hl hS
    rw [glueList_cons, glueList_cons]
    exact ih (h.glueArc (y := y) (y' := y') hS.1 hS.2.1 hl.1.1) hl.2.2 (fun x hx => by
      simp only [Set.mem_insert_iff, not_or]
      exact ⟨fun e => hl.1.2 (e ▸ hx), fun e => hl.2.1 (e ▸ hx), hS.2.2 x hx⟩) _ _
  | swap a b l =>
    intro σ S h hl hS c e
    obtain ⟨y, y'⟩ := a
    obtain ⟨u, u'⟩ := b
    simp only [ends_cons, List.nodup_cons, List.mem_cons, not_or, forall_eq_or_imp] at hl hS
    rw [glueList_cons, glueList_cons, glueList_cons, glueList_cons]
    congr 1
    grind [glueStep_comm h]
  | trans h₁ _ ih₁ ih₂ =>
    intro σ S h hl hS c e
    have hp' : (ends _).Perm (ends _) := h₁.flatMap_right _
    exact (ih₁ h hl hS c e).trans
      (ih₂ h (hp'.nodup_iff.1 hl) (fun x hx => hS x (hp'.mem_iff.2 hx)) c e)

section Map
variable {V : Type*} [DecidableEq V] {g : V → W}

/-- A point with a winding is carried along a map of points. -/
def pushArc (g : V → W) (p : V × ℤ) : W × ℤ := (g p.1, p.2)

/-- Gluing commutes with an injective map of points and leaves alone what lies off its range. -/
theorem glueStep_map {τ : V → V × ℤ} {σ : W → W × ℤ} (hg : Function.Injective g)
    (hc : ∀ v, σ (g v) = pushArc g (τ v)) (c e : ℕ) (yy : V × V) :
    (∀ v, (glueStep (σ, c, e) (Prod.map g g yy)).1 (g v) =
        pushArc g ((glueStep (τ, c, e) yy).1 v)) ∧
      (glueStep (σ, c, e) (Prod.map g g yy)).2 = (glueStep (τ, c, e) yy).2 ∧
      ∀ w, w ∉ Set.range g → (σ w).1 ∉ Set.range g →
        (glueStep (σ, c, e) (Prod.map g g yy)).1 w = σ w := by
  obtain ⟨y, y'⟩ := yy
  refine ⟨fun v => ?_, ?_, fun w hw hw' => ?_⟩
  · simp only [glueStep, glueArc, Prod.map, hc, hg.eq_iff, pushArc]
    split_ifs <;> simp_all [pushArc]
  · simp only [glueStep, Prod.map, hc, hg.eq_iff, pushArc]
  · have h1 : w ≠ g y := fun h => hw ⟨y, h.symm⟩
    have h2 : w ≠ g y' := fun h => hw ⟨y', h.symm⟩
    have h3 : (σ w).1 ≠ g y := fun h => hw' ⟨y, h.symm⟩
    have h4 : (σ w).1 ≠ g y' := fun h => hw' ⟨y', h.symm⟩
    simp [glueStep, glueArc, Prod.map, h1, h2, h3, h4]

/-- Gluing a list commutes with an injective map of points and leaves alone what lies off its range. -/
theorem glueList_map {τ : V → V × ℤ} {σ : W → W × ℤ} (hg : Function.Injective g)
    (hc : ∀ v, σ (g v) = pushArc g (τ v)) (l : List (V × V)) (c e : ℕ) :
    (∀ v, (glueList (σ, c, e) (l.map (Prod.map g g))).1 (g v) =
        pushArc g ((glueList (τ, c, e) l).1 v)) ∧
      (glueList (σ, c, e) (l.map (Prod.map g g))).2 = (glueList (τ, c, e) l).2 ∧
      ∀ w, w ∉ Set.range g → (σ w).1 ∉ Set.range g →
        (glueList (σ, c, e) (l.map (Prod.map g g))).1 w = σ w := by
  induction l generalizing σ τ c e with
  | nil => exact ⟨hc, rfl, fun _ _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := glueStep_map hg hc c e a
    rw [List.map_cons, glueList_cons, glueList_cons]
    generalize hσ : glueStep (σ, c, e) (Prod.map g g a) = sσ at h1 h2 h3 ⊢
    generalize hτ : glueStep (τ, c, e) a = sτ at h1 h2 h3 ⊢
    obtain ⟨σ', cσ⟩ := sσ
    obtain ⟨τ', c', e'⟩ := sτ
    simp only at h2
    subst h2
    obtain ⟨k1, k2, k3⟩ := ih (σ := σ') (τ := τ') h1 c' e'
    refine ⟨k1, k2, fun w hw hw' => ?_⟩
    have h4 := h3 w hw hw'
    simp only at h4
    rw [k3 w hw (by rw [h4]; exact hw'), h4]

end Map


end AnnularTL.Winding
