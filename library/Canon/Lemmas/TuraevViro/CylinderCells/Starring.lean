/-
Starring an edge of a triangulated cylinder.
-/
import Canon.Lemmas.TuraevViro.CellMoves.StarringMoves
import Canon.Lemmas.TuraevViro.CylinderCells.Over

/-!
# Starring an edge of a triangulated cylinder

## Main results

* `TuraevViro.IsStarring.exists_isOver_iff`: a predicate that is kept by the moves of Balsam and
  Kirillov holds for a triangulated cylinder exactly when it holds after an edge has been starred.
-/

universe s

namespace TuraevViro.IsStarring

open BordismPresentation.StringNet DartComplex DecomposedCylinder Function Set
open scoped Manifold

variable {V : Type} {P P' : V → V → V → V → Prop} {u v w p : V}

/-- An edge on the boundary lies in two triangles there. -/
theorem _root_.TuraevViro.IsPositiveOrder.exists_swap (h : IsPositiveOrder P) {x : V}
    (hx : P u v x p) : ∃ y, P v u y p :=
  have ⟨y, _, hy⟩ := h.exists_glue (h.flip hx)
  ⟨y, h.flip hy⟩

variable (hs : IsStarring P P' u v w) (h : IsPositiveOrder P) (h' : IsPositiveOrder P')
  (hp : p ∉ s(u, v)) (hw : w ≠ p)
include hs h h' hp

/-- The new vertex is on the boundary only when the edge was. -/
theorem exists_of_boundary {a b c : V} (hP : P' a b c p) (hw : w ∈ [a, b, c]) :
    ∃ x, P u v x p := by
  obtain ⟨b, c, hP⟩ : ∃ b c, P' w b c p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [⟨_, _, hP⟩, ⟨_, _, h'.step hP⟩, ⟨_, _, h'.step (h'.step hP)⟩]
  have hm := hs.mem hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rw [Sym2.mem_iff, not_or] at hp
  suffices ∃ x, P u v x p ∨ P v u x p from this.elim fun x hx => hx.elim (fun h => ⟨x, h⟩)
    h.exists_swap
  rcases hm with (rfl | rfl | rfl) | rfl | rfl | rfl
  · exact ⟨c, .inr ((hs.fst_iff h h' Sym2.eq_swap).1 hP)⟩
  · exact ⟨b, .inl (h.step (h.step (h.turn_iff.1 (h.turn_iff.1
      ((hs.fst_iff h h' Sym2.eq_swap).1 (h'.turn_iff.1 hP))))))⟩
  · exact absurd rfl hp.1
  · exact ⟨c, .inl ((hs.fst_iff h h' rfl).1 hP)⟩
  · exact ⟨b, .inr (h.step (h.step (h.turn_iff.1 (h.turn_iff.1
      ((hs.fst_iff h h' rfl).1 (h'.turn_iff.1 hP))))))⟩
  · exact absurd rfl hp.2

section Carrier

variable {α : Type*} [DecidableEq α] {car : V → Finset α} (hcar : car w = car u ∪ car v)
include hcar

omit hs h h' hp in
theorem carrier_eq {a b : V} (e : s(a, b) = s(u, v)) : car w = car a ∪ car b := by
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hcar, hcar.trans (Finset.union_comm _ _)]

omit hs h h' hp in
/-- The halves of a triangle have the same carrier. -/
theorem carrier_halved (t : V × V × V) :
    car (halved u v w t).1 ∪ car (halved u v w t).2.1 ∪ car (halved u v w t).2.2 =
      car t.1 ∪ car t.2.1 ∪ car t.2.2 := by
  ext x
  unfold halved half
  split_ifs with e e'
  · simp only [carrier_eq hcar e, Finset.mem_union]
    tauto
  · rcases e' with e' | e' <;> simp only [carrier_eq hcar e', Finset.mem_union] <;> tauto
  · rfl

omit hp in
/-- The edge to the new vertex on the boundary separates two halves of a triangle. -/
theorem carrier_flip {a b x : V} (e : s(a, b) = s(u, v)) (hP : P a b x p)
    {t : OrderedTriangle P' p} (ht : t.1 = (x, w, b)) : t ∈ (h'.darts p).outer ∧
    car ((h'.darts p).flip t).1.1 ∪ car ((h'.darts p).flip t).1.2.1 ∪
      car ((h'.darts p).flip t).1.2.2 = car t.1.1 ∪ car t.1.2.1 ∪ car t.1.2.2 := by
  have h₁ : P' x w b p := h'.step (h'.step ((hs.fst_iff h h' e).2 hP))
  have h₂ : P' x w p a := h'.step (h'.step (h'.flip (h'.step (h'.step (h'.flip
    ((hs.snd_iff h h' e).2 hP))))))
  refine ⟨?_, ?_⟩
  · change P' t.1.1 t.1.2.1 t.1.2.2 p
    rwa [ht]
  · rw [h'.val_flip_darts (t := t) (d := a) (ht ▸ .inr ⟨h₁, h₂⟩), ht]
    ext y
    simp only [carrier_eq hcar e, Finset.mem_union]
    tauto

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {q : DecomposedCylinder σ → Prop} (hq : ∀ X Y, Erases X Y → (q X ↔ q Y))
include hw hq

/-- **Starring an edge of a triangulated cylinder.** -/
theorem exists_isOver_iff [Finite (OrderedTriangle P' p)] (f : Finset α → Set (S × Icc (0 : ℝ) 1))
    (hP : ∃ c d, P u v c d) :
    (∃ X : DecomposedCylinder σ, X.IsOver (h'.darts p)
      (fun t => f (car t.1.1 ∪ car t.1.2.1 ∪ car t.1.2.2)) ∧ q X) ↔
    ∃ X : DecomposedCylinder σ, X.IsOver (h.darts p)
      (fun t => f (car t.1.1 ∪ car t.1.2.1 ∪ car t.1.2.2)) ∧ q X := by
  let G (t : OrderedTriangle P' p) := f (car t.1.1 ∪ car t.1.2.1 ∪ car t.1.2.2)
  have hG (t : OrderedTriangle P' p) : G ((h'.darts p).step t) = G t :=
    congrArg f ((Finset.union_comm _ _).trans (Finset.union_assoc _ _ _).symm)
  have hε {ε : OrderedTriangle P p → OrderedTriangle P' p} (hε : ∀ t, (ε t).1 = halved u v w t.1) :
      G ∘ ε = fun t => f (car t.1.1 ∪ car t.1.2.1 ∪ car t.1.2.2) := by
    funext t
    rw [comp_apply, ← carrier_halved hcar, ← hε]
  by_cases hx : ∃ x, P u v x p
  · obtain ⟨x, hx⟩ := hx
    obtain ⟨y, hy⟩ := h.exists_swap hx
    obtain ⟨_, _, _, A₁, A₂, A₃, ι₁, ι₂, ι₃, ε, d₁, d₂, d₃, h₁, hr, h₂, e₁, h₃, e₂, h₄, e₃, he⟩ :=
      hs.exists_isReduction_of_boundary h h' hp hw hx hy
    have := Finite.of_injective _ h₁.injective
    have := Finite.of_injective _ h₂.injective
    have := Finite.of_injective _ h₃.injective
    have hG₁ (z) (hz : z ∈ A₁.outer) : G (ι₁ (A₁.step z)) = G (ι₁ z) :=
      (congrArg G (h₁.flip_step_apply hr hz).2).trans (hG _)
    have hf (z) (hz : z ∈ A₁.outer) : G (ι₁ (A₁.flip z)) = G ((h'.darts p).flip (ι₁ z)) :=
      congrArg G (h₁.flip_step_apply hr hz).1
    have k₁ := hs.carrier_flip h h' hcar rfl hx e₁
    have k₂ := hs.carrier_flip h h' hcar Sym2.eq_swap hy e₂
    have o₁ := (h₁.mem_outer_iff _).1 k₁.1
    have o₂ := (h₁.mem_outer_iff _).1 k₂.1
    have f₁ := (hf _ o₁).trans (congrArg f k₁.2)
    have hG₂ (z) (hz : z ∈ A₂.outer) := h₂.apply_step_eq (G := G ∘ ι₁) hG₁ hz o₁ f₁
    have o₂' := (h₂.mem_outer_iff _).1 o₂
    have f₂ := (congrArg (fun z => G (ι₁ z)) (h₂.flip_apply d₂)).trans
      ((hf _ o₂).trans (congrArg f k₂.2))
    have hG₃ (z) (hz : z ∈ A₃.outer) := h₃.apply_step_eq (G := (G ∘ ι₁) ∘ ι₂) hG₂ hz o₂' f₂
    have o₃ : d₃ ∈ A₃.outer := by
      rw [← h₃.mem_outer_iff, ← h₂.mem_outer_iff, ← h₁.mem_outer_iff]
      change P' _ _ _ p
      rw [e₃]
      exact (hs.fst_iff h h' Sym2.eq_swap).2 hy
    rw [exists_isOver_iff_of_isReduction hq h₁ hr,
      exists_isOver_iff_of_isEdgeDeletion hq hG₁ o₁ h₂ f₁,
      exists_isOver_iff_of_isEdgeDeletion hq hG₂ o₂' h₃ f₂,
      exists_isOver_iff_of_isVertexDeletion hq hG₃ o₃ h₄]
    exact exists_congr fun X => and_congr_left' (iff_of_eq (congrArg _ (hε he)))
  · obtain ⟨c, d, hP⟩ := hP
    obtain ⟨ε, h₁, he⟩ := hs.exists_isReduction h h' hp hw hP
    rw [exists_isOver_iff_of_isReduction hq h₁ fun t ht => ?_, hε he]
    have hw' : w ∉ [t.1.1, t.1.2.1, t.1.2.2] := fun hw => hx (hs.exists_of_boundary h h' hp ht hw)
    have hS : ¬ IsSpoke u v w t.1 := fun hS => hw' (by
      have := Sym2.mem_iff.1 hS.2
      simp only [List.mem_cons]
      tauto)
    obtain ⟨t', ht'⟩ := hs.exists_halved_eq h h' hp hw (t' := t) (fun hW => hw' hW.1) hS
      fun hw => hw' (hw ▸ List.mem_cons_self)
    exact ⟨t', Subtype.ext ((he t').trans ht')⟩

end Carrier

end TuraevViro.IsStarring
