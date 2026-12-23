/-
The number of a closed network and the partition function.
-/
import Canon.Lemmas.PlanarAlgebra.SubfactorLink.Presentation

/-!
# The number of a closed network

A closed network whose boxes are labelled through a labelling `x` by boxes of a subfactor calculus
has a number.  It is the partition function of the planar algebra of the calculus at the network
with each label replaced by the box it stands for.

## Main results

* `relabel`: a tangle with other labels.
* `netHom_eq_partitionFunction`: the number of a closed network is its partition function.
-/

namespace Published3.Links.PlanarAlgebra

open PlanarAlgebraB (Slice Valid TangleB Snake Exchange Rotation Step)
open PlanarEmbedding SubfactorCalculus

universe u v

section Relabel

variable {L : ℕ → Type u} {M : ℕ → Type v} (f : ∀ k, L k → M k) {s : Bool} {a b : ℕ}

/-- A slice with the label of its box replaced. -/
def relabelSlice (g : Slice L) : Slice M :=
  (g.1, Sum.map id (Sigma.map id f) g.2)

theorem relabelSlice_top (g : Slice L) : (relabelSlice f g).top = g.top := by
  rcases g with ⟨i, (_ | _) | x⟩ <;> rfl

theorem relabelSlice_bot (g : Slice L) : (relabelSlice f g).bot = g.bot := by
  rcases g with ⟨i, (_ | _) | x⟩ <;> rfl

theorem relabelSlice_fits {g : Slice L} (h : g.Fits s a) : (relabelSlice f g).Fits s a := by
  rcases g with ⟨i, (_ | _) | x⟩ <;> exact h

theorem relabel_valid {w : List (Slice L)} (h : Valid s a w b) :
    Valid s a (w.map (relabelSlice f)) b := by
  induction w generalizing a with
  | nil => exact h
  | cons g w ih =>
    refine ⟨relabelSlice_fits f h.1, ?_⟩
    rw [relabelSlice_top, relabelSlice_bot]
    exact ih h.2

theorem relabel_step {w w' : List (Slice L)} (h : Step (fun _ => True) w w') :
    Step (fun _ => True) (w.map (relabelSlice f)) (w'.map (relabelSlice f)) := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  refine ⟨u.map (relabelSlice f), v.map (relabelSlice f), l.map (relabelSlice f),
    l'.map (relabelSlice f), by simp, by simp, ?_⟩
  rcases h with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, k, x, -, rfl, rfl | rfl⟩
  · exact Or.inl ⟨⟨i, Or.inl rfl⟩, rfl⟩
  · exact Or.inl ⟨⟨i, Or.inr rfl⟩, rfl⟩
  · refine Or.inr (Or.inl ⟨relabelSlice f g, Sum.map id (Sigma.map id f) t, d, ?_, ?_⟩)
    · rw [relabelSlice_bot]; rfl
    · rw [relabelSlice_top]; rfl
  · refine Or.inr (Or.inr ⟨i, k, f k x, trivial, rfl, Or.inl ?_⟩)
    rw [List.map_append, List.map_cons, List.map_map, List.map_map]
    rfl
  · refine Or.inr (Or.inr ⟨i, k, f k x, trivial, rfl, Or.inr ?_⟩)
    rw [List.map_append, List.map_cons, List.map_map, List.map_map]
    rfl

/-- A tangle with the labels of its boxes replaced. -/
def relabel : TangleB L s a b → TangleB M s a b :=
  Quot.map (fun w => ⟨w.1.map (relabelSlice f), relabel_valid f w.2⟩) fun _ _ h => relabel_step f h

end Relabel

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  (K : SubfactorCalculus W) {L : ℕ → Type u} {x : ∀ k, L k → W false}
  (hx : ∀ k l, x k l ∈ K.gr false (k + k)) {s : Bool}

/-- The value of a tangle is that of the tangle labelled by the boxes themselves. -/
theorem tangleVal_relabel {a b : ℕ} (T : TangleB L s a b) :
    K.tangleVal K.label_mem
      (relabel (fun k l => (EndBox.of (x k l) (hx k l) : K.EndBox k)) T) =
      K.tangleVal hx T := by
  obtain ⟨⟨w, hw⟩⟩ := T
  suffices h : ∀ (w : List (Slice L)) (y : W s), K.tangleOp (fun _ l => EndBox.val l)
      (w.map (relabelSlice fun k l => (EndBox.of (x k l) (hx k l) : K.EndBox k))) y =
      K.tangleOp x w y from h w _
  intro w y
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons, SliceCalculus.tangleOp_cons, SliceCalculus.tangleOp_cons, ih]
    rcases g with ⟨i, (_ | _) | l⟩ <;> rfl

/-- **The number of a closed network is its partition function**, each label being replaced by the
box it stands for. -/
theorem netHom_eq_partitionFunction (T : TangleB L s 0 0) :
    K.netHom hx s T = K.presentation.partitionFunction s (MonoidAlgebra.of ℂ _
      (relabel (fun k l => (EndBox.of (x k l) (hx k l) : K.EndBox k)) T)) := by
  rw [K.partitionFunction_eq, K.netValue_of, K.netHom_apply, K.netHom_apply, tangleVal_relabel K hx]

end Published3.Links.PlanarAlgebra
