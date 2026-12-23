/-
The first and the last edge of a relative graph; the number of the first edge at its end, with the
matrix model of the relative graph algebra that it gives; and the stacking product of two relative
graphs: the graph obtained from the disjoint sum by removing the sink of the first and the source
of the second graph and joining the last edge of the first to the first edge of the second, with
its map to `X × [0, 1]`.  Used by the tests of the relative graph algebra.
-/
import Canon.Skein.Graph.SkeinAlgebra
import Canon.Lemmas.Skein.Zigzag
import Mathlib.LinearAlgebra.Matrix.Notation

universe u

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

namespace SikoraGraph.Iso

variable {D D' : SikoraGraph} (φ : Iso D D')

/-- An isomorphism of graphs carries `k`-valent sources to `k`-valent sources. -/
theorem isSource {k : ℕ} {v : D.V} (h : D.IsSource k v) : D'.IsSource k (φ.V v) := by
  refine ⟨?_, fun e he ↦ ?_⟩
  · have hS : {e | D'.src e = φ.V v} = φ.E '' {e | D.src e = v} := by
      ext e
      constructor
      · intro he
        refine ⟨φ.E.symm e, φ.V.injective ?_, φ.E.apply_symm_apply e⟩
        rw [← φ.src_comm, φ.E.apply_symm_apply]
        exact he
      · rintro ⟨a, ha, rfl⟩
        exact (φ.src_comm a).trans (congrArg φ.V ha)
    rw [hS, Set.ncard_image_of_injective _ φ.E.injective]
    exact h.1
  · refine h.2 (φ.E.symm e) (φ.V.injective ?_)
    rw [← φ.tgt_comm, φ.E.apply_symm_apply]
    exact he

/-- An isomorphism of graphs carries `k`-valent sinks to `k`-valent sinks. -/
theorem isSink {k : ℕ} {v : D.V} (h : D.IsSink k v) : D'.IsSink k (φ.V v) := by
  refine ⟨?_, fun e he ↦ ?_⟩
  · have hS : {e | D'.tgt e = φ.V v} = φ.E '' {e | D.tgt e = v} := by
      ext e
      constructor
      · intro he
        refine ⟨φ.E.symm e, φ.V.injective ?_, φ.E.apply_symm_apply e⟩
        rw [← φ.tgt_comm, φ.E.apply_symm_apply]
        exact he
      · rintro ⟨a, ha, rfl⟩
        exact (φ.tgt_comm a).trans (congrArg φ.V ha)
    rw [hS, Set.ncard_image_of_injective _ φ.E.injective]
    exact h.1
  · refine h.2 (φ.E.symm e) (φ.V.injective ?_)
    rw [← φ.src_comm, φ.E.apply_symm_apply]
    exact he

end SikoraGraph.Iso

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

namespace RelGraphRep

variable (f g h : RelGraphRep X x₀ n)

/-- A relative graph has exactly one edge that begins at its source. -/
theorem exists_firstEdge :
    ∃ e, f.graph.src e = f.s ∧ ∀ e', f.graph.src e' = f.s → e' = e := by
  obtain ⟨e, he⟩ := Set.ncard_eq_one.1 f.isGnPrime.source.1
  exact ⟨e, (Set.ext_iff.1 he e).2 rfl, fun e' h ↦ (Set.ext_iff.1 he e').1 h⟩

/-- A relative graph has exactly one edge that ends at its sink. -/
theorem exists_lastEdge :
    ∃ e, f.graph.tgt e = f.t ∧ ∀ e', f.graph.tgt e' = f.t → e' = e := by
  obtain ⟨e, he⟩ := Set.ncard_eq_one.1 f.isGnPrime.sink.1
  exact ⟨e, (Set.ext_iff.1 he e).2 rfl, fun e' h ↦ (Set.ext_iff.1 he e').1 h⟩

/-- The first edge of a relative graph: the edge that begins at its source. -/
def firstEdge : f.graph.E := Classical.choose f.exists_firstEdge

/-- The last edge of a relative graph: the edge that ends at its sink. -/
def lastEdge : f.graph.E := Classical.choose f.exists_lastEdge

/-- The first edge of a relative graph begins at its source. -/
theorem src_firstEdge : f.graph.src f.firstEdge = f.s :=
  (Classical.choose_spec f.exists_firstEdge).1

/-- The last edge of a relative graph ends at its sink. -/
theorem tgt_lastEdge : f.graph.tgt f.lastEdge = f.t := (Classical.choose_spec f.exists_lastEdge).1

variable {f} in
/-- An edge of a relative graph that begins at its source is its first edge. -/
theorem eq_firstEdge {e : f.graph.E} (he : f.graph.src e = f.s) : e = f.firstEdge :=
  (Classical.choose_spec f.exists_firstEdge).2 e he

variable {f} in
/-- An edge of a relative graph that ends at its sink is its last edge. -/
theorem eq_lastEdge {e : f.graph.E} (he : f.graph.tgt e = f.t) : e = f.lastEdge :=
  (Classical.choose_spec f.exists_lastEdge).2 e he

/-- The source and the sink of a relative graph are different vertices. -/
theorem s_ne_t : f.s ≠ f.t := fun h ↦ f.isGnPrime.sink.2 f.firstEdge (f.src_firstEdge.trans h)

open scoped Classical in
/-- The number of the first edge of a relative graph at the vertex where it ends, if this vertex
is not the sink of the graph. -/
def firstIndex : Option ℕ :=
  if f.graph.tgt f.firstEdge = f.t then none else some (f.graph.incidenceIndex (f.firstEdge, true))

variable {f g} in
/-- An isomorphism of the graphs of two relative graphs carries the source to the source. -/
theorem iso_s (φ : Iso f.graph g.graph) : φ.V f.s = g.s :=
  g.isGnPrime.source_unique _ (φ.isSource f.isGnPrime.source)

variable {f g} in
/-- An isomorphism of the graphs of two relative graphs carries the sink to the sink. -/
theorem iso_t (φ : Iso f.graph g.graph) : φ.V f.t = g.t :=
  g.isGnPrime.sink_unique _ (φ.isSink f.isGnPrime.sink)

variable {f g} in
/-- An isomorphism of the graphs of two relative graphs carries the first edge to the first
edge. -/
theorem iso_firstEdge (φ : Iso f.graph g.graph) : φ.E f.firstEdge = g.firstEdge :=
  eq_firstEdge ((φ.src_comm _).trans ((congrArg φ.V f.src_firstEdge).trans (iso_s φ)))

variable {f g} in
/-- An isomorphism of the graphs of two relative graphs carries the last edge to the last
edge. -/
theorem iso_lastEdge (φ : Iso f.graph g.graph) : φ.E f.lastEdge = g.lastEdge :=
  eq_lastEdge ((φ.tgt_comm _).trans ((congrArg φ.V f.tgt_lastEdge).trans (iso_t φ)))

variable {f g} in
/-- Isomorphic relative graphs have the same number of the first edge. -/
theorem firstIndex_eq_of_iso (φ : Iso f.graph g.graph) : f.firstIndex = g.firstIndex := by
  have ht : φ.V f.t = g.t := iso_t φ
  have he : φ.E f.firstEdge = g.firstEdge := iso_firstEdge φ
  have htgt : g.graph.tgt g.firstEdge = g.t ↔ f.graph.tgt f.firstEdge = f.t := by
    rw [← he, φ.tgt_comm, ← ht]
    exact φ.V.injective.eq_iff
  have hidx : g.graph.incidenceIndex (g.firstEdge, true) =
      f.graph.incidenceIndex (f.firstEdge, true) := by
    rw [← he]
    exact φ.index_comm (f.firstEdge, true)
  unfold firstIndex
  rw [hidx]
  by_cases hc : f.graph.tgt f.firstEdge = f.t
  · rw [if_pos hc, if_pos (htgt.2 hc)]
  · rw [if_neg hc, if_neg fun h ↦ hc (htgt.1 h)]

end RelGraphRep

/-- A strictly increasing map of the unit interval to itself takes the value `0` only at `0`. -/
theorem eq_zero_of_strictMono {p : I → I} (hp : StrictMono p) {t : I} (h : p t = 0) : t = 0 := by
  have h0 : p 0 ≤ p t := hp.monotone unitInterval.nonneg'
  rw [h] at h0
  exact hp.injective (h.trans (le_antisymm h0 unitInterval.nonneg').symm)

/-- A strictly increasing map of the unit interval to itself takes the value `1` only at `1`. -/
theorem eq_one_of_strictMono {p : I → I} (hp : StrictMono p) {t : I} (h : p t = 1) : t = 1 := by
  have h1 : p t ≤ p 1 := hp.monotone unitInterval.le_one'
  rw [h] at h1
  exact hp.injective (h.trans (le_antisymm h1 unitInterval.le_one'))

open scoped Classical in
/-- The number of the first edge of a stacking product is that of the first graph, or that of the
second graph if the first edge of the first graph ends at its sink. -/
theorem firstIndex_of_isStackingOf {f g h : RelGraphRep X x₀ n} (hst : IsStackingOf f g h) :
    h.firstIndex = if f.graph.tgt f.firstEdge = f.t then g.firstIndex else f.firstIndex := by
  obtain ⟨vert, strand, param, loop, h1, _, _, h4, _, _, h7, h8, h9, _⟩ := hst
  -- the last edge of `f` is followed by the first edge of `g` on one edge of `h`
  have hsrcL : Sum.map f.graph.src g.graph.src (Sum.inl f.lastEdge) ∉
      ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) := by
    rintro (h | h)
    · exact f.isGnPrime.sink.2 _ (Sum.inl_injective h)
    · exact Sum.inl_ne_inr h
  obtain ⟨aL, haL, -⟩ := h8 (.inl f.lastEdge) hsrcL
  have hjoin := h7 (.inl f.lastEdge) (.inr g.firstEdge)
    ⟨congrArg Sum.inl f.tgt_lastEdge, congrArg Sum.inr g.src_firstEdge⟩
  have hstr : strand (.inr g.firstEdge) = .inl aL := hjoin.1.symm.trans haL
  have hpar : param (.inl f.lastEdge) 1 = param (.inr g.firstEdge) 0 := by
    rcases hjoin.2 with h | ⟨hr, -⟩
    · exact h
    · rw [haL] at hr
      exact absurd hr (by simp)
  have h01 : (0 : I) < 1 := Subtype.mk_lt_mk.2 zero_lt_one
  have hlt0 : param (.inr g.firstEdge) 0 ≠ 0 := by
    rw [← hpar]
    exact ne_of_gt (lt_of_le_of_lt unitInterval.nonneg' ((h1 (.inl f.lastEdge)).1 h01))
  have hlt1 : param (.inl f.lastEdge) 1 ≠ 1 := by
    rw [hpar]
    exact ne_of_lt (lt_of_lt_of_le ((h1 (.inr g.firstEdge)).1 h01) unitInterval.le_one')
  -- an edge whose beginning is removed is the first edge of `g`
  have hsrc_del : ∀ e, Sum.map f.graph.src g.graph.src e ∈
      ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) → e = .inr g.firstEdge := by
    rintro (b | b) (h | h)
    · exact absurd (Sum.inl_injective h) (f.isGnPrime.sink.2 b)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr (RelGraphRep.eq_firstEdge (Sum.inr_injective h))
  -- an edge whose end is removed is the last edge of `f`
  have htgt_del : ∀ e, Sum.map f.graph.tgt g.graph.tgt e ∈
      ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) → e = .inl f.lastEdge := by
    rintro (b | b) (h | h)
    · exact congrArg Sum.inl (RelGraphRep.eq_lastEdge (Sum.inl_injective h))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact absurd (Sum.inr_injective h) (g.isGnPrime.source.2 b)
  -- the source of `h` is the source of `f`
  have hsdel : (Sum.inl f.s : f.graph.V ⊕ g.graph.V) ∉
      ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) := by
    rintro (h | h)
    · exact f.s_ne_t (Sum.inl_injective h)
    · exact Sum.inl_ne_inr h
  have hsrcF : Sum.map f.graph.src g.graph.src (Sum.inl f.firstEdge) = Sum.inl f.s :=
    congrArg Sum.inl f.src_firstEdge
  obtain ⟨a₀, ha₀, -, hv₀, -⟩ := h8 (.inl f.firstEdge) (fun h ↦ hsdel (hsrcF ▸ h))
  have hσ : (vert (h.graph.src a₀)).1 = Sum.inl f.s := hv₀.trans hsrcF
  have hs : h.graph.src a₀ = h.s := by
    refine h.isGnPrime.source_unique _ ⟨?_, fun a ha ↦ ?_⟩
    · have hS : {a | h.graph.src a = h.graph.src a₀} = {a₀} := by
        ext a
        refine ⟨fun ha ↦ ?_, fun ha ↦ congrArg h.graph.src ha⟩
        rcases h4 (.inl a) 0 with ⟨e, t, hse, hpt⟩ | ⟨l, hl⟩
        · obtain rfl := eq_zero_of_strictMono (h1 e).1 hpt
          have hnd : Sum.map f.graph.src g.graph.src e ∉
              ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) := fun hd ↦ by
            rw [hsrc_del e hd] at hpt
            exact hlt0 hpt
          obtain ⟨a', hs', -, hv', -⟩ := h8 e hnd
          obtain rfl : a' = a := Sum.inl_injective (hs'.symm.trans hse)
          have he : Sum.map f.graph.src g.graph.src e = Sum.inl f.s :=
            (hv'.symm.trans (congrArg (fun v ↦ (vert v).1) ha)).trans hσ
          rcases e with b | b
          · obtain rfl : b = f.firstEdge := RelGraphRep.eq_firstEdge (Sum.inl_injective he)
            exact Sum.inl_injective (hse.symm.trans ha₀)
          · exact absurd he Sum.inr_ne_inl
        · exact absurd hl Sum.inl_ne_inr
      rw [hS, Set.ncard_singleton]
    · rcases h4 (.inl a) 1 with ⟨e, t, hse, hpt⟩ | ⟨l, hl⟩
      · obtain rfl := eq_one_of_strictMono (h1 e).1 hpt
        have hnd : Sum.map f.graph.tgt g.graph.tgt e ∉
            ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) := fun hd ↦ by
          rw [htgt_del e hd] at hpt
          exact hlt1 hpt
        obtain ⟨a', hs', -, hv', -⟩ := h9 e hnd
        obtain rfl : a' = a := Sum.inl_injective (hs'.symm.trans hse)
        have he : Sum.map f.graph.tgt g.graph.tgt e = Sum.inl f.s :=
          (hv'.symm.trans (congrArg (fun v ↦ (vert v).1) ha)).trans hσ
        rcases e with b | b
        · exact f.isGnPrime.source.2 b (Sum.inl_injective he)
        · exact absurd he Sum.inr_ne_inl
      · exact absurd hl Sum.inl_ne_inr
  -- the sink of `h` is the sink of `g`
  have htdel : (Sum.inr g.t : f.graph.V ⊕ g.graph.V) ∉
      ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) := by
    rintro (h | h)
    · exact Sum.inr_ne_inl h
    · exact g.s_ne_t (Sum.inr_injective h).symm
  have htgtL : Sum.map f.graph.tgt g.graph.tgt (Sum.inr g.lastEdge) = Sum.inr g.t :=
    congrArg Sum.inr g.tgt_lastEdge
  obtain ⟨a₁, ha₁, -, hv₁, -⟩ := h9 (.inr g.lastEdge) (fun h ↦ htdel (htgtL ▸ h))
  have hτ : (vert (h.graph.tgt a₁)).1 = Sum.inr g.t := hv₁.trans htgtL
  have ht : h.graph.tgt a₁ = h.t := by
    refine h.isGnPrime.sink_unique _ ⟨?_, fun a ha ↦ ?_⟩
    · have hS : {a | h.graph.tgt a = h.graph.tgt a₁} = {a₁} := by
        ext a
        refine ⟨fun ha ↦ ?_, fun ha ↦ congrArg h.graph.tgt ha⟩
        rcases h4 (.inl a) 1 with ⟨e, t, hse, hpt⟩ | ⟨l, hl⟩
        · obtain rfl := eq_one_of_strictMono (h1 e).1 hpt
          have hnd : Sum.map f.graph.tgt g.graph.tgt e ∉
              ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) := fun hd ↦ by
            rw [htgt_del e hd] at hpt
            exact hlt1 hpt
          obtain ⟨a', hs', -, hv', -⟩ := h9 e hnd
          obtain rfl : a' = a := Sum.inl_injective (hs'.symm.trans hse)
          have he : Sum.map f.graph.tgt g.graph.tgt e = Sum.inr g.t :=
            (hv'.symm.trans (congrArg (fun v ↦ (vert v).1) ha)).trans hτ
          rcases e with b | b
          · exact absurd he Sum.inl_ne_inr
          · obtain rfl : b = g.lastEdge := RelGraphRep.eq_lastEdge (Sum.inr_injective he)
            exact Sum.inl_injective (hse.symm.trans ha₁)
        · exact absurd hl Sum.inl_ne_inr
      rw [hS, Set.ncard_singleton]
    · rcases h4 (.inl a) 0 with ⟨e, t, hse, hpt⟩ | ⟨l, hl⟩
      · obtain rfl := eq_zero_of_strictMono (h1 e).1 hpt
        have hnd : Sum.map f.graph.src g.graph.src e ∉
            ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) := fun hd ↦ by
          rw [hsrc_del e hd] at hpt
          exact hlt0 hpt
        obtain ⟨a', hs', -, hv', -⟩ := h8 e hnd
        obtain rfl : a' = a := Sum.inl_injective (hs'.symm.trans hse)
        have he : Sum.map f.graph.src g.graph.src e = Sum.inr g.t :=
          (hv'.symm.trans (congrArg (fun v ↦ (vert v).1) ha)).trans hτ
        rcases e with b | b
        · exact absurd he Sum.inl_ne_inr
        · exact g.isGnPrime.sink.2 b (Sum.inr_injective he)
      · exact absurd hl Sum.inl_ne_inr
  have hvt : (vert h.t).1 = Sum.inr g.t := ht ▸ hτ
  -- the first edge of `h` and its end
  have hfirst : h.firstEdge = a₀ := (RelGraphRep.eq_firstEdge hs).symm
  unfold RelGraphRep.firstIndex
  rw [hfirst]
  by_cases hc : f.graph.tgt f.firstEdge = f.t
  · rw [if_pos hc]
    have hfl : f.firstEdge = f.lastEdge := RelGraphRep.eq_lastEdge hc
    have htg : Sum.map f.graph.tgt g.graph.tgt (Sum.inr g.firstEdge) ∉
        ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) := by
      rintro (h | h)
      · exact Sum.inr_ne_inl h
      · exact g.isGnPrime.source.2 _ (Sum.inr_injective h)
    obtain ⟨a', hs', -, hv', hi'⟩ := h9 (.inr g.firstEdge) htg
    obtain rfl : a' = a₀ := by
      rw [hfl] at ha₀
      exact Sum.inl_injective (hs'.symm.trans (hstr.trans (haL.symm.trans ha₀)))
    have hiff : h.graph.tgt a' = h.t ↔ g.graph.tgt g.firstEdge = g.t := by
      constructor
      · intro hh
        rw [hh, hvt] at hv'
        exact (Sum.inr_injective hv').symm
      · intro hh
        refine vert.injective (Subtype.ext ?_)
        rw [hvt, hv']
        exact congrArg Sum.inr hh
    have hi : h.graph.incidenceIndex (a', true) = g.graph.incidenceIndex (g.firstEdge, true) := hi'
    rw [hi]
    by_cases hg : g.graph.tgt g.firstEdge = g.t
    · rw [if_pos hg, if_pos (hiff.2 hg)]
    · rw [if_neg hg, if_neg fun hh ↦ hg (hiff.1 hh)]
  · rw [if_neg hc, if_neg hc]
    have htg : Sum.map f.graph.tgt g.graph.tgt (Sum.inl f.firstEdge) ∉
        ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) := by
      rintro (h | h)
      · exact hc (Sum.inl_injective h)
      · exact Sum.inl_ne_inr h
    obtain ⟨a', hs', -, hv', hi'⟩ := h9 (.inl f.firstEdge) htg
    obtain rfl : a' = a₀ := Sum.inl_injective (hs'.symm.trans ha₀)
    have hne : h.graph.tgt a' ≠ h.t := fun hh ↦ by
      rw [hh, hvt] at hv'
      exact Sum.inr_ne_inl hv'
    have hi : h.graph.incidenceIndex (a', true) = f.graph.incidenceIndex (f.firstEdge, true) := hi'
    rw [if_neg hne, hi]

/-! ### A matrix model of the relative graph algebra -/

section Model

variable (R : Type*) [CommRing R]

/-- The matrix of a relative graph in the model: the identity if the first edge ends at the sink,
and otherwise one of two idempotent matrices `A`, `B` with `A * B = A` and `B * A = B`, according
to whether the first edge has the number `1` at its end or not. -/
def firstMatrix : Option ℕ → Matrix (Fin 2) (Fin 2) R
  | none => 1
  | some k => if k = 1 then !![1, 0; 0, 0] else !![1, 0; 1, 0]

/-- The product of `firstMatrix R (some k)` with any matrix `firstMatrix R b` on its right is
`firstMatrix R (some k)`. -/
theorem firstMatrix_some_mul (k : ℕ) (b : Option ℕ) :
    firstMatrix R (some k) * firstMatrix R b = firstMatrix R (some k) := by
  rcases b with _ | l
  · exact mul_one _
  · unfold firstMatrix
    by_cases hk : k = 1 <;> by_cases hl : l = 1 <;> simp only [hk, hl, if_true, if_false] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix of a stacking product is the product of the matrices. -/
theorem firstMatrix_of_isStackingOf {f g h : RelGraphRep X x₀ n} (hst : IsStackingOf f g h) :
    firstMatrix R h.firstIndex = firstMatrix R f.firstIndex * firstMatrix R g.firstIndex := by
  classical
  rw [firstIndex_of_isStackingOf hst]
  by_cases hc : f.graph.tgt f.firstEdge = f.t
  · have hf : f.firstIndex = none := if_pos hc
    rw [if_pos hc, hf]
    exact (one_mul _).symm
  · have hf : f.firstIndex = some (f.graph.incidenceIndex (f.firstEdge, true)) := if_neg hc
    rw [if_neg hc, hf, firstMatrix_some_mul]

/-- The number of the first edge of a relative graph in `X × [0, 1]`, which is the same for
isomorphic relative graphs. -/
def RelGraphIn.firstIndex (c : RelGraphIn X x₀ n) : Option ℕ :=
  Quot.lift RelGraphRep.firstIndex (fun _ _ ⟨φ, _⟩ ↦ RelGraphRep.firstIndex_eq_of_iso φ) c

/-- The matrix model of the relative graph algebra: the algebra map to the `2 × 2` matrices which
sends the class of a relative graph to its matrix. -/
def firstMatrixHom : RelGraphAlgebra X R n x₀ →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun c : RelGraphIn X x₀ n ↦
    firstMatrix R c.firstIndex, by
    have hι : ∀ c : RelGraphIn X x₀ n,
        FreeAlgebra.lift R (fun c : RelGraphIn X x₀ n ↦ firstMatrix R c.firstIndex)
          (FreeAlgebra.ι R c) = firstMatrix R c.firstIndex :=
      fun c ↦ FreeAlgebra.lift_ι_apply _ _
    rintro p q (⟨f, g, h, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (hι _).trans ((firstMatrix_of_isStackingOf R hst).trans
        ((congrArg₂ (· * ·) (hι (Quot.mk _ f)) (hι (Quot.mk _ g))).symm.trans
          (map_mul _ _ _).symm))
    · exact (hι _).trans ((congrArg (firstMatrix R) (if_pos rfl)).trans (map_one _).symm)⟩

/-- The algebra map `firstMatrixHom R` sends the generator of a class `c` of relative graphs to
`firstMatrix R c.firstIndex`. -/
theorem firstMatrixHom_of (c : RelGraphIn X x₀ n) :
    firstMatrixHom R (RelGraphAlgebra.of X R n x₀ c) = firstMatrix R c.firstIndex := by
  rw [firstMatrixHom, RelGraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- The first edge of the zigzag has the number `1` or `2` at its end. -/
theorem RelGraphRep.firstIndex_zigzag (x₀ : X) (b : Bool) :
    (RelGraphRep.zigzag x₀ b).firstIndex = some (bif b then 1 else 2) := by
  have h0 : (0 : Fin 3) = (RelGraphRep.zigzag x₀ b).firstEdge :=
    RelGraphRep.eq_firstEdge (f := RelGraphRep.zigzag x₀ b) (e := (0 : Fin 3)) rfl
  unfold RelGraphRep.firstIndex
  rw [← h0]
  exact if_neg (by decide : (1 : Fin 4) ≠ 3)

/-- The matrix of the class of a zigzag in the model. -/
theorem firstMatrixHom_of_zigzag (x₀ : X) (b : Bool) :
    firstMatrixHom R (RelGraphAlgebra.of X R 2 x₀ (Quot.mk _ (RelGraphRep.zigzag x₀ b))) =
      firstMatrix R (some (bif b then 1 else 2)) :=
  (firstMatrixHom_of R _).trans (congrArg (firstMatrix R) (RelGraphRep.firstIndex_zigzag x₀ b))

end Model

/-! ### The stacking product of two relative graphs -/

/-- A numbering of a set by an initial segment gives one of its preimage under an injective map
onto it. -/
theorem bijOn_comp_of_image_eq {α β : Type*} {ι : α → β} (hι : Function.Injective ι)
    {idx : β → ℕ} {S : Set α} {T : Set β} (hST : ι '' S = T)
    (h : Set.BijOn idx T (Set.Icc 1 T.ncard)) :
    Set.BijOn (fun a ↦ idx (ι a)) S (Set.Icc 1 S.ncard) := by
  subst hST
  rw [Set.ncard_image_of_injective _ hι] at h
  exact h.comp hι.injOn.bijOn_image

namespace SikoraGraph

variable {Y : Type u} [TopologicalSpace Y] {D : SikoraGraph}

/-- The parametrisation `D.cellPoint a` of an edge or a loop of a graph is continuous. -/
theorem continuous_cellPoint (a : D.E ⊕ D.L) : Continuous (D.cellPoint a) := by
  rcases a with e | l
  · exact continuous_quot_mk.comp (continuous_inr.comp
      (continuous_inl.comp (continuous_const.prodMk continuous_id)))
  · exact continuous_quot_mk.comp (continuous_inr.comp
      (continuous_inr.comp (continuous_const.prodMk continuous_id)))

/-- The path along the edge `e` of a graph in `Y`, from the image of the beginning of `e` to the
image of its end. -/
def edgePath (m : C(D.Realization, Y)) (e : D.E) :
    Path (m (D.vertex (D.src e))) (m (D.vertex (D.tgt e))) where
  toFun t := m (D.cellPoint (.inl e) t)
  continuous_toFun := m.continuous.comp (D.continuous_cellPoint (.inl e))
  source' := congrArg m (Quot.sound (Glue.src e))
  target' := congrArg m (Quot.sound (Glue.tgt e))

end SikoraGraph

/-- The map `(x, t) ↦ (x, c t)` of `X × [0, 1]`, for a continuous map `c` of `[0, 1]`. -/
def heightMap (c : C(I, I)) : C(X × I, X × I) :=
  ⟨fun y ↦ (y.1, c y.2), continuous_fst.prodMk (c.continuous.comp continuous_snd)⟩

namespace RelGraphRep

variable (f g : RelGraphRep X x₀ n)

/-- An edge of the stacking product as an edge of the disjoint sum, seen from its beginning
(`false`) or from its end (`true`): the last edge of `f`, prolonged by the first edge of `g`, ends
as the first edge of `g`. -/
def stackEdge (b : Bool) (e : {e : f.graph.E ⊕ g.graph.E // e ≠ .inr g.firstEdge}) :
    f.graph.E ⊕ g.graph.E :=
  open scoped Classical in
  bif b then (if e.1 = .inl f.lastEdge then .inr g.firstEdge else e.1) else e.1

/-- The vertex at the beginning (`false`) or at the end (`true`) of an edge of the disjoint
sum. -/
def endVertex (b : Bool) (e : f.graph.E ⊕ g.graph.E) : f.graph.V ⊕ g.graph.V :=
  bif b then Sum.map f.graph.tgt g.graph.tgt e else Sum.map f.graph.src g.graph.src e

/-- Seen from its end, the edge of the stacking product that is the last edge of `f` is the first
edge of `g`. -/
theorem stackEdge_true_of_eq {e : {e : f.graph.E ⊕ g.graph.E // e ≠ .inr g.firstEdge}}
    (h : e.1 = .inl f.lastEdge) : f.stackEdge g true e = .inr g.firstEdge :=
  if_pos h

/-- Seen from its end, an edge of the stacking product other than the last edge of `f` is itself. -/
theorem stackEdge_true_of_ne {e : {e : f.graph.E ⊕ g.graph.E // e ≠ .inr g.firstEdge}}
    (h : e.1 ≠ .inl f.lastEdge) : f.stackEdge g true e = e.1 :=
  if_neg h

/-- The map `f.stackEdge g b` is injective. -/
theorem stackEdge_injective (b : Bool) : Function.Injective (f.stackEdge g b) := by
  intro e e' h
  cases b
  · exact Subtype.ext h
  · by_cases he : e.1 = .inl f.lastEdge <;> by_cases he' : e'.1 = .inl f.lastEdge
    · exact Subtype.ext (he.trans he'.symm)
    · rw [f.stackEdge_true_of_eq g he, f.stackEdge_true_of_ne g he'] at h
      exact absurd h.symm e'.2
    · rw [f.stackEdge_true_of_ne g he, f.stackEdge_true_of_eq g he'] at h
      exact absurd h e.2
    · rw [f.stackEdge_true_of_ne g he, f.stackEdge_true_of_ne g he'] at h
      exact Subtype.ext h

/-- The vertex `f.endVertex g b (f.stackEdge g b e)` of an edge of the stacking product is neither
the sink of `f` nor the source of `g`. -/
theorem endVertex_stackEdge_notMem (b : Bool)
    (e : {e : f.graph.E ⊕ g.graph.E // e ≠ .inr g.firstEdge}) :
    f.endVertex g b (f.stackEdge g b e) ∉
      ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) := by
  classical
  obtain ⟨e, he⟩ := e
  cases b
  · rcases e with a | a
    · rintro (h | h)
      · exact f.isGnPrime.sink.2 a (Sum.inl_injective h)
      · exact Sum.inl_ne_inr h
    · rintro (h | h)
      · exact Sum.inr_ne_inl h
      · exact he (congrArg Sum.inr (eq_firstEdge (Sum.inr_injective h)))
  · by_cases hl : e = .inl f.lastEdge
    · rw [f.stackEdge_true_of_eq g (e := ⟨e, he⟩) hl]
      rintro (h | h)
      · exact Sum.inr_ne_inl h
      · exact g.isGnPrime.source.2 _ (Sum.inr_injective h)
    · rw [f.stackEdge_true_of_ne g (e := ⟨e, he⟩) hl]
      rcases e with a | a
      · rintro (h | h)
        · exact hl (congrArg Sum.inl (eq_lastEdge (Sum.inl_injective h)))
        · exact Sum.inl_ne_inr h
      · rintro (h | h)
        · exact Sum.inr_ne_inl h
        · exact g.isGnPrime.source.2 a (Sum.inr_injective h)

/-- An edge `e'` of the disjoint sum whose vertex `f.endVertex g b e'` is neither the sink of `f`
nor the source of `g` is of the form `f.stackEdge g b e`. -/
theorem exists_stackEdge_eq (b : Bool) {e' : f.graph.E ⊕ g.graph.E}
    (h : f.endVertex g b e' ∉ ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V))) :
    ∃ e, f.stackEdge g b e = e' := by
  classical
  cases b
  · refine ⟨⟨e', fun he ↦ h ?_⟩, rfl⟩
    rw [he]
    exact Or.inr (congrArg Sum.inr g.src_firstEdge)
  · by_cases he : e' = .inr g.firstEdge
    · exact ⟨⟨.inl f.lastEdge, Sum.inl_ne_inr⟩, (f.stackEdge_true_of_eq g rfl).trans he.symm⟩
    · refine ⟨⟨e', he⟩, f.stackEdge_true_of_ne g fun hl ↦ h ?_⟩
      rw [show e' = .inl f.lastEdge from hl]
      exact Or.inl (congrArg Sum.inl f.tgt_lastEdge)

/-- The graph of the stacking product: the disjoint sum of the graphs of `f` and `g` without the
sink of `f` and the source of `g`, the last edge of `f` and the first edge of `g` being one
edge. -/
def stackGraph : SikoraGraph where
  V := {u : f.graph.V ⊕ g.graph.V // u ∉ ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V))}
  E := {e : f.graph.E ⊕ g.graph.E // e ≠ .inr g.firstEdge}
  L := f.graph.L ⊕ g.graph.L
  src e := ⟨f.endVertex g false (f.stackEdge g false e), f.endVertex_stackEdge_notMem g false e⟩
  tgt e := ⟨f.endVertex g true (f.stackEdge g true e), f.endVertex_stackEdge_notMem g true e⟩
  incidenceIndex h := (f.graph.sum g.graph).incidenceIndex (f.stackEdge g h.2 h.1, h.2)
  incidenceIndex_bijOn v := by
    refine bijOn_comp_of_image_eq (ι := fun h : {e : f.graph.E ⊕ g.graph.E //
        e ≠ .inr g.firstEdge} × Bool ↦ (f.stackEdge g h.2 h.1, h.2)) ?_ ?_
      ((f.graph.sum g.graph).incidenceIndex_bijOn v.1)
    · rintro ⟨e, b⟩ ⟨e', b'⟩ heq
      obtain rfl : b = b' := congrArg Prod.snd heq
      exact congrArg (fun x ↦ (x, b)) (f.stackEdge_injective g b (congrArg Prod.fst heq))
    · ext ⟨e', b⟩
      constructor
      · rintro ⟨⟨e, b'⟩, hh, heq⟩
        obtain rfl : b' = b := congrArg Prod.snd heq
        obtain rfl : f.stackEdge g b' e = e' := congrArg Prod.fst heq
        cases b' <;> exact congrArg Subtype.val hh
      · intro hh
        obtain ⟨e, rfl⟩ := f.exists_stackEdge_eq g b (e' := e') (by
          rw [show f.endVertex g b e' = v.1 by cases b <;> exact hh]
          exact v.2)
        exact ⟨(e, b), by cases b <;> exact Subtype.ext hh, rfl⟩

/-- In the disjoint sum of the vertices, the source of `f` is neither the sink of `f` nor the source
of `g`. -/
theorem inl_s_notMem :
    (Sum.inl f.s : f.graph.V ⊕ g.graph.V) ∉
      ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) := by
  rintro (h | h)
  · exact f.s_ne_t (Sum.inl_injective h)
  · exact Sum.inl_ne_inr h

/-- In the disjoint sum of the vertices, the sink of `g` is neither the sink of `f` nor the source
of `g`. -/
theorem inr_t_notMem :
    (Sum.inr g.t : f.graph.V ⊕ g.graph.V) ∉
      ({.inl f.t, .inr g.s} : Set (f.graph.V ⊕ g.graph.V)) := by
  rintro (h | h)
  · exact Sum.inr_ne_inl h
  · exact g.s_ne_t (Sum.inr_injective h).symm

/-- For a vertex `v` of the stacking product, the map `f.stackEdge g b` carries the edges of the
stacking product with the vertex `v` on the side `b` onto the edges of the disjoint sum with the
vertex `v` on the side `b`. -/
theorem image_stackEdge (b : Bool) (v : (f.stackGraph g).V) :
    f.stackEdge g b '' {e | f.endVertex g b (f.stackEdge g b e) = v.1} =
      {e' | f.endVertex g b e' = v.1} := by
  ext e'
  constructor
  · rintro ⟨e, he, rfl⟩
    exact he
  · intro he'
    obtain ⟨e, rfl⟩ := f.exists_stackEdge_eq g b (e' := e') (by
      rw [show f.endVertex g b e' = v.1 from he']
      exact v.2)
    exact ⟨e, he', rfl⟩

/-- A vertex of the stacking product is a `k`-valent source if and only if it is one in the
disjoint sum. -/
theorem isSource_stackGraph_iff {k : ℕ} (v : (f.stackGraph g).V) :
    (f.stackGraph g).IsSource k v ↔ (f.graph.sum g.graph).IsSource k v.1 := by
  have hS : {e | (f.stackGraph g).src e = v} =
      {e | f.endVertex g false (f.stackEdge g false e) = v.1} := by
    ext e
    exact Subtype.ext_iff
  have hT : ∀ e, (f.stackGraph g).tgt e = v ↔
      f.endVertex g true (f.stackEdge g true e) = v.1 := fun e ↦ Subtype.ext_iff
  have hn : Set.ncard {e | (f.stackGraph g).src e = v} =
      Set.ncard {e' | f.endVertex g false e' = v.1} := by
    rw [hS, ← f.image_stackEdge g false v]
    exact (Set.ncard_image_of_injective _ (f.stackEdge_injective g false)).symm
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hn.symm.trans h1, fun e' he' ↦ ?_⟩
    obtain ⟨e, rfl⟩ := f.exists_stackEdge_eq g true (e' := e') (by
      rw [show f.endVertex g true e' = v.1 from he']
      exact v.2)
    exact h2 e ((hT e).2 he')
  · rintro ⟨h1, h2⟩
    exact ⟨hn.trans h1, fun e he ↦ h2 _ ((hT e).1 he)⟩

/-- A vertex of the stacking product is a `k`-valent sink if and only if it is one in the
disjoint sum. -/
theorem isSink_stackGraph_iff {k : ℕ} (v : (f.stackGraph g).V) :
    (f.stackGraph g).IsSink k v ↔ (f.graph.sum g.graph).IsSink k v.1 := by
  have hS : {e | (f.stackGraph g).tgt e = v} =
      {e | f.endVertex g true (f.stackEdge g true e) = v.1} := by
    ext e
    exact Subtype.ext_iff
  have hT : ∀ e, (f.stackGraph g).src e = v ↔
      f.endVertex g false (f.stackEdge g false e) = v.1 := fun e ↦ Subtype.ext_iff
  have hn : Set.ncard {e | (f.stackGraph g).tgt e = v} =
      Set.ncard {e' | f.endVertex g true e' = v.1} := by
    rw [hS, ← f.image_stackEdge g true v]
    exact (Set.ncard_image_of_injective _ (f.stackEdge_injective g true)).symm
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hn.symm.trans h1, fun e' he' ↦ ?_⟩
    obtain ⟨e, rfl⟩ := f.exists_stackEdge_eq g false (e' := e') (by
      rw [show f.endVertex g false e' = v.1 from he']
      exact v.2)
    exact h2 e ((hT e).2 he')
  · rintro ⟨h1, h2⟩
    exact ⟨hn.trans h1, fun e he ↦ h2 _ ((hT e).1 he)⟩

/-- The stacking product has the source of `f` as its source and the sink of `g` as its sink. -/
theorem isGnPrime_stackGraph :
    (f.stackGraph g).IsGnPrime n ⟨.inl f.s, f.inl_s_notMem g⟩ ⟨.inr g.t, f.inr_t_notMem g⟩ := by
  refine ⟨(f.isSource_stackGraph_iff g _).2 (isSource_sum_inl f.isGnPrime.source),
    (f.isSink_stackGraph_iff g _).2 (isSink_sum_inr g.isGnPrime.sink), ?_, ?_, ?_⟩
  · rintro ⟨v | v, hv⟩ h
    · have h' := isSource_sum_inl_iff.1 ((f.isSource_stackGraph_iff g _).1 h)
      exact Subtype.ext (congrArg Sum.inl (f.isGnPrime.source_unique v h'))
    · have h' := isSource_sum_inr_iff.1 ((f.isSource_stackGraph_iff g _).1 h)
      exact absurd (Or.inr (congrArg Sum.inr (g.isGnPrime.source_unique v h'))) hv
  · rintro ⟨v | v, hv⟩ h
    · have h' := isSink_sum_inl_iff.1 ((f.isSink_stackGraph_iff g _).1 h)
      exact absurd (Or.inl (congrArg Sum.inl (f.isGnPrime.sink_unique v h'))) hv
    · have h' := isSink_sum_inr_iff.1 ((f.isSink_stackGraph_iff g _).1 h)
      exact Subtype.ext (congrArg Sum.inr (g.isGnPrime.sink_unique v h'))
  · rintro ⟨v | v, hv⟩ hs ht
    · refine (f.isGnPrime.other v (fun h ↦ hs (Subtype.ext (congrArg Sum.inl h)))
        (fun h ↦ hv (Or.inl (congrArg Sum.inl h)))).imp (fun h ↦ ?_) fun h ↦ ?_
      · exact (f.isSource_stackGraph_iff g _).2 (isSource_sum_inl h)
      · exact (f.isSink_stackGraph_iff g _).2 (isSink_sum_inl h)
    · refine (g.isGnPrime.other v (fun h ↦ hv (Or.inr (congrArg Sum.inr h)))
        (fun h ↦ ht (Subtype.ext (congrArg Sum.inr h)))).imp (fun h ↦ ?_) fun h ↦ ?_
      · exact (f.isSource_stackGraph_iff g _).2 (isSource_sum_inr h)
      · exact (f.isSink_stackGraph_iff g _).2 (isSink_sum_inr h)

/-! ### The map of the stacking product -/

section Join

variable {Y : Type u} [TopologicalSpace Y] (S : C((f.graph.sum g.graph).Realization, Y))
  (hS : S ((f.graph.sum g.graph).vertex ((f.graph.sum g.graph).tgt (Sum.inl f.lastEdge))) =
    S ((f.graph.sum g.graph).vertex ((f.graph.sum g.graph).src (Sum.inr g.firstEdge))))

/-- The path along the edge of the stacking product made of the last edge of `f` and of the
first edge of `g`, for a map `S` of the disjoint sum that takes the same value at the sink of `f`
and at the source of `g`. -/
def joinPath :
    Path (S ((f.graph.sum g.graph).vertex ((f.graph.sum g.graph).src (Sum.inl f.lastEdge))))
      (S ((f.graph.sum g.graph).vertex ((f.graph.sum g.graph).tgt (Sum.inr g.firstEdge)))) :=
  (edgePath S (Sum.inl f.lastEdge)).trans ((edgePath S (Sum.inr g.firstEdge)).cast hS rfl)

/-- At the parameter `lowerHalf t`, the path `f.joinPath g S hS` is the image under `S` of the point
`t` of the last edge of `f`. -/
theorem joinPath_lowerHalf (t : I) :
    f.joinPath g S hS (lowerHalf t) =
      S ((f.graph.sum g.graph).cellPoint (.inl (.inl f.lastEdge)) t) :=
  trans_lowerHalf _ _ t

/-- At the parameter `upperHalf t`, the path `f.joinPath g S hS` is the image under `S` of the point
`t` of the first edge of `g`. -/
theorem joinPath_upperHalf (t : I) :
    f.joinPath g S hS (upperHalf t) =
      S ((f.graph.sum g.graph).cellPoint (.inl (.inr g.firstEdge)) t) :=
  trans_upperHalf _ _ t

/-- The point with parameter `t` of an edge of the stacking product under the map given by `S`. -/
def joinEdgeMap (e : (f.stackGraph g).E) (t : I) : Y :=
  open scoped Classical in
  if e.1 = .inl f.lastEdge then f.joinPath g S hS t
  else S ((f.graph.sum g.graph).cellPoint (.inl e.1) t)

/-- The map `f.joinEdgeMap g S hS e` of an edge of the stacking product is continuous. -/
theorem continuous_joinEdgeMap (e : (f.stackGraph g).E) :
    Continuous (f.joinEdgeMap g S hS e) := by
  classical
  by_cases h : e.1 = .inl f.lastEdge
  · have he : f.joinEdgeMap g S hS e = f.joinPath g S hS := funext fun t ↦ if_pos h
    rw [he]
    exact (f.joinPath g S hS).continuous
  · have he : f.joinEdgeMap g S hS e =
        fun t ↦ S ((f.graph.sum g.graph).cellPoint (.inl e.1) t) :=
      funext fun t ↦ if_neg h
    rw [he]
    exact S.continuous.comp (continuous_cellPoint _)

/-- The map of the stacking product on its cells, given by `S`. -/
def joinCells : (f.stackGraph g).Cells → Y :=
  Sum.elim (fun v ↦ S ((f.graph.sum g.graph).vertex v.1))
    (Sum.elim (fun a ↦ f.joinEdgeMap g S hS a.1 a.2)
      fun a ↦ S ((f.graph.sum g.graph).cellPoint (.inr a.1) a.2))

/-- The map `f.joinCells g S hS` of the cells of the stacking product is continuous. -/
theorem continuous_joinCells : Continuous (f.joinCells g S hS) :=
  continuous_of_discreteTopology.sumElim (Continuous.sumElim
    (continuous_prod_of_discrete_left.2 fun e ↦ f.continuous_joinEdgeMap g S hS e)
    (continuous_prod_of_discrete_left.2 fun l ↦
      show Continuous fun t : I ↦ S ((f.graph.sum g.graph).cellPoint (.inr l) t) from
        S.continuous.comp (continuous_cellPoint (D := f.graph.sum g.graph) (.inr l))))

/-- The map of the graph of the stacking product given by a map `S` of the disjoint sum of the
graphs of `f` and `g` that takes the same value at the sink of `f` and at the source of `g`: the
map `S` on the vertices, the edges and the loops, the last edge of `f` and the first edge of `g`
forming one edge. -/
def joinMap : C((f.stackGraph g).Realization, Y) :=
  liftCells (D := f.stackGraph g) ⟨f.joinCells g S hS, f.continuous_joinCells g S hS⟩ (by
    classical
    intro a b h
    cases h with
    | src e =>
      change f.joinEdgeMap g S hS e 0 = S ((f.graph.sum g.graph).vertex
        ((f.graph.sum g.graph).src e.1))
      by_cases he : e.1 = .inl f.lastEdge
      · rw [joinEdgeMap, if_pos he, he]
        exact (f.joinPath g S hS).source
      · rw [joinEdgeMap, if_neg he]
        exact congrArg S (Quot.sound (Glue.src (D := f.graph.sum g.graph) e.1))
    | tgt e =>
      change f.joinEdgeMap g S hS e 1 = S ((f.graph.sum g.graph).vertex
        ((f.graph.sum g.graph).tgt (f.stackEdge g true e)))
      by_cases he : e.1 = .inl f.lastEdge
      · rw [joinEdgeMap, if_pos he, f.stackEdge_true_of_eq g he]
        exact (f.joinPath g S hS).target
      · rw [joinEdgeMap, if_neg he, f.stackEdge_true_of_ne g he]
        exact congrArg S (Quot.sound (Glue.tgt (D := f.graph.sum g.graph) e.1))
    | loop l =>
      exact congrArg S (Quot.sound (Glue.loop (D := f.graph.sum g.graph) l)))

variable {S} in
/-- The map `f.joinMap g S hS` does not change when `S` is replaced by an equal map `S'`. -/
theorem joinMap_congr {S' : C((f.graph.sum g.graph).Realization, Y)} (h : S = S')
    (hS' : S' ((f.graph.sum g.graph).vertex ((f.graph.sum g.graph).tgt (Sum.inl f.lastEdge))) =
      S' ((f.graph.sum g.graph).vertex ((f.graph.sum g.graph).src (Sum.inr g.firstEdge)))) :
    f.joinMap g S hS = f.joinMap g S' hS' := by
  subst h
  rfl

/-- A map after the map of the stacking product given by `S` is the map given by the map after
`S`. -/
theorem comp_joinMap {Z : Type u} [TopologicalSpace Z] (θ : C(Y, Z)) :
    θ.comp (f.joinMap g S hS) = f.joinMap g (θ.comp S) (congrArg θ hS) := by
  classical
  ext x
  induction x using Quot.ind with
  | mk c =>
    rcases c with v | ⟨e, t⟩ | ⟨l, t⟩
    · rfl
    · change θ (f.joinEdgeMap g S hS e t) = f.joinEdgeMap g (θ.comp S) (congrArg θ hS) e t
      unfold joinEdgeMap
      by_cases he : e.1 = .inl f.lastEdge
      · rw [if_pos he, if_pos he]
        unfold joinPath
        rw [Path.trans_apply, Path.trans_apply]
        split_ifs <;> rfl
      · rw [if_neg he, if_neg he]
        rfl
    · rfl

end Join

/-- The map of the disjoint sum of the graphs of `f` and `g` to `X × [0, 1]`: the graph `f`
compressed into `X × [0, 1/2]` and the graph `g` compressed into `X × [1/2, 1]`. -/
def stackSumMap : C((f.graph.sum g.graph).Realization, X × I) :=
  sumMap ((heightMap ⟨lowerHalf, continuous_lowerHalf⟩).comp f.map)
    ((heightMap ⟨upperHalf, continuous_upperHalf⟩).comp g.map)

/-- The compressed sink of `f` and the compressed source of `g` are the same point. -/
theorem stackSumMap_mid :
    f.stackSumMap g ((f.graph.sum g.graph).vertex
        ((f.graph.sum g.graph).tgt (Sum.inl f.lastEdge))) =
      f.stackSumMap g ((f.graph.sum g.graph).vertex
        ((f.graph.sum g.graph).src (Sum.inr g.firstEdge))) := by
  change heightMap _ (f.map (f.graph.vertex (f.graph.tgt f.lastEdge))) =
    heightMap _ (g.map (g.graph.vertex (g.graph.src g.firstEdge)))
  rw [f.tgt_lastEdge, g.src_firstEdge, f.map_t, g.map_s]
  exact congrArg (Prod.mk x₀) lowerHalf_one

/-- The stacking product of the relative graphs `f` and `g`, with `f` below `g`: the disjoint sum
of `f` compressed into `X × [0, 1/2]` and of `g` compressed into `X × [1/2, 1]`, without the sink
of `f` and the source of `g`, the last edge of `f` and the first edge of `g` being one edge. -/
def stack : RelGraphRep X x₀ n where
  graph := f.stackGraph g
  s := ⟨.inl f.s, f.inl_s_notMem g⟩
  t := ⟨.inr g.t, f.inr_t_notMem g⟩
  isGnPrime := f.isGnPrime_stackGraph g
  map := f.joinMap g (f.stackSumMap g) (f.stackSumMap_mid g)
  map_s := by
    change heightMap _ (f.map (f.graph.vertex f.s)) = (x₀, 0)
    rw [f.map_s]
    exact congrArg (Prod.mk x₀) lowerHalf_zero
  map_t := by
    change heightMap _ (g.map (g.graph.vertex g.t)) = (x₀, 1)
    rw [g.map_t]
    exact congrArg (Prod.mk x₀) upperHalf_one

/-! ### The stacking product is a stacking product -/

/-- The edge of the stacking product on which an edge of the disjoint sum lies. -/
def stackStrand (e : f.graph.E ⊕ g.graph.E) : (f.stackGraph g).E :=
  open scoped Classical in
  if h : e = .inr g.firstEdge then ⟨.inl f.lastEdge, Sum.inl_ne_inr⟩ else ⟨e, h⟩

/-- The first edge of `g` lies on the edge of the stacking product given by the last edge of `f`. -/
theorem stackStrand_firstEdge :
    f.stackStrand g (.inr g.firstEdge) = ⟨.inl f.lastEdge, Sum.inl_ne_inr⟩ :=
  dif_pos rfl

/-- An edge of the disjoint sum other than the first edge of `g` lies on itself, as an edge of the
stacking product. -/
theorem stackStrand_of_ne {e : f.graph.E ⊕ g.graph.E} (h : e ≠ .inr g.firstEdge) :
    f.stackStrand g e = ⟨e, h⟩ :=
  dif_neg h

/-- Two edges of the disjoint sum that lie on the same edge of the stacking product are equal, or
they are the last edge of `f` and the first edge of `g`. -/
theorem stackStrand_eq {e e' : f.graph.E ⊕ g.graph.E}
    (h : f.stackStrand g e = f.stackStrand g e') :
    e = e' ∨ (e = .inl f.lastEdge ∧ e' = .inr g.firstEdge) ∨
      (e = .inr g.firstEdge ∧ e' = .inl f.lastEdge) := by
  by_cases he : e = .inr g.firstEdge <;> by_cases he' : e' = .inr g.firstEdge
  · exact Or.inl (he.trans he'.symm)
  · rw [he, f.stackStrand_firstEdge g, f.stackStrand_of_ne g he'] at h
    exact Or.inr (Or.inr ⟨he, (congrArg Subtype.val h).symm⟩)
  · rw [he', f.stackStrand_firstEdge g, f.stackStrand_of_ne g he] at h
    exact Or.inr (Or.inl ⟨congrArg Subtype.val h, he'⟩)
  · rw [f.stackStrand_of_ne g he, f.stackStrand_of_ne g he'] at h
    exact Or.inl (congrArg Subtype.val h)

/-- The parameter on its edge of the stacking product of the point `t` of an edge of the disjoint
sum: `t / 2` on the last edge of `f`, `t / 2 + 1 / 2` on the first edge of `g`, and `t` on the
other edges. -/
def stackParam (e : f.graph.E ⊕ g.graph.E) : I → I :=
  open scoped Classical in
  if e = .inl f.lastEdge then lowerHalf else if e = .inr g.firstEdge then upperHalf else id

/-- On the last edge of `f`, the parameter `f.stackParam g` is `lowerHalf`. -/
theorem stackParam_lastEdge : f.stackParam g (.inl f.lastEdge) = lowerHalf :=
  if_pos rfl

/-- On the first edge of `g`, the parameter `f.stackParam g` is `upperHalf`. -/
theorem stackParam_firstEdge : f.stackParam g (.inr g.firstEdge) = upperHalf :=
  (if_neg Sum.inr_ne_inl).trans (if_pos rfl)

/-- On an edge other than the last edge of `f` and the first edge of `g`, the parameter
`f.stackParam g` is the identity. -/
theorem stackParam_of_ne {e : f.graph.E ⊕ g.graph.E} (h : e ≠ .inl f.lastEdge)
    (h' : e ≠ .inr g.firstEdge) : f.stackParam g e = id :=
  (if_neg h).trans (if_neg h')

/-- An edge of the disjoint sum is the last edge of `f`, the first edge of `g`, or neither of them.
-/
theorem stack_cases (e : f.graph.E ⊕ g.graph.E) :
    e = .inl f.lastEdge ∨ e = .inr g.firstEdge ∨
      (e ≠ .inl f.lastEdge ∧ e ≠ .inr g.firstEdge) := by
  by_cases h : e = .inl f.lastEdge
  · exact Or.inl h
  · by_cases h' : e = .inr g.firstEdge
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)

/-- An edge of the disjoint sum that ends at the sink of `f` is the last edge of `f`. -/
theorem eq_inl_lastEdge {e : f.graph.E ⊕ g.graph.E}
    (h : Sum.map f.graph.tgt g.graph.tgt e = .inl f.t) : e = .inl f.lastEdge := by
  rcases e with a | a
  · exact congrArg Sum.inl (eq_lastEdge (Sum.inl_injective h))
  · exact absurd h Sum.inr_ne_inl

/-- An edge of the disjoint sum that begins at the source of `g` is the first edge of `g`. -/
theorem eq_inr_firstEdge {e : f.graph.E ⊕ g.graph.E}
    (h : Sum.map f.graph.src g.graph.src e = .inr g.s) : e = .inr g.firstEdge := by
  rcases e with a | a
  · exact absurd h Sum.inl_ne_inr
  · exact congrArg Sum.inr (eq_firstEdge (Sum.inr_injective h))

/-- The stacking product `f.stack g` is a stacking product of `f` and `g`. -/
theorem isStackingOf_stack : IsStackingOf f g (f.stack g) := by
  have hparam : ∀ e, StrictMono (f.stackParam g e) ∧ Continuous (f.stackParam g e) := by
    intro e
    rcases f.stack_cases g e with rfl | rfl | ⟨h, h'⟩
    · rw [f.stackParam_lastEdge g]
      exact ⟨strictMono_lowerHalf, continuous_lowerHalf⟩
    · rw [f.stackParam_firstEdge g]
      exact ⟨strictMono_upperHalf, continuous_upperHalf⟩
    · rw [f.stackParam_of_ne g h h']
      exact ⟨strictMono_id, continuous_id⟩
  have hJ : Sum.map f.graph.tgt g.graph.tgt (.inl f.lastEdge) = .inl f.t ∧
      Sum.map f.graph.src g.graph.src (.inr g.firstEdge) = .inr g.s :=
    ⟨congrArg Sum.inl f.tgt_lastEdge, congrArg Sum.inr g.src_firstEdge⟩
  refine ⟨Equiv.refl _, fun e ↦ .inl (f.stackStrand g e), f.stackParam g, id, hparam,
    Function.injective_id, fun e l h ↦ Sum.inl_ne_inr h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨e, he⟩ | l) s
    · left
      by_cases h : e = .inl f.lastEdge
      · subst h
        rcases le_total (s : ℝ) (1 / 2) with hs | hs
        · obtain ⟨t, rfl⟩ := exists_lowerHalf_eq hs
          exact ⟨.inl f.lastEdge, t, congrArg Sum.inl (f.stackStrand_of_ne g Sum.inl_ne_inr),
            congrFun (f.stackParam_lastEdge g) t⟩
        · obtain ⟨t, rfl⟩ := exists_upperHalf_eq hs
          exact ⟨.inr g.firstEdge, t, congrArg Sum.inl (f.stackStrand_firstEdge g),
            congrFun (f.stackParam_firstEdge g) t⟩
      · exact ⟨e, s, congrArg Sum.inl (f.stackStrand_of_ne g he),
          congrFun (f.stackParam_of_ne g h he) s⟩
    · exact Or.inr ⟨l, rfl⟩
  · intro e e' t t' hs hp h0 h1
    rcases f.stackStrand_eq g (Sum.inl_injective hs) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, (hparam e).1.injective hp⟩
    · rw [f.stackParam_lastEdge g, f.stackParam_firstEdge g] at hp
      exact absurd (lowerHalf_eq_upperHalf hp).1 h1.ne
    · rw [f.stackParam_lastEdge g, f.stackParam_firstEdge g] at hp
      exact absurd (lowerHalf_eq_upperHalf hp.symm).2 h0.ne'
  · intro e e' hs
    rcases f.stackStrand_eq g (Sum.inl_injective hs) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .refl _
    · exact .rel _ _ hJ
    · exact .symm _ _ (.rel _ _ hJ)
  · intro e e' hee'
    obtain rfl := f.eq_inl_lastEdge g hee'.1
    obtain rfl := f.eq_inr_firstEdge g hee'.2
    exact ⟨congrArg Sum.inl ((f.stackStrand_of_ne g Sum.inl_ne_inr).trans
      (f.stackStrand_firstEdge g).symm), Or.inl ((congrFun (f.stackParam_lastEdge g) 1).trans
        (lowerHalf_one.trans (congrFun (f.stackParam_firstEdge g) 0).symm))⟩
  · intro e he
    have hne : e ≠ Sum.inr g.firstEdge := fun h ↦ he (by
      subst h
      exact Or.inr hJ.2)
    refine ⟨⟨e, hne⟩, congrArg Sum.inl (f.stackStrand_of_ne g hne), ?_, rfl, rfl⟩
    rcases f.stack_cases g e with rfl | rfl | ⟨h, h'⟩
    · exact (congrFun (f.stackParam_lastEdge g) 0).trans lowerHalf_zero
    · exact absurd rfl hne
    · exact congrFun (f.stackParam_of_ne g h h') 0
  · intro e he
    have hne : e ≠ Sum.inl f.lastEdge := fun h ↦ he (by
      subst h
      exact Or.inl hJ.1)
    rcases f.stack_cases g e with rfl | rfl | ⟨-, h⟩
    · exact absurd rfl hne
    · exact ⟨⟨.inl f.lastEdge, Sum.inl_ne_inr⟩, congrArg Sum.inl (f.stackStrand_firstEdge g),
        (congrFun (f.stackParam_firstEdge g) 1).trans upperHalf_one,
        congrArg (f.endVertex g true)
          (f.stackEdge_true_of_eq g (e := ⟨.inl f.lastEdge, Sum.inl_ne_inr⟩) rfl),
        congrArg (fun a ↦ (f.graph.sum g.graph).incidenceIndex (a, true))
          (f.stackEdge_true_of_eq g (e := ⟨.inl f.lastEdge, Sum.inl_ne_inr⟩) rfl)⟩
    · exact ⟨⟨e, h⟩, congrArg Sum.inl (f.stackStrand_of_ne g h),
        congrFun (f.stackParam_of_ne g hne h) 1,
        congrArg (f.endVertex g true) (f.stackEdge_true_of_ne g (e := ⟨e, h⟩) hne),
        congrArg (fun a ↦ (f.graph.sum g.graph).incidenceIndex (a, true))
          (f.stackEdge_true_of_ne g (e := ⟨e, h⟩) hne)⟩
  · exact fun w ↦ rfl
  · intro e t
    beta_reduce
    rcases f.stack_cases g e with rfl | rfl | ⟨h, h'⟩
    · rw [f.stackParam_lastEdge g, f.stackStrand_of_ne g Sum.inl_ne_inr]
      exact (if_pos rfl).trans (trans_lowerHalf _ _ t)
    · rw [f.stackParam_firstEdge g, f.stackStrand_firstEdge g]
      exact (if_pos rfl).trans (trans_upperHalf _ _ t)
    · rw [f.stackParam_of_ne g h h', f.stackStrand_of_ne g h']
      exact if_neg h
  · exact fun l t ↦ rfl

end RelGraphRep

end Skein

end
