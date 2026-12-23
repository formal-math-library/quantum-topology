import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.GraphTable
import Canon.Lemmas.SmallIndexSubfactors.ComplexConnection.SparseData

/-!
# Biunitary connections from tables

Sparse rows of exact cells on numbered vertical edges between the graphs of two tables give,
when one evaluated test succeeds, complex scaled data and so a biunitary connection whose
dimension is the common eigenvalue. The initial vertices are the even class of the upper and
the odd class of the lower graph.

## Main definitions

* `FarTopology.Subfactor.ConnTable`, `ConnTable.check`: the table and its test.
* `FarTopology.Subfactor.ConnTable.data`, `ConnTable.conn`: the data and the connection.
-/

open SmallIndexSubfactors Subfactor
open scoped ComplexConjugate ComplexOrder

namespace FarTopology.Subfactor

/-- A table of vertical edges with cells. -/
structure ConnTable (C : Type) where
  /-- The number of edges. -/
  m : ℕ
  /-- The two ends of an edge. -/
  ends : ℕ → ℕ × ℕ
  /-- The rows of the cells. -/
  S : ℕ → List (ℕ × C)
  /-- The scales. -/
  Δ : ℕ → C
  /-- The constant. -/
  k : C

variable {C : Type} [Zero C] [One C] [Add C] [Neg C] [Mul C]

namespace GraphTable

variable {P : Coding C} {T : GraphTable C}

/-- The gauge weights of the upper graph are positive. -/
theorem val_target_pos (h : T.check P = true) {a : ℕ} (ha : a < T.n) : 0 < P.val (T.target a) := by
  rw [target]
  cases T.even a
  · exact P.isPos_sound _ (check_w h ha)
  · rw [cond_true, P.isValuation.map_mul]
    exact mul_pos (P.isPos_sound _ (check_U h)) (P.isPos_sound _ (check_w h ha))

end GraphTable

namespace ConnTable

variable [DecidableEq C] (P : Coding C) (G H : GraphTable C) (T : ConnTable C)

/-- The scale of an edge times the gauge weight of its upper end. -/
def upperScale (e : ℕ) : C :=
  T.Δ e * G.target (T.ends e).1

/-- The scale of an edge times the gauge weight of its lower end. -/
def lowerScale (e : ℕ) : C :=
  T.Δ e * H.w (T.ends e).2

/-- One of the two tests of unitarity. -/
noncomputable def unitaryCheck (N : ℕ) (u v : ℕ → ℕ) (nb : ℕ → List ℕ) (W P' : ℕ → C) : Bool :=
  SparseRow.allEval (fun i => SparseRow.allZero P.isZero
    (SparseRow.unitaryRow N u v nb T.S W P' (-(T.k * T.k)) i)) (List.range T.m)

/-- The sums of the weights at the ends of the edges. -/
noncomputable def sumCheck : Bool :=
  ((List.range G.n).all fun a => P.isZero (Coding.sumRange T.m (fun e => (T.ends e).1 == a)
    (fun e => H.w (T.ends e).2) + -G.target a)) &&
  ((List.range H.n).all fun b => P.isZero (Coding.sumRange T.m (fun e => (T.ends e).2 == b)
    (fun e => G.w (T.ends e).1) + -H.target b))

/-- The test of a table. -/
noncomputable def check : Bool :=
  P.isPos T.k && ((List.range T.m).all fun e => decide ((T.ends e).1 < G.n) &&
      decide ((T.ends e).2 < H.n) && (G.even (T.ends e).1 == !H.even (T.ends e).2) &&
      P.isPos (T.Δ e)) &&
    SparseRow.cellCheck P.cj T.m G.nb H.nb T.ends T.S &&
    SparseRow.endCheck T.m H.n (fun e => (T.ends e).2) H.nb &&
    SparseRow.endCheck T.m G.n (fun e => (T.ends e).1) G.nb &&
    T.sumCheck P G H &&
    T.unitaryCheck P H.n (fun e => (T.ends e).1) (fun e => (T.ends e).2) H.nb
      (T.upperScale G) (T.lowerScale H) &&
    T.unitaryCheck P G.n (fun e => (T.ends e).2) (fun e => (T.ends e).1) G.nb
      (T.lowerScale H) (T.upperScale G)

variable {P G H T}

omit [DecidableEq C] in
/-- A test of unitarity makes the rows vanish. -/
theorem entry_unitaryRow {N : ℕ} {u v : ℕ → ℕ} {nb : ℕ → List ℕ} {W P' : ℕ → C}
    (h : T.unitaryCheck P N u v nb W P' = true) {i : ℕ} (hi : i < T.m) (q : ℕ) :
    SparseRow.entry P.val (SparseRow.unitaryRow N u v nb T.S W P' (-(T.k * T.k)) i) q = 0 := by
  rw [unitaryCheck, SparseRow.allEval_eq, List.all_eq_true] at h
  exact SparseRow.entry_eq_zero_of_allZero P.isValuation P.isZero_sound
    (h i (List.mem_range.2 hi)) q

/-- The ends of an edge are vertices. -/
theorem ends_lt (h : T.check P G H = true) {e : ℕ} (he : e < T.m) :
    (T.ends e).1 < G.n ∧ (T.ends e).2 < H.n ∧ G.even (T.ends e).1 = !H.even (T.ends e).2 ∧
      P.isPos (T.Δ e) = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h.1.1.1.1.1.1.2 e he
  exact ⟨h1, h2, h3, h4⟩

variable (hG : G.check P = true) (hH : H.check P = true)

/-- The upper graph. -/
noncomputable abbrev upperGraph : StringGraph :=
  G.toGraph P hG true

/-- The lower graph. -/
noncomputable abbrev lowerGraph : StringGraph :=
  H.toGraph P hH false

variable (h : T.check P G H = true)

/-- The upper end of an edge. -/
def source (e : Fin T.m) : Fin G.n :=
  ⟨(T.ends e).1, (ends_lt h e.2).1⟩

/-- The lower end of an edge. -/
def targetEnd (e : Fin T.m) : Fin H.n :=
  ⟨(T.ends e).2, (ends_lt h e.2).2.1⟩

variable {hG hH}

/-- **The scaled data of a table.** -/
@[reducible] noncomputable def data (hU : H.U = G.U) :
    ComplexScaledData (RingHom.id ℂ) (upperGraph hG) (lowerGraph hH) where
  E := Fin T.m
  s := source h
  t := targetEnd h
  start_iff e := by
    have := (ends_lt h e.2).2.2.1
    change G.even (T.ends e).1 = true ↔ H.even (T.ends e).2 = false
    rw [this]
    simp
  S e e' := SparseRow.entry P.val (T.S e.1) e'.1
  Δ e := P.val (T.Δ e.1)
  νK a := P.val (G.target a.1)
  νL b := P.val (H.w b.1)
  k := P.val T.k
  Δ_pos e := P.isPos_sound _ (ends_lt h e.2).2.2.2
  νK_pos a := GraphTable.val_target_pos hG a.2
  νL_pos b := P.isPos_sound _ (GraphTable.check_w hH b.2)
  k_pos := P.isPos_sound _ (by simp only [check, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1)
  herm e e' := by
    simp only [check, Bool.and_eq_true] at h
    exact SparseRow.entry_conj_of_cellCheck P.conj_val h.1.1.1.1.1.2 e.2 e'.2
  supp e e' hee := by
    simp only [check, Bool.and_eq_true] at h
    exact SparseRow.entry_eq_zero_of_cellCheck h.1.1.1.1.1.2 e.2 hee
  hν e e' hK hL := by
    have he := (ends_lt h e.2).2.2.1
    have hse := (GraphTable.check_nb hG (source h e).2 hK).2.2
    have hte := (GraphTable.check_nb hH (targetEnd h e).2 hL).2.2
    have hroot : H.root P = G.root P := by rw [GraphTable.root, GraphTable.root, hU]
    have hr := GraphTable.root_pos hG
    have hr2 := GraphTable.root_mul_self hG
    simp only [source, targetEnd] at hse hte
    simp only [RingHom.id_apply, GraphTable.weight, GraphTable.target, source, targetEnd, hse, hte,
      hroot]
    have hwe : P.isPos (G.w (T.ends e).1) = true := GraphTable.check_w hG (source h e).2
    have hwe' : P.isPos (G.w (T.ends e').1) = true := GraphTable.check_w hG (source h e').2
    cases hb : H.even (T.ends e).2 <;> rw [hb] at he <;> simp only [he, Bool.not_true,
      Bool.not_false, cond_true, cond_false, if_true, if_false, Bool.false_eq_true,
      P.isValuation.map_mul]
    · rw [← P.ofReal_re (GraphTable.check_U hG), ← P.ofReal_re hwe, ← Complex.ofReal_mul,
        Complex.ofReal_re, ← hr2, Complex.ofReal_re]
      field_simp
    · rw [← P.ofReal_re (GraphTable.check_U hG), ← P.ofReal_re hwe', ← Complex.ofReal_mul,
        Complex.ofReal_re, ← hr2, Complex.ofReal_re]
      field_simp
  left e₁ e₂ d he h₁ _ := by
    simp only [check, Bool.and_eq_true] at h
    have key := SparseRow.unitary_of_rows P.isValuation (key := fun e : Fin T.m => e.1)
      Fin.val_injective (fun j => ⟨fun hj => ⟨⟨j, hj⟩, rfl⟩, fun ⟨e, he⟩ => he ▸ e.2⟩)
      (P.add_neg _) (fun i hi p hp => ((SparseRow.of_cellCheck h.1.1.1.1.1.2 hi).2 p hp).1)
      h.1.1.1.1.2 (fun i hi => entry_unitaryRow h.1.2 hi) e₁ e₂ (d := d.1) d.2
      (congrArg Fin.val he) h₁
    simp only [upperScale, lowerScale, P.isValuation.map_mul] at key
    simpa only [Fin.ext_iff, targetEnd, source] using key
  right e₁ e₂ a he h₁ _ := by
    simp only [check, Bool.and_eq_true] at h
    have key := SparseRow.unitary_of_rows P.isValuation (key := fun e : Fin T.m => e.1)
      Fin.val_injective (fun j => ⟨fun hj => ⟨⟨j, hj⟩, rfl⟩, fun ⟨e, he⟩ => he ▸ e.2⟩)
      (P.add_neg _) (fun i hi p hp => ((SparseRow.of_cellCheck h.1.1.1.1.1.2 hi).2 p hp).1)
      h.1.1.1.2 (fun i hi => entry_unitaryRow h.2 hi) e₁ e₂ (d := a.1) a.2
      (congrArg Fin.val he) ((upperGraph hG).adj_symm h₁)
    simp only [upperScale, lowerScale, P.isValuation.map_mul] at key
    simpa only [Fin.ext_iff, targetEnd, source] using key
  dim := G.root P
  dim_pos := GraphTable.root_pos hG
  sum_μ_t a := by
    simp only [check, sumCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_)
      (GraphTable.sum_μ_of_sumRange (T := H) (p := fun e => (T.ends e).1 == a.1)
        (f := fun e => (T.ends e).2) hG hU.symm (fun e he hp => ?_)
        (P.val_eq_of_isZero (h.1.1.2.1 a.1 a.2)))
    · simp [Fin.ext_iff, source, targetEnd]
    · rw [← beq_iff_eq.1 hp, ((h.1.1.1.1.1.1.2 e he).1.2 |> beq_iff_eq.1), Bool.not_not]
  sum_μ_s b := by
    simp only [check, sumCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    have hroot : H.root P = G.root P := by rw [GraphTable.root, GraphTable.root, hU]
    rw [← hroot]
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_)
      (GraphTable.sum_μ_of_sumRange (T := G) (p := fun e => (T.ends e).2 == b.1)
        (f := fun e => (T.ends e).1) hH hU (fun e he hp => ?_)
        (P.val_eq_of_isZero (h.1.1.2.2 b.1 b.2)))
    · simp [Fin.ext_iff, source, targetEnd]
    · rw [← beq_iff_eq.1 hp]
      exact beq_iff_eq.1 (h.1.1.1.1.1.1.2 e he).1.2
  β_eq := by
    change G.root P = H.root P
    rw [GraphTable.root, GraphTable.root, hU]

/-- **The connection of a table.** -/
@[reducible] noncomputable def conn (hU : H.U = G.U) :
    Connection (upperGraph hG) (lowerGraph hH) :=
  (data (hG := hG) (hH := hH) h hU).toConnection

end ConnTable

end FarTopology.Subfactor
