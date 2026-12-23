import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.ConnTable

/-!
# Tabulations of connections and their flat fields

A tabulation presents a connection by sparse rows of exact numbers, with a list of its numbered
edges. Connections of tables, their conjugates, connections of tabulated automorphisms and
products of tabulated connections are tabulated, and a table of a field between two tabulated
connections gives a non-zero flat field once an evaluated test succeeds.

## Main definitions

* `FarTopology.Subfactor.Tabulation`, `ConnTable.tabulation`, `ConnTable.dualTabulation`,
  `Tabulation.comp`.
* `FarTopology.Subfactor.GraphTable.Automorphism`: a tabulated automorphism, with its connection
  and its tabulation.
* `FarTopology.Subfactor.Tabulation.withRows`: the same tabulation with its rows evaluated.
* `FarTopology.Subfactor.Tabulation.supportEntryCheck`: the test of the support of a table of a
  field and of one entry.
* `FarTopology.Subfactor.allZeroSplit`: the zero test of a row in five parts.

## Main results

* `FarTopology.Subfactor.Tabulation.exists_mem_flat_ne_zero`
-/

open SmallIndexSubfactors Subfactor
open scoped ComplexConjugate ComplexOrder

namespace FarTopology.Subfactor

variable {C : Type} [Zero C] [One C] [Add C] [Neg C] [Mul C]

/-- Rows, ends and edges of a scaled connection, by numbers. -/
structure Tabulation (P : Coding C) {K L : StringGraph} (iK : K.V → ℕ) (iL : L.V → ℕ)
    (νK : K.V → ℝ) (νL : L.V → ℝ) (γ : Connection K L) where
  /-- The scaled presentation. -/
  scaling : ComplexScaling (RingHom.id ℂ) νK νL γ
  /-- The number of an edge. -/
  key : γ.E → ℕ
  /-- The ends of a numbered edge. -/
  ends : ℕ → ℕ × ℕ
  /-- The rows. -/
  rows : ℕ → List (ℕ × C)
  /-- The constant. -/
  κ : C
  /-- The rows present the connection. -/
  presents : SparseRow.Presents P.val scaling iK iL key ends rows κ
  /-- The numbers are below this bound. -/
  bound : ℕ
  /-- They are. -/
  key_lt : ∀ e, key e < bound
  /-- The test of being an edge. -/
  isEdge : ℕ → Bool
  /-- The test finds edges only. -/
  exists_edge : ∀ q, isEdge q = true → ∃ e, key e = q
  /-- A list with all edges. -/
  edges : List ℕ
  /-- All are in it. -/
  key_mem : ∀ e, key e ∈ edges

namespace GraphTable

variable (P : Coding C) (T : GraphTable C)

/-- The gauge weight of the upper graph of a table. -/
noncomputable abbrev upperGauge : Fin T.n → ℝ :=
  fun a => (RingHom.id ℂ (P.val (T.target a.1))).re

/-- The gauge weight of the lower graph of a table. -/
noncomputable abbrev lowerGauge : Fin T.n → ℝ :=
  fun a => (RingHom.id ℂ (P.val (T.w a.1))).re

variable {P T}

/-- The gauge weights of the upper graph are positive. -/
theorem upperGauge_pos (h : T.check P = true) (a : Fin T.n) : 0 < T.upperGauge P a :=
  re_pos_of_pos (RingHom.id ℂ) (val_target_pos h a.2)

/-- The gauge weights of the lower graph are positive. -/
theorem lowerGauge_pos (h : T.check P = true) (a : Fin T.n) : 0 < T.lowerGauge P a :=
  re_pos_of_pos (RingHom.id ℂ) (P.isPos_sound _ (check_w h a.2))

/-- An automorphism of a table, by tables of it and of its inverse. -/
structure Automorphism (T : GraphTable C) where
  /-- The image. -/
  img : ℕ → ℕ
  /-- The preimage. -/
  pre : ℕ → ℕ

namespace Automorphism

variable [DecidableEq C] (θ : T.Automorphism)

/-- The test of an automorphism. -/
def check : Bool :=
  (List.range T.n).all fun a =>
    decide (θ.img a < T.n) && decide (θ.pre a < T.n) && (θ.pre (θ.img a) == a) &&
      (θ.img (θ.pre a) == a) && (T.even (θ.img a) == T.even a) && decide (T.w (θ.img a) = T.w a) &&
      (List.range T.n).all fun b => (T.nb (θ.img a)).contains (θ.img b) == (T.nb a).contains b

variable {θ}

omit [Zero C] [One C] [Add C] [Neg C] [Mul C] in
/-- What the test says. -/
theorem of_check (h : θ.check = true) {a : ℕ} (ha : a < T.n) :
    θ.img a < T.n ∧ θ.pre a < T.n ∧ θ.pre (θ.img a) = a ∧ θ.img (θ.pre a) = a ∧
      T.even (θ.img a) = T.even a ∧ T.w (θ.img a) = T.w a ∧
      ∀ b < T.n, θ.img b ∈ T.nb (θ.img a) ↔ b ∈ T.nb a := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq, List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h a ha
  exact ⟨h1, h2, h3, h4, h5, h6, fun b hb => decide_eq_decide.1 (h7 b hb)⟩

/-- The permutation of the vertices. -/
def equiv (h : θ.check = true) : Fin T.n ≃ Fin T.n where
  toFun a := ⟨θ.img a, (of_check h a.2).1⟩
  invFun a := ⟨θ.pre a, (of_check h a.2).2.1⟩
  left_inv a := Fin.ext (of_check h a.2).2.2.1
  right_inv a := Fin.ext (of_check h a.2).2.2.2.1

variable (hT : T.check P = true) (h : θ.check = true)

omit [Zero C] [One C] [Add C] [Neg C] in
/-- The gauge weight is invariant. -/
theorem target_img (h : θ.check = true) {a : ℕ} (ha : a < T.n) : T.target
    (θ.img a) = T.target a := by
  rw [GraphTable.target, GraphTable.target, (of_check h ha).2.2.2.2.1,
    (of_check h ha).2.2.2.2.2.1]

/-- The connection of a tabulated automorphism. -/
@[reducible] noncomputable def conn : Connection (T.toGraph P hT true) (T.toGraph P hT true) :=
  Connection.ofAut (equiv h) (fun a b => (of_check h a.2).2.2.2.2.2.2 b.1 b.2)
    (fun a => by
      change T.even (θ.img a) = true ↔ T.even a = true
      rw [(of_check h a.2).2.2.2.2.1])
    (fun a => by
      change GraphTable.weight P T (θ.img a) = GraphTable.weight P T a
      rw [GraphTable.weight, GraphTable.weight, (of_check h a.2).2.2.2.2.1,
        (of_check h a.2).2.2.2.2.2.1])

/-- **The tabulation of an automorphism.** -/
noncomputable def tabulation :
    Tabulation P (fun a : Fin T.n => a.1) (fun a : Fin T.n => a.1) (T.upperGauge P)
      (T.upperGauge P) (conn hT h) where
  scaling := ComplexScaling.ofAut (ψ := RingHom.id ℂ) _ _ _ _
    (fun a => by
      change (RingHom.id ℂ (P.val (T.target (θ.img a.1)))).re = _
      rw [target_img h a.2])
    (GraphTable.upperGauge_pos hT)
  key a := a.1
  ends a := (a, θ.img a)
  rows a := SparseRow.mapEval (fun b => (b, (1 : C))) (T.nb a)
  κ := 1
  presents := by
    refine ⟨Fin.val_injective, fun e => rfl, fun e p hp => ?_, fun (e : Fin T.n)
        (e' : Fin T.n) => ?_,
      P.map_one⟩
    · rw [SparseRow.mapEval_eq] at hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
      exact ⟨⟨b, (GraphTable.check_nb hT (Fin.isLt (n := T.n) e) hb).1⟩, rfl⟩
    · rw [SparseRow.mapEval_eq]
      refine (SparseRow.entry_map_const (1 : C) (GraphTable.check_nodup hT e.2) (f := fun b => b)
        Function.injective_id e'.1).trans ?_
      change _ = (if e'.1 ∈ T.nb e.1 then (1 : ℂ) else 0) * 1
      rw [P.map_one, mul_one]
  bound := T.n
  key_lt e := Fin.isLt (n := T.n) e
  isEdge q := Nat.blt q T.n
  exists_edge q hq := ⟨⟨q, by simpa using hq⟩, rfl⟩
  edges := List.range T.n
  key_mem e := List.mem_range.2 (Fin.isLt (n := T.n) e)

end Automorphism

end GraphTable

namespace ConnTable

variable [DecidableEq C] {P : Coding C} {G H : GraphTable C} {T : ConnTable C}
  {hG : G.check P = true} {hH : H.check P = true} (h : T.check P G H = true) (hU : H.U = G.U)

/-- The columns of the rows are edges. -/
theorem mem_rows (h : T.check P G H = true) (e : Fin T.m) (p : ℕ × C)
    (hp : p ∈ T.S e.1) : ∃ e' : Fin T.m, e'.1 = p.1 := by
  simp only [check, Bool.and_eq_true] at h
  exact ⟨⟨p.1, ((SparseRow.of_cellCheck h.1.1.1.1.1.2 e.2).2 p hp).1⟩, rfl⟩

/-- **The tabulation of a table.** -/
noncomputable def tabulation :
    Tabulation P (fun a : Fin G.n => a.1) (fun a : Fin H.n => a.1) (G.upperGauge P)
      (H.lowerGauge P) (conn (hG := hG) (hH := hH) h hU) where
  scaling := (data (hG := hG) (hH := hH) h hU).scaling
  key e := e.1
  ends := T.ends
  rows := SparseRow.scaleRow T.S (T.lowerScale H)
  κ := T.k
  presents := SparseRow.presents_scaling P.isValuation (data (hG := hG) (hH := hH) h hU)
    Fin.val_injective (fun _ => rfl) (mem_rows h) (fun _ _ => rfl)
    (fun e => P.isValuation.map_mul _ _) rfl
  bound := T.m
  key_lt e := Fin.isLt (n := T.m) e
  isEdge q := Nat.blt q T.m
  exists_edge q hq := ⟨⟨q, by simpa using hq⟩, rfl⟩
  edges := List.range T.m
  key_mem e := List.mem_range.2 (Fin.isLt (n := T.m) e)

/-- **The tabulation of the conjugate of a table.** -/
noncomputable def dualTabulation :
    Tabulation P (fun a : Fin H.n => a.1) (fun a : Fin G.n => a.1) (H.lowerGauge P)
      (G.upperGauge P) (conn (hG := hG) (hH := hH) h hU).dual where
  scaling := (data (hG := hG) (hH := hH) h hU).dualScaling
  key e := e.1
  ends q := ((T.ends q).2, (T.ends q).1)
  rows := SparseRow.dualRow P.cj T.S (T.upperScale G)
  κ := T.k
  presents := SparseRow.presents_dualScaling P.isValuation (data (hG := hG) (hH := hH) h hU)
    Fin.val_injective (fun _ => rfl) P.conj_val (mem_rows h) (fun _ _ => rfl)
    (fun e => P.isValuation.map_mul _ _) rfl
  bound := T.m
  key_lt e := Fin.isLt (n := T.m) e
  isEdge q := Nat.blt q T.m
  exists_edge q hq := ⟨⟨q, by simpa using hq⟩, rfl⟩
  edges := List.range T.m
  key_mem e := List.mem_range.2 (Fin.isLt (n := T.m) e)

end ConnTable

/-- The zero test of a row, with the columns first divided by their remainder modulo five,
so that equal columns are looked up among fewer. -/
noncomputable def allZeroSplit (isZero : C → Bool) (l : List (ℕ × C)) : Bool :=
  SparseRow.allEval
    (fun r => SparseRow.allZero isZero
      (SparseRow.filterEval (fun p => Nat.beq (Nat.mod p.1 5) r) l))
    [0, 1, 2, 3, 4]

omit [One C] [Neg C] in
/-- **Soundness of the divided test.** -/
theorem entry_eq_zero_of_allZeroSplit {R : Type*} [CommRing R] {val : C → R}
    (hval : SparseRow.IsValuation val) {isZero : C → Bool}
    (hzero : ∀ x, isZero x = true → val x = 0) {l : List (ℕ × C)}
    (h : allZeroSplit isZero l = true) (q : ℕ) : SparseRow.entry val l q = 0 := by
  rw [allZeroSplit, SparseRow.allEval_eq, List.all_eq_true] at h
  have hq := SparseRow.entry_eq_zero_of_allZero hval hzero
    (h (Nat.mod q 5) (show q % 5 ∈ [0, 1, 2, 3, 4] by simp; omega)) q
  rw [SparseRow.filterEval_eq] at hq
  rw [← hq]
  clear hq h
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases hp : p.1 = q
    · rw [List.filter_cons, if_pos (by simp [hp]), SparseRow.entry_cons, SparseRow.entry_cons, ih]
    · rw [SparseRow.entry_cons, if_neg hp, zero_add, ih, List.filter_cons]
      split_ifs
      · rw [SparseRow.entry_cons, if_neg hp, zero_add]
      · rfl

namespace Tabulation

variable {P : Coding C} {K L M : StringGraph} {iK : K.V → ℕ} {iL : L.V → ℕ} {iM : M.V → ℕ}
  {νK : K.V → ℝ} {νL : L.V → ℝ} {νM : M.V → ℝ} {γ : Connection K L} {δ : Connection L M}

/-- **The tabulation of a product.** -/
noncomputable def comp (X : Tabulation P iK iL νK νL γ) (Y : Tabulation P iL iM νL νM δ)
    (hi : Function.Injective iL) (hK : ∀ a, 0 < νK a) (hL : ∀ b, 0 < νL b) :
    Tabulation P iK iM νK νM (γ.comp δ) where
  scaling := X.scaling.comp hK hL Y.scaling
  key p := SparseRow.pairKey Y.bound (X.key p.1.1) (Y.key p.1.2)
  ends := SparseRow.compEnds Y.bound X.ends Y.ends
  rows := SparseRow.compRow Y.bound X.ends Y.ends X.rows Y.rows
  κ := X.κ * Y.κ
  presents := X.presents.comp P.isValuation Y.presents hi hK hL Y.key_lt
  bound := X.bound * Y.bound
  key_lt p := by
    have h1 := X.key_lt p.1.1
    have h2 := Y.key_lt p.1.2
    rw [SparseRow.pairKey]
    calc X.key p.1.1 * Y.bound + Y.key p.1.2 < (X.key p.1.1 + 1) * Y.bound := by
          rw [add_mul, one_mul]; omega
      _ ≤ X.bound * Y.bound := Nat.mul_le_mul_right _ h1
  isEdge q := X.isEdge (q / Y.bound) && Y.isEdge (q % Y.bound) &&
    Nat.beq (X.ends (q / Y.bound)).2 (Y.ends (q % Y.bound)).1
  exists_edge q hq := by
    simp only [Bool.and_eq_true, Nat.beq_eq] at hq
    obtain ⟨e, he⟩ := X.exists_edge _ hq.1.1
    obtain ⟨f, hf⟩ := Y.exists_edge _ hq.1.2
    have hend := hq.2
    rw [← he, ← hf, X.presents.ends_eq, Y.presents.ends_eq] at hend
    exact ⟨⟨(e, f), hi hend⟩, by rw [SparseRow.pairKey, he, hf, Nat.div_add_mod']⟩
  edges := SparseRow.bindEval (fun i => SparseRow.mapEval (fun g => SparseRow.pairKey Y.bound i g)
    (SparseRow.filterEval (fun g => Nat.beq (X.ends i).2 (Y.ends g).1) Y.edges)) X.edges
  key_mem p := by
    simp only [SparseRow.bindEval_eq, SparseRow.mapEval_eq, SparseRow.filterEval_eq,
      List.mem_flatMap, List.mem_map, List.mem_filter, Nat.beq_eq]
    refine ⟨_, X.key_mem p.1.1, _, ⟨Y.key_mem p.1.2, ?_⟩, rfl⟩
    rw [X.presents.ends_eq, Y.presents.ends_eq]
    exact congrArg iL p.2

/-- The test that a tabulation has the rows of a table. -/
noncomputable def rowsCheck [DecidableEq C] (X : Tabulation P iK iL νK νL γ)
    (R : ℕ → List (ℕ × C)) : Bool :=
  SparseRow.allEval (fun q => decide (X.rows q = R q)) X.edges

/-- **A tabulation with evaluated rows.** -/
noncomputable def withRows [DecidableEq C] (X : Tabulation P iK iL νK νL γ)
    (R : ℕ → List (ℕ × C)) (h : X.rowsCheck R = true) : Tabulation P iK iL νK νL γ :=
  { X with
    rows := R
    presents := by
      have hR : ∀ e, R (X.key e) = X.rows (X.key e) := fun e => by
        rw [rowsCheck, SparseRow.allEval_eq, List.all_eq_true] at h
        exact (of_decide_eq_true (h _ (X.key_mem e))).symm
      refine ⟨X.presents.key_inj, X.presents.ends_eq, fun e => ?_, fun e e' => ?_,
        X.presents.κ_eq⟩
      · rw [hR e]
        exact X.presents.mem_key e
      · rw [hR e]
        exact X.presents.entry_eq e e' }

variable {γ' : Connection K L}

/-- The test of a table of a field from `X` to `Y`: its support and one entry with positive
squared absolute value. -/
noncomputable def supportEntryCheck (X : Tabulation P iK iL νK νL γ)
    (Y : Tabulation P iK iL νK νL γ') (c : ℕ → List (ℕ × C)) (f₀ e₀ : ℕ) : Bool :=
  SparseRow.supportCheck X.ends Y.ends c X.isEdge Y.edges &&
    (Y.isEdge f₀ && X.isEdge e₀ &&
      match (c f₀).filter fun p => p.1 == e₀ with
      | [(_, x)] => P.isPos (x * P.cj x)
      | _ => false)

/-- **The flat field of a table that passes the test.** -/
theorem exists_mem_flat_ne_zero (X : Tabulation P iK iL νK νL γ)
    (Y : Tabulation P iK iL νK νL γ') (hiK : Function.Injective iK) (hiL : Function.Injective iL)
    {c : ℕ → List (ℕ × C)} {f₀ e₀ : ℕ} (h : X.supportEntryCheck Y c f₀ e₀ = true)
    (heq : ∀ f ∈ Y.edges, ∀ j,
      SparseRow.entry P.val (SparseRow.fieldRow X.rows Y.rows c Y.κ (-X.κ) f) j = 0) :
    ∃ x, x ∈ Connection.Flat γ γ' ∧ x ≠ 0 := by
  simp only [supportEntryCheck, Bool.and_eq_true] at h
  obtain ⟨hsupp, ⟨hf₀, he₀⟩, hne⟩ := h
  refine ⟨_, SparseRow.rowField_mem_flat P.isValuation X.presents Y.presents hiK hiL
    (P.add_neg _) X.exists_edge Y.key_mem hsupp
    heq,
    fun h0 => ?_⟩
  obtain ⟨f, hf⟩ := Y.exists_edge _ hf₀
  obtain ⟨e, he⟩ := X.exists_edge _ he₀
  have h1 := (SparseRow.rowField_eq_zero_iff f e).1 (congrFun (congrFun h0 f) e)
  rw [hf, he] at h1
  split at hne
  · next q x hl =>
    have hval : SparseRow.entry P.val (c f₀) e₀ = P.val x := by
      have : SparseRow.entry P.val (c f₀) e₀ =
          (((c f₀).filter fun p => p.1 == e₀).map fun p => P.val p.2).sum := by
        induction c f₀ with
        | nil => rfl
        | cons p l ih =>
          rw [SparseRow.entry_cons, ih, List.filter_cons]
          by_cases hp : p.1 = e₀ <;> simp [hp]
      rw [this, hl]
      simp
    rw [hval] at h1
    have h2 := P.isPos_sound _ hne
    rw [P.isValuation.map_mul, h1, zero_mul] at h2
    exact lt_irrefl _ h2
  · exact Bool.false_ne_true hne

end Tabulation

end FarTopology.Subfactor
