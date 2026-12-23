import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaReversal
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.MatchingContraction
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.VertexBound

/-!
# `ι_n` of the bracketed word of a matching

For a matching `p` of the slots at `2n` vertices each slot gets two circles with `2n - 1` rungs
between them, the second circles are joined as `p` joins the slots, and at each vertex the first
circle of the slot `0` has a bracket of two chords to the first circles of the slots `1` and `2`.
By the STU relation of the forests each bracket becomes a vertex, so the alternating sum has as
value a unit times the trivalent graph of the matching.

## Main definitions

* `Canon.FiniteType.LMO.slotBracketWord`: the word with brackets on the circles of one slot.

## Main results

* `Canon.FiniteType.LMO.iotaChord_bracketSum_slotBracketWord`: its value.
-/

noncomputable section

namespace Canon.FiniteType

open BracketWord ChordWord

namespace BracketWord

variable {α β : Type*} {s : β → Bool}

/-- A word without brackets has one choice. -/
theorem expand_map_inl : ∀ l : List α, expand s (l.map .inl : List (α ⊕ β × α × α)) = l
  | [] => rfl
  | a :: l => by simp [expand, expand_map_inl l]

/-- A word without brackets has no names of brackets. -/
theorem names_map_inl : ∀ l : List α, names (l.map .inl : List (α ⊕ β × α × α)) = []
  | [] => rfl
  | _ :: l => by simp [names, names_map_inl l]

/-- A word without brackets has nothing to exchange. -/
theorem flipPerm_map_inl {m : ℕ} : ∀ (r : ℕ) (l : List α),
    flipPerm s m r (l.map .inl : List (α ⊕ β × α × α)) = 1
  | _, [] => rfl
  | r, _ :: l => flipPerm_map_inl (r + 1) l

end BracketWord

namespace LeggedGraph

variable {V W L L' N : Type}

/-- A labelling of the ports which tells the edges apart. -/
def IsLabelled (G : LeggedGraph V L) (ℓ : LeggedPort V L → N) : Prop :=
  ∀ a b, ℓ b = ℓ a ↔ b = a ∨ b = G.mate a

/-- Labels follow a transport. -/
theorem IsLabelled.map {G : LeggedGraph V L} {ℓ : LeggedPort V L → N} (hG : G.IsLabelled ℓ)
    (g : LeggedPort V L ≃ LeggedPort W L') {ℓ' : LeggedPort W L' → N}
    (h : ∀ a, ℓ' (g a) = ℓ a) : (G.map g).IsLabelled ℓ' := by
  intro a b
  obtain ⟨a, rfl⟩ := g.surjective a
  obtain ⟨b, rfl⟩ := g.surjective b
  rw [h, h, map_mate, g.apply_eq_iff_eq, g.apply_eq_iff_eq, hG]

/-- The partner of a port is the other one with its label. -/
theorem IsLabelled.mate_eq {G : LeggedGraph V L} {ℓ : LeggedPort V L → N} (hG : G.IsLabelled ℓ)
    {a b : LeggedPort V L} (h : ℓ b = ℓ a) (hne : b ≠ a) : G.mate a = b :=
  (((hG a b).1 h).resolve_left hne).symm

/-- A further edge takes a new label. -/
theorem IsLabelled.addEdge {G : LeggedGraph V L} {ℓ : LeggedPort V L → N} (hG : G.IsLabelled ℓ)
    {o : N} (ho : ∀ a, ℓ a ≠ o) :
    G.addEdge.IsLabelled (Sum.elim (ℓ ∘ .inl) (Sum.elim (ℓ ∘ .inr) fun _ => o)) := by
  set ℓ' := Sum.elim (ℓ ∘ .inl) (Sum.elim (ℓ ∘ .inr) fun _ : Fin 2 => o)
  have hk : ∀ q, ℓ' (keptPort q) = ℓ q := by rintro (q | q) <;> rfl
  have hcases : ∀ p : LeggedPort V (L ⊕ Fin 2), (∃ q, p = keptPort q) ∨ ∃ j, p = .inr (.inr j) := by
    rintro (q | q | j)
    exacts [.inl ⟨.inl q, rfl⟩, .inl ⟨.inr q, rfl⟩, .inr ⟨j, rfl⟩]
  have hinj : ∀ q q' : LeggedPort V L,
      (keptPort q : LeggedPort V (L ⊕ Fin 2)) = keptPort q' ↔ q = q' := by
    rintro (q | q) (q' | q') <;> simp [keptPort]
  have hne : ∀ (q : LeggedPort V L) j,
      (keptPort q : LeggedPort V (L ⊕ Fin 2)) ≠ .inr (.inr j) := by
    rintro (q | q) j <;> simp [keptPort]
  intro a b
  rcases hcases a with ⟨q, rfl⟩ | ⟨i, rfl⟩ <;> rcases hcases b with ⟨q', rfl⟩ | ⟨j, rfl⟩
  · rw [hk, hk, hG, addEdge_mate_kept, hinj, hinj]
  · rw [hk, addEdge_mate_kept]
    simp [ℓ', (ho q).symm, (hne _ j).symm]
  · rw [hk, addEdge_mate_new]
    simp [ℓ', ho q', hne]
  · rw [addEdge_mate_new]
    fin_cases i <;> fin_cases j <;> simp [ℓ']

end LeggedGraph

namespace LMO

open LeggedGraph JacobiDiagram

variable {n k : ℕ} {γ : Type}

/-- The names of chords: rungs at the slots, legs of the brackets and pairs of the matching. -/
abbrev SlotChord (n : ℕ) (γ : Type) : Type :=
  ((Fin (2 * n) × Fin 3) × Fin (2 * n - 1)) ⊕ (Fin (2 * n) × Fin 2) ⊕ γ

/-- The word with brackets on a circle of a slot: after the chord of the pair, of the leg or the
bracket come the rungs of the slot. -/
def slotBracketWord (μ : Fin (2 * n) × Fin 3 → γ) (x : (Fin (2 * n) × Fin 3) × Bool) :
    List (SlotChord n γ ⊕ Fin (2 * n) × SlotChord n γ × SlotChord n γ) :=
  cond x.2 (.inl (.inr (.inr (μ x.1))))
      (![.inr (x.1.1, .inr (.inl (x.1.1, 1)), .inr (.inl (x.1.1, 0))),
        .inl (.inr (.inl (x.1.1, 0))), .inl (.inr (.inl (x.1.1, 1)))] x.1.2) ::
    (List.ofFn fun j => .inl (x.1, j)).map .inl

/-- Labels of edges: the chords, the rungs numbered in any bound, and one for each bracket. -/
private abbrev SlotEdge (n : ℕ) (γ : Type) : Type :=
  (((Fin (2 * n) × Fin 3) × ℕ) ⊕ (Fin (2 * n) × Fin 2) ⊕ γ) ⊕ Fin (2 * n)

/-- A chord as an edge. -/
private def chordEdge : SlotChord n γ → SlotEdge n γ :=
  fun a => .inl (a.map (Prod.map id Fin.val) id)

private theorem chordEdge_injective : Function.Injective (chordEdge (n := n) (γ := γ)) :=
  Sum.inl_injective.comp
    (Sum.map_injective.2 ⟨Function.injective_id.prodMap Fin.val_injective, Function.injective_id⟩)

variable (μ : Fin (2 * n) × Fin 3 → γ) (e : Fin k ≃ (Fin (2 * n) × Fin 3) × Bool)

/-- The first edge of a circle of a slot in the standard graph. -/
private def firstEdge (x : (Fin (2 * n) × Fin 3) × Bool) : SlotEdge n γ :=
  cond x.2 (.inl (.inr (.inr (μ x.1))))
    (![.inr x.1.1, .inl (.inr (.inl (x.1.1, 0))), .inl (.inr (.inl (x.1.1, 1)))] x.1.2)

/-- The edge at a place of a circle, the brackets on the circles in `U` being unresolved. -/
private def placeEdge (U : Finset (Fin k)) (i : Fin k) (j : ℕ) : SlotEdge n γ :=
  if i ∈ U then
    if j = 0 then .inl (.inr (.inl ((e i).1.1, 1)))
    else if j = 1 then .inl (.inr (.inl ((e i).1.1, 0)))
    else .inl (.inl ((e i).1, j - 2))
  else if j = 0 then firstEdge μ (e i) else .inl (.inl ((e i).1, j - 1))

/-- The points on a circle, one more where a bracket is unresolved. -/
private def placeCount (n : ℕ) (U : Finset (Fin k)) (i : Fin k) : ℕ :=
  if i ∈ U then 2 * n + 1 else 2 * n

/-- The circle of the bracket of a vertex. -/
private def bracketCircle (b : Fin (2 * n)) : Fin k := e.symm ((b, 0), false)

/-- The labels of the ports once the brackets outside `U` are vertices. -/
private def portEdge (U : Finset (Fin k)) :
    LeggedPort {b // bracketCircle e b ∉ U} (Σ i, Fin (placeCount n U i)) → SlotEdge n γ :=
  Sum.elim (fun q => firstEdge μ ((q.1.1, q.2), false)) fun q => placeEdge μ e U q.1 q.2

variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- The forest on `m` legs, or on more than `2n` its difference with the first two exchanged. -/
private def bracketForest (R : Type) [CommRing R] [Algebra ℚ R] (n m : ℕ) :
    LeggedSpace R (Fin m) :=
  if h : 2 * n < m ∧ 1 < m then
    forest R n m - mapLegsCls R (Equiv.swap ⟨0, by omega⟩ ⟨1, h.2⟩) (forest R n m)
  else forest R n m

private theorem bracketForest_cast {m m' : ℕ} (h : m = m') :
    bracketForest R n m' = mapLegsCls R (finCongr h) (bracketForest R n m) := by
  subst h
  exact (mapLegsCls_refl _).symm

variable {μ e}

/-- A place put first among those of the member `x` of a family of numbered places. -/
private def addFirst {m m' : Fin k → ℕ} (x : Fin k) (hx : m x + 1 = m' x)
    (ho : ∀ i, i ≠ x → m i = m' i) : (Σ i, Fin (m i)) ⊕ Fin 1 ≃ Σ i, Fin (m' i) where
  toFun := Sum.elim
    (fun y => ⟨y.1, ⟨if y.1 = x then (y.2 : ℕ) + 1 else y.2, by
      obtain ⟨i, j⟩ := y
      dsimp only
      split_ifs with h
      · subst h; omega
      · rw [← ho i h]; exact j.isLt⟩⟩)
    fun _ => ⟨x, ⟨0, by omega⟩⟩
  invFun z := if h : z.1 = x ∧ (z.2 : ℕ) = 0 then .inr 0 else
    .inl ⟨z.1, ⟨if z.1 = x then (z.2 : ℕ) - 1 else z.2, by
      obtain ⟨i, j⟩ := z
      dsimp only at h ⊢
      split_ifs with h'
      · subst h'; simp only [true_and] at h; omega
      · rw [ho i h']; exact j.isLt⟩⟩
  left_inv := by
    rintro (⟨i, j⟩ | j)
    · by_cases h : i = x <;> simp [h]
    · simp [Subsingleton.elim j 0]
  right_inv := by
    rintro ⟨i, j⟩
    by_cases h : i = x ∧ (j : ℕ) = 0
    · obtain ⟨rfl, h0⟩ := h
      simp [h0, Fin.ext_iff]
    · simp only [h, dite_false, Sum.elim_inl]
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      by_cases h' : i = x
      · have : (j : ℕ) ≠ 0 := fun e => h ⟨h', e⟩
        simp [h']
        omega
      · simp [h']

/-- A bracket becomes a vertex. -/
private theorem exists_pairCls_fuse_bracket (hn : 0 < n) (U : Finset (Fin k)) (b : Fin (2 * n))
    (x : Fin k) (hxb : bracketCircle e b = x) (hx : x ∉ U)
    (G : LeggedGraph {v // bracketCircle e v ∉ insert x U}
      (Σ i, Fin (placeCount n (insert x U) i)))
    (hG : G.IsLabelled (portEdge μ e (insert x U))) :
    ∃ G₂ : LeggedGraph {v // bracketCircle e v ∉ U} (Σ i, Fin (placeCount n U i)),
      G₂.IsLabelled (portEdge μ e U) ∧
      pairCls (-(2 * n : R)) (cls R G)
          (familyCls R (fun i => Fin (placeCount n (insert x U) i))
            fun _ => bracketForest R n _) =
        pairCls (-(2 * n : R)) (cls R G₂)
          (familyCls R (fun i => Fin (placeCount n U i)) fun _ => bracketForest R n _) := by
  classical
  have hex : e x = ((b, 0), false) := hxb ▸ e.apply_symm_apply _
  have hmx : placeCount n U x = 2 * n := if_neg hx
  have hmx' : placeCount n U x + 1 = placeCount n (insert x U) x := by simp [placeCount, hx]
  have hmo : ∀ i, i ≠ x → placeCount n U i = placeCount n (insert x U) i := fun i h => by simp [placeCount, h]
  let E := addFirst x hmx' hmo
  set y₀ : Σ i, Fin (placeCount n U i) := ⟨x, ⟨0, by omega⟩⟩
  set la := E (.inr 0)
  set lc := E (.inl y₀)
  have hac : la ≠ lc := E.injective.ne Sum.inr_ne_inl
  let E₂ : (Σ i, Fin (placeCount n U i)) ≃ {l // l ≠ la} :=
    Equiv.ofBijective (fun y => ⟨E (.inl y), E.injective.ne Sum.inl_ne_inr⟩)
      ⟨fun y y' h => Sum.inl_injective (E.injective (congrArg Subtype.val h)), fun l => by
        obtain ⟨y | j, hy⟩ := E.surjective l.1
        · exact ⟨y, Subtype.ext hy⟩
        · exact absurd ((congrArg (fun j => E (.inr j)) (Subsingleton.elim 0 j)).trans hy).symm
            l.2⟩
  let ev : {v // bracketCircle e v ∉ (insert x U)} ⊕ Fin 1 ≃ {v // bracketCircle e v ∉ U} :=
    { toFun := Sum.elim (fun v => ⟨v.1, fun h => v.2 (Finset.mem_insert_of_mem h)⟩)
        fun _ => ⟨b, hxb ▸ hx⟩
      invFun := fun v => if h : v.1 = b then .inr 0 else .inl ⟨v.1, by
        subst hxb
        simpa [bracketCircle, h] using v.2⟩
      left_inv := by
        rintro (⟨v, hv⟩ | j)
        · have : v ≠ b := fun h => hv (h ▸ hxb ▸ Finset.mem_insert_self _ _)
          simp [this]
        · simp [Subsingleton.elim j 0]
      right_inv := fun v => by by_cases h : v.1 = b <;> simp [h, Subtype.ext_iff] }
  set G₂ := ((G.fuseLegs hac).mapLegs E₂.symm).mapVertices ev
  have hnew : ∀ a, portEdge μ e (insert x U) a ≠ .inr b := by
    rintro (⟨⟨v, hv⟩, i⟩ | ⟨i, j⟩)
    · have : v ≠ b := fun h => hv (h ▸ hxb ▸ Finset.mem_insert_self _ _)
      fin_cases i <;> simp [portEdge, firstEdge, this]
    · simp only [portEdge, Sum.elim_inr, placeEdge]
      split_ifs with hi h0 h1 h0
      · simp
      · simp
      · simp
      · intro h
        refine hi ?_
        have hi' : e i = ((b, 0), false) := by
          obtain ⟨⟨⟨v, t⟩, β⟩, rfl⟩ := e.symm.surjective i
          rw [Equiv.apply_symm_apply] at h ⊢
          fin_cases t <;> cases β <;> simp_all [firstEdge]
        rw [← e.symm_apply_apply i, hi']
        exact (show e.symm ((b, 0), false) = x from hxb) ▸ Finset.mem_insert_self _ _
      · simp
  have hG₂ : G₂.IsLabelled (portEdge μ e U) := by
    simp only [G₂, fuseLegs, mapVertices, LeggedGraph.rewire, mapLegs, map_map]
    refine (hG.addEdge hnew).map _ ?_
    have hE₂ : ∀ y, E₂.symm ⟨E (.inl y), E.injective.ne Sum.inl_ne_inr⟩ = y :=
      fun y => E₂.symm_apply_eq.2 rfl
    rintro (⟨v, i⟩ | l | j)
    · rfl
    · obtain ⟨z, rfl⟩ := E.surjective l
      rcases z with ⟨i, j⟩ | j
      · have hla : E (.inl ⟨i, j⟩) ≠ la := E.injective.ne Sum.inl_ne_inr
        by_cases hc : E (.inl ⟨i, j⟩) = lc
        · simp only [joinPorts, Equiv.trans_apply, Equiv.coe_fn_mk, dif_neg hla, if_pos hc]
          obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 (Sum.inl_injective (E.injective hc))
          cases hj
          simp [portEdge, placeEdge, firstEdge, ev, E, addFirst, hex]
        · have : (i ≠ x ∨ (j : ℕ) ≠ 0) := by
            by_contra h
            push Not at h
            obtain ⟨rfl, hj⟩ := h
            exact hc (congrArg (E ∘ Sum.inl) (Sigma.ext rfl (heq_of_eq (Fin.ext hj))))
          simp only [joinPorts, Equiv.trans_apply, Equiv.coe_fn_mk, dif_neg hla, if_neg hc,
            Equiv.sumCongr_apply, Sum.map_inr, hE₂, Equiv.refl_apply, Sum.elim_inr,
            Sum.elim_inl, Function.comp_apply]
          rcases eq_or_ne i x with rfl | hi
          · have hj : (j : ℕ) ≠ 0 := this.resolve_left fun h => h rfl
            simp [portEdge, placeEdge, hx, E, addFirst, hj]
          · simp [portEdge, placeEdge, hi, E, addFirst]
      · rw [Subsingleton.elim j 0]
        simp [portEdge, placeEdge, firstEdge, ev, hex, E, addFirst, la, joinPorts]
    · fin_cases j
      · simp [portEdge, firstEdge, ev, joinPorts]
      · have : E₂.symm ⟨lc, hac.symm⟩ = y₀ := hE₂ y₀
        simp [portEdge, placeEdge, firstEdge, hx, hex, joinPorts, this, y₀]
  have hcls : cls R G₂ = mapLegsCls R E₂.symm (fuseLegsCls R hac (cls R G)) := by
    rw [fuseLegsCls_cls, mapLegsCls_cls]
    exact cls_mapVertices _ _
  have hfam : familyCls R (fun i => Fin (placeCount n (insert x U) i))
      (fun i => bracketForest R n _) =
      mapLegsCls R E (attachCls R y₀ (familyCls R (fun i => Fin (placeCount n U i))
        fun i => bracketForest R n _)) := by
    have h1 : 0 + 1 < placeCount n (insert x U) x := by omega
    refine familyCls_attach _ _ _ _ x _ (insertPoint hmx' 0 (Nat.lt_of_succ_lt h1))
      (fun i h => finCongr (hmo i h)) E ?_ (fun i h => bracketForest_cast (hmo i h))
      (fun l => ?_) (fun j => rfl) fun i h l => ?_
    · rw [bracketForest, dif_pos ⟨by omega, by omega⟩, bracketForest,
        dif_neg fun h => by omega]
      exact forest_stu_insertPoint hmx' 0 h1
    · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [E, addFirst, insertPoint])))
    · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [E, addFirst, h])))
  refine ⟨G₂, hG₂, ?_⟩
  rw [hcls, hfam, pairCls_mapLegsCls_left, Equiv.symm_symm, pairCls_fuseLegsCls,
    show (⟨lc, hac.symm⟩ : {l // l ≠ la}) = E₂ y₀ from rfl, attachCls_mapLegs,
    mapLegsCls_trans]
  refine congrArg (fun π => pairCls _ _ (mapLegsCls R π _))
    (Equiv.ext ?_)
  rintro (y | j)
  · rfl
  · rw [Subsingleton.elim j 0]; rfl

/-- The brackets are resolved one by one, each giving a vertex of the graph of the matching. -/
private theorem pairCls_familyCls_bracketForest (hn : 0 < n)
    (p : Equiv.Perm (Fin (2 * n) × Fin 3)) (hp : Function.Involutive p) (hne : ∀ a, p a ≠ a)
    (hμ : ∀ s t, μ s = μ t ↔ t = s ∨ t = p s) (U : Finset (Fin k))
    (hU : ∀ i ∈ U, ∃ b, bracketCircle e b = i) :
    ∀ G : LeggedGraph {b // bracketCircle e b ∉ U} (Σ i, Fin (placeCount n U i)),
      G.IsLabelled (portEdge μ e U) →
      TrivalentSpace.ofLegged (pairCls (-(2 * n : R)) (cls R G)
          (familyCls R (fun i => Fin (placeCount n U i)) fun i => bracketForest R n _)) =
        slotFactor (-(2 * n : R)) (⟨0, by omega⟩ : Fin (2 * n)) ^ (3 * (2 * n)) •
          (JacobiModule.mk (matchingDiagram p hp hne) trivial : TrivalentSpace R) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro G hG
    have hm : ∀ i : Fin k, placeCount n ∅ i = 2 * n := fun i => if_neg (Finset.notMem_empty i)
    let π : (Σ i, Fin (placeCount n (∅ : Finset (Fin k)) i)) ≃ Σ _ : Fin k, Fin (2 * n) :=
      Equiv.sigmaCongrRight fun i => finCongr (hm i)
    let σ : {b // bracketCircle e b ∉ (∅ : Finset (Fin k))} ≃ Fin (2 * n) :=
      Equiv.subtypeUnivEquiv fun _ => Finset.notMem_empty _
    set G' := (G.mapLegs π).mapVertices σ
    have hF : familyCls R (fun _ : Fin k => Fin (2 * n)) (fun _ => forest R n (2 * n)) =
        mapLegsCls R π (familyCls R (fun i => Fin (placeCount n ∅ i))
          fun i => bracketForest R n _) := by
      rw [← familyCls_mapLegsCls]
      refine congrArg _ (funext fun i => ?_)
      rw [← bracketForest_cast (hm i), bracketForest, dif_neg fun h => lt_irrefl _ h.1]
    have hcls : cls R G' = mapLegsCls R π (cls R G) :=
      (cls_mapVertices _ _).trans (mapLegsCls_cls _ _).symm
    let ℓ : LeggedPort (Fin (2 * n)) (Σ _ : Fin k, Fin (2 * n)) → SlotEdge n γ :=
      Sum.elim (fun q => firstEdge μ (q, false)) fun q => placeEdge μ e ∅ q.1 q.2
    have hG' : G'.IsLabelled ℓ := by
      simp only [G', mapVertices, LeggedGraph.rewire, mapLegs, map_map]
      refine hG.map _ ?_
      rintro (⟨v, i⟩ | ⟨i, j⟩) <;> rfl
    have hz : ∀ (i : Fin k) (j : Fin (2 * n)), ℓ (.inr ⟨i, j⟩) =
        if (j : ℕ) = 0 then firstEdge μ (e i) else .inl (.inl ((e i).1, (j : ℕ) - 1)) :=
      fun i j => by simp [ℓ, placeEdge]
    have hv : ∀ j : Fin (2 * n), j ≠ ⟨0, by omega⟩ → (j : ℕ) ≠ 0 :=
      fun j h h' => h (Fin.ext h')
    have key := pairCls_familyCls_forest_eq_smul_matchingDiagram (R := R) (⟨0, by omega⟩) p hp hne
      e G' (fun s => hG'.mate_eq (by rw [hz]; simp [ℓ]) Sum.inr_ne_inl)
      (fun s j hj => hG'.mate_eq (by rw [hz, hz]; simp [hv j hj]) (by simp))
      (fun s => hG'.mate_eq (by rw [hz, hz]; simp [firstEdge, (hμ s (p s)).2 (.inr rfl)])
        (by simpa using hne s))
    rw [hcls, hF, pairCls_mapLegsCls] at key
    exact key
  | @insert x U hx ih =>
    intro G hG
    obtain ⟨b, rfl⟩ := hU x (Finset.mem_insert_self _ _)
    obtain ⟨G₂, hG₂, h⟩ := exists_pairCls_fuse_bracket (R := R) hn U b _ rfl hx G hG
    rw [h]
    exact ih (fun i hi => hU i (Finset.mem_insert_of_mem hi)) G₂ hG₂

attribute [local instance 10000] instBEqOfDecidableEq

variable [DecidableEq γ]

/-- The chords of the word with brackets each have two ends. -/
private theorem sum_count_expand_slotBracketWord (p : Equiv.Perm (Fin (2 * n) × Fin 3))
    (hne : ∀ a, p a ≠ a) (hsurj : Function.Surjective μ)
    (hμ : ∀ s t, μ s = μ t ↔ t = s ∨ t = p s) (a : SlotChord n γ) :
    ∑ x, (expand (fun _ => false) (slotBracketWord μ x)).count a = 2 := by
  classical
  set rungs : Fin (2 * n) × Fin 3 → List (SlotChord n γ) :=
    fun s => List.ofFn fun j => .inl (s, j)
  set head : (Fin (2 * n) × Fin 3) × Bool → List (SlotChord n γ) := fun x =>
    cond x.2 [.inr (.inr (μ x.1))]
      (![[.inr (.inl (x.1.1, 1)), .inr (.inl (x.1.1, 0))], [.inr (.inl (x.1.1, 0))],
        [.inr (.inl (x.1.1, 1))]] x.1.2)
  have hw : ∀ x, expand (fun _ => false) (slotBracketWord μ x) = head x ++ rungs x.1 := by
    rintro ⟨⟨b, t⟩, β⟩
    fin_cases t <;> cases β <;>
      simp [slotBracketWord, head, rungs, expand, -List.map_ofFn, expand_map_inl]
  simp only [hw, List.count_append, Finset.sum_add_distrib]
  rcases a with ⟨s, j⟩ | ⟨b, i⟩ | g
  · have h0 : ∀ x, (head x).count (.inl (s, j)) = 0 := by
      rintro ⟨⟨b, t⟩, β⟩
      fin_cases t <;> cases β <;> simp [head]
    have h1 : ∀ t, (rungs t).count (.inl (s, j)) = if t = s then 1 else 0 := fun t => by
      split_ifs with h
      · refine List.count_eq_one_of_mem ?_ (by simp [rungs, h])
        exact List.nodup_ofFn.2 fun i i' e => (Prod.mk.inj (Sum.inl.inj e)).2
      · exact List.count_eq_zero.2 (by simp [rungs, h])
    rw [Finset.sum_eq_zero fun x _ => h0 x, Fintype.sum_prod_type]
    simp [h1]
  · have h1 : ∀ t, (rungs t).count (.inr (.inl (b, i))) = 0 := fun t =>
      List.count_eq_zero.2 (by simp [rungs])
    simp only [h1, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fintype.sum_bool]
    rw [Finset.sum_eq_single b (fun v _ hv => by fin_cases i <;> simp [head, hv]) (by simp)]
    fin_cases i <;> simp [head]
  · have h1 : ∀ t, (rungs t).count (.inr (.inr g)) = 0 := fun t =>
      List.count_eq_zero.2 (by simp [rungs])
    have h0 : ∀ s : Fin (2 * n) × Fin 3, (head (s, false)).count (.inr (.inr g)) = 0 := by
      rintro ⟨b, t⟩
      fin_cases t <;> simp [head]
    obtain ⟨t, rfl⟩ := hsurj g
    have h2 : ∀ s, (head (s, true)).count (.inr (.inr (μ t))) =
        if s ∈ ({t, p t} : Finset _) then 1 else 0 := fun s => by
      simp [head, List.count_cons, eq_comm (a := μ s), hμ]
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [h1, add_zero, Fintype.sum_bool, h0, h2, Finset.sum_boole,
      Finset.filter_univ_mem]
    simpa using Finset.card_pair (hne t).symm

variable [Fintype γ]

/-- The value of the bracketed word of a matching: a power of `slotFactor` times the trivalent
graph of the matching. -/
theorem iotaChord_bracketSum_slotBracketWord {d : ℕ} (hn : 0 < n)
    (p : Equiv.Perm (Fin (2 * n) × Fin 3)) (hp : Function.Involutive p) (hne : ∀ a, p a ≠ a)
    (hsurj : Function.Surjective μ) (hμ : ∀ s t, μ s = μ t ↔ t = s ∨ t = p s)
    (hd : Fintype.card (SlotChord n γ) = d) :
    iotaChord R n k d (bracketSum R d
        (Sum.elim (fun c => slotBracketWord μ (e c)) fun c => c.elim0 :
          (Skeleton.circles k).Component →
            List (SlotChord n γ ⊕ Fin (2 * n) × SlotChord n γ × SlotChord n γ))) =
      slotFactor (-(2 * n : R)) (⟨0, by omega⟩ : Fin (2 * n)) ^ (3 * (2 * n)) •
        (JacobiModule.mk (matchingDiagram p hp hne) trivial : TrivalentSpace R) := by
  classical
  set eA := Fintype.equivFinOfCardEq hd
  set L : (Skeleton.circles k).Component →
      List (SlotChord n γ ⊕ Fin (2 * n) × SlotChord n γ × SlotChord n γ) :=
    Sum.elim (fun c => slotBracketWord μ (e c)) fun c => c.elim0
  rw [← bracketSum_mapWord eA (Equiv.refl (Fin (2 * n))) L]
  set L' := fun c => mapWord eA (Equiv.refl (Fin (2 * n))) (L c)
  have hexp : ∀ s c, expand s (L' c) = (expand s (L c)).map eA := fun s c => by
    simp [L', expand_mapWord]
  have hcs : ∀ s a, ∑ c, (expand s (L' c)).count a = 2 := fun s a => by
    refine (Finset.sum_congr rfl fun c _ => (perm_expand s (fun _ => false) _).count_eq a).trans ?_
    rw [Fintype.sum_sum_type, ← eA.apply_symm_apply a]
    simp only [hexp, List.count_map_of_injective _ _ eA.injective, L, Sum.elim_inl,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [e.sum_comp (fun x => (expand (fun _ => false) (slotBracketWord μ x)).count (eA.symm a))]
    exact sum_count_expand_slotBracketWord p hne hsurj hμ _
  let w : (Fin (2 * n) → Bool) → ChordWord (Skeleton.circles k) (Fin d) :=
    fun s => ⟨fun c => expand s (L' c), hcs s⟩
  set U := Finset.univ.image (bracketCircle e)
  set m := placeCount n U
  -- the letters of the word, as edges
  have hmem : ∀ i, i ∈ U ↔ (e i).1.2 = 0 ∧ (e i).2 = false := fun i => by
    simp only [U, Finset.mem_image, Finset.mem_univ, true_and, bracketCircle, e.symm_apply_eq]
    obtain ⟨⟨⟨b, t⟩, β⟩, rfl⟩ := e.symm.surjective i
    simp [eq_comm]
  have hlen : ∀ s i, ((w s).word (.inl i)).length = m i := fun s i => by
    simp only [w, hexp, List.length_map, L, Sum.elim_inl, m, placeCount, hmem]
    rcases e i with ⟨⟨b, t⟩, β⟩
    fin_cases t <;> cases β <;> simp [slotBracketWord, expand, -List.map_ofFn, expand_map_inl,
      apply_ite List.length] <;> omega
  have hlab : ∀ i (j : ℕ), j < m i →
      ((expand (fun _ => false) (L' (.inl i)))[j]?).map (chordEdge ∘ eA.symm) =
        some (placeEdge μ e U i j) := fun i j hj => by
    simp only [hexp, List.getElem?_map, Option.map_map, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, L, Sum.elim_inl, m, placeCount, placeEdge,
      hmem] at hj ⊢
    rcases he : e i with ⟨⟨b, t⟩, β⟩
    rw [he] at hj
    fin_cases t <;> cases β <;> rcases j with _ | _ | j <;>
      simp [slotBracketWord, expand, -List.map_ofFn, expand_map_inl, chordEdge, firstEdge] at hj ⊢
    all_goals omega
  let cast₀ : (Σ i, Fin (m i)) ≃ Σ i, Fin ((w fun _ => false).word (.inl i)).length :=
    Equiv.sigmaCongrRight fun i => finCongr (hlen _ i).symm
  have hval : iotaChord R n k d (bracketSum R d L') =
      ∑ s, BracketWord.sign s • iotaDiagram R n (w s).toJacobiDiagram := by
    rw [bracketSum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_zsmul, show (fun c => expand s (L' c)) = (w s).word from rfl, classOf_word_fin,
      iotaChord_ofDiagram]
  set D := (w fun _ => false).toJacobiDiagram
  let g : (Fin (2 * n) → Bool) → ∀ i, LeggedSpace R (Fin (m i)) := fun s i =>
    mapLegsCls R (flipPerm s (m i) 0 (L' (.inl i))) (forest R n (m i))
  let σ : Fin D.numVertices ≃ {b // bracketCircle e b ∉ U} :=
    haveI : IsEmpty {b // bracketCircle e b ∉ U} :=
      ⟨fun b => b.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    haveI : IsEmpty (Fin D.numVertices) := Fin.isEmpty
    Equiv.equivOfIsEmpty _ _
  set G := (D.skeletonGraph.mapLegs cast₀.symm).mapVertices σ
  have hterm : ∀ s, iotaDiagram R n (w s).toJacobiDiagram = TrivalentSpace.ofLegged
      (pairCls (-(2 * n : R)) (cls R G) (familyCls R (fun i => Fin (m i)) (g s))) := fun s => by
    rw [iotaDiagram_of_places (w fun _ => false) (w s) m (hlen s)
      ((Equiv.sigmaCongrRight fun i => flipPerm s (m i) 0 (L' (.inl i))).trans cast₀) fun q =>
        (getElem?_expand (L' (.inl q.1)) (hlen s q.1).le q.2).symm,
      circleForests, ← mapLegsCls_trans, ← familyCls_mapLegsCls,
      show cls R G = cls R (D.skeletonGraph.mapLegs cast₀.symm) from cls_mapVertices _ _,
      ← mapLegsCls_cls cast₀.symm D.skeletonGraph, pairCls_mapLegsCls_left, Equiv.symm_symm]
    rfl
  rw [hval, Finset.sum_congr rfl fun s _ => by rw [hterm s],
    ← pairCls_familyCls_bracketForest (R := R) hn p hp hne hμ U
      (fun i hi => (Finset.mem_image.1 hi).imp fun _ h => h.2) G ?_]
  · -- the choices of one bracket give the difference of two forests
    let P : Fin k → Type := fun i => {b // bracketCircle e b = i} → Bool
    let ext : ∀ i, P i → Fin (2 * n) → Bool := fun i q b =>
      if h : bracketCircle e b = i then q ⟨b, h⟩ else false
    let c : ∀ i, P i → R := fun i q => ∏ b, if q b then -1 else 1
    have hD : ∀ i, bracketForest R n (m i) = ∑ q : P i, c i q • g (ext i q) i := fun i => by
      by_cases hi : i ∈ U
      · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hi
        let : Unique {b' // bracketCircle e b' = bracketCircle e b} :=
          { default := ⟨b, rfl⟩
            uniq := fun b' => Subtype.ext (congrArg (fun x => x.1.1) (e.symm.injective b'.2)) }
        have hm : m (bracketCircle e b) = 2 * n + 1 := if_pos hi
        have hL : L' (.inl (bracketCircle e b)) = .inr (b, eA (.inr (.inl (b, 1))),
            eA (.inr (.inl (b, 0)))) :: (List.ofFn fun j => eA (.inl ((b, 0), j))).map .inl := by
          simp [L', L, mapWord, bracketCircle, slotBracketWord, Function.comp_def]
        have hone : ∀ M, mapLegsCls R (1 : Equiv.Perm (Fin M)) (forest R n M) = forest R n M :=
          fun M => mapLegsCls_refl _
        rw [← (Equiv.funUnique {b' // bracketCircle e b' = bracketCircle e b} Bool).symm.sum_comp,
          Fintype.sum_bool, bracketForest, dif_pos ⟨by omega, by omega⟩]
        simp [c, ext, g, hL, flipPerm, flipPerm_map_inl, hm, hn, hone, sub_eq_neg_add,
          -List.map_ofFn]
      · have : IsEmpty {b // bracketCircle e b = i} :=
          ⟨fun b => hi (b.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b.1))⟩
        have hm : m i = 2 * n := if_neg hi
        rw [Fintype.sum_unique, bracketForest, dif_neg (by omega)]
        simp only [c, Finset.univ_eq_empty, Finset.prod_empty, one_smul, g]
        have hL : ∃ l : List (Fin d), L' (.inl i) = l.map .inl := by
          simp only [L', L, Sum.elim_inl]
          rw [hmem] at hi
          rcases he : e i with ⟨⟨b, t⟩, β⟩
          rw [he] at hi
          refine ⟨(expand (fun _ => false) (slotBracketWord μ ((b, t), β))).map eA, ?_⟩
          fin_cases t <;> cases β <;> simp [slotBracketWord, mapWord, expand, -List.map_ofFn,
            List.map_map, Function.comp_def, expand_map_inl] at hi ⊢
        obtain ⟨l, hl⟩ := hL
        rw [hl, flipPerm_map_inl]
        exact (mapLegsCls_refl _).symm
    let F : (∀ i, P i) ≃ (Fin (2 * n) → Bool) :=
      { toFun := fun q b => q _ ⟨b, rfl⟩
        invFun := fun s i b => s b.1
        left_inv := fun q => funext fun i => funext fun ⟨b, h⟩ => by subst h; rfl
        right_inv := fun s => rfl }
    rw [funext hD, familyCls_sum, map_sum, map_sum, ← F.sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hg : (fun i => g (ext i (q i)) i) = g (F q) := funext fun i => by
      refine congrArg (fun π => mapLegsCls R π _) (flipPerm_congr _ _ fun b hb => ?_)
      have : bracketCircle e b = i := by
        simp only [L', L, Sum.elim_inl, names_mapWord] at hb
        obtain ⟨⟨⟨v, t⟩, β⟩, rfl⟩ := e.symm.surjective i
        fin_cases t <;> cases β <;>
          simp [slotBracketWord, names, names_map_inl, bracketCircle, -List.map_ofFn] at hb ⊢
        all_goals simp_all
      subst this
      simp [ext, F]
    have hsign : ∏ i, c i (q i) = ((BracketWord.sign (F q) : ℤ) : R) := by
      simp only [c, BracketWord.sign, Int.cast_prod, apply_ite (fun z : ℤ => (z : R)), Int.cast_neg,
        Int.cast_one]
      rw [← Fintype.prod_fiberwise (bracketCircle e) fun b => if F q b then (-1 : R) else 1]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun b _ => ?_
      obtain ⟨b, rfl⟩ := b
      rfl
    rw [familyCls_smul, hg, map_smul, map_smul, hsign, Int.cast_smul_eq_zsmul]
  · -- the graph of the word without choices
    have hD := (w fun _ => false).isEdgeLabelling_toJacobiDiagram
    let ℓ : D.Ends → SlotEdge n γ := fun a => ((ChordWord.wordLabel (w fun _ => false).word a).map
      (chordEdge ∘ eA.symm)).getD (.inr ⟨0, by omega⟩)
    have hℓ : ∀ a b : D.Ends, ℓ b = ℓ a ↔ b = a ∨ b = D.mate a := fun a b => by
      constructor
      · intro h
        refine or_iff_not_imp_left.2 fun hab => (hD.2 a b hab ?_).symm
        induction a using D.ends_cases with
        | vertex q => exact q.1.elim0
        | point i j =>
          induction b using D.ends_cases with
          | vertex q => exact q.1.elim0
          | point i' j' =>
            have hpt : ∀ i j, ChordWord.wordLabel (w fun _ => false).word
                (.inr (.inl ⟨.inl i, j⟩) : D.Ends) =
                  some ((w fun _ => false).pointName ⟨.inl i, j⟩) := fun i j =>
              (w fun _ => false).wordLabel_point ⟨.inl i, j⟩
            simp only [ℓ, hpt, Option.map_some, Option.getD_some] at h
            rw [hpt, hpt, (chordEdge_injective.comp eA.symm.injective) h]
      · rintro (rfl | rfl)
        · rfl
        · exact congrArg (fun o : Option (Fin d) => (o.map _).getD _) (hD.1 a)
    let π := D.skeletonPorts.trans (((Equiv.refl _).sumCongr cast₀.symm).trans
      ((σ.prodCongr (Equiv.refl (Fin 3))).sumCongr (Equiv.refl _)))
    have hG : ∀ a, G.mate (π a) = π (D.mate a) := fun a => by
      simp only [G, mapVertices, LeggedGraph.rewire, mapLegs]
      exact (map_mate _ _ _).trans
        (congrArg _ ((map_mate _ _ _).trans (congrArg _ (D.skeletonGraph_mate a))))
    have hport : ∀ a, portEdge μ e U (π a) = ℓ a := fun a => by
      induction a using D.ends_cases with
      | vertex q => exact q.1.elim0
      | point i j =>
        have hj : (j : ℕ) < m i := (hlen _ i) ▸ j.isLt
        exact (congrArg (fun o : Option (SlotEdge n γ) => o.getD (.inr ⟨0, by omega⟩))
          (hlab i j hj)).symm
    intro a b
    obtain ⟨a, rfl⟩ := π.surjective a
    obtain ⟨b, rfl⟩ := π.surjective b
    rw [hport, hport, hℓ, hG, π.apply_eq_iff_eq, π.apply_eq_iff_eq]

end LMO

end Canon.FiniteType
