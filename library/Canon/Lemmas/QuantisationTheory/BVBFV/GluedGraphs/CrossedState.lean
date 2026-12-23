/-
The crossed state as the exponential of the pairs times the state.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossedPair
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.LeafPairs

/-!
# The crossed state is the exponential of the pairs times the state

Summing over the parts of the vertices and the crossed pairings, the pairs of residual coordinates
across the parts give the exponential of their quadratic functional.  What is left are graphs: if
the graphs that are not crossed for given parts contribute nothing there and the integral of each
graph is the sum of its integrals over the parts, these sum to the state.

## Main definitions

* `QuantisationTheory.BVBFV.partIntegrand`: the integrand of a graph on configurations in given parts.
* `QuantisationTheory.BVBFV.crossedBelow`: the sum over the crossed pairings in which the first
  variables lie in no pair across.

## Main results

* `QuantisationTheory.BVBFV.crossedBelow_cons`: the next variable in no pair or in one with a later
  one.
* `QuantisationTheory.BVBFV.crossedState_eq_mul_exp`: **the factorisation**.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The degrees of the entries before a position. -/
theorem sum_degree_lt_eq_listDegree_take {W : GradedSpace} (L : List W.Point) (N : ℕ) :
    (∑ c : Fin L.length, if c.1 < N then parameterDegree L (some c) else 0) =
      W.listDegree (L.take N) := by
  induction L generalizing N with
  | nil => simp [GradedSpace.listDegree]
  | cons a L ih =>
    cases N with
    | zero => simp [GradedSpace.listDegree]
    | succ N =>
      show (∑ c : Fin (L.length + 1), _) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, if_true, Fin.val_succ, Nat.succ_lt_succ_iff,
        List.take_succ_cons]
      refine (congrArg (_ + ·) (ih N)).trans ?_
      simp [GradedSpace.listDegree, parameterDegree]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

/-- Residual coordinates at positions below `m` are in no pair. -/
def IsSingleBelow {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point} (m : ℕ)
    (p : GraphEnd V G τ l → GraphEnd V G τ l) : Prop :=
  ∀ a : ResidualPosition l, a.1.1 < m → (p (Sum.inr a)).isLeft = true

open Classical in
variable (V G) in
/-- The integrand of a graph on configurations in the given parts. -/
def partIntegrand {k : ℕ} (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
    (bulk : Bool → Set M) (bdry : Bool → Set N)
    (part : Fin k ⊕ Fin (boundaryCount G l) → Bool)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) : ℂ :=
  if (∀ v, x v ∈ bulk (part (Sum.inl v))) ∧ ∀ b, y b ∈ bdry (part (Sum.inr b)) then
    graphIntegrand V G τ l P x y w
  else 0

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A graph pairs no residual coordinates. -/
theorem crossedPairs_graphPairing {k : ℕ} {τ : Fin k → V.Monomial}
    {l : List (G.variables ι).Point} (side : G.Res → Bool) (P : {P // IsGraph V G τ l P}) :
    crossedPairs side (graphPairing P) = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun ab hab => ?_
  obtain ⟨a, b, -, e, -⟩ := mem_crossedPairs.1 hab
  simp [graphPairing] at e

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The pairing of a graph has the integrand of the graph.** -/
theorem crossedIntegrand_graphPairing {k : ℕ} {τ : Fin k → V.Monomial}
    {l : List (G.variables ι).Point} {bulk : Bool → Set M} {bdry : Bool → Set N}
    (side : G.Res → Bool) (part : Fin k ⊕ Fin (boundaryCount G l) → Bool)
    (P : {P // IsGraph V G τ l P}) :
    crossedIntegrand V G τ l bulk bdry side part (graphPairing P) =
      partIntegrand V G τ l bulk bdry part P.1 := by
  funext x y w
  simp only [crossedIntegrand, partIntegrand, crossedData, crossedPairs_graphPairing side P,
    List.flatMap_nil, List.append_nil, pairingGraph_graphPairing, graphIntegrand,
    parameterSign_eq_dataSign]
  rw [graphFactors_eq_map_slots P.1 (block_eq_none_of_isGraph P.2) x y, List.map_map,
    List.map_map]
  rfl

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

open Classical in
variable (V G) in
/-- The sum of the crossed state over the pairings in which the residual coordinates at positions
below `m` are in no pair. -/
def crossedBelow (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)
    (bulk : Bool → Set M) (bdry : Bool → Set N) (side : G.Res → Bool)
    (value : (G.variables ι).Point → (G.variables ι).Point → ℂ) (m : ℕ)
    (l : List (G.variables ι).Point) : StateRing :=
  PowerSeries.mk fun k => (k.factorial : ℂ)⁻¹ •
    ∑ τ : Fin k → V.Monomial, ∑ part : Fin k ⊕ Fin (boundaryCount G l) → Bool,
      ∑ p ∈ Finset.univ.filter (fun p : GraphEnd V G τ l → GraphEnd V G τ l =>
          IsCrossedPairing side part p ∧ IsSingleBelow m p),
        crossedWeight V G τ l oM oN bulk bdry side value part p

variable {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
  {bulk : Bool → Set M} {bdry : Bool → Set N} {side : G.Res → Bool}
  {value : (G.variables ι).Point → (G.variables ι).Point → ℂ}

open Classical in
/-- Without a condition it is the crossed state. -/
theorem crossedBelow_zero (l : List (G.variables ι).Point) :
    crossedBelow V G oM oN bulk bdry side value 0 l =
      crossedState V G oM oN bulk bdry side value l := by
  rw [crossedBelow, crossedState]
  refine congrArg PowerSeries.mk (funext fun k => congrArg _ (Finset.sum_congr rfl fun τ _ =>
    Finset.sum_congr rfl fun part _ =>
      Finset.sum_congr (Finset.filter_congr fun p _ => and_iff_left ?_) fun _ _ => rfl))
  exact fun a h => absurd h (Nat.not_lt_zero _)

variable (hval : ∀ x z, value x z ≠ 0 → ∃ i r r', side r = true ∧ side r' = false ∧
  x.1 = Sum.inl (false, i, r) ∧ z.1 = Sum.inl (true, i, r') ∧
    (G.variables ι).degree x.1 + (G.variables ι).degree z.1 = 0)

include hval

open Classical in
/-- **The pairings with a given pair of non-zero value.** -/
theorem sum_crossedWeight_pair {k : ℕ} {τ : Fin k → V.Monomial}
    {S L : List (G.variables ι).Point} (f : VariableEmbedding S L) {u v : ResidualPosition L}
    (hc : ∀ a, (∃ c, f.position c = a) ↔ a ≠ u.1 ∧ a ≠ v.1) (m : ℕ)
    (hlow : ∀ c, (f.position c).1 < m ↔ c.1 < m) (hu : m ≤ u.1.1) (hv : m ≤ v.1.1)
    (huv : value (L.get u.1) (L.get v.1) ≠ 0) :
    (∑ part : Fin k ⊕ Fin (boundaryCount G L) → Bool,
      ∑ p ∈ Finset.univ.filter (fun p : GraphEnd V G τ L → GraphEnd V G τ L =>
          IsCrossedPairing side part p ∧ IsSingleBelow m p ∧ p (Sum.inr u) = Sum.inr v),
        crossedWeight V G τ L oM oN bulk bdry side value part p) =
      hbarMonomial ((((pairSplitSign f u.1 v.1 : ℤˣ) : ℤ) : ℂ) *
          value (L.get u.1) (L.get v.1)) (-1) *
        ∑ part : Fin k ⊕ Fin (boundaryCount G S) → Bool,
          ∑ q ∈ Finset.univ.filter (fun q : GraphEnd V G τ S → GraphEnd V G τ S =>
              IsCrossedPairing side part q ∧ IsSingleBelow m q),
            crossedWeight V G τ S oM oN bulk bdry side value part q := by
  obtain ⟨i, r, r', hr, hr', ex, ez, hdeg⟩ := hval _ _ huv
  have hsu : variablePart side (L.get u.1).1 = true := by rw [ex]; exact hr
  have hsv : variablePart side (L.get v.1).1 = false := by rw [ez]; exact hr'
  have hright : (residualEndField (L.get v.1).1).isRight = true := by rw [ez]; rfl
  have hswap : residualEndField (L.get v.1).1 = (residualEndField (L.get u.1).1).swap := by
    rw [ex, ez]; rfl
  rw [Finset.mul_sum]
  refine Fintype.sum_bijective (restPart f hc) (restPart_bijective f hc) _ _ fun part => ?_
  rw [Finset.mul_sum]
  have hg := injective_restEnd (V := V) (τ := τ) f hc
  have hr := range_restEnd (V := V) (τ := τ) f hc
  have hsingle : ∀ q : GraphEnd V G τ S → GraphEnd V G τ S,
      IsSingleBelow m (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q) ↔
        IsSingleBelow m q := by
    intro q
    have hmap : ∀ e : GraphEnd V G τ S, (restEnd V τ f hc e).isLeft = e.isLeft := fun e => by
      cases e <;> rfl
    constructor
    · intro h a ha
      have := h ⟨f.position a.1, (block_position f a.1).trans a.2⟩ ((hlow a.1).2 ha)
      rwa [show (Sum.inr ⟨f.position a.1, (block_position f a.1).trans a.2⟩ : GraphEnd V G τ L) =
        restEnd V τ f hc (Sum.inr a) from rfl, pairExtend_apply hg, hmap] at this
    · intro h a ha
      obtain ⟨e, he⟩ := (hr (Sum.inr a)).2
        ⟨fun e => absurd (Sum.inr_injective e ▸ ha) hu.not_gt,
          fun e => absurd (Sum.inr_injective e ▸ ha) hv.not_gt⟩
      rcases e with g | c
      · cases he
      obtain rfl := Sum.inr_injective he
      rw [← he, pairExtend_apply hg, hmap]
      exact h c ((hlow c.1).1 ha)
  symm
  refine Finset.sum_bij (fun q _ => pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q)
    (fun q hq => ?_) (fun q _ q' _ e => pairExtend_injective hg e) (fun p hp => ?_)
    fun q hq => (crossedWeight_insertPair f hc (Finset.mem_filter.1 hq).2.1 hsu hsv hdeg oM oN
      bulk bdry value).symm
  · obtain ⟨hq, hq'⟩ := (Finset.mem_filter.1 hq).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      isCrossedPairing_pairExtend f hc hsu hsv hright hswap hq, (hsingle q).2 hq',
      pairExtend_left hr q⟩
  · obtain ⟨hp, hp', hpu⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨q, hq, rfl⟩ := IsEndPairing.exists_eq_pairExtend hg hr (endField_restEnd f hc)
      (crossedOk_restEnd f hc part) hp hpu
    exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq, (hsingle q).1 hp'⟩, rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- A pair of values has one order. -/
theorem value_swap_eq_zero {x z : (G.variables ι).Point} (h : value x z ≠ 0) : value z x = 0 := by
  by_contra h'
  obtain ⟨i, r, r', -, -, ex, -, -⟩ := hval _ _ h
  obtain ⟨i', s, s', -, -, -, ex', -⟩ := hval _ _ h'
  rw [ex] at ex'
  cases ex'

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The quadratic functional has degree zero. -/
theorem twist_crossedQuadratic (b : ℤ) :
    twist b (crossedQuadratic (G := G) (ι := ι) value) = crossedQuadratic value := by
  funext l
  rcases l with _ | ⟨x, _ | ⟨z, _ | ⟨w, l⟩⟩⟩ <;> simp only [twist, crossedQuadratic, mul_zero]
  rw [show (G.variables ι).listDegree [x, z] = (G.variables ι).degree x.1 +
    (G.variables ι).degree z.1 by simp [GradedSpace.listDegree]]
  by_cases h : value x z = 0
  · by_cases h' : value z x = 0
    · simp [h, h', hbarMonomial_zero]
    · obtain ⟨_, _, _, _, _, _, _, hd⟩ := hval _ _ h'
      rw [add_comm, hd, koszulSign_zero_right, one_mul]
  · obtain ⟨_, _, _, _, _, _, _, hd⟩ := hval _ _ h
    rw [hd, koszulSign_zero_right, one_mul]

open Classical in
/-- **The next variable is in no pair or in one with a later variable.** -/
theorem crossedBelow_cons (ys : List (G.variables ι).Point) (x : (G.variables ι).Point)
    (l : List (G.variables ι).Point) :
    crossedBelow V G oM oN bulk bdry side value ys.length (ys ++ x :: l) =
      crossedBelow V G oM oN bulk bdry side value (ys.length + 1) (ys ++ x :: l) +
        ∑ j : Fin l.length,
          koszulSign StateRing ((G.variables ι).listDegree (l.take j.1))
              ((G.variables ι).degree (l.get j).1) *
            (crossedQuadratic value [x, l.get j] *
              crossedBelow V G oM oN bulk bdry side value ys.length (ys ++ l.eraseIdx j.1)) := by
  set L := ys ++ x :: l with hL
  set m := ys.length
  have hlen : L.length = m + (l.length + 1) := by simp [hL, m]
  set a₀ : Fin L.length := ⟨m, by omega⟩
  have hx : L.get a₀ = x := by simp [hL, a₀, m]
  let pos : Fin l.length → Fin L.length := fun j => ⟨m + 1 + j.1, by omega⟩
  have hz : ∀ j, L.get (pos j) = l.get j := fun j => by
    simp only [pos, hL, List.get_eq_getElem]
    rw [List.getElem_append_right (by omega)]
    simp only [show m + 1 + j.1 - ys.length = j.1 + 1 by omega, List.getElem_cons_succ]
  ext1 K
  simp only [map_add, map_sum, coeff_koszulSign_mul, crossedQuadratic, PowerSeries.coeff_C_mul,
    crossedBelow, PowerSeries.coeff_mk, mul_smul_comm, ← Finset.smul_sum, ← smul_add]
  refine congrArg _ ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (γ := Fin l.length), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  let partner : Fin l.length → (GraphEnd V G τ L → GraphEnd V G τ L) → Prop := fun j p =>
    ∃ (a b : ResidualPosition L), a.1 = a₀ ∧ b.1 = pos j ∧ p (Sum.inr a) = Sum.inr b
  have hsplit : ∀ (part : Fin K ⊕ Fin (boundaryCount G L) → Bool)
      (p : GraphEnd V G τ L → GraphEnd V G τ L),
      (if IsCrossedPairing side part p ∧ IsSingleBelow m p then
          crossedWeight V G τ L oM oN bulk bdry side value part p else 0) =
        (if IsCrossedPairing side part p ∧ IsSingleBelow (m + 1) p then
            crossedWeight V G τ L oM oN bulk bdry side value part p else 0) +
          ∑ j, if IsCrossedPairing side part p ∧ IsSingleBelow m p ∧ partner j p then
            crossedWeight V G τ L oM oN bulk bdry side value part p else 0 := by
    intro part p
    by_cases h : IsCrossedPairing side part p ∧ IsSingleBelow m p
    swap
    · rw [if_neg h, if_neg fun h' => h ⟨h'.1, fun a ha => h'.2 a (by omega)⟩,
        Finset.sum_eq_zero fun j _ => if_neg fun h' => h ⟨h'.1, h'.2.1⟩, add_zero]
    rw [if_pos h]
    by_cases h1 : IsSingleBelow (m + 1) p
    · rw [if_pos ⟨h.1, h1⟩, Finset.sum_eq_zero fun j _ => ?_, add_zero]
      refine if_neg ?_
      rintro ⟨-, -, a, b, ea, -, e⟩
      have := h1 a (by rw [ea]; exact Nat.lt_succ_self m)
      simp [e] at this
    · rw [if_neg fun h' => h1 h'.2, zero_add]
      simp only [IsSingleBelow, not_forall] at h1
      obtain ⟨a, ha, he⟩ := h1
      have ea : a.1 = a₀ := by
        refine Fin.ext ?_
        rcases Nat.lt_or_ge a.1.1 m with hlt | hge
        · exact absurd (h.2 a hlt) he
        · show a.1.1 = m
          omega
      rcases e : p (Sum.inr a) with g | b
      · simp [e] at he
      have hb1 := (h.1 (Sum.inr a)).1
      rw [e] at hb1
      have hgt : m < b.1.1 := by
        rcases Nat.lt_trichotomy b.1.1 m with hlt | heq | hgt
        · have := h.2 b hlt
          simp [hb1] at this
        · obtain rfl : b = a := Subtype.ext (Fin.ext (heq.trans (congrArg Fin.val ea).symm))
          have := variablePart_of_isCrossedPairing h.1 e
          simp at this
        · exact hgt
      have hj : b.1.1 - (m + 1) < l.length := by have := b.1.2; omega
      have hb : b.1 = pos ⟨b.1.1 - (m + 1), hj⟩ := Fin.ext (by simp only [pos]; omega)
      rw [Finset.sum_eq_single ⟨b.1.1 - (m + 1), hj⟩]
      · rw [if_pos ⟨h.1, h.2, a, b, ea, hb, e⟩]
      · intro j _ hne
        refine if_neg ?_
        rintro ⟨-, -, a', b', ea', eb, e'⟩
        obtain rfl : a' = a := Subtype.ext (ea'.trans ea.symm)
        rw [e] at e'
        obtain rfl := Sum.inr_injective e'
        refine hne (Fin.ext ?_)
        have := congrArg Fin.val eb
        simp only [pos] at this
        show j.1 = b.1.1 - (m + 1)
        omega
      · simp
  simp only [Finset.sum_filter]
  rw [Finset.sum_congr rfl fun part _ => (Finset.sum_congr rfl fun p _ => hsplit part p).trans
      (Finset.sum_add_distrib), Finset.sum_add_distrib]
  refine congrArg (_ + ·) ?_
  rw [Finset.sum_congr rfl fun part _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- the list without the pair
  set S := ys ++ l.eraseIdx j.1 with hS
  have hSlen : S.length = m + (l.length - 1) := by
    simp [hS, m, List.length_eraseIdx, j.2]
  have hjl := j.2
  let f : VariableEmbedding S L :=
    { position := fun c => ⟨if c.1 < m then c.1 else if c.1 < m + j.1 then c.1 + 1 else c.1 + 2,
        by have := c.2; split_ifs <;> omega⟩
      strictMono := fun c d h => by
        have h' : c.1 < d.1 := h
        rw [Fin.lt_def]
        dsimp only
        split_ifs <;> omega
      get_position := fun c => by
        have := c.2
        simp only [hS, hL, List.get_eq_getElem]
        by_cases h1 : c.1 < m
        · simp only [h1, if_true]
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        · simp only [h1, if_false]
          rw [List.getElem_append_right (as := ys) (bs := l.eraseIdx j.1) (by omega),
            List.getElem_eraseIdx]
          by_cases h2 : c.1 < m + j.1
          · simp only [h2, if_true]
            rw [List.getElem_append_right (as := ys) (by omega)]
            simp only [show c.1 + 1 - ys.length = (c.1 - ys.length) + 1 by omega,
              List.getElem_cons_succ, dif_pos (show c.1 - ys.length < j.1 by omega)]
          · simp only [h2, if_false]
            rw [List.getElem_append_right (as := ys) (by omega)]
            simp only [show c.1 + 2 - ys.length = (c.1 - ys.length + 1) + 1 by omega,
              List.getElem_cons_succ, dif_neg (show ¬ c.1 - ys.length < j.1 by omega)] }
  have hval' : ∀ c, (f.position c).1 =
      if c.1 < m then c.1 else if c.1 < m + j.1 then c.1 + 1 else c.1 + 2 := fun c => rfl
  have hrange : ∀ a, (∃ c, f.position c = a) ↔ a ≠ a₀ ∧ a ≠ pos j := by
    intro a
    constructor
    · rintro ⟨c, rfl⟩
      constructor <;> intro e <;> have e := congrArg Fin.val e <;>
        simp only [hval', a₀, pos] at e <;> split_ifs at e <;> omega
    · rintro ⟨h1, h2⟩
      have h1 : a.1 ≠ m := fun e => h1 (Fin.ext e)
      have h2 : a.1 ≠ m + 1 + j.1 := fun e => h2 (Fin.ext e)
      have := a.2
      refine ⟨⟨if a.1 < m then a.1 else if a.1 < m + 1 + j.1 then a.1 - 1 else a.1 - 2,
        by split_ifs <;> omega⟩, Fin.ext ?_⟩
      rw [hval']
      dsimp only
      split_ifs <;> omega
  have hlow : ∀ c, (f.position c).1 < m ↔ c.1 < m := fun c => by
    rw [hval']; split_ifs <;> omega
  have hsum₀ : (∑ c, if f.position c < a₀ then parameterDegree S (some c) else 0) =
      (G.variables ι).listDegree ys := by
    rw [Finset.sum_congr rfl fun c _ => if_congr (show f.position c < a₀ ↔ c.1 < m from hlow c)
      rfl rfl, sum_degree_lt_eq_listDegree_take]
    simp [hS, m]
  have hsum₁ : (∑ c, if f.position c < pos j then parameterDegree S (some c) else 0) =
      (G.variables ι).listDegree ys + (G.variables ι).listDegree (l.take j.1) := by
    rw [Finset.sum_congr rfl fun c _ => if_congr (show f.position c < pos j ↔ c.1 < m + j.1 by
      rw [Fin.lt_def, hval']; simp only [pos]; split_ifs <;> omega) rfl rfl,
      sum_degree_lt_eq_listDegree_take]
    simp only [hS, GradedSpace.listDegree, List.take_append, List.map_append, List.sum_append]
    rw [List.take_of_length_le (by omega), show m + j.1 - ys.length = j.1 by omega,
      List.take_eraseIdx_eq_take_of_le _ _ _ le_rfl]
  have hd₀ : parameterDegree L (some a₀) = (G.variables ι).degree x.1 := by
    show (G.variables ι).degree (L.get a₀).1 = _
    rw [hx]
  have hd₁ : parameterDegree L (some (pos j)) = (G.variables ι).degree (l.get j).1 := by
    show (G.variables ι).degree (L.get (pos j)).1 = _
    rw [hz]
  by_cases hxz : value x (l.get j) ≠ 0
  · obtain ⟨i, r, r', -, -, ex, ez, hdeg⟩ := hval _ _ hxz
    let u : ResidualPosition L := ⟨a₀, by rw [hx, ex]; rfl⟩
    let v : ResidualPosition L := ⟨pos j, by rw [hz, ez]; rfl⟩
    have key := sum_crossedWeight_pair (V := V) (τ := τ) (oM := oM) (oN := oN) (bulk := bulk)
      (bdry := bdry) hval f (u := u) (v := v) hrange m hlow (Nat.le_refl m)
      (show m ≤ m + 1 + j.1 by omega)
      (by show value (L.get a₀) (L.get (pos j)) ≠ 0; rw [hx, hz]; exact hxz)
    simp only [Finset.sum_filter, Finset.mul_sum] at key
    refine (Finset.sum_congr rfl fun part _ => Finset.sum_congr rfl fun p _ => if_congr ?_ rfl
      rfl).trans (key.trans (Finset.sum_congr rfl fun part _ => Finset.sum_congr rfl fun p _ => ?_))
    · refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h => ⟨u, v, rfl, rfl, h⟩⟩
      rintro ⟨a, b, ea, eb, e⟩
      obtain rfl : a = u := Subtype.ext ea
      obtain rfl : b = v := Subtype.ext eb
      exact e
    · rw [← mul_assoc, hbarMonomial_mul, zero_add, value_swap_eq_zero hval hxz, mul_zero, add_zero]
      rw [mul_ite, mul_zero]
      refine if_congr Iff.rfl (congrArg (fun t => hbarMonomial t (-1) * _) ?_) rfl
      show ((pairSplitSign f a₀ (pos j) : ℤ) : ℂ) * value (L.get a₀) (L.get (pos j)) = _
      rw [hx, hz]
      refine congrArg (fun t : ℤˣ => ((t : ℤ) : ℂ) * value x (l.get j)) ?_
      rw [pairSplitSign, hsum₀, hsum₁, hd₀, hd₁, if_neg (by simp [a₀, pos, Fin.lt_def]; omega),
        add_zero, show (G.variables ι).degree x.1 = -(G.variables ι).degree (l.get j).1 by linarith]
      exact congrArg _ (by ring)
  rw [not_not] at hxz
  by_cases hzx : value (l.get j) x ≠ 0
  · obtain ⟨i, r, r', -, -, ez, ex, hdeg⟩ := hval _ _ hzx
    let u : ResidualPosition L := ⟨pos j, by rw [hz, ez]; rfl⟩
    let v : ResidualPosition L := ⟨a₀, by rw [hx, ex]; rfl⟩
    have key := sum_crossedWeight_pair (V := V) (τ := τ) (oM := oM) (oN := oN) (bulk := bulk)
      (bdry := bdry) hval f (u := u) (v := v) (fun a => (hrange a).trans and_comm) m hlow
      (show m ≤ m + 1 + j.1 by omega) (Nat.le_refl m)
      (by show value (L.get (pos j)) (L.get a₀) ≠ 0; rw [hx, hz]; exact hzx)
    simp only [Finset.sum_filter, Finset.mul_sum] at key
    refine (Finset.sum_congr rfl fun part _ => Finset.sum_congr rfl fun p _ => if_congr ?_ rfl
      rfl).trans (key.trans (Finset.sum_congr rfl fun part _ => Finset.sum_congr rfl fun p _ => ?_))
    · refine and_congr_right fun hp => and_congr_right fun _ => ⟨?_, fun h => ⟨v, u, rfl, rfl, ?_⟩⟩
      · rintro ⟨a, b, ea, eb, e⟩
        obtain rfl : a = v := Subtype.ext ea
        obtain rfl : b = u := Subtype.ext eb
        rw [← e]
        exact (hp (Sum.inr v)).1
      · rw [← h]
        exact (hp (Sum.inr u)).1
    · rw [← mul_assoc, hbarMonomial_mul, zero_add, hxz, zero_add]
      rw [mul_ite, mul_zero]
      refine if_congr Iff.rfl (congrArg (fun t => hbarMonomial t (-1) * _) ?_) rfl
      show ((pairSplitSign f (pos j) a₀ : ℤ) : ℂ) * value (L.get (pos j)) (L.get a₀) = _
      rw [hx, hz, koszulSign, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
      refine congrArg (fun t : ℤˣ => ((t : ℤ) : ℂ) * value (l.get j) x) ?_
      rw [pairSplitSign, hsum₀, hsum₁, hd₀, hd₁, if_pos (by simp [a₀, pos, Fin.lt_def]; omega)]
      exact congrArg _ (by linear_combination (G.variables ι).listDegree ys * hdeg)
  rw [not_not] at hzx
  simp only [hxz, hzx, mul_zero, add_zero, hbarMonomial_zero, zero_mul, ite_self,
    Finset.sum_const_zero]
  refine Finset.sum_eq_zero fun part _ => Finset.sum_eq_zero fun p _ => ?_
  split_ifs with h
  swap
  · rfl
  obtain ⟨hp, -, a, b, ea, eb, e⟩ := h
  have h0 : ((crossedPairs side p).map fun ab => value (L.get ab.1) (L.get ab.2)).prod = 0 := by
    refine List.prod_eq_zero (List.mem_map.2 ?_)
    cases hs : variablePart side (L.get a.1).1
    · have hb := (hp (Sum.inr a)).1
      rw [e] at hb
      exact ⟨_, mem_crossedPairs.2
          ⟨b, a, by rw [variablePart_of_isCrossedPairing hp e, hs]; rfl, hb, rfl⟩,
        by simp only [ea, eb]; rw [hz, hx]; exact hzx⟩
    · exact ⟨_, mem_crossedPairs.2 ⟨a, b, hs, e, rfl⟩,
        by simp only [ea, eb]; rw [hz, hx]; exact hxz⟩
  simp only [crossedWeight, h0, mul_zero, zero_mul, hbarMonomial_zero]

omit hval

open Classical in
/-- **Pairings without pairs across are graphs.** -/
theorem crossedBelow_length
    (hvanish : ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
      (P : {P // IsGraph V G τ l P}) (part : Fin k ⊕ Fin (boundaryCount G l) → Bool),
      ¬ IsCrossedPairing side part (graphPairing P) →
        configurationIntegral oM oN (partIntegrand V G τ l bulk bdry part P.1) = 0)
    (hsplit : ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
      (P : {P // IsGraph V G τ l P}),
      configurationIntegral oM oN (graphIntegrand V G τ l P.1) =
        ∑ part, configurationIntegral oM oN (partIntegrand V G τ l bulk bdry part P.1))
    (l : List (G.variables ι).Point) :
    crossedBelow V G oM oN bulk bdry side value l.length l = feynmanState V G oM oN l := by
  ext1 K
  rw [crossedBelow, feynmanState, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
  have hfilter : ∀ (part : Fin K ⊕ Fin (boundaryCount G l) → Bool)
      (p : GraphEnd V G τ l → GraphEnd V G τ l),
      IsCrossedPairing side part p → IsSingleBelow l.length p →
        IsEndPairing endField endOk p := by
    intro part p hp hs x
    obtain ⟨h1, h2, h3⟩ := hp x
    refine ⟨h1, h2, ?_⟩
    rcases x with h | a
    · rcases e : p (Sum.inl h) with h' | b
      · intro g g' eg eg' hgg
        rw [e] at h3
        subst eg eg'
        have hpart : endPart side part (Sum.inl (Sum.inl g) : GraphEnd V G τ l) =
            endPart side part (Sum.inl (Sum.inl g')) := by
          simp only [endPart, hgg]
        rw [crossedOk, if_pos hpart] at h3
        exact h3 g g' rfl rfl hgg
      · trivial
    · have := hs a a.1.2
      rcases e : p (Sum.inr a) with h' | b
      · trivial
      · simp [e] at this
  have hw : ∀ (part : Fin K ⊕ Fin (boundaryCount G l) → Bool) (P : {P // IsGraph V G τ l P}),
      crossedWeight V G τ l oM oN bulk bdry side value part (graphPairing P) =
        hbarMonomial
          (Complex.I ^ K * (∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length) *
              ((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ l P.1 *
            configurationIntegral oM oN (partIntegrand V G τ l bulk bdry part P.1))
          ((edgeCount V G τ l P.1 : ℤ) - K - ∑ b, ((blockAt G l b).2.length : ℤ)) := by
    intro part P
    have hnil := crossedPairs_graphPairing side P
    have hint := crossedIntegrand_graphPairing (bulk := bulk) (bdry := bdry) side part P
    simp only [crossedWeight, hnil, hint, pairingGraph_graphPairing, List.map_nil, List.prod_nil,
      mul_one, List.length_nil, Nat.cast_zero, sub_zero]
  calc
    _ = ∑ part : Fin K ⊕ Fin (boundaryCount G l) → Bool,
        ∑ P : {P // IsGraph V G τ l P},
          if IsCrossedPairing side part (graphPairing P) then
            crossedWeight V G τ l oM oN bulk bdry side value part (graphPairing P) else 0 := by
      refine Finset.sum_congr rfl fun part _ => ?_
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij (fun P _ => graphPairing P) (fun P hP => ?_)
        (fun P _ P' _ e => Subtype.ext ?_) (fun p hp => ?_) fun _ _ => rfl).symm
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hP).2, fun a _ => ?_⟩
        rfl
      · rw [← pairingGraph_graphPairing P, ← pairingGraph_graphPairing P', e]
      · obtain ⟨hp, hs⟩ := (Finset.mem_filter.1 hp).2
        have hp' := hfilter part p hp hs
        refine ⟨⟨pairingGraph p, isGraph_pairingGraph hp'⟩, Finset.mem_filter.2
          ⟨Finset.mem_univ _, ?_⟩, eq_graphPairing hp'⟩
        rw [eq_graphPairing hp']
        exact hp
    _ = ∑ part : Fin K ⊕ Fin (boundaryCount G l) → Bool, ∑ P : {P // IsGraph V G τ l P},
        hbarMonomial
          (Complex.I ^ K * (∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length) *
              ((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ l P.1 *
            configurationIntegral oM oN (partIntegrand V G τ l bulk bdry part P.1))
          ((edgeCount V G τ l P.1 : ℤ) - K - ∑ b, ((blockAt G l b).2.length : ℤ)) := by
      refine Finset.sum_congr rfl fun part _ => Finset.sum_congr rfl fun P _ => ?_
      split_ifs with h
      · exact hw part P
      · rw [hvanish K τ l P part h, mul_zero, hbarMonomial_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Eq.trans ?_ (Finset.sum_subtype (p := IsGraph V G τ l) (F := inferInstance)
        (Finset.univ.filter (IsGraph V G τ l))
        (fun P => by simp) fun P => graphWeight V G oM oN τ l P).symm
      refine Finset.sum_congr rfl fun P _ => ?_
      simp only [graphWeight, hsplit K τ l P, hbarMonomial, Finset.mul_sum, map_sum,
        Finset.sum_mul]

include hval

/-- **The sums are the exponential of the pairs times the state.** -/
theorem crossedBelow_eq
    (hvanish : ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
      (P : {P // IsGraph V G τ l P}) (part : Fin k ⊕ Fin (boundaryCount G l) → Bool),
      ¬ IsCrossedPairing side part (graphPairing P) →
        configurationIntegral oM oN (partIntegrand V G τ l bulk bdry part P.1) = 0)
    (hsplit : ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
      (P : {P // IsGraph V G τ l P}),
      configurationIntegral oM oN (graphIntegrand V G τ l P.1) =
        ∑ part, configurationIntegral oM oN (partIntegrand V G τ l bulk bdry part P.1))
    (ys l : List (G.variables ι).Point) :
    crossedBelow V G oM oN bulk bdry side value ys.length (ys ++ l) =
      mul (exp (crossedQuadratic value)) (fun r => feynmanState V G oM oN (ys ++ r)) l := by
  induction hN : l.length using Nat.strong_induction_on generalizing ys l with
  | _ N ih =>
    subst hN
    rcases l with _ | ⟨x, l⟩
    · rw [List.append_nil, crossedBelow_length hvanish hsplit]
      simp [mul, splits, _root_.BVBFV.exp, pow, one]
    · have hq : ∀ b, twist b (crossedQuadratic (G := G) (ι := ι) value) = crossedQuadratic value :=
        twist_crossedQuadratic hval
      rw [crossedBelow_cons hval, mul_cons, twist_exp hq,
        show insertion x (exp (crossedQuadratic value)) =
          mul (insertion x (crossedQuadratic value)) (exp (crossedQuadratic value)) from
            funext fun m => exp_cons hq x m,
        mul_assoc', add_comm]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [mul_entry_apply (φ := insertion x (crossedQuadratic value)) rfl (fun y y' m => rfl)]
        refine Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl ?_)
        exact ih _ (by simp [List.length_eraseIdx, j.2]) ys _ rfl
      · have he : (fun m => feynmanState V G oM oN (ys ++ [x] ++ m)) =
            insertion x (fun m => feynmanState V G oM oN (ys ++ m)) := funext fun m => by
          simp [insertion]
        have h := ih l.length (by simp) (ys ++ [x]) l rfl
        rw [he] at h
        simpa using h

/-- **The crossed state is the exponential of the pairs times the state.** -/
theorem crossedState_eq_mul_exp
    (hvanish : ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
      (P : {P // IsGraph V G τ l P}) (part : Fin k ⊕ Fin (boundaryCount G l) → Bool),
      ¬ IsCrossedPairing side part (graphPairing P) →
        configurationIntegral oM oN (partIntegrand V G τ l bulk bdry part P.1) = 0)
    (hsplit : ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
      (P : {P // IsGraph V G τ l P}),
      configurationIntegral oM oN (graphIntegrand V G τ l P.1) =
        ∑ part, configurationIntegral oM oN (partIntegrand V G τ l bulk bdry part P.1)) :
    crossedState V G oM oN bulk bdry side value =
      mul (exp (crossedQuadratic value)) (feynmanState V G oM oN) := by
  funext l
  exact (crossedBelow_zero l).symm.trans (crossedBelow_eq hval hvanish hsplit [] l)

end QuantisationTheory.BVBFV
