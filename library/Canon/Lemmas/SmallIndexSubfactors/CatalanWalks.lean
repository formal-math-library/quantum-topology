import Canon.PrincipalGraph.Dynkin
import Canon.Lemmas.PrincipalGraph.Walks
import Canon.Lemmas.Graph.SmallNorm.Models
import Canon.Lemmas.Subfactor.Chirality.JonesDimensionUpper
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The graphs with Catalan numbers of closed walks

A connected, locally finite pointed graph without loops has `catalan k` closed walks of length
`2 k` at the base for every `k` exactly when it is the one-sided infinite path, pointed at its
end.

## Main results

* `SmallIndexSubfactors.walkCount_dynkinAInfty_two_mul`: the path has Catalan counts.
* `SmallIndexSubfactors.isomorphic_dynkinAInfty_of_walkCount`: only the path has them.
-/

open PointedGraph LambdaLattice

namespace SmallIndexSubfactors

universe u

/-- The edge counts of the one-sided infinite path. -/
theorem adj_dynkinAInfty (i j : ℕ) :
    dynkinAInfty.adj i j = if j = i + 1 ∨ i = j + 1 then 1 else 0 := by
  simp only [dynkinAInfty, ofSimpleGraph, SimpleGraph.adjMatrix_apply, SimpleGraph.fromRel_adj]
  split_ifs <;> omega

/-- The walks from the end of the one-sided infinite path are counted by the ballot numbers. -/
theorem walkCount_dynkinAInfty : ∀ k s : ℕ, dynkinAInfty.walkCount k s = ballot k s
  | 0, 0 => dynkinAInfty.walkCount_zero_base
  | 0, s + 1 => by
    rw [walkCount_zero, if_neg (show s + 1 ≠ dynkinAInfty.base from s.succ_ne_zero), ballot]
  | k + 1, 0 => by
    rw [walkCount_succ, finsum_eq_single _ 1 fun w hw => by
      rw [adj_dynkinAInfty, if_neg (by omega), mul_zero]]
    rw [adj_dynkinAInfty, if_pos (by omega), mul_one, walkCount_dynkinAInfty k 1, ballot]
  | k + 1, s + 1 => by
    rw [walkCount_succ_eq_sum _ _ _ {s, s + 2} fun w hw => by
      rw [adj_dynkinAInfty] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      exact hw (if_neg (by omega))]
    rw [Finset.sum_pair (by omega), adj_dynkinAInfty, adj_dynkinAInfty, if_pos (by omega),
      if_pos (by omega), mul_one, mul_one, walkCount_dynkinAInfty k s,
      walkCount_dynkinAInfty k (s + 2), ballot]

/-- The closed walks of length `2 k` at the end of the one-sided infinite path are counted by the
Catalan numbers. -/
theorem walkCount_dynkinAInfty_two_mul (k : ℕ) :
    dynkinAInfty.walkCount (2 * k) dynkinAInfty.base = catalan k :=
  (walkCount_dynkinAInfty (2 * k) 0).trans (ballot_two_mul_zero k)

section

variable {V : Type u} (G : PointedGraph V)

/-- Only finitely many vertices are reached by the walks of a given length. -/
theorem finite_support_walkCount (hfin : ∀ v, {w | G.adj v w ≠ 0}.Finite) :
    ∀ n, (Function.support (G.walkCount n)).Finite := by
  intro n
  induction n with
  | zero =>
    refine (Set.finite_singleton G.base).subset fun v hv => ?_
    classical
    rw [Function.mem_support, walkCount_zero] at hv
    exact Classical.byContradiction fun h => hv (if_neg h)
  | succ n ih =>
    refine (ih.biUnion fun w _ => hfin w).subset fun v hv => ?_
    rw [Function.mem_support, walkCount_succ] at hv
    obtain ⟨w, hw⟩ : ∃ w, G.walkCount n w * G.adj v w ≠ 0 :=
      not_forall.1 fun h => hv (finsum_eq_zero_of_forall_eq_zero h)
    exact Set.mem_biUnion (Function.mem_support.2 (left_ne_zero_of_mul hw))
      (show G.adj w v ≠ 0 from G.adj_comm v w ▸ right_ne_zero_of_mul hw)

/-- The walks of length `a + b` from the base back to it, by the vertex after `a` steps. -/
theorem walkCount_add_eq_finsum (hfin : ∀ v, {w | G.adj v w ≠ 0}.Finite) : ∀ b a,
    ∑ᶠ v, G.walkCount a v * G.walkCount b v = G.walkCount (a + b) G.base := by
  intro b
  induction b with
  | zero =>
    intro a
    rw [finsum_eq_single _ G.base fun v hv => by
      classical rw [G.walkCount_zero v, if_neg hv, mul_zero], walkCount_zero_base, mul_one,
      Nat.add_zero]
  | succ b ih =>
    intro a
    classical
    let s : Finset V := (finite_support_walkCount G hfin (a + 1)).toFinset ∪
      (finite_support_walkCount G hfin a).toFinset ∪ (finite_support_walkCount G hfin b).toFinset
    have hs : ∀ n, n = a + 1 ∨ n = a ∨ n = b → ∀ v ∉ s, G.walkCount n v = 0 := by
      intro n hn v hv
      simp only [s, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support] at hv
      push Not at hv
      rcases hn with rfl | rfl | rfl <;> tauto
    have hsucc : ∀ n, n = a ∨ n = b → ∀ v,
        G.walkCount (n + 1) v = ∑ w ∈ s, G.walkCount n w * G.adj v w := by
      intro n hn v
      rw [walkCount_succ]
      refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
      by_contra hws
      exact left_ne_zero_of_mul hw (hs n (by omega) w hws)
    rw [show a + (b + 1) = a + 1 + b by omega, ← ih (a + 1),
      finsum_eq_sum_of_support_subset (fun v => G.walkCount a v * G.walkCount (b + 1) v) (s := s)
        fun v hv => Classical.byContradiction fun hvs =>
          left_ne_zero_of_mul hv (hs a (by omega) v hvs),
      finsum_eq_sum_of_support_subset (fun v => G.walkCount (a + 1) v * G.walkCount b v) (s := s)
        fun v hv => Classical.byContradiction fun hvs =>
          left_ne_zero_of_mul hv (hs (a + 1) (by omega) v hvs)]
    simp only [hsucc b (Or.inr rfl), hsucc a (Or.inl rfl), Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
    rw [G.adj_comm w v]
    ring

variable {G}

/-- The first `n + 1` vertices `f 0, …, f n` are a path from the base of which the graph has no
further edges at `f i` for `i < n`. -/
def IsStem (G : PointedGraph V) (n : ℕ) (f : ℕ → V) : Prop :=
  f 0 = G.base ∧ (∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j) ∧
    ∀ i < n, ∀ w, G.adj (f i) w ≠ 0 →
      G.adj (f i) w = 1 ∧ ∃ j ≤ n, w = f j ∧ (j = i + 1 ∨ i = j + 1)

/-- Along a stem consecutive vertices are joined once. -/
theorem IsStem.walkCount_eq {n : ℕ} {f : ℕ → V} (h : IsStem G n f)
    (hedge : ∀ i < n, G.adj (f i) (f (i + 1)) = 1) :
    ∀ m ≤ n, (∀ i ≤ n, G.walkCount m (f i) = ballot m i) ∧
      ∀ v, G.walkCount m v ≠ 0 → ∃ i ≤ m, v = f i := by
  classical
  obtain ⟨h0, hinj, hrow⟩ := h
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun i hi => ?_, fun v hv => ⟨0, le_rfl, ?_⟩⟩
    · rw [walkCount_zero, ← h0]
      rcases i with _ | i
      · rw [if_pos rfl, ballot]
      · rw [if_neg fun e => absurd (hinj _ hi 0 (Nat.zero_le n) e) i.succ_ne_zero, ballot]
    · rw [walkCount_zero] at hv
      rw [h0]
      exact Classical.byContradiction fun e => hv (if_neg e)
  | succ m ih =>
    intro hm
    obtain ⟨hval, hsupp⟩ := ih (Nat.le_of_succ_le hm)
    have hadj : ∀ i j, i ≤ m → j ≤ n →
        G.adj (f j) (f i) = if j = i + 1 ∨ i = j + 1 then 1 else 0 := by
      intro i j hi hj
      rw [G.adj_comm]
      split_ifs with hij
      · rcases hij with rfl | rfl
        · exact hedge i (by omega)
        · rw [G.adj_comm]
          exact hedge j (by omega)
      · by_contra hne
        obtain ⟨k, hk, hjk, hik⟩ := (hrow i (by omega) _ hne).2
        obtain rfl := hinj _ hj _ hk hjk
        exact hij hik
    have hsum : ∀ v, G.walkCount (m + 1) v =
        ∑ i ∈ Finset.range (m + 1), ballot m i * G.adj v (f i) := by
      intro v
      rw [walkCount_succ, finsum_eq_sum_of_support_subset _
        (s := (Finset.range (m + 1)).image f) fun w hw => ?_, Finset.sum_image fun a ha b hb =>
          hinj a (by simp at ha; omega) b (by simp at hb; omega)]
      · exact Finset.sum_congr rfl fun i hi => by rw [hval i (by simp at hi; omega)]
      · obtain ⟨i, hi, rfl⟩ := hsupp w (left_ne_zero_of_mul hw)
        exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
    refine ⟨fun j hj => ?_, fun v hv => ?_⟩
    · rw [hsum, Finset.sum_congr rfl fun i hi => by
        rw [hadj i j (by simp at hi; omega) hj]]
      have hz : ∀ i, m < i → ballot m i = 0 := fun i hi => ballot_eq_zero fun h => by omega
      rcases j with _ | j
      · rw [ballot]
        rcases m with _ | m
        · simp [hz 1 Nat.one_pos]
        · rw [Finset.sum_eq_single 1 (fun b _ hb => by rw [if_neg (by omega), mul_zero])
            (fun hb => absurd (Finset.mem_range.2 (by omega)) hb), if_pos (by omega), mul_one]
      · rw [ballot, Finset.sum_congr rfl fun i _ => show
          ballot m i * (if j + 1 = i + 1 ∨ i = j + 1 + 1 then 1 else 0) =
            (if i = j then ballot m i else 0) + (if i = j + 2 then ballot m i else 0) by
          split_ifs <;> omega, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_range]
        congr 1 <;> split_ifs with hlt <;> first | rfl | (rw [hz]; omega)
    · rw [hsum] at hv
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
      have hne' : G.adj (f i) v ≠ 0 := G.adj_comm v (f i) ▸ right_ne_zero_of_mul hne
      simp only [Finset.mem_range] at hi
      obtain ⟨-, j, -, rfl, hij⟩ := hrow i (by omega) v hne'
      exact ⟨j, by omega, rfl⟩

/-- A graph with Catalan numbers of closed walks and no loops has a stem of every length. -/
theorem exists_isStem (hfin : ∀ v, {w | G.adj v w ≠ 0}.Finite) (hloop : ∀ v, G.adj v v = 0)
    (hcat : ∀ k, G.walkCount (2 * k) G.base = catalan k) : ∀ n,
    ∃ f : ℕ → V, IsStem G n f ∧ ∀ i < n, G.adj (f i) (f (i + 1)) = 1 := by
  classical
  intro n
  induction n with
  | zero =>
    exact ⟨fun _ => G.base, ⟨rfl, fun i hi j hj _ => by omega, fun i hi => absurd hi i.not_lt_zero⟩,
      fun i hi => absurd hi i.not_lt_zero⟩
  | succ n ih =>
    obtain ⟨f, hstem, hedge⟩ := ih
    have hwalk := hstem.walkCount_eq hedge
    obtain ⟨h0, hinj, hrow⟩ := hstem
    obtain ⟨hvaln, hsuppn⟩ := hwalk n le_rfl
    -- the edges at `f n` towards the earlier vertices
    have hold : ∀ i < n, G.adj (f n) (f i) = if n = i + 1 then 1 else 0 := by
      intro i hi
      rw [G.adj_comm]
      split_ifs with hni
      · subst hni
        exact hedge i hi
      · by_contra hne
        obtain ⟨k, hk, hkn, hik⟩ := (hrow i hi _ hne).2
        have := hinj n le_rfl k hk hkn
        omega
    set s : Finset V := (Finset.range (n + 1)).image f with hs
    have hmem : ∀ v, v ∈ s ↔ ∃ i ≤ n, f i = v := fun v => by
      simp only [hs, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
    have hinjOn : ∀ a ∈ Finset.range (n + 1), ∀ b ∈ Finset.range (n + 1), f a = f b → a = b :=
      fun a ha b hb => hinj a (by simp at ha; omega) b (by simp at hb; omega)
    have hstep : ∀ v, G.walkCount (n + 1) v =
        ∑ i ∈ Finset.range (n + 1), ballot n i * G.adj v (f i) := by
      intro v
      rw [walkCount_succ, finsum_eq_sum_of_support_subset _ (s := s) fun w hw => ?_,
        Finset.sum_image hinjOn]
      · exact Finset.sum_congr rfl fun i hi => by rw [hvaln i (by simp at hi; omega)]
      · obtain ⟨i, hi, rfl⟩ := hsuppn w (left_ne_zero_of_mul hw)
        exact (hmem _).2 ⟨i, hi, rfl⟩
    -- outside the stem a walk of length `n + 1` ends with an edge at `f n`
    have hnew : ∀ v ∉ s, G.walkCount (n + 1) v = G.adj (f n) v := by
      intro v hv
      rw [hstep, Finset.sum_eq_single n (fun i hi hin => ?_)
        (fun h => absurd (Finset.self_mem_range_succ n) h), ballot_self, one_mul, G.adj_comm]
      refine mul_eq_zero_of_right _ (Classical.byContradiction fun hne => hv ?_)
      simp only [Finset.mem_range] at hi
      obtain ⟨-, j, hj, rfl, -⟩ := hrow i (by omega) v (G.adj_comm v (f i) ▸ hne)
      exact (hmem _).2 ⟨j, hj, rfl⟩
    -- on the stem the counts are those of the path
    have holdv : ∀ i ≤ n, G.walkCount (n + 1) (f i) = ballot (n + 1) i := by
      intro j hj
      rw [hstep, Finset.sum_congr rfl fun i hi => show
        ballot n i * G.adj (f j) (f i) =
          ballot n i * (if j = i + 1 ∨ i = j + 1 then 1 else 0) by
        simp only [Finset.mem_range] at hi
        congr 1
        rcases Nat.lt_or_ge i n with hin | hin
        · rcases Nat.lt_or_ge j n with hjn | hjn
          · split_ifs with hij
            · rcases hij with rfl | rfl
              · rw [G.adj_comm]; exact hedge i hin
              · exact hedge j hjn
            · by_contra hne
              obtain ⟨k, hk, hik, hkj⟩ := (hrow j hjn _ hne).2
              have := hinj i hin.le k hk hik
              omega
          · obtain rfl : j = n := by omega
            rw [hold i hin]
            split_ifs <;> omega
        · obtain rfl : i = n := by omega
          rcases Nat.lt_or_ge j i with hjn | hjn
          · rw [G.adj_comm, hold j hjn]
            split_ifs <;> omega
          · obtain rfl : j = i := by omega
            rw [hloop, if_neg (by omega)]]
      have hz : ∀ i, n < i → ballot n i = 0 := fun i hi => ballot_eq_zero fun h => by omega
      rcases j with _ | j
      · rw [ballot]
        rcases n with _ | m
        · simp [hz 1 Nat.one_pos]
        · rw [Finset.sum_eq_single 1 (fun b _ hb => by rw [if_neg (by omega), mul_zero])
            (fun hb => absurd (Finset.mem_range.2 (by omega)) hb), if_pos (by omega), mul_one]
      · rw [ballot, Finset.sum_congr rfl fun i _ => show
          ballot n i * (if j + 1 = i + 1 ∨ i = j + 1 + 1 then 1 else 0) =
            (if i = j then ballot n i else 0) + (if i = j + 2 then ballot n i else 0) by
          split_ifs <;> omega, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_range]
        congr 1 <;> split_ifs with hlt <;> first | rfl | (rw [hz]; omega)
    -- so exactly one edge leaves the stem
    set t : Finset V := (finite_support_walkCount G hfin (n + 1)).toFinset \ s with ht
    have hsq : ∑ v ∈ t, G.adj (f n) v ^ 2 = 1 := by
      have h1 := (walkCount_add_eq_finsum G hfin (n + 1) (n + 1)).trans
        (by rw [← two_mul, hcat])
      rw [finsum_eq_sum_of_support_subset _ (s := s ∪ t) fun v hv => ?_,
        Finset.sum_union Finset.disjoint_sdiff, Finset.sum_image hinjOn] at h1
      · rw [Finset.sum_congr rfl fun i hi => show G.walkCount (n + 1) (f i) *
            G.walkCount (n + 1) (f i) = ballot (n + 1) i ^ 2 by
            rw [holdv i (by simp at hi; omega), sq],
          Finset.sum_congr (s₁ := t) rfl fun v hv => show G.walkCount (n + 1) v *
            G.walkCount (n + 1) v = G.adj (f n) v ^ 2 by
            rw [hnew v (Finset.mem_sdiff.1 hv).2, sq],
          ← sum_sq_ballot (n + 1), Finset.sum_range_succ _ (n + 1), ballot_self, one_pow] at h1
        omega
      · simp only [ht, Finset.union_sdiff_self_eq_union, Finset.coe_union, Set.mem_union,
          Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
        exact Or.inr (left_ne_zero_of_mul hv)
    obtain ⟨w, hwt, hw0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsq.trans_ne one_ne_zero)
    have hw1 : G.adj (f n) w = 1 := by
      have := Finset.single_le_sum (f := fun v => G.adj (f n) v ^ 2) (fun _ _ => Nat.zero_le _) hwt
      have hpos : 0 < G.adj (f n) w := Nat.pos_of_ne_zero fun h => hw0 (by simp [h])
      simp only [hsq] at this
      nlinarith
    have honly : ∀ v ∉ s, G.adj (f n) v ≠ 0 → v = w := by
      intro v hv hne
      by_contra hvw
      have hvt : v ∈ t := Finset.mem_sdiff.2 ⟨(Set.Finite.mem_toFinset _).2
        (Function.mem_support.2 ((hnew v hv).trans_ne hne)), hv⟩
      have h2 := Finset.add_le_sum (f := fun x => G.adj (f n) x ^ 2)
        (fun _ _ => Nat.zero_le _) hvt hwt hvw
      simp only [hsq, hw1] at h2
      have hpos : 0 < G.adj (f n) v ^ 2 := by positivity
      omega
    have hws : w ∉ s := (Finset.mem_sdiff.1 hwt).2
    let g : ℕ → V := Function.update f (n + 1) w
    have hg : ∀ i ≤ n, g i = f i := fun i hi => Function.update_of_ne (by omega) _ _
    have hgn : g (n + 1) = w := Function.update_self _ _ _
    refine ⟨g, ⟨(hg 0 (Nat.zero_le n)).trans h0, fun i hi j hj hij => ?_, fun i hi v hne => ?_⟩,
      fun i hi => ?_⟩
    · rcases Nat.lt_or_ge i (n + 1) with hi' | hi' <;> rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
      · rw [hg i (by omega), hg j (by omega)] at hij
        exact hinj i (by omega) j (by omega) hij
      · rw [hg i (by omega), show j = n + 1 by omega, hgn] at hij
        exact absurd ((hmem _).2 ⟨i, by omega, hij⟩) hws
      · rw [hg j (by omega), show i = n + 1 by omega, hgn] at hij
        exact absurd ((hmem _).2 ⟨j, by omega, hij.symm⟩) hws
      · omega
    · rw [hg i (by omega)] at hne ⊢
      rcases Nat.lt_or_ge i n with hin | hin
      · obtain ⟨h1, j, hj, rfl, hij⟩ := hrow i hin v hne
        exact ⟨h1, j, by omega, (hg j hj).symm, hij⟩
      · obtain rfl : i = n := by omega
        by_cases hv : v ∈ s
        · obtain ⟨j, hj, rfl⟩ := (hmem v).1 hv
          rcases Nat.lt_or_ge j i with hjn | hjn
          · have hji : i = j + 1 := Classical.byContradiction fun h =>
              hne (by rw [hold j hjn, if_neg h])
            exact ⟨by rw [hold j hjn, if_pos hji], j, by omega, (hg j hj).symm, Or.inr hji⟩
          · exact absurd (hloop (f i)) (by rwa [show j = i by omega] at hne)
        · obtain rfl := honly v hv hne
          exact ⟨hw1, i + 1, le_rfl, hgn.symm, Or.inl rfl⟩
    · rcases Nat.lt_or_ge i n with hin | hin
      · rw [hg i hin.le, hg (i + 1) hin]
        exact hedge i hin
      · obtain rfl : i = n := by omega
        rw [hg i le_rfl, hgn]
        exact hw1

/-- **The graphs with Catalan counts.** A connected, locally finite graph without loops in which
`catalan k` walks of length `2 k` return to the base for every `k` is the one-sided infinite
path, pointed at its end. -/
theorem isomorphic_dynkinAInfty_of_walkCount (hfin : ∀ v, {w | G.adj v w ≠ 0}.Finite)
    (hloop : ∀ v, G.adj v v = 0) (hconn : (SmallNormGraph.support G.adj).Connected)
    (hcat : ∀ k, G.walkCount (2 * k) G.base = catalan k) : dynkinAInfty.Isomorphic G := by
  choose F hF hFe using exists_isStem hfin hloop hcat
  -- the vertices of a stem are fixed by the counts of walks
  have hkey : ∀ n i, i ≤ n → F n i = F i i := by
    intro n i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hself : G.walkCount i (F n i) = 1 :=
        (((hF n).walkCount_eq (hFe n) i hi).1 i hi).trans (ballot_self i)
      obtain ⟨j, hj, hji⟩ :=
        ((hF i).walkCount_eq (hFe i) i le_rfl).2 (F n i) (hself.trans_ne one_ne_zero)
      rcases Nat.lt_or_ge j i with hlt | hge
      · -- then `F n i` would be `F n j`
        have h1 : G.walkCount j (F n i) = 1 :=
          (hji ▸ ((hF i).walkCount_eq (hFe i) j hj).1 j hj).trans (ballot_self j)
        have h2 := ((hF n).walkCount_eq (hFe n) j (by omega)).1 i hi
        rw [h1, ballot_eq_zero (fun h => by omega)] at h2
        exact absurd h2 one_ne_zero
      · rw [hji, show j = i by omega]
  set f : ℕ → V := fun i => F i i with hf
  have hinj : Function.Injective f := fun i j hij => by
    have h1 := hkey (max i j) i (le_max_left i j)
    have h2 := hkey (max i j) j (le_max_right i j)
    exact (hF _).2.1 i (le_max_left i j) j (le_max_right i j) (h1.trans (hij.trans h2.symm))
  have hadj : ∀ i w, G.adj (f i) w ≠ 0 →
      G.adj (f i) w = 1 ∧ ∃ j, w = f j ∧ (j = i + 1 ∨ i = j + 1) := by
    intro i w hne
    rw [hf] at hne ⊢
    simp only at hne ⊢
    rw [← hkey (i + 1) i (by omega)] at hne ⊢
    obtain ⟨h1, j, hj, rfl, hij⟩ := (hF (i + 1)).2.2 i (Nat.lt_succ_self i) w hne
    exact ⟨h1, j, hkey (i + 1) j hj, hij⟩
  have hedge : ∀ i, G.adj (f i) (f (i + 1)) = 1 := fun i => by
    have h := hFe (i + 1) i (Nat.lt_succ_self i)
    rwa [hkey (i + 1) i (by omega), hkey (i + 1) (i + 1) le_rfl] at h
  have hbase : f 0 = G.base := (hF 0).1
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨p⟩ := hconn G.base v
    suffices h : ∀ {a b : V}, (SmallNormGraph.support G.adj).Walk a b →
        (∃ i, f i = a) → ∃ i, f i = b from h p ⟨0, hbase⟩
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab _ ih =>
      rintro ⟨i, rfl⟩
      refine ih ?_
      have hne : G.adj (f i) b ≠ 0 := by
        rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h | h
        · exact h
        · exact G.adj_comm _ _ ▸ h
      obtain ⟨-, j, rfl, -⟩ := hadj i b hne
      exact ⟨j, rfl⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hbase, fun i j => ?_⟩
  change G.adj (f i) (f j) = dynkinAInfty.adj i j
  rw [adj_dynkinAInfty]
  split_ifs with hij
  · rcases hij with rfl | rfl
    · exact hedge i
    · rw [G.adj_comm]
      exact hedge j
  · by_contra hne
    obtain ⟨k, hk, hik⟩ := (hadj i _ hne).2
    exact hij (hinj hk ▸ hik)

end

end SmallIndexSubfactors
