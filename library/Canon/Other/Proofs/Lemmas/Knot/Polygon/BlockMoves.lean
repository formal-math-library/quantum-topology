import Canon.Other.Proofs.Lemmas.Knot.Polygon.EdgeList
import Mathlib.Data.List.Range

/-!
# Moving a polygon block by block

A polygon in embedded triangles is moved one block of vertices after another: first each point
`c k` inside its edge from `v k` is replaced by a point `m k` beside it, then each `v k` by the
path round it.

## Main results

* `Canon.Polygon.IsLoopOfType.insert_inEdge`
* `Canon.PLDisc.isLoopOfType_bands`
-/

noncomputable section

namespace Canon.Polygon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Embeddedness depends only on the vertices up to the last. -/
theorem IsEmbedded.congr {m : ℕ} {p q : ℕ → E} (h : IsEmbedded m p) (e : ∀ k ≤ m, p k = q k) :
    IsEmbedded m q := by
  refine ⟨h.pos, by rw [← e m le_rfl, ← e 0 (Nat.zero_le m), h.closed],
    fun i hi j hj a ha b hb hab => h.injective i hi j hj a ha b hb ?_⟩
  rwa [e i hi.le, e (i + 1) hi, e j hj.le, e (j + 1) hj]

/-- A vertex put inside the last edge of a list keeps the type. -/
theorem IsLoopOfType.insert_inEdge {l : List E} {a b : E} {κ : KnotType}
    (h : IsLoopOfType (b :: l ++ [a]) κ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsLoopOfType (b :: l ++ [a, a + θ • (b - a)]) κ := by
  obtain ⟨he, hκ⟩ := h
  set L := b :: l ++ [a] with hL
  set c := a + θ • (b - a)
  have e : b :: l ++ [a, c] = L ++ [c] := by simp [L]
  have hlast : loop L (L.length - 1) = a ∧ loop L L.length = b := by
    have hlt : L.length - 1 < L.length := by simp [L]
    refine ⟨?_, by simp [loop, L]⟩
    rw [loop, Nat.mod_eq_of_lt hlt, List.getD_eq_getElem _ _ hlt]
    simp [L]
  have hloop : ∀ k ≤ L.length + 1, insertLast L.length (loop L) c k = loop (L ++ [c]) k := by
    intro k hk
    simp only [insertLast, loop, List.length_append, List.length_singleton]
    split_ifs with h₁ h₂
    · rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt (by omega), List.getD_append _ _ _ _ h₁]
    · subst h₂
      rw [Nat.mod_eq_of_lt (by omega), List.getD_append_right _ _ _ _ le_rfl]
      simp
    · obtain rfl : k = L.length + 1 := by omega
      simp [L]
  have he' : IsEmbedded (L.length + 1) (insertLast L.length (loop L) c) := by
    simpa only [hlast, c] using he.insertLast_inEdge hθ
  have ht : type _ he' = κ := by
    rw [← hκ, ← type_insertLast_inEdge he hθ]
    exact type_congr _ _ fun k _ => by simp only [hlast, c]
  rw [e, IsLoopOfType, List.length_append, List.length_singleton]
  exact ⟨he'.congr hloop, (type_congr _ _ fun k hk => (hloop k hk).symm).trans ht⟩

end Canon.Polygon

namespace Canon.PLDisc

open Finset TriangleSurface Polygon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {x : α → E} {κ : KnotType}

/-- A vertex of a triangle on the last edge of an edge list may be put in between. -/
theorem IsEdgeList.snoc (hx : IsEmbedded T x) {a b c : α} {l : List α}
    (h : IsEdgeList T (b :: l ++ [a])) (hc : c ∉ b :: l ++ [a])
    (ht : ({a, b, c} : Finset α) ∈ T) : IsEdgeList T (b :: l ++ [a, c]) := by
  obtain ⟨hab, hac, hbc⟩ := ne_of_card_triple (hx.card_eq _ ht)
  have hedge : ∀ {p q : α}, p ≠ q → ({p, q} : Finset α) ⊆ {a, b, c} →
      ({p, q} : Finset α) ∈ edges T := fun hpq hs => mem_edges.2 ⟨card_pair hpq, _, ht, hs⟩
  refine .of_chain (by simp) ?_ ?_
  · show (b :: l ++ [a, c]).Nodup
    rw [show b :: l ++ [a, c] = (b :: l ++ [a]) ++ [c] by simp]
    exact List.nodup_append'.2 ⟨h.nodup, List.nodup_singleton c, by simpa using hc⟩
  · show List.IsChain _ (b :: (l ++ [a, c]) ++ [b])
    rw [show b :: (l ++ [a, c]) ++ [b] = (b :: l ++ [a]) ++ [c, b] by simp]
    refine (h.chain.left_of_append).append (List.isChain_pair.2 (hedge hbc.symm (by
      simp [Finset.insert_subset_iff]))) fun p hp q hq => ?_
    rw [List.getLast?_concat] at hp
    obtain rfl : a = p := Option.some.inj hp
    obtain rfl : c = q := by simpa using hq
    exact hedge hac (by simp [Finset.insert_subset_iff])

/-- Blocks of an edge list are replaced one after another. -/
theorem isLoopOfType_blocks (A B : ℕ → List α) {n : ℕ} (hn : 2 ≤ n)
    (hA : ∀ k, A k ≠ []) (hB : ∀ k, B k ≠ [])
    (hstep : ∀ k < n, ∀ R : List α, n - 1 ≤ R.length →
      (∀ z ∈ R, ∃ i < n, i ≠ k ∧ (z ∈ A i ∨ z ∈ B i)) →
      (R.head? = (A ((k + 1) % n)).head? ∨ R.head? = (B ((k + 1) % n)).head?) →
      (R.getLast? = (A ((k + n - 1) % n)).getLast? ∨
        R.getLast? = (B ((k + n - 1) % n)).getLast?) →
      IsEdgeList T (R ++ A k) → IsEdgeList T (R ++ B k) ∧
        (IsLoopOfType ((R ++ B k).map x) κ ↔ IsLoopOfType ((R ++ A k).map x) κ))
    (h : IsEdgeList T ((List.range n).flatMap A)) :
    IsEdgeList T ((List.range n).flatMap B) ∧
      (IsLoopOfType (((List.range n).flatMap B).map x) κ ↔
        IsLoopOfType (((List.range n).flatMap A).map x) κ) := by
  let S : ℕ → List α := fun k => (List.range k).flatMap B ++ (List.range' k (n - k)).flatMap A
  have hlen : ∀ {f : ℕ → List α}, (∀ k, f k ≠ []) → ∀ I : List ℕ,
      I.length ≤ (I.flatMap f).length := fun {f} hf I => by
    induction I with
    | nil => simp
    | cons i I ih =>
      have := List.length_pos_iff.2 (hf i)
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  suffices key : ∀ k ≤ n, IsEdgeList T (S k) ∧
      (IsLoopOfType ((S k).map x) κ ↔ IsLoopOfType ((S 0).map x) κ) by
    simpa [S, List.range_eq_range'] using key n le_rfl
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨by simpa [S, List.range_eq_range'] using h, Iff.rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨hS, hiff⟩ := ih (by omega)
    set P := (List.range k).flatMap B
    set R₀ := (List.range' (k + 1) (n - (k + 1))).flatMap A
    have e₁ : S k ~r (R₀ ++ P) ++ A k := by
      have : S k = P ++ A k ++ R₀ := by
        simp only [S, P, R₀]
        rw [show n - k = n - (k + 1) + 1 by omega, List.range'_succ, List.flatMap_cons,
          List.append_assoc]
      rw [this, List.append_assoc R₀]
      exact List.isRotated_append
    have e₂ : S (k + 1) ~r (R₀ ++ P) ++ B k := by
      simp only [S, P, R₀, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [List.append_assoc _ ((List.range k).flatMap B)]
      exact List.isRotated_append
    have hR := hstep k (by omega) (R₀ ++ P) ?_ ?_ ?_ ?_ (hS.rotate e₁)
    · exact ⟨hR.1.rotate e₂.symm,
        ⟨fun hl => hiff.1 (((hR.2.1 (hl.rotate (e₂.map x)))).rotate (e₁.map x).symm),
          fun hl => (hR.2.2 ((hiff.2 hl).rotate (e₁.map x))).rotate (e₂.map x).symm⟩⟩
    · have h₁ := hlen hA (List.range' (k + 1) (n - (k + 1)))
      have h₂ := hlen hB (List.range k)
      simp only [List.length_range', List.length_range] at h₁ h₂
      simp only [List.length_append, P, R₀]
      omega
    · intro z hz
      simp only [List.mem_append, P, R₀, List.mem_flatMap, List.mem_range, List.mem_range'_1] at hz
      rcases hz with ⟨i, hi, hzi⟩ | ⟨i, hi, hzi⟩
      · exact ⟨i, by omega, by omega, .inl hzi⟩
      · exact ⟨i, by omega, by omega, .inr hzi⟩
    · rcases (show k + 1 < n ∨ k + 1 = n by omega) with h' | h'
      · left
        simp only [R₀, show n - (k + 1) = n - (k + 2) + 1 by omega, List.range'_succ,
          List.flatMap_cons, Nat.mod_eq_of_lt h', List.append_assoc,
          List.head?_append_of_ne_nil _ (hA (k + 1))]
      · right
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [R₀, P, h', Nat.sub_self, List.range'_zero, List.flatMap_nil, List.nil_append,
          Nat.mod_self, List.range_succ_eq_map, List.flatMap_cons,
          List.head?_append_of_ne_nil _ (hB 0)]
    · rcases Nat.eq_zero_or_pos k with rfl | h'
      · left
        simp only [R₀, P, List.range_zero, List.flatMap_nil, List.append_nil]
        rw [show n - (0 + 1) = n - 2 + 1 by omega, List.range'_concat, List.flatMap_append,
          List.flatMap_singleton, List.getLast?_append_of_ne_nil _ (hA _),
          Nat.mod_eq_of_lt (by omega : 0 + n - 1 < n)]
        congr 2
        omega
      · right
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [P, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (hB j),
          show j + 1 + n - 1 = j + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The triangles on the edges from `v k` through `c k` to the next `v`, with apex `m k`, and the
fans from each `v k` between the neighbouring `m`'s move the polygon through the `v`'s and `c`'s
to the one through the fans' rims. -/
theorem isLoopOfType_bands (hx : IsEmbedded T x) {n : ℕ} (hn : 3 ≤ n) (v c m : ℕ → α)
    (q : ℕ → List α) (hnodup : ∀ k < n, (v k :: c k :: m k :: q k).Nodup)
    (hsep : ∀ i < n, ∀ j < n, i ≠ j → ∀ z ∈ v i :: c i :: m i :: q i,
      z ∉ v j :: c j :: m j :: q j)
    (hleft : ∀ k < n, ({v k, c k, m k} : Finset α) ∈ T)
    (hright : ∀ k < n, ({c k, m k, v ((k + 1) % n)} : Finset α) ∈ T)
    (hfan : ∀ k < n, List.IsChain (fun a b => ({v k, a, b} : Finset α) ∈ T)
      (m ((k + n - 1) % n) :: q k ++ [m k]))
    (h : IsEdgeList T ((List.range n).flatMap fun k => [v k, c k])) :
    IsEdgeList T ((List.range n).flatMap fun k => q k ++ [m k]) ∧
      (IsLoopOfType (((List.range n).flatMap fun k => q k ++ [m k]).map x) κ ↔
        IsLoopOfType (((List.range n).flatMap fun k => [v k, c k]).map x) κ) := by
  -- first each `c k` makes room for `m k`
  refine (fun ⟨h', hiff⟩ => ?_) (isLoopOfType_blocks (x := x) (κ := κ) (fun k => [v k, c k])
    (fun k => [v k, m k]) (by omega) (by simp) (by simp) ?_ h)
  rotate_left
  · -- then each `v k` is replaced by the rim of its fan
    refine (fun ⟨h'', hiff'⟩ => ?_) (isLoopOfType_blocks (x := x) (κ := κ) (fun k => [v k, m k])
      (fun k => q k ++ [m k]) (by omega) (by simp) (by simp) ?_ h')
    rotate_left
    · exact ⟨h'', hiff'.trans hiff⟩
    intro k hk R hlen hR _ hlast hRA
    have hlast' : R.getLast? = some (m ((k + n - 1) % n)) :=
      hlast.elim (fun e => e.trans (by simp)) fun e => e.trans (by simp)
    obtain ⟨R', rfl⟩ : ∃ R', R = R' ++ [m ((k + n - 1) % n)] :=
      List.getLast?_eq_some_iff.1 hlast'
    set a := m ((k + n - 1) % n)
    have hfresh : ∀ z ∈ q k, z ∉ m k :: R' ++ [a, v k] := by
      have hnd := hnodup k hk
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      obtain ⟨⟨-, -, hv⟩, -, hm', -⟩ := hnd
      intro z hz hzR
      have hz' : z = m k ∨ z ∈ R' ++ [a] ∨ z = v k := by
        simpa [List.mem_cons, List.mem_append, or_assoc] using hzR
      rcases hz' with rfl | hzR' | rfl
      · exact hm' hz
      · obtain ⟨i, hi, hik, hzi⟩ := hR z hzR'
        refine hsep k hk i hi (Ne.symm hik) z (by simp [hz]) ?_
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hzi ⊢
        tauto
      · exact hv hz
    have e₁ : R' ++ [a] ++ [v k, m k] ~r m k :: R' ++ [a, v k] := by
      simpa using List.isRotated_append (l := R' ++ [a, v k]) (l' := [m k])
    have hA := hRA.rotate e₁
    have e₂ : R' ++ [a] ++ (q k ++ [m k]) ~r m k :: R' ++ a :: q k := by
      simpa using List.isRotated_append (l := R' ++ a :: q k) (l' := [m k])
    obtain ⟨hB, hB'⟩ := isLoopOfType_fan_iff (κ := κ) hx (w := q k) hA (by
      rw [show m k :: R' ++ a :: v k :: q k = (m k :: R' ++ [a, v k]) ++ q k by simp]
      refine List.nodup_append'.2 ⟨hA.nodup, ?_, fun z hz hz' => hfresh z hz' hz⟩
      exact (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 (hnodup k hk)).2).2).2)
      (by simp at hlen; omega) (hfan k hk)
    exact ⟨hB.rotate e₂.symm,
      ⟨fun hl => (hB'.1 (hl.rotate (e₂.map x))).rotate (e₁.map x).symm,
        fun hl => (hB'.2 (hl.rotate (e₁.map x))).rotate (e₂.map x).symm⟩⟩
  intro k hk R _ hR hhead _ hRA
  have hhead' : R.head? = some (v ((k + 1) % n)) :=
    hhead.elim (fun e => e.trans (by simp)) fun e => e.trans (by simp)
  obtain ⟨l, rfl⟩ : ∃ l, R = v ((k + 1) % n) :: l := List.head?_eq_some_iff.1 hhead'
  set b := v ((k + 1) % n)
  have e₁ : b :: l ++ [v k, c k] ~r c k :: (b :: l) ++ [v k] := by
    simpa using List.isRotated_append (l := b :: l ++ [v k]) (l' := [c k])
  have hm : m k ∉ c k :: (b :: l) ++ [v k] := by
    have hnd := hnodup k hk
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨-, hvm, -⟩, ⟨hcm, -⟩, -⟩ := hnd
    intro hz
    rcases List.mem_append.1 hz with hz | hz
    · rcases List.mem_cons.1 hz with hz | hz
      · exact hcm hz.symm
      · obtain ⟨i, hi, hik, hzi⟩ := hR _ hz
        refine hsep k hk i hi (Ne.symm hik) (m k) (by simp) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hzi ⊢
        tauto
    · exact hvm (List.mem_singleton.1 hz).symm
  have hA := hRA.rotate e₁
  have hI := hA.snoc hx hm (hleft k hk)
  have e₂ : c k :: (b :: l) ++ [v k, m k] ~r b :: (l ++ [v k]) ++ [m k, c k] := by
    simpa using List.isRotated_append (l := [c k]) (l' := b :: l ++ [v k, m k])
  have hJ := hI.rotate e₂
  obtain ⟨hB, hB'⟩ := isLoopOfType_fan_iff (κ := κ) hx (w := []) hJ hJ.nodup (by simp)
    (List.isChain_pair.2 (hright k hk))
  have e₃ : b :: l ++ [v k, m k] = b :: (l ++ [v k]) ++ [m k] := by simp
  have hS := isLoopOfType_snoc_iff (κ := κ) hx hA hI (hleft k hk)
  exact ⟨e₃ ▸ hB, e₃ ▸
    ⟨fun hl => (hS.1 ((hB'.1 hl).rotate (e₂.map x).symm)).rotate (e₁.map x).symm,
      fun hl => hB'.2 ((hS.2 (hl.rotate (e₁.map x))).rotate (e₂.map x))⟩⟩

end Canon.PLDisc
