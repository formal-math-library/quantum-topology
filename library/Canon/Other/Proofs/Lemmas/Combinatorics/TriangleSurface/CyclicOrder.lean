import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.GraphEnds

/-!
# A connected graph with two edges at every vertex is a cycle

The longest path in such a graph closes up, and it takes in every edge.
-/

open Finset

namespace Canon.TriangleSurface

variable {α : Type*} [DecidableEq α] {Z : Finset (Finset α)}

/-- The vertices of a connected graph with two edges at every vertex can be put in a cyclic order
in which its edges are the pairs of neighbours. -/
theorem exists_cyclic_order (hne : Z.Nonempty) (h2 : ∀ e ∈ Z, e.card = 2)
    (hdeg : ∀ v ∈ vertices Z, (Z.filter (v ∈ ·)).card = 2)
    (hconn : ∀ v ∈ vertices Z, ∀ w ∈ vertices Z, Relation.ReflTransGen (EdgeLinked Z) v w) :
    ∃ n, 3 ≤ n ∧ ∃ _ : NeZero n, ∃ c : Fin n → α, Function.Injective c ∧
      (∀ e, e ∈ Z ↔ ∃ i, e = {c i, c (i + 1)}) ∧ ∀ v, v ∈ vertices Z ↔ ∃ i, c i = v := by
  have hadj : ∀ {a b}, ({a, b} : Finset α) ∈ Z → a ≠ b ∧ a ∈ vertices Z ∧ b ∈ vertices Z :=
    fun {a b} h ↦ ⟨fun hab ↦ by simpa [hab] using h2 _ h, mem_vertices.2 ⟨_, h, by simp⟩,
      mem_vertices.2 ⟨_, h, by simp⟩⟩
  -- at a vertex with two given neighbours there is no third
  have htwo : ∀ {v a b}, ({v, a} : Finset α) ∈ Z → ({v, b} : Finset α) ∈ Z → a ≠ b →
      ∀ x, ({v, x} : Finset α) ∈ Z → x = a ∨ x = b := by
    intro v a b ha hb hab x hx
    have hne' : ({v, a} : Finset α) ≠ {v, b} := fun h ↦ hab <| by
      have hmem : a ∈ ({v, b} : Finset α) := by rw [← h]; simp
      simpa [(hadj ha).1.symm] using hmem
    have hset : Z.filter (v ∈ ·) = {{v, a}, {v, b}} :=
      (eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hb])
        (by rw [card_pair hne', hdeg v (hadj ha).2.1])).symm
    have hmem : ({v, x} : Finset α) ∈ Z.filter (v ∈ ·) := by simp [hx]
    rw [hset, mem_insert, mem_singleton] at hmem
    have hxv : x ∈ ({v, x} : Finset α) := by simp
    rcases hmem with h | h <;> rw [h] at hxv <;> simp [(hadj hx).1.symm] at hxv
    · exact Or.inl hxv
    · exact Or.inr hxv
  -- every vertex has a neighbour other than a given one
  have hother : ∀ {v}, v ∈ vertices Z → ∀ a, ∃ b, b ≠ a ∧ ({v, b} : Finset α) ∈ Z := by
    intro v hv a
    obtain ⟨e, e', hee, heq⟩ := card_eq_two.1 (hdeg v hv)
    obtain ⟨he, hve⟩ := mem_filter.1 (heq.ge (by simp : e ∈ ({e, e'} : Finset _)))
    obtain ⟨he', hve'⟩ := mem_filter.1 (heq.ge (by simp : e' ∈ ({e, e'} : Finset _)))
    obtain ⟨b, hb⟩ := card_eq_one.1 (show (e.erase v).card = 1 by
      rw [card_erase_of_mem hve, h2 e he])
    obtain ⟨b', hb'⟩ := card_eq_one.1 (show (e'.erase v).card = 1 by
      rw [card_erase_of_mem hve', h2 e' he'])
    have hb₀ : e = {v, b} := by rw [← insert_erase hve, hb]
    have hb₀' : e' = {v, b'} := by rw [← insert_erase hve', hb']
    rcases eq_or_ne b a with rfl | h
    · exact ⟨b', fun h ↦ hee (by rw [hb₀, hb₀', h]), hb₀' ▸ he'⟩
    · exact ⟨b, h, hb₀ ▸ he⟩
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨v₀, hv₀⟩ := card_pos.1 (by rw [h2 e₀ he₀]; exact two_pos : 0 < e₀.card)
  have hv₀ : v₀ ∈ vertices Z := mem_vertices.2 ⟨e₀, he₀, hv₀⟩
  -- a longest path
  let P : ℕ → Prop := fun m ↦ ∃ p : ℕ → α, (∀ i < m, ∀ j < m, p i = p j → i = j) ∧
    (∀ i < m, p i ∈ vertices Z) ∧ ∀ i, i + 1 < m → ({p i, p (i + 1)} : Finset α) ∈ Z
  have hbound : ∀ m, P m → m ≤ (vertices Z).card := fun m ⟨p, hinj, hmem, _⟩ ↦ by
    rw [← card_range m, ← card_image_of_injOn (f := p) (s := range m) fun i hi j hj h ↦
      hinj i (mem_range.1 hi) j (mem_range.1 hj) h]
    exact card_le_card fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact hmem i (mem_range.1 hi)
  obtain ⟨a, -, ha⟩ := hother hv₀ v₀
  obtain ⟨b, hba, hb⟩ := hother hv₀ a
  have hP3 : P 3 := by
    have hav := (hadj ha).1
    have hbv := (hadj hb).1
    refine ⟨fun i ↦ if i = 0 then a else if i = 1 then v₀ else b, fun i hi j hj h ↦ ?_,
      fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · interval_cases i <;> interval_cases j <;>
        simp_all [hav.symm, hbv.symm, hba.symm]
    · interval_cases i <;> simp [hv₀, (hadj ha).2.2, (hadj hb).2.2]
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simpa [Finset.pair_comm] using ha
      · simpa using hb
  classical
  set N := Nat.findGreatest P (vertices Z).card
  have hN3 : 3 ≤ N := Nat.le_findGreatest (hbound 3 hP3) hP3
  obtain ⟨p, hinj, hmem, hedge⟩ : P N := Nat.findGreatest_spec (hbound 3 hP3) hP3
  have hmax : ∀ m, P m → m ≤ N := fun m hm ↦ Nat.le_findGreatest (hbound m hm) hm
  have hback : ∀ i, 1 ≤ i → i < N → ({p i, p (i - 1)} : Finset α) ∈ Z := fun i h1 hi ↦ by
    have := hedge (i - 1) (by omega)
    rwa [Nat.sub_add_cancel h1, Finset.pair_comm] at this
  -- the end is joined to the start
  have hclose : ({p (N - 1), p 0} : Finset α) ∈ Z := by
    obtain ⟨c, hca, hc⟩ := hother (hmem (N - 1) (by omega)) (p (N - 2))
    obtain ⟨i, hi, rfl⟩ : ∃ i < N, p i = c := by
      by_contra! hnot
      refine absurd (hmax (N + 1) ⟨fun i ↦ if i < N then p i else c, fun i hi j hj h ↦ ?_,
        fun i hi ↦ ?_, fun i hi ↦ ?_⟩) (by omega)
      · dsimp only at h
        split_ifs at h with h1 h2 h2
        · exact hinj i h1 j h2 h
        · exact absurd h (hnot i h1)
        · exact absurd h.symm (hnot j h2)
        · omega
      · dsimp only
        split_ifs with h1
        · exact hmem i h1
        · exact (hadj hc).2.2
      · dsimp only
        split_ifs with h1 h2 h2
        · exact hedge i h2
        · rwa [show i = N - 1 by omega]
        · omega
        · omega
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hc
    have hiN : i ≠ N - 1 := fun h ↦ (hadj hc).1 (congrArg p h).symm
    rcases htwo (hback i hi0 hi) (hedge i (by omega))
      (fun h ↦ by have := hinj _ (by omega) _ (by omega) h; omega) (p (N - 1))
      (by rwa [Finset.pair_comm]) with h | h
    · have := hinj _ (by omega) _ (by omega) h
      omega
    · have := hinj _ (by omega) _ (by omega) h
      exact absurd (congrArg p (by omega : i = N - 2)) hca
  have : NeZero N := ⟨by omega⟩
  let c : Fin N → α := fun i ↦ p i
  have hcinj : Function.Injective c := fun i j h ↦ Fin.ext (hinj _ i.2 _ j.2 h)
  have hnext : ∀ i : Fin N, ({c i, c (i + 1)} : Finset α) ∈ Z := by
    intro i
    have h1 : ((i + 1 : Fin N) : ℕ) = (i.1 + 1) % N := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < N by omega)]
    by_cases h : i.1 + 1 < N
    · simpa [c, h1, Nat.mod_eq_of_lt h] using hedge i h
    · have hiN : i.1 = N - 1 := by omega
      simpa [c, h1, hiN, Nat.sub_add_cancel (show 1 ≤ N by omega)] using hclose
  have htwo' : ∀ i x, ({c i, x} : Finset α) ∈ Z → x = c (i - 1) ∨ x = c (i + 1) := by
    intro i x hx
    refine htwo (by simpa [Finset.pair_comm] using hnext (i - 1)) (hnext i) (fun h ↦ ?_) x hx
    have h2 : (i - 1 : Fin N) + 1 + 1 = i - 1 := by rw [sub_add_cancel, ← hcinj h]
    rw [add_assoc, add_eq_left] at h2
    have h3 := congrArg Fin.val h2
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < N by omega),
      Nat.mod_eq_of_lt (show 1 + 1 < N by omega)] at h3
    simp at h3
  have hall : ∀ v ∈ vertices Z, ∃ i, c i = v := by
    intro v hv
    have h := hconn (c 0) (hmem 0 (by omega)) v hv
    clear hv
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail u w _ huw ih =>
      obtain ⟨i, rfl⟩ := ih
      obtain ⟨e, he, hue, hwe⟩ := huw
      rcases eq_or_ne (c i) w with h | h
      · exact ⟨i, h⟩
      obtain rfl : e = {c i, w} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, hue, hwe])
        (by rw [h2 e he, card_pair h])).symm
      rcases htwo' i w he with rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  refine ⟨N, hN3, this, c, hcinj, fun e ↦ ⟨fun he ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ hnext i⟩,
    fun v ↦ ⟨hall v, fun ⟨i, hi⟩ ↦ hi ▸ hmem i i.2⟩⟩
  obtain ⟨x, y, -, rfl⟩ := card_eq_two.1 (h2 e he)
  obtain ⟨i, rfl⟩ := hall x (hadj he).2.1
  rcases htwo' i y he with rfl | rfl
  · exact ⟨i - 1, by rw [sub_add_cancel, Finset.pair_comm]⟩
  · exact ⟨i, rfl⟩

end Canon.TriangleSurface
