/-
Merging two neighbouring sides whose partners are neighbours.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Rotate

/-!
# Merging sides

When the first two sides are paired with two neighbouring sides in the opposite order, the vertex
between them lies on no other side, and each of the two couples of sides becomes one side.

## Main results

* `LowDimensionalTopology.Tower.PairedDisc.exists_merge`.
-/

open Set Metric Relation

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Half the old parameters: the first two sides and the sides from `p` are run at double speed. -/
def mergeSpeed (p v : ℝ) : ℝ :=
  v + min (max v 0) 1 + min (max (v - (p - 1)) 0) 1

/-- The speed change increases. -/
theorem strictMono_mergeSpeed (p : ℝ) : StrictMono (mergeSpeed p) := fun a b h => by
  have h1 : min (max a 0) 1 ≤ min (max b 0) 1 := min_le_min_right _ (max_le_max_right _ h.le)
  have h2 : min (max (a - (p - 1)) 0) 1 ≤ min (max (b - (p - 1)) 0) 1 :=
    min_le_min_right _ (max_le_max_right _ (sub_le_sub_right h.le _))
  unfold mergeSpeed
  linarith

/-- The speed change is continuous. -/
@[fun_prop]
theorem continuous_mergeSpeed (p : ℝ) : Continuous (mergeSpeed p) := by
  unfold mergeSpeed; fun_prop

/-- The speed change has nine pieces. -/
theorem hasPiecesOn_mergeSpeed (p : ℝ) (X : Set ℝ) : HasPiecesOn (3 * 3) (mergeSpeed p) X := by
  let C : ℝ → ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ
  let f : Fin 3 → ℝ →ᵃ[ℝ] ℝ := ![C 0, AffineMap.id ℝ ℝ, C 1]
  let g : Fin 3 → ℝ →ᵃ[ℝ] ℝ := ![C 0, AffineMap.id ℝ ℝ - C (p - 1), C 1]
  refine ⟨fun q => AffineMap.id ℝ ℝ + f (finProdFinEquiv.symm q).1 +
    g (finProdFinEquiv.symm q).2, fun v _ => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, min (max v 0) 1 = f i v := by
    rcases le_total v 0 with a | a
    · exact ⟨0, by simp [f, C, a]⟩
    · rcases le_total v 1 with b | b
      · exact ⟨1, by simp [f, a, b]⟩
      · exact ⟨2, by simp [f, C, a, b]⟩
  obtain ⟨j, hj⟩ : ∃ j, min (max (v - (p - 1)) 0) 1 = g j v := by
    rcases le_total (v - (p - 1)) 0 with a | a
    · exact ⟨0, by simp [g, C, max_eq_right a]⟩
    · rcases le_total (v - (p - 1)) 1 with b | b
      · exact ⟨1, by simp [g, C, max_eq_left a, min_eq_left b]⟩
      · exact ⟨2, by simp [g, C, max_eq_left a, min_eq_right b]⟩
  exact ⟨finProdFinEquiv (i, j), by simp [mergeSpeed, hi, hj]⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set W} {n K : ℕ}

/-- **Merging.**  If the first two sides are paired with two neighbouring sides in the opposite
order, two couples of sides become one each. -/
theorem PairedDisc.exists_merge (D : PairedDisc T (n + 2) K) {p : ℕ} (hp : 2 ≤ p)
    (h1 : (D.pair 1 : ℕ) = p) (h0 : (D.pair 0 : ℕ) = p + 1) :
    Nonempty (PairedDisc T n (stepBound * K)) := by
  have hpn : p ≤ n := by have := (D.pair 0).isLt; omega
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpn' : (p : ℝ) ≤ n := by exact_mod_cast hpn
  have hn : (0 : ℝ) < n := by linarith
  set N : ℝ := ((n + 2 : ℕ) : ℝ) with hN
  have hNn : N = n + 2 := by rw [hN]; push_cast; ring
  have hN0 : 0 < N := by linarith
  set σ : ℝ → ℝ := mergeSpeed p with hσd
  have hσ : ∀ v : ℝ, (0 ≤ v → v ≤ 1 → σ v = 2 * v) ∧
      (1 ≤ v → v ≤ (p : ℝ) - 1 → σ v = v + 1) ∧
      ((p : ℝ) - 1 ≤ v → v ≤ p → σ v = 2 * v + 2 - p) ∧ ((p : ℝ) ≤ v → σ v = v + 2) := fun v => by
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a => ?_⟩ <;>
      simp only [hσd, mergeSpeed]
    · rw [max_eq_left a, min_eq_left b, max_eq_right (by linarith), min_eq_left zero_le_one]; ring
    · rw [max_eq_left (by linarith), min_eq_right a, max_eq_right (by linarith),
        min_eq_left zero_le_one]; ring
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_right (by linarith)]; ring
  have σ0 : σ 0 = 0 := by rw [(hσ 0).1 le_rfl zero_le_one, mul_zero]
  have σn : σ n = N := by rw [(hσ n).2.2.2 hpn', hNn]
  have hmono : StrictMono σ := strictMono_mergeSpeed _
  obtain ⟨R, R', hR, hR', hR'R, hRR', hRn, hR'n, hRK, hR'K, hRθ⟩ :=
    exists_boundary_speed (K := 1 * (3 * 3) * 1) (σ := fun u => σ (u * n) / N) (c := 0)
      ⟨le_rfl, zero_le_one⟩ (by simp only [hσd]; fun_prop)
      (fun u _ v _ h => div_lt_div_of_pos_right (hmono (mul_lt_mul_of_pos_right h hn)) hN0)
      (by simp [σ0]) (by simp [σn, hN0.ne']) (by
        let A : ℝ →ᵃ[ℝ] ℝ := (n : ℝ) • AffineMap.id ℝ ℝ
        let B : ℝ →ᵃ[ℝ] ℝ := N⁻¹ • AffineMap.id ℝ ℝ
        refine (((hasPiecesOn_affine B univ).comp (hasPiecesOn_mergeSpeed (p : ℝ) univ)
          (mapsTo_univ _ _)).comp (hasPiecesOn_affine A (Icc (0 : ℝ) 1))
            (mapsTo_univ _ _)).congr fun u _ => ?_
        show N⁻¹ * σ ((n : ℝ) * u) = σ (u * n) / N
        rw [inv_mul_eq_div, mul_comm (n : ℝ)])
  have hball : ∀ {f : ℝ × ℝ → ℝ × ℝ}, (∀ y, ‖f y‖ = ‖y‖) →
      MapsTo f (closedBall 0 1) (closedBall 0 1) := fun hf y hy => by simpa [hf] using hy
  have hflip : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (1 - s) ∈ Icc (0 : ℝ) 1 := fun hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  -- the sides of the new disc
  have hside : ∀ (i : Fin n) (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) (j : Fin (n + 2)) (t : ℝ),
      σ ((i : ℝ) + s) = (j : ℝ) + t → R (side n i s) = side (n + 2) j t := fun i s hs j t e => by
    rw [side, hRθ _ (sideArg_mem i hs), add_zero, div_mul_cancel₀ _ hn.ne', e, side]
  let f : ℕ → ℕ := fun i => if i < p - 1 then i + 1 else i + 2
  let up : Fin n → Fin (n + 2) := fun i => ⟨f i, by simp only [f]; split_ifs <;> omega⟩
  have hup : ∀ i : Fin n, (i : ℕ) ≠ 0 → (i : ℕ) ≠ p - 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      R (side n i s) = side (n + 2) (up i) s := fun i hi hi' s hs => by
    refine hside i s hs _ _ ?_
    have one : (1 : ℝ) ≤ i := by exact_mod_cast Nat.pos_of_ne_zero hi
    show _ = ((f i : ℕ) : ℝ) + s
    simp only [f]
    split_ifs with h
    · have : (i : ℝ) + 2 ≤ p := by exact_mod_cast (show (i : ℕ) + 2 ≤ p by omega)
      rw [(hσ _).2.1 (by linarith [hs.1]) (by linarith [hs.2])]; push_cast; ring
    · have : (p : ℝ) ≤ i := by exact_mod_cast (show p ≤ i by omega)
      rw [(hσ _).2.2.2 (by linarith [hs.1])]; push_cast; ring
  let z₀ : Fin n := ⟨0, by omega⟩
  let z₁ : Fin n := ⟨p - 1, by omega⟩
  have q0 : ∀ t ∈ Icc (0 : ℝ) 1, R (side n z₀ (t / 2)) = side (n + 2) 0 t ∧
      R (side n z₀ ((1 + t) / 2)) = side (n + 2) 1 t ∧
      R (side n z₁ (t / 2)) = side (n + 2) (D.pair 1) t ∧
      R (side n z₁ ((1 + t) / 2)) = side (n + 2) (D.pair 0) t := fun t ht => by
    have hc : ((z₁ : ℕ) : ℝ) = (p : ℝ) - 1 := by
      show ((p - 1 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (by omega)]; simp
    have a : t / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have b : (1 + t) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨hside _ _ a _ _ ?_, hside _ _ b _ _ ?_, hside _ _ a _ _ ?_, hside _ _ b _ _ ?_⟩
    · simp only [z₀, Nat.cast_zero, zero_add, (hσ _).1 a.1 a.2, Fin.val_zero]; ring
    · simp only [z₀, Nat.cast_zero, zero_add, (hσ _).1 b.1 b.2, Fin.val_one, Nat.cast_one]; ring
    · rw [hc, (hσ _).2.2.1 (by linarith [a.1]) (by linarith [a.2]), h1]; ring
    · rw [hc, (hσ _).2.2.1 (by linarith [b.1]) (by linarith [b.2]), h0]; push_cast; ring
  have hold : ∀ i : Fin n, (i : ℕ) ≠ 0 → (i : ℕ) ≠ p - 1 →
      (D.pair (up i) : ℕ) ≠ 0 ∧ (D.pair (up i) : ℕ) ≠ 1 ∧ (D.pair (up i) : ℕ) ≠ p ∧
        (D.pair (up i) : ℕ) ≠ p + 1 := fun i hi hi' => by
    have key : ∀ j : Fin (n + 2), (D.pair (up i) : ℕ) = j → (f i : ℕ) = D.pair j := fun j e => by
      rw [← Fin.ext e, D.pair_pair]
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have := key 0 (by rw [e]; simp); simp only [f] at this; split_ifs at this <;> omega
    · have := key 1 (by rw [e, Fin.val_one]); simp only [f] at this; split_ifs at this <;> omega
    · have := key (D.pair 1) (by rw [e, h1]); rw [D.pair_pair, Fin.val_one] at this
      simp only [f] at this; split_ifs at this <;> omega
    · have := key (D.pair 0) (by rw [e, h0]); rw [D.pair_pair, Fin.val_zero] at this
      simp only [f] at this; split_ifs at this
  let down : Fin (n + 2) → ℕ := fun j => if (j : ℕ) < p then (j : ℕ) - 1 else (j : ℕ) - 2
  let pair' : Fin n → Fin n := fun i => if i = z₀ then z₁ else if i = z₁ then z₀ else
    ⟨down (D.pair (up i)), by
      have := (D.pair (up i)).isLt; simp only [down]; split_ifs <;> omega⟩
  have hother : ∀ i : Fin n, (i : ℕ) ≠ 0 → (i : ℕ) ≠ p - 1 →
      up (pair' i) = D.pair (up i) ∧ (pair' i : ℕ) ≠ 0 ∧ (pair' i : ℕ) ≠ p - 1 := fun i hi hi' => by
    have hz : pair' i = ⟨down (D.pair (up i)), by
        have := (D.pair (up i)).isLt; simp only [down]; split_ifs <;> omega⟩ := by
      simp only [pair']
      rw [if_neg (fun e => hi (congrArg Fin.val e)), if_neg (fun e => hi' (congrArg Fin.val e))]
    obtain ⟨a, b, c, d⟩ := hold i hi hi'
    rw [hz]
    refine ⟨Fin.ext (show f (down (D.pair (up i))) = _ from ?_), ?_, ?_⟩ <;>
      simp only [f, down] <;> split_ifs <;> omega
  have hz : pair' z₀ = z₁ ∧ pair' z₁ = z₀ := by
    have ne : z₁ ≠ z₀ := fun e => by have := congrArg Fin.val e; simp [z₀, z₁] at this; omega
    simp [pair', ne]
  have hcases : ∀ i : Fin n, i = z₀ ∨ i = z₁ ∨ ((i : ℕ) ≠ 0 ∧ (i : ℕ) ≠ p - 1) := fun i => by
    rcases eq_or_ne (i : ℕ) 0 with a | a
    · exact .inl (Fin.ext a)
    rcases eq_or_ne (i : ℕ) (p - 1) with b | b
    exacts [.inr (.inl (Fin.ext b)), .inr (.inr ⟨a, b⟩)]
  have hinv : Function.Involutive pair' := fun i => by
    rcases hcases i with rfl | rfl | ⟨a, b⟩
    · rw [hz.1, hz.2]
    · rw [hz.2, hz.1]
    · obtain ⟨e, a', b'⟩ := hother i a b
      obtain ⟨e', -, -⟩ := hother _ a' b'
      rw [e, D.pair_pair] at e'
      have := congrArg Fin.val e'
      simp only [up, f] at this
      exact Fin.ext (by split_ifs at this <;> omega)
  have hne : ∀ i, pair' i ≠ i := fun i => by
    have ne : (p - 1 : ℕ) ≠ 0 := by omega
    rcases hcases i with rfl | rfl | ⟨a, b⟩
    · rw [hz.1]; exact fun e => ne (congrArg Fin.val e)
    · rw [hz.2]; exact fun e => ne (congrArg Fin.val e).symm
    · exact fun e => D.pair_ne (up i) (by rw [← (hother i a b).1, e])
  have hmain : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      D.map (R (side n i s)) = D.map (R (side n (pair' i) (1 - s))) := by
    have first : ∀ s ∈ Icc (0 : ℝ) 1,
        D.map (R (side n z₀ s)) = D.map (R (side n z₁ (1 - s))) := fun s hs => by
      rcases le_total s (1 / 2) with h | h
      · have ht : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
        rw [show s = 2 * s / 2 by ring, (q0 _ ht).1,
          show 1 - 2 * s / 2 = (1 + (1 - 2 * s)) / 2 by ring, (q0 _ (hflip ht)).2.2.2,
          D.map_side 0 _ ht]
      · have ht : 2 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
        rw [show s = (1 + (2 * s - 1)) / 2 by ring, (q0 _ ht).2.1,
          show 1 - (1 + (2 * s - 1)) / 2 = (1 - (2 * s - 1)) / 2 by ring, (q0 _ (hflip ht)).2.2.1,
          D.map_side 1 _ ht]
    intro i s hs
    rcases hcases i with rfl | rfl | ⟨a, b⟩
    · rw [hz.1]; exact first s hs
    · rw [hz.2, first _ (hflip hs), sub_sub_cancel]
    · obtain ⟨e, a', b'⟩ := hother i a b
      rw [hup i a b s hs, hup _ a' b' _ (hflip hs), e]
      exact D.map_side _ s hs
  refine D.push R' R pair' hinv hne hR'.continuousOn (hball hR'n) (hball hRn) (fun y _ => hR'R y)
    (fun z _ => by rw [hRR']) ((hR'K.mono_set (subset_univ _)).mono
      (coneBound_le_stepBound (by norm_num))) ((hRK.mono_set (subset_univ _)).mono
        (coneBound_le_stepBound (by norm_num))) hmain fun i s hs => ?_
  have first : ∀ (i : Fin (n + 2)), i = 0 ∨ i = 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      EqvGen (PairRel pair') (R' (side (n + 2) i s)) (R' (side (n + 2) (D.pair i) (1 - s))) := by
    intro i hi s hs
    rcases hi with rfl | rfl
    · rw [← (q0 s hs).1, ← (q0 _ (hflip hs)).2.2.2, hR'R, hR'R]
      exact .rel _ _ ⟨z₀, s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl, by
        rw [hz.1]; ring_nf⟩
    · rw [← (q0 s hs).2.1, ← (q0 _ (hflip hs)).2.2.1, hR'R, hR'R]
      exact .rel _ _ ⟨z₀, (1 + s) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl, by
        rw [hz.1]; ring_nf⟩
  by_cases hA : i = 0 ∨ i = 1
  · exact first i hA s hs
  by_cases hB : D.pair i = 0 ∨ D.pair i = 1
  · have := first _ hB _ (hflip hs)
    rw [D.pair_pair, sub_sub_cancel] at this
    exact this.symm _ _
  have hi0 : (i : ℕ) ≠ 0 := fun e => hA (.inl (Fin.ext (by simpa using e)))
  have hi1 : (i : ℕ) ≠ 1 := fun e => hA (.inr (Fin.ext (by rw [e, Fin.val_one])))
  have hip : (i : ℕ) ≠ p := fun e => hB (.inr (by
    rw [show i = D.pair 1 from Fin.ext (by rw [e, h1]), D.pair_pair]))
  have hip' : (i : ℕ) ≠ p + 1 := fun e => hB (.inl (by
    rw [show i = D.pair 0 from Fin.ext (by rw [e, h0]), D.pair_pair]))
  obtain ⟨j, hj, a, b⟩ : ∃ j : Fin n, up j = i ∧ (j : ℕ) ≠ 0 ∧ (j : ℕ) ≠ p - 1 := by
    refine ⟨⟨down i, by have := i.isLt; simp only [down]; split_ifs <;> omega⟩,
      Fin.ext (show f (down i) = _ from ?_), ?_, ?_⟩ <;> simp only [f, down] <;> split_ifs <;> omega
  obtain ⟨e, a', b'⟩ := hother j a b
  rw [← hj, ← e, ← hup j a b s hs, ← hup _ a' b' _ (hflip hs), hR'R, hR'R]
  exact .rel _ _ ⟨j, s, hs, rfl, rfl⟩

end LowDimensionalTopology.Tower
