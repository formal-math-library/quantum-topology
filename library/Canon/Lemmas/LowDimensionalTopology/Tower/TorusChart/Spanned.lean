/-
Discs spanned by some of the triangles of a surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Fold

/-!
# Spanned discs

A disc spanned by some triangles is a map of the square onto them, with an inverse on each triangle,
whose boundary runs through some of their sides and which glues the others in opposite pairs.  Two
discs on different triangles with one pair of opposite sides give a disc on all the triangles:
each is pressed onto one half of the square.

## Main definitions and results

* `LowDimensionalTopology.Tower.SpannedDisc`, `LowDimensionalTopology.Tower.SpannedDisc.exists_join`.
-/

open Set Metric

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A half turn of the perimeter. -/
theorem neg_perimeter (u : ℝ) : -perimeter u = perimeter (u + 1 / 2) := by
  have wave : ∀ u : ℝ, perimeterWave (u + 1 / 2) = -perimeterWave u := fun u => by
    have key : ∀ v : ℝ, 0 ≤ v → v < 1 / 2 → perimeterWave (v + 1 / 2) = -perimeterWave v :=
      fun v h0 h1 => by
      rw [perimeterWave, perimeterWave, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩,
        Int.fract_eq_self.2 ⟨h0, by linarith⟩,
        abs_of_nonneg (by linarith : 0 ≤ 8 * (v + 1 / 2) - 4),
        abs_of_neg (by linarith : 8 * v - 4 < 0)]
      rcases le_total (8 * v) 1 with a | a
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left (by linarith),
          max_eq_right (by linarith)]
      · rcases le_total (8 * v) 3 with b | b
        · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
            max_eq_right (by linarith)]
          ring
        · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
            max_eq_left (by linarith)]
          ring
    have hp : ∀ (w : ℝ) (k : ℤ), perimeterWave (w + k) = perimeterWave w := fun w k => by
      simp only [perimeterWave, Int.fract_add_intCast]
    have h0 := Int.fract_nonneg u
    have h1 := Int.fract_lt_one u
    rw [show perimeterWave (u + 1 / 2) = perimeterWave (Int.fract u + 1 / 2) by
        rw [← hp (Int.fract u + 1 / 2) ⌊u⌋, add_right_comm, Int.fract_add_floor],
      show perimeterWave u = perimeterWave (Int.fract u) by
        rw [← hp (Int.fract u) ⌊u⌋, Int.fract_add_floor]]
    rcases lt_or_ge (Int.fract u) (1 / 2) with h | h
    · exact key _ h0 h
    · have h' := key (Int.fract u - 1 / 2) (by linarith) (by linarith)
      rw [sub_add_cancel] at h'
      have := hp (Int.fract u - 1 / 2) 1
      rw [Int.cast_one, show Int.fract u - 1 / 2 + 1 = Int.fract u + 1 / 2 by ring] at this
      rw [this, h', neg_neg]
  rw [perimeter, perimeter, show u + 1 / 2 - 1 / 4 = u - 1 / 4 + 1 / 2 by ring, wave, wave,
    Prod.neg_mk]

/-- A side taken along the upper side, the others along the lower half, stretched. -/
theorem exists_topMap {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    ∃ R R' : ℝ × ℝ → ℝ × ℝ, Continuous R ∧ Continuous R' ∧ (∀ y, R' (R y) = y) ∧
      (∀ y, R (R' y) = y) ∧ (∀ y, ‖R y‖ = ‖y‖) ∧ (∀ y, ‖R' y‖ = ‖y‖) ∧
      HasPiecesOn (stepBound ^ 3) R univ ∧ HasPiecesOn (stepBound ^ 3) R' univ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, R (side (n + 1) i s) = (1 - 2 * s, 1)) ∧
      ∀ j : Fin n, ∀ s ∈ Icc (0 : ℝ) 1, R (side (n + 1) (i + j.succ) s) =
        lowerStretch (perimeter (1 / 2 + ((j : ℝ) + s) / (2 * n))) := by
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; positivity
  have hn2 : ((n + 2 : ℕ) : ℝ) = N + 1 := by rw [hN]; push_cast; ring
  let σ : ℝ → ℝ := fun u => (u * N + min (u * N) 1) / (N + 1)
  have hσ : Continuous σ := by fun_prop
  have hmono : StrictMonoOn σ (Icc 0 1) := fun u _ v _ h => by
    have h1 : u * N < v * N := mul_lt_mul_of_pos_right h hN0
    have h2 : min (u * N) 1 ≤ min (v * N) 1 := min_le_min_right _ h1.le
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have hσK : HasPiecesOn (1 + 1) σ (Icc 0 1) := by
    let A : ℝ →ᵃ[ℝ] ℝ := (2 * N / (N + 1)) • AffineMap.id ℝ ℝ
    let B : ℝ →ᵃ[ℝ] ℝ := (N / (N + 1)) • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (1 / (N + 1))
    refine ((HasPiecesOn.union ((hasPiecesOn_affine A {u | u * N ≤ 1}).congr fun u hu => ?_)
      ((hasPiecesOn_affine B {u | 1 ≤ u * N}).congr fun u hu => ?_)).mono_set fun u _ =>
        le_total (u * N) 1)
    · show 2 * N / (N + 1) * u = σ u
      simp only [σ, min_eq_left (show u * N ≤ 1 from hu)]
      ring
    · show N / (N + 1) * u + 1 / (N + 1) = σ u
      simp only [σ, min_eq_right (show 1 ≤ u * N from hu)]
      ring
  obtain ⟨A, A', hA, hA', hA'A, hAA', hAn, hA'n, hAK, hA'K, hAθ⟩ := exists_foldMap hn
  obtain ⟨B, B', hB, hB', hB'B, hBB', hBn, hB'n, hBK, hB'K, hBθ⟩ :=
    exists_boundary_speed (c := 0) ⟨le_rfl, zero_le_one⟩ hσ.continuousOn hmono (by simp [σ])
      (by
        have : (1 : ℝ) ≤ N := by rw [hN]; simp
        simp [σ, min_eq_right this, (by linarith : N + 1 ≠ 0)]) hσK
  obtain ⟨Q, Q', hQ, hQ', hQ'Q, hQQ', hQn, hQ'n, hQK, hQ'K, hQθ⟩ :=
    exists_boundary_speed (c := (i : ℝ) / N)
      (by simpa [hN] using sideArg_mem i (s := 0) ⟨le_rfl, zero_le_one⟩) continuousOn_id
      (strictMono_id.strictMonoOn _) rfl rfl
      ((hasPiecesOn_affine (AffineMap.id ℝ ℝ) _).congr fun u _ => rfl)
  have hloop : ∀ v ∈ Icc 0 N,
      A (B (Q' (perimeter (((i : ℝ) + v) / N)))) = foldLoop n (v + min v 1) := by
    intro v hv
    have hu : v / N ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hv.1 hN0.le, (div_le_one hN0).2 hv.2⟩
    have hσu : σ (v / N) ∈ Icc (0 : ℝ) 1 := by
      have : min v 1 ≤ 1 := min_le_right _ _
      have : 0 ≤ min v 1 := le_min hv.1 zero_le_one
      simp only [σ, div_mul_cancel₀ _ hN0.ne']
      exact ⟨div_nonneg (by linarith [hv.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hv.2])⟩
    rw [show ((i : ℝ) + v) / N = id (v / N) + (i : ℝ) / N by simp; ring, ← hQθ _ hu, hQ'Q,
      hBθ _ hu, add_zero, hAθ _ hσu, hn2]
    simp only [σ, div_mul_cancel₀ _ hN0.ne', div_mul_cancel₀ _ (by linarith : N + 1 ≠ 0)]
  have hpieces : ∀ {f g h : ℝ × ℝ → ℝ × ℝ}, HasPiecesOn (coneBound (2 * 24)) f univ →
      HasPiecesOn (coneBound (2 * 24 * (1 + 1))) g univ →
      HasPiecesOn (coneBound (2 * 24 * 1)) h univ →
      HasPiecesOn (stepBound ^ 3) (fun y => f (g (h y))) univ ∧
        HasPiecesOn (stepBound ^ 3) (fun y => h (g (f y))) univ := by
    intro f g h hf hg hh
    have b1 : coneBound (2 * 24) ≤ stepBound := coneBound_le_stepBound (by norm_num)
    have b2 : coneBound (2 * 24 * (1 + 1)) ≤ stepBound := coneBound_le_stepBound (by norm_num)
    refine ⟨((hf.comp (hg.comp hh (mapsTo_univ _ _)) (mapsTo_univ _ _))).mono ?_,
      ((hh.comp (hg.comp hf (mapsTo_univ _ _)) (mapsTo_univ _ _))).mono ?_⟩ <;>
      (rw [pow_three]; simp only [mul_one]; gcongr)
  refine ⟨fun y => A (B (Q' y)), fun y => Q (B' (A' y)), by fun_prop, by fun_prop,
    fun y => by simp [hA'A, hB'B, hQQ'], fun y => by simp [hQ'Q, hBB', hAA'],
    fun y => by simp [hAn, hBn, hQ'n], fun y => by simp [hQn, hB'n, hA'n],
    (hpieces hAK hBK hQ'K).1, (hpieces hA'K hB'K hQK).2, fun s hs => ?_, fun j s hs => ?_⟩
  · have hN1 : 1 ≤ N := by rw [hN]; simp
    show A (B (Q' (perimeter (((i : ℝ) + s) / N)))) = _
    rw [hloop s ⟨hs.1, hs.2.trans hN1⟩, min_eq_left hs.2,
      foldLoop_of_le (by linarith [hs.1]) (by linarith [hs.2]), two_mul]
  · have hside : perimeter (((i : ℝ) + ((j : ℝ) + 1 + s)) / N) = side (n + 1) (i + j.succ) s := by
      rw [← perimeter_eq_side (a := (i : ℕ) + j.succ) (Fin.val_add i j.succ).symm s, hN,
        Fin.val_succ]
      push_cast
      congr 2
      ring
    have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have hNn : N = n + 1 := by rw [hN]; push_cast; ring
    show A (B (Q' _)) = _
    rw [← hside, hloop _ ⟨by linarith [hs.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℕ))],
      by linarith [hs.2]⟩,
      min_eq_right (by linarith [hs.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℕ))]),
      foldLoop_of_ge (by linarith [hs.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℕ))])]
    congr 3
    ring

/-- The two halves of the perimeter run at the speeds of `m` and of `n` sides. -/
theorem exists_halvesMap {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ R R' : ℝ × ℝ → ℝ × ℝ, Continuous R ∧ Continuous R' ∧ (∀ y, R' (R y) = y) ∧
      (∀ y, R (R' y) = y) ∧ (∀ y, ‖R y‖ = ‖y‖) ∧ (∀ y, ‖R' y‖ = ‖y‖) ∧
      HasPiecesOn stepBound R univ ∧ HasPiecesOn stepBound R' univ ∧
      (∀ k : Fin m, ∀ s ∈ Icc (0 : ℝ) 1,
        R (side (m + n) (k.castAdd n) s) = perimeter (((k : ℝ) + s) / (2 * m))) ∧
      ∀ l : Fin n, ∀ s ∈ Icc (0 : ℝ) 1,
        R (side (m + n) (l.natAdd m) s) = perimeter (1 / 2 + ((l : ℝ) + s) / (2 * n)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set N : ℝ := (m : ℝ) + n with hN
  let σ : ℝ → ℝ := fun u => min (u * N) m / (2 * m) + max (u * N - m) 0 / (2 * n)
  have hσK : HasPiecesOn (1 + 1) σ (Icc 0 1) := by
    let A : ℝ →ᵃ[ℝ] ℝ := (N / (2 * m)) • AffineMap.id ℝ ℝ
    let B : ℝ →ᵃ[ℝ] ℝ :=
      (N / (2 * n)) • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (1 / 2 - (m : ℝ) / (2 * n))
    refine ((HasPiecesOn.union ((hasPiecesOn_affine A {u | u * N ≤ m}).congr fun u hu => ?_)
      ((hasPiecesOn_affine B {u | (m : ℝ) ≤ u * N}).congr fun u hu => ?_)).mono_set fun u _ =>
        le_total (u * N) m)
    · show N / (2 * m) * u = σ u
      simp only [σ, min_eq_left (show u * N ≤ m from hu),
        max_eq_right (show u * N - m ≤ 0 by linarith [show u * N ≤ m from hu]), zero_div, add_zero]
      ring
    · show N / (2 * n) * u + (1 / 2 - (m : ℝ) / (2 * n)) = σ u
      simp only [σ, min_eq_right (show (m : ℝ) ≤ u * N from hu),
        max_eq_left (show 0 ≤ u * N - m by linarith [show (m : ℝ) ≤ u * N from hu])]
      field_simp
      ring
  have hmono : StrictMonoOn σ (Icc 0 1) := fun u _ v _ h => by
    have h1 : u * N < v * N := mul_lt_mul_of_pos_right h (by linarith)
    have h2 : min (u * N) m ≤ min (v * N) m := min_le_min_right _ h1.le
    have h3 : max (u * N - m) 0 ≤ max (v * N - m) 0 := max_le_max_right _ (by linarith)
    simp only [σ]
    rcases lt_or_ge (u * N) m with a | a
    · have : min (u * N) m < min (v * N) m := lt_min (by rwa [min_eq_left a.le]) (by
        rwa [min_eq_left a.le])
      exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right this (by linarith))
        (div_le_div_of_nonneg_right h3 (by linarith))
    · have : max (u * N - m) 0 < max (v * N - m) 0 := by
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        linarith
      exact add_lt_add_of_le_of_lt (div_le_div_of_nonneg_right h2 (by linarith))
        (div_lt_div_of_pos_right this (by linarith))
  obtain ⟨R, R', hR, hR', hR'R, hRR', hRn, hR'n, hRK, hR'K, hRθ⟩ :=
    exists_boundary_speed (c := 0) (σ := σ) ⟨le_rfl, zero_le_one⟩ (by fun_prop) hmono
      (by simp [σ, hm0.le])
      (by
        simp only [σ, one_mul]
        rw [min_eq_right (show (m : ℝ) ≤ N by linarith),
          max_eq_left (show 0 ≤ N - m by linarith), hN]
        field_simp
        ring) hσK
  refine ⟨R, R', hR, hR', hR'R, hRR', hRn, hR'n, hRK.mono (coneBound_le_stepBound (by norm_num)),
    hR'K.mono (coneBound_le_stepBound (by norm_num)), fun k s hs => ?_, fun l s hs => ?_⟩
  · have hk : (k : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
    rw [side, hRθ _ (sideArg_mem _ hs), add_zero]
    congr 1
    have e : (((k.castAdd n : Fin (m + n)) : ℕ) + s) / ((m + n : ℕ) : ℝ) * N = k + s := by
      rw [hN, Fin.val_castAdd]; push_cast; field_simp
    simp only [σ, e, min_eq_left (show (k : ℝ) + s ≤ m by linarith [hs.2]),
      max_eq_right (show (k : ℝ) + s - m ≤ 0 by linarith [hs.2]), zero_div, add_zero]
  · rw [side, hRθ _ (sideArg_mem _ hs), add_zero]
    congr 1
    have e : (((l.natAdd m : Fin (m + n)) : ℕ) + s) / ((m + n : ℕ) : ℝ) * N = m + l + s := by
      rw [hN, Fin.val_natAdd]; push_cast; field_simp
    have hl : (0 : ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
    simp only [σ, e, min_eq_right (show (m : ℝ) ≤ m + l + s by linarith [hs.1]),
      max_eq_left (show 0 ≤ (m : ℝ) + l + s - m by linarith [hs.1])]
    field_simp
    ring

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A disc on the triangles `S` with `n` sides: a map of the square, inverses on the triangles,
the darts of the sides and the glued darts. -/
structure SpannedDisc (dart : ι → Set (V × V)) (hull : ι → Set V) (S : Set ι) (n K : ℕ) where
  /-- The darts along the sides. -/
  sideDart : Fin n → V × V
  /-- The map. -/
  map : ℝ × ℝ → V
  /-- The inverse on each triangle. -/
  emb : ι → V → ℝ × ℝ
  /-- The glued darts. -/
  glued : Set (V × V)
  injective_sideDart : Function.Injective sideDart
  sideDart_notMem : ∀ i, sideDart i ∉ glued
  glued_swap : ∀ d ∈ glued, d.swap ∈ glued
  dart_iff : ∀ d, (∃ τ ∈ S, d ∈ dart τ) ↔ d ∈ glued ∨ d ∈ range sideDart
  continuousOn_map : ContinuousOn map (closedBall 0 1)
  hasPiecesOn_map : HasPiecesOn K map (closedBall 0 1)
  hasPiecesOn_emb : ∀ τ ∈ S, HasPiecesOn K (emb τ) (hull τ)
  emb_mem : ∀ τ ∈ S, ∀ x ∈ hull τ, ‖emb τ x‖ ≤ 1
  map_emb : ∀ τ ∈ S, ∀ x ∈ hull τ, map (emb τ x) = x
  exists_emb : ∀ z ∈ closedBall (0 : ℝ × ℝ) 1, ∃ τ ∈ S, map z ∈ hull τ ∧ emb τ (map z) = z
  emb_side : ∀ i, ∀ τ ∈ S, sideDart i ∈ dart τ → ∀ s ∈ Icc (0 : ℝ) 1,
    emb τ (AffineMap.lineMap (sideDart i).1 (sideDart i).2 s) = side n i s
  emb_glued : ∀ τ ∈ S, ∀ τ' ∈ S, ∀ d ∈ dart τ, d.swap ∈ dart τ' → d ∈ glued →
    ∀ s ∈ Icc (0 : ℝ) 1,
      emb τ (AffineMap.lineMap d.1 d.2 s) = emb τ' (AffineMap.lineMap d.1 d.2 s)

namespace SpannedDisc

variable {dart : ι → Set (V × V)} {hull : ι → Set V} {S S₁ S₂ : Set ι} {n m K : ℕ}

/-- The map takes a side along its dart. -/
theorem map_side (D : SpannedDisc dart hull S n K)
    (hseg : ∀ τ, ∀ d ∈ dart τ, ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap d.1 d.2 s ∈ hull τ)
    (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D.map (side n i s) = AffineMap.lineMap (D.sideDart i).1 (D.sideDart i).2 s := by
  obtain ⟨τ, hτ, hd⟩ := (D.dart_iff _).2 (.inr (mem_range_self i))
  rw [← D.emb_side i τ hτ hd s hs, D.map_emb τ hτ _ (hseg τ _ hd s hs)]

/-- **Joining.**  Two discs on different triangles glued along two opposite sides make a disc. -/
theorem exists_join (hseg : ∀ τ, ∀ d ∈ dart τ, ∀ s ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap d.1 d.2 s ∈ hull τ)
    (hone : ∀ τ ∈ S₁ ∪ S₂, ∀ τ' ∈ S₁ ∪ S₂, ∀ d, d ∈ dart τ → d ∈ dart τ' → τ = τ')
    (hdis : Disjoint S₁ S₂) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (D₁ : SpannedDisc dart hull S₁ (n + 1) K) (D₂ : SpannedDisc dart hull S₂ (m + 1) K)
    (i : Fin (n + 1)) (j : Fin (m + 1)) (hij : D₂.sideDart j = (D₁.sideDart i).swap) :
    Nonempty (SpannedDisc dart hull (S₁ ∪ S₂) (m + n) (2 * stepBound ^ 5 * K)) := by
  classical
  obtain ⟨A, A', hA, hA', hA'A, hAA', hAn, hA'n, hAK, hA'K, hAtop, hAlow⟩ := exists_topMap hn i
  obtain ⟨B, B', hB, hB', hB'B, hBB', hBn, hB'n, hBK, hB'K, hBtop, hBlow⟩ := exists_topMap hm j
  obtain ⟨C, C', hC, hC', hC'C, hCC', hCn, hC'n, hCK, hC'K, hCup, hCdown⟩ :=
    exists_halvesMap hm hn
  set a := (D₁.sideDart i).1 with ha
  set b := (D₁.sideDart i).2 with hb
  have hj1 : (D₂.sideDart j).1 = b := by rw [hij]; rfl
  have hj2 : (D₂.sideDart j).2 = a := by rw [hij]; rfl
  let low : ℝ × ℝ → ℝ × ℝ := fun y => A' (lowerStretch y)
  let up : ℝ × ℝ → ℝ × ℝ := fun y => B' (lowerStretch (-y))
  let M : ℝ × ℝ → V := fun y => if y.2 ≤ 0 then D₁.map (low y) else D₂.map (up y)
  have hball : ∀ {f : ℝ × ℝ → ℝ × ℝ}, (∀ y, ‖f y‖ = ‖y‖) →
      MapsTo f (closedBall 0 1) (closedBall 0 1) := fun hf y hy => by simpa [hf] using hy
  have hlow : MapsTo low (closedBall 0 1 ∩ {y | y.2 ≤ 0}) (closedBall 0 1) := fun y hy =>
    hball hA'n (mem_closedBall_zero_iff.2 (lowerStretch_mem (mem_closedBall_zero_iff.1 hy.1) hy.2))
  have hup : MapsTo up (closedBall 0 1 ∩ {y | 0 ≤ y.2}) (closedBall 0 1) := fun y hy =>
    hball hB'n (mem_closedBall_zero_iff.2 (lowerStretch_mem
      (by simpa using mem_closedBall_zero_iff.1 hy.1) (neg_nonpos.2 hy.2)))
  have hagree : ∀ y : ℝ × ℝ, ‖y‖ ≤ 1 → y.2 = 0 → D₁.map (low y) = D₂.map (up y) := by
    rintro ⟨x, y⟩ hy (rfl : y = 0)
    have hx : x ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((le_max_left _ _).trans hy)
    have hs : (1 - x) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hs' : 1 - (1 - x) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have e1 : low (x, 0) = side (n + 1) i ((1 - x) / 2) := by
      rw [← hA'A (side _ i _), hAtop _ hs]
      simp only [low, lowerStretch]
      congr 2 <;> ring
    have e2 : up (x, 0) = side (m + 1) j (1 - (1 - x) / 2) := by
      rw [← hB'B (side _ j _), hBtop _ hs']
      simp only [up, lowerStretch, Prod.neg_mk]
      congr 2 <;> ring
    rw [e1, e2, D₁.map_side hseg i hs, D₂.map_side hseg j hs', hj1, hj2,
      AffineMap.lineMap_apply_one_sub]
  have hMlow : ∀ y : ℝ × ℝ, y.2 ≤ 0 → M y = D₁.map (low y) := fun y h => if_pos h
  have hMup : ∀ y : ℝ × ℝ, ‖y‖ ≤ 1 → 0 ≤ y.2 → M y = D₂.map (up y) := fun y hy h => by
    by_cases h0 : y.2 ≤ 0
    · rw [hMlow y h0, hagree y hy (le_antisymm h0 h)]
    · exact if_neg h0
  have hMc : ContinuousOn M (closedBall 0 1) := by
    have hlc : Continuous low := hA'.comp continuous_lowerStretch
    have huc : Continuous up := hB'.comp (continuous_lowerStretch.comp continuous_neg)
    refine (ContinuousOn.union_of_isClosed
      ((D₁.continuousOn_map.comp hlc.continuousOn hlow).congr fun y hy => hMlow y hy.2)
      ((D₂.continuousOn_map.comp huc.continuousOn hup).congr fun y hy =>
        hMup y (mem_closedBall_zero_iff.1 hy.1) hy.2)
      (isClosed_closedBall.inter (isClosed_le continuous_snd continuous_const))
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_snd))).mono
        fun y hy => (le_total y.2 0).imp (fun h => ⟨hy, h⟩) fun h => ⟨hy, h⟩
  let pressLow : ℝ × ℝ → ℝ × ℝ := fun e => C' (lowerSquash (A e))
  let pressUp : ℝ × ℝ → ℝ × ℝ := fun e => C' (-lowerSquash (B e))
  let emb : ι → V → ℝ × ℝ := fun τ x =>
    if τ ∈ S₁ then pressLow (D₁.emb τ x) else pressUp (D₂.emb τ x)
  have hemb₁ : ∀ {τ}, τ ∈ S₁ → emb τ = fun x => pressLow (D₁.emb τ x) := fun h =>
    funext fun x => if_pos h
  have hemb₂ : ∀ {τ}, τ ∈ S₂ → emb τ = fun x => pressUp (D₂.emb τ x) := fun h =>
    funext fun x => if_neg fun h' => hdis.le_bot ⟨h', h⟩
  let sd : Fin (m + n) → V × V :=
    Fin.addCases (fun k => D₂.sideDart (j + k.succ)) fun l => D₁.sideDart (i + l.succ)
  let G : Set (V × V) := D₁.glued ∪ D₂.glued ∪ {D₁.sideDart i, D₂.sideDart j}
  have mem₁ : ∀ {d}, d ∈ D₁.glued ∨ d ∈ range D₁.sideDart → ∀ {τ}, τ ∈ S₁ ∪ S₂ → d ∈ dart τ →
      τ ∈ S₁ := fun {_} h {τ} hτ hd =>
    let ⟨τ₀, h₀, hd₀⟩ := (D₁.dart_iff _).2 h
    hone τ₀ (.inl h₀) τ hτ _ hd₀ hd ▸ h₀
  have mem₂ : ∀ {d}, d ∈ D₂.glued ∨ d ∈ range D₂.sideDart → ∀ {τ}, τ ∈ S₁ ∪ S₂ → d ∈ dart τ →
      τ ∈ S₂ := fun {_} h {τ} hτ hd =>
    let ⟨τ₀, h₀, hd₀⟩ := (D₂.dart_iff _).2 h
    hone τ₀ (.inr h₀) τ hτ _ hd₀ hd ▸ h₀
  have apart : ∀ {d}, d ∈ D₁.glued ∨ d ∈ range D₁.sideDart →
      d ∈ D₂.glued ∨ d ∈ range D₂.sideDart → False := fun h₁ h₂ =>
    let ⟨τ, hτ, hd⟩ := (D₁.dart_iff _).2 h₁
    hdis.le_bot ⟨hτ, mem₂ h₂ (.inl hτ) hd⟩
  have hne₁ : ∀ l : Fin n, i + l.succ ≠ i := fun l h =>
    Fin.succ_ne_zero l (left_eq_add.1 h.symm)
  have hne₂ : ∀ k : Fin m, j + k.succ ≠ j := fun k h =>
    Fin.succ_ne_zero k (left_eq_add.1 h.symm)
  have hflip : D₁.sideDart i = (D₂.sideDart j).swap := by rw [hij, Prod.swap_swap]
  have hcross : ∀ τ ∈ S₁, ∀ τ' ∈ S₂, D₁.sideDart i ∈ dart τ → D₂.sideDart j ∈ dart τ' →
      ∀ s ∈ Icc (0 : ℝ) 1,
        emb τ (AffineMap.lineMap a b s) = emb τ' (AffineMap.lineMap a b s) := by
    intro τ hτ τ' hτ' hd hd' s hs
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp only [hemb₁ hτ, hemb₂ hτ', pressLow, pressUp]
    rw [ha, hb, D₁.emb_side i τ hτ hd s hs, hAtop s hs, ← AffineMap.lineMap_apply_one_sub,
      show (D₁.sideDart i).2 = (D₂.sideDart j).1 from hj1.symm,
      show (D₁.sideDart i).1 = (D₂.sideDart j).2 from hj2.symm,
      D₂.emb_side j τ' hτ' hd' _ hs', hBtop _ hs']
    simp only [lowerSquash, Prod.neg_mk]
    congr 2 <;> ring
  refine ⟨{
    sideDart := sd
    map := M ∘ C
    emb := emb
    glued := G
    injective_sideDart := ?_
    sideDart_notMem := ?_
    glued_swap := ?_
    dart_iff := fun d => ?_
    continuousOn_map := hMc.comp hC.continuousOn (hball hCn)
    hasPiecesOn_map := ?_
    hasPiecesOn_emb := ?_
    emb_mem := ?_
    map_emb := ?_
    exists_emb := fun z hz => ?_
    emb_side := ?_
    emb_glued := ?_ }⟩
  · intro p q h
    induction p using Fin.addCases with
    | left k => induction q using Fin.addCases with
      | left k' => simp only [sd, Fin.addCases_left] at h
                   rw [Fin.succ_inj.1 (add_left_cancel (D₂.injective_sideDart h))]
      | right l => simp only [sd, Fin.addCases_left, Fin.addCases_right] at h
                   exact (apart (.inr ⟨_, h.symm⟩) (.inr (mem_range_self _))).elim
    | right l => induction q using Fin.addCases with
      | left k => simp only [sd, Fin.addCases_left, Fin.addCases_right] at h
                  exact (apart (.inr ⟨_, h⟩) (.inr (mem_range_self _))).elim
      | right l' => simp only [sd, Fin.addCases_right] at h
                    rw [Fin.succ_inj.1 (add_left_cancel (D₁.injective_sideDart h))]
  · intro p
    induction p using Fin.addCases with
    | left k =>
      simp only [sd, Fin.addCases_left, G]
      rintro ((h | h) | h | h)
      · exact apart (.inl h) (.inr (mem_range_self _))
      · exact D₂.sideDart_notMem _ h
      · exact apart (.inr ⟨i, rfl⟩) (.inr ⟨_, h⟩)
      · exact hne₂ k (D₂.injective_sideDart h)
    | right l =>
      simp only [sd, Fin.addCases_right, G]
      rintro ((h | h) | h | h)
      · exact D₁.sideDart_notMem _ h
      · exact apart (.inr (mem_range_self _)) (.inl h)
      · exact hne₁ l (D₁.injective_sideDart h)
      · exact apart (.inr ⟨_, h⟩) (.inr ⟨j, rfl⟩)
  · rintro d ((h | h) | h | h)
    · exact .inl (.inl (D₁.glued_swap d h))
    · exact .inl (.inr (D₂.glued_swap d h))
    · exact .inr (.inr (by rw [h, hij]; rfl))
    · exact .inr (.inl (by rw [mem_singleton_iff.1 h, ← hflip]))
  · constructor
    · rintro ⟨τ, hτ | hτ, hd⟩
      · rcases (D₁.dart_iff d).1 ⟨τ, hτ, hd⟩ with h | ⟨i', rfl⟩
        · exact .inl (.inl (.inl h))
        · by_cases hi : i' = i
          · exact .inl (.inr (.inl (by rw [hi])))
          · obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 (sub_ne_zero.2 hi)
            exact .inr ⟨l.natAdd m, by simp [sd, hl]⟩
      · rcases (D₂.dart_iff d).1 ⟨τ, hτ, hd⟩ with h | ⟨i', rfl⟩
        · exact .inl (.inl (.inr h))
        · by_cases hi : i' = j
          · exact .inl (.inr (.inr (by rw [hi]; rfl)))
          · obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 (sub_ne_zero.2 hi)
            exact .inr ⟨k.castAdd n, by simp [sd, hk]⟩
    · have from₁ : d ∈ D₁.glued ∨ d ∈ range D₁.sideDart → ∃ τ ∈ S₁ ∪ S₂, d ∈ dart τ := fun h =>
        let ⟨τ, hτ, hd⟩ := (D₁.dart_iff d).2 h; ⟨τ, .inl hτ, hd⟩
      have from₂ : d ∈ D₂.glued ∨ d ∈ range D₂.sideDart → ∃ τ ∈ S₁ ∪ S₂, d ∈ dart τ := fun h =>
        let ⟨τ, hτ, hd⟩ := (D₂.dart_iff d).2 h; ⟨τ, .inr hτ, hd⟩
      rintro (((h | h) | h | h) | ⟨p, rfl⟩)
      · exact from₁ (.inl h)
      · exact from₂ (.inl h)
      · exact from₁ (.inr ⟨i, h.symm⟩)
      · exact from₂ (.inr ⟨j, (mem_singleton_iff.1 h).symm⟩)
      · induction p using Fin.addCases with
        | left k => simpa [sd] using from₂ (.inr ⟨j + k.succ, by simp [sd]⟩)
        | right l => simpa [sd] using from₁ (.inr ⟨i + l.succ, by simp [sd]⟩)
  · let S' : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ := (AffineMap.fst : ℝ × ℝ →ᵃ[ℝ] ℝ).prod
      ((2 : ℝ) • (AffineMap.snd : ℝ × ℝ →ᵃ[ℝ] ℝ) + AffineMap.const ℝ _ (1 : ℝ))
    let N' : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ := S'.comp (-LinearMap.id (R := ℝ)).toAffineMap
    have h₁ : HasPiecesOn (K * (stepBound ^ 3 * 1)) M (closedBall 0 1 ∩ {y | y.2 ≤ 0}) :=
      (D₁.hasPiecesOn_map.comp (((hA'K.comp (hasPiecesOn_affine S' univ)
        (mapsTo_univ _ _)).congr fun y _ => rfl).mono_set (subset_univ _)) hlow).congr
          fun y hy => (hMlow y hy.2).symm
    have h₂ : HasPiecesOn (K * (stepBound ^ 3 * 1)) M (closedBall 0 1 ∩ {y | 0 ≤ y.2}) :=
      (D₂.hasPiecesOn_map.comp (((hB'K.comp (hasPiecesOn_affine N' univ)
        (mapsTo_univ _ _)).congr (g := up) fun y _ => rfl).mono_set (subset_univ _)) hup).congr
          fun y hy => (hMup y (mem_closedBall_zero_iff.1 hy.1) hy.2).symm
    refine (((h₁.union h₂).mono_set fun y hy => (le_total y.2 0).imp (fun h => ⟨hy, h⟩)
      fun h => ⟨hy, h⟩).comp (hCK.mono_set (subset_univ _)) (hball hCn)).mono ?_
    calc (K * (stepBound ^ 3 * 1) + K * (stepBound ^ 3 * 1)) * stepBound
        = 2 * stepBound ^ 4 * K := by ring
      _ ≤ 2 * stepBound ^ 5 * K := by
        gcongr <;> norm_num [stepBound, coneBound]
  · let S' : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ := (AffineMap.fst : ℝ × ℝ →ᵃ[ℝ] ℝ).prod
      ((1 / 2 : ℝ) • (AffineMap.snd : ℝ × ℝ →ᵃ[ℝ] ℝ) + AffineMap.const ℝ _ (-1 / 2 : ℝ))
    let N' : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ := (-LinearMap.id (R := ℝ)).toAffineMap.comp S'
    have hS' : ∀ y, S' y = lowerSquash y := fun y =>
      Prod.ext rfl (show (1 / 2 : ℝ) * y.2 + -1 / 2 = _ by simp [lowerSquash]; ring)
    have hk : stepBound * (1 * stepBound ^ 3) * K ≤ 2 * stepBound ^ 5 * K := by
      rw [show stepBound * (1 * stepBound ^ 3) = 1 * stepBound ^ 4 by ring]
      gcongr <;> norm_num [stepBound, coneBound]
    rintro τ (hτ | hτ)
    · rw [hemb₁ hτ]
      refine (((hC'K.comp ((hasPiecesOn_affine S' univ).comp hAK (mapsTo_univ _ _))
        (mapsTo_univ _ _)).congr (g := pressLow) fun y _ => ?_).comp
          (D₁.hasPiecesOn_emb τ hτ) (mapsTo_univ _ _)).mono hk
      simp [pressLow, hS']
    · rw [hemb₂ hτ]
      refine (((hC'K.comp ((hasPiecesOn_affine N' univ).comp hBK (mapsTo_univ _ _))
        (mapsTo_univ _ _)).congr (g := pressUp) fun y _ => ?_).comp
          (D₂.hasPiecesOn_emb τ hτ) (mapsTo_univ _ _)).mono hk
      simp [pressUp, N', hS']
  · rintro τ (hτ | hτ) x hx
    · simp only [hemb₁ hτ, pressLow, hC'n]
      exact (lowerSquash_mem (by rw [hAn]; exact D₁.emb_mem τ hτ x hx)).1
    · simp only [hemb₂ hτ, pressUp, hC'n, norm_neg]
      exact (lowerSquash_mem (by rw [hBn]; exact D₂.emb_mem τ hτ x hx)).1
  · rintro τ (hτ | hτ) x hx
    · have he := lowerSquash_mem (show ‖A (D₁.emb τ x)‖ ≤ 1 by rw [hAn]; exact D₁.emb_mem τ hτ x hx)
      simp only [hemb₁ hτ, pressLow, Function.comp_apply, hCC']
      rw [hMlow _ he.2]
      simp [low, hA'A, D₁.map_emb τ hτ x hx]
    · have he := lowerSquash_mem (show ‖B (D₂.emb τ x)‖ ≤ 1 by rw [hBn]; exact D₂.emb_mem τ hτ x hx)
      simp only [hemb₂ hτ, pressUp, Function.comp_apply, hCC']
      rw [hMup _ (by rw [norm_neg]; exact he.1) (neg_nonneg.2 he.2)]
      simp [up, hB'B, D₂.map_emb τ hτ x hx]
  · have hy := hball hCn hz
    rcases le_total (C z).2 0 with h | h
    · obtain ⟨τ, hτ, hmem, he⟩ := D₁.exists_emb _ (hlow ⟨hy, h⟩)
      refine ⟨τ, .inl hτ, ?_, ?_⟩
      · rwa [Function.comp_apply, hMlow _ h]
      · simp only [Function.comp_apply, hMlow _ h, hemb₁ hτ, pressLow, he]
        simp [low, hAA', hC'C]
    · obtain ⟨τ, hτ, hmem, he⟩ := D₂.exists_emb _ (hup ⟨hy, h⟩)
      refine ⟨τ, .inr hτ, ?_, ?_⟩
      · rwa [Function.comp_apply, hMup _ (mem_closedBall_zero_iff.1 hy) h]
      · simp only [Function.comp_apply, hMup _ (mem_closedBall_zero_iff.1 hy) h, hemb₂ hτ,
          pressUp, he]
        simp [up, hBB', hC'C]
  · intro p τ hτ hd s hs
    induction p using Fin.addCases with
    | left k =>
      simp only [sd, Fin.addCases_left] at hd ⊢
      have hτ₂ := mem₂ (.inr (mem_range_self _)) hτ hd
      simp only [hemb₂ hτ₂, pressUp]
      rw [D₂.emb_side _ τ hτ₂ hd s hs, hBlow k s hs, lowerSquash_stretch, neg_perimeter,
        show 1 / 2 + ((k : ℝ) + s) / (2 * m) + 1 / 2 = ((k : ℝ) + s) / (2 * m) + ((1 : ℤ) : ℝ) by
          push_cast; ring,
        perimeter_add_intCast, ← hCup k s hs, hC'C]
    | right l =>
      simp only [sd, Fin.addCases_right] at hd ⊢
      have hτ₁ := mem₁ (.inr (mem_range_self _)) hτ hd
      simp only [hemb₁ hτ₁, pressLow]
      rw [D₁.emb_side _ τ hτ₁ hd s hs, hAlow l s hs, lowerSquash_stretch, ← hCdown l s hs, hC'C]
  · intro τ hτ τ' hτ' d hd hd' hG s hs
    rcases hG with (h | h) | h | h
    · have hτ₁ := mem₁ (.inl h) hτ hd
      have hτ₁' := mem₁ (.inl (D₁.glued_swap d h)) hτ' hd'
      simp only [hemb₁ hτ₁, hemb₁ hτ₁', D₁.emb_glued τ hτ₁ τ' hτ₁' d hd hd' h s hs]
    · have hτ₂ := mem₂ (.inl h) hτ hd
      have hτ₂' := mem₂ (.inl (D₂.glued_swap d h)) hτ' hd'
      simp only [hemb₂ hτ₂, hemb₂ hτ₂', D₂.emb_glued τ hτ₂ τ' hτ₂' d hd hd' h s hs]
    · subst h
      rw [← hij] at hd'
      exact hcross τ (mem₁ (.inr ⟨i, rfl⟩) hτ hd) τ' (mem₂ (.inr ⟨j, rfl⟩) hτ' hd') hd hd' s hs
    · rw [mem_singleton_iff] at h
      subst h
      rw [← hflip] at hd'
      rw [hj1, hj2, ← AffineMap.lineMap_apply_one_sub]
      exact (hcross τ' (mem₁ (.inr ⟨i, rfl⟩) hτ' hd') τ (mem₂ (.inr ⟨j, rfl⟩) hτ hd) hd' hd _
        ⟨by linarith [hs.2], by linarith [hs.1]⟩).symm

end SpannedDisc

end LowDimensionalTopology.Tower
