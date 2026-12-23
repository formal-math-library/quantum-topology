/-
Gluing two neighbouring paired sides of a paired disc.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Doubling
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Rotate

/-!
# Folding a paired disc

When the first two sides are paired, a homeomorphism takes them to the upper side, the square is
pressed onto its lower half, and doubling the angle glues the two halves of the diameter.  This
removes two sides.

## Main results

* `LowDimensionalTopology.Tower.exists_foldMap`.
* `LowDimensionalTopology.Tower.PairedDisc.exists_fold`.
-/

open Set Metric Relation

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The square pressed onto its lower half. -/
def lowerSquash (y : ℝ × ℝ) : ℝ × ℝ := (y.1, (y.2 - 1) / 2)

/-- The lower half stretched onto the square. -/
def lowerStretch (y : ℝ × ℝ) : ℝ × ℝ := (y.1, 2 * y.2 + 1)

/-- Stretching undoes pressing. -/
@[simp]
theorem lowerStretch_squash (y : ℝ × ℝ) : lowerStretch (lowerSquash y) = y := by
  ext <;> simp [lowerStretch, lowerSquash]
  ring

/-- Pressing undoes stretching. -/
@[simp]
theorem lowerSquash_stretch (y : ℝ × ℝ) : lowerSquash (lowerStretch y) = y := by
  ext <;> simp [lowerStretch, lowerSquash]

/-- Stretching is continuous. -/
@[fun_prop]
theorem continuous_lowerStretch : Continuous lowerStretch :=
  continuous_fst.prodMk ((continuous_const.mul continuous_snd).add continuous_const)

/-- Pressing is continuous. -/
@[fun_prop]
theorem continuous_lowerSquash : Continuous lowerSquash :=
  continuous_fst.prodMk ((continuous_snd.sub continuous_const).div_const _)

/-- The square is pressed into its lower half. -/
theorem lowerSquash_mem {y : ℝ × ℝ} (hy : ‖y‖ ≤ 1) :
    ‖lowerSquash y‖ ≤ 1 ∧ (lowerSquash y).2 ≤ 0 := by
  simp only [Prod.norm_def, lowerSquash, max_le_iff, Real.norm_eq_abs, abs_le] at hy ⊢
  refine ⟨⟨hy.1, ?_, ?_⟩, ?_⟩ <;> linarith [hy.2.1, hy.2.2]

/-- The lower half is stretched into the square. -/
theorem lowerStretch_mem {y : ℝ × ℝ} (hy : ‖y‖ ≤ 1) (h : y.2 ≤ 0) : ‖lowerStretch y‖ ≤ 1 := by
  simp only [Prod.norm_def, lowerStretch, max_le_iff, Real.norm_eq_abs, abs_le] at hy ⊢
  exact ⟨hy.1, by linarith [hy.2.1], by linarith⟩

/-- The lower boundary is stretched onto the boundary. -/
theorem norm_lowerStretch_perimeter {u : ℝ} (h0 : 1 / 2 ≤ u) (h1 : u ≤ 1) :
    ‖lowerStretch (perimeter u)‖ = 1 := by
  refine le_antisymm (lowerStretch_mem (norm_perimeter u).le (perimeter_snd_nonpos h0 h1)) ?_
  have hp : |(perimeter u).1| = 1 ∨ (perimeter u).2 = -1 := by
    rcases h1.eq_or_lt with rfl | hlt
    · left
      rw [show perimeter 1 = perimeter 0 by simpa using perimeter_add_intCast 0 1, perimeter_zero]
      simp
    obtain ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ :=
        perimeter_cases (by linarith) hlt <;> rw [e]
    any_goals (left; simp; done)
    any_goals (right; rfl)
    all_goals (exfalso; linarith)
  simp only [Prod.norm_def, lowerStretch, Real.norm_eq_abs]
  rcases hp with e | e
  · exact e.ge.trans (le_max_left _ _)
  · exact le_max_of_le_right (by rw [e]; norm_num)

/-- The new boundary loop of a fold of `n + 2` sides, read at `v` sides from the start. -/
def foldLoop (n : ℕ) (v : ℝ) : ℝ × ℝ :=
  if v ≤ 2 then perimeter (1 / 8 + v / 8)
  else lowerStretch (perimeter (1 / 2 + (v - 2) / (2 * n)))

/-- The two first sides are taken along the upper side. -/
theorem foldLoop_of_le {n : ℕ} {v : ℝ} (h0 : 0 ≤ v) (h2 : v ≤ 2) :
    foldLoop n v = (1 - v, 1) := by
  rw [foldLoop, if_pos h2]
  obtain ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ :=
      perimeter_cases (u := 1 / 8 + v / 8) (by linarith) (by linarith) <;>
      (rw [e]; ext <;> simp only [] <;> linarith)

/-- The other sides are taken along the lower boundary, stretched. -/
theorem foldLoop_of_ge {n : ℕ} {v : ℝ} (h : 2 ≤ v) :
    foldLoop n v = lowerStretch (perimeter (1 / 2 + (v - 2) / (2 * n))) := by
  rcases h.eq_or_lt with rfl | h
  · rw [foldLoop_of_le zero_le_two le_rfl, sub_self, zero_div, add_zero, perimeter_half]
    norm_num [lowerStretch]
  · rw [foldLoop, if_neg h.not_ge]

/-- The homeomorphism of the square that takes the boundary along the fold loop. -/
theorem exists_foldMap {n : ℕ} (hn : 1 ≤ n) :
    ∃ R R' : ℝ × ℝ → ℝ × ℝ, Continuous R ∧ Continuous R' ∧ (∀ y, R' (R y) = y) ∧
      (∀ y, R (R' y) = y) ∧ (∀ y, ‖R y‖ = ‖y‖) ∧ (∀ y, ‖R' y‖ = ‖y‖) ∧
      HasPiecesOn (coneBound (2 * 24)) R univ ∧ HasPiecesOn (coneBound (2 * 24)) R' univ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, R (perimeter u) = foldLoop n (u * ((n + 2 : ℕ) : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set N : ℝ := ((n + 2 : ℕ) : ℝ) with hN
  have hNn : N = n + 2 := by rw [hN]; push_cast; ring
  have hcont : Continuous fun v => foldLoop n v := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id
      continuous_const fun v (hv : v = 2) => ?_
    subst hv
    rw [sub_self, zero_div, add_zero, perimeter_half,
      show (1 / 8 + 2 / 8 : ℝ) = 3 / 8 by norm_num]
    norm_num [lowerStretch, perimeter, perimeterWave,
      show Int.fract (3 / 8 : ℝ) = 3 / 8 by norm_num,
      show Int.fract (1 / 8 : ℝ) = 1 / 8 by norm_num]
  have hw : ∀ v, 2 ≤ v → v ≤ N → 1 / 2 ≤ 1 / 2 + (v - 2) / (2 * (n : ℝ)) ∧
      1 / 2 + (v - 2) / (2 * (n : ℝ)) ≤ 1 := fun v h2 hv => by
    have h1 : 0 ≤ (v - 2) / (2 * (n : ℝ)) := div_nonneg (by linarith) (by positivity)
    have h2 : (v - 2) / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    constructor <;> linarith
  have hnorm : ∀ u ∈ Icc (0 : ℝ) 1, ‖foldLoop n (u * N)‖ = 1 := fun u hu => by
    have hv : 0 ≤ u * N ∧ u * N ≤ N := ⟨by have := hu.1; positivity, by nlinarith [hu.2]⟩
    rcases le_total (u * N) 2 with h | h
    · rw [foldLoop, if_pos h]; exact norm_perimeter _
    · rw [foldLoop_of_ge h]
      exact norm_lowerStretch_perimeter (hw _ h hv.2).1 (hw _ h hv.2).2
  have hlow : ∀ v, 2 < v → v < N → (foldLoop n v).2 < 1 := fun v h2 hv => by
    rw [foldLoop_of_ge h2.le]
    show 2 * (perimeter _).2 + 1 < 1
    have hu : 1 / 2 < 1 / 2 + (v - 2) / (2 * (n : ℝ)) ∧
        1 / 2 + (v - 2) / (2 * (n : ℝ)) < 1 := by
      have h1 : 0 < (v - 2) / (2 * (n : ℝ)) := div_pos (by linarith) (by positivity)
      have h2 : (v - 2) / (2 * (n : ℝ)) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      constructor <;> linarith
    obtain ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ :=
        perimeter_cases (by linarith [hu.1]) hu.2 <;> (rw [e]; linarith [hu.1, hu.2])
  exact exists_boundary_map (K := 2 * 24) (θ := fun u => foldLoop n (u * N)) (by fun_prop)
      (by
        rw [zero_mul, one_mul, foldLoop_of_le le_rfl zero_le_two, foldLoop_of_ge (by linarith),
          hNn, add_sub_cancel_right, show (n : ℝ) / (2 * n) = 1 / 2 by field_simp, add_halves,
          show perimeter 1 = perimeter 0 by simpa using perimeter_add_intCast 0 1, perimeter_zero]
        norm_num [lowerStretch])
      hnorm
      (fun u hu v hv e => by
        have hN0 : 0 < N := by linarith
        have bd : ∀ {x : ℝ}, x ∈ Ico (0 : ℝ) 1 → 0 ≤ x * N ∧ x * N < N := fun hx =>
          ⟨mul_nonneg hx.1 hN0.le, by nlinarith [hx.2]⟩
        suffices u * N = v * N from mul_right_cancel₀ hN0.ne' this
        replace e : foldLoop n (u * N) = foldLoop n (v * N) := e
        rcases le_or_gt (u * N) 2 with a | a <;> rcases le_or_gt (v * N) 2 with b | b
        · rw [foldLoop_of_le (bd hu).1 a, foldLoop_of_le (bd hv).1 b] at e
          linarith [congrArg Prod.fst e]
        · have := hlow _ b (bd hv).2
          rw [← e, foldLoop_of_le (bd hu).1 a] at this
          exact absurd this (lt_irrefl _)
        · have := hlow _ a (bd hu).2
          rw [e, foldLoop_of_le (bd hv).1 b] at this
          exact absurd this (lt_irrefl _)
        · rw [foldLoop_of_ge a.le, foldLoop_of_ge b.le] at e
          have h := congrArg lowerSquash e
          simp only [lowerSquash_stretch] at h
          have mem : ∀ w, 2 < w → w < N → 1 / 2 + (w - 2) / (2 * (n : ℝ)) ∈ Ico (0 : ℝ) 1 :=
            fun w h2 hwN => ⟨by linarith [(hw w h2.le hwN.le).1], by
              have : (w - 2) / (2 * (n : ℝ)) < 1 / 2 := by
                rw [div_lt_iff₀ (by positivity)]; linarith
              linarith⟩
          have := perimeter_injOn (mem _ a (bd hu).2) (mem _ b (bd hv).2) h
          rw [add_right_inj, div_left_inj' (by positivity)] at this
          linarith)
      (fun x hx => by
        have hN0 : 0 < N := by linarith
        suffices ∃ v, (0 ≤ v ∧ v < N) ∧ foldLoop n v = x by
          obtain ⟨v, ⟨h0, h1⟩, e⟩ := this
          exact ⟨v / N, ⟨by positivity, (div_lt_one hN0).2 h1⟩, by
            show foldLoop n (v / N * N) = x
            rw [div_mul_cancel₀ _ hN0.ne', e]⟩
        obtain ⟨a, b⟩ := x
        have hab : |a| ≤ 1 ∧ |b| ≤ 1 := by
          simpa [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using hx.le
        rw [abs_le, abs_le] at hab
        rcases hab.2.2.eq_or_lt with rfl | hb
        · refine ⟨1 - a, ⟨by linarith, by linarith⟩, ?_⟩
          rw [foldLoop_of_le (by linarith) (by linarith)]
          simp
        · have hm := lowerSquash_mem (y := (a, b)) hx.le
          have hy : ‖lowerSquash (a, b)‖ = 1 := by
            refine le_antisymm hm.1 ?_
            rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hx
            simp only [Prod.norm_def, lowerSquash, Real.norm_eq_abs]
            rcases max_choice |a| |b| with e | e <;> rw [e] at hx
            · exact hx.ge.trans (le_max_left _ _)
            · have : b = -1 := ((abs_eq zero_le_one).1 hx).resolve_left hb.ne
              exact le_max_of_le_right (by rw [this]; norm_num)
          obtain ⟨⟨u0, u1⟩, hu⟩ := perimeterArg_spec hy
          have hpos : 1 / 2 ≤ perimeterArg (lowerSquash (a, b)) := by
            refine (perimeterArg_of_snd_nonpos hy hm.2).resolve_left fun h0 => ?_
            rw [h0, perimeter_zero] at hu
            have := congrArg Prod.snd hu
            simp only [lowerSquash] at this
            linarith
          refine ⟨2 + (2 * perimeterArg (lowerSquash (a, b)) - 1) * n, ⟨by nlinarith,
            by nlinarith⟩, ?_⟩
          rw [foldLoop_of_ge (by nlinarith), add_sub_cancel_left,
            show (2 * perimeterArg (lowerSquash (a, b)) - 1) * (n : ℝ) / (2 * n) =
              perimeterArg (lowerSquash (a, b)) - 1 / 2 by field_simp,
            add_sub_cancel, hu, lowerStretch_squash])
      (by
        let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ (1 / 8 : ℝ) + (N / 8) • AffineMap.id ℝ ℝ
        let B : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ (1 / 2 - 1 / n : ℝ) +
          (N / (2 * n)) • AffineMap.id ℝ ℝ
        let S : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ := (AffineMap.fst : ℝ × ℝ →ᵃ[ℝ] ℝ).prod
          ((2 : ℝ) • (AffineMap.snd : ℝ × ℝ →ᵃ[ℝ] ℝ) + AffineMap.const ℝ _ (1 : ℝ))
        refine ((HasPiecesOn.union
          ((hasPiecesOn_perimeter.comp (hasPiecesOn_affine A {u ∈ Icc (0 : ℝ) 1 | u * N ≤ 2})
            fun u hu => ?_).congr (g := fun u => foldLoop n (u * N)) fun u hu => ?_)
          (((hasPiecesOn_affine S univ).comp (hasPiecesOn_perimeter.comp
            (hasPiecesOn_affine B {u ∈ Icc (0 : ℝ) 1 | 2 ≤ u * N}) fun u hu => ?_)
              (mapsTo_univ _ _)).congr (g := fun u => foldLoop n (u * N)) fun u hu => ?_)).mono_set
          fun u hu => (le_total (u * N) 2).imp (fun h => ⟨hu, h⟩) fun h => ⟨hu, h⟩).mono
            (by norm_num : 4 * 6 * 1 + 1 * (4 * 6 * 1) ≤ 2 * 24)
        · show 1 / 8 + N / 8 * u ∈ Icc 0 1
          constructor <;> nlinarith [hu.1.1, hu.2]
        · show perimeter (1 / 8 + N / 8 * u) = foldLoop n (u * N)
          rw [foldLoop, if_pos hu.2]; ring_nf
        · show 1 / 2 - 1 / (n : ℝ) + N / (2 * n) * u ∈ Icc 0 1
          have h := hw _ hu.2 (by nlinarith [hu.1.2])
          rw [show 1 / 2 - 1 / (n : ℝ) + N / (2 * n) * u = 1 / 2 + (u * N - 2) / (2 * n) by
            field_simp; ring]
          exact ⟨by linarith [h.1], h.2⟩
        · show lowerStretch (perimeter (1 / 2 - 1 / (n : ℝ) + N / (2 * n) * u)) =
            foldLoop n (u * N)
          rw [foldLoop_of_ge hu.2]
          congr 2
          field_simp; ring)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set W} {n K : ℕ}

/-- **Folding.**  If the first two sides are paired they may be glued, which removes them. -/
theorem PairedDisc.exists_fold (hn : 1 ≤ n) (D : PairedDisc T (n + 2) K)
    (h01 : D.pair 0 = 1) : Nonempty (PairedDisc T n (stepBound * K)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set N : ℝ := ((n + 2 : ℕ) : ℝ) with hN
  have hNn : N = n + 2 := by rw [hN]; push_cast; ring
  obtain ⟨R, R', hR, hR', hR'R, hRR', hRn, hR'n, hRK, hR'K, hRθ⟩ := exists_foldMap hn
  have hsideR : ∀ (i : Fin (n + 2)) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      R (side (n + 2) i s) = foldLoop n ((i : ℝ) + s) := fun i s hs => by
    rw [side, hRθ _ (sideArg_mem i hs), div_mul_cancel₀]
    rw [← hN]; linarith
  let Φ : ℝ × ℝ → ℝ × ℝ := fun z => doubling (lowerSquash (R z))
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun y => R' (lowerStretch (halving y))
  have hΦ : MapsTo Φ (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    show ‖doubling _‖ ≤ 1
    rw [norm_doubling]
    exact (lowerSquash_mem (by rwa [hRn])).1
  have hΨ : MapsTo Ψ (closedBall 0 1) (closedBall 0 1) := fun y hy => by
    rw [mem_closedBall_zero_iff] at hy ⊢
    show ‖R' _‖ ≤ 1
    rw [hR'n]
    exact lowerStretch_mem (by rwa [norm_halving]) (halving_snd_nonpos y)
  have hΦΨ : ∀ y, Φ (Ψ y) = y := fun y => by
    simp only [Φ, Ψ, hRR', lowerSquash_stretch, doubling_halving]
  have htop : ∀ x ∈ Icc (-1 : ℝ) 1, ∃ i : Fin (n + 2), ∃ s ∈ Icc (0 : ℝ) 1,
      R' (x, 1) = side (n + 2) i s ∧ R' (-x, 1) = side (n + 2) (D.pair i) (1 - s) := by
    intro x hx
    have h10 : D.pair 1 = 0 := by rw [← h01]; exact D.pair_pair 0
    rcases le_total 0 x with h | h
    · refine ⟨0, 1 - x, ⟨by linarith [hx.2], by linarith⟩, ?_, ?_⟩
      · rw [← hR'R (side (n + 2) 0 (1 - x)), hsideR _ _ ⟨by linarith [hx.2], by linarith⟩,
          foldLoop_of_le (by simp; linarith [hx.2]) (by simp; linarith)]
        simp
      · rw [h01, ← hR'R (side (n + 2) 1 (1 - (1 - x))),
          hsideR _ _ ⟨by linarith, by linarith [hx.2]⟩,
          foldLoop_of_le (by simp; linarith) (by simp; linarith [hx.2])]
        simp
    · refine ⟨1, -x, ⟨by linarith, by linarith [hx.1]⟩, ?_, ?_⟩
      · rw [← hR'R (side (n + 2) 1 (-x)), hsideR _ _ ⟨by linarith, by linarith [hx.1]⟩,
          foldLoop_of_le (by simp; linarith) (by simp; linarith [hx.1])]
        simp
      · rw [h10, ← hR'R (side (n + 2) 0 (1 - -x)),
          hsideR _ _ ⟨by linarith [hx.1], by linarith⟩,
          foldLoop_of_le (by simp; linarith [hx.1]) (by simp; linarith)]
        simp
  have hmap : ∀ z ∈ closedBall (0 : ℝ × ℝ) 1, D.map (Ψ (Φ z)) = D.map z := fun z hz => by
    have hz' := hΨ (hΦ hz)
    rw [mem_closedBall_zero_iff, ← hRn] at hz hz'
    rcases doubling_eq (lowerSquash_mem hz').2 (lowerSquash_mem hz).2 (hΦΨ (Φ z)) with e | ⟨e, e'⟩
    · have := congrArg (R' ∘ lowerStretch) e
      simp only [Function.comp_apply, lowerStretch_squash, hR'R] at this
      rw [this]
    · simp only [lowerSquash] at e e'
      have h2 : (R (Ψ (Φ z))).2 = 1 := by linarith
      have hx : (R (Ψ (Φ z))).1 ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((le_max_left _ _).trans hz')
      obtain ⟨i, s, hs, a, b⟩ := htop _ hx
      have a' : Ψ (Φ z) = side (n + 2) i s := by
        rw [← a, ← h2, Prod.mk.eta, hR'R]
      have b' : z = side (n + 2) (D.pair i) (1 - s) := by
        rw [← b, show (-(R (Ψ (Φ z))).1, (1 : ℝ)) = R z from Prod.ext ?_ ?_, hR'R]
        · exact (congrArg Prod.fst e').symm
        · have := congrArg Prod.snd e'
          simp only [Prod.snd_neg] at this
          linarith
      rw [a', D.map_side i s hs, ← b']
  let succ₂ : Fin n → Fin (n + 2) := fun i => ⟨i + 2, by omega⟩
  have hpair : ∀ i : Fin n, 2 ≤ (D.pair (succ₂ i) : ℕ) := fun i => by
    by_contra h
    have : D.pair (succ₂ i) = 0 ∨ D.pair (succ₂ i) = 1 := by
      rcases Nat.lt_or_ge (D.pair (succ₂ i) : ℕ) 1 with a | a
      · exact .inl (Fin.ext (show (_ : ℕ) = 0 by omega))
      · exact .inr (Fin.ext (show (_ : ℕ) = ((1 : Fin (n + 2)) : ℕ) by rw [Fin.val_one]; omega))
    have h10 : D.pair 1 = 0 := by rw [← h01]; exact D.pair_pair 0
    rcases this with e | e <;> have e' := (D.pair_pair (succ₂ i)).symm.trans (congrArg D.pair e) <;>
      simp [succ₂, Fin.ext_iff, h01, h10] at e'
  let pair' : Fin n → Fin n := fun i => ⟨D.pair (succ₂ i) - 2, by
    have := (D.pair (succ₂ i)).isLt; have := hpair i; omega⟩
  have hsucc : ∀ i, succ₂ (pair' i) = D.pair (succ₂ i) := fun i =>
    Fin.ext (show (D.pair (succ₂ i) : ℕ) - 2 + 2 = _ by have := hpair i; omega)
  have hΦside : ∀ (i : Fin n) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      Φ (side (n + 2) (succ₂ i) s) = side n i s := fun i s hs => by
    show doubling (lowerSquash _) = _
    rw [hsideR _ _ hs, show ((succ₂ i : ℕ) : ℝ) = (i : ℕ) + 2 by simp [succ₂],
      foldLoop_of_ge (by linarith [hs.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℕ))]),
      lowerSquash_stretch, doubling_perimeter, side, ← perimeter_add_intCast (((i : ℕ) + s) / n) 1]
    congr 1
    push_cast
    field_simp
    ring
  have hflip : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨D'⟩ := D.push Φ Ψ pair' (fun i => by
      have h := congrArg D.pair (hsucc i)
      rw [D.pair_pair] at h
      exact Fin.ext (by simp only [pair']; simp [pair'] at h; rw [h]; simp [succ₂]))
    (fun i h => D.pair_ne (succ₂ i) (by rw [← hsucc, h]))
    ((continuous_doubling.comp (continuous_lowerSquash.comp hR)).continuousOn) hΦ hΨ
    (fun y _ => hΦΨ y) hmap
    (L := stepBound)
    (by
      let S : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ := (AffineMap.fst : ℝ × ℝ →ᵃ[ℝ] ℝ).prod
        ((1 / 2 : ℝ) • (AffineMap.snd : ℝ × ℝ →ᵃ[ℝ] ℝ) + AffineMap.const ℝ _ (-1 / 2 : ℝ))
      refine ((hasPiecesOn_doubling.comp (((hasPiecesOn_affine S univ).comp hRK
        (mapsTo_univ _ _)).mono_set (subset_univ _)) (mapsTo_univ _ _)).congr fun z _ => ?_).mono
        (by rw [one_mul, stepBound, sq]; gcongr <;> (unfold coneBound; norm_num))
      show doubling ((R z).1, (1 / 2 : ℝ) * (R z).2 + -1 / 2) = doubling (lowerSquash (R z))
      congr 2
      ring)
    (by
      let S : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ := (AffineMap.fst : ℝ × ℝ →ᵃ[ℝ] ℝ).prod
        ((2 : ℝ) • (AffineMap.snd : ℝ × ℝ →ᵃ[ℝ] ℝ) + AffineMap.const ℝ _ (1 : ℝ))
      exact ((hR'K.comp (((hasPiecesOn_affine S univ).comp hasPiecesOn_halving
        (mapsTo_univ _ _)).mono_set (subset_univ _)) (mapsTo_univ _ _)).congr fun y _ => rfl).mono
        (by rw [one_mul, stepBound, sq]; gcongr <;> (unfold coneBound; norm_num)))
    (fun i s hs => by
      rw [← hΦside i s hs, ← hΦside (pair' i) _ (hflip s hs), hmap _ (side_mem _ _),
        hmap _ (side_mem _ _), hsucc, D.map_side _ s hs])
    (fun i s hs => by
      rcases Nat.lt_or_ge (i : ℕ) 2 with hi | hi
      · have he : doubling (lowerSquash (R (side (n + 2) i s))) =
            doubling (lowerSquash (R (side (n + 2) (D.pair i) (1 - s)))) := by
          rw [hsideR _ _ hs, hsideR _ _ (hflip s hs)]
          rcases (show i = 0 ∨ i = 1 by
            rcases Nat.lt_or_ge (i : ℕ) 1 with a | a
            · exact .inl (Fin.ext (show (i : ℕ) = 0 by omega))
            · exact .inr (Fin.ext (by rw [Fin.val_one]; omega))) with rfl | rfl
          · rw [h01, foldLoop_of_le (by simp; linarith [hs.1]) (by simp; linarith [hs.2]),
              foldLoop_of_le (by simp; linarith [hs.2]) (by simp; linarith [hs.1])]
            simp only [lowerSquash, sub_self, zero_div]
            rw [← doubling_neg_diameter]
            simp
          · rw [show D.pair 1 = 0 by rw [← h01]; exact D.pair_pair 0,
              foldLoop_of_le (by simp; linarith [hs.1]) (by simp; linarith [hs.2]),
              foldLoop_of_le (by simp; linarith [hs.2]) (by simp; linarith [hs.1])]
            simp only [lowerSquash, sub_self, zero_div]
            rw [← doubling_neg_diameter]
            simp
        show EqvGen _ (doubling _) (doubling _)
        rw [he]
        exact .refl _
      · obtain ⟨j, rfl⟩ : ∃ j, i = succ₂ j :=
          ⟨⟨(i : ℕ) - 2, by omega⟩, Fin.ext (by simp [succ₂]; omega)⟩
        rw [← hsucc, hΦside _ _ hs, hΦside _ _ (hflip s hs)]
        exact .rel _ _ ⟨j, s, hs, rfl, rfl⟩)
  exact ⟨D'⟩

end LowDimensionalTopology.Tower
