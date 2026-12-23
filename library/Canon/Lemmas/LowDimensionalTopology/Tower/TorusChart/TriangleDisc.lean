/-
A single triangle as a spanned disc.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Spanned
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.TriangleCoords

/-!
# The disc of one triangle

Two affine maps take the square onto the standard triangle, three corners to the three corners and
the fourth to the middle of the third side.

## Main definitions and results

* `LowDimensionalTopology.Tower.squareTri`, `LowDimensionalTopology.Tower.triSquare`,
  `LowDimensionalTopology.Tower.exists_triangleDisc`.
-/

open Set Metric Complex

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The square onto the standard triangle. -/
def squareTri (y : ℝ × ℝ) : ℂ :=
  if 0 ≤ y.1 + y.2 then ⟨(1 - y.1) / 2, (1 - y.2) / 4⟩
  else ⟨(1 + y.2) / 2, (1 - y.1 - 2 * y.2) / 4⟩

/-- The standard triangle onto the square. -/
def triSquare (z : ℂ) : ℝ × ℝ :=
  if z.re + 2 * z.im ≤ 1 then (1 - 2 * z.re, 1 - 4 * z.im)
  else (3 - 4 * z.re - 4 * z.im, 2 * z.re - 1)

/-- The inverse undoes the map. -/
theorem triSquare_squareTri (y : ℝ × ℝ) : triSquare (squareTri y) = y := by
  obtain ⟨a, b⟩ := y
  simp only [squareTri, triSquare]
  split_ifs with h h' h' <;> simp only [] at * <;> ext <;> simp only [] <;> linarith

/-- The map undoes its inverse. -/
theorem squareTri_triSquare (z : ℂ) : squareTri (triSquare z) = z := by
  obtain ⟨a, b⟩ := z
  simp only [squareTri, triSquare]
  split_ifs with h h' h' <;> simp only [] at * <;> apply Complex.ext <;> simp only [] <;>
    linarith

/-- The map is continuous. -/
theorem continuous_squareTri : Continuous squareTri := by
  have e : ∀ f g : ℝ × ℝ → ℝ, Continuous f → Continuous g →
      Continuous fun y => (⟨f y, g y⟩ : ℂ) := fun f g hf hg => by
    have : (fun y => (⟨f y, g y⟩ : ℂ)) = fun y => (f y : ℂ) + (g y : ℂ) * I :=
      funext fun y => by apply Complex.ext <;> simp
    rw [this]
    fun_prop
  refine Continuous.if_le (e _ _ (by fun_prop) (by fun_prop)) (e _ _ (by fun_prop) (by fun_prop))
    continuous_const (by fun_prop) fun y (hy : 0 = y.1 + y.2) => ?_
  apply Complex.ext <;> simp only [] <;> linarith

/-- The square goes into the triangle. -/
theorem squareTri_mem {y : ℝ × ℝ} (hy : ‖y‖ ≤ 1) : squareTri y ∈ planeTriangle := by
  simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at hy
  simp only [squareTri, planeTriangle, mem_ofPred_eq]
  split_ifs with h <;> simp only [] <;>
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hy.1.1, hy.1.2, hy.2.1, hy.2.2]

/-- The triangle goes into the square. -/
theorem norm_triSquare_le {z : ℂ} (hz : z ∈ planeTriangle) : ‖triSquare z‖ ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := hz
  simp only [triSquare]
  split_ifs with h <;> simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- The map has two pieces. -/
theorem hasPiecesOn_squareTri : HasPiecesOn 2 squareTri univ := by
  let X : ℝ × ℝ →ᵃ[ℝ] ℝ := AffineMap.fst
  let Y : ℝ × ℝ →ᵃ[ℝ] ℝ := AffineMap.snd
  let c : ℝ → ℝ × ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ (ℝ × ℝ)
  let L : (ℝ × ℝ →ᵃ[ℝ] ℝ) → (ℝ × ℝ →ᵃ[ℝ] ℝ) → ℝ × ℝ →ᵃ[ℝ] ℂ := fun f g =>
    Complex.equivRealProdCLM.symm.toLinearEquiv.toLinearMap.toAffineMap.comp (f.prod g)
  refine ⟨![L (c (1 / 2) - (1 / 2 : ℝ) • X) (c (1 / 4) - (1 / 4 : ℝ) • Y),
    L (c (1 / 2) + (1 / 2 : ℝ) • Y) (c (1 / 4) - (1 / 4 : ℝ) • X - (1 / 2 : ℝ) • Y)],
    fun y _ => ?_⟩
  simp only [squareTri]
  split_ifs
  · exact ⟨0, by apply Complex.ext <;> simp [L, X, Y, c] <;> ring⟩
  · exact ⟨1, by apply Complex.ext <;> simp [L, X, Y, c] <;> ring⟩

/-- The inverse has two pieces. -/
theorem hasPiecesOn_triSquare : HasPiecesOn 2 triSquare univ := by
  let X : ℂ →ᵃ[ℝ] ℝ := Complex.reLm.toAffineMap
  let Y : ℂ →ᵃ[ℝ] ℝ := Complex.imLm.toAffineMap
  let c : ℝ → ℂ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℂ
  refine ⟨![(c 1 - (2 : ℝ) • X).prod (c 1 - (4 : ℝ) • Y),
    (c 3 - (4 : ℝ) • X - (4 : ℝ) • Y).prod ((2 : ℝ) • X - c 1)], fun z _ => ?_⟩
  simp only [triSquare]
  split_ifs
  · exact ⟨0, by simp [X, Y, c]⟩
  · exact ⟨1, by simp [X, Y, c]⟩

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The disc of a triangle.** -/
theorem exists_triangleDisc {dart : ι → Set (V × V)} {hull : ι → Set V} {τ : ι} {a b d : V}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) {μ : V →ᵃ[ℝ] ℂ}
    (hμ : ∀ z, μ (triMap a b d z) = z) (hhull : hull τ = convexHull ℝ ({a, b, d} : Set V))
    (hdart : dart τ = {(a, b), (b, d), (d, a)}) :
    Nonempty (SpannedDisc dart hull {τ} 3 (2 * stepBound)) := by
  classical
  let σ : ℝ → ℝ := fun u => max (3 / 4 * u) (3 / 2 * u - 1 / 2)
  have hσK : HasPiecesOn (1 + 1) σ (Icc 0 1) := by
    refine ((HasPiecesOn.union ((hasPiecesOn_affine ((3 / 4 : ℝ) • AffineMap.id ℝ ℝ)
      {u | u ≤ 2 / 3}).congr fun u (hu : u ≤ 2 / 3) => ?_)
      ((hasPiecesOn_affine ((3 / 2 : ℝ) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (1 / 2 : ℝ))
        {u | 2 / 3 ≤ u}).congr fun u (hu : 2 / 3 ≤ u) => ?_)).mono_set fun u _ =>
          le_total u (2 / 3))
    · simp [σ]
      linarith
    · simp [σ]
      linarith
  obtain ⟨R, R', hR, hR', hR'R, hRR', hRn, hR'n, hRK, hR'K, hRθ⟩ :=
    exists_boundary_speed (c := 1 / 8) (σ := σ) ⟨by norm_num, by norm_num⟩ (by fun_prop)
      (fun u _ v _ h => max_lt (lt_of_lt_of_le (by linarith) (le_max_left _ _))
        (lt_of_lt_of_le (by linarith) (le_max_right _ _)))
      (by norm_num [σ]) (by norm_num [σ]) hσK
  have hle : coneBound (2 * 24 * (1 + 1)) ≤ stepBound := coneBound_le_stepBound (by norm_num)
  let sd : Fin 3 → V × V := ![(a, b), (b, d), (d, a)]
  have hsides : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
      triMap a b d (squareTri (R (side 3 k s))) = AffineMap.lineMap (sd k).1 (sd k).2 s := by
    intro k s hs
    rw [side, hRθ _ (sideArg_mem k hs)]
    have hσu : ∀ r, σ r = max (3 / 4 * r) (3 / 2 * r - 1 / 2) := fun r => rfl
    fin_cases k
    · show triMap a b d (squareTri (perimeter (σ ((((0 : ℕ) : ℝ) + s) / (3 : ℕ)) + 1 / 8))) =
        AffineMap.lineMap a b s
      have e : σ ((((0 : ℕ) : ℝ) + s) / (3 : ℕ)) + 1 / 8 = 1 / 8 + s / 4 := by
        rw [hσu, max_eq_left (by push_cast; linarith [hs.2])]; push_cast; ring
      have p : perimeter (1 / 8 + s / 4) = (1 - 2 * s, 1) := by
        obtain ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ :=
          perimeter_cases (u := 1 / 8 + s / 4) (by linarith [hs.1]) (by linarith [hs.2]) <;>
          rw [e] <;> ext <;> simp only [] <;> linarith [hs.1, hs.2]
      rw [e, p, squareTri, if_pos (by simp only []; linarith [hs.2]), ← triMap_ofReal a b d]
      congr 1
      apply Complex.ext <;> simp
    · show triMap a b d (squareTri (perimeter (σ ((((1 : ℕ) : ℝ) + s) / (3 : ℕ)) + 1 / 8))) =
        AffineMap.lineMap b d s
      have e : σ ((((1 : ℕ) : ℝ) + s) / (3 : ℕ)) + 1 / 8 = 3 / 8 + s / 4 := by
        rw [hσu, max_eq_left (by push_cast; linarith [hs.2])]; push_cast; ring
      have p : perimeter (3 / 8 + s / 4) = (-1, 1 - 2 * s) := by
        obtain ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ :=
          perimeter_cases (u := 3 / 8 + s / 4) (by linarith [hs.1]) (by linarith [hs.2]) <;>
          rw [e] <;> ext <;> simp only [] <;> linarith [hs.1, hs.2]
      rw [e, p, squareTri, ← triMap_second_side a]
      congr 1
      split_ifs with h <;> simp only [] at h <;> apply Complex.ext <;> simp <;> linarith [hs.1]
    · show triMap a b d (squareTri (perimeter (σ ((((2 : ℕ) : ℝ) + s) / (3 : ℕ)) + 1 / 8))) =
        AffineMap.lineMap d a s
      have e : σ ((((2 : ℕ) : ℝ) + s) / (3 : ℕ)) + 1 / 8 = 5 / 8 + s / 2 := by
        rw [hσu, max_eq_right (by push_cast; linarith [hs.1])]; push_cast; ring
      have p : s ≤ 1 / 2 ∧ perimeter (5 / 8 + s / 2) = (4 * s - 1, -1) ∨
          1 / 2 ≤ s ∧ perimeter (5 / 8 + s / 2) = (1, 4 * s - 3) := by
        rcases lt_or_ge s (3 / 4) with hlt | hge
        · rcases le_total s (1 / 2) with h2 | h2
          · left
            refine ⟨h2, ?_⟩
            obtain ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ :=
              perimeter_cases (u := 5 / 8 + s / 2) (by linarith [hs.1]) (by linarith) <;>
              rw [e] <;> ext <;> simp only [] <;> linarith [hs.1]
          · right
            refine ⟨h2, ?_⟩
            obtain ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ :=
              perimeter_cases (u := 5 / 8 + s / 2) (by linarith [hs.1]) (by linarith) <;>
              rw [e] <;> ext <;> simp only [] <;> linarith [hs.1]
        · refine .inr ⟨by linarith, ?_⟩
          rw [show 5 / 8 + s / 2 = s / 2 - 3 / 8 + ((1 : ℤ) : ℝ) by push_cast; ring,
            perimeter_add_intCast]
          obtain ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ :=
            perimeter_cases (u := s / 2 - 3 / 8) (by linarith) (by linarith [hs.2]) <;>
            rw [e] <;> ext <;> simp only [] <;> linarith [hs.2]
      rw [e, squareTri, ← triMap_third_side a b]
      congr 1
      rcases p with ⟨h2, p⟩ | ⟨h2, p⟩ <;> rw [p] <;>
        split_ifs with h <;> simp only [] at h <;> apply Complex.ext <;> simp <;> linarith
  have hball : MapsTo R (closedBall 0 1) (closedBall 0 1) := fun y hy => by simpa [hRn] using hy
  have hinj : ∀ {x}, x ∈ hull τ → ∃ z ∈ planeTriangle, triMap a b d z = x ∧ μ x = z := fun hx => by
    rw [hhull, ← image_triMap] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, hz, rfl, hμ z⟩
  have hd : ∀ {e}, e ∈ dart τ ↔ e ∈ range sd := fun {e} => by
    rw [hdart]
    simp [sd, Matrix.range_cons, Matrix.range_empty]
    tauto
  refine ⟨{
    sideDart := sd
    map := fun y => triMap a b d (squareTri (R y))
    emb := fun _ x => R' (triSquare (μ x))
    glued := ∅
    injective_sideDart := fun p q h => by
      fin_cases p <;> fin_cases q <;> first | rfl | (simp [sd, hab, had, hbd, hab.symm, had.symm,
        hbd.symm] at h)
    sideDart_notMem := fun _ => notMem_empty _
    glued_swap := fun _ h => h.elim
    dart_iff := fun e => by simp only [mem_singleton_iff, exists_eq_left, hd, mem_empty_iff_false,
      false_or]
    continuousOn_map := ((triMap a b d).continuous_of_finiteDimensional.comp
      (continuous_squareTri.comp hR)).continuousOn
    hasPiecesOn_map := ((((hasPiecesOn_affine (triMap a b d) univ).comp (hasPiecesOn_squareTri.comp
      hRK (mapsTo_univ _ _)) (mapsTo_univ _ _)).mono_set (subset_univ _)).congr fun y _ => rfl).mono
        (by rw [one_mul]; gcongr)
    hasPiecesOn_emb := fun _ _ => (((hR'K.comp (hasPiecesOn_triSquare.comp
      (hasPiecesOn_affine μ univ) (mapsTo_univ _ _)) (mapsTo_univ _ _)).mono_set
        (subset_univ _)).congr fun x _ => rfl).mono (by rw [mul_one, Nat.mul_comm]; gcongr)
    emb_mem := fun τ' hτ' x hx => by
      rw [mem_singleton_iff.1 hτ'] at hx
      obtain ⟨z, hz, -, e⟩ := hinj hx
      rw [hR'n, e]
      exact norm_triSquare_le hz
    map_emb := fun τ' hτ' x hx => by
      rw [mem_singleton_iff.1 hτ'] at hx
      obtain ⟨z, -, rfl, e⟩ := hinj hx
      rw [hRR', squareTri_triSquare, e]
    exists_emb := fun z hz => ⟨τ, rfl,
      hhull ▸ triMap_mem a b d (squareTri_mem (mem_closedBall_zero_iff.1 (hball hz))),
      by rw [hμ, triSquare_squareTri, hR'R]⟩
    emb_side := fun k τ' _ _ s hs => by
      rw [← hsides k s hs, hμ, triSquare_squareTri, hR'R]
    emb_glued := fun _ _ _ _ _ _ _ h => h.elim }⟩

end LowDimensionalTopology.Tower
