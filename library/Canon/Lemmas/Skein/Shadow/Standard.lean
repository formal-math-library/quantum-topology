/-
Standard position of a diagram of bands modulo the lattice at a crossing.
-/
import Canon.Lemmas.Skein.Shadow.FieldBand
import Canon.Lemmas.Skein.Shadow.HeightMap
import Canon.Lemmas.Skein.Shadow.StraightAt
import Canon.Lemmas.Skein.Shadow.WindowField

/-!
# Standard position at a crossing

A diagram upstairs (`Skein.Shadow.IsDiagram`) with a crossing is isotopic to a diagram with the
same number of crossings which is in standard position at a crossing
(`Skein.Shadow.IsStandardAt`): in an affine chart of `ℝ³` whose first two axes are horizontal,
the bands of the diagram are the two bands of the standard crossing.

The diagram is first made straight at the crossing (`Skein.Shadow.exists_isStraightAt`).  Then
the bands are replaced by the thin bands along a field of horizontal vectors which is constant,
equal to plus or minus the velocity of the other core, near the two points of the crossing
(`Skein.Shadow.IsStraightAt.exists_windowField`, `Skein.Shadow.fieldBand`): in the shadow these
are the bands of the standard crossing of the chart whose scale is four times the width.  At
last a map of `ℝ³` which is affine on every vertical line moves the heights of the two strands
to the two hills of the standard crossing (`Skein.Shadow.exists_heightData`).

## Main results

* `Skein.Shadow.IsStraightAt.eq_first_or_second`: the points of the cores over the parallelogram
  of a straight crossing are the points of the two straight pieces.
* `Skein.Shadow.IsStraightAt.exists_symm`: the two cores of a straight crossing can be exchanged.
* `Skein.Shadow.IsStraightAt.exists_isStandardAt`: a diagram which is straight at a crossing is
  isotopic to a diagram in standard position at this crossing.
* `Skein.Shadow.exists_isStandardAt`: a diagram with a crossing is isotopic to a diagram with the
  same number of crossings in standard position at a crossing.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace Shadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Standard

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {i₁ i₂ : Fin n} {s₁ s₂ : ℝ}
  {q₀ : EuclideanSpace ℝ (Fin 3)} {u v : ℝ × ℝ} {ρ : ℝ}

/-- Shifting the lengthwise parameter of a band modulo the lattice `ℤ² × 0` by an integer moves
the point by a vector with two integer coordinates and height zero. -/
theorem _root_.Skein.IsBandFamilyMod.exists_add_int_eq (hb : IsBandFamilyMod gridLattice b)
    (i : Fin n) (s t : ℝ) (k : ℤ) :
    ∃ m₁ m₂ : ℤ, b i (s + k, t) = b i (s, t) + !₂[(m₁ : ℝ), (m₂ : ℝ), 0] := by
  obtain ⟨⟨m₁, h1⟩, ⟨m₂, h2⟩, h3⟩ :=
    mem_gridLattice.1 (IsBandFamilyMod.add_int_sub_mem hb i s t k)
  refine ⟨m₁, m₂, ?_⟩
  simp only [PiLp.sub_apply] at h1 h2 h3
  ext j
  fin_cases j
  · simp
    linarith
  · simp
    linarith
  · simp
    linarith

/-- The shadow of a point of `ℝ³` with two integer coordinates and height zero. -/
theorem shadow_int (m₁ m₂ : ℤ) :
    shadow (!₂[(m₁ : ℝ), (m₂ : ℝ), 0] : EuclideanSpace ℝ (Fin 3)) = ((m₁ : ℝ), (m₂ : ℝ)) :=
  shadow_horizontal ((m₁ : ℝ), (m₂ : ℝ))

/-- The parallelogram of a diagram which is straight at a crossing is embedded modulo `ℤ²`, in
the coordinates of the two velocities. -/
theorem IsStraightAt.eq_of_smul_add_eq (hst : IsStraightAt b i₁ i₂ s₁ s₂ q₀ u v ρ)
    {a c a' c' : ℝ} (ha : |a| ≤ ρ) (hc : |c| ≤ ρ) (ha' : |a'| ≤ ρ) (hc' : |c'| ≤ ρ) {k l : ℤ}
    (h : a • u + c • v = a' • u + c' • v + ((k : ℝ), (l : ℝ))) : a = a' ∧ c = c' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  have := hst.injOn !₂[a, c, 0] !₂[a', c', 0] (by simpa using ha) (by simpa using hc)
    (by simpa using ha') (by simpa using hc') ⟨⟨k, ?_⟩, ⟨l, ?_⟩⟩
  · simpa using this
  · simp [skewChart]
    linarith
  · simp [skewChart]
    linarith

/-- The points of the cores of a diagram which is straight at a crossing whose shadows lie in
the parallelogram, modulo `ℤ²`, are the points of the two straight pieces. -/
theorem IsStraightAt.eq_first_or_second (hst : IsStraightAt b i₁ i₂ s₁ s₂ q₀ u v ρ)
    (hb : IsBandFamilyMod gridLattice b) {i : Fin n} {s a c : ℝ} (ha : |a| ≤ ρ) (hc : |c| ≤ ρ)
    {k l : ℤ} (h : shadow (b i (s, 0)) = shadow q₀ + a • u + c • v + ((k : ℝ), (l : ℝ))) :
    (i = i₁ ∧ c = 0 ∧ ∃ m : ℤ, s = s₁ + a + m) ∨ (i = i₂ ∧ a = 0 ∧ ∃ m : ℤ, s = s₂ + c + m) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [shadow_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h1 h2
  have hcol := hst.column i s !₂[a, c, 0] (by simpa using ha) (by simpa using hc)
    ⟨⟨k, by simp [skewChart]; linarith⟩, ⟨l, by simp [skewChart]; linarith⟩⟩
  have hρ := hst.pos.le
  rcases hcol with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
  · left
    obtain ⟨m₁, m₂, hper⟩ := hb.exists_add_int_eq i (s₁ + (s - s₁ - m)) 0 m
    have hs : s₁ + (s - s₁ - m) + m = s := by ring
    rw [hs] at hper
    have hfirst := hst.first (s - s₁ - m) hm
    rw [hper, map_add, shadow_int, hfirst] at h
    have := hst.eq_of_smul_add_eq (a := s - s₁ - m) (c := 0) (a' := a) (c' := c)
      (k := k - m₁) (l := l - m₂) hm (by simpa using hρ) ha hc (by
        have e1 := congrArg Prod.fst h
        have e2 := congrArg Prod.snd h
        simp only [shadow_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at e1 e2
        ext
        · simp
          linarith
        · simp
          linarith)
    exact ⟨rfl, this.2.symm, m, by linarith [this.1]⟩
  · right
    obtain ⟨m₁, m₂, hper⟩ := hb.exists_add_int_eq i (s₂ + (s - s₂ - m)) 0 m
    have hs : s₂ + (s - s₂ - m) + m = s := by ring
    rw [hs] at hper
    obtain ⟨n₁, n₂, hsec⟩ := hst.second
    have hsecond := hsec (s - s₂ - m) hm
    rw [hper, map_add, shadow_int, hsecond] at h
    have := hst.eq_of_smul_add_eq (a := 0) (c := s - s₂ - m) (a' := a) (c' := c)
      (k := k - m₁ - n₁) (l := l - m₂ - n₂) (by simpa using hρ) hm ha hc (by
        have e1 := congrArg Prod.fst h
        have e2 := congrArg Prod.snd h
        simp only [shadow_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at e1 e2
        ext
        · simp
          linarith
        · simp
          linarith)
    exact ⟨rfl, this.1.symm, m, by linarith [this.2]⟩

/-- A diagram which is straight at a crossing is straight at it with the two cores exchanged,
about a translate of the base point by a vector of the lattice. -/
theorem IsStraightAt.exists_symm (hst : IsStraightAt b i₁ i₂ s₁ s₂ q₀ u v ρ) :
    ∃ q₀' : EuclideanSpace ℝ (Fin 3), IsStraightAt b i₂ i₁ s₂ s₁ q₀' v u ρ := by
  obtain ⟨n₁, n₂, hsec⟩ := hst.second
  have hswap : ∀ p : EuclideanSpace ℝ (Fin 3),
      skewChart (q₀ + !₂[(n₁ : ℝ), (n₂ : ℝ), 0]) v u 1 p =
        skewChart q₀ u v 1 !₂[p 1, p 0, p 2] + !₂[(n₁ : ℝ), (n₂ : ℝ), 0] := by
    intro p
    ext j
    fin_cases j
    · simp [skewChart]
      ring
    · simp [skewChart]
      ring
    · simp [skewChart]
  refine ⟨q₀ + !₂[(n₁ : ℝ), (n₂ : ℝ), 0], hst.pos, ?_, fun τ hτ => ?_, ⟨-n₁, -n₂, fun τ hτ => ?_⟩,
    hst.height.symm, fun p q hp0 hp1 hq0 hq1 hsame => ?_, fun i s p hp0 hp1 hsame => ?_⟩
  · have h := hst.det_ne
    simp only [det] at h ⊢
    intro h0
    exact h (by linarith)
  · rw [hsec τ hτ, map_add, shadow_int]
    abel
  · rw [hst.first τ hτ, map_add, shadow_int]
    ext
    · simp
      ring
    · simp
      ring
  · rw [hswap, hswap] at hsame
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := hsame
    have := hst.injOn !₂[p 1, p 0, p 2] !₂[q 1, q 0, q 2] (by simpa using hp1)
      (by simpa using hp0) (by simpa using hq1) (by simpa using hq0)
      ⟨⟨a, by simpa using ha⟩, ⟨c, by simpa using hc⟩⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact ⟨by simpa using this.2, by simpa using this.1⟩
  · rw [hswap] at hsame
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := hsame
    have := hst.column i s !₂[p 1, p 0, p 2] (by simpa using hp1) (by simpa using hp0)
      ⟨⟨a + n₁, by
        simp only [PiLp.add_apply] at ha
        simp at ha ⊢
        linarith⟩, ⟨c + n₂, by
        simp only [PiLp.add_apply] at hc
        simp at hc ⊢
        linarith⟩⟩
    exact this.symm

/-- **Standard position from a straight crossing, first strand over.**  A diagram which is
straight at a crossing, with the first core above the second, is isotopic to a diagram with the
same number of crossings which is in standard position at this crossing. -/
theorem IsStraightAt.exists_isStandardAt_of_lt [T2Space M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) (hb : IsDiagram b)
    (hst : IsStraightAt b i₁ i₂ s₁ s₂ q₀ u v ρ) (hlt : b i₂ (s₂, 0) 2 < b i₁ (s₁, 0) 2) :
    ∃ (b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (hb' : IsDiagram b')
      (q₀' : EuclideanSpace ℝ (Fin 3)) (u' v' : ℝ × ℝ) (η : ℝ), IsStandardAt b' q₀' u' v' η ∧
      (hπ.link hb.isBandFamilyMod).IsotopicB (hπ.link hb'.isBandFamilyMod) ∧
      (crossingSet fun i s => b' i (s, 0)).ncard = (crossingSet fun i s => b i (s, 0)).ncard := by
  obtain ⟨W, e₁, e₂, ρ', K, hρ', hρ'ρ, he₁, he₂, hWs, hWp, hside, hW₁, hW₂, hWK⟩ :=
    hst.exists_windowField hb
  have hB := hb.isBandFamilyMod
  obtain ⟨ε, hε, hthin⟩ := exists_pos_forall_isDiagram_fieldBand hB hb.regular hWs hWp
    (fun i s h0 => by
      have := hside i s
      rw [h0, zero_mul] at this
      exact lt_irrefl _ this)
  obtain ⟨n₁, n₂, hsec⟩ := hst.second
  -- the heights of the two strands
  have hsm : ∀ (i : Fin n) (s₀ : ℝ), ContDiff ℝ ∞ fun τ : ℝ => b i (s₀ + τ, 0) 2 := fun i s₀ =>
    contDiff_euclidean.1 ((hB.1 i).comp ((contDiff_const.add contDiff_id).prodMk contDiff_const)) 2
  obtain ⟨l₀, hl₀, hheight⟩ := exists_heightData hst.det_ne (shadow q₀) (hsm i₁ s₁) (hsm i₂ s₂)
    (by simpa using hlt)
  -- the scale of the chart
  set C : ℝ := 3 + |K| / 4 with hC
  have hCpos : 0 < C := by positivity
  set l : ℝ := min l₀ (min (4 * ε) (ρ' / C)) with hl
  have hlpos : 0 < l := lt_min hl₀ (lt_min (by positivity) (div_pos hρ' hCpos))
  have hll₀ : l ≤ l₀ := min_le_left _ _
  have hlε : l / 4 ≤ ε := by
    have : l ≤ 4 * ε := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hlC : C * l ≤ ρ' := by
    have : l ≤ ρ' / C := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hCpos] at this
    linarith
  have h3l : 3 * l ≤ ρ' := by
    have := abs_nonneg K
    nlinarith
  have hl4 : l / 4 ≤ ρ' := by linarith
  have hD : IsDiagram (fieldBand b W (l / 4)) := hthin (l / 4) (by positivity) hlε
  obtain ⟨α, β, hfib, hover, hunder⟩ := hheight l hlpos hll₀
  -- the sign of the chart
  obtain ⟨δ, hδ, hδdet⟩ : ∃ δ : ℝ, |δ| = 1 ∧ 0 < δ * det u v := by
    rcases lt_or_gt_of_ne hst.det_ne with h | h
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  have hsq : ∀ e : ℝ, |e| = 1 → e * e = 1 := fun e he => by
    rw [← abs_mul_abs_self, he, mul_one]
  have hδδ : δ * δ = 1 := hsq δ hδ
  have he₁e₁ : e₁ * e₁ = 1 := hsq e₁ he₁
  have he₂e₂ : e₂ * e₂ = 1 := hsq e₂ he₂
  have hhillδ : ∀ x : ℝ, hill (δ * x) = hill x := fun x => by
    have h : δ * x * (δ * x) = x * x := by
      rw [mul_mul_mul_comm, hδδ, one_mul]
    simp [hill, h]
  have hhill1 : ∀ x : ℝ, |hill x| ≤ 1 := fun x => by
    rw [hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  -- the new diagram
  set b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i p =>
    fibreMap id α β (fieldBand b W (l / 4) i p) with hb'def
  have hb' : IsDiagram b' := hfib.isDiagram hD
  have hB' := hb'.isBandFamilyMod
  -- the shadow and the height of the new bands
  have hS : ∀ i s t, shadow (b' i (s, t)) = shadow (b i (s, 0)) + (l / 4 * t) • W i s := by
    intro i s t
    simp only [hb'def, shadow_fibreMap, id, fieldBand, map_add, map_smul, shadow_horizontal]
  have hZ : ∀ i s t, b' i (s, t) 2 = α (shadow (b i (s, 0)) + (l / 4 * t) • W i s) * b i (s, 0) 2 +
      β (shadow (b i (s, 0)) + (l / 4 * t) • W i s) := by
    intro i s t
    have e : fieldBand b W (l / 4) i (s, t) 2 = b i (s, 0) 2 := by simp [fieldBand]
    have e' : shadow (fieldBand b W (l / 4) i (s, t)) =
        shadow (b i (s, 0)) + (l / 4 * t) • W i s := by
      simp only [fieldBand, map_add, map_smul, shadow_horizontal]
    simp only [hb'def, fibreMap_apply_two, e, e']
  -- the over strand in its window
  have hO : ∀ τ t : ℝ, |τ| ≤ 3 * l → |t| ≤ 1 →
      shadow (b' i₁ (s₁ + τ, t)) = shadow q₀ + τ • u + (l / 4 * t * e₁) • v ∧
        b' i₁ (s₁ + τ, t) 2 = hill (τ / l) := by
    intro τ t hτ ht
    have hτ' : |τ| ≤ ρ' := hτ.trans h3l
    have hc : |l / 4 * t * e₁| ≤ l / 4 := by
      rw [abs_mul, abs_mul, he₁, mul_one, abs_of_pos (by positivity : (0 : ℝ) < l / 4)]
      exact mul_le_of_le_one_right (by positivity) ht
    have e : shadow (b i₁ (s₁ + τ, 0)) + (l / 4 * t) • W i₁ (s₁ + τ) =
        shadow q₀ + τ • u + (l / 4 * t * e₁) • v := by
      rw [hst.first τ (hτ'.trans hρ'ρ), hW₁ τ hτ', smul_smul]
    refine ⟨by rw [hS, e], ?_⟩
    rw [hZ, e]
    exact hover τ (l / 4 * t * e₁) hτ hc
  -- the under strand in its window
  have hU : ∀ τ t : ℝ, |τ| ≤ 3 * l → |t| ≤ 1 →
      shadow (b' i₂ (s₂ + τ, t)) =
          shadow q₀ + (l / 4 * t * e₂) • u + τ • v + ((n₁ : ℝ), (n₂ : ℝ)) ∧
        b' i₂ (s₂ + τ, t) 2 = -hill (τ / l) := by
    intro τ t hτ ht
    have hτ' : |τ| ≤ ρ' := hτ.trans h3l
    have hc : |l / 4 * t * e₂| ≤ l / 4 := by
      rw [abs_mul, abs_mul, he₂, mul_one, abs_of_pos (by positivity : (0 : ℝ) < l / 4)]
      exact mul_le_of_le_one_right (by positivity) ht
    have e : shadow (b i₂ (s₂ + τ, 0)) + (l / 4 * t) • W i₂ (s₂ + τ) =
        shadow q₀ + (l / 4 * t * e₂) • u + τ • v + ((n₁ : ℝ), (n₂ : ℝ)) := by
      rw [hsec τ (hτ'.trans hρ'ρ), hW₂ τ hτ', smul_smul]
      abel
    refine ⟨by rw [hS, e], ?_⟩
    rw [hZ, e, hfib.periodic_scale, hfib.periodic_shift]
    exact hunder (l / 4 * t * e₂) τ hc hτ
  -- the chart
  set q₀' : EuclideanSpace ℝ (Fin 3) := !₂[q₀ 0, q₀ 1, 0] with hq₀'
  have hΦs : ∀ p : EuclideanSpace ℝ (Fin 3), shadow (skewChart q₀' (l • u) ((δ * l) • v) 1 p) =
      shadow q₀ + (l * p 0) • u + (δ * l * p 1) • v := by
    intro p
    ext
    · simp [skewChart, hq₀']
      ring
    · simp [skewChart, hq₀']
      ring
  have hΦz : ∀ p : EuclideanSpace ℝ (Fin 3), skewChart q₀' (l • u) ((δ * l) • v) 1 p 2 = p 2 := by
    intro p
    simp [skewChart, hq₀']
  have hover0 : ∀ t s : ℝ, overStrip (t, s) 0 = t := fun t s => by simp [overStrip]
  have hover1 : ∀ t s : ℝ, overStrip (t, s) 1 = s / 4 := fun t s => by simp [overStrip]
  have hover2 : ∀ t s : ℝ, overStrip (t, s) 2 = hill t := fun t s => by simp [overStrip]
  have hunder0 : ∀ t s : ℝ, underStrip (t, s) 0 = s / 4 := fun t s => by simp [underStrip]
  have hunder1 : ∀ t s : ℝ, underStrip (t, s) 1 = t := fun t s => by simp [underStrip]
  have hunder2 : ∀ t s : ℝ, underStrip (t, s) 2 = -hill t := fun t s => by simp [underStrip]
  -- the two bands of the crossing are pieces of the new bands
  have hEO : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' i₁ (s₁ + l * t, δ * e₁ * s) =
        skewChart q₀' (l • u) ((δ * l) • v) 1 (overStrip (t, s)) := by
    intro t ht s hs
    have hτ : |l * t| ≤ 3 * l := by
      rw [abs_mul, abs_of_pos hlpos, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ht) hlpos.le
    have ht' : |δ * e₁ * s| ≤ 1 := by
      rw [abs_mul, abs_mul, hδ, he₁, one_mul, one_mul]
      exact abs_le.2 hs
    obtain ⟨h1, h2⟩ := hO (l * t) (δ * e₁ * s) hτ ht'
    refine eq_of_shadow_eq_of_apply_two_eq ?_ ?_
    · have e : l / 4 * (δ * e₁ * s) * e₁ = δ * l * (s / 4) := by
        linear_combination (δ * l * s / 4) * he₁e₁
      rw [h1, hΦs, hover0, hover1, e]
    · rw [h2, hΦz, hover2, mul_div_cancel_left₀ _ hlpos.ne']
  have hEU : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' i₂ (s₂ + δ * l * t, e₂ * s) =
        skewChart q₀' (l • u) ((δ * l) • v) 1 (underStrip (t, s)) +
          !₂[(n₁ : ℝ), (n₂ : ℝ), 0] := by
    intro t ht s hs
    have hτ : |δ * l * t| ≤ 3 * l := by
      rw [abs_mul, abs_mul, hδ, one_mul, abs_of_pos hlpos, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ht) hlpos.le
    have ht' : |e₂ * s| ≤ 1 := by
      rw [abs_mul, he₂, one_mul]
      exact abs_le.2 hs
    obtain ⟨h1, h2⟩ := hU (δ * l * t) (e₂ * s) hτ ht'
    refine eq_of_shadow_eq_of_apply_two_eq ?_ ?_
    · have e : l / 4 * (e₂ * s) * e₂ = l * (s / 4) := by
        linear_combination (l * s / 4) * he₂e₂
      rw [h1, map_add, shadow_int, hΦs, hunder0, hunder1, e]
    · have e : δ * l * t / l = δ * t := by field_simp
      rw [h2, e, hhillδ]
      simp [hΦz, hunder2]
  -- bounds
  have hint : ∀ m₁ m₂ : ℤ, (!₂[(m₁ : ℝ), (m₂ : ℝ), 0] : EuclideanSpace ℝ (Fin 3)) ∈ gridLattice :=
    fun m₁ m₂ => mem_gridLattice.2 ⟨⟨m₁, by simp⟩, ⟨m₂, by simp⟩, by simp⟩
  have hWint : ∀ (i : Fin n) (s : ℝ) (k : ℤ), W i (s + k) = W i s := fun i s k => by
    have := (show Function.Periodic (W i) 1 from hWp i).int_mul k s
    simpa using this
  have hbd3 : ∀ x : ℝ, |x| ≤ 3 → |l * x| ≤ 3 * l := fun x hx => by
    rw [abs_mul, abs_of_pos hlpos, mul_comm]
    exact mul_le_mul_of_nonneg_right hx hlpos.le
  have hbd3' : ∀ x : ℝ, |x| ≤ 3 → |δ * l * x| ≤ 3 * l := fun x hx => by
    rw [abs_mul, abs_mul, hδ, one_mul, abs_of_pos hlpos, mul_comm]
    exact mul_le_mul_of_nonneg_right hx hlpos.le
  have hbdC : ∀ x y z : ℝ, |x| ≤ 3 * l → |y| ≤ 1 → |z| ≤ K → |x - l / 4 * y * z| ≤ ρ' := by
    intro x y z hx hy hz
    have hz' : |z| ≤ |K| := hz.trans (le_abs_self K)
    have h2 : |l / 4 * y * z| ≤ l / 4 * |K| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < l / 4), mul_assoc]
      have : |y| * |z| ≤ 1 * |K| := mul_le_mul hy hz' (abs_nonneg z) zero_le_one
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc |x - l / 4 * y * z| ≤ |x| + |l / 4 * y * z| := abs_sub _ _
      _ ≤ 3 * l + l / 4 * |K| := add_le_add hx h2
      _ = C * l := by rw [hC]; ring
      _ ≤ ρ' := hlC
  have hquarter : ∀ (e t : ℝ), |e| = 1 → |t| ≤ 1 → |l / 4 * t * e| ≤ ρ := fun e t he ht => by
    rw [abs_mul, abs_mul, he, mul_one, abs_of_pos (by positivity : (0 : ℝ) < l / 4)]
    have : l / 4 * |t| ≤ l / 4 * 1 := mul_le_mul_of_nonneg_left ht (by positivity)
    linarith
  have hballO : ∀ t s : ℝ, |t| ≤ 3 → |s| ≤ 1 → overStrip (t, s) ∈ standardBall := by
    intro t s ht hs j
    fin_cases j
    · simpa [hover0] using ht
    · show |overStrip (t, s) 1| ≤ 3
      rw [hover1, abs_div]
      norm_num
      linarith
    · show |overStrip (t, s) 2| ≤ 3
      rw [hover2]
      exact (hhill1 t).trans (by norm_num)
  have hballU : ∀ t s : ℝ, |t| ≤ 3 → |s| ≤ 1 → underStrip (t, s) ∈ standardBall := by
    intro t s ht hs j
    fin_cases j
    · show |underStrip (t, s) 0| ≤ 3
      rw [hunder0, abs_div]
      norm_num
      linarith
    · simpa [hunder1] using ht
    · show |underStrip (t, s) 2| ≤ 3
      rw [hunder2, abs_neg]
      exact (hhill1 t).trans (by norm_num)
  have h3ρ : 3 * l ≤ ρ := h3l.trans hρ'ρ
  refine ⟨b', hb', q₀', l • u, (δ * l) • v, 1, ⟨?_, one_pos, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- the chart is positively oriented
    have e : det (l • u) ((δ * l) • v) = l * l * (δ * det u v) := by
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e]
    positivity
  · -- the chart is injective modulo the lattice
    intro p hp q hq hmem
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩, h2⟩ := mem_gridLattice.1 hmem
    simp only [PiLp.sub_apply] at ha hc h2
    have e3 : shadow (skewChart q₀' (l • u) ((δ * l) • v) 1 p) =
        shadow (skewChart q₀' (l • u) ((δ * l) • v) 1 q) + ((a : ℝ), (c : ℝ)) := by
      ext
      · simp only [shadow_apply, Prod.fst_add]
        linarith
      · simp only [shadow_apply, Prod.snd_add]
        linarith
    rw [hΦs, hΦs] at e3
    have hsh : (l * p 0) • u + (δ * l * p 1) • v =
        (l * q 0) • u + (δ * l * q 1) • v + ((a : ℝ), (c : ℝ)) := by
      refine add_left_cancel (a := shadow q₀) ?_
      simpa [add_assoc] using e3
    obtain ⟨h0, h1⟩ := hst.eq_of_smul_add_eq ((hbd3 _ (hp 0)).trans h3ρ)
      ((hbd3' _ (hp 1)).trans h3ρ) ((hbd3 _ (hq 0)).trans h3ρ) ((hbd3' _ (hq 1)).trans h3ρ) hsh
    rw [hΦz, hΦz] at h2
    have hδl : δ * l ≠ 0 := mul_ne_zero (fun h => by simp [h] at hδ) hlpos.ne'
    ext j
    fin_cases j
    · exact mul_left_cancel₀ hlpos.ne' h0
    · exact mul_left_cancel₀ hδl h1
    · exact sub_eq_zero.1 h2
  · -- the upper band
    refine ⟨i₁, s₁, l, δ * e₁, hlpos.ne', by rw [abs_mul, hδ, he₁, one_mul], fun t ht s hs => ?_⟩
    rw [hEO t ht s hs, sub_self]
    exact gridLattice.zero_mem
  · -- the lower band
    refine ⟨i₂, s₂, δ * l, e₂, mul_ne_zero (fun h => by simp [h] at hδ) hlpos.ne', he₂,
      fun t ht s hs => ?_⟩
    rw [hEU t ht s hs, add_sub_cancel_left]
    exact hint n₁ n₂
  · -- in the chart cube the bands are the standard crossing
    ext y
    constructor
    · rintro ⟨⟨g, hg, i, s, t, ht, hy⟩, p, hp, rfl⟩
      obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩, hg2⟩ := mem_gridLattice.1 hg
      have hgs : shadow g = ((k : ℝ), (k' : ℝ)) := by
        rw [shadow_apply, hk, hk']
      have hsh : shadow (b' i (s, t)) =
          shadow q₀ + (l * p 0) • u + (δ * l * p 1) • v + ((k : ℝ), (k' : ℝ)) := by
        rw [hy, map_add, hΦs, hgs]
      have hz : b' i (s, t) 2 = p 2 := by
        rw [hy, PiLp.add_apply, hΦz, hg2, add_zero]
      obtain ⟨a, c, ha, hc, hWac⟩ := hWK i s
      have hcore : shadow (b i (s, 0)) = shadow q₀ + (l * p 0 - l / 4 * t * a) • u +
          (δ * l * p 1 - l / 4 * t * c) • v + ((k : ℝ), (k' : ℝ)) := by
        have h := hS i s t
        rw [hsh, hWac] at h
        have e1 := congrArg Prod.fst h
        have e2 := congrArg Prod.snd h
        simp only [shadow_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at e1 e2
        ext
        · simp only [shadow_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          linarith
        · simp only [shadow_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          linarith
      have hA : |l * p 0 - l / 4 * t * a| ≤ ρ' := hbdC _ _ _ (hbd3 _ (hp 0)) ht ha
      have hC' : |δ * l * p 1 - l / 4 * t * c| ≤ ρ' := hbdC _ _ _ (hbd3' _ (hp 1)) ht hc
      rcases hst.eq_first_or_second hB (hA.trans hρ'ρ) (hC'.trans hρ'ρ) hcore
        with ⟨rfl, -, m, hm⟩ | ⟨rfl, -, m, hm⟩
      · -- a point of the upper band
        set τ : ℝ := l * p 0 - l / 4 * t * a with hτ
        have hWis : W i s = e₁ • v := by rw [hm, hWint, hW₁ τ hA]
        obtain ⟨m₁, m₂, hper⟩ := hB.exists_add_int_eq i (s₁ + τ) 0 m
        rw [← hm] at hper
        have hsh2 : shadow (b' i (s, t)) =
            shadow q₀ + τ • u + (l / 4 * t * e₁) • v + ((m₁ : ℝ), (m₂ : ℝ)) := by
          rw [hS, hper, map_add, shadow_int, hst.first τ (hA.trans hρ'ρ), hWis, smul_smul]
          abel
        rw [hsh] at hsh2
        obtain ⟨h0, h1⟩ := hst.eq_of_smul_add_eq (k := m₁ - k) (l := m₂ - k')
          ((hbd3 _ (hp 0)).trans h3ρ) ((hbd3' _ (hp 1)).trans h3ρ) (hA.trans hρ'ρ)
          (hquarter e₁ t he₁ ht) (by
            have e1 := congrArg Prod.fst hsh2
            have e2 := congrArg Prod.snd hsh2
            simp only [shadow_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] at e1 e2
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Int.cast_sub]
              linarith
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Int.cast_sub]
              linarith)
        have hp1 : p 1 = δ * e₁ * t / 4 :=
          mul_left_cancel₀ hlpos.ne' (by linear_combination (-(l * p 1)) * hδδ + δ * h1)
        have hp1' : |p 1| ≤ 1 / 4 := by
          rw [hp1, abs_div, abs_mul, abs_mul, hδ, he₁, one_mul, one_mul]
          norm_num
          linarith
        obtain ⟨m₁', m₂', hper'⟩ := hB'.exists_add_int_eq i (s₁ + τ) t m
        rw [← hm] at hper'
        have hτ3 : |τ| ≤ 3 * l := by
          rw [← h0]
          exact hbd3 _ (hp 0)
        have hheight : p 2 = hill (p 0) := by
          rw [← hz, hper', PiLp.add_apply, (hO τ t hτ3 ht).2, ← h0,
            mul_div_cancel_left₀ _ hlpos.ne']
          simp
        exact ⟨p, ⟨Or.inl ⟨hp1', hheight⟩, hp⟩, rfl⟩
      · -- a point of the lower band
        set τ : ℝ := δ * l * p 1 - l / 4 * t * c with hτ
        have hWis : W i s = e₂ • u := by rw [hm, hWint, hW₂ τ hC']
        obtain ⟨m₁, m₂, hper⟩ := hB.exists_add_int_eq i (s₂ + τ) 0 m
        rw [← hm] at hper
        have hsh2 : shadow (b' i (s, t)) = shadow q₀ + (l / 4 * t * e₂) • u + τ • v +
            (((n₁ + m₁ : ℤ) : ℝ), ((n₂ + m₂ : ℤ) : ℝ)) := by
          rw [hS, hper, map_add, shadow_int, hsec τ (hC'.trans hρ'ρ), hWis, smul_smul]
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Int.cast_add]
            ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Int.cast_add]
            ring
        rw [hsh] at hsh2
        obtain ⟨h0, h1⟩ := hst.eq_of_smul_add_eq (k := n₁ + m₁ - k) (l := n₂ + m₂ - k')
          ((hbd3 _ (hp 0)).trans h3ρ) ((hbd3' _ (hp 1)).trans h3ρ) (hquarter e₂ t he₂ ht)
          (hC'.trans hρ'ρ) (by
            have e1 := congrArg Prod.fst hsh2
            have e2 := congrArg Prod.snd hsh2
            simp only [shadow_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] at e1 e2
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Int.cast_sub]
              linarith
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Int.cast_sub]
              linarith)
        have hp0 : p 0 = e₂ * t / 4 :=
          mul_left_cancel₀ hlpos.ne' (by linear_combination h0)
        have hp0' : |p 0| ≤ 1 / 4 := by
          rw [hp0, abs_div, abs_mul, he₂, one_mul]
          norm_num
          linarith
        obtain ⟨m₁', m₂', hper'⟩ := hB'.exists_add_int_eq i (s₂ + τ) t m
        rw [← hm] at hper'
        have hτ3 : |τ| ≤ 3 * l := by
          rw [← h1]
          exact hbd3' _ (hp 1)
        have hheight : p 2 = -hill (p 1) := by
          have e : δ * l * p 1 / l = δ * p 1 := by field_simp
          rw [← hz, hper', PiLp.add_apply, (hU τ t hτ3 ht).2, ← h1, e, hhillδ]
          simp
        exact ⟨p, ⟨Or.inr ⟨hp0', hheight⟩, hp⟩, rfl⟩
    · rintro ⟨p, ⟨hpT, hpB⟩, rfl⟩
      refine ⟨?_, p, hpB, rfl⟩
      rcases hpT with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hp' : overStrip (p 0, 4 * p 1) = p := by
          ext j
          fin_cases j
          · exact hover0 _ _
          · show overStrip (p 0, 4 * p 1) 1 = p 1
            rw [hover1, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
          · show overStrip (p 0, 4 * p 1) 2 = p 2
            rw [hover2, h2]
        have h4 : |4 * p 1| ≤ 1 := by
          rw [abs_mul]
          norm_num
          linarith
        have h := hEO (p 0) (abs_le.1 (hpB 0)) (4 * p 1) (abs_le.1 h4)
        rw [hp'] at h
        refine subset_saturation _ _ ⟨i₁, _, _, ?_, h⟩
        rw [abs_mul, abs_mul, hδ, he₁, one_mul, one_mul]
        exact h4
      · have hp' : underStrip (p 1, 4 * p 0) = p := by
          ext j
          fin_cases j
          · show underStrip (p 1, 4 * p 0) 0 = p 0
            rw [hunder0, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
          · exact hunder1 _ _
          · show underStrip (p 1, 4 * p 0) 2 = p 2
            rw [hunder2, h2]
        have h4 : |4 * p 0| ≤ 1 := by
          rw [abs_mul]
          norm_num
          linarith
        have h := hEU (p 1) (abs_le.1 (hpB 1)) (4 * p 0) (abs_le.1 h4)
        rw [hp'] at h
        refine ⟨!₂[(n₁ : ℝ), (n₂ : ℝ), 0], hint n₁ n₂, i₂, _, _, ?_, h⟩
        rw [abs_mul, he₂, one_mul]
        exact h4
  · -- the column
    rintro i s ⟨p, hp, hsame⟩
    obtain ⟨k, k', hkk⟩ := sameShadow_iff.1 hsame
    have hs0 : shadow (b' i (s, 0)) = shadow (b i (s, 0)) := by
      rw [hS]
      simp
    rw [hs0, hΦs] at hkk
    rcases hst.eq_first_or_second hB ((hbd3 _ (hp 0)).trans h3ρ) ((hbd3' _ (hp 1)).trans h3ρ) hkk
      with ⟨rfl, -, m, hm⟩ | ⟨rfl, -, m, hm⟩
    · obtain ⟨m₁, m₂, hper⟩ := hB'.exists_add_int_eq i (s₁ + l * p 0) 0 m
      rw [← hm] at hper
      have h := hEO (p 0) (abs_le.1 (hp 0)) 0 (by simp)
      rw [mul_zero] at h
      refine ⟨-!₂[(m₁ : ℝ), (m₂ : ℝ), 0], gridLattice.neg_mem (hint m₁ m₂), overStrip (p 0, 0),
        hballO _ _ (hp 0) (by simp), ?_⟩
      rw [hper, h]
      abel
    · obtain ⟨m₁, m₂, hper⟩ := hB'.exists_add_int_eq i (s₂ + δ * l * p 1) 0 m
      rw [← hm] at hper
      have h := hEU (p 1) (abs_le.1 (hp 1)) 0 (by simp)
      rw [mul_zero] at h
      refine ⟨-(!₂[(n₁ : ℝ), (n₂ : ℝ), 0] + !₂[(m₁ : ℝ), (m₂ : ℝ), 0]),
        gridLattice.neg_mem (gridLattice.add_mem (hint n₁ n₂) (hint m₁ m₂)), underStrip (p 1, 0),
        hballU _ _ (hp 1) (by simp), ?_⟩
      rw [hper, h]
      abel
  · -- the isotopy
    exact Relation.EqvGen.trans _ _ _
      (isotopic_fieldBand hπ hb hWp hside (by positivity) hD) (hfib.isotopic_of_id hπ hD)
  · -- the crossings
    have e : (fun i s => b' i (s, 0)) = fun i s => fibreMap id α β (b i (s, 0)) := by
      funext i s
      simp only [hb'def, fieldBand_zero_right]
    rw [e]
    exact hfib.ncard_crossingSet _

/-- **Standard position from a straight crossing.**  A diagram which is straight at a crossing
is isotopic to a diagram with the same number of crossings which is in standard position at this
crossing. -/
theorem IsStraightAt.exists_isStandardAt [T2Space M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) (hb : IsDiagram b)
    (hst : IsStraightAt b i₁ i₂ s₁ s₂ q₀ u v ρ) :
    ∃ (b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (hb' : IsDiagram b')
      (q₀' : EuclideanSpace ℝ (Fin 3)) (u' v' : ℝ × ℝ) (η : ℝ), IsStandardAt b' q₀' u' v' η ∧
      (hπ.link hb.isBandFamilyMod).IsotopicB (hπ.link hb'.isBandFamilyMod) ∧
      (crossingSet fun i s => b' i (s, 0)).ncard = (crossingSet fun i s => b i (s, 0)).ncard := by
  rcases lt_or_gt_of_ne hst.height with h | h
  · obtain ⟨q₀', hst'⟩ := hst.exists_symm
    exact hst'.exists_isStandardAt_of_lt hπ hb h
  · exact hst.exists_isStandardAt_of_lt hπ hb h

end Standard

/-- **Standard position at a crossing.**  A diagram with a crossing is isotopic to a diagram with
the same number of crossings which is in standard position at a crossing. -/
theorem exists_isStandardAt [T2Space M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsDiagram b)
    (hx : (crossingSet fun i s => b i (s, 0)).Nonempty) :
    ∃ (b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (hb' : IsDiagram b')
      (q₀ : EuclideanSpace ℝ (Fin 3)) (u v : ℝ × ℝ) (η : ℝ), IsStandardAt b' q₀ u v η ∧
      (hπ.link hb.isBandFamilyMod).IsotopicB (hπ.link hb'.isBandFamilyMod) ∧
      (crossingSet fun i s => b' i (s, 0)).ncard = (crossingSet fun i s => b i (s, 0)).ncard := by
  obtain ⟨x, -, -, i, j, s, s', -, -, hss, hne⟩ := hx
  obtain ⟨b₁, hb₁, q₀, u, v, ρ, hst, hiso, hcard⟩ := exists_isStraightAt hπ hb hss hne
  obtain ⟨b', hb', q₀', u', v', η, hstd, hiso', hcard'⟩ := hst.exists_isStandardAt hπ hb₁
  exact ⟨b', hb', q₀', u', v', η, hstd, Relation.EqvGen.trans _ _ _ hiso hiso',
    hcard'.trans hcard⟩

end Shadow

end Skein
