/-
The planar models of the generators of open-closed cobordisms.
-/
import Canon.Bordism.OpenClosed.Curve
import Canon.Lemmas.OpenClosedBordism.RegionCollar

/-!
# Planar models of the generators

The disc, the pair of pants, the hexagon which merges two intervals, the half disc and the zipper
as cornered regions of the plane with collars of their ends. Each of them gives an open-closed
cobordism whose inclusion into the plane has the given image and the given ends.
-/

open Set Function Filter Topology Manifold PlanarDomain
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedBordism

open CompactOrientedCurve (circleVal intervalVal)

/-- The left end point of the interval is a boundary point. -/
theorem exists_intervalVal_eq_zero :
    ∃ x ∈ (𝓡∂ 1).boundary CompactOrientedCurve.interval.carrier, intervalVal x = 0 := by
  refine ⟨(⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1), ?_, rfl⟩
  show (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)
  rw [boundary_Icc]
  exact Or.inl rfl

/-- The right end point of the interval is a boundary point. -/
theorem exists_intervalVal_eq_one :
    ∃ x ∈ (𝓡∂ 1).boundary CompactOrientedCurve.interval.carrier, intervalVal x = 1 := by
  refine ⟨(⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1), ?_, rfl⟩
  show (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)
  rw [boundary_Icc]
  exact Or.inr rfl

/-- The point of the plane with two given coordinates, as a smooth function of a pair. -/
theorem hasFDerivAt_planeOf {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {p r p' r' : ℝ}
    (hf : HasFDerivAt f (p • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    (hg : HasFDerivAt g (p' • ContinuousLinearMap.fst ℝ ℝ ℝ + r' • ContinuousLinearMap.snd ℝ ℝ ℝ)
      q) :
    HasFDerivAt (fun w => Complex.equivRealProdCLM.symm (f w, g w))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((p : ℂ) + p' * Complex.I) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((r : ℂ) + r' * Complex.I)) q := by
  refine ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp q
    (hf.prodMk hg)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [Complex.equivRealProdCLM_symm_apply]
  ring

/-- A pair of real functions gives a smooth map into the plane. -/
theorem contDiffAt_planeOf {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f q)
    (hg : ContDiffAt ℝ ∞ g q) :
    ContDiffAt ℝ ∞ (fun w => Complex.equivRealProdCLM.symm (f w, g w)) q :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.contDiffAt.comp q (hf.prodMk hg)

/-- The signed area spanned by two vectors given by their coordinates. -/
theorem im_conj_planeVec_mul (p p' r r' : ℝ) :
    ((starRingEnd ℂ) ((p : ℂ) + p' * Complex.I) * ((r : ℂ) + r' * Complex.I)).im =
      p * r' - p' * r := by
  simp
  ring

/-- The real part is smooth. -/
theorem contDiff_re : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff

/-- The imaginary part is smooth. -/
theorem contDiff_im : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff

/-- A family no two functions of which vanish together, with nonzero gradients, is cornered. -/
theorem isCornered_of_disjoint {ι : Type*} {k : ι → ℝ × ℝ × ℝ × ℝ}
    (h : ∀ z ∈ circlineRegion k, ∀ i, circline (k i) z = 0 →
      circlineDx (k i) z ≠ 0 ∨ circlineDy (k i) z ≠ 0)
    (hd : ∀ z ∈ circlineRegion k, ∀ i j, i ≠ j → circline (k i) z = 0 → circline (k j) z ≠ 0) :
    IsCornered k where
  grad_ne := h
  det_ne z hz i j hij hi hj := absurd hj (hd z hz i j hij hi)
  not_triple z hz i j _ hij _ _ hi hj := absurd hj (hd z hz i j hij hi)

/-- An upper bound on the norm as one on the squares of the coordinates. -/
theorem norm_le_iff_normSq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    ‖z‖ ≤ r ↔ z.re * z.re + z.im * z.im ≤ r * r := by
  rw [mul_self_le_mul_self_iff (norm_nonneg z) hr, ← sq, Complex.sq_norm, Complex.normSq_apply]

/-- A lower bound on the norm as one on the squares of the coordinates. -/
theorem le_norm_iff_normSq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    r ≤ ‖z‖ ↔ r * r ≤ z.re * z.re + z.im * z.im := by
  rw [mul_self_le_mul_self_iff hr (norm_nonneg z), ← sq, ← sq, Complex.sq_norm,
    Complex.normSq_apply, sq]

/-- Points at distance less than `ρ` have coordinates within `ρ`. -/
theorem abs_re_im_lt {z : ℂ} {ρ : ℝ} (h : ‖z‖ < ρ) : |z.re| < ρ ∧ |z.im| < ρ :=
  ⟨(Complex.abs_re_le_norm z).trans_lt h, (Complex.abs_im_le_norm z).trans_lt h⟩

/-! ### The disc and the pair of pants -/

/-- The coefficients of the unit disc. -/
def discK : Fin 1 → ℝ × ℝ × ℝ × ℝ := ![(-1, 0, 0, 1)]

/-- The region of the coefficients of the disc is the closed unit disc. -/
theorem circlineRegion_discK : circlineRegion discK = Metric.closedBall 0 1 := by
  ext z
  rw [Metric.mem_closedBall, dist_zero_right, norm_le_iff_normSq zero_le_one]
  simp [circlineRegion, discK, circline]
  constructor <;> intro h <;> linarith

/-- The unit disc is a cornered region. -/
theorem isCornered_discK : IsCornered discK := by
  refine isCornered_of_disjoint (fun z _ i hi => ?_) fun z _ i j hij => absurd
    (Subsingleton.elim i j) hij
  fin_cases i
  simp only [discK, circline, circlineDx, circlineDy] at hi ⊢
  simp at hi ⊢
  by_contra! h
  rw [h.1, h.2] at hi
  norm_num at hi

/-- The disc gives a cobordism from nothing to the circle, lying in the plane as the closed unit
disc with its end on the unit circle. -/
theorem exists_planarDisc :
    ∃ (W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.circle)
      (ι : W.carrier → ℂ), IsSmoothDomain quarterPlane ι ∧
        W.orientation.Preserves planeOrientation ι ∧ range ι = Metric.closedBall 0 1 ∧
        ∀ y, ι (W.outEnd y) = circleVal y := by
  obtain ⟨W, ι, h1, h2, h3, -, h5⟩ := exists_of_region isCornered_discK
    (R := 1) circlineRegion_discK.subset (X := CompactOrientedCurve.empty)
    (Y := CompactOrientedCurve.circle)
    (cin := fun p => isEmptyElim p.2) (cout := rimMap)
    (IsRegionCollar.of_isEmpty _ _)
    (isRegionCollar_rimMap fun z _ _ => by rw [circlineRegion_discK]; simp)
    (preserves_of_isEmpty _ _) reverses_rimMap
    (Set.disjoint_left.2 fun z ⟨p, _⟩ => isEmptyElim p.2)
    fun z _ i j hij => absurd (Subsingleton.elim i j) hij
  exact ⟨W, ι, h1, h2, h3.trans circlineRegion_discK, fun y => (h5 y).trans (rimMap_zero y)⟩

/-- The coefficients of the pair of pants. -/
def pantsK : Fin 3 → ℝ × ℝ × ℝ × ℝ :=
  ![(-1, 0, 0, 1), (1, 1, 0, 1 / 4 - 1 / 16), (1, -1, 0, 1 / 4 - 1 / 16)]

/-- The pair of pants is the unit disc without two discs on the real axis. -/
theorem mem_pantsK {z : ℂ} : z ∈ circlineRegion pantsK ↔
    ‖z‖ ≤ 1 ∧ 1 / 4 ≤ ‖z + 1 / 2‖ ∧ 1 / 4 ≤ ‖z - 1 / 2‖ := by
  rw [norm_le_iff_normSq zero_le_one, le_norm_iff_normSq (by norm_num),
    le_norm_iff_normSq (by norm_num)]
  simp [circlineRegion, pantsK, circline, Fin.forall_fin_succ]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The pair of pants is a cornered region. -/
theorem isCornered_pantsK : IsCornered pantsK := by
  refine isCornered_of_disjoint (fun z _ i hi => ?_) (fun z _ i j hij hi hj => ?_)
  · fin_cases i <;> simp [pantsK, circline, circlineDx, circlineDy] at hi ⊢ <;>
      by_contra! h <;> rw [h.2] at hi <;> nlinarith [h.1]
  · fin_cases i <;> fin_cases j <;> simp [pantsK, circline] at hij hi hj <;>
      nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- The pair of pants in the plane: two holes and the outer circle. -/
theorem exists_planarPants :
    ∃ (W : OpenClosedBordism (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle)
        CompactOrientedCurve.circle) (ι : W.carrier → ℂ), IsSmoothDomain quarterPlane ι ∧
        W.orientation.Preserves planeOrientation ι ∧
        range ι = {z | ‖z‖ ≤ 1 ∧ 1 / 4 ≤ ‖z + 1 / 2‖ ∧ 1 / 4 ≤ ‖z - 1 / 2‖} ∧
        (∀ x, ι (W.inEnd (Sum.inl x)) = -1 / 2 + circleVal x / 4) ∧
        (∀ x, ι (W.inEnd (Sum.inr x)) = 1 / 2 + circleVal x / 4) ∧
        ∀ y, ι (W.outEnd y) = circleVal y := by
  have hl : IsRegionCollar (circlineRegion pantsK) (holeMap (-1 / 2) (1 / 4)) := by
    refine isRegionCollar_holeMap (by norm_num) fun z h1 h2 => ?_
    rw [mem_pantsK]
    have e : z - -1 / 2 = z + 1 / 2 := by ring
    rw [e] at h1 h2 ⊢
    refine ⟨fun h => h.2.1, fun h => ⟨?_, h, ?_⟩⟩
    · have := norm_sub_le (z + 1 / 2) (1 / 2)
      norm_num at this
      linarith
    · have := norm_sub_le (z + 1 / 2) (z - 1 / 2)
      norm_num at this
      linarith
  have hr : IsRegionCollar (circlineRegion pantsK) (holeMap (1 / 2) (1 / 4)) := by
    refine isRegionCollar_holeMap (by norm_num) fun z h1 h2 => ?_
    rw [mem_pantsK]
    refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
    · have := norm_add_le (z - 1 / 2) (1 / 2)
      norm_num at this
      linarith
    · have := norm_sub_le (z + 1 / 2) (z - 1 / 2)
      norm_num at this
      linarith
  have hR : IsRegionCollar (circlineRegion pantsK) thinRimMap := by
    refine isRegionCollar_thinRimMap fun z h1 => ?_
    rw [mem_pantsK]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
    · have := norm_sub_le (z + 1 / 2) (1 / 2)
      norm_num at this
      linarith
    · have := norm_add_le (z - 1 / 2) (1 / 2)
      norm_num at this
      linarith
  have hrange : ∀ a p, ‖holeMap a (1 / 4) p - a‖ < 3 / 8 := fun a p =>
    lt_of_lt_of_eq (norm_polar_sub_mem_Ioo a (by norm_num) _).2 (by norm_num)
  have hd : Disjoint (range (holeMap (-1 / 2) (1 / 4))) (range (holeMap (1 / 2) (1 / 4))) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h1 := hrange (-1 / 2) p
    have h2 := hrange (1 / 2) q
    rw [hq] at h2
    have := norm_sub_le (holeMap (-1 / 2) (1 / 4) p - -1 / 2)
      (holeMap (-1 / 2) (1 / 4) p - 1 / 2)
    norm_num at this h1 h2
    linarith
  have hd' : Disjoint (range (BordismB.elimCollar (holeMap (-1 / 2) (1 / 4))
      (holeMap (1 / 2) (1 / 4)))) (range thinRimMap) := by
    rw [BordismB.range_elimCollar]
    refine Set.disjoint_left.2 ?_
    rintro z hz ⟨q, rfl⟩
    have h1 : 7 / 8 < ‖thinRimMap q‖ := norm_thinRimMap_gt q
    rcases hz with ⟨p, hp⟩ | ⟨p, hp⟩
    · have h2 := hrange (-1 / 2) p
      rw [hp] at h2
      have := norm_add_le (thinRimMap q - -1 / 2) (-1 / 2)
      norm_num at this h2 h1
      linarith
    · have h2 := hrange (1 / 2) p
      rw [hp] at h2
      have := norm_add_le (thinRimMap q - 1 / 2) (1 / 2)
      norm_num at this h2 h1
      linarith
  obtain ⟨W, ι, h1, h2, h3, h4, h5⟩ := exists_of_region isCornered_pantsK (R := 1)
    (fun z hz => by simpa using (mem_pantsK.1 hz).1) (hl.elim hr hd) hR
    (preserves_elimCollar (preserves_holeMap _ (by norm_num)) (preserves_holeMap _ (by norm_num)))
    reverses_thinRimMap hd'
    fun z hz i j hij hi hj => by
      fin_cases i <;> fin_cases j <;> simp [pantsK, circline] at hij hi hj <;>
        nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  refine ⟨W, ι, h1, h2, h3.trans (Set.ext fun z => mem_pantsK), fun x => (h4 _).trans ?_,
    fun x => (h4 _).trans ?_, fun y => (h5 y).trans (thinRimMap_zero y)⟩
  · show holeMap (-1 / 2) (1 / 4) (halfLineMk 0, x) = _
    rw [holeMap_zero]
    push_cast
    ring
  · show holeMap (1 / 2) (1 / 4) (halfLineMk 0, x) = _
    rw [holeMap_zero]
    push_cast
    ring

/-! ### The hexagon -/

/-- The coefficients of the hexagon. -/
def hexK : Fin 6 → ℝ × ℝ × ℝ × ℝ :=
  ![(0, 0, 1, 0), (0, 1, 1, -1), (0, 1, -1, 1), (0, 0, -1, 2), (0, -1, -1, 4), (0, -1, 1, 2)]

/-- The hexagon is cut out by six inequalities. -/
theorem mem_hexK {z : ℂ} : z ∈ circlineRegion hexK ↔ 0 ≤ z.im ∧ z.im ≤ 2 ∧
    1 ≤ z.re + z.im ∧ z.re + z.im ≤ 4 ∧ z.im - z.re ≤ 1 ∧ z.re - z.im ≤ 2 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    simp [hexK, circline] at h0 h1 h2 h3 h4 h5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ i
    fin_cases i <;> simp [hexK, circline] <;> linarith

/-- Two sides of the hexagon meet only at its vertices. -/
theorem vertex_of_hexK {z : ℂ} (hz : z ∈ circlineRegion hexK) {i j : Fin 6} (hij : i ≠ j)
    (hi : circline (hexK i) z = 0) (hj : circline (hexK j) z = 0) :
    (z.re = 1 ∧ z.im = 0) ∨ (z.re = 2 ∧ z.im = 0) ∨ (z.re = 3 ∧ z.im = 1) ∨
      (z.re = 2 ∧ z.im = 2) ∨ (z.re = 1 ∧ z.im = 2) ∨ (z.re = 0 ∧ z.im = 1) := by
  rw [mem_hexK] at hz
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hz
  fin_cases i <;> fin_cases j <;> simp [hexK, circline] at hij hi hj <;>
    first
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))))

/-- The hexagon is a cornered region. -/
theorem isCornered_hexK : IsCornered hexK := by
  refine ⟨fun z _ i _ => ?_, fun z hz i j hij hi hj => ?_,
    fun z hz i j l hij hil hjl hi hj hl => ?_⟩
  · fin_cases i <;> simp [hexK, circlineDx, circlineDy]
  · rcases vertex_of_hexK hz hij hi hj with h | h | h | h | h | h <;> obtain ⟨h1, h2⟩ := h <;>
      fin_cases i <;> fin_cases j <;>
      simp [hexK, circline, circlineDx, circlineDy, h1, h2] at hij hi hj ⊢ <;> norm_num at *
  · rcases vertex_of_hexK hz hij hi hj with h | h | h | h | h | h <;> obtain ⟨h1, h2⟩ := h <;>
      fin_cases i <;> simp [hexK, circline, h1, h2] at hi <;>
      fin_cases j <;> simp [hexK, circline, h1, h2] at hij hj <;>
      fin_cases l <;> simp [hexK, circline, h1, h2] at hil hjl hl <;> norm_num at *

/-- The band along the outgoing side. -/
def hexOut (q : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (1 - q.1 + q.2 * (1 + 2 * q.1), q.1)

/-- The band along the first incoming side. -/
def hexFst (q : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (q.1 / 2 + q.2 * (1 + q.1 / 2), 1 - q.1 / 2 + q.2 * (1 + q.1 / 2))

/-- The band along the second incoming side. -/
def hexSnd (q : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (2 - q.1 + q.2 * (1 + q.1 / 2), 2 - q.2 * (1 + q.1 / 2))

/-- The band along the outgoing side is a band of the hexagon. -/
theorem isBand_hexOut : IsBand (circlineRegion hexK) (1 / 2) {z | z.im < 1 / 2} hexOut
    fun z => (z.im, (z.re - 1 + z.im) / (1 + 2 * z.im)) where
  pos := by norm_num
  isOpen := isOpen_lt Complex.continuous_im continuous_const
  contDiffAt q _ := contDiffAt_planeOf (by fun_prop) (by fun_prop)
  mapsTo := by
    rintro ⟨s, u⟩ ⟨⟨hs, hs'⟩, hu, hu'⟩
    refine ⟨?_, by simpa [hexOut] using hs'⟩
    rw [mem_hexK]
    simp [hexOut]
    refine ⟨hs, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  contDiffAt_inv := by
    rintro z ⟨hz, -⟩
    rw [mem_hexK] at hz
    exact contDiff_im.contDiffAt.prodMk (((contDiff_re.contDiffAt.sub contDiffAt_const).add
      contDiff_im.contDiffAt).div (contDiffAt_const.add (contDiffAt_const.mul
        contDiff_im.contDiffAt)) (ne_of_gt (by linarith [hz.1])))
  mapsTo_inv := by
    rintro z ⟨hz, hz'⟩
    rw [mem_hexK] at hz
    obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hz
    exact ⟨⟨z1, hz'⟩, div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩
  leftInv := by
    rintro ⟨s, u⟩ ⟨⟨hs, hs'⟩, -⟩
    simp [hexOut]
    field_simp
    ring
  rightInv := by
    rintro z ⟨hz, -⟩
    rw [mem_hexK] at hz
    have : (1 + 2 * z.im) ≠ 0 := by linarith [hz.1]
    apply Complex.ext <;> simp [hexOut]
    rw [div_mul_cancel₀ _ this]
    ring

/-- The band along the first incoming side is a band of the hexagon. -/
theorem isBand_hexFst : IsBand (circlineRegion hexK) (1 / 2) {z | 1 / 2 < z.im - z.re} hexFst
    fun z => (1 - (z.im - z.re),
      (z.re - (1 - (z.im - z.re)) / 2) / (1 + (1 - (z.im - z.re)) / 2)) where
  pos := by norm_num
  isOpen := isOpen_lt continuous_const (Complex.continuous_im.sub Complex.continuous_re)
  contDiffAt q _ := contDiffAt_planeOf (by fun_prop) (by fun_prop)
  mapsTo := by
    rintro ⟨s, u⟩ ⟨⟨hs, hs'⟩, hu, hu'⟩
    refine ⟨?_, by simp [hexFst]; linarith⟩
    rw [mem_hexK]
    simp [hexFst]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  contDiffAt_inv := by
    rintro z ⟨hz, -⟩
    rw [mem_hexK] at hz
    have hs : ContDiffAt ℝ ∞ (fun z : ℂ => 1 - (z.im - z.re)) z :=
      contDiffAt_const.sub (contDiff_im.contDiffAt.sub contDiff_re.contDiffAt)
    exact hs.prodMk ((contDiff_re.contDiffAt.sub (hs.div_const _)).div
      (contDiffAt_const.add (hs.div_const _)) (ne_of_gt (by linarith [hz.2.2.2.2.1])))
  mapsTo_inv := by
    rintro z ⟨hz, hz'⟩
    rw [mem_hexK] at hz
    obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hz
    have hz'' : 1 / 2 < z.im - z.re := hz'
    exact ⟨⟨by linarith, by linarith⟩, div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩
  leftInv := by
    rintro ⟨s, u⟩ ⟨⟨hs, hs'⟩, -⟩
    have h1 : (1 + s / 2 : ℝ) ≠ 0 := by dsimp only at hs; linarith
    simp [hexFst]
    refine ⟨by ring, ?_⟩
    rw [div_eq_iff (by ring_nf at h1 ⊢; exact h1)]
    ring
  rightInv := by
    rintro z ⟨hz, -⟩
    rw [mem_hexK] at hz
    have : (1 + (1 - (z.im - z.re)) / 2) ≠ 0 := by linarith [hz.2.2.2.2.1]
    apply Complex.ext <;> simp [hexFst] <;> rw [div_mul_cancel₀ _ this] <;> ring

/-- The band along the second incoming side is a band of the hexagon. -/
theorem isBand_hexSnd : IsBand (circlineRegion hexK) (1 / 2) {z | 7 / 2 < z.re + z.im} hexSnd
    fun z => (4 - z.re - z.im, (2 - z.im) / (1 + (4 - z.re - z.im) / 2)) where
  pos := by norm_num
  isOpen := isOpen_lt continuous_const (Complex.continuous_re.add Complex.continuous_im)
  contDiffAt q _ := contDiffAt_planeOf (by fun_prop) (by fun_prop)
  mapsTo := by
    rintro ⟨s, u⟩ ⟨⟨hs, hs'⟩, hu, hu'⟩
    refine ⟨?_, by simp [hexSnd]; linarith⟩
    rw [mem_hexK]
    simp [hexSnd]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  contDiffAt_inv := by
    rintro z ⟨hz, -⟩
    rw [mem_hexK] at hz
    have hs : ContDiffAt ℝ ∞ (fun z : ℂ => 4 - z.re - z.im) z :=
      (contDiffAt_const.sub contDiff_re.contDiffAt).sub contDiff_im.contDiffAt
    exact hs.prodMk ((contDiffAt_const.sub contDiff_im.contDiffAt).div
      (contDiffAt_const.add (hs.div_const _)) (ne_of_gt (by linarith [hz.2.2.2.1])))
  mapsTo_inv := by
    rintro z ⟨hz, hz'⟩
    rw [mem_hexK] at hz
    obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hz
    have hz'' : 7 / 2 < z.re + z.im := hz'
    exact ⟨⟨by linarith, by linarith⟩, div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩
  leftInv := by
    rintro ⟨s, u⟩ ⟨⟨hs, hs'⟩, -⟩
    have h1 : (1 + s / 2 : ℝ) ≠ 0 := by dsimp only at hs; linarith
    simp [hexSnd]
    refine ⟨by ring, ?_⟩
    rw [div_eq_iff (by ring_nf at h1 ⊢; exact h1)]
    ring
  rightInv := by
    rintro z ⟨hz, -⟩
    rw [mem_hexK] at hz
    have : (1 + (4 - z.re - z.im) / 2) ≠ 0 := by linarith [hz.2.2.2.1]
    apply Complex.ext <;> simp [hexSnd] <;> rw [div_mul_cancel₀ _ this] <;> ring

/-- The incoming collars of the hexagon preserve orientation and the outgoing one reverses it. -/
theorem orientation_hex :
    (BordismB.halfLine.prod CompactOrientedCurve.interval.orientation).Reverses planeOrientation
        (bandMap (1 / 2) hexOut) ∧
      (BordismB.halfLine.prod CompactOrientedCurve.interval.orientation).Preserves planeOrientation
        (bandMap (1 / 2) hexFst) ∧
      (BordismB.halfLine.prod CompactOrientedCurve.interval.orientation).Preserves planeOrientation
        (bandMap (1 / 2) hexSnd) := by
  have hf : ∀ q : ℝ × ℝ, HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    fun q => hasFDerivAt_fst
  have hs : ∀ q : ℝ × ℝ, HasFDerivAt (fun w : ℝ × ℝ => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    fun q => hasFDerivAt_snd
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
  · set q : ℝ × ℝ :=
      (2 * (1 / 2) * BordismB.collarProfile (halfLineCoord p.1), intervalVal p.2) with hq
    have hm : q ∈ Ico 0 (1 / 2 : ℝ) ×ˢ Icc (0 : ℝ) 1 :=
      bandArg_mem (by norm_num : (0 : ℝ) < 1 / 2) p.1 p.2
    refine (preservesAt_bandMap isBand_hexOut p (hasFDerivAt_planeOf (q := q)
      (p := -1 + 2 * q.2) (r := 1 + 2 * q.1) (p' := 1) (r' := 0) ?_ ?_)).2 ?_
    · refine ((((hf q).const_sub 1).add ((hs q).mul (((hf q).const_mul 2).const_add 1)))
        ).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp
      ring
    · exact (hf q).congr_fderiv (by simp)
    · rw [im_conj_planeVec_mul]
      linarith [hm.1.1]
  · set q : ℝ × ℝ :=
      (2 * (1 / 2) * BordismB.collarProfile (halfLineCoord p.1), intervalVal p.2) with hq
    have hm : q ∈ Ico 0 (1 / 2 : ℝ) ×ˢ Icc (0 : ℝ) 1 :=
      bandArg_mem (by norm_num : (0 : ℝ) < 1 / 2) p.1 p.2
    refine (preservesAt_bandMap isBand_hexFst p (hasFDerivAt_planeOf (q := q)
      (p := 1 / 2 + q.2 / 2) (r := 1 + q.1 / 2) (p' := -1 / 2 + q.2 / 2) (r' := 1 + q.1 / 2)
      ?_ ?_)).1 ?_
    · refine (((hf q).mul_const (1 / 2 : ℝ)).add
        ((hs q).mul (((hf q).mul_const (1 / 2 : ℝ)).const_add 1))).congr_of_eventuallyEq
        (Eventually.of_forall fun w => ?_) |>.congr_fderiv ?_
      · simp [div_eq_mul_inv]
      · refine ContinuousLinearMap.ext fun v => ?_
        simp
        ring
    · refine ((((hf q).mul_const (1 / 2 : ℝ)).const_sub 1).add
        ((hs q).mul (((hf q).mul_const (1 / 2 : ℝ)).const_add 1))).congr_of_eventuallyEq
        (Eventually.of_forall fun w => ?_) |>.congr_fderiv ?_
      · simp [div_eq_mul_inv]
      · refine ContinuousLinearMap.ext fun v => ?_
        simp
        ring
    · rw [im_conj_planeVec_mul]
      nlinarith [hm.1.1]
  · set q : ℝ × ℝ :=
      (2 * (1 / 2) * BordismB.collarProfile (halfLineCoord p.1), intervalVal p.2) with hq
    have hm : q ∈ Ico 0 (1 / 2 : ℝ) ×ˢ Icc (0 : ℝ) 1 :=
      bandArg_mem (by norm_num : (0 : ℝ) < 1 / 2) p.1 p.2
    refine (preservesAt_bandMap isBand_hexSnd p (hasFDerivAt_planeOf (q := q)
      (p := -1 + q.2 / 2) (r := 1 + q.1 / 2) (p' := -q.2 / 2) (r' := -(1 + q.1 / 2))
      ?_ ?_)).1 ?_
    · refine (((hf q).const_sub 2).add
        ((hs q).mul (((hf q).mul_const (1 / 2 : ℝ)).const_add 1))).congr_of_eventuallyEq
        (Eventually.of_forall fun w => ?_) |>.congr_fderiv ?_
      · simp [div_eq_mul_inv]
      · refine ContinuousLinearMap.ext fun v => ?_
        simp
        ring
    · refine (((hs q).mul (((hf q).mul_const (1 / 2 : ℝ)).const_add 1)).const_sub
        2).congr_of_eventuallyEq
        (Eventually.of_forall fun w => ?_) |>.congr_fderiv ?_
      · simp [div_eq_mul_inv]
      · refine ContinuousLinearMap.ext fun v => ?_
        simp
        ring
    · rw [im_conj_planeVec_mul]
      nlinarith [hm.1.1]

/-- The hexagon which merges two intervals. -/
theorem exists_planarStrip :
    ∃ (W : OpenClosedBordism (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval)
        CompactOrientedCurve.interval) (ι : W.carrier → ℂ), IsSmoothDomain quarterPlane ι ∧
        W.orientation.Preserves planeOrientation ι ∧
        range ι = {z | 0 ≤ z.im ∧ z.im ≤ 2 ∧ 1 ≤ z.re + z.im ∧ z.re + z.im ≤ 4 ∧
          z.im - z.re ≤ 1 ∧ z.re - z.im ≤ 2} ∧
        (∀ x, ι (W.inEnd (Sum.inl x)) = intervalVal x + (1 + intervalVal x) * Complex.I) ∧
        (∀ x, ι (W.inEnd (Sum.inr x)) = 2 + intervalVal x + (2 - intervalVal x) * Complex.I) ∧
        ∀ y, ι (W.outEnd y) = 1 + intervalVal y := by
  have hd : Disjoint (range (bandMap (1 / 2) hexFst)) (range (bandMap (1 / 2) hexSnd)) := by
    rw [range_bandMap isBand_hexFst, range_bandMap isBand_hexSnd]
    refine Set.disjoint_left.2 fun z ⟨hz, h1⟩ ⟨_, h2⟩ => ?_
    rw [mem_hexK] at hz
    simp only [mem_ofPred_eq] at h1 h2
    linarith [hz.2.1]
  have hd' : Disjoint (range (BordismB.elimCollar (bandMap (1 / 2) hexFst)
      (bandMap (1 / 2) hexSnd))) (range (bandMap (1 / 2) hexOut)) := by
    rw [BordismB.range_elimCollar, range_bandMap isBand_hexFst, range_bandMap isBand_hexSnd,
      range_bandMap isBand_hexOut]
    refine Set.disjoint_left.2 ?_
    rintro z h ⟨hz, h3⟩
    rw [mem_hexK] at hz
    simp only [mem_ofPred_eq] at h3
    rcases h with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp only [mem_ofPred_eq] at h1
    · linarith [hz.2.2.1]
    · linarith [hz.2.2.2.2.2]
  obtain ⟨x₀, hx₀, hv₀⟩ := exists_intervalVal_eq_zero
  obtain ⟨x₁, hx₁, hv₁⟩ := exists_intervalVal_eq_one
  have hb0 : ∀ x ∈ (𝓡∂ 1).boundary CompactOrientedCurve.interval.carrier,
      (Sum.inl x : (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval).carrier) ∈
        (𝓡∂ 1).boundary _ ∧
      (Sum.inr x : (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval).carrier) ∈
        (𝓡∂ 1).boundary _ := fun x hx => by
    constructor
    · show (Sum.inl x : _ ⊕ _) ∈ (𝓡∂ 1).boundary (_ ⊕ _)
      rw [ModelWithCorners.boundary_disjointUnion]
      exact Or.inl ⟨x, hx, rfl⟩
    · show (Sum.inr x : _ ⊕ _) ∈ (𝓡∂ 1).boundary (_ ⊕ _)
      rw [ModelWithCorners.boundary_disjointUnion]
      exact Or.inr ⟨x, hx, rfl⟩
  obtain ⟨W, ι, h1, h2, h3, h4, h5⟩ := exists_of_region isCornered_hexK (R := 5)
    (fun z hz => by
      rw [mem_hexK] at hz
      obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hz
      rw [Metric.mem_closedBall, dist_zero_right, norm_le_iff_normSq (by norm_num)]
      nlinarith)
    ((isRegionCollar_bandMap isBand_hexFst).elim (isRegionCollar_bandMap isBand_hexSnd) hd)
    (isRegionCollar_bandMap isBand_hexOut)
    (preserves_elimCollar orientation_hex.2.1 orientation_hex.2.2) orientation_hex.1 hd'
    fun z hz i j hij hi hj => by
      rcases vertex_of_hexK hz hij hi hj with h | h | h | h | h | h <;> obtain ⟨e1, e2⟩ := h
      · refine Or.inr ⟨x₀, hx₀, ?_⟩
        rw [bandMap_zero, hv₀]
        apply Complex.ext <;> simp [hexOut, e1, e2]
      · refine Or.inr ⟨x₁, hx₁, ?_⟩
        rw [bandMap_zero, hv₁]
        apply Complex.ext <;> norm_num [hexOut, e1, e2]
      · refine Or.inl ⟨Sum.inr x₁, (hb0 x₁ hx₁).2, ?_⟩
        show bandMap (1 / 2) hexSnd (halfLineMk 0, x₁) = z
        rw [bandMap_zero, hv₁]
        apply Complex.ext <;> norm_num [hexSnd, e1, e2]
      · refine Or.inl ⟨Sum.inr x₀, (hb0 x₀ hx₀).2, ?_⟩
        show bandMap (1 / 2) hexSnd (halfLineMk 0, x₀) = z
        rw [bandMap_zero, hv₀]
        apply Complex.ext <;> simp [hexSnd, e1, e2]
      · refine Or.inl ⟨Sum.inl x₁, (hb0 x₁ hx₁).1, ?_⟩
        show bandMap (1 / 2) hexFst (halfLineMk 0, x₁) = z
        rw [bandMap_zero, hv₁]
        apply Complex.ext <;> norm_num [hexFst, e1, e2]
      · refine Or.inl ⟨Sum.inl x₀, (hb0 x₀ hx₀).1, ?_⟩
        show bandMap (1 / 2) hexFst (halfLineMk 0, x₀) = z
        rw [bandMap_zero, hv₀]
        apply Complex.ext <;> simp [hexFst, e1, e2]
  refine ⟨W, ι, h1, h2, h3.trans (Set.ext fun z => mem_hexK), fun x => (h4 _).trans ?_,
    fun x => (h4 _).trans ?_, fun y => (h5 y).trans ?_⟩
  · show bandMap (1 / 2) hexFst (halfLineMk 0, x) = _
    rw [bandMap_zero]
    apply Complex.ext <;> simp [hexFst]
  · show bandMap (1 / 2) hexSnd (halfLineMk 0, x) = _
    rw [bandMap_zero]
    apply Complex.ext <;> simp [hexSnd]
  · rw [bandMap_zero]
    apply Complex.ext <;> simp [hexOut]

/-! ### The half disc and the zipper -/

/-- The coefficients of the half disc. -/
def halfDiscK : Fin 2 → ℝ × ℝ × ℝ × ℝ := ![(-1, 0, 0, 1), (0, 0, 1, 1 / 2)]

/-- The coefficients of the zipper. -/
def zipperK : Fin 3 → ℝ × ℝ × ℝ × ℝ := ![(-1, 0, 0, 1), (0, 0, 1, 1 / 2), (1, 0, 0, -1 / 36)]

/-- The half disc is the part of the unit disc above the chord at height `-1 / 2`. -/
theorem mem_halfDiscK {z : ℂ} : z ∈ circlineRegion halfDiscK ↔ ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im := by
  rw [norm_le_iff_normSq zero_le_one]
  simp [circlineRegion, halfDiscK, circline, Fin.forall_fin_two]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The zipper is the half disc without the small disc about zero. -/
theorem mem_zipperK {z : ℂ} :
    z ∈ circlineRegion zipperK ↔ ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im ∧ 1 / 6 ≤ ‖z‖ := by
  rw [norm_le_iff_normSq zero_le_one, le_norm_iff_normSq (by norm_num)]
  simp [circlineRegion, zipperK, circline, Fin.forall_fin_succ]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The outer arc and the chord meet where the chord ends. -/
theorem chord_corner {z : ℂ} (h1 : z.re * z.re + z.im * z.im = 1) (h2 : z.im = -1 / 2) :
    z.re = √3 / 2 ∨ z.re = -(√3 / 2) := by
  refine mul_self_eq_mul_self_iff.1 ?_
  rw [h2] at h1
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The half disc is a cornered region. -/
theorem isCornered_halfDiscK : IsCornered halfDiscK := by
  refine ⟨fun z _ i hi => ?_, fun z _ i j hij hi hj => ?_, fun z _ i j l hij hil hjl => ?_⟩
  · fin_cases i <;> simp [halfDiscK, circline, circlineDx, circlineDy] at hi ⊢
    by_contra! h
    rw [h.1, h.2] at hi
    norm_num at hi
  · fin_cases i <;> fin_cases j <;>
      simp [halfDiscK, circline, circlineDx, circlineDy] at hij hi hj ⊢ <;>
      (intro h; nlinarith [mul_eq_zero_of_left h z.re])
  · fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases l <;> simp at hil hjl

/-- The zipper is a cornered region. -/
theorem isCornered_zipperK : IsCornered zipperK := by
  refine ⟨fun z _ i hi => ?_, fun z _ i j hij hi hj => ?_,
    fun z _ i j l hij hil hjl hi hj hl => ?_⟩
  · fin_cases i <;> simp [zipperK, circline, circlineDx, circlineDy] at hi ⊢ <;>
      (by_contra! h; rw [h.1, h.2] at hi; norm_num at hi)
  · fin_cases i <;> fin_cases j <;>
      simp [zipperK, circline, circlineDx, circlineDy] at hij hi hj ⊢ <;>
      nlinarith
  · fin_cases i <;> fin_cases j <;> simp [zipperK, circline] at hij hi hj <;>
      fin_cases l <;> simp [zipperK, circline] at hil hjl hl <;>
      nlinarith [mul_self_nonneg z.re]

/-- The band along the chord at height `-1 / 2`. -/
def chordBand (q : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm
    ((2 * q.2 - 1) * √(1 - (q.1 - 1 / 2) * (q.1 - 1 / 2)), q.1 - 1 / 2)

/-- Near the chord the unit disc has a positive width. -/
theorem chord_pos {y : ℝ} (h1 : -1 / 2 ≤ y) (h2 : y < -1 / 4) : 0 < 1 - y * y := by nlinarith

/-- The band along the chord is a band of every region that is the half disc below height `-1 /
4`. -/
theorem isBand_chordBand {K : Set ℂ}
    (hK : ∀ z : ℂ, z.im < -1 / 4 → (z ∈ K ↔ ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im)) :
    IsBand K (1 / 4) {z | z.im < -1 / 4} chordBand
      fun z => (z.im + 1 / 2, (z.re / √(1 - z.im * z.im) + 1) / 2) where
  pos := by norm_num
  isOpen := isOpen_lt Complex.continuous_im continuous_const
  contDiffAt q hq := by
    refine contDiffAt_planeOf (ContDiffAt.mul (by fun_prop) (ContDiffAt.sqrt (by fun_prop) ?_))
      (by fun_prop)
    exact ne_of_gt (chord_pos (by linarith [hq.1.1]) (by linarith [hq.1.2]))
  mapsTo := by
    rintro ⟨s, u⟩ ⟨⟨hs, hs'⟩, hu, hu'⟩
    dsimp only at hs hs' hu hu'
    have hp := chord_pos (y := s - 1 / 2) (by linarith) (by linarith)
    have him : (chordBand (s, u)).im = s - 1 / 2 := by simp [chordBand]
    refine ⟨(hK _ (by rw [him]; linarith)).2 ⟨?_, by rw [him]; linarith⟩,
      show (chordBand (s, u)).im < -1 / 4 by rw [him]; linarith⟩
    rw [norm_le_iff_normSq zero_le_one, him,
      show (chordBand (s, u)).re = (2 * u - 1) * √(1 - (s - 1 / 2) * (s - 1 / 2)) by
        simp [chordBand]]
    have hu2 : (2 * u - 1) * (2 * u - 1) ≤ 1 := by nlinarith
    nlinarith [Real.mul_self_sqrt hp.le, mul_le_mul_of_nonneg_right hu2 hp.le]
  contDiffAt_inv := by
    rintro z ⟨hz, hz'⟩
    have hp := chord_pos ((hK z hz').1 hz).2 hz'
    refine (contDiff_im.contDiffAt.add contDiffAt_const).prodMk ((((contDiff_re.contDiffAt).div
      (ContDiffAt.sqrt ?_ hp.ne') (Real.sqrt_pos.2 hp).ne').add contDiffAt_const).div_const _)
    exact contDiffAt_const.sub (contDiff_im.contDiffAt.mul contDiff_im.contDiffAt)
  mapsTo_inv := by
    rintro z ⟨hz, hz'⟩
    have hz'' : z.im < -1 / 4 := hz'
    obtain ⟨h1, h2⟩ := (hK z hz').1 hz
    have hp := chord_pos h2 hz''
    rw [norm_le_iff_normSq zero_le_one] at h1
    have habs : |z.re| ≤ √(1 - z.im * z.im) := by
      rw [← Real.sqrt_mul_self_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have h3 : |z.re / √(1 - z.im * z.im)| ≤ 1 := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.2 hp), div_le_one (Real.sqrt_pos.2 hp)]
      exact habs
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  leftInv := by
    rintro ⟨s, u⟩ ⟨⟨hs, hs'⟩, -⟩
    dsimp only at hs hs'
    have hp := Real.sqrt_pos.2 (chord_pos (y := s - 1 / 2) (by linarith) (by linarith))
    simp [chordBand]
    simp only [one_div] at hp
    rw [mul_div_assoc, div_self hp.ne']
    ring
  rightInv := by
    rintro z ⟨hz, hz'⟩
    have hp := Real.sqrt_pos.2 (chord_pos ((hK z hz').1 hz).2 hz')
    apply Complex.ext <;> simp [chordBand]
    have e : ∀ t : ℝ, 2 * ((t + 1) / 2) - 1 = t := fun t => by ring
    rw [e, div_mul_cancel₀ _ hp.ne']

/-- The collar of the chord reverses orientation. -/
theorem reverses_chordBand {K : Set ℂ}
    (hK : ∀ z : ℂ, z.im < -1 / 4 → (z ∈ K ↔ ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im)) :
    (BordismB.halfLine.prod CompactOrientedCurve.interval.orientation).Reverses planeOrientation
      (bandMap (1 / 4) chordBand) := by
  intro p
  set q : ℝ × ℝ :=
    (2 * (1 / 4) * BordismB.collarProfile (halfLineCoord p.1), intervalVal p.2) with hq
  have hm : q ∈ Ico 0 (1 / 4 : ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    bandArg_mem (by norm_num : (0 : ℝ) < 1 / 4) p.1 p.2
  have hp : 0 < 1 - (q.1 - 1 / 2) * (q.1 - 1 / 2) :=
    chord_pos (y := q.1 - 1 / 2) (by linarith [hm.1.1]) (by linarith [hm.1.2])
  have hy : HasFDerivAt (fun w : ℝ × ℝ => w.1 - 1 / 2) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.sub_const _
  have hu : HasFDerivAt (fun w : ℝ × ℝ => 2 * w.2 - 1)
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_snd.const_mul 2).sub_const _
  have hsq := ((hy.mul hy).const_sub 1).sqrt hp.ne'
  refine (preservesAt_bandMap (isBand_chordBand hK) p (hasFDerivAt_planeOf (q := q)
    (p := (2 * q.2 - 1) * (-(2 * (q.1 - 1 / 2)) / (2 * √(1 - (q.1 - 1 / 2) * (q.1 - 1 / 2)))))
    (r := 2 * √(1 - (q.1 - 1 / 2) * (q.1 - 1 / 2))) (p' := 1) (r' := 0) ?_ ?_)).2 ?_
  · refine (hu.mul hsq).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp
    ring
  · exact hy.congr_fderiv (by simp)
  · rw [im_conj_planeVec_mul]
    linarith [Real.sqrt_pos.2 hp]

/-- At depth zero the band runs along the chord. -/
theorem chordBand_zero (u : ℝ) :
    chordBand (0, u) = ((√3 / 2 * (2 * u - 1) : ℝ) : ℂ) - Complex.I / 2 := by
  have h : √(1 - (0 - 1 / 2 : ℝ) * (0 - 1 / 2)) = √3 / 2 := by
    rw [show (1 - (0 - 1 / 2 : ℝ) * (0 - 1 / 2)) = 3 / (2 * 2) by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_mul_self (by norm_num)]
  apply Complex.ext <;> simp [chordBand] at h ⊢
  rw [h]
  ring

/-- The corners of the half disc and of the zipper are the end points of the chord. -/
theorem exists_chord_eq {z : ℂ} (h1 : z.re * z.re + z.im * z.im = 1) (h2 : z.im = -1 / 2) :
    ∃ y ∈ (𝓡∂ 1).boundary CompactOrientedCurve.interval.carrier,
      bandMap (1 / 4) chordBand (halfLineMk 0, y) = z := by
  rcases chord_corner h1 h2 with h | h
  · obtain ⟨y, hy, hv⟩ := exists_intervalVal_eq_one
    refine ⟨y, hy, ?_⟩
    rw [bandMap_zero, hv, chordBand_zero]
    apply Complex.ext <;> norm_num [h, h2]
  · obtain ⟨y, hy, hv⟩ := exists_intervalVal_eq_zero
    refine ⟨y, hy, ?_⟩
    rw [bandMap_zero, hv, chordBand_zero]
    apply Complex.ext <;> norm_num [h, h2]

/-- The half disc. -/
theorem exists_planarHalfDisc :
    ∃ (W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.interval)
      (ι : W.carrier → ℂ), IsSmoothDomain quarterPlane ι ∧
        W.orientation.Preserves planeOrientation ι ∧
        range ι = {z | ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im} ∧
        ∀ y, ι (W.outEnd y) = ((√3 / 2 * (2 * intervalVal y - 1) : ℝ) : ℂ) - Complex.I / 2 := by
  obtain ⟨W, ι, h1, h2, h3, -, h5⟩ := exists_of_region isCornered_halfDiscK (R := 1)
    (fun z hz => by simpa using (mem_halfDiscK.1 hz).1) (X := CompactOrientedCurve.empty)
    (cin := fun p => isEmptyElim p.2) (IsRegionCollar.of_isEmpty _ _)
    (isRegionCollar_bandMap (isBand_chordBand fun z _ => mem_halfDiscK))
    (preserves_of_isEmpty _ _)
    (reverses_chordBand (K := circlineRegion halfDiscK) fun z _ => mem_halfDiscK)
    (Set.disjoint_left.2 fun z ⟨p, _⟩ => isEmptyElim p.2)
    fun z _ i j hij hi hj => Or.inr (by
      fin_cases i <;> fin_cases j <;> simp [halfDiscK, circline] at hij hi hj <;>
        exact exists_chord_eq (by linarith) (by linarith))
  refine ⟨W, ι, h1, h2, h3.trans (Set.ext fun z => mem_halfDiscK), fun y => (h5 y).trans ?_⟩
  rw [bandMap_zero, chordBand_zero]

/-- The zipper. -/
theorem exists_planarZipper :
    ∃ (W : OpenClosedBordism CompactOrientedCurve.circle CompactOrientedCurve.interval)
      (ι : W.carrier → ℂ), IsSmoothDomain quarterPlane ι ∧
        W.orientation.Preserves planeOrientation ι ∧
        range ι = {z | ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im ∧ 1 / 6 ≤ ‖z‖} ∧
        (∀ x, ι (W.inEnd x) = circleVal x / 6) ∧
        ∀ y, ι (W.outEnd y) = ((√3 / 2 * (2 * intervalVal y - 1) : ℝ) : ℂ) - Complex.I / 2 := by
  have hK : ∀ z : ℂ, z.im < -1 / 4 →
      (z ∈ circlineRegion zipperK ↔ ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im) := by
    intro z hz
    rw [mem_zipperK]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    linarith [Complex.abs_im_le_norm z, neg_abs_le z.im]
  have hin : IsRegionCollar (circlineRegion zipperK) (holeMap 0 (1 / 6)) := by
    refine isRegionCollar_holeMap (by norm_num) fun z h1 h2 => ?_
    rw [mem_zipperK, sub_zero]
    rw [sub_zero] at h2
    obtain ⟨-, h4⟩ := abs_re_im_lt h2
    exact ⟨fun h => h.2.2, fun h => ⟨by linarith, by linarith [(abs_lt.1 h4).1], h⟩⟩
  obtain ⟨W, ι, h1, h2, h3, h4, h5⟩ := exists_of_region isCornered_zipperK (R := 1)
    (fun z hz => by simpa using (mem_zipperK.1 hz).1) hin
    (isRegionCollar_bandMap (isBand_chordBand hK))
    (preserves_holeMap _ (by norm_num)) (reverses_chordBand hK)
    (by
      rw [range_bandMap (isBand_chordBand hK)]
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨-, h⟩
      have h' := (norm_polar_sub_mem_Ioo 0 (show (0 : ℝ) < 1 / 6 by norm_num)
        (halfLineCoord p.1, (OverHalfSpace.diffeomorph 1 Circle ∞).symm p.2)).2
      rw [sub_zero] at h'
      have h4 := (abs_lt.1 (abs_re_im_lt h').2).1
      simp only [mem_ofPred_eq] at h
      simp only [holeMap] at h
      linarith)
    fun z hz i j hij hi hj => Or.inr (by
      fin_cases i <;> fin_cases j <;> simp [zipperK, circline] at hij hi hj <;>
        first
        | (refine exists_chord_eq ?_ ?_ <;> linarith)
        | (exfalso; nlinarith [mul_self_nonneg z.re]))
  refine ⟨W, ι, h1, h2, h3.trans (Set.ext fun z => mem_zipperK), fun x => (h4 _).trans ?_,
    fun y => (h5 y).trans ?_⟩
  · rw [holeMap_zero]
    push_cast
    ring
  · rw [bandMap_zero, chordBand_zero]

end OpenClosedBordism
