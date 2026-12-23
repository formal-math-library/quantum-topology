import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelTime
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleTube

/-!
# Orbits through a box about a saddle of index one

About a saddle of index one alone in a band the tube joins the two legs in the level below. The
orbits of the level below reach the level above except through the centres of the legs, and the
orbits of the level above meet either the level below or the tube; the tube meets each orbit once.

## Main definitions

* `Canon.IsSaddleBox`, `Canon.saddleLeg`, `Canon.saddleBoxTube`.
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

namespace Canon

open SaddleTube

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {f : X → ℝ} {v : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X}

/-- A cube in a chart at a saddle of index one, in which `f` and `v` are standard, large against
the tube, whose band of heights contains no other critical point. -/
structure IsSaddleBox (f : X → ℝ) (v : X → EuclideanSpace ℝ (Fin 4)) (p : X)
    (χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))) (r δ ε : ℝ) : Prop where
  /-- The function is standard in the chart. -/
  morse : IsMorseChart f p 1 χ
  /-- The field is linear in the chart. -/
  linear : IsLinearChart v p 1 χ
  /-- The cube lies in the chart. -/
  subset_target : coordBox r ⊆ χ.target
  /-- The cube is not a point. -/
  r_pos : 0 < r
  /-- The band has positive width. -/
  δ_pos : 0 < δ
  /-- The legs have positive radius. -/
  ε_pos : 0 < ε
  /-- The tube stays below the upper level. -/
  sq_le : ε ^ 2 ≤ δ
  /-- The cube is large against the tube. -/
  add_sq_lt : δ + ε ^ 2 < r ^ 2
  /-- The band is compact. -/
  isCompact_band : IsCompact (f ⁻¹' Icc (f p - δ) (f p + δ))
  /-- The saddle is the only critical point of the band. -/
  eq_of_mem_band : ∀ q, IsCriticalPoint (𝓡 4) f q → f q ∈ Icc (f p - δ) (f p + δ) → q = p

/-- The leg of sign `s` in the level below the saddle. -/
def saddleLeg (χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))) (δ ε s : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : X :=
  χ.symm (cap δ s (squeezed ε w))

/-- The tube across the saddle. -/
def saddleBoxTube (χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))) (δ ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : X :=
  χ.symm (tube δ ε w)

/-- Squeezing lands in the open unit interval. -/
theorem SaddleTube.shrink_lt_one (t : ℝ) : shrink t < 1 := by
  rw [shrink, div_lt_one (sqrt_pos.2 (by positivity))]
  refine (le_abs_self t).trans_lt ?_
  rw [← sqrt_sq_eq_abs]
  exact sqrt_lt_sqrt (sq_nonneg _) (lt_one_add _)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] in
/-- Near the outer end the tube is the negative leg. -/
theorem saddleBoxTube_of_ge (χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))) {δ ε : ℝ}
    (hε : 0 < ε) {w : EuclideanSpace ℝ (Fin 3)} (h : 3 / 4 ≤ ‖w‖) :
    saddleBoxTube χ δ ε w = saddleLeg χ δ ε (-1) w := by
  rw [saddleBoxTube, tube_of_ge hε h, saddleLeg]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] in
/-- Near the inner end the tube is the positive leg over the radius reversed. -/
theorem saddleBoxTube_of_le (χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))) {δ ε : ℝ}
    (hε : 0 < ε) {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) (h : ‖w‖ ≤ 1 / 4) :
    saddleBoxTube χ δ ε w = saddleLeg χ δ ε 1 (((1 - ‖w‖) / ‖w‖) • w) := by
  rw [saddleBoxTube, tube_of_le hε hw h, saddleLeg]

namespace IsSaddleBox

variable {p : X} {χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))} {r δ ε : ℝ}
  (hb : IsSaddleBox f v p χ r δ ε) {s : ℝ} {w : EuclideanSpace ℝ (Fin 3)}

include hb

omit [IsManifold (𝓡 4) ∞ X] in
/-- The legs are small against the cube. -/
theorem ε_lt : ε < r :=
  lt_of_pow_lt_pow_left₀ 2 hb.r_pos.le (by linarith [hb.δ_pos, hb.add_sq_lt])

omit hb [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] in
/-- Points with small coordinates are in the cube. -/
theorem point_mem_coordBox {x : ℝ} {y : EuclideanSpace ℝ (Fin 3)} (hx : |x| ≤ r) (hy : ‖y‖ ≤ r) :
    point x y ∈ coordBox r := fun l =>
  Fin.cases hx (fun m => (PiLp.norm_apply_le y m).trans hy) l

omit [IsManifold (𝓡 4) ∞ X] in
/-- The height over a cap is small against the cube. -/
theorem sqrt_lt {ρ : ℝ} (h : ρ ^ 2 ≤ ε ^ 2) : √(δ + ρ ^ 2) < r :=
  (sqrt_le_sqrt (by linarith)).trans_lt
    ((sqrt_lt_sqrt (by have := hb.δ_pos; positivity) hb.add_sq_lt).trans_eq (sqrt_sq hb.r_pos.le))

omit [IsManifold (𝓡 4) ∞ X] in
/-- Legs lie in the cube. -/
theorem cap_mem_coordBox (hs : s = 1 ∨ s = -1) {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < ε) :
    cap δ s y ∈ coordBox r := by
  refine point_mem_coordBox ?_ (hy.trans hb.ε_lt).le
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  rcases hs with rfl | rfl <;>
    simpa using (hb.sqrt_lt (sq_le_sq' (by linarith [norm_nonneg y, hb.ε_pos]) hy.le)).le

omit [IsManifold (𝓡 4) ∞ X] in
/-- The tube stays strictly inside the cube across the saddle. -/
theorem abs_height_lt (t : ℝ) : |height δ ε t| < r := by
  refine lt_of_le_of_lt ?_ (hb.sqrt_lt (ρ := radius ε t) (sq_le_sq' ?_ ?_))
  · rw [height, abs_neg, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_left (sqrt_nonneg _) (abs_step_le t)
  · linarith [radius_pos hb.ε_pos t, hb.ε_pos]
  · exact (mul_le_of_le_one_right hb.ε_pos.le (shrink_lt_one _).le)

omit [IsManifold (𝓡 4) ∞ X] in
/-- The distance of the tube from the axis is its radius. -/
theorem norm_tube_snd (hw : w ≠ 0) : ‖(radius ε ‖w‖ / ‖w‖) • w‖ = radius ε ‖w‖ := by
  rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (radius_pos hb.ε_pos _).le,
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]

omit [IsManifold (𝓡 4) ∞ X] in
/-- The radius of the tube is small against the cube. -/
theorem radius_lt_r (t : ℝ) : radius ε t < r :=
  lt_of_le_of_lt (mul_le_of_le_one_right hb.ε_pos.le (shrink_lt_one _).le) hb.ε_lt

omit [IsManifold (𝓡 4) ∞ X] in
/-- The tube lies in the cube. -/
theorem tube_mem_coordBox (hw : w ≠ 0) : tube δ ε w ∈ coordBox r :=
  point_mem_coordBox (hb.abs_height_lt _).le
    ((hb.norm_tube_snd hw).trans_le (hb.radius_lt_r _).le)

omit [IsManifold (𝓡 4) ∞ X] in
/-- The value at a point of the cube. -/
theorem apply_symm {x : ℝ} {y : EuclideanSpace ℝ (Fin 3)} (h : point x y ∈ coordBox r) :
    f (χ.symm (point x y)) = f p - x ^ 2 + ‖y‖ ^ 2 := by
  have := hb.morse.2.2.2 _ (χ.map_target (hb.subset_target h))
  rw [χ.right_inv (hb.subset_target h)] at this
  rw [this, show ∑ l, morseSign 1 l * point x y l ^ 2 = morseForm 1 (point x y) from rfl,
    morseForm_point]
  ring

omit [IsManifold (𝓡 4) ∞ X] in
/-- The legs lie in the level below. -/
theorem apply_leg (hs : s = 1 ∨ s = -1) : f (saddleLeg χ δ ε s w) = f p - δ := by
  have hy := norm_squeezed_lt hb.ε_pos w
  rw [saddleLeg, cap, hb.apply_symm (hb.cap_mem_coordBox hs hy), mul_pow,
    sq_sqrt (by have := hb.δ_pos; positivity)]
  rcases hs with rfl | rfl <;> ring

omit [IsManifold (𝓡 4) ∞ X] in
/-- The tube lies in the band. -/
theorem apply_tube (hw : w ≠ 0) : f (saddleBoxTube χ δ ε w) ∈ Icc (f p - δ) (f p + δ) := by
  rw [saddleBoxTube, tube, hb.apply_symm (hb.tube_mem_coordBox hw), hb.norm_tube_snd hw,
    height, neg_sq, mul_pow, sq_sqrt (by have := hb.δ_pos; positivity)]
  set ρ := radius ε ‖w‖
  have hρ : ρ ^ 2 ≤ ε ^ 2 :=
    sq_le_sq' (by linarith [radius_pos hb.ε_pos ‖w‖, hb.ε_pos])
      (mul_le_of_le_one_right hb.ε_pos.le (shrink_lt_one _).le)
  have hS : step ‖w‖ ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_step_le _)
  have h0 : 0 ≤ δ + ρ ^ 2 := by have := hb.δ_pos; positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hS h0, sq_nonneg ρ]
  · nlinarith [hb.sq_le, mul_nonneg (sq_nonneg (step ‖w‖)) h0]

omit [IsManifold (𝓡 4) ∞ X] in
/-- Distinct parameters give distinct points of the legs. -/
theorem leg_injective {s' : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    {w' : EuclideanSpace ℝ (Fin 3)} (h : saddleLeg χ δ ε s w = saddleLeg χ δ ε s' w') :
    s = s' ∧ w = w' := by
  have e := χ.symm.injOn (hb.subset_target (hb.cap_mem_coordBox hs (norm_squeezed_lt hb.ε_pos w)))
    (hb.subset_target (hb.cap_mem_coordBox hs' (norm_squeezed_lt hb.ε_pos w'))) h
  rw [cap, cap, point_inj] at e
  obtain ⟨hx, hy⟩ := e
  have hw := squeezed_injective hb.ε_pos hy
  subst hw
  exact ⟨mul_right_cancel₀ (sqrt_pos.2 (by have := hb.δ_pos; positivity)).ne' hx, rfl⟩

variable [T2Space X] (hg : IsGradientLike f v) (hφ : IsFlowOf φ v)
  (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
  (hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X))

include hφ hv in
/-- In the cube the flow is linear. -/
theorem flow_symm {z z' : EuclideanSpace ℝ (Fin 4)} {t : ℝ} (h : linFlow 1 t z = z')
    (hz : z ∈ coordBox r) (hz' : z' ∈ coordBox r) : φ t (χ.symm z) = χ.symm z' :=
  h ▸ hb.linear.flow_symm hφ hv hb.subset_target hz (h.symm ▸ hz')

include hg hφ hf hv in
/-- An orbit through the cube off the axis does not tend forwards to the saddle. -/
theorem not_tendsto_atTop {x : ℝ} {y : EuclideanSpace ℝ (Fin 3)} (hx : |x| < r) (hy : ‖y‖ < r)
    (hy0 : y ≠ 0) : ¬ Tendsto (fun t => φ t (χ.symm (point x y))) atTop (𝓝 p) := by
  intro h
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  set τ := log (r / ‖y‖)
  have hτ : 0 ≤ τ := log_nonneg (by rw [le_div_iff₀ hn, one_mul]; exact hy.le)
  have hny : ‖exp τ • y‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (exp_nonneg _), exp_log (div_pos hb.r_pos hn),
      div_mul_cancel₀ _ hn.ne']
  have hxle : |exp (-τ) * x| ≤ |x| := by
    rw [abs_mul, abs_exp]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 (by linarith))
  have h0 := point_mem_coordBox hx.le hy.le
  have h1 := point_mem_coordBox (hxle.trans hx.le) hny.le
  have hfl := hb.flow_symm hφ hv (linFlow_point τ x y) h0 h1
  have hle : f (φ τ (χ.symm (point x y))) ≤ f p :=
    (hg.monotone_height hφ hf _).ge_of_tendsto ((hf.continuous.tendsto p).comp h) τ
  rw [hfl, hb.apply_symm h1, hny] at hle
  have : (exp (-τ) * x) ^ 2 < r ^ 2 := sq_lt_sq.2 (by
    rw [abs_of_pos hb.r_pos]; exact hxle.trans_lt hx)
  linarith

include hφ hv in
/-- An orbit through a point of the plane of the cube tends backwards to the saddle. -/
theorem tendsto_atBot_of_zero {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ r) :
    Tendsto (fun t => φ t (χ.symm (point 0 y))) atBot (𝓝 p) := by
  have h0 : point 0 y ∈ coordBox r := point_mem_coordBox (by simpa using hb.r_pos.le) hy
  refine (hb.linear.tendsto_atBot_iff hφ hv hb.r_pos hb.subset_target).2 ⟨0, ?_, ?_, fun l hl => ?_⟩
  · rw [hφ.map_zero]; exact χ.map_target (hb.subset_target h0)
  · rwa [hφ.map_zero, χ.right_inv (hb.subset_target h0)]
  · rw [hφ.map_zero, χ.right_inv (hb.subset_target h0)]
    obtain rfl : l = 0 := by
      by_contra hne
      obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 hne
      simp [morseSign] at hl
      norm_num at hl
    rfl

omit hb in
include hg hφ hf in
/-- An orbit tending backwards to a point stays above it. -/
theorem le_of_tendsto_atBot {x : X} (h : Tendsto (fun t => φ t x) atBot (𝓝 p)) (t : ℝ) :
    f p ≤ f (φ t x) :=
  (hg.monotone_height hφ hf _).le_of_tendsto ((hf.continuous.tendsto p).comp h) t

omit [IsManifold (𝓡 4) ∞ X] [T2Space X] in
/-- The level below is regular. -/
theorem level_lower_ne (q : X) (hq : IsCriticalPoint (𝓡 4) f q) : f q ≠ f p - δ := fun e => by
  have := hb.eq_of_mem_band q hq ⟨e.ge, by linarith [hb.δ_pos]⟩
  rw [this] at e
  linarith [hb.δ_pos]

omit [IsManifold (𝓡 4) ∞ X] [T2Space X] in
/-- The level above is regular. -/
theorem level_upper_ne (q : X) (hq : IsCriticalPoint (𝓡 4) f q) : f q ≠ f p + δ := fun e => by
  have := hb.eq_of_mem_band q hq ⟨by linarith [hb.δ_pos], e.le⟩
  rw [this] at e
  linarith [hb.δ_pos]

variable (hinj : InjOn f {q | IsCriticalPoint (𝓡 4) f q})

include hg hφ hf hinj in
/-- A point of the band not tending forwards to the saddle reaches the level above. -/
theorem mem_levelReach_upper {z : X} (hz : f z ∈ Icc (f p - δ) (f p + δ))
    (h : ¬ Tendsto (fun t => φ t z) atTop (𝓝 p)) : z ∈ levelReach f φ (f p + δ) := by
  rcases hg.mem_levelReach_or_tendsto_atTop hφ hf hinj hz.2
    (hb.isCompact_band.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
      (preimage_mono (Icc_subset_Icc_left hz.1))) with h' | ⟨q, hq, hqI, hlim⟩
  · exact h'
  · exact absurd (hb.eq_of_mem_band q hq ⟨hz.1.trans hqI.1, hqI.2⟩ ▸ hlim) h

include hg hφ hf hv hinj in
/-- The tube reaches the level above. -/
theorem saddleBoxTube_mem_levelReach (hw : w ≠ 0) :
    saddleBoxTube χ δ ε w ∈ levelReach f φ (f p + δ) :=
  hb.mem_levelReach_upper hg hφ hf hinj (hb.apply_tube hw)
    (hb.not_tendsto_atTop hg hφ hf hv (hb.abs_height_lt _)
      ((hb.norm_tube_snd hw).trans_lt (hb.radius_lt_r _))
      (smul_ne_zero (div_pos (radius_pos hb.ε_pos _) (norm_pos_iff.2 hw)).ne' hw))

include hg hφ hf hv in
/-- A point of the lower level tending forwards to the saddle is the centre of a leg. -/
theorem eq_centre_of_tendsto {z : X} (hz : f z = f p - δ)
    (h : Tendsto (fun t => φ t z) atTop (𝓝 p)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ z = saddleLeg χ δ ε s 0 := by
  obtain ⟨t, hsrc, hbox, hzero⟩ :=
    (hb.linear.tendsto_atTop_iff hφ hv hb.r_pos hb.subset_target).1 h
  obtain ⟨x, y, hxy⟩ := exists_point (χ (φ t z))
  have hy : y = 0 := PiLp.ext fun l => by
    have := hzero l.succ (by simp [morseSign])
    rwa [hxy, point_succ] at this
  rw [hy] at hxy
  have hx : |x| ≤ r := by simpa [hxy] using hbox 0
  have hz' : φ t z = χ.symm (point x 0) := by rw [← hxy, χ.left_inv hsrc]
  have hnc : ¬ IsCriticalPoint (𝓡 4) f z := fun hq => hb.level_lower_ne z hq hz
  have hx0 : x ≠ 0 := by
    rintro rfl
    have e : φ t z = p := by
      rw [hz', show point 0 (0 : EuclideanSpace ℝ (Fin 3)) = 0 from
        PiLp.ext fun l => Fin.cases rfl (fun _ => rfl) l, ← hb.linear.map_center,
        χ.left_inv hb.linear.mem_source]
    have : z = p := by
      rw [← hφ.map_zero z, ← neg_add_cancel t, hφ.map_add, e, hb.linear.flow_center hφ hv]
    rw [this] at hz
    linarith [hb.δ_pos]
  obtain ⟨s, hs, hsx⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ x = s * |x| := by
    rcases hx0.lt_or_gt with h | h
    · exact ⟨-1, .inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, .inl rfl, by rw [abs_of_pos h]; ring⟩
  refine ⟨s, hs, ?_⟩
  have h1 : (point x 0) ∈ coordBox r := hxy ▸ hbox
  have h2 := hb.cap_mem_coordBox hs (y := 0) (by simpa using hb.ε_pos)
  have hlin : linFlow 1 (log (|x| / √δ)) (point x 0) = cap δ s 0 := by
    rw [linFlow_point, cap, point_inj, exp_neg,
      exp_log (div_pos (abs_pos.2 hx0) (sqrt_pos.2 hb.δ_pos))]
    refine ⟨?_, smul_zero _⟩
    have := sqrt_pos.2 hb.δ_pos
    have hpos := abs_pos.2 hx0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    field_simp
    linarith
  have hfl := hb.flow_symm hφ hv hlin h1 h2
  rw [← hz', ← hφ.map_add] at hfl
  have hleg : saddleLeg χ δ ε s 0 = φ (log (|x| / √δ) + t) z := by
    rw [hfl, saddleLeg, squeezed_zero]
  have h3 := hb.apply_leg hs (w := 0)
  rw [hleg] at h3
  have := (hg.strictMono_height hφ hf hnc).injective
    (h3.trans (by rw [hφ.map_zero]; exact hz.symm) :
      f (φ (log (|x| / √δ) + t) z) = f (φ 0 z))
  rw [hleg, this, hφ.map_zero]

include hg hφ hf hv hinj in
/-- A point of the lower level other than the two centres reaches the level above. -/
theorem mem_levelReach_of_lower {z : X} (hz : f z = f p - δ)
    (h : ∀ s : ℝ, s = 1 ∨ s = -1 → z ≠ saddleLeg χ δ ε s 0) :
    z ∈ levelReach f φ (f p + δ) :=
  hb.mem_levelReach_upper hg hφ hf hinj (by rw [hz]; exact ⟨le_rfl, by linarith [hb.δ_pos]⟩)
    fun hl => by
      obtain ⟨s, hs, e⟩ := hb.eq_centre_of_tendsto hg hφ hf hv hz hl
      exact h s hs e

include hg hφ hf hv in
/-- The centres of the legs do not reach the level above. -/
theorem leg_zero_notMem_levelReach (hs : s = 1 ∨ s = -1) :
    saddleLeg χ δ ε s 0 ∉ levelReach f φ (f p + δ) := by
  rintro ⟨t, ht⟩
  have h0 := hb.cap_mem_coordBox hs (y := 0) (by simpa using hb.ε_pos)
  have hl : Tendsto (fun t => φ t (χ.symm (cap δ s 0))) atTop (𝓝 p) := by
    refine (hb.linear.tendsto_atTop_iff hφ hv hb.r_pos hb.subset_target).2
      ⟨0, ?_, ?_, fun l hl => ?_⟩
    · rw [hφ.map_zero]; exact χ.map_target (hb.subset_target h0)
    · rwa [hφ.map_zero, χ.right_inv (hb.subset_target h0)]
    · rw [hφ.map_zero, χ.right_inv (hb.subset_target h0)]
      obtain ⟨m, rfl⟩ : ∃ m, Fin.succ m = l := Fin.exists_succ_eq.2 fun e => by
        simp [e, morseSign] at hl
        norm_num at hl
      rfl
  rw [saddleLeg, squeezed_zero] at ht
  have := (hg.monotone_height hφ hf _).ge_of_tendsto ((hf.continuous.tendsto p).comp hl) t
  linarith [hb.δ_pos]

include hg hφ hf hv hinj in
/-- An orbit of the level above meets the level below or the tube. -/
theorem reach_or_tube {x : X} (hx : f x = f p + δ) :
    x ∈ levelReach f φ (f p - δ) ∨
      ∃ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 ∧ ‖w‖ < 1 ∧ ∃ t, φ t (saddleBoxTube χ δ ε w) = x := by
  rcases hg.mem_levelReach_or_tendsto_atBot hφ hf hinj (c := f p - δ)
    (by rw [hx]; linarith [hb.δ_pos]) (hx ▸ hb.isCompact_band) with h | ⟨q, hq, hqI, hl⟩
  · exact .inl h
  refine .inr ?_
  rw [hx] at hqI
  rw [hb.eq_of_mem_band q hq hqI] at hl
  obtain ⟨t, hsrc, hbox, hzero⟩ :=
    (hb.linear.tendsto_atBot_iff hφ hv hb.r_pos hb.subset_target).1 hl
  obtain ⟨a, y, hay⟩ := exists_point (χ (φ t x))
  have ha : a = 0 := by
    have := hzero 0 (by simp [morseSign])
    rwa [hay, point_zero] at this
  rw [ha] at hay
  have hz : φ t x = χ.symm (point 0 y) := by rw [← hay, χ.left_inv hsrc]
  have hy0 : y ≠ 0 := by
    rintro rfl
    have e : φ t x = p := by
      rw [hz, show point 0 (0 : EuclideanSpace ℝ (Fin 3)) = 0 from
        PiLp.ext fun l => Fin.cases rfl (fun _ => rfl) l, ← hb.linear.map_center,
        χ.left_inv hb.linear.mem_source]
    have : x = p := by
      rw [← hφ.map_zero x, ← neg_add_cancel t, hφ.map_add, e, hb.linear.flow_center hφ hv]
    rw [this] at hx
    linarith [hb.δ_pos]
  have hn := norm_pos_iff.2 hy0
  set w : EuclideanSpace ℝ (Fin 3) := (1 / (2 * ‖y‖)) • y
  have hwn : ‖w‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have hw : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hwn]; norm_num)
  have hh : height δ ε (1 / 2) = 0 := by
    rw [height, step, show (2 : ℝ) * (1 / 2) - 1 / 2 = 1 / 2 by norm_num, smoothTransition_half]
    norm_num
  set ρ := radius ε (1 / 2)
  have hρ : 0 < ρ := radius_pos hb.ε_pos _
  have htube : tube δ ε w = point 0 ((ρ / ‖y‖) • y) := by
    rw [tube, hwn, hh, smul_smul]
    congr 2
    field_simp
    rfl
  have hlin : linFlow 1 (log (‖y‖ / ρ)) (tube δ ε w) = point 0 y := by
    rw [htube, linFlow_point, exp_log (div_pos hn hρ), smul_smul,
      show ‖y‖ / ρ * (ρ / ‖y‖) = 1 by field_simp, one_smul, mul_zero]
  refine ⟨w, hw, by rw [hwn]; norm_num, -t + log (‖y‖ / ρ), ?_⟩
  rw [hφ.map_add, saddleBoxTube, hb.flow_symm hφ hv hlin (hb.tube_mem_coordBox hw) (hay ▸ hbox),
    ← hz, ← hφ.map_add, neg_add_cancel, hφ.map_zero]

include hφ hv in
/-- The orbit of a point of a leg within the unit ball, other than the centre, meets the tube. -/
theorem exists_flow_tube_eq_leg (hs : s = 1 ∨ s = -1) (hw : w ≠ 0) (hw1 : ‖w‖ < 1) :
    ∃ w' : EuclideanSpace ℝ (Fin 3), w' ≠ 0 ∧ ‖w'‖ < 1 ∧
      ∃ t, φ t (saddleBoxTube χ δ ε w') = saddleLeg χ δ ε s w := by
  have hy0 : squeezed ε w ≠ 0 := fun e =>
    hw (squeezed_injective hb.ε_pos (e.trans squeezed_zero.symm))
  obtain ⟨w', hw', hw'1, t, ht⟩ := exists_linFlow_tube_eq hb.δ_pos hb.ε_pos hs hy0 (by
    rw [norm_squeezed hb.ε_pos]
    exact mul_lt_mul_of_pos_left (shrink_strictMono hw1) hb.ε_pos)
  exact ⟨w', hw', hw'1, t, hb.flow_symm hφ hv ht (hb.tube_mem_coordBox hw')
    (hb.cap_mem_coordBox hs (norm_squeezed_lt hb.ε_pos w))⟩

include hg hφ hf hv in
/-- The orbit of the tube meets the level below only on the legs within the unit ball, and then
the linear flow leads there. -/
theorem exists_leg_of_flow_tube {q : X} {t : ℝ} (hw : w ≠ 0) (hw1 : ‖w‖ < 1)
    (hq : f q = f p - δ) (h : φ t (saddleBoxTube χ δ ε w) = q) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ w' : EuclideanSpace ℝ (Fin 3), ‖w'‖ < 1 ∧
      q = saddleLeg χ δ ε s w' ∧ linFlow 1 t (tube δ ε w) = cap δ s (squeezed ε w') := by
  have hnorm := hb.norm_tube_snd hw
  have hh : height δ ε ‖w‖ ≠ 0 := fun e => by
    have hl : Tendsto (fun t => φ t (saddleBoxTube χ δ ε w)) atBot (𝓝 p) := by
      rw [saddleBoxTube, tube, e]
      exact hb.tendsto_atBot_of_zero hφ hv (hnorm.trans_le (hb.radius_lt_r _).le)
    have := le_of_tendsto_atBot hg hφ hf hl t
    rw [h, hq] at this
    linarith [hb.δ_pos]
  obtain ⟨s, hs, y, τ, -, hy, hlin⟩ := exists_linFlow_cap_eq hb.δ_pos hb.ε_pos hw hw1 hh
  obtain ⟨w', hw'⟩ := exists_squeezed_eq hb.ε_pos
    (hy.trans (mul_lt_of_lt_one_right hb.ε_pos (shrink_lt_one 1)))
  rw [← hw'] at hlin hy
  have hw'1 : ‖w'‖ < 1 := by
    rw [norm_squeezed hb.ε_pos] at hy
    exact shrink_strictMono.lt_iff_lt.1 (lt_of_mul_lt_mul_left hy hb.ε_pos.le)
  have hfl := hb.flow_symm hφ hv hlin (hb.tube_mem_coordBox hw)
    (hb.cap_mem_coordBox hs (norm_squeezed_lt hb.ε_pos w'))
  have hq' : f (φ τ (saddleBoxTube χ δ ε w)) = f p - δ :=
    (congrArg f hfl).trans (hb.apply_leg hs (w := w'))
  have hτ : τ = t :=
    (hg.levelTime_eq hφ hf hb.level_lower_ne hq').symm.trans
      (hg.levelTime_eq hφ hf hb.level_lower_ne (h ▸ hq))
  exact ⟨s, hs, w', hw'1, by rw [← h, ← hτ]; exact hfl, hτ ▸ hlin⟩

include hg hφ hf hv in
/-- The tube meets each orbit once. -/
theorem eq_of_flow_tube {w' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hw : w ≠ 0) (hw1 : ‖w‖ < 1)
    (hw' : w' ≠ 0) (hw'1 : ‖w'‖ < 1) (h : φ t (saddleBoxTube χ δ ε w) = saddleBoxTube χ δ ε w') :
    w = w' := by
  by_cases hh : height δ ε ‖w‖ = 0 ∧ height δ ε ‖w'‖ = 0
  · -- both on the plane, at one height
    have hs : ∀ {t : ℝ}, height δ ε t = 0 → radius ε t = ε * shrink (1 / 2) := fun {t} e => by
      have hst : step t = 0 := by
        simpa [height, (sqrt_pos.2 (show 0 < δ + radius ε t ^ 2 by
          have := hb.δ_pos; positivity)).ne'] using e
      rw [radius, waist, hst, mul_zero, add_zero]
    have hval : f (saddleBoxTube χ δ ε w') = f (saddleBoxTube χ δ ε w) := by
      rw [saddleBoxTube, saddleBoxTube, tube, tube, hb.apply_symm (hb.tube_mem_coordBox hw),
        hb.apply_symm (hb.tube_mem_coordBox hw'), hb.norm_tube_snd hw, hb.norm_tube_snd hw',
        hh.1, hh.2, hs hh.1, hs hh.2]
    have hnc : ¬ IsCriticalPoint (𝓡 4) f (saddleBoxTube χ δ ε w) := fun hq => by
      have e := hb.eq_of_mem_band _ hq (hb.apply_tube hw)
      have hv' := congrArg f e
      rw [saddleBoxTube, tube, hb.apply_symm (hb.tube_mem_coordBox hw), hb.norm_tube_snd hw, hh.1]
        at hv'
      nlinarith [radius_pos hb.ε_pos ‖w‖]
    have ht : t = 0 := (hg.strictMono_height hφ hf hnc).injective (by
      simp only [h, hφ.map_zero]; exact hval)
    rw [ht, hφ.map_zero] at h
    have e := χ.symm.injOn (hb.subset_target (hb.tube_mem_coordBox hw))
      (hb.subset_target (hb.tube_mem_coordBox hw')) h
    exact eq_of_linFlow_tube_eq hb.δ_pos hb.ε_pos hw hw' (τ := 0) (by rw [linFlow_zero, e])
  · -- both reach the level below at one point
    have key : ∀ {a b : EuclideanSpace ℝ (Fin 3)} {t : ℝ}, a ≠ 0 → ‖a‖ < 1 → b ≠ 0 → ‖b‖ < 1 →
        height δ ε ‖a‖ ≠ 0 → φ t (saddleBoxTube χ δ ε a) = saddleBoxTube χ δ ε b → a = b := by
      intro a b t ha ha1 hb0 hb1 hne hab
      obtain ⟨s, hs, y, τ, -, hy, hlin⟩ := exists_linFlow_cap_eq hb.δ_pos hb.ε_pos ha ha1 hne
      have hye : ‖y‖ < ε := hy.trans (mul_lt_of_lt_one_right hb.ε_pos (shrink_lt_one 1))
      have hfl := hb.flow_symm hφ hv hlin (hb.tube_mem_coordBox ha) (hb.cap_mem_coordBox hs hye)
      obtain ⟨w₀, hw₀⟩ := exists_squeezed_eq hb.ε_pos hye
      have hq : f (φ τ (saddleBoxTube χ δ ε a)) = f p - δ := by
        refine (congrArg f hfl).trans ?_
        rw [← hw₀]
        exact hb.apply_leg hs (w := w₀)
      have hbq : φ (τ + -t) (saddleBoxTube χ δ ε b) = φ τ (saddleBoxTube χ δ ε a) := by
        rw [← hab, ← hφ.map_add, add_assoc, neg_add_cancel, add_zero]
      obtain ⟨s', hs', w₁, -, hleg, hlin'⟩ :=
        hb.exists_leg_of_flow_tube hg hφ hf hv hb0 hb1 hq hbq
      have e : saddleLeg χ δ ε s w₀ = saddleLeg χ δ ε s' w₁ := by
        rw [← hleg, saddleLeg, hw₀]; exact hfl.symm
      obtain ⟨rfl, rfl⟩ := hb.leg_injective hs hs' e
      rw [← hw₀] at hlin
      refine eq_of_linFlow_tube_eq hb.δ_pos hb.ε_pos ha hb0 (τ := -(τ + -t) + τ) ?_
      rw [linFlow_add, hlin, ← hlin', ← linFlow_add, neg_add_cancel, linFlow_zero]
    by_cases h1 : height δ ε ‖w‖ = 0
    · have h2 : height δ ε ‖w'‖ ≠ 0 := fun h2 => hh ⟨h1, h2⟩
      exact (key hw' hw'1 hw hw1 h2 (t := -t)
        (by rw [← h, ← hφ.map_add, neg_add_cancel, hφ.map_zero])).symm
    · exact key hw hw1 hw' hw'1 h1 h

end IsSaddleBox

end Canon

end
