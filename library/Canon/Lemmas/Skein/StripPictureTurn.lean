/-
Full turns of a straight strip of a picture of a framed link.
-/
import Canon.Lemmas.Skein.StripTubePicture
import Canon.Lemmas.Skein.StripTurn

/-!
# Turning a straight strip of a picture

Let the bands of a framed link `L` of an oriented 3-manifold show a picture `P` in a chart, and
let a straight strip of the picture, with centre `q` and half-width vector `d` over the heights
`[y₀, y₁]`, be a window of one of the bands, alone in the tube with square cross-sections about
it (`Skein.StripTube.sqTube`).  If the picture `P'` of a framed link `L'` differs from `P` only
in that the half-width vector is turned, at the height `y`, by an angle `θ y` going from `0` to
`2πk`, then `[L'] = (-A³)^k [L]` in the Kauffman bracket skein module.  This is the one-strand
lemma `Skein.SkeinModule.mk_eq_zpow_smul_of_tube_turn` in the language of pictures.
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripTube

/-- The tube with square cross-sections about the straight strip with centre `q` and half-width
vector `d` over the heights `[y₀, y₁]`: the sides of the squares are parallel and orthogonal to
`d`, of half-length `12 ‖d‖`. -/
def sqTube (y₀ y₁ : ℝ) (q d : ℂ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Icc y₀ y₁ ∧ ∃ ζ : ℂ, |ζ.re| ≤ 12 ∧ |ζ.im| ≤ 12 ∧ cx p = q + ζ * d}

/-- The square tube lies in the round tube of radius `17 ‖d‖`. -/
theorem sqTube_subset (y₀ y₁ : ℝ) (q d : ℂ) :
    sqTube y₀ y₁ q d ⊆ {p | p 0 ∈ Icc y₀ y₁ ∧ ‖cx p - q‖ ≤ 17 * ‖d‖} := by
  rintro p ⟨hJ, ζ, h1, h2, hp⟩
  refine ⟨hJ, ?_⟩
  rw [hp, add_sub_cancel_left, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h3 : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h4 : ζ.re ^ 2 ≤ 144 := by nlinarith [abs_le.1 h1]
  have h5 : ζ.im ^ 2 ≤ 144 := by nlinarith [abs_le.1 h2]
  nlinarith [norm_nonneg ζ]

/-- The affine function carrying `[-3, 3]` to `[y₀, y₁]`. -/
def windowHeight (y₀ y₁ t : ℝ) : ℝ := y₀ + (y₁ - y₀) * ((t + 3) / 6)

/-- The affine function `windowHeight y₀ y₁` carries `[-3, 3]` into `[y₀, y₁]`. -/
theorem windowHeight_mem {y₀ y₁ t : ℝ} (hy : y₀ ≤ y₁) (ht : t ∈ Icc (-3 : ℝ) 3) :
    windowHeight y₀ y₁ t ∈ Icc y₀ y₁ := by
  have h1 : 0 ≤ (t + 3) / 6 := by linarith [ht.1]
  have h2 : (t + 3) / 6 ≤ 1 := by linarith [ht.2]
  constructor
  · unfold windowHeight
    nlinarith
  · unfold windowHeight
    nlinarith

/-- A strip with constant centre as a strip in the parameter of the window. -/
theorem graphStrip_eq (y₀ y₁ : ℝ) (q : ℂ) (D : ℝ → ℂ) (p : ℝ × ℝ) :
    StripTurn.graphStrip (windowHeight y₀ y₁) (fun _ => (q.re, q.im))
      (fun t => ((D (windowHeight y₀ y₁ t)).re, (D (windowHeight y₀ y₁ t)).im)) p =
      pt (windowHeight y₀ y₁ p.1) (q + p.2 * D (windowHeight y₀ y₁ p.1)) := by
  ext i
  fin_cases i <;> simp [StripTurn.graphStrip, pt]

/-- The strip in the parameter of the window sweeps out the strip over `[y₀, y₁]`. -/
theorem graphStrip_image {y₀ y₁ : ℝ} (hy : y₀ < y₁) (q : ℂ) (D : ℝ → ℂ) :
    StripTurn.graphStrip (windowHeight y₀ y₁) (fun _ => (q.re, q.im))
      (fun t => ((D (windowHeight y₀ y₁ t)).re, (D (windowHeight y₀ y₁ t)).im)) ''
        (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) = strip (fun _ => q) D ∩ slab (Icc y₀ y₁) := by
  ext p
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    rw [graphStrip_eq]
    exact ⟨⟨s, abs_le.2 hs, rfl⟩, windowHeight_mem hy.le ht⟩
  · rintro ⟨⟨s, hs, hp⟩, hJ⟩
    have hpos : 0 < y₁ - y₀ := by linarith
    have hJ' : p 0 ∈ Icc y₀ y₁ := hJ
    have hw : windowHeight y₀ y₁ (6 * ((p 0 - y₀) / (y₁ - y₀)) - 3) = p 0 := by
      unfold windowHeight
      field_simp
      ring
    refine ⟨(6 * ((p 0 - y₀) / (y₁ - y₀)) - 3, s), ⟨⟨?_, ?_⟩, abs_le.1 hs⟩, ?_⟩
    · have : 0 ≤ (p 0 - y₀) / (y₁ - y₀) := div_nonneg (by linarith [hJ'.1]) hpos.le
      linarith
    · have : (p 0 - y₀) / (y₁ - y₀) ≤ 1 := by
        rw [div_le_one hpos]
        linarith [hJ'.2]
      linarith
    · rw [graphStrip_eq]
      simp only [hw]
      rw [ext_iff]
      exact ⟨rfl, hp.symm⟩

/-- The tube of the one-strand lemma about a straight strip is the square tube. -/
theorem tubeChart_image {y₀ y₁ : ℝ} (hy : y₀ < y₁) (q d : ℂ) :
    StripTurn.tubeChart (windowHeight y₀ y₁) (fun _ => (q.re, q.im)) (fun _ => (d.re, d.im)) ''
      standardBall = sqTube y₀ y₁ q d := by
  have hform : ∀ x : EuclideanSpace ℝ (Fin 3),
      StripTurn.tubeChart (windowHeight y₀ y₁) (fun _ => (q.re, q.im)) (fun _ => (d.re, d.im)) x =
        pt (windowHeight y₀ y₁ (x 0)) (q + (4 * ((x 1 : ℂ) + (x 2 : ℂ) * I)) * d) := by
    intro x
    ext i
    fin_cases i <;> simp [StripTurn.tubeChart, pt] <;> ring
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hform]
    refine ⟨windowHeight_mem hy.le (abs_le.1 (hx 0)), 4 * ((x 1 : ℂ) + (x 2 : ℂ) * I), ?_, ?_,
      rfl⟩
    · have h1 := hx 1
      have h3 : (4 * ((x 1 : ℂ) + (x 2 : ℂ) * I)).re = 4 * x 1 := by simp
      rw [h3, abs_mul]
      norm_num
      linarith
    · have h2 := hx 2
      have h3 : (4 * ((x 1 : ℂ) + (x 2 : ℂ) * I)).im = 4 * x 2 := by simp
      rw [h3, abs_mul]
      norm_num
      linarith
  · rintro ⟨hJ, ζ, h1, h2, hp⟩
    have hpos : 0 < y₁ - y₀ := by linarith
    have hJ' : p 0 ∈ Icc y₀ y₁ := hJ
    have hw : windowHeight y₀ y₁ (6 * ((p 0 - y₀) / (y₁ - y₀)) - 3) = p 0 := by
      unfold windowHeight
      field_simp
      ring
    refine ⟨!₂[6 * ((p 0 - y₀) / (y₁ - y₀)) - 3, ζ.re / 4, ζ.im / 4], fun k => ?_, ?_⟩
    · fin_cases k
      · have h3 : 0 ≤ (p 0 - y₀) / (y₁ - y₀) := div_nonneg (by linarith [hJ'.1]) hpos.le
        have h4 : (p 0 - y₀) / (y₁ - y₀) ≤ 1 := by
          rw [div_le_one hpos]
          linarith [hJ'.2]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [abs_le]
        constructor <;> linarith
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_div]
        norm_num
        linarith
      · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
        rw [abs_div]
        norm_num
        linarith
    · rw [hform, ext_iff]
      refine ⟨by simpa using hw, ?_⟩
      simp only [cx_pt, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [hp]
      congr 1
      have h5 : (4 : ℂ) * (((ζ.re / 4 : ℝ) : ℂ) + ((ζ.im / 4 : ℝ) : ℂ) * I) = ζ := by
        apply Complex.ext <;> simp <;> ring
      rw [h5]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold IM ∞ M]
  {c : EuclideanSpace ℝ (Fin 3) → M} {c' : M → EuclideanSpace ℝ (Fin 3)}
  {Z C P P' : Set (EuclideanSpace ℝ (Fin 3))} {O : Set M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- **Full turns of a straight strip of a picture.**  Let the bands `b` of the framed link `L`
show the picture `P`, let a band have a window in the straight strip with centre `q` and
half-width vector `d` over the heights `[y₀, y₁]`, and let the picture meet the square tube
about the strip in the strip only.  Let the framed link `L'` show a picture `P'` which agrees
with `P` outside the tube and in the tube is the strip with the half-width vector turned, at
the height `y`, by the angle `θ y`, where `θ` vanishes on the lowest sixth of `[y₀, y₁]` and is
`2πk` on the highest sixth.  Then `[L'] = (-A³)^k [L]`. -/
theorem mk_eq_zpow_smul_of_picture_turn [T2Space M] (o : Manifold.Orientation IM M)
    (R : Type*) [CommRing R] (A : Rˣ) (hc : IsChartOn IM c c' Z)
    (hco : ∀ p ∈ Z, (Manifold.Orientation.euclidean 3).PreservesAt o c p) (hCZ : C ⊆ Z)
    (hO : Disjoint O (c '' C)) (h : IsPicture IM c C O b P) {L L' : FramedLink IM M}
    (hL : (L : Set M) = O ∪ c '' P) (hL' : (L' : Set M) = O ∪ c '' P') (hP' : P' ⊆ C)
    {y₀ y₁ : ℝ} (hy : y₀ < y₁) {q d : ℂ} (hd : d ≠ 0) (hT : sqTube y₀ y₁ q d ⊆ C)
    (hwin : HasWindow c b y₀ y₁ (fun _ => q) fun _ => d)
    (hPT : P ∩ sqTube y₀ y₁ q d = strip (fun _ => q) (fun _ => d) ∩ slab (Icc y₀ y₁))
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {k : ℤ} (h0 : ∀ y, y ≤ y₀ + (y₁ - y₀) / 6 → θ y = 0)
    (h1 : ∀ y, y₁ - (y₁ - y₀) / 6 ≤ y → θ y = k * (2 * Real.pi))
    (hP'T : P' ∩ sqTube y₀ y₁ q d =
      strip (fun _ => q) (fun y => exp (θ y * I) * d) ∩ slab (Icc y₀ y₁))
    (hPP' : P \ sqTube y₀ y₁ q d = P' \ sqTube y₀ y₁ q d) :
    SkeinModule.mk o R A L' = (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L := by
  have hinj : InjOn c C := hc.injOn.mono hCZ
  obtain ⟨ι, α, κ, e, he, hκe, hw⟩ := hwin
  have hκ : κ ≠ 0 := left_ne_zero_of_mul hκe.ne'
  have hYs : ContDiff ℝ ∞ (windowHeight y₀ y₁) := by
    unfold windowHeight
    fun_prop
  have hrot : (fun t => StripTurn.planeRot (θ (windowHeight y₀ y₁ t)) (d.re, d.im)) =
      fun t => ((exp (θ (windowHeight y₀ y₁ t) * I) * d).re,
        (exp (θ (windowHeight y₀ y₁ t) * I) * d).im) := by
    funext t
    simp [StripTurn.planeRot, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]
    ring
  have hflat := graphStrip_image hy q fun _ => d
  refine SkeinModule.mk_eq_zpow_smul_of_tube_turn o R A hc.isOpen hc.contMDiffOn hco hc.injOn
    isOpen_univ (subset_univ _) (Y := windowHeight y₀ y₁) (P := fun _ => (q.re, q.im))
    (n := fun _ => (d.re, d.im)) hYs.contDiffOn contDiffOn_const contDiffOn_const
    (fun t _ => ?_) (fun t _ hn => ?_) ?_ h.isBandFamily (hL.trans h.bandSet_eq.symm)
    (i₀ := ι) (t₀ := α + κ / 2) (c₀ := κ / 6) (e := e) (div_ne_zero hκ (by norm_num)) he
    (fun t ht s hs => ?_) ?_ (θ := fun t => θ (windowHeight y₀ y₁ t))
    (hθ.comp hYs).contDiffOn (k := k) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
  · have hder : deriv (windowHeight y₀ y₁) t = (y₁ - y₀) / 6 := by
      have h2 : HasDerivAt (windowHeight y₀ y₁) ((y₁ - y₀) * (1 / 6)) t := by
        unfold windowHeight
        exact (((hasDerivAt_id t).add_const 3).div_const 6).const_mul (y₁ - y₀) |>.const_add y₀
      rw [h2.deriv]
      ring
    rw [hder]
    linarith
  · apply hd
    have h2 := congrArg Prod.fst hn
    have h3 := congrArg Prod.snd hn
    exact Complex.ext h2 h3
  · rw [tubeChart_image hy]
    exact hT.trans hCZ
  · have hx : (t + 3) / 6 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 := hw _ hx s hs
    rw [show α + κ / 2 + κ / 6 * t = α + κ * ((t + 3) / 6) by ring, h2]
    have h3 := graphStrip_eq y₀ y₁ q (fun _ => d) (t, s)
    rw [h3]
    rfl
  · rw [tubeChart_image hy, hflat, hL, union_image_inter_image hinj hO h.subset hT, hPT]
  · apply h0
    have := (windowHeight_mem hy.le (y₀ := y₀) (y₁ := y₁) (t := t) ⟨ht.1, by linarith [ht.2]⟩).1
    unfold windowHeight at this ⊢
    nlinarith [ht.2]
  · apply h1
    unfold windowHeight
    nlinarith [ht.1]
  · rw [tubeChart_image hy, hrot, graphStrip_image hy q fun y => exp (θ y * I) * d, hL',
      union_image_inter_image hinj hO hP' hT, hP'T]
  · rw [tubeChart_image hy, hL, hL', union_image_sdiff_image hinj hO h.subset hT,
      union_image_sdiff_image hinj hO hP' hT, hPP']

end Skein.StripTube
