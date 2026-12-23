/-
The fields of functions along lines at rest are not zero.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaceOrder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.SeenZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticMotions

/-!
# Fields along lines at rest

Functions on the wide strip of a curve of lines at rest move the points of the lines in directions
that are transverse to the lines. So their normal fields are not zero.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.exists_ne_zero`: on the pages.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.eq_zero_of_line`: on the lines behind them.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.eq_zero_of_axis`: on the axes.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Coordinates have an injective differential. -/
private theorem injective_mfderiv {Φ : ℂ × ℝ → M} {p : ℂ × ℝ} {f : M → ℂ × ℝ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ p)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) f (Φ p)) (h : ∀ᶠ q in 𝓝 p, f (Φ q) = q) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ p) := by
  have h1 := hf.hasMFDerivAt.comp p hΦ.hasMFDerivAt
  have h2 := hasMFDerivAt_unique h1 ((hasMFDerivAt_id p).congr_of_eventuallyEq h)
  exact fun a b hab => (DFunLike.congr_fun h2 a).symm.trans
    ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) f (Φ p)) hab).trans (DFunLike.congr_fun h2 b))

variable [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L : ℝ} (F : PlugField o ι a b c thin T L)

/-- The closed pages in coordinates of the surface. -/
private theorem injective_mfderiv_page {ε t : ℝ} (hε : ε ∈ Ioo 0 (1 / 2)) (ht : t ∈ Icc 0 1)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {v : ℂ}
    (hv : v ∈ φ.target) (h0 : φ.symm v ≠ c.symm 0) :
    let Φ (q : ℂ × ℝ) : M := (F.pageMap (ε + (1 - 2 * ε) * q.2, φ.symm q.1)).2
    MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ (v, t) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ (v, t)) := by
  intro Φ
  have hε' : 1 - 2 * ε ≠ 0 := by linarith [hε.2]
  have hΦ (k : ℂ × ℝ) : Φ k = F.page (φ.symm k.1, 2 - ε - (1 - 2 * ε) * k.2) := by
    refine congrArg (fun t => F.page (φ.symm k.1, t)) ?_
    simp
    ring
  have hs : (φ.symm v, 2 - ε - (1 - 2 * ε) * t) ∈ F.page.source := by
    refine PlugField.mem_page_source_of_mem_Ioo h0 ?_
    constructor <;> nlinarith [ht.1, ht.2, hε.1, hε.2]
  have hφ' := mem_maximalAtlas_real hφ
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm v :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ').contMDiffAt (φ.open_target.mem_nhds hv)
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (φ.symm v) :=
    (contMDiffOn_of_mem_maximalAtlas hφ').contMDiffAt (φ.open_source.mem_nhds (φ.map_target hv))
  have h3 := F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds hs)
  have h4 := F.isSmoothChart_page.contMDiffOn_symm.contMDiffAt
    (F.page.open_target.mem_nhds (F.page.map_source hs))
  let k (q : ℂ × ℝ) : S × ℝ := (φ.symm q.1, 2 - ε - (1 - 2 * ε) * q.2)
  have h5 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ k (v, t) :=
    (h1.comp (v, t) (f := Prod.fst) contDiff_fst.contMDiff.contMDiffAt).prodMk
      (ContDiff.contMDiff (by fun_prop)).contMDiffAt
  have h6 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ (v, t) := by
    rw [funext hΦ]
    exact (h3.comp (v, t) (f := k) h5).mdifferentiableAt (by simp)
  refine ⟨h6, injective_mfderiv (f := fun y => (φ (F.page.symm y).1,
    (2 - ε - (F.page.symm y).2) / (1 - 2 * ε))) h6 ?_ ?_⟩
  · rw [hΦ]
    have h7 : ContDiff ℝ ∞ fun t : ℝ => (2 - ε - t) / (1 - 2 * ε) := by fun_prop
    exact ((h2.comp_of_eq (contMDiffAt_fst.comp _ h4)
      (congrArg Prod.fst (F.page.left_inv hs))).prodMk_space (h7.contMDiff.contMDiffAt.comp _
        (contMDiffAt_snd.comp _ h4))).mdifferentiableAt (by simp)
  · filter_upwards [h5.continuousAt.eventually_mem (F.page.open_source.mem_nhds hs),
      continuousAt_fst.eventually_mem (φ.open_target.mem_nhds hv)] with q h7 h8
    rw [hΦ, F.page.left_inv h7, φ.right_inv h8, sub_sub_cancel, mul_div_cancel_left₀ _ hε']

variable [RiemannSurface S] [Nonempty S]

/-- A small motion of a point of a tuple is a motion of the tuple. -/
private theorem surjective_mfderiv_coordinate {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {m : ℂ} {ρ : ℝ} (hm : closedBall m ρ ⊆ φ.target)
    {z : SymmetricProductSpace S g} (hz : z ∈ onePoint φ m ρ g) :
    Function.Surjective (mfderiv 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ m ρ) z) := by
  obtain ⟨h1, h2, h3⟩ := onePoint_props hφ hm (d := g)
  obtain ⟨p, t, hp⟩ := id hz
  have h0 : moveIn φ m ρ 0 z = z := by
    refine SymmetricProductSpace.ext ?_
    rw [points_moveIn hp.1 hp.2.1 hp.2.2.1 hp.2.2.2, add_zero, φ.left_inv hp.2.1, hp.1]
  have hn : ‖coordinate φ m ρ z‖ < ρ := by
    rw [coordinate_eq hp.1 hp.2.1 hp.2.2.1 hp.2.2.2]
    exact hp.2.2.1
  have h4 : MDifferentiableAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ m ρ) z :=
    (show ContMDiffAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) ω (coordinate φ m ρ) z from
      have h := h2.contMDiffAt (h1.mem_nhds hz)
      ⟨h.1, h.2.restrict_scalars ℝ⟩).mdifferentiableAt (by simp)
  have h5 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin g → ℂ) (fun y => moveIn φ m ρ y z) 0 :=
    (show ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin g → ℂ) ω (fun y => moveIn φ m ρ y z) 0 from
      have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω (fun y => moveIn φ m ρ y z) 0 :=
        (h3 z hz 0 (by rwa [add_zero])).2.2.comp (0 : ℂ) (f := fun y => (z, y))
          (contMDiffAt_const.prodMk contMDiffAt_id)
      ⟨h.1, h.2.restrict_scalars ℝ⟩).mdifferentiableAt (by simp)
  have h6 := HasMFDerivAt.comp (0 : ℂ) (by rw [h0]; exact h4.hasMFDerivAt) h5.hasMFDerivAt
  have h7 : HasFDerivAt (fun y => coordinate φ m ρ z + y) (.id ℝ ℂ) (0 : ℂ) :=
    (hasFDerivAt_id _).const_add _
  have h8 : (fun y => coordinate φ m ρ (moveIn φ m ρ y z)) =ᶠ[𝓝 0]
      fun y => coordinate φ m ρ z + y := by
    have h : ContinuousAt (fun y : ℂ => ‖coordinate φ m ρ z + y‖) 0 := by fun_prop
    filter_upwards [h.eventually_lt_const (u := ρ) (by simpa using hn)] with y hy
      using (h3 z hz y hy).2.1
  exact fun y => ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin g → ℂ) (fun y => moveIn φ m ρ y z) 0 y,
    DFunLike.congr_fun (hasMFDerivAt_unique h6 (h7.congr_of_eventuallyEq h8).hasMFDerivAt) y⟩

variable {F} [MeasurableSpace M] [BorelSpace M] {A : Set M} {w d : ℝ} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {G : ExactField o}
  {x : SymmetricProductSpace S g} {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x}
  {ξ h : Fin g ⊕ Fin g → ℝ → ℝ} {X : WideCurve M g} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {K κ A₀ r ℓ α β h₀ c₀ : ℝ} {p q q' : Fin g → Bool → ℝ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The section of a static curve, at its zeros. -/
private theorem exists_kernel (hXw : X.IsWide he u K κ A₀ r ℓ α β h₀ p q q') (hXs : X.IsStatic c₀)
    (hZ : X.Z = ∅) {y : M} (h0 : X.σ 0 y = 0) {i : Fin g}
    (hi : (X.π (0, y)).re ∈ Ioo (q' i false - r) (q' i true + r)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (X.σ 0) ∧ ∃ h₀ : ℍ[ℝ], ∀ h : ℍ[ℝ], h.re = 0 →
      pathDeriv e (fun _ => X.σ 0) 0 y h = 0 → ∃ a : ℝ, h = a • h₀ := by
  obtain ⟨_, hL⟩ := hXw.isWideLift.exists_isStripLift
  exact ⟨hXw.isCurveSetting.isNormalSection.contMDiff.comp (contMDiff_const.prodMk contMDiff_id),
    hXs.exists_kernel hXw.isCurveSetting (interior_subset (hL.mem_interior i _ _ h0
      (mem_of_mem_nhds (stripPart_mem_nhds hZ hi)))) h0⟩

/-- **On the pages** the fields are not all zero. -/
theorem AlignedField.IsStillCurve.exists_ne_zero (hX : N.IsStillCurve s G x W ξ h X)
    (hXw : X.IsWide he u K κ A₀ r ℓ α β h₀ p q q') (hXs : X.IsStatic c₀) (hZ : X.Z = ∅)
    (hr : 0 < r) (hε : ε ∈ Ioo 0 (1 / 2)) (hμ : 0 < μ) (hx : (points x).Nodup)
    (hx₀ : c.symm 0 ∉ points x) (hW : ∀ t ∈ Ioo (0 : ℝ) 1, Function.Surjective (W t)) {z : ℝ}
    (hz : z ∈ Icc 0 1) {p₀ : S} (hp : p₀ ∈ points x) : ∃ j b,
      X.L (0, (F.pageMap (ε + (1 - 2 * ε) * z, p₀)).2) (EuclideanSpace.single j b) ≠ 0 := by
  obtain ⟨ρ, hρ, hρφ, hρx⟩ := exists_mem_onePoint hx hp (mem_chart_source ℂ p₀)
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p₀
  set φ := chartAt ℂ p₀
  have h1 : φ p₀ + coordinate φ (φ p₀) ρ x = φ p₀ := by
    rw [coordinate_eq_of_mem hρx hp (mem_chart_source ℂ p₀) (by simpa using hρ), sub_self, add_zero]
  have h2 : φ.symm (φ p₀) = p₀ := φ.left_inv (mem_chart_source ℂ p₀)
  obtain ⟨h3, h4, h5⟩ := hX.page z hz hφ hρφ hρx
  simp only [h1, h2] at h3 h4 h5
  have ht : (discPlace ε μ z).re ∈ Ioo (0 : ℝ) 1 := by
    have h6 : 0 < 1 - 2 * ε := by linarith [hε.2]
    rw [re_discPlace, ofReal_re]
    refine ⟨by have := hz.1; positivity, (div_lt_one (by positivity)).2 ?_⟩
    nlinarith [hz.2]
  obtain ⟨v, hv⟩ := mk_surjective x
  obtain ⟨i, -⟩ := mem_points_mk.1 (hv.symm ▸ hp)
  by_contra! hL
  have h6 (b : ℂ) : fderiv ℝ (fun y => X.σ 0 (F.pageMap (ε + (1 - 2 * ε) * z, φ.symm y)).2)
      (φ p₀) b = 0 := by
    obtain ⟨b, rfl⟩ := surjective_mfderiv_coordinate hφ hρφ hρx b
    obtain ⟨b, rfl⟩ := hW _ ht b
    refine (h5 (WithLp.toLp 2 b)).symm.trans ?_
    have h6 : WithLp.toLp 2 b = ∑ j, EuclideanSpace.single j (b j) := by
      ext j
      simp
    rw [h6, map_sum]
    exact Finset.sum_eq_zero fun j _ => hL j _
  obtain ⟨h7, k, hk⟩ := exists_kernel hXw hXs hZ h3 (i := i)
    (by rw [h4, ofReal_re]; exact hXw.mem_Ioo hr hz i)
  obtain ⟨h8, h9⟩ := injective_mfderiv_page F hε hz hφ (v := φ p₀)
    (φ.map_source (mem_chart_source ℂ p₀)) (by rw [h2]; exact fun h => hx₀ (h ▸ hp))
  refine one_ne_zero (eq_zero_of_fderiv_eq_zero he h8 h9 h7 (h₀ := k) (by rwa [h2])
    (uniqueDiffOn_Icc_zero_one z hz) hz (γ := fun _ => φ p₀) (hasDerivWithinAt_const ..) rfl
      (fun t ht => ?_) (h6 1))
  obtain ⟨h10, -⟩ := hX.page t ht hφ hρφ hρx
  rwa [h1] at h10

/-- **On the lines behind the pages** only functions that are zero have the field zero. -/
theorem AlignedField.IsStillCurve.eq_zero_of_line (hX : N.IsStillCurve s G x W ξ h X)
    (hXw : X.IsWide he u K κ A₀ r ℓ α β h₀ p q q') (hXs : X.IsStatic c₀) (hZ : X.Z = ∅)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hμ : 0 < μ) (hδ : 0 < δ) (hν : ∀ j, IsSqueeze w δ (P j) (ν j))
    (j : Fin g ⊕ Fin g) {z : ℝ}
    (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (N.axisPlace 0 j) 0)
    (hi : z ∈ Ioo (q' (j.elim id id) false - r) (q' (j.elim id id) true + r))
    {b : EuclideanSpace ℂ (Fin g)} : let t := -(1 - 2 * ε) * (edgeCoord (zeroSign j) z).re
    X.L (0, N.line j (ξ j t, t)) b = 0 → b (j.elim id id) = 0 := by
  intro t hb
  have hε' : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hσ : zeroSign j ^ 2 = 1 := by cases j <;> simp [zeroSign]
  have hJ (y : ℝ) : y ∈ Ioo (N.axisPlace 0 j) 0 ↔ -(1 - 2 * ε) * y ∈ Ioo 0 (N.delay j) := by
    simp only [AlignedField.axisPlace, Pi.zero_apply, mul_zero, zero_sub, mem_Ioo, neg_div,
      neg_lt, lt_div_iff₀ hε']
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  have ht := (hJ _).1 hz
  obtain ⟨h1, h2, -, h3⟩ := hX.line j z hz
  obtain ⟨h4, k, hk⟩ := exists_kernel hXw hXs hZ h1 (i := j.elim id id)
    (by rw [h2, ofReal_re]; exact hi)
  have h5 : ((ξ j t : ℂ), t) ∈ lineDomain δ μ (-δ) (N.delay j) :=
    ⟨⟨by linarith [ht.1], ht.2⟩, by rw [ofReal_im, abs_zero]; positivity⟩
  have h6 := (N.isLineStrip j).isLocalDiffeomorphAt (by cases j <;> simp [zeroSign]) h5
  have h7 : HasDerivAt (fun t => (ξ j t : ℂ)) (deriv (ξ j) t : ℝ) t :=
    (((hX.contDiffOn j).contDiffAt (Ico_mem_nhds ht.1 ht.2)).differentiableAt
      (by simp)).hasDerivAt.ofReal_comp
  have h8 := eq_zero_of_fderiv_eq_zero he (h6.mdifferentiableAt (by simp))
    (h6.mfderivToContinuousLinearEquiv (by simp)).injective h4 hk (J := Ioo 0 (N.delay j))
    (isOpen_Ioo.uniqueDiffWithinAt ht) ht h7.hasDerivWithinAt rfl (fun t' ht' => ?_)
    ((h3 b).symm.trans hb)
  · have h9 := (N.contDiffOn_turn hμ (hν j)).2 (ξ j t, t) (by rwa [ofReal_im, abs_zero])
    have h10 : (b (j.elim id id)).re / h j t + (b (j.elim id id)).im * I = 0 :=
      (turnCoord_turnFrame h9 _).symm.trans ((congrArg _ h8).trans (map_zero _))
    have h11 : (b (j.elim id id)).re = 0 ∨ h j t = 0 := by
      simpa [-ofReal_neg, -neg_mul, t] using congrArg re h10
    exact Complex.ext (h11.resolve_right (hX.pos j t).ne') (by simpa using congrArg im h10)
  · let z' : ℝ := (edgeCoord (zeroSign j) (-t' / (1 - 2 * ε) : ℝ)).re
    have h9 : (edgeCoord (zeroSign j) z').re = -t' / (1 - 2 * ε) :=
      congrArg re (edgeCoord_edgeCoord hσ ((-t' / (1 - 2 * ε) : ℝ) : ℂ))
    have h10 : -(1 - 2 * ε) * (edgeCoord (zeroSign j) z').re = t' := by
      rw [h9]
      field_simp
    obtain ⟨h11, -⟩ := hX.line j z' ((hJ _).2 (by rwa [h10]))
    simpa only [h10] using h11

variable [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] [Nonempty S] in
/-- The points of the axes over the wide strip. -/
private theorem axis_mem_Icc (N : AlignedField F A H P ν ε δ μ B) (hs : 156 ≤ s.room) (hw : 0 < w)
    (hd : 2 < d) (hε : ε ∈ Ioo 0 (1 / 2)) (hμ : 0 < μ) (hH : H.radius = s.handle.radius)
    (j : Fin g ⊕ Fin g) {y : ℝ}
    (hy : y ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j)) :
    (s.axis o ι a b c T L j).point ((N.delay j + (1 - 2 * ε) * y) / μ) ∈ Icc 0 (H.radius 0) := by
  have hr := s.hasLongRay
  have hε' : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hstrip : 4 ≤ s.strip ∧ s.strip ≤ s.handle.tubeLength - 1 / 2 := by
    rw [FineScale.strip]
    constructor <;> linarith [hr.one_le, hr.add_le, hr.lt, hr.add_le_tubeLength]
  have h1 := (N.rayPlace_add_le hs hw hd ⟨hε.1.le, hε.2⟩ hμ (r := s.strip - 4) (x := 4)
    (by norm_num) (by linarith) hstrip.2 j).1
  have h2 := s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L) hs hw hd
    (r := s.strip - 4) (by linarith) j
  have h3 := (s.isCommon_axis hs hw hd o ι a b c T L).2 j
  have h4 : N.rayPlace s (s.strip - 4) j < y := by linarith [hy.1]
  have h5 := hy.2
  rw [AlignedField.rayPlace, AlignedField.axisPlace, div_lt_iff₀ hε'] at h4
  rw [AlignedField.axisPlace, le_div_iff₀ hε', Pi.zero_apply, mul_zero] at h5
  constructor
  · refine le_trans ?_ (h3.strictMono ((lt_div_iff₀ hμ).2 ?_ :
      Function.invFun (s.axis o ι a b c T L j).point (s.strip - 4) < _)).le
    · rw [h2.1]
      linarith
    · linarith
  · rw [hH, ← h3.point_zero]
    exact h3.strictMono.monotone (div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le)

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [T2Space M] in
/-- The coordinates of a handle along its axis. -/
private theorem injective_mfderiv_axis {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    (hφ : IsSmoothChart (𝓡 3) (𝓡 3) φ) {p : ℂ × ℝ}
    (hp : spacePoint (p.2 + p.1.re * I, p.1.im) ∈ φ.source) :
    let Φ (q : ℂ × ℝ) : M := φ (spacePoint (q.2 + q.1.re * I, q.1.im))
    MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ p ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ p) := by
  intro Φ
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => spacePoint (q.2 + q.1.re * I, q.1.im) :=
    isBoundedLinearMap_spacePoint.contDiff.comp (((ofRealCLM.contDiff.comp contDiff_snd).add
      ((ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_fst)).mul contDiff_const)).prodMk
        (imCLM.contDiff.comp contDiff_fst))
  have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => ((y 1 + y 2 * I : ℂ), y 0) :=
    ((ofRealCLM.contDiff.comp (by fun_prop)).add ((ofRealCLM.contDiff.comp (by fun_prop)).mul
      contDiff_const)).prodMk (by fun_prop)
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ p :=
    ((hφ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hp)).comp p
      h1.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  refine ⟨h3, injective_mfderiv (f := fun y => ((φ.symm y 1 + φ.symm y 2 * I : ℂ), φ.symm y 0)) h3
    ?_ ?_⟩
  · exact (h2.contMDiff.contMDiffAt.comp _ (hφ.contMDiffOn_symm.contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hp)))).mdifferentiableAt (by simp)
  · filter_upwards [h1.continuous.continuousAt.eventually_mem (φ.open_source.mem_nhds hp)] with q hq
    simp only [Φ, φ.left_inv hq]
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [spacePoint]

/-- **On the axes of the handles** only functions that are zero have the field zero. -/
theorem AlignedField.IsStillCurve.eq_zero_of_axis (hX : N.IsStillCurve s G x W ξ h X)
    (hXw : X.IsWide he u K κ A₀ r ℓ α β h₀ p q q') (hXs : X.IsStatic c₀) (hZ : X.Z = ∅)
    (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hε : ε ∈ Ioo 0 (1 / 2)) (hμ : 0 < μ)
    (hH : H.radius = s.handle.radius) (hB : H.radius 0 < B) (j : Fin g ⊕ Fin g) {z : ℝ}
    (hz : (edgeCoord (zeroSign j) z).re ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j))
    (hΓ : Function.Injective ((s.axis o ι a b c T L j).frame H (N.neckTime j z)))
    (hi : z ∈ Ioo (q' (j.elim id id) false - r) (q' (j.elim id id) true + r))
    {b' : EuclideanSpace ℂ (Fin g)} (hb : X.L (0, N.handle j
      (spacePoint ((s.axis o ι a b c T L j).point (N.neckTime j z), 0))) b' = 0) :
    b' (j.elim id id) = 0 := by
  have hε' : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hσ : zeroSign j ^ 2 = 1 := by cases j <;> simp [zeroSign]
  have hΓ₁ := (s.isCommon_axis hs hw hd o ι a b c T L).2 j
  set Γ := s.axis o ι a b c T L j
  set τ := N.neckTime j z
  obtain ⟨h1, h2, -, h3⟩ := hX.axis j z hz
  obtain ⟨h4, k, hk⟩ := exists_kernel hXw hXs hZ h1 (i := j.elim id id)
    (by rw [h2, ofReal_re]; exact hi)
  have hsrc : spacePoint ((Γ.point τ : ℂ), 0) ∈ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ closedBall_subset_ball hB (AlignedField.axis_mem_closedBall
      (axis_mem_Icc N hs hw hd hε hμ hH j hz))
  have h5 := injective_mfderiv_axis (N.isScaled j).isSmoothChart (p := (0, Γ.point τ))
    (by simpa using hsrc)
  -- the line of the zeros
  obtain ⟨y, hy, hyz⟩ := exists_between hz.1
  have hτ : (N.delay j + (1 - 2 * ε) * y) / μ < τ := by
    refine (div_lt_div_iff_of_pos_right hμ).2 ?_
    gcongr
  have hJ : Γ.point ((N.delay j + (1 - 2 * ε) * y) / μ) < Γ.point τ := hΓ₁.strictMono hτ
  have h6 := eq_zero_of_fderiv_eq_zero he h5.1 h5.2 h4 (h₀ := k) (by simpa using hk)
    (J := Icc (Γ.point ((N.delay j + (1 - 2 * ε) * y) / μ)) (Γ.point τ))
    (uniqueDiffOn_Icc hJ _ (right_mem_Icc.2 hJ.le)) (right_mem_Icc.2 hJ.le) (γ := fun _ => 0)
    (hasDerivWithinAt_const ..) rfl (fun t ht => ?_)
    (b := Γ.frame H τ ((μ⁻¹ : ℝ) * b' (j.elim id id))) ((Eq.trans ?_ (h3 b').symm).trans hb)
  · have h7 := hΓ (h6.trans (map_zero _).symm)
    simpa [hμ.ne'] using h7
  · obtain ⟨τ', hτ', rfl⟩ := intermediate_value_Icc hτ.le hΓ₁.continuous_point.continuousOn ht
    let y' : ℝ := (μ * τ' - N.delay j) / (1 - 2 * ε)
    let z' : ℝ := (edgeCoord (zeroSign j) (y' : ℂ)).re
    have h9 : (edgeCoord (zeroSign j) z').re = y' := congrArg re (edgeCoord_edgeCoord hσ (y' : ℂ))
    have h10 : N.neckTime j z' = τ' := by
      rw [AlignedField.neckTime, h9]
      simp only [y']
      field_simp
      ring
    obtain ⟨h11, -⟩ := hX.axis j z' (by
      have h11 := (div_le_iff₀ hμ).1 hτ'.1
      have h12 := (le_div_iff₀ hμ).1 hτ'.2
      rw [h9]
      exact ⟨hy.trans_le ((le_div_iff₀ hε').2 (by linarith)),
        ((div_le_iff₀ hε').2 (by linarith)).trans hz.2⟩)
    simpa [h10] using h11
  · have h7 : HasFDerivAt (fun v : ℂ => spacePoint (Γ.point τ + v.re * I, v.im))
        (isBoundedLinearMap_spacePoint.toContinuousLinearMap ∘L
          (reCLM.smulRight I).prod imCLM) 0 :=
      isBoundedLinearMap_spacePoint.hasFDerivAt.comp (0 : ℂ)
        (((reCLM.smulRight I).hasFDerivAt.const_add _).prodMk imCLM.hasFDerivAt)
    have h8 : DifferentiableAt ℝ (fun q => X.σ 0 (N.handle j q))
        (spacePoint (Γ.point τ + (0 : ℂ).re * I, (0 : ℂ).im)) := by
      simp only [zero_re, zero_im, ofReal_zero, zero_mul, add_zero]
      exact mdifferentiableAt_iff_differentiableAt.1 ((h4.mdifferentiableAt (by simp)).comp _
        ((N.isScaled j).isSmoothChart.mdifferentiable.mdifferentiableAt hsrc))
    refine (DFunLike.congr_fun (h8.hasFDerivAt.comp (0 : ℂ) h7).fderiv _).trans ?_
    simp only [zero_re, zero_im, ofReal_zero, zero_mul, add_zero]
    rfl

end SeibergWitten.HeegaardPlug
