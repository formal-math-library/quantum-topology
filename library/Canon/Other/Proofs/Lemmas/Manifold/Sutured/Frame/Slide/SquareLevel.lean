import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.KeepingFlow
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRims
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Adapted
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Tube

/-!
# The plane of a square and its tube

A square with a ray of a finger lies in a plane, thickened along a flow that keeps the height near
the edge, the sheet near its arcs and the sutures near their crossings, and turns the finger about
the core near the ray.

## Main definitions

* `Canon.Sutured.Frame.IsSquareLevel`

## Main results

* `Canon.Sutured.Frame.IsFingerChart.ray_mem`
* `Canon.Sutured.Frame.IsFingerChart.exists_squareLevel`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N}

/-- A plane `k` through the square `D` with a tube `Θ` about it, in which the height, the sheet
and the sutures keep their signs near the square and which, read by `κ`, turns the finger about
the core near its ray. -/
structure Frame.IsSquareLevel (F : Frame O P) (φ : N → ℂ) (i : Fin F.card)
    (e : OpenPartialHomeomorph (ℂ × ℝ) N) (v : ℂ) (c : ℝ) (W D : Set N) (k : ℂ → N)
    (Θ : OpenPartialHomeomorph (ℂ × ℝ) N) (κ : ℝ × ℝ → ℂ) (V : Set ((ℝ × ℝ) × ℝ)) : Prop where
  contMDiff_plane : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ k
  injective_plane : Injective k
  exists_disc : ∃ d : ℂ → ℂ, IsDiscMap d ∧
    d '' closedBall 0 1 = {w | F.core i (k w) ≤ 0 ∧ 0 ≤ P.height (k w)}
  image_eq : k '' {w | F.core i (k w) ≤ 0 ∧ 0 ≤ P.height (k w)} = D
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Θ Θ.source
  contMDiffOn_symm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ Θ.symm Θ.target
  mem_source : ∀ w, k w ∈ D → (w, (0 : ℝ)) ∈ Θ.source
  apply_zero : ∀ w, (w, (0 : ℝ)) ∈ Θ.source → Θ (w, 0) = k w
  target_subset : Θ.target ⊆ W
  core_neg : ∀ j ≠ i, ∀ p ∈ Θ.source, F.core j (Θ p) < 0
  off_discs : ∀ p ∈ Θ.source, Θ p ∈ discSet P F.core F.disc → p.2 = 0
  regular_core : ∀ w, F.core i (k w) = 0 → fderiv ℝ (F.core i ∘ k) w ≠ 0
  regular_height : ∀ w, P.height (k w) = 0 → fderiv ℝ (P.height ∘ k) w ≠ 0
  cross : ∀ w, F.core i (k w) = 0 → P.height (k w) = 0 →
    Surjective (fderiv ℝ (fun u => (F.core i (k u), P.height (k u))) w)
  regular_sheet : ∀ w, k w ∈ D → φ (k w) = 1 → fderiv ℝ (fun u => (φ (k u)).im) w ≠ 0
  transverse_sheet : ∀ w, k w ∈ D → φ (k w) = 1 → P.height (k w) = 0 →
    Surjective (fderiv ℝ (fun u => ((φ (k u)).im, P.height (k u))) w)
  transverse_sutures : ∀ w, k w ∈ D → P.height (k w) = 0 → P.sign (k w) = 0 →
    Surjective (fderiv ℝ (fun u => (P.sign (k u), P.height (k u))) w)
  height_keep : ∀ w, k w ∈ D → ∀ᶠ p in 𝓝 (w, (0 : ℝ)),
    (0 < P.height (Θ p) ↔ 0 < P.height (k p.1)) ∧ (P.height (Θ p) = 0 ↔ P.height (k p.1) = 0)
  sheet_keep : ∀ w, k w ∈ D → φ (k w) = 1 → ∀ᶠ p in 𝓝 (w, (0 : ℝ)),
    (0 < (φ (Θ p)).im ↔ 0 < (φ (k p.1)).im) ∧ ((φ (Θ p)).im = 0 ↔ (φ (k p.1)).im = 0)
  suture_keep : ∀ w, k w ∈ D → P.height (k w) = 0 → P.sign (k w) = 0 →
    ∀ᶠ p in 𝓝 (w, (0 : ℝ)), P.sign (Θ p) = 0 ↔ P.sign (k p.1) = 0
  isOpen_domain : IsOpen V
  segment_mem : ∀ x ∈ Icc (0 : ℝ) c, (((1 : ℝ), x), (0 : ℝ)) ∈ V
  contDiffOn_reading : ContDiffOn ℝ ∞ κ {r | (r, (0 : ℝ)) ∈ V}
  finger : ∀ r ∈ V, (r.1, (0 : ℝ)) ∈ V ∧ r.1.1 ∈ Ioo (0 : ℝ) 4 ∧ |r.1.2| < 1 ∧
    (κ r.1, r.2) ∈ Θ.source ∧
    Θ (κ r.1, r.2) = e ((r.1.1 : ℂ) * Complex.exp (r.2 * Complex.I) * v, r.1.2)

/-- The points of the ray of `v` in a finger lie in the square of the ray. -/
theorem Frame.IsFingerChart.ray_mem {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {M : Finset ℂ}
    {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} (he : F.IsFingerChart φ i M Lv e)
    {v : ℂ} (hv : v ∈ M) {ρ T x : ℝ} (hρ : ρ ∈ Icc (1 : ℝ) 4) (hT : T ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    e ((ρ : ℂ) * v, x) ∈ connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T)) := by
  set g : ℝ × ℝ → ℂ × ℝ := fun r => ((r.1 : ℂ) * v, r.2)
  have hv1 := he.norm_ray v hv
  have hbox : ∀ r ∈ Icc (1 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1, g r ∈ fingerBox ∧
      e (g r) ∈ discSet P F.core F.disc := fun r ⟨h1, h2⟩ => by
    have hn : ‖(g r).1‖ = r.1 := by
      simp [g, hv1, abs_of_pos (zero_lt_one.trans_le h1.1)]
    have hb : g r ∈ fingerBox := ⟨hn.trans_le h1.2, abs_le.2 ⟨by linarith [h2.1], h2.2⟩⟩
    refine ⟨hb, (he.disc_iff _ hb h2.1).2 ⟨hn.symm ▸ h1.1, ?_⟩⟩
    rw [hn]
    simpa [g, mul_div_cancel_left₀ v
      (Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le h1.1).ne')] using hv
  have hpre : IsPreconnected ((fun r => e (g r)) '' (Icc (1 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1)) :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image _
      (e.continuousOn.comp (by fun_prop) fun r hr => he.box_subset (hbox r hr).1)
  refine hpre.subset_connectedComponentIn ⟨(2, T), ⟨⟨by norm_num, by norm_num⟩, hT⟩, ?_⟩
    (image_subset_iff.2 fun r hr => (hbox r hr).2) ⟨(ρ, x), ⟨hρ, hx⟩, rfl⟩
  simp [g]

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- Along a plane in a level with smooth left inverses, values that a map takes with the level's
equation fixed are taken. -/
theorem surjective_fderiv_comp_plane {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q : N → ℝ} {k : ℂ → N} {G : N → V} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
    (hk : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ k) (hqk : ∀ u, q (k u) = 0)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) {w : ℂ} {L : N → ℂ}
    (hL : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ L (k w)) (hLk : ∀ᶠ v in 𝓝 w, L (k v) = v)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (q y, G y)) (k w))) :
    Surjective (fderiv ℝ (G ∘ k) w) := fun z => by
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q (k w)
  let T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) k w
  have hkd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) k w := hk.mdifferentiableAt (by simp)
  have hqd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q (k w) := hq.mdifferentiableAt (by simp)
  have hGd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G (k w) := hG.mdifferentiableAt (by simp)
  have hex : ∀ (c : ℝ) (z : V), ∃ x : EuclideanSpace ℝ (Fin 3), A x = c ∧
      (show V from mfderiv (𝓡 3) 𝓘(ℝ, V) G (k w) x) = z := fun c z =>
    exists_mfderiv_pair hqd hGd hs c z
  have hT : Injective T := fun a b hab => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun v => v) w
        ((mfderiv (𝓡 3) 𝓘(ℝ, ℂ) L (k w)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) k w)) :=
      ((hL.mdifferentiableAt (by simp)).hasMFDerivAt.comp w hkd.hasMFDerivAt).congr_of_eventuallyEq
        (hLk.mono fun v hv => hv.symm)
    have h2 := h1.mfderiv.symm.trans mfderiv_id
    exact (DFunLike.congr_fun h2 a).symm.trans
      ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) L (k w)) hab).trans (DFunLike.congr_fun h2 b))
  have hAT : ∀ a, A (T a) = 0 := fun a => by
    have h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun _ : ℂ => (0 : ℝ)) w (A.comp T) :=
      (hqd.hasMFDerivAt.comp w hkd.hasMFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun v => (hqk v).symm)
    exact DFunLike.congr_fun (h.mfderiv.symm.trans mfderiv_const) a
  have hrange : LinearMap.range T.toLinearMap = LinearMap.ker A.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨a, rfl⟩; exact hAT a) ?_
    rw [LinearMap.finrank_range_of_inj hT, Complex.finrank_real_complex]
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (fun a => (hex a 0).imp fun x hx => hx.1), finrank_top,
      Module.finrank_self, finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨x, hx, hxz⟩ := hex 0 z
  obtain ⟨a, rfl⟩ : x ∈ LinearMap.range T.toLinearMap := hrange ▸ hx
  refine ⟨a, ?_⟩
  rw [← mfderiv_eq_fderiv, mfderiv_comp w hGd hkd]
  exact hxz

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A function independent of the level is regular along a plane in it. -/
private theorem fderiv_comp_ne_zero {G : N → ℝ} {k : ℂ → N} {w : ℂ}
    (h : Surjective (fderiv ℝ (G ∘ k) w)) : fderiv ℝ (G ∘ k) w ≠ 0 := fun h0 => by
  obtain ⟨a, ha⟩ := h 1
  simp [h0] at ha

omit [IsManifold (𝓡 3) ∞ N] in
/-- A pair is submersive if its values can be prescribed. -/
private theorem surjective_prod {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : N → V} {g : N → W} {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f x) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) g x)
    (h : ∀ (a : V) (b : W), ∃ X, (show V from mfderiv (𝓡 3) 𝓘(ℝ, V) f x X) = a ∧
      (show W from mfderiv (𝓡 3) 𝓘(ℝ, W) g x X) = b) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V × W) (fun y => (f y, g y)) x) := fun p => by
  obtain ⟨X, ha, hb⟩ := h (show V × W from p).1 (show V × W from p).2
  exact ⟨X, (mfderiv_pair_apply hf hg X).trans (Prod.ext ha hb)⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Near a point of a compact set a function that is positive on it is above small numbers. -/
private theorem eventually_forall_lt {C : Set N} (hC : IsCompact C) {l : N → ℝ}
    (hl : Continuous l) (h : ∀ y ∈ C, 0 < l y) : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ y ∈ C, τ < l y :=
  hC.eventually_forall_of_forall_eventually fun y hy =>
    (continuous_fst.tendsto ((0 : ℝ), y)).eventually_lt
      ((hl.comp continuous_snd).tendsto ((0 : ℝ), y)) (h y hy)

omit [IsManifold (𝓡 3) ∞ N] in
/-- In a chart the angle, the height and the radius about an axis can be prescribed at once. -/
private theorem surjective_mfderiv_polar {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source) {v : ℂ} (hv1 : ‖v‖ = 1) {q h rad : N → ℝ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hrad : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ rad) {y : N} (hyt : y ∈ e.target)
    (hre : 0 < ((e.symm y).1 / v).re)
    (hev0 : ∀ᶠ z in 𝓝 y, q z = ((e.symm z).1 / v).arg ∧ h z = (e.symm z).2 ∧
      rad z = ‖(e.symm z).1‖) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun z => ((q z, h z), rad z)) y) := by
  obtain ⟨hqy, hhy, -⟩ := hev0.self_of_nhds
  have hv0 : v ≠ 0 := fun h' => by simp [h'] at hv1
  let R₀ : (ℝ × ℝ) × ℝ → ℂ × ℝ := fun r =>
    ((r.2 : ℂ) * Complex.exp (r.1.1 * Complex.I) * v, r.1.2)
  have hR₀ : ContDiff ℝ ∞ R₀ := by
    simp only [R₀]
    exact (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
      ((((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul
        contDiff_const)).cexp)).mul contDiff_const).prodMk
        (contDiff_snd.comp contDiff_fst)
  set r₀ : (ℝ × ℝ) × ℝ := ((q y, h y), ‖(e.symm y).1‖)
  have hR₀r : R₀ r₀ = e.symm y := by
    refine Prod.ext ?_ hhy
    show (‖(e.symm y).1‖ : ℂ) * Complex.exp (q y * Complex.I) * v = _
    have hn : ‖(e.symm y).1 / v‖ = ‖(e.symm y).1‖ := by rw [norm_div, hv1, div_one]
    rw [hqy, ← hn, Complex.norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ hv0]
  have hR : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (e ∘ R₀) r₀ := by
    refine MDifferentiableAt.comp r₀ ?_ ((hR₀.differentiable (by simp) r₀).mdifferentiableAt)
    rw [hR₀r]
    exact (he.contMDiffAt
      (e.open_source.mem_nhds (e.map_target hyt))).mdifferentiableAt (by simp)
  have hRy : (e ∘ R₀) r₀ = y := by rw [comp_apply, hR₀r, e.right_inv hyt]
  have hev : (fun r => ((q ((e ∘ R₀) r), h ((e ∘ R₀) r)), rad ((e ∘ R₀) r))) =ᶠ[𝓝 r₀] id := by
    have hcR : ContinuousAt (e ∘ R₀) r₀ := hR.continuousAt
    have harg : ∀ᶠ r : (ℝ × ℝ) × ℝ in 𝓝 r₀, 0 < r.2 ∧ |r.1.1| < Real.pi := by
      refine ((continuous_snd.tendsto r₀).eventually_const_lt ?_).and
        (((continuous_fst.comp continuous_fst).abs.tendsto r₀).eventually_lt_const ?_)
      · refine norm_pos_iff.2 fun h' => ?_
        simp [h'] at hre
      · show |q y| < Real.pi
        rw [hqy]
        exact Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hre) |>.trans (by linarith [Real.pi_pos])
    filter_upwards [hcR.eventually (hRy.symm ▸ hev0),
      hR₀.continuous.continuousAt.eventually_mem
        (hR₀r.symm ▸ e.open_source.mem_nhds (e.map_target hyt)), harg]
      with r hr hr3 hr4
    obtain ⟨h1, h2, h3⟩ := hr
    rw [h3, h1, h2, comp_apply, e.left_inv hr3]
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · show ((r.2 : ℂ) * Complex.exp (r.1.1 * Complex.I) * v / v).arg = r.1.1
      rw [mul_div_cancel_right₀ _ hv0, Complex.arg_real_mul _ hr4.1, Complex.arg_exp_mul_I,
        toIocMod_eq_self]
      obtain ⟨a, b⟩ := abs_lt.1 hr4.2
      exact ⟨a, by linarith⟩
    · show ‖(r.2 : ℂ) * Complex.exp (r.1.1 * Complex.I) * v‖ = r.2
      simp [Complex.norm_exp_ofReal_mul_I, hv1, abs_of_pos hr4.1]
  have hGd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun z => ((q z, h z), rad z)) y :=
    (((hq y).mdifferentiableAt (by simp)).prodMk_space
      ((hh y).mdifferentiableAt (by simp))).prodMk_space
      ((hrad y).mdifferentiableAt (by simp))
  have hcomp := mfderiv_comp r₀ (g := fun z => ((q z, h z), rad z)) (f := e ∘ R₀)
    (hRy.symm ▸ hGd) hR
  rw [Filter.EventuallyEq.mfderiv_eq (show (fun z => ((q z, h z), rad z)) ∘ (e ∘ R₀)
    =ᶠ[𝓝 r₀] id from hev), mfderiv_id] at hcomp
  intro z
  refine ⟨mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (e ∘ R₀) r₀ z, ?_⟩
  have := (DFunLike.congr_fun hcomp z).symm
  rw [hRy] at this
  exact this

/-- A field along which `q` grows at unit speed and a function stays fixed, near a point where
both can be prescribed. -/
private theorem exists_field_keeping_one {q G : N → ℝ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) {y : N}
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (q z, G z)) y)) :
    ∃ (U : Set N) (Y : (z : N) → TangentSpace (𝓡 3) z), IsOpen U ∧ y ∈ U ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun z ↦ (⟨z, Y z⟩ : TangentBundle (𝓡 3) N)) U ∧
      ∀ z ∈ U, mvfderiv (𝓡 3) q z (Y z) = 1 ∧ mvfderiv (𝓡 3) G z (Y z) = 0 := by
  obtain ⟨U, Y, hU, hyU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
    (hq.prodMk_space hG).contMDiffOn (mem_univ y) hs (((1 : ℝ), (0 : ℝ)))
  refine ⟨U, Y, hU, hyU, hY, fun z hz => ?_⟩
  have e' := (mfderiv_pair_apply ((hq z).mdifferentiableAt (by simp))
    ((hG z).mdifferentiableAt (by simp)) (Y z)).symm.trans (hYv z hz)
  exact ⟨congrArg Prod.fst e', congrArg Prod.snd e'⟩

/-- A field along which `q` grows at unit speed and two functions stay fixed, near a point where
all can be prescribed. -/
private theorem exists_field_keeping_two {q G G' : N → ℝ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G') {y : N}
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun z => ((q z, G z), G' z)) y)) :
    ∃ (U : Set N) (Y : (z : N) → TangentSpace (𝓡 3) z), IsOpen U ∧ y ∈ U ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun z ↦ (⟨z, Y z⟩ : TangentBundle (𝓡 3) N)) U ∧
      ∀ z ∈ U, mvfderiv (𝓡 3) q z (Y z) = 1 ∧ mvfderiv (𝓡 3) G z (Y z) = 0 ∧
        mvfderiv (𝓡 3) G' z (Y z) = 0 := by
  obtain ⟨U, Y, hU, hyU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
    ((hq.prodMk_space hG).prodMk_space hG').contMDiffOn (mem_univ y) hs
    ((((1 : ℝ), (0 : ℝ)), (0 : ℝ)))
  refine ⟨U, Y, hU, hyU, hY, fun z hz => ?_⟩
  have hqz := (hq z).mdifferentiableAt (n := ∞) (by simp)
  have hGz := (hG z).mdifferentiableAt (n := ∞) (by simp)
  have e₁ := (mfderiv_pair_apply (hqz.prodMk_space hGz) ((hG' z).mdifferentiableAt (by simp))
    (Y z)).symm.trans (hYv z hz)
  have e₂ := (mfderiv_pair_apply hqz hGz (Y z)).symm.trans (congrArg Prod.fst e₁)
  exact ⟨congrArg Prod.fst e₂, congrArg Prod.snd e₂, congrArg Prod.snd e₁⟩

variable [T2Space N] [SigmaCompactSpace N]

/-- **The plane of the square of a ray, with its tube.** -/
theorem Frame.IsFingerChart.exists_squareLevel {F : Frame O P} {φ : N → ℂ} (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (htre : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, (F.disc y).im)) x))
    (hoff : ∀ x ∈ discSet P F.core F.disc, x ∈ P.sutures → φ x ≠ 1)
    {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : F.IsFingerChart φ i M Lv e) {v : ℂ} (hv : v ∈ M) {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1)
    {W : Set N} (hW : IsOpen W)
    (hDW : connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T)) ⊆ W)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ (k : ℂ → N) (Θ : OpenPartialHomeomorph (ℂ × ℝ) N) (κ : ℝ × ℝ → ℂ)
      (V : Set ((ℝ × ℝ) × ℝ)),
      F.IsSquareLevel φ i e v c W
        (connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T))) k Θ κ V := by
  classical
  set D := connectedComponentIn (discSet P F.core F.disc) (e ((2 : ℂ) * v, T))
  have hb : e ((2 : ℂ) * v, T) ∈ discSet P F.core F.disc := connectedComponentIn_subset _ _
    (by simpa using he.ray_mem hv (ρ := 2) ⟨by norm_num, by norm_num⟩ hT hT)
  have hD : D ∈ F.discs := mem_image_of_mem _ hb
  have hDs : D ⊆ discSet P F.core F.disc := connectedComponentIn_subset _ _
  have hDc : IsCompact D := F.isCompact_of_mem_discs hD
  have hv1 := he.norm_ray v hv
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv1
  have hray : ∀ x ∈ Icc (0 : ℝ) c, e (v, x) ∈ D := fun x hx => by
    simpa using he.ray_mem hv (ρ := 1) ⟨le_rfl, by norm_num⟩ hT ⟨hx.1, hx.2.trans hc1.le⟩
  have hvbox : ∀ x ∈ Icc (0 : ℝ) c, (v, x) ∈ fingerBox := fun x hx =>
    ⟨hv1.trans_le (by norm_num : (1 : ℝ) ≤ 4),
      abs_le.2 ⟨by linarith [hx.1], hx.2.trans hc1.le⟩⟩
  have hDi : ∀ j ≠ i, ∀ y ∈ D, F.core j y < 0 := fun j hj y hy => by
    refine lt_of_le_of_ne ((hDs hy).1.2 j) fun h0 => hj ?_
    exact F.eq_of_core_eq_zero_of_mem_disc hD (hray 0 ⟨le_rfl, hc0⟩)
      ((he.core_iff _ (hvbox 0 ⟨le_rfl, hc0⟩) le_rfl).2.2 hv1) hy h0
  obtain ⟨q, h, u, w, σ, hσ, hq, hh, hu, heq, hh0, hdh, huφ, hqd, hdq⟩ :=
    he.exists_adapted hφ hv hc1
  have hdd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have hK : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core i) := (F.isStage i).isCompactSide.contMDiff
  have hφi := hφ.contMDiff_im
  have hS := P.contMDiff_sign
  have hmd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y := fun hf y => (hf y).mdifferentiableAt (by simp)
  have hscale : ∀ y ∈ D, ∀ t : ℝ, ∃ t' : ℝ, ∀ X,
      mvfderiv (𝓡 3) (fun z => (F.disc z).im) y X = t' → mvfderiv (𝓡 3) q y X = t := by
    intro y hy t
    obtain ⟨a, ha, hqa⟩ := hdq y (hDs hy)
    refine ⟨t / (a * σ), fun X hX => ?_⟩
    refine (hqa X).trans ?_
    show a * (σ * mvfderiv (𝓡 3) (fun z => (F.disc z).im) y X) = t
    rw [hX]
    field_simp
  have hscaleH : ∀ y, P.height y = 0 → ∀ t : ℝ, ∃ t' : ℝ, ∀ X,
      mvfderiv (𝓡 3) P.height y X = t' → mvfderiv (𝓡 3) h y X = t := by
    intro y hy t
    obtain ⟨a, ha, hha⟩ := hdh y hy
    refine ⟨t / a, fun X hX => (hha X).trans ?_⟩
    show a * mvfderiv (𝓡 3) P.height y X = t
    rw [hX]
    field_simp
  have hscaleU : ∀ y, 0 ≤ P.height y → φ y = 1 → ∀ t : ℝ, ∃ t' : ℝ, ∀ X,
      mvfderiv (𝓡 3) (fun z => (φ z).im) y X = t' → mvfderiv (𝓡 3) u y X = t := by
    intro y hy hy1 t
    obtain ⟨a, ha, hua⟩ := (huφ y hy hy1).1
    refine ⟨t / a, fun X hX => (hua X).trans ?_⟩
    show a * mvfderiv (𝓡 3) (fun z => (φ z).im) y X = t
    rw [hX]
    field_simp
  -- what the equations can take on the square
  have hreg : ∀ y ∈ D, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q y ≠ 0 := fun y hy h0 => by
    obtain ⟨t', ht'⟩ := hscale y hy 1
    obtain ⟨X, hX⟩ := exists_mfderiv_single (F.regular y (hDs hy)) t'
    have := ht' X hX
    rw [show mvfderiv (𝓡 3) q y X = 0 from DFunLike.congr_fun h0 X] at this
    exact zero_ne_one this
  have hqK : ∀ y ∈ D, F.core i y = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (q z, F.core i z)) y) := fun y hy h0 =>
    surjective_prod (hmd hq y) (hmd hK y) fun a b => by
      obtain ⟨t', ht'⟩ := hscale y hy a
      obtain ⟨X, h1, h2⟩ := exists_mfderiv_pair (hmd hK y) (hmd hdd y)
        (F.transverse_core i y (hDs hy) h0) b t'
      exact ⟨X, ht' X h2, h1⟩
  have hqH : ∀ y ∈ D, P.height y = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (q z, P.height z)) y) := fun y hy h0 =>
    surjective_prod (hmd hq y) (hmd hH y) fun a b => by
      obtain ⟨t', ht'⟩ := hscale y hy a
      obtain ⟨X, h1, h2⟩ := exists_mfderiv_pair (hmd hH y) (hmd hdd y)
        (F.transverse_edge y (hDs hy) h0) b t'
      exact ⟨X, ht' X h2, h1⟩
  have hqKH : ∀ y ∈ D, F.core i y = 0 → P.height y = 0 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun z => (q z, F.core i z, P.height z)) y) :=
    fun y hy hk h0 => surjective_prod (hmd hq y) ((hmd hK y).prodMk_space (hmd hH y))
      fun a b => by
        obtain ⟨t', ht'⟩ := hscale y hy a
        obtain ⟨X, h1, h2, h3⟩ := exists_mfderiv_triple (hmd hH y) (hmd hK y) (hmd hdd y)
          (F.transverse_mouth i y (hDs hy) h0 hk) b.2 b.1 t'
        exact ⟨X, ht' X h3,
          (mfderiv_pair_apply (hmd hK y) (hmd hH y) X).trans (Prod.ext h2 h1)⟩
  -- the neighbourhood of the square
  set O' : Set N := W ∩ interior {y | 0 < (F.disc y).re ∧ (y ∈ discSet P F.core F.disc → y ∈ D) ∧
    (∀ j ≠ i, F.core j y < 0) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q y ≠ 0 ∧
    (F.core i y = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (q z, F.core i z)) y)) ∧
    (P.height y = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (q z, P.height z)) y)) ∧
    (F.core i y = 0 → P.height y = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun z => (q z, F.core i z, P.height z)) y))}
  have hO' : IsOpen O' := hW.inter isOpen_interior
  have hDO' : D ⊆ O' := fun y hy => by
    refine ⟨hDW hy, mem_interior_iff_mem_nhds.2 ?_⟩
    have hre : ∀ᶠ z in 𝓝 y, 0 < (F.disc z).re :=
      (Complex.continuous_re.comp F.contMDiff.continuous).continuousAt.eventually_const_lt
        (by simp [show F.disc y = 1 from (hDs hy).2])
    have hj : ∀ᶠ z in 𝓝 y, ∀ j ≠ i, F.core j z < 0 := eventually_all.2 fun j => by
      by_cases hji : j = i
      · exact .of_forall fun z h' => absurd hji h'
      · exact ((F.continuous_core j).continuousAt.eventually_lt_const (hDi j hji y hy)).mono
          fun z hz _ => hz
    have hne : ∀ᶠ z in 𝓝 y, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q z ≠ 0 := by
      filter_upwards [eventually_surjective_mfderiv hq fun t =>
        exists_mfderiv_single (hreg y hy) t] with z hz h0
      obtain ⟨X, hX⟩ := hz (1 : ℝ)
      rw [h0] at hX
      exact zero_ne_one (show (0 : ℝ) = 1 from hX)
    have hif : ∀ {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
        {G : N → V'} {S : Set N}, ContMDiff (𝓡 3) 𝓘(ℝ, V') ∞ G → IsClosed S →
        (y ∈ S → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V') G y)) →
        ∀ᶠ z in 𝓝 y, z ∈ S → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V') G z) := by
      intro V' _ _ _ G S hG hS hs
      by_cases hyS : y ∈ S
      · exact (eventually_surjective_mfderiv hG (hs hyS)).mono fun z hz _ => hz
      · exact mem_of_superset (hS.isOpen_compl.mem_nhds hyS) fun z hz h' => absurd h' hz
    have hcl : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → IsClosed {z | f z = 0} :=
      fun hf => isClosed_eq hf.continuous continuous_const
    filter_upwards [hre, F.eventually_mem_of_mem_discs hD hy, hj, hne,
      hif (hq.prodMk_space hK) (hcl hK) (hqK y hy), hif (hq.prodMk_space hH) (hcl hH) (hqH y hy),
      hif (hq.prodMk_space (hK.prodMk_space hH)) ((hcl hK).inter (hcl hH))
        (fun h' => hqKH y hy h'.1 h'.2)] with z h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, fun a b => h7 ⟨a, b⟩⟩
  have hO'D : ∀ y ∈ O', q y = 0 → F.core i y ≤ 0 → 0 ≤ P.height y → y ∈ D :=
    fun y hy hy0 hk h0 => by
    obtain ⟨hre, hmem, hj, -⟩ := interior_subset hy.2
    have hoffy : y ∈ offCores P F.core := ⟨h0, fun j => by
      by_cases hji : j = i
      exacts [hji ▸ hk, (hj j hji).le]⟩
    refine hmem ⟨hoffy, ?_⟩
    have him : (F.disc y).im = 0 := (hqd y hoffy hre).2.1 hy0
    have h1 : (F.disc y).re * (F.disc y).re + (F.disc y).im * (F.disc y).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, F.norm_eq_one y hoffy, one_pow]
    refine Complex.ext ?_ (by simpa using him)
    rw [Complex.one_re]
    nlinarith
  have hq0 : ∀ y ∈ discSet P F.core F.disc, q y = 0 := fun y hy =>
    (hqd y hy.1 (by simp [show F.disc y = 1 from hy.2])).2.2 (by simp [show F.disc y = 1 from hy.2])
  -- the box about the ray
  set Ω : Set (ℂ × ℝ) := e.source ∩ {p | ‖p.1‖ < 4 ∧ |p.2| < 1 ∧ 0 < (p.1 / v).re}
  have hΩ : IsOpen Ω := e.open_source.inter ((isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt continuous_snd.abs continuous_const).inter (isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_fst.div_const v)))))
  set Vq : Set N := e '' Ω ∩ interior {y | q y = ((e.symm y).1 / v).arg ∧ h y = (e.symm y).2 ∧
    u y = w (e.symm y).2}
  have hVq : IsOpen Vq :=
    (e.isOpen_image_of_subset_source hΩ inter_subset_left).inter isOpen_interior
  set S₀ : Set (ℂ × ℝ) := {v} ×ˢ Icc (0 : ℝ) c
  have hS₀ : IsCompact S₀ := isCompact_singleton.prod isCompact_Icc
  have hS₀Ω : S₀ ⊆ e.source ∩ e ⁻¹' Vq := by
    rintro ⟨Z, x⟩ ⟨rfl : Z = v, hx⟩
    have hs := he.box_subset (hvbox x hx)
    refine ⟨hs, mem_image_of_mem e ⟨hs, ?_, ?_, ?_⟩, mem_interior_iff_mem_nhds.2 (heq x hx)⟩
    · show ‖Z‖ < 4; rw [hv1]; norm_num
    · exact abs_lt.2 ⟨by linarith [hx.1], hx.2.trans_lt hc1⟩
    · simp [div_self hv0]
  obtain ⟨ε, hε, hεsub⟩ := hS₀.exists_cthickening_subset_open
    (e.continuousOn.isOpen_inter_preimage e.open_source hVq) hS₀Ω
  set Kp := cthickening ε S₀
  set K : Set N := e '' Kp
  have hKp : IsCompact Kp := hS₀.cthickening
  have hKs : Kp ⊆ e.source := fun p hp => (hεsub hp).1
  have hKc : IsCompact K := hKp.image_of_continuousOn (e.continuousOn.mono hKs)
  have hKV : K ⊆ Vq := image_subset_iff.2 fun p hp => (hεsub hp).2
  have hVqt : ∀ y ∈ Vq, y ∈ e.target ∧ e.symm y ∈ Ω := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := hy.1
    exact ⟨e.map_source hp.1, by rwa [e.left_inv hp.1]⟩
  have hVeq : ∀ y ∈ Vq, q y = ((e.symm y).1 / v).arg ∧ h y = (e.symm y).2 ∧
      u y = w (e.symm y).2 := fun y hy => interior_subset
    (s := {z | q z = ((e.symm z).1 / v).arg ∧ h z = (e.symm z).2 ∧ u z = w (e.symm z).2}) hy.2
  have hrayK : ∀ x ∈ Icc (0 : ℝ) c, e (v, x) ∈ interior K := fun x hx =>
    interior_maximal (image_mono (thickening_subset_cthickening ε S₀))
      (e.isOpen_image_of_subset_source isOpen_thickening
        ((thickening_subset_cthickening ε S₀).trans hKs))
      (mem_image_of_mem e (self_subset_thickening hε S₀ ⟨rfl, hx⟩))
  -- the radius
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hKc hVq hKV
  obtain ⟨χ, hχ1, hχ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) (𝓡 3) hKc.isClosed hKL
  set rad : N → ℝ := fun y => χ y * ‖(e.symm y).1‖
  have hrad : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ rad := contMDiff_of_tsupport fun y hy => by
    have hyL : y ∈ Vq := hLV (closure_minimal (fun z hz => by_contra fun hn =>
      (show rad z ≠ 0 from hz) (by simp [rad, hχ0 z hn])) hL.isClosed hy)
    obtain ⟨hyt, hys⟩ := hVqt y hyL
    refine (χ.contMDiff y).mul ?_
    have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ‖p.1‖) (e.symm y) :=
      (contDiffAt_norm ℝ (fun h' => by simpa [h'] using hys.2.2.2)).comp _ contDiffAt_fst
    exact hn.contMDiffAt.comp y
      (he.isLevelChart.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hyt))
  have hradeq : ∀ y ∈ K, rad =ᶠ[𝓝 y] fun z => ‖(e.symm z).1‖ := fun y hy => by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hy)] with z hz
    simp [rad, hz]
  have hqhr : ∀ y ∈ K,
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun z => ((q z, h z), rad z)) y) :=
    fun y hy => surjective_mfderiv_polar he.isLevelChart.contMDiffOn hv1 hq hh hrad
      (hVqt y (hKV hy)).1 (hVqt y (hKV hy)).2.2.2.2 (by
        filter_upwards [hVq.mem_nhds (hKV hy), hradeq y hy] with z hz hz'
        exact ⟨(hVeq z hz).1, (hVeq z hz).2.1, hz'⟩)
  -- the guards
  have hregH : ∀ y ∈ D, h y = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (q z, h z)) y) := fun y hy h0 =>
    surjective_prod (hmd hq y) (hmd hh y) fun a b => by
      obtain ⟨t', ht'⟩ := hscaleH y ((hh0 y).2.1 h0) b
      obtain ⟨X, h1, h2⟩ := exists_mfderiv_pair (hmd hq y) (hmd hH y)
        (hqH y hy ((hh0 y).2.1 h0)) a t'
      exact ⟨X, h1, ht' X h2⟩
  have hregU : ∀ y ∈ D, φ y = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (q z, u z)) y) := fun y hy h1 =>
    surjective_prod (hmd hq y) (hmd hu y) fun a b => by
      obtain ⟨t', ht'⟩ := hscale y hy a
      obtain ⟨t'', ht''⟩ := hscaleU y (hDs hy).1.1 h1 b
      obtain ⟨X, e1, e2⟩ := exists_mfderiv_pair (hmd hφi y) (hmd hdd y) (htr y (hDs hy) h1) t'' t'
      exact ⟨X, ht' X e2, ht'' X e1⟩
  have hregHU : ∀ y ∈ D, h y = 0 → φ y = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun z => ((q z, h z), u z)) y) :=
    fun y hy h0 h1 => (surjective_mfderiv_triple_iff (hmd hq y) (hmd hh y) (hmd hu y)).2
      fun a b d => by
        obtain ⟨t₁, ht₁⟩ := hscale y hy a
        obtain ⟨t₂, ht₂⟩ := hscaleH y ((hh0 y).2.1 h0) b
        obtain ⟨t₃, ht₃⟩ := hscaleU y (hDs hy).1.1 h1 d
        obtain ⟨X, e1, e2, e3⟩ := exists_mfderiv_triple (hmd hH y) (hmd hφi y) (hmd hdd y)
          (htre y (hDs hy) ((hh0 y).2.1 h0) h1) t₂ t₃ t₁
        exact ⟨X, ht₁ X e3, ht₂ X e1, ht₃ X e2⟩
  have hregHS : ∀ y ∈ D, h y = 0 → P.sign y = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun z => ((q z, h z), P.sign z)) y) :=
    fun y hy h0 h1 => (surjective_mfderiv_triple_iff (hmd hq y) (hmd hh y) (hmd hS y)).2
      fun a b d => by
        obtain ⟨t₁, ht₁⟩ := hscale y hy a
        obtain ⟨t₂, ht₂⟩ := hscaleH y ((hh0 y).2.1 h0) b
        obtain ⟨X, e1, e2, e3⟩ := exists_mfderiv_triple (hmd hH y) (hmd hS y) (hmd hdd y)
          (F.transverse_sutures y (hDs hy) ((hh0 y).2.1 h0) h1) t₂ d t₁
        exact ⟨X, ht₁ X e3, ht₂ X e1, e2⟩
  set l₁ : N → ℝ := fun y => |h y|
  set l₂ : N → ℝ := fun y => ‖φ y - 1‖
  set l₃ : N → ℝ := fun y => max |h y| |P.sign y|
  have hl₁ : Continuous l₁ := hh.continuous.abs
  have hl₂ : Continuous l₂ := (hφ.contMDiff.continuous.sub continuous_const).norm
  have hl₃ : Continuous l₃ := hl₁.max hS.continuous.abs
  have hz₁ : ∀ {y}, l₁ y ≤ 0 → h y = 0 := fun h' => abs_nonpos_iff.1 h'
  have hz₂ : ∀ {y}, l₂ y ≤ 0 → φ y = 1 := fun h' => sub_eq_zero.1 (norm_le_zero_iff.1 h')
  have hz₃ : ∀ {y}, l₃ y ≤ 0 → h y = 0 ∧ P.sign y = 0 := fun h' =>
    ⟨abs_nonpos_iff.1 ((le_max_left _ _).trans h'), abs_nonpos_iff.1 ((le_max_right _ _).trans h')⟩
  have hsep : ∀ y ∈ D, 0 < max (l₃ y) (l₂ y) := fun y hy => by
    by_contra! h'
    obtain ⟨a, b⟩ := max_le_iff.1 h'
    exact hoff y (hDs hy) ⟨(hh0 y).2.1 (hz₃ a).1, (hz₃ a).2⟩ (hz₂ b)
  have hsepK : ∀ y ∈ K, 0 < l₃ y := fun y hy => by
    by_contra! h'
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨hps, hpV⟩ := hεsub hp
    have hp2 : p.2 = 0 := by
      rw [← (hz₃ h').1, (hVeq _ hpV).2.1, e.left_inv hps]
    have hpΩ := (hVqt _ hpV).2
    rw [e.left_inv hps] at hpΩ
    exact he.off_sutures p ⟨hpΩ.2.1.le, hpΩ.2.2.1.le⟩ hp2 (hz₃ h').2
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ₀, hδ₀, ⟨⟨hg₁, hg₂⟩, hg₁₂, hg₃⟩, hg₄, hg₅⟩ :=
    hpos.and ((eventually_nhdsWithin_of_eventually_nhds
      ((((exists_pos_surjective_mfderiv (hq.prodMk_space hh) hDc hl₁
          fun y hy h' => hregH y hy (hz₁ h')).and
        (exists_pos_surjective_mfderiv (hq.prodMk_space hu) hDc hl₂
          fun y hy h' => hregU y hy (hz₂ h'))).and
        ((exists_pos_surjective_mfderiv ((hq.prodMk_space hh).prodMk_space hu) hDc (hl₁.max hl₂)
          fun y hy h' => hregHU y hy (hz₁ (max_le_iff.1 h').1) (hz₂ (max_le_iff.1 h').2)).and
        (exists_pos_surjective_mfderiv ((hq.prodMk_space hh).prodMk_space hS) hDc hl₃
          fun y hy h' => hregHS y hy (hz₃ h').1 (hz₃ h').2))).and
        ((eventually_forall_lt hDc (hl₃.max hl₂) hsep).and
          (eventually_forall_lt hKc hl₃ hsepK))))) |>.exists
  set Ch : Set N := {y | l₁ y ≤ δ₀}
  set Cu : Set N := {y | l₂ y ≤ δ₀}
  set Cs : Set N := {y | l₃ y ≤ δ₀}
  have hChc : IsClosed Ch := isClosed_le hl₁ continuous_const
  have hCuc : IsClosed Cu := isClosed_le hl₂ continuous_const
  have hCsc : IsClosed Cs := isClosed_le hl₃ continuous_const
  obtain ⟨g, hg, hgD', -⟩ := exists_isDiscMap_of_homeomorph_closedBall (F.isDisc _ hb).some
  have hgD : g '' closedBall 0 1 = D := hgD'
  have hgO : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ O' ∧ q (g z) = 0 := fun z hz =>
    have hgz : g z ∈ D := hgD ▸ mem_image_of_mem g hz
    ⟨hDO' hgz, hq0 _ (hDs hgz)⟩
  obtain ⟨k, d, Θ, hk, hki, hkO, hkL, hd, hdk, hKΘ, hΘs, hΘs', hΘO, hΘq, hΘ0, hkeep⟩ :=
    exists_levelTube hO' hq (fun x hx _ => (interior_subset hx.2).2.2.2.1) hg hgO
      (h := (![h, u, P.sign, rad] : Fin 4 → N → ℝ))
      (fun j => by fin_cases j; exacts [hh, hu, hS, hrad]) ![Ch ∪ K, Cu, Cs, K] fun y hy => by
    rw [hgD] at hy
    suffices H : ∃ (U : Set N) (Y : (z : N) → TangentSpace (𝓡 3) z), IsOpen U ∧ y ∈ U ∧
        ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun z ↦ (⟨z, Y z⟩ : TangentBundle (𝓡 3) N)) U ∧
        ∀ z ∈ U, mvfderiv (𝓡 3) q z (Y z) = 1 ∧ (z ∈ Ch ∪ K → mvfderiv (𝓡 3) h z (Y z) = 0) ∧
          (z ∈ Cu → mvfderiv (𝓡 3) u z (Y z) = 0) ∧
          (z ∈ Cs → mvfderiv (𝓡 3) P.sign z (Y z) = 0) ∧
          (z ∈ K → mvfderiv (𝓡 3) rad z (Y z) = 0) by
      obtain ⟨U, Y, hU, hyU, hY, hYv⟩ := H
      refine ⟨U, Y, hU, hyU, hY, fun z hz => ⟨(hYv z hz).1, fun j hj => ?_⟩⟩
      fin_cases j
      exacts [(hYv z hz).2.1 hj, (hYv z hz).2.2.1 hj, (hYv z hz).2.2.2.1 hj, (hYv z hz).2.2.2.2 hj]
    by_cases hyK : y ∈ K
    · obtain ⟨U, Y, hU, hyU, hY, hYv⟩ := exists_field_keeping_two hq hh hrad (hqhr y hyK)
      have hys : y ∈ Csᶜ := fun h' => (hg₅ y hyK).not_ge h'
      refine ⟨U ∩ (Vq ∩ Csᶜ), Y, hU.inter (hVq.inter hCsc.isOpen_compl), ⟨hyU, hKV hyK, hys⟩,
        hY.mono inter_subset_left, fun z hz => ?_⟩
      obtain ⟨e1, e2, e3⟩ := hYv z hz.1
      refine ⟨e1, fun _ => e2, fun _ => ?_, fun h' => absurd h' hz.2.2, fun _ => e3⟩
      -- on the finger the sheet depends on the height alone
      obtain ⟨hzt, hzΩ⟩ := hVqt z hz.2.1
      obtain ⟨-, hhz, -⟩ := hVeq z hz.2.1
      have hcx : ∀ᶠ x in 𝓝 (h z), w x = u (e ((e.symm z).1, x)) ∧
          ((e.symm z).1, x) ∈ e.source := by
        have hcont : ContinuousAt (fun x : ℝ => ((e.symm z).1, x)) (h z) := by fun_prop
        have h0 : ((e.symm z).1, h z) = e.symm z := by rw [hhz]
        have hs : ∀ᶠ x in 𝓝 (h z), ((e.symm z).1, x) ∈ e.source ∧
            e ((e.symm z).1, x) ∈ Vq :=
          hcont.preimage_mem_nhds ((e.continuousOn.isOpen_inter_preimage e.open_source hVq).mem_nhds
            (by rw [h0]; exact ⟨e.map_target hzt,
              by rw [mem_preimage, e.right_inv hzt]; exact hz.2.1⟩))
        filter_upwards [hs] with x hx
        exact ⟨by rw [(hVeq _ hx.2).2.2, e.left_inv hx.1], hx.1⟩
      have hwd : DifferentiableAt ℝ w (h z) := by
        have hc1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x => u (e ((e.symm z).1, x))) (h z) :=
          hu.contMDiffAt.comp _ ((he.isLevelChart.contMDiffOn.contMDiffAt
            (e.open_source.mem_nhds hcx.self_of_nhds.2)).comp (h z)
              (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt)
        exact ((contMDiffAt_iff_contDiffAt.1 hc1).differentiableAt (by simp)).congr_of_eventuallyEq
          (hcx.mono fun x hx => hx.1)
      have heqz : u =ᶠ[𝓝 z] w ∘ h := by
        filter_upwards [hVq.mem_nhds hz.2.1] with z' hz'
        obtain ⟨-, h2, h3⟩ := hVeq z' hz'
        simp [h2, h3]
      have e4 := mfderiv_comp_apply z hwd.mdifferentiableAt (hmd hh z) (Y z)
      rw [← heqz.mfderiv_eq, show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h z (Y z) = (0 : ℝ) from e2] at e4
      exact e4.trans (map_zero _)
    by_cases hys : y ∈ Cs
    · obtain ⟨U, Y, hU, hyU, hY, hYv⟩ := exists_field_keeping_two hq hh hS (hg₃ y hy hys)
      have hyu : y ∈ Cuᶜ := fun h' => (hg₄ y hy).not_ge (max_le hys h')
      exact ⟨U ∩ (Cuᶜ ∩ Kᶜ), Y, hU.inter (hCuc.isOpen_compl.inter hKc.isClosed.isOpen_compl),
        ⟨hyU, hyu, hyK⟩, hY.mono inter_subset_left, fun z hz => ⟨(hYv z hz.1).1,
          fun _ => (hYv z hz.1).2.1, fun h' => absurd h' hz.2.1, fun _ => (hYv z hz.1).2.2,
          fun h' => absurd h' hz.2.2⟩⟩
    have hopen : IsOpen (Csᶜ ∩ Kᶜ) := hCsc.isOpen_compl.inter hKc.isClosed.isOpen_compl
    by_cases hyh : y ∈ Ch <;> by_cases hyu : y ∈ Cu
    · obtain ⟨U, Y, hU, hyU, hY, hYv⟩ :=
        exists_field_keeping_two hq hh hu (hg₁₂ y hy (max_le hyh hyu))
      exact ⟨U ∩ (Csᶜ ∩ Kᶜ), Y, hU.inter hopen, ⟨hyU, hys, hyK⟩, hY.mono inter_subset_left,
        fun z hz => ⟨(hYv z hz.1).1, fun _ => (hYv z hz.1).2.1, fun _ => (hYv z hz.1).2.2,
          fun h' => absurd h' hz.2.1, fun h' => absurd h' hz.2.2⟩⟩
    · obtain ⟨U, Y, hU, hyU, hY, hYv⟩ := exists_field_keeping_one hq hh (hg₁ y hy hyh)
      exact ⟨U ∩ (Csᶜ ∩ Kᶜ ∩ Cuᶜ), Y, hU.inter (hopen.inter hCuc.isOpen_compl),
        ⟨hyU, ⟨hys, hyK⟩, hyu⟩, hY.mono inter_subset_left, fun z hz => ⟨(hYv z hz.1).1,
          fun _ => (hYv z hz.1).2, fun h' => absurd h' hz.2.2,
          fun h' => absurd h' hz.2.1.1, fun h' => absurd h' hz.2.1.2⟩⟩
    · obtain ⟨U, Y, hU, hyU, hY, hYv⟩ := exists_field_keeping_one hq hu (hg₂ y hy hyu)
      exact ⟨U ∩ (Csᶜ ∩ Kᶜ ∩ Chᶜ), Y, hU.inter (hopen.inter hChc.isOpen_compl),
        ⟨hyU, ⟨hys, hyK⟩, hyh⟩, hY.mono inter_subset_left, fun z hz => ⟨(hYv z hz.1).1,
          fun h' => h'.elim (fun a => absurd a hz.2.2) (fun a => absurd a hz.2.1.2),
          fun _ => (hYv z hz.1).2, fun h' => absurd h' hz.2.1.1, fun h' => absurd h' hz.2.1.2⟩⟩
    · obtain ⟨U, Y, hU, hyU, -, hY, hYv⟩ :=
        exists_local_field_mfderiv_eq_one isOpen_univ hq.contMDiffOn (mem_univ y) (hreg y hy)
      exact ⟨U ∩ (Csᶜ ∩ Kᶜ ∩ (Chᶜ ∩ Cuᶜ)), Y,
        hU.inter (hopen.inter (hChc.isOpen_compl.inter hCuc.isOpen_compl)),
        ⟨hyU, ⟨hys, hyK⟩, hyh, hyu⟩, hY.mono inter_subset_left, fun z hz => ⟨hYv z hz.1,
          fun h' => h'.elim (fun a => absurd a hz.2.2.1) (fun a => absurd a hz.2.1.2),
          fun h' => absurd h' hz.2.2.2, fun h' => absurd h' hz.2.1.1,
          fun h' => absurd h' hz.2.1.2⟩⟩
  set Δ : Set ℂ := {z | F.core i (k z) ≤ 0 ∧ 0 ≤ P.height (k z)}
  have hmemΔ : ∀ z, z ∈ Δ ↔ k z ∈ D := fun z =>
    ⟨fun hz => hO'D _ (hkO z).1 (hkO z).2 hz.1 hz.2, fun hz => ⟨(hDs hz).1.2 i, (hDs hz).1.1⟩⟩
  have hkd : k '' (d '' closedBall 0 1) = D := by
    rw [image_image, ← hgD]
    exact image_congr hdk
  have hdΔ : d '' closedBall 0 1 = Δ := by
    ext z
    rw [hmemΔ, ← hkd]
    exact ⟨fun hz => mem_image_of_mem k hz, fun hz => hki.mem_set_image.1 hz⟩
  have hwd : ∀ z, k z ∈ D → z ∈ d '' closedBall 0 1 := fun z hz => hdΔ ▸ (hmemΔ z).2 hz
  have hsrc : ∀ z, k z ∈ D → (z, (0 : ℝ)) ∈ Θ.source := fun z hz => hKΘ ⟨hwd z hz, rfl⟩
  have hint : ∀ {l : N → ℝ}, Continuous l → ∀ {y}, l y < δ₀ → y ∈ interior {z | l z ≤ δ₀} :=
    fun {l} hl {y} hy => interior_maximal (fun z (hz : l z < δ₀) => hz.le)
      (isOpen_lt hl continuous_const) hy
  have hnear : ∀ z, k z ∈ D → Tendsto Θ (𝓝 (z, (0 : ℝ))) (𝓝 (k z)) ∧
      Tendsto (fun p : ℂ × ℝ => k p.1) (𝓝 (z, (0 : ℝ))) (𝓝 (k z)) := fun z hz =>
    ⟨hΘ0 z (hsrc z hz) ▸ (Θ.continuousAt (hsrc z hz)),
      (hk.continuous.comp continuous_fst).tendsto _⟩
  have hplane := fun {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {G : N → V'}
      (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V') ∞ G) (z : ℂ)
      (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V') (fun y => (q y, G y)) (k z))) =>
    surjective_fderiv_comp_plane hq hk (fun a => (hkO a).2) hG (hkL z).choose_spec.1
      (hkL z).choose_spec.2 hs
  -- the reading of the finger
  set κ : ℝ × ℝ → ℂ := fun r => (Θ.symm (e ((r.1 : ℂ) * v, r.2))).1
  set good : Set ((ℝ × ℝ) × ℝ) := {r | r.1.1 ∈ Ioo (0 : ℝ) 4 ∧ |r.1.2| < 1 ∧
    ((r.1.1 : ℂ) * v, r.1.2) ∈ e.source ∧ e ((r.1.1 : ℂ) * v, r.1.2) ∈ Θ.target ∧
    (κ r.1, r.2) ∈ Θ.source ∧
    Θ (κ r.1, r.2) = e ((r.1.1 : ℂ) * Complex.exp (r.2 * Complex.I) * v, r.1.2)}
  have hp0 : Continuous fun r : (ℝ × ℝ) × ℝ => (r.1, (0 : ℝ)) := by fun_prop
  set V : Set ((ℝ × ℝ) × ℝ) := interior good ∩ (fun r => (r.1, (0 : ℝ))) ⁻¹' interior good
  have hseg : ∀ x ∈ Icc (0 : ℝ) c, good ∈ 𝓝 (((1 : ℝ), x), (0 : ℝ)) := by
    intro x hx
    obtain ⟨z, hz, hkz⟩ : e (v, x) ∈ k '' (d '' closedBall 0 1) := hkd.symm ▸ hray x hx
    have hzD : k z ∈ D := hkz ▸ hray x hx
    have hyK : e (v, x) ∈ interior K := hrayK x hx
    have hcv : Continuous fun r : (ℝ × ℝ) × ℝ => ((r.1.1 : ℂ) * v, r.1.2) := by fun_prop
    set r₀ : (ℝ × ℝ) × ℝ := (((1 : ℝ), x), (0 : ℝ))
    have hv' : ((r₀.1.1 : ℂ) * v, r₀.1.2) = (v, x) := by simp [r₀]
    have hvs : (v, x) ∈ e.source := he.box_subset (hvbox x hx)
    have hzt : e (v, x) ∈ Θ.target := by
      rw [← hkz, ← hΘ0 z (hsrc z hzD)]
      exact Θ.map_source (hsrc z hzD)
    have hzs : Θ.symm (e (v, x)) = (z, 0) := by
      rw [← hkz, ← hΘ0 z (hsrc z hzD), Θ.left_inv (hsrc z hzD)]
    have hcy : ContinuousAt (fun r : (ℝ × ℝ) × ℝ => e ((r.1.1 : ℂ) * v, r.1.2)) r₀ :=
      (e.continuousAt (hv'.symm ▸ hvs)).comp_of_eq hcv.continuousAt rfl
    have hcκ : Tendsto (fun r : (ℝ × ℝ) × ℝ => (κ r.1, r.2)) (𝓝 r₀) (𝓝 (z, (0 : ℝ))) := by
      have h1 := ((Θ.continuousAt_symm hzt).comp_of_eq hcy (by rw [hv']))
      have h2 : ContinuousAt (fun r : (ℝ × ℝ) × ℝ => (κ r.1, r.2)) r₀ :=
        (continuousAt_fst.comp h1).prodMk continuousAt_snd
      have h3 : κ r₀.1 = z := by simp only [κ]; rw [hv', hzs]
      simpa [h3] using h2.tendsto
    have hkeep₀ := hkeep z (hwd z hzD) 0 (hkz ▸ interior_mono subset_union_right hyK)
    have hkeep₃ := hkeep z (hwd z hzD) 3 (hkz ▸ hyK)
    have hev : ∀ᶠ y in 𝓝 (e (v, x)), y ∈ Vq ∧ rad y = ‖(e.symm y).1‖ :=
      (hVq.eventually_mem (hKV (interior_subset hyK))).and (hradeq _ (interior_subset hyK))
    filter_upwards [hcv.continuousAt.preimage_mem_nhds (hv'.symm ▸ e.open_source.mem_nhds hvs),
      hcy.eventually_mem (hv'.symm ▸ Θ.open_target.mem_nhds hzt),
      hcκ.eventually_mem (Θ.open_source.mem_nhds (hsrc z hzD)),
      hcκ.eventually hkeep₀, hcκ.eventually hkeep₃,
      ((hkz ▸ (hnear z hzD).1).comp hcκ).eventually hev,
      hcy.eventually (show ∀ᶠ y in 𝓝 (e ((r₀.1.1 : ℂ) * v, r₀.1.2)), _ from hv'.symm ▸ hev),
      ((continuous_fst.comp continuous_fst).tendsto r₀).eventually
        (Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (by norm_num : (1 : ℝ) < 4)),
      ((continuous_snd.comp continuous_fst).abs.tendsto r₀).eventually_lt_const
        (show |x| < 1 from abs_lt.2 ⟨by linarith [hx.1], hx.2.trans_lt hc1⟩)]
      with r hrs hrt hrsrc hr0 hr3 hry hry0 hrρ hrx
    refine ⟨hrρ, hrx, hrs, hrt, hrsrc, ?_⟩
    set y' := Θ (κ r.1, r.2)
    set yρ := e ((r.1.1 : ℂ) * v, r.1.2)
    replace hry : y' ∈ Vq ∧ rad y' = ‖(e.symm y').1‖ := hry
    obtain ⟨hq', hh', -⟩ := hVeq y' hry.1
    obtain ⟨hqρ, hhρ, -⟩ := hVeq yρ hry0.1
    rw [e.left_inv hrs] at hqρ hhρ
    have hκ2 : (Θ.symm yρ).2 = 0 := by
      rw [← hΘq _ (Θ.map_target hrt), Θ.right_inv hrt, hqρ]
      simp only [mul_div_cancel_right₀ _ hv0]
      exact Complex.arg_ofReal_of_nonneg hrρ.1.le
    have hκk : k (κ r.1) = yρ := by
      have h1 : (κ r.1, (0 : ℝ)) = Θ.symm yρ := Prod.ext rfl hκ2.symm
      rw [← hΘ0 _ (h1 ▸ Θ.map_target hrt), h1, Θ.right_inv hrt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val] at hr0 hr3
    rw [hκk, hhρ] at hr0
    rw [hκk, hry0.2, hry.2, e.left_inv hrs] at hr3
    conv_lhs => rw [← e.right_inv (hVqt y' hry.1).1]
    congr 1
    refine Prod.ext ?_ (hh'.symm.trans hr0)
    have hn : ‖(e.symm y').1 / v‖ = r.1.1 := by
      rw [norm_div, hv1, div_one, hr3]
      simpa [hv1] using hrρ.1.le
    have harg : ((e.symm y').1 / v).arg = r.2 := by
      rw [← hq']
      exact hΘq _ hrsrc
    calc (e.symm y').1 = (e.symm y').1 / v * v := (div_mul_cancel₀ _ hv0).symm
      _ = _ := by rw [← Complex.norm_mul_exp_arg_mul_I ((e.symm y').1 / v), hn, harg]
  refine ⟨k, Θ, κ, V,
    { contMDiff_plane := hk
      injective_plane := hki
      exists_disc := ⟨d, hd, hdΔ⟩
      image_eq := show k '' Δ = D by rw [← hdΔ]; exact hkd
      contMDiffOn := hΘs
      contMDiffOn_symm := hΘs'
      mem_source := hsrc
      apply_zero := hΘ0
      target_subset := hΘO.trans inter_subset_left
      core_neg := fun j hj p hp => (interior_subset (hΘO (Θ.map_source hp)).2).2.2.1 j hj
      off_discs := fun p hp hpd => (hΘq p hp).symm.trans (hq0 _ hpd)
      regular_core := fun z hz =>
        fderiv_comp_ne_zero (hplane hK z ((interior_subset (hkO z).1.2).2.2.2.2.1 hz))
      regular_height := fun z hz =>
        fderiv_comp_ne_zero (hplane hH z ((interior_subset (hkO z).1.2).2.2.2.2.2.1 hz))
      cross := fun z hz hz' => hplane (hK.prodMk_space hH) z
        ((interior_subset (hkO z).1.2).2.2.2.2.2.2 hz hz')
      regular_sheet := fun z hzD hz1 => fderiv_comp_ne_zero (hplane hφi z
        (surjective_prod (hmd hq _) (hmd hφi _) fun a b => by
          obtain ⟨t', ht'⟩ := hscale _ hzD a
          obtain ⟨X, e1, e2⟩ :=
            exists_mfderiv_pair (hmd hφi _) (hmd hdd _) (htr _ (hDs hzD) hz1) b t'
          exact ⟨X, ht' X e2, e1⟩))
      transverse_sheet := fun z hzD hz1 hz0 => hplane (hφi.prodMk_space hH) z
        (surjective_prod (hmd hq _) ((hmd hφi _).prodMk_space (hmd hH _)) fun a b => by
          obtain ⟨t', ht'⟩ := hscale _ hzD a
          obtain ⟨X, e1, e2, e3⟩ := exists_mfderiv_triple (hmd hH _) (hmd hφi _) (hmd hdd _)
            (htre _ (hDs hzD) hz0 hz1) b.2 b.1 t'
          exact ⟨X, ht' X e3,
            (mfderiv_pair_apply (hmd hφi _) (hmd hH _) X).trans (Prod.ext e2 e1)⟩)
      transverse_sutures := fun z hzD hz0 hzs => hplane (hS.prodMk_space hH) z
        (surjective_prod (hmd hq _) ((hmd hS _).prodMk_space (hmd hH _)) fun a b => by
          obtain ⟨t', ht'⟩ := hscale _ hzD a
          obtain ⟨X, e1, e2, e3⟩ := exists_mfderiv_triple (hmd hH _) (hmd hS _) (hmd hdd _)
            (F.transverse_sutures _ (hDs hzD) hz0 hzs) b.2 b.1 t'
          exact ⟨X, ht' X e3,
            (mfderiv_pair_apply (hmd hS _) (hmd hH _) X).trans (Prod.ext e2 e1)⟩)
      height_keep := fun z hzD => ?_
      sheet_keep := fun z hzD hz1 => ?_
      suture_keep := fun z hzD hz0 hzs => ?_
      isOpen_domain := isOpen_interior.inter (isOpen_interior.preimage hp0)
      segment_mem := fun x hx => ⟨mem_interior_iff_mem_nhds.2 (hseg x hx),
        mem_interior_iff_mem_nhds.2 (hseg x hx)⟩
      contDiffOn_reading := ?_
      finger := fun r hr => ⟨⟨hr.2, hr.2⟩, (interior_subset hr.1).1, (interior_subset hr.1).2.1,
        (interior_subset hr.1).2.2.2.2⟩ }⟩
  · by_cases hz0 : P.height (k z) = 0
    · have hzi : k z ∈ interior (Ch ∪ K) := interior_mono subset_union_left
        (hint hl₁ (show l₁ (k z) < δ₀ by simp [l₁, (hh0 _).2.2 hz0, hδ₀]))
      filter_upwards [hkeep z (hwd z hzD) 0 hzi] with p hp
      simp only [Matrix.cons_val_zero] at hp
      rw [← (hh0 (Θ p)).1, ← (hh0 (k p.1)).1, ← (hh0 (Θ p)).2, ← (hh0 (k p.1)).2, hp]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have hpos : 0 < P.height (k z) := lt_of_le_of_ne (hDs hzD).1.1 (Ne.symm hz0)
      filter_upwards [((hH.continuous.tendsto _).comp (hnear z hzD).1).eventually_const_lt hpos,
        ((hH.continuous.tendsto _).comp (hnear z hzD).2).eventually_const_lt hpos] with p hp hp'
      exact ⟨iff_of_true hp hp', iff_of_false hp.ne' hp'.ne'⟩
  · have hzi : k z ∈ interior Cu := hint hl₂ (show l₂ (k z) < δ₀ by simp [l₂, hz1, hδ₀])
    have hsgn := (huφ _ (hDs hzD).1.1 hz1).2
    filter_upwards [hkeep z (hwd z hzD) 1 hzi, (hnear z hzD).1.eventually hsgn,
      (hnear z hzD).2.eventually hsgn] with p hp hp1 hp2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hp
    rw [← hp1.1, ← hp2.1, ← hp1.2, ← hp2.2, hp]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have hzi : k z ∈ interior Cs :=
      hint hl₃ (show l₃ (k z) < δ₀ by simp [l₃, (hh0 _).2.2 hz0, hzs, hδ₀])
    filter_upwards [hkeep z (hwd z hzD) 2 hzi] with p hp
    simp only [Matrix.cons_val] at hp
    rw [hp]
  · intro r hr
    obtain ⟨-, -, hrs, hrt, -, -⟩ := interior_subset hr.1
    have h1 : ContDiff ℝ ∞ fun r : ℝ × ℝ => ((r.1 : ℂ) * v, r.2) :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).prodMk contDiff_snd
    have h2 := (hΘs'.contMDiffAt (Θ.open_target.mem_nhds hrt)).comp r
      ((he.isLevelChart.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hrs)).comp r
        h1.contMDiff.contMDiffAt)
    exact ((contMDiffAt_iff_contDiffAt.1 h2).fst).contDiffWithinAt

end Canon.Sutured

end
