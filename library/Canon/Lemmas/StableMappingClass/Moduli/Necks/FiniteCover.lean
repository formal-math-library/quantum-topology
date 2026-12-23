/-
Proper functions of small degree over a disc.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Lemmas.RiemannSurface.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Finite covers of a disc by an open piece of a surface

Let `F` be holomorphic on an open set `S` of a Riemann surface, proper over an open set `U` of
the plane, nowhere locally constant, locally injective off the finite set `P`, with `d` preimages
at one regular value.  If `U` is convex every regular value then has `d` preimages; for `d = 2`
the function is a square at the points of `P`, whose fibres have one point; for `d = 1` there are
no such points.

## Main results

* `StableMappingClass.Moduli.Necks.IsFiniteCover`: the hypotheses.
* `StableMappingClass.Moduli.Necks.IsFiniteCover.exists_square`: the coordinate at a critical
  point in which `F` is a square.
* `StableMappingClass.Moduli.Necks.IsFiniteCover.fibre_eq_pair`,
  `StableMappingClass.Moduli.Necks.IsFiniteCover.fibre_eq_singleton`: the fibres.
-/

open Set Metric Filter Topology Complex
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.Necks

/-- A convex open set of the plane less finitely many points is preconnected. -/
theorem isPreconnected_sdiff_finite {V E : Set ℂ} (hV : Convex ℝ V) (hVo : IsOpen V)
    (hE : E.Finite) : IsPreconnected (V \ E) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  obtain rfl | hab := eq_or_ne a b
  · exact ⟨{a}, singleton_subset_iff.2 ha, mem_singleton a, mem_singleton a,
      isPreconnected_singleton⟩
  -- bend the segment from `a` to `b` away from the finitely many points
  set p : ℝ → ℂ := fun s => (a + b) / 2 + s * I * (b - a)
  have hp : Continuous p := by fun_prop
  have hp0 : p 0 ∈ V := by
    have h := hV ha.1 hb.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert h using 1
    simp only [p, real_smul, ofReal_zero]
    push_cast
    ring
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 (hVo.preimage hp) 0 hp0
  set bad : Set ℝ := (fun f : ℂ => ((f - a) / (b - a)).im / (2 * ((f - a) / (b - a)).re)) '' E ∪
    (fun f : ℂ => -(((f - b) / (a - b)).im / (2 * ((f - b) / (a - b)).re))) '' E
  obtain ⟨s, ⟨hs0, hsε⟩, hs⟩ : ((Ioo 0 ε) \ bad).Nonempty :=
    ((Ioo_infinite hε).sdiff ((hE.image _).union (hE.image _))).nonempty
  have hsV : p s ∈ V := hεV (mem_ball_zero_iff.2 (by rwa [Real.norm_of_nonneg hs0.le]))
  have hav : ∀ x ∈ segment ℝ a (p s) ∪ segment ℝ (p s) b, x ∉ E := by
    rintro x (hx | hx) hxE
    · rw [segment_eq_image'] at hx
      obtain ⟨τ, -, rfl⟩ := hx
      rcases eq_or_ne τ 0 with rfl | hτ
      · exact ha.2 (by simpa using hxE)
      refine hs (Or.inl ⟨_, hxE, ?_⟩)
      have e : (a + τ • (p s - a) - a) / (b - a) = (τ : ℂ) * (1 / 2 + s * I) := by
        rw [add_sub_cancel_left, real_smul, div_eq_iff (sub_ne_zero.2 hab.symm)]
        simp only [p]
        ring
      simp only [e]
      simp
      field_simp
    · rw [segment_symm, segment_eq_image'] at hx
      obtain ⟨τ, -, rfl⟩ := hx
      rcases eq_or_ne τ 0 with rfl | hτ
      · exact hb.2 (by simpa using hxE)
      refine hs (Or.inr ⟨_, hxE, ?_⟩)
      have e : (b + τ • (p s - b) - b) / (a - b) = (τ : ℂ) * (1 / 2 - s * I) := by
        rw [add_sub_cancel_left, real_smul, div_eq_iff (sub_ne_zero.2 hab)]
        simp only [p]
        ring
      simp only [e]
      simp
      field_simp
  refine ⟨segment ℝ a (p s) ∪ segment ℝ (p s) b, fun x hx => ⟨?_, hav x hx⟩,
    Or.inl (left_mem_segment ℝ _ _), Or.inr (right_mem_segment ℝ _ _),
    IsPreconnected.union (p s) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
      (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected⟩
  exact hx.elim (fun h => hV.segment_subset ha.1 hsV h) fun h => hV.segment_subset hsV hb.1 h

/-- A holomorphic function without zero at a point has holomorphic roots near it. -/
theorem exists_root {G : ℂ → ℂ} {U : Set ℂ} {z : ℂ} {k : ℕ} (hk : k ≠ 0) (hU : IsOpen U)
    (hz : z ∈ U) (hG : DifferentiableOn ℂ G U) (h0 : G z ≠ 0) :
    ∃ δ > 0, ball z δ ⊆ U ∧ ∃ r : ℂ → ℂ, DifferentiableOn ℂ r (ball z δ) ∧
      ∀ x ∈ ball z δ, r x ^ k = G x ∧ r x ≠ 0 := by
  have h1 : ContinuousAt (fun x => G x / G z) z :=
    ((hG.continuousOn.continuousAt (hU.mem_nhds hz)).div_const _)
  have h2 : ∀ᶠ x in 𝓝 z, G x / G z ∈ slitPlane ∧ x ∈ U := by
    refine (h1.eventually_mem (isOpen_slitPlane.mem_nhds ?_)).and (hU.mem_nhds hz)
    simp [div_self h0, one_mem_slitPlane]
  obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨δ, hδ, fun x hx => (hδU x hx).2,
    fun x => G z ^ (k : ℂ)⁻¹ * (G x / G z) ^ (k : ℂ)⁻¹, ?_, fun x hx => ?_⟩
  · refine (DifferentiableOn.cpow ((hG.mono fun x hx => (hδU x hx).2).div_const _)
      (differentiableOn_const _) fun x hx => (hδU x hx).1).const_mul _
  · have h := slitPlane_ne_zero (hδU x hx).1
    have hroot : ∀ w : ℂ, (w ^ (k : ℂ)⁻¹) ^ k = w := fun w => cpow_nat_inv_pow w hk
    refine ⟨?_, mul_ne_zero ?_ ?_⟩
    · rw [mul_pow, hroot, hroot, mul_div_cancel₀ _ h0]
    · exact fun e => h0 (by rw [← hroot (G z), e, zero_pow hk])
    · exact fun e => h (by rw [← hroot (G x / G z), e, zero_pow hk])

/-- A number other than zero has `k` distinct roots of order `k`, all of one modulus. -/
theorem exists_roots {k : ℕ} (hk : k ≠ 0) {v : ℂ} (hv : v ≠ 0) :
    ∃ R : Finset ℂ, R.card = k ∧ ∀ w ∈ R, w ^ k = v ∧ ‖w‖ ^ k = ‖v‖ := by
  set ζ := Complex.exp (2 * Real.pi * I / k) with hζ
  have hprim : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk
  set w₀ := v ^ (k : ℂ)⁻¹
  have hw₀ : w₀ ^ k = v := cpow_nat_inv_pow v hk
  have hw0 : w₀ ≠ 0 := fun h => hv (by rw [← hw₀, h, zero_pow hk])
  refine ⟨(Finset.range k).image fun i => w₀ * ζ ^ i, ?_, fun w hw => ?_⟩
  · rw [Finset.card_image_of_injOn fun i hi j hj he => hprim.pow_inj (Finset.mem_range.1 hi)
      (Finset.mem_range.1 hj) (mul_left_cancel₀ hw0 he), Finset.card_range]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    have h : (w₀ * ζ ^ i) ^ k = v := by
      rw [mul_pow, hw₀, ← pow_mul, mul_comm i k, pow_mul, hprim.pow_eq_one, one_pow, mul_one]
    exact ⟨h, by rw [← norm_pow, h]⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The function `F` on the open set `S` is holomorphic, proper over `U` with values in it and
nowhere locally constant, `P` is the set of points where it is not locally injective, and some
value that is not the value of such a point has exactly `d` preimages. -/
structure IsFiniteCover (F : X → ℂ) (S : Set X) (U : Set ℂ) (P : Finset X) (d : ℕ) : Prop where
  /-- The piece of the surface is open. -/
  isOpen : IsOpen S
  /-- The function is holomorphic there. -/
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F S
  /-- The values lie in `U`. -/
  mapsTo : MapsTo F S U
  /-- The function is proper over `U`. -/
  isCompact : ∀ K ⊆ U, IsCompact K → IsCompact (S ∩ F ⁻¹' K)
  /-- The function is nowhere locally constant. -/
  not_eventually_eq : ∀ x ∈ S, ¬∀ᶠ y in 𝓝 x, F y = F x
  /-- The critical points lie in the piece. -/
  subset : ↑P ⊆ S
  /-- The function is locally injective away from them. -/
  exists_injOn : ∀ x ∈ S, x ∉ P → ∃ V ∈ 𝓝 x, InjOn F V
  /-- The function is not locally injective at them. -/
  not_injOn : ∀ x ∈ P, ∀ V ∈ 𝓝 x, ¬InjOn F V
  /-- Some regular value has `d` preimages. -/
  exists_ncard : ∃ z ∈ U, z ∉ F '' (P : Set X) ∧ (S ∩ F ⁻¹' {z}).ncard = d

/-- Near a point where it is not locally constant a holomorphic function is a power of a
coordinate. -/
theorem exists_power {F : X → ℂ} {S : Set X} (hS : IsOpen S)
    (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F S) {x : X} (hx : x ∈ S)
    (hne : ¬∀ᶠ y in 𝓝 x, F y = F x) :
    ∃ (k : ℕ) (V : Set X) (ζ : X → ℂ), k ≠ 0 ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ S ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ζ V ∧ InjOn ζ V ∧ ζ x = 0 ∧ ∀ y ∈ V, F y = F x + ζ y ^ k := by
  set e := chartAt ℂ x with he
  set g : ℂ → ℂ := fun w => F (e.symm w) - F x with hg
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  set O := e.target ∩ e.symm ⁻¹' S with hO
  have hOo : IsOpen O := e.symm.isOpen_inter_preimage hS
  have hxO : e x ∈ O := ⟨e.map_source hxe, by rw [mem_preimage, e.left_inv hxe]; exact hx⟩
  have hgd : DifferentiableOn ℂ g O := by
    have h : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F ∘ e.symm) O :=
      hF.comp ((mdifferentiable_chart x).2.mono inter_subset_left) fun w hw => hw.2
    exact (mdifferentiableOn_iff_differentiableOn.1 h).sub_const _
  have hga : AnalyticAt ℂ g (e x) := hgd.analyticAt (hOo.mem_nhds hxO)
  have hfin : analyticOrderAt g (e x) ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    refine fun h => hne ?_
    filter_upwards [(e.continuousAt hxe).eventually h, e.open_source.mem_nhds hxe] with y hy hys
    simpa [hg, e.left_inv hys, sub_eq_zero] using hy
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hfin
  obtain ⟨u, hu, hu0, hev⟩ := hga.analyticOrderAt_eq_natCast.1 hk.symm
  have hg0 : g (e x) = 0 := by simp [hg, e.left_inv hxe]
  have hk0 : k ≠ 0 := fun h => hu0 (by simpa [h, hg0] using hev.self_of_nhds.symm)
  have hev' : ∀ᶠ w in 𝓝 (e x), g w = (w - e x) ^ k * u w :=
    hev.mono fun w hw => by simpa using hw
  obtain ⟨N, hNsub, hNo, hxN⟩ := _root_.eventually_nhds_iff.1
    ((hev'.and hu.eventually_analyticAt).and (hOo.mem_nhds hxO))
  obtain ⟨δ, hδ, hδN, r, hrd, hr⟩ := exists_root hk0 hNo hxN
    (fun w hw => (hNsub w hw).1.2.differentiableAt.differentiableWithinAt) hu0
  -- the root of `g` has a simple zero
  set η : ℂ → ℂ := fun w => (w - e x) * r w
  have hηd : DifferentiableOn ℂ η (ball (e x) δ) := (differentiableOn_id.sub_const _).mul hrd
  have hder : HasStrictDerivAt η (r (e x)) (e x) := by
    have ha := (hηd.analyticAt (ball_mem_nhds _ hδ)).hasStrictDerivAt
    have h1 : HasDerivAt η (r (e x)) (e x) := by
      simpa using ((hasDerivAt_id (e x)).sub_const (e x)).fun_mul
        (hrd.differentiableAt (ball_mem_nhds _ hδ)).hasDerivAt
    rwa [h1.deriv] at ha
  set h := hder.hasStrictFDerivAt_equiv (hr _ (mem_ball_self hδ)).2 with hh
  set B := h.toOpenPartialHomeomorph η with hB
  refine ⟨k, e.source ∩ e ⁻¹' (ball (e x) δ ∩ B.source), η ∘ e, hk0,
    e.isOpen_inter_preimage (isOpen_ball.inter B.open_source),
    ⟨hxe, mem_ball_self hδ, h.mem_toOpenPartialHomeomorph_source⟩, fun y hy => ?_, ?_,
    fun y hy y' hy' heq => e.injOn hy.1 hy'.1 ?_, by simp [η], fun y hy => ?_⟩
  · simpa [e.left_inv hy.1] using (hNsub _ (hδN hy.2.1)).2.2
  · exact (mdifferentiableOn_iff_differentiableOn.2 hηd).comp
      ((mdifferentiable_chart x).1.mono inter_subset_left)
      fun y hy => hy.2.1
  · have hco : ∀ w, B w = η w := fun w => by
      rw [hB, h.toOpenPartialHomeomorph_coe]
    exact B.injOn hy.2.2 hy'.2.2 (by rw [hco, hco]; exact heq)
  · have h1 := (hNsub _ (hδN hy.2.1)).1.1
    simp only [hg, e.left_inv hy.1] at h1
    simp only [Function.comp_apply, η, mul_pow, (hr _ hy.2.1).1]
    linear_combination h1

namespace IsFiniteCover

variable {F : X → ℂ} {S : Set X} {U : Set ℂ} {P : Finset X} {d : ℕ}

omit [RiemannSurface X] in
/-- The preimages of values near `z` are near the preimages of `z`. -/
theorem exists_ball_subset (hF : IsFiniteCover F S U P d) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    {V : Set X} (hV : IsOpen V) (h : S ∩ F ⁻¹' {z} ⊆ V) :
    ∃ δ > 0, ball z δ ⊆ U ∧ S ∩ F ⁻¹' ball z δ ⊆ V := by
  obtain ⟨δ, hδ, hδU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  have hK : IsCompact ((S ∩ F ⁻¹' closedBall z δ) ∩ Vᶜ) :=
    (hF.isCompact _ hδU (isCompact_closedBall z δ)).inter_right hV.isClosed_compl
  have himg : IsClosed (F '' ((S ∩ F ⁻¹' closedBall z δ) ∩ Vᶜ)) :=
    (hK.image_of_continuousOn
      (hF.mdifferentiableOn.continuousOn.mono fun x hx => hx.1.1)).isClosed
  have hzn : z ∈ (F '' ((S ∩ F ⁻¹' closedBall z δ) ∩ Vᶜ))ᶜ :=
    fun ⟨x, hx, he⟩ => hx.2 (h ⟨hx.1.1, he⟩)
  obtain ⟨δ', hδ', hsub⟩ := Metric.isOpen_iff.1 himg.isOpen_compl z hzn
  refine ⟨min δ δ', lt_min hδ hδ', (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (min_le_left _ _))).trans hδU, fun x hx => ?_⟩
  by_contra hxV
  exact hsub (ball_subset_ball (min_le_right _ _) hx.2)
    ⟨x, ⟨⟨hx.1, ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hx.2)⟩, hxV⟩, rfl⟩

/-- Away from the critical points the function is open. -/
theorem isOpen_image (hF : IsFiniteCover F S U P d) {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S)
    (hVP : Disjoint V ↑P) : IsOpen (F '' V) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨N, hN, hinj⟩ := hF.exists_injOn x (hVS hx) (disjoint_left.1 hVP hx)
  obtain ⟨N', hN'N, hN'o, hxN'⟩ := mem_nhds_iff.1 hN
  exact ⟨F '' (V ∩ N'), image_mono inter_subset_left,
    RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn (hV.inter hN'o)
      (hF.mdifferentiableOn.mono (inter_subset_left.trans hVS))
      (hinj.mono (inter_subset_right.trans hN'N)), mem_image_of_mem F ⟨hx, hxN'⟩⟩

/-- Near a point where the function is a power of order `k` every other value is taken `k`
times. -/
theorem exists_preimages {x : X} {k : ℕ} (hk : k ≠ 0) {W : Set X}
    {ζ : X → ℂ} (hWo : IsOpen W) (hxW : x ∈ W) (hWS : W ⊆ S)
    (hζ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ζ W) (hinj : InjOn ζ W) (hζ0 : ζ x = 0)
    (hpow : ∀ y ∈ W, F y = F x + ζ y ^ k) {V : Set X} (hV : IsOpen V) (hxV : x ∈ V) :
    ∀ᶠ z in 𝓝 (F x), z ≠ F x →
      ∃ T : Finset X, T.card = k ∧ ∀ y ∈ T, y ∈ S ∩ V ∧ F y = z := by
  classical
  have himg : ζ '' (W ∩ V) ∈ 𝓝 (0 : ℂ) :=
    (RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn (hWo.inter hV)
      (hζ.mono inter_subset_left) (hinj.mono inter_subset_left)).mem_nhds
      ⟨x, ⟨hxW, hxV⟩, hζ0⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 himg
  filter_upwards [ball_mem_nhds (F x) (pow_pos hε k)] with z hz hne
  obtain ⟨R, hR, hRv⟩ := exists_roots hk (sub_ne_zero.2 hne)
  have hpre : ∀ w ∈ R, ∃ y, y ∈ W ∩ V ∧ ζ y = w := fun w hw => hεsub <| mem_ball_zero_iff.2 <|
    lt_of_pow_lt_pow_left₀ k hε.le (by rw [(hRv w hw).2, ← dist_eq_norm]; exact hz)
  have : Nonempty X := ⟨x⟩
  choose! y hy hyv using hpre
  refine ⟨R.image y, ?_, fun p hp => ?_⟩
  · rw [Finset.card_image_of_injOn fun w hw w' hw' he => ?_, hR]
    rw [← hyv w hw, ← hyv w' hw', he]
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    refine ⟨⟨hWS (hy w hw).1, (hy w hw).2⟩, ?_⟩
    rw [hpow _ (hy w hw).1, hyv w hw, (hRv w hw).1, add_sub_cancel]

/-- Near every point of the piece all nearby values are taken. -/
theorem image_mem_nhds (hF : IsFiniteCover F S U P d) {x : X} (hx : x ∈ S) {V : Set X}
    (hV : IsOpen V) (hxV : x ∈ V) : F '' (S ∩ V) ∈ 𝓝 (F x) := by
  obtain ⟨k, W, ζ, hk, hWo, hxW, hWS, hζ, hinj, hζ0, hpow⟩ :=
    exists_power hF.isOpen hF.mdifferentiableOn hx (hF.not_eventually_eq x hx)
  filter_upwards [exists_preimages hk hWo hxW hWS hζ hinj hζ0 hpow hV hxV] with z hz
  obtain rfl | hne := eq_or_ne z (F x)
  · exact mem_image_of_mem F ⟨hx, hxV⟩
  · obtain ⟨T, hT, hTy⟩ := hz hne
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
    exact ⟨y, (hTy y hy).1, (hTy y hy).2⟩

/-- A point is alone in its fibre near itself. -/
theorem exists_nhds_fibre (hF : IsFiniteCover F S U P d) {x : X} (hx : x ∈ S) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, F y = F x → y = x := by
  obtain ⟨k, W, ζ, hk, hWo, hxW, -, -, hinj, hζ0, hpow⟩ :=
    exists_power hF.isOpen hF.mdifferentiableOn hx (hF.not_eventually_eq x hx)
  refine ⟨W, hWo, hxW, fun y hy he => hinj hy hxW ?_⟩
  rw [hζ0]
  refine (pow_eq_zero_iff hk).1 ?_
  linear_combination he - hpow y hy

/-- The fibres are finite. -/
theorem finite_fibre (hF : IsFiniteCover F S U P d) {z : ℂ} (hz : z ∈ U) :
    (S ∩ F ⁻¹' {z}).Finite := by
  refine (hF.isCompact {z} (singleton_subset_iff.2 hz) isCompact_singleton).finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
  intro x hx
  obtain ⟨V, hVo, hxV, hV⟩ := hF.exists_nhds_fibre hx.1
  rw [inf_principal_eq_bot]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hxV), self_mem_nhdsWithin]
    with y hy hne hy'
  exact hne (hV y hy (hy'.2.trans hx.2.symm))

/-- Near a regular value the number of preimages is constant. -/
theorem eventually_ncard_eq (hF : IsFiniteCover F S U P d) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (hzP : z ∉ F '' (P : Set X)) :
    ∀ᶠ z' in 𝓝 z, (S ∩ F ⁻¹' {z'}).ncard = (S ∩ F ⁻¹' {z}).ncard := by
  have hfin := hF.finite_fibre hz
  obtain ⟨D, hD, hdisj⟩ := hfin.t2_separation
  have hN : ∀ x ∈ S ∩ F ⁻¹' {z}, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ D x ∧ InjOn F N := by
    intro x hx
    obtain ⟨N, hN, hinj⟩ := hF.exists_injOn x hx.1 fun hxP => hzP ⟨x, hxP, hx.2⟩
    obtain ⟨N', hN'N, hN'o, hxN'⟩ := mem_nhds_iff.1 hN
    exact ⟨N' ∩ D x, hN'o.inter (hD x).2, ⟨hxN', (hD x).1⟩, inter_subset_right,
      hinj.mono (inter_subset_left.trans hN'N)⟩
  choose! N hNo hxN hND hNinj using hN
  obtain ⟨δ, hδ, -, hδN⟩ := hF.exists_ball_subset hU hz
    (isOpen_biUnion hNo) fun x hx => mem_biUnion hx (hxN x hx)
  have himg : ∀ᶠ z' in 𝓝 z, ∀ x ∈ S ∩ F ⁻¹' {z}, z' ∈ F '' (S ∩ N x) :=
    (eventually_all_finite hfin).2 fun x hx =>
      (show F x = z from hx.2) ▸ hF.image_mem_nhds hx.1 (hNo x hx) (hxN x hx)
  filter_upwards [himg, ball_mem_nhds z hδ] with z' hz' hball
  choose! p hp using hz'
  refine (ncard_congr (fun x _ => p x) (fun x hx => ?_) ?_ ?_).symm
  · exact ⟨(hp x hx).1.1, (hp x hx).2⟩
  · intro x x' hx hx' he
    by_contra hne
    exact disjoint_left.1 (hdisj hx hx' hne) (hND x hx (hp x hx).1.2)
      (he ▸ hND x' hx' (hp x' hx').1.2)
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hδN ⟨hy.1, by rw [mem_preimage, hy.2]; exact hball⟩)
    exact ⟨x, hx, hNinj x hx (hp x hx).1.2 hyx ((hp x hx).2.trans hy.2.symm)⟩

/-- Over a convex open set every regular value has `d` preimages. -/
theorem ncard_fibre (hF : IsFiniteCover F S U P d) (hU : IsOpen U) (hUc : Convex ℝ U) {z : ℂ}
    (hz : z ∈ U) (hzP : z ∉ F '' (P : Set X)) : (S ∩ F ⁻¹' {z}).ncard = d := by
  obtain ⟨z₀, hz₀, hz₀P, h2⟩ := hF.exists_ncard
  have hfin : (F '' (P : Set X)).Finite := P.finite_toSet.image F
  have hcon := isPreconnected_sdiff_finite hUc hU hfin
  have hc : ContinuousOn (fun w => (S ∩ F ⁻¹' {w}).ncard) (U \ F '' (P : Set X)) := by
    intro w hw
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_congr (hF.eventually_ncard_eq hU hw.1 hw.2)).2 continuousAt_const
  exact (hcon.constant hc ⟨hz, hzP⟩ ⟨hz₀, hz₀P⟩).trans h2

omit [RiemannSurface X] in
/-- Near a value all values but it are regular. -/
theorem eventually_regular (hF : IsFiniteCover F S U P d) (hU : IsOpen U) {x : X} (hx : x ∈ S) :
    ∀ᶠ z in 𝓝[≠] F x, z ∈ U ∧ z ∉ F '' (P : Set X) := by
  have h : (F '' (P : Set X) \ {F x})ᶜ ∈ 𝓝 (F x) :=
    ((P.finite_toSet.image F).sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h,
    mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hF.mapsTo hx)), self_mem_nhdsWithin]
    with z hz hzU hzne
  exact ⟨hzU, fun hzP => hz ⟨hzP, hzne⟩⟩

/-- The fibre of a regular value is a pair. -/
theorem fibre_eq_pair (hF : IsFiniteCover F S U P 2) (hU : IsOpen U) (hUc : Convex ℝ U) {z : ℂ}
    (hz : z ∈ U) (hzP : z ∉ F '' (P : Set X)) :
    ∃ x y, x ≠ y ∧ S ∩ F ⁻¹' {z} = {x, y} :=
  ncard_eq_two.1 (hF.ncard_fibre hU hUc hz hzP)

/-- Points of one fibre with their orders are at most `d`. -/
theorem le_of_fibre (hF : IsFiniteCover F S U P d) (hU : IsOpen U) (hUc : Convex ℝ U)
    {x y : X} (hy : y ∈ S) (hxy : x ≠ y) (he : F y = F x) {k : ℕ} (hk : k ≠ 0) {W : Set X}
    {ζ : X → ℂ} (hWo : IsOpen W) (hxW : x ∈ W) (hWS : W ⊆ S)
    (hζ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ζ W) (hinj : InjOn ζ W) (hζ0 : ζ x = 0)
    (hpow : ∀ y ∈ W, F y = F x + ζ y ^ k) : k + 1 ≤ d := by
  classical
  obtain ⟨Vx, Vy, hVxo, hVyo, hxVx, hyVy, hd⟩ := t2_separation hxy
  have himg : ∀ᶠ z in 𝓝[≠] F x, z ∈ F '' (S ∩ Vy) :=
    mem_nhdsWithin_of_mem_nhds (he ▸ hF.image_mem_nhds hy hVyo hyVy)
  have hpre := (exists_preimages hk hWo hxW hWS hζ hinj hζ0 hpow hVxo hxVx).filter_mono
    (nhdsWithin_le_nhds (s := {F x}ᶜ))
  obtain ⟨z, ⟨⟨⟨hzU, hzP⟩, hq⟩, hp⟩, hzne⟩ := ((((hF.eventually_regular hU (hWS hxW)).and
    himg).and hpre).and eventually_mem_nhdsWithin).exists
  obtain ⟨T, hT, hTy⟩ := hp hzne
  obtain ⟨c, hc, hcz⟩ := hq
  have hsub : (↑(insert c T) : Set X) ⊆ S ∩ F ⁻¹' {z} := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact ⟨hc.1, hcz⟩
    · exact ⟨(hTy a ha).1.1, (hTy a ha).2⟩
  have h1 := ncard_le_ncard hsub (hF.finite_fibre hzU)
  rw [ncard_coe_finset, Finset.card_insert_of_notMem fun h =>
    disjoint_left.1 hd (hTy c h).1.2 hc.2, hT, hF.ncard_fibre hU hUc hzU hzP] at h1
  exact h1

/-- At a critical point of a cover of degree at most two the function is a square of a
coordinate, and the degree is two. -/
theorem exists_square (hF : IsFiniteCover F S U P d) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hd : d ≤ 2) {x : X} (hx : x ∈ P) :
    d = 2 ∧ ∃ (V : Set X) (ζ : X → ℂ), IsOpen V ∧ x ∈ V ∧ V ⊆ S ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ζ V ∧ InjOn ζ V ∧ ζ x = 0 ∧
      ∀ y ∈ V, F y = F x + ζ y ^ 2 := by
  obtain ⟨k, W, ζ, hk, hWo, hxW, hWS, hζ, hinj, hζ0, hpow⟩ := exists_power hF.isOpen
    hF.mdifferentiableOn (hF.subset hx) (hF.not_eventually_eq x (hF.subset hx))
  have hk1 : k ≠ 1 := by
    rintro rfl
    refine hF.not_injOn x hx W (hWo.mem_nhds hxW) fun y hy y' hy' h => hinj hy hy' ?_
    rw [hpow y hy, hpow y' hy', add_right_inj, pow_one, pow_one] at h
    exact h
  have hkd : k ≤ d := by
    obtain ⟨z, ⟨⟨hzU, hzP⟩, hp⟩, hzne⟩ := (((hF.eventually_regular hU (hF.subset hx)).and
      ((exists_preimages hk hWo hxW hWS hζ hinj hζ0 hpow isOpen_univ
        (mem_univ x)).filter_mono (nhdsWithin_le_nhds (s := {F x}ᶜ)))).and
      eventually_mem_nhdsWithin).exists
    obtain ⟨T, hT, hTy⟩ := hp hzne
    have h1 := ncard_le_ncard (show (↑T : Set X) ⊆ S ∩ F ⁻¹' {z} from
      fun a ha => ⟨(hTy a ha).1.1, (hTy a ha).2⟩) (hF.finite_fibre hzU)
    rwa [ncard_coe_finset, hT, hF.ncard_fibre hU hUc hzU hzP] at h1
  obtain rfl : k = 2 := by omega
  exact ⟨by omega, W, ζ, hWo, hxW, hWS, hζ, hinj, hζ0, hpow⟩

/-- A critical point is alone in its fibre. -/
theorem fibre_eq_singleton (hF : IsFiniteCover F S U P 2) (hU : IsOpen U) (hUc : Convex ℝ U)
    {x : X} (hx : x ∈ P) : S ∩ F ⁻¹' {F x} = {x} := by
  refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨hF.subset hx, rfl⟩)
  by_contra hne
  obtain ⟨-, W, ζ, hWo, hxW, hWS, hζ, hinj, hζ0, hpow⟩ := hF.exists_square hU hUc le_rfl hx
  have := hF.le_of_fibre hU hUc hy.1 (Ne.symm hne) hy.2 two_ne_zero hWo hxW hWS hζ hinj hζ0 hpow
  omega

/-- A cover of degree one has no critical points. -/
theorem eq_empty_of_degree_one (hF : IsFiniteCover F S U P 1) (hU : IsOpen U)
    (hUc : Convex ℝ U) : P = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hx =>
    absurd (hF.exists_square hU hUc one_le_two hx).1 (by norm_num)

/-- Two critical points have different values. -/
theorem injOn_critical (hF : IsFiniteCover F S U P 2) (hU : IsOpen U) (hUc : Convex ℝ U) :
    InjOn F (P : Set X) := fun x hx y hy h => by
  have : y ∈ S ∩ F ⁻¹' {F x} := ⟨hF.subset hy, h.symm⟩
  rw [hF.fibre_eq_singleton hU hUc hx] at this
  exact (mem_singleton_iff.1 this).symm

end IsFiniteCover

end StableMappingClass.Moduli.Necks
