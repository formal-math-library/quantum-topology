import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EdgeBand
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EdgeRim
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.LevelDisc
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Mathlib.Analysis.Complex.Isometry

/-!
# The disc of an edge and its rim

The level `H = 0` of a side in a 3-manifold is an annulus with collar `ι`, and its core
is null in the side. Then a smooth disc of the side with parallel discs has a rim to which a motion
of the plane supported in the annulus carries the core, taking the radial coordinate to the height
of the parallel discs.

## Main results

* `Canon.Smoothing.exists_collarChart`: the collar as a chart;
* `Canon.Smoothing.exists_rimmedDiscs`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]

/-- An injective local diffeomorphism of an open part of `ℂ × ℝ` is a chart. -/
theorem exists_collarChart [Nonempty N] {S : Set (ℂ × ℝ)} (hS : IsOpen S) {ι : ℂ × ℝ → N}
    (hinj : InjOn ι S) (hd : ∀ p ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι p) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, e.source = S ∧ ∀ p, e p = ι p := by
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv ι S)
    (fun p hp => (hd p hp).contMDiffAt.continuousAt.continuousWithinAt)
    (fun V hV => ?_) hS, rfl, fun _ => rfl⟩
  obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨p, hp⟩, hpV, rfl⟩
  obtain ⟨Φ, hpΦ, hΦ⟩ := hd p hp
  set ψ := Φ.toOpenPartialHomeomorph
  have hopen : IsOpen (ψ '' (ψ.source ∩ (S ∩ V'))) :=
    ψ.isOpen_image_of_subset_source (ψ.open_source.inter (hS.inter hV')) inter_subset_left
  refine mem_of_superset (hopen.mem_nhds ?_) ?_
  · exact ⟨p, ⟨hpΦ, hp, hpV⟩, (hΦ hpΦ).symm⟩
  · rintro _ ⟨q, ⟨hqΦ, hq, hqV⟩, rfl⟩
    exact ⟨⟨q, hq⟩, hqV, hΦ hqΦ⟩

/-- The differential of a function read in a collar. -/
private theorem fderiv_comp_collar {O : Set N} (hO : IsOpen O) {f : N → ℝ}
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f O) {ι : ℂ × ℝ → N} {p : ℂ × ℝ}
    (hι : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι p) (hp : ι p ∈ O) :
    DifferentiableAt ℝ (f ∘ ι) p ∧
      (∀ w, fderiv ℝ (f ∘ ι) p w =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ι p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ι p w)) ∧
      Surjective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ι p) := by
  have hfd := (hf.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)
  have hιd := hι.mdifferentiableAt (by simp)
  refine ⟨(hfd.comp p hιd).differentiableAt, fun w => ?_,
    (hι.mfderivToContinuousLinearEquiv (by simp)).surjective⟩
  rw [← mfderiv_eq_fderiv, mfderiv_comp p hfd hιd]
  rfl

/-- The parallel discs of a disc of the side on the annulus with collar `e`, and the motion
carrying the core to the rim so that the radial coordinate gives the parallel rims. -/
theorem exists_rimmedDiscs [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {a b : ℝ}
    (ha : 0 < a) (ha1 : a < 1)
    (hb : 1 < b) {W : Set N} (hW : IsOpen W) {H : N → ℝ}
    (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W) (e : OpenPartialHomeomorph (ℂ × ℝ) N)
    (hsrc : e.source = {z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1) 1)
    (hed : ∀ p ∈ e.source, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e p)
    (heW : e.target ⊆ W) (heH : ∀ p ∈ e.source, H (e p) = p.2)
    (hlevel : ∀ y ∈ W, H y = 0 → ∃ z : ℂ, ‖z‖ ∈ Ioo a b ∧ e (z, 0) = y)
    {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFW : MapsTo F (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ H y})
    (hFe : ∀ z ∈ sphere (0 : ℂ) 1, F z = e (z, 0)) :
    ∃ (T : ℝ → ℂ ≃ₜ ℂ) (K : Set ℂ) (c δ : ℝ) (d : ℂ × ℝ → N), c ≠ 0 ∧ 0 < δ ∧ δ < 1 ∧
      Continuous (fun p : ℝ × ℂ => T p.1 p.2) ∧
      Continuous (fun p : ℝ × ℂ => (T p.1).symm p.2) ∧
      IsCompact K ∧ (∀ z ∈ K, ‖z‖ ∈ Ioo a b) ∧ (∀ τ, ∀ z ∉ K, T τ z = z) ∧ (∀ z, T 0 z = z) ∧
      ContinuousOn d (closedBall 0 1 ×ˢ Icc (-(|c| * δ)) (|c| * δ)) ∧
      InjOn d (closedBall 0 1 ×ˢ Icc (-(|c| * δ)) (|c| * δ)) ∧
      (∀ q ∈ closedBall 0 1 ×ˢ Icc (-(|c| * δ)) (|c| * δ),
        d q ∈ W ∧ 0 ≤ H (d q) ∧ (H (d q) = 0 ↔ ‖q.1‖ = 1)) ∧
      ∀ θ : ℂ, ‖θ‖ = 1 → ∀ s : ℝ, |s| ≤ δ → ‖T 1 ((1 + s) • θ)‖ ∈ Ioo a b ∧
        ∃ p : ℂ, ‖p‖ = 1 ∧ d (p, c * s) = e (T 1 ((1 + s) • θ), 0) := by
  classical
  set L := Complex.orthonormalBasisOneI.repr
  set A : Set ℂ := {z : ℂ | ‖z‖ ∈ Ioo a b}
  have hA : IsOpen A := isOpen_Ioo.preimage continuous_norm
  have hmem : ∀ z ∈ A, (z, (0 : ℝ)) ∈ e.source := fun z hz => hsrc.symm ▸ ⟨hz, by norm_num⟩
  -- the level is regular, with a map to the circle
  have hcomp := fun p (hp : p ∈ e.source) =>
    fderiv_comp_collar hW hH (hed p hp) (heW (e.map_source hp))
  have hsnd : ∀ p ∈ e.source, fderiv ℝ (H ∘ e) p = ContinuousLinearMap.snd ℝ ℂ ℝ := fun p hp => by
    have h1 : (H ∘ e) =ᶠ[𝓝 p] Prod.snd :=
      eventually_of_mem (e.open_source.mem_nhds hp) fun q hq => heH q hq
    rw [h1.fderiv_eq, fderiv_snd]
  have hreg : ∀ x ∈ W, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0 := fun x hx h0 h => by
    obtain ⟨z, hz, rfl⟩ := hlevel x hx h0
    have h1 := (hcomp _ (hmem z hz)).2.1 (0, 1)
    rw [hsnd _ (hmem z hz), h] at h1
    exact one_ne_zero (α := ℝ) h1
  have hback : ∀ x : {x // x ∈ W ∧ H x = 0}, (x : N) ∈ e.target ∧
      (e.symm x).1 ∈ A ∧ e ((e.symm x).1, 0) = x := fun x => by
    obtain ⟨z, hz, hzx⟩ := hlevel x x.2.1 x.2.2
    rw [← hzx, e.left_inv (hmem z hz)]
    exact ⟨e.map_source (hmem z hz), hz, rfl⟩
  let π : C({x // x ∈ W ∧ H x = 0}, ℂ) := ⟨fun x => (e.symm x).1,
    continuous_fst.comp (e.continuousOn_symm.comp_continuous continuous_subtype_val
      fun x => (hback x).1)⟩
  have hπ0 : ∀ x, π x ≠ 0 := fun x h => by
    have h1 : ‖π x‖ ∈ Ioo a b := (hback x).2.1
    rw [h, norm_zero] at h1
    exact absurd h1.1 (not_lt.2 ha.le)
  have hL : ∀ u : sphere (0 : E2) 1, ‖L.symm (u : E2)‖ = 1 := fun u => by
    rw [LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 u.2
  have hLA : ∀ u : sphere (0 : E2) 1, L.symm (u : E2) ∈ A := fun u => by
    show _ ∈ Ioo a b
    rw [hL]
    exact ⟨ha1, hb⟩
  let γ : C(sphere (0 : E2) 1, {x // x ∈ W ∧ H x = 0}) :=
    ⟨fun u => ⟨e (L.symm (u : E2), 0), heW (e.map_source (hmem _ (hLA u))), heH _ (hmem _ (hLA u))⟩,
      (e.continuousOn.comp_continuous
        ((L.symm.continuous.comp continuous_subtype_val).prodMk continuous_const)
          fun u => hmem _ (hLA u)).subtype_mk _⟩
  have hnull : ¬ γ.Nullhomotopic := fun hn => by
    let q : C({x // x ∈ W ∧ H x = 0}, sphere (0 : E2) 1) :=
      ⟨fun x => ⟨L ((‖π x‖⁻¹ : ℝ) • π x), mem_sphere_zero_iff_norm.2 (by
        rw [LinearIsometryEquiv.norm_map]; exact norm_smul_inv_norm (hπ0 x))⟩,
        (L.continuous.comp ((π.continuous.norm.inv₀ fun x => norm_ne_zero_iff.2 (hπ0 x)).smul
          π.continuous)).subtype_mk _⟩
    refine not_nullhomotopic_id_sphere (E := E2) ?_
    convert hn.comp_right q using 1
    ext u : 2
    show (u : E2) = L ((‖(e.symm (e (L.symm (u : E2), 0))).1‖⁻¹ : ℝ) •
      (e.symm (e (L.symm (u : E2), 0))).1)
    rw [e.left_inv (hmem _ (hLA u)), hL, inv_one, one_smul, L.apply_symm_apply]
  have hF' : MapsTo (fun v : E2 => F (L.symm v)) (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ H y} :=
    fun v hv => hFW (by rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map,
      ← mem_closedBall_zero_iff])
  obtain ⟨O, G, φ, δ₀, hO, hOW, hG, hφ, hφi, hrange, hrim, hdG, hind, hδ, hnull₀⟩ :=
    exists_smooth_levelDisc hW hH hreg
      (hF.comp L.symm.continuous.continuousOn fun v hv => by
        rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff])
      hF' γ (fun u => (hFe _ (mem_sphere_zero_iff_norm.2 (hL u))).symm) hnull
  obtain ⟨ε, d, X, hε, hX, hDX, hdc, hdi, hdp, hdX⟩ :=
    exists_parallelDiscs hH hO hOW hG hreg hφ hφi hrange hrim hdG hind
  -- the rim in the plane
  have : ConnectedSpace (sphere (0 : E2) 1) := isConnected_iff_connectedSpace.1
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) _ zero_le_one)
  set κ : Set ℂ := range (π.comp δ₀)
  set U : Set ℂ := {z | z ∈ A ∧ e (z, 0) ∈ O ∧ e (z, 0) ∈ X}
  have hcont : ContinuousOn (fun z => e (z, 0)) A :=
    e.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmem
  have hU : IsOpen U := hcont.isOpen_inter_preimage hA (hO.inter hX)
  set g : ℂ → ℝ := fun z => G (e (z, 0))
  have hg : ContDiffOn ℝ ∞ g U := fun z hz => by
    have hGe : ContDiffAt ℝ ∞ (G ∘ e) (z, (0 : ℝ)) :=
      ((hG.contMDiffAt (hO.mem_nhds hz.2.1)).comp _
        (hed _ (hmem z hz.1)).contMDiffAt).contDiffAt
    exact (hGe.comp z (contDiff_id.prodMk contDiff_const).contDiffAt).contDiffWithinAt
  have hκU : κ ⊆ U := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨-, h2, h3⟩ := hback (δ₀ u)
    have h4 : (δ₀ u : N) ∈ range φ := hδ u ▸ mem_range_self _
    exact ⟨h2, show e ((e.symm (δ₀ u)).1, 0) ∈ O from h3.symm ▸ (hrange.le h4).1,
      show e ((e.symm (δ₀ u)).1, 0) ∈ X from h3.symm ▸ hDX h4⟩
  have hmemκ : ∀ z ∈ U, z ∈ κ ↔ g z = 0 := fun z hz => by
    refine ⟨?_, fun h0 => ?_⟩
    · rintro ⟨u, rfl⟩
      show G (e ((e.symm (δ₀ u)).1, 0)) = 0
      rw [(hback (δ₀ u)).2.2]
      exact (hrange.le (hδ u ▸ mem_range_self _ : (δ₀ u : N) ∈ range φ)).2.1
    · have hH0 : H (e (z, 0)) = 0 := heH _ (hmem z hz.1)
      obtain ⟨p, hp⟩ := hrange.ge ⟨hz.2.1, h0, hH0.ge⟩
      have hp1 : ‖(p : E2)‖ = 1 := (hrim p).1 (hp ▸ hH0)
      refine ⟨⟨p, mem_sphere_zero_iff_norm.2 hp1⟩, ?_⟩
      show (e.symm (δ₀ _ : N)).1 = z
      rw [hδ, show φ ⟨(p : E2), _⟩ = φ p from rfl, hp, e.left_inv (hmem z hz.1)]
  have hregκ : ∀ z ∈ κ, fderiv ℝ g z ≠ 0 := fun z hz h0 => by
    have hzU := hκU hz
    have hy0 : H (e (z, 0)) = 0 := heH _ (hmem z hzU.1)
    obtain ⟨v, hvH, hvG⟩ := hind _ (hrange.ge ⟨hzU.2.1, (hmemκ z hzU).1 hz, hy0.ge⟩) hy0
    obtain ⟨hd1, hd2, hsurj⟩ := fderiv_comp_collar hO hG (hed _ (hmem z hzU.1)) hzU.2.1
    obtain ⟨⟨w, r⟩, rfl⟩ := hsurj v
    rw [← (hcomp _ (hmem z hzU.1)).2.1, hsnd _ (hmem z hzU.1)] at hvH
    obtain rfl : r = 0 := hvH
    rw [← hd2] at hvG
    apply hvG
    have h1 : HasFDerivAt g ((fderiv ℝ (G ∘ e) (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) z :=
      HasFDerivAt.comp (g := G ∘ e) (f := fun w : ℂ => (w, (0 : ℝ))) z hd1.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0 : ℝ))
    exact (DFunLike.congr_fun (h1.fderiv.symm.trans h0) w :)
  have hess : ∀ f : ℂ → ℂ, ContinuousOn f (closedBall 0 1) → (∀ z ∈ closedBall 0 1, f z ≠ 0) →
      InjOn f (sphere 0 1) → f '' sphere 0 1 ≠ κ := fun f hf hf0 hfi himg => by
    -- squeeze the filling into the annulus, fixing the rim
    obtain ⟨m, M, hm, hM, hκm⟩ : ∃ m M, a < m ∧ M < b ∧ ∀ z ∈ κ, ‖z‖ ∈ Icc m M := by
      have hκ : IsCompact κ := isCompact_range (π.comp δ₀).continuous
      obtain ⟨zm, hzm, hm⟩ := hκ.exists_isMinOn (range_nonempty _) continuous_norm.continuousOn
      obtain ⟨zM, hzM, hM⟩ := hκ.exists_isMaxOn (range_nonempty _) continuous_norm.continuousOn
      exact ⟨‖zm‖, ‖zM‖, (hκU hzm).1.1, (hκU hzM).1.2, fun z hz => ⟨hm hz, hM hz⟩⟩
    obtain ⟨z₀, hz₀⟩ := range_nonempty (π.comp δ₀)
    have hmM : m ≤ M := (hκm z₀ hz₀).1.trans (hκm z₀ hz₀).2
    let ρ : ℂ → ℂ := fun z => (max m (min M ‖z‖) / ‖z‖) • z
    have hρA : ∀ z ∈ closedBall (0 : ℂ) 1, ρ (f z) ∈ A := fun z hz => by
      show ‖_‖ ∈ Ioo a b
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg
        (le_max_of_le_left (by linarith)) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hf0 z hz))]
      exact ⟨hm.trans_le (le_max_left _ _), max_lt (by linarith) ((min_le_left _ _).trans_lt hM)⟩
    have hρc : ContinuousOn (fun z => ρ (f z)) (closedBall 0 1) :=
      fun z hz => ((continuousWithinAt_const.max (continuousWithinAt_const.min (hf z hz).norm)).div
        (hf z hz).norm (norm_ne_zero_iff.2 (hf0 z hz))).smul (hf z hz)
    let B : C(closedBall (0 : ℂ) 1, {x // x ∈ W ∧ H x = 0}) :=
      ⟨fun z => ⟨e (ρ (f z), 0), heW (e.map_source (hmem _ (hρA _ z.2))),
        heH _ (hmem _ (hρA _ z.2))⟩,
        (e.continuousOn.comp_continuous ((hρc.domRestrict).prodMk continuous_const)
          fun z => hmem _ (hρA _ z.2)).subtype_mk _⟩
    have hSc := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : ℂ) 1)
    have hemb : IsEmbedding (fun z : sphere (0 : ℂ) 1 => f z) :=
      ((hf.mono sphere_subset_closedBall).domRestrict.isClosedEmbedding
        (injOn_iff_injective.1 hfi)).isEmbedding
    choose σ hσ using fun u => (himg.symm ▸ mem_range_self u : (π.comp δ₀) u ∈ f '' sphere 0 1)
    let σ' : C(sphere (0 : E2) 1, closedBall (0 : ℂ) 1) :=
      (⟨fun z : sphere (0 : ℂ) 1 => ⟨z, sphere_subset_closedBall z.2⟩, by fun_prop⟩ : C(_, _)).comp
        ⟨fun u => ⟨σ u, (hσ u).1⟩, hemb.continuous_iff.2
          ((π.comp δ₀).continuous.congr fun u => ((hσ u).2).symm)⟩
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
    refine hnull₀ ?_
    convert ((id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_right B).comp_left σ' using 1
    ext u : 2
    show (δ₀ u : N) = e (ρ (f (σ u)), 0)
    have hk : ‖π (δ₀ u)‖ ∈ Icc m M := hκm _ (mem_range_self u)
    rw [(hσ u).2]
    show _ = e ((max m (min M ‖π (δ₀ u)‖) / ‖π (δ₀ u)‖) • π (δ₀ u), 0)
    rw [show max m (min M ‖π (δ₀ u)‖) = ‖π (δ₀ u)‖ from by
        rw [min_eq_right hk.2]; exact max_eq_right hk.1,
      div_self (norm_ne_zero_iff.2 (hπ0 _)), one_smul]
    exact (hback (δ₀ u)).2.2.symm
  obtain ⟨T, K, c, δ, hc, hδ0, hδ1, hT, hTi, hK, hKA, hTK, hT0, hT1⟩ :=
    exists_rim_motion ha ha1 hb hU
    hg (isCompact_range (π.comp δ₀).continuous)
    (isConnected_range (π.comp δ₀).continuous)
    (fun z hz => (hκU hz).1) hκU hmemκ hregκ hess
  set δ' := min δ (ε / |c|)
  have hδ' : 0 < δ' := lt_min hδ0 (div_pos hε (abs_pos.2 hc))
  have hcδ : |c| * δ' ≤ ε := by
    calc |c| * δ' ≤ |c| * (ε / |c|) := mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
      _ = ε := mul_div_cancel₀ _ (abs_ne_zero.2 hc)
  have hsub : closedBall (0 : ℂ) 1 ×ˢ Icc (-(|c| * δ')) (|c| * δ') ⊆
      (fun q => (L q.1, q.2)) ⁻¹' (closedBall (0 : E2) 1 ×ˢ Icc (-ε) ε) := fun q hq =>
    ⟨by simpa using hq.1, by linarith [hq.2.1], hq.2.2.trans hcδ⟩
  refine ⟨T, K, c, δ', fun q => d (L q.1, q.2), hc, hδ', (min_le_left _ _).trans_lt hδ1, hT, hTi,
    hK,
    hKA, hTK, hT0, hdc.comp (by fun_prop) hsub, fun q hq q' hq' h => ?_, fun q hq => ?_,
    fun θ hθ s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (hdi (hsub hq) (hsub hq') h)
    exact Prod.ext (L.injective h1) h2
  · obtain ⟨h1, h2, h3, -⟩ := hdp _ (hsub hq)
    exact ⟨hOW h1, h2, by simpa using h3⟩
  · obtain ⟨hTU, hgT⟩ := hT1 θ hθ s (hs.trans (min_le_left _ _))
    obtain ⟨p, hp, hdp'⟩ := hdX _ hTU.2.2 (heH _ (hmem _ hTU.1)) (by
      rw [show G (e (T 1 ((1 + s) • θ), 0)) = c * s from hgT, abs_mul]
      exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans hcδ)
    refine ⟨hTU.1, L.symm p, by simpa using hp, ?_⟩
    rw [show G (e (T 1 ((1 + s) • θ), 0)) = c * s from hgT] at hdp'
    show d (L (L.symm p), c * s) = _
    rw [L.apply_symm_apply, hdp']

end Canon.Smoothing

end
