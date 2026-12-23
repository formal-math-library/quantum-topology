/-
Along a parallel of a sphere core meeting the frontier in fibres the bad points are even in number.
-/
import Canon.Bridge.Proofs.SimplyConnectedFour.PuncturedPlane
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Chart
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.SpinNear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The punctures of a sphere tube

Let a sphere tube meet the complement of a simply connected spin set `S` in finitely many fibres.
The difference of the classes of `S` and of the tube is one exactly on the circles round those
fibres at which `S` does not extend as a spin set.  The circles round all fibres have sum zero, as
they bound in the sphere, so there is an even number of them.

## Main results

* `SimplyConnectedFour.even_ncard_not_isSpinNear`: the parity.
* `SimplyConnectedFour.eq_zero_of_circle_sum`: a sum over the punctures of a sphere vanishes.
-/

open Set Function Filter Topology Metric Module Canon HandleCalculus.Wall
open scoped Manifold ContDiff Real

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {Z : ClosedFour} {S : Set Z.carrier} {T : SphereModel → Z.carrier}

/-- The tangent spaces have dimension four. -/
private theorem hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin

/-- The value of the sign character on a closed curve, read as a transport. -/
theorem transport_signHom {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] (y₀ : Y)
    (δ : singularHomology 1 Y →+ ZMod 2) (γ : C(Circle, Y)) (c : C(ℝ, Y))
    (hc : ∀ t, c t = γ (Circle.exp (2 * π * t))) :
    Skein.transport (signHom y₀ δ) c 0 1 =
      (signEquiv.symm (δ (closedCurveClass γ))).toMul := by
  let s : Path (0 : ℝ) 1 := ⟨⟨fun u => (u : ℝ), continuous_subtype_val⟩, rfl, rfl⟩
  rw [Skein.transport_eq c s, Skein.pathValue_congr _ (s.map c.continuous)
    (FundamentalGroup.circleLoop γ) fun t => hc t]
  let g : FundamentalGroup Y y₀ := Skein.basedLoop (x₀ := y₀) (.mk (FundamentalGroup.circleLoop γ))
  have hrep : FundamentalGroup.RepresentsLoop g γ := by
    refine ⟨PathConnectedSpace.somePath y₀ (γ 1), ?_⟩
    apply (FundamentalGroup.fundamentalGroupMulEquivOfPath _).eq_symm_apply.1
    show g = _
    simp only [g, Skein.basedLoop, FundamentalGroup.fundamentalGroupMulEquivOfPath,
      FundamentalGroup.fromPath, FundamentalGroup.fromArrow]
    exact Path.Homotopic.Quotient.trans_assoc _ _ _
  rw [Skein.pathValue, Int.units_inv_eq_self, Canon.signHom_apply, closedCurveClass_eq_loopClassHom hrep]

/-- A class modulo two sums to zero over the circles round all punctures of a plane when the map
of the plane extends over infinity. -/
theorem eq_zero_of_circle_sum {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
    (δ : singularHomology 1 Y →+ ZMod 2) {P : Finset ℂ} {f : C(↥(↑P : Set ℂ)ᶜ, Y)} (g : C(ℂ, Y))
    {R : ℝ} (hR : 0 < R) (hg : ∀ z : ↥(↑P : Set ℂ)ᶜ, R ≤ ‖(z : ℂ)‖ → f z = g (z : ℂ)⁻¹)
    (hP : ∀ p ∈ P, ‖p‖ < R) (r : ℂ → ℝ) (hr : ∀ p ∈ P, 0 < r p)
    (hdisj : ∀ p ∈ P, ∀ z ∈ closedBall p (2 * r p), z ≠ p → z ∉ P)
    (c : ℂ → C(ℝ, ↥(↑P : Set ℂ)ᶜ))
    (hc : ∀ p ∈ P, ∀ t, (c p t : ℂ) = circleCurve p (√2 * r p) t) (γ : ℂ → C(Circle, Y))
    (hγ : ∀ p ∈ P, ∀ t, f (c p t) = γ p (Circle.exp (2 * π * t))) :
    ∑ p ∈ P, δ (closedCurveClass (γ p)) = 0 := by
  have h := prod_circle_eq_one (ρ := signHom (γ 0 1) δ) g hR hg hP r hr hdisj c hc
  have hsum : ∏ p ∈ P, Skein.transport (signHom (γ 0 1) δ) (f.comp (c p)) 0 1 =
      (signEquiv.symm (∑ p ∈ P, δ (closedCurveClass (γ p)))).toMul := by
    rw [map_sum, toMul_sum]
    exact Finset.prod_congr rfl fun p hp => transport_signHom _ δ _ _ (hγ p hp)
  rw [hsum, toMul_eq_one, AddEquiv.map_eq_zero_iff] at h
  exact h

/-! ### The plane inside a disc of the parallel -/

/-- The plane pair, its first factor squeezed into a disc round a point. -/
theorem isLocalDiffeomorph_comp_univBall {e : ℂ × ℂ → Z.carrier}
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞
      fun z : ℂ × ℂ => e (OpenPartialHomeomorph.univBall c R z.1, z.2) := by
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { toPartialEquiv := (OpenPartialHomeomorph.univBall c R).toPartialEquiv
      open_source := (OpenPartialHomeomorph.univBall c R).open_source
      open_target := (OpenPartialHomeomorph.univBall c R).open_target
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      contMDiffOn_invFun := (OpenPartialHomeomorph.contDiffOn_univBall_symm.mono
        (OpenPartialHomeomorph.univBall_target c hR).subset).contMDiffOn }
  intro z
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (OpenPartialHomeomorph.univBall (E := ℂ) c R) z.1 :=
    ⟨Φ, (OpenPartialHomeomorph.univBall_source c R).symm ▸ mem_univ _, eqOn_refl _ _⟩
  have hez : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) ∞ e
      (Prod.map (OpenPartialHomeomorph.univBall (E := ℂ) c R) id z) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact he _
  have h2 := IsLocalDiffeomorphAt.comp _ _
    (h1.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph z.2)) hez
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
  exact h2

/-- The squeeze turns circles into circles. -/
theorem univBall_mul_circle (c : ℂ) {r : ℝ} (hr : 0 < r) {a : ℂ} (ha : ‖a‖ = 1) (θ : Circle) :
    OpenPartialHomeomorph.univBall c (2 * r) (a * θ) = c + (√2 * r : ℝ) * (a * θ) := by
  have h2 : (0 : ℝ) < 2 * r := by positivity
  rw [OpenPartialHomeomorph.univBall, dif_pos h2]
  show (2 * r) • ((√(1 + ‖a * θ‖ ^ 2))⁻¹ • (a * θ)) + c = _
  rw [norm_mul, ha, Circle.norm_coe, smul_smul, add_comm c, Complex.real_smul]
  congr 2
  have h : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [show (1 : ℝ) + (1 * 1) ^ 2 = 2 by norm_num]
  congr 1
  rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.2 two_pos).ne']
  linear_combination -r * h

/-! ### The parity -/

/-- A finite set of the sphere leaves a path connected set. -/
theorem isPathConnected_compl_finset (P : Finset S2) : IsPathConnected (↑P : Set S2)ᶜ := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp only [Finset.coe_empty, compl_empty]
    have : PathConnectedSpace S2 := isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
    exact isPathConnected_univ
  · have hset : (↑P : Set S2)ᶜ =
        planeChart (-p) '' (↑((P.erase p).image (planeCoord (-p))) : Set ℂ)ᶜ := by
      have hne : ∀ {x : S2}, x ≠ p → planeChart (-p) (planeCoord (-p) x) = x := fun hx =>
        planeChart_planeCoord (by rwa [neg_neg])
      ext x
      constructor
      · intro hx
        have hxp : x ≠ p := fun h => hx (h ▸ hp)
        refine ⟨planeCoord (-p) x, fun h => ?_, hne hxp⟩
        obtain ⟨q, hq, hqx⟩ := Finset.mem_image.1 h
        obtain ⟨hqp, hqP⟩ := Finset.mem_erase.1 hq
        exact hx (by rw [← hne hxp, ← hqx, hne hqp]; exact hqP)
      · rintro ⟨z, hz, rfl⟩ hx
        exact hz (Finset.mem_image.2 ⟨_, Finset.mem_erase.2
          ⟨by simpa using planeChart_ne (-p) z, hx⟩, planeCoord_planeChart _ _⟩)
    rw [hset]
    exact ((Finset.countable_toSet _).isPathConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).image
      (isLocalDiffeomorph_planeChart _).contMDiff.continuous

/-- The sphere at the antipode of the centre of stereographic coordinates: a map of the plane
into the sphere off finitely many points which is the inverted coordinate near the origin. -/
theorem exists_infinity_map (o : S2) {P : Finset S2} (hoP : -o ∉ P) {R : ℝ} (hR : 0 < R)
    (hPR : ∀ z, planeChart o z ∈ P → ‖z‖ < R) :
    ∃ x : C(ℂ, S2), (∀ w, x w ∉ P) ∧ ∀ z : ℂ, R ≤ ‖z‖ → x z⁻¹ = planeChart o z := by
  let x : ℂ → S2 := fun w => if w = 0 then -o else planeChart o w⁻¹
  have hx : Continuous x := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w = 0
    · subst hw
      rw [ContinuousAt, show x 0 = -o from if_pos rfl]
      intro V hV
      obtain ⟨U, hUV, hU, hoU⟩ := _root_.mem_nhds_iff.1 hV
      have hK : IsCompact (planeCoord o '' Uᶜ) := hU.isClosed_compl.isCompact.image_of_continuousOn
        fun y hy => (contMDiffAt_planeCoord fun h => hy (by rw [h]; exact hoU)).continuousAt.continuousWithinAt
      obtain ⟨M, hM, hKM⟩ := hK.isBounded.exists_pos_norm_le
      refine mem_map.2 (Filter.mem_of_superset (ball_mem_nhds _ (inv_pos.2 hM)) fun w hw => hUV ?_)
      show x w ∈ U
      by_cases h0 : w = 0
      · rwa [h0, show x 0 = -o from if_pos rfl]
      · rw [show x w = planeChart o w⁻¹ from if_neg h0]
        by_contra hn
        have h1 := hKM _ ⟨_, hn, planeCoord_planeChart o w⁻¹⟩
        rw [norm_inv] at h1
        rw [mem_ball_zero_iff] at hw
        exact absurd ((inv_le_comm₀ (norm_pos_iff.2 h0) hM).1 h1) (not_le.2 hw)
    · refine ContinuousAt.congr (f := fun w => planeChart o w⁻¹)
        ((isLocalDiffeomorph_planeChart o).contMDiff.continuous.continuousAt.comp
          (continuousAt_inv₀ hw)) ?_
      filter_upwards [isOpen_ne.mem_nhds hw] with v hv
      exact (if_neg hv).symm
  let clamp : ℂ → ℂ := fun w => (max 1 (R * ‖w‖))⁻¹ • w
  have hclamp : Continuous clamp := Continuous.smul
    (Continuous.inv₀ (continuous_const.max (continuous_const.mul continuous_norm)) fun w => (lt_max_of_lt_left one_pos).ne') continuous_id
  have hxP : ∀ w, x (clamp w) ∉ P := fun w => by
    by_cases h0 : clamp w = 0
    · rwa [h0, show x 0 = -o from if_pos rfl]
    · rw [show x (clamp w) = planeChart o (clamp w)⁻¹ from if_neg h0, ]
      refine fun h => absurd (hPR _ h) (not_lt.2 ?_)
      have hw : w ≠ 0 := fun hw => h0 (by simp [clamp, hw])
      have hm : 0 < max 1 (R * ‖w‖) := lt_max_of_lt_left one_pos
      rw [norm_inv, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hm, mul_inv, inv_inv,
        ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.2 hw)]
      exact le_max_right _ _
  refine ⟨⟨fun w => x (clamp w), hx.comp hclamp⟩, hxP, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans_le hz)
  have hcl : clamp z⁻¹ = z⁻¹ := by
    simp only [clamp, norm_inv]
    rw [max_eq_left (by rw [mul_inv_le_iff₀ (norm_pos_iff.2 hz0), one_mul]; exact hz), inv_one,
      one_smul]
  show x (clamp z⁻¹) = _
  rw [hcl]
  simp only [x, inv_eq_zero, hz0, if_false, inv_inv]

/-- The difference of the classes is one on a circle round the plane at a point near which the set
does not stay spin. -/
theorem apply_planeCircle_eq_one {e : ℂ × ℂ → Z.carrier}
    {u : singularHomology 1 ↥(framesOn Z.orientation S) →+ ZMod 2}
    {v : singularHomology 1 ↥(framesOn Z.orientation (range e)) →+ ZMod 2}
    {δ : singularHomology 1 ↥(S ∩ range e) →+ ZMod 2} (hS : IsOpen S) [SimplyConnectedSpace ↥S]
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e) (hei : Injective e)
    (hmem : ∀ z, e z ∈ S ↔ z.1 ≠ 0) (hu : IsTurnOdd u) (hv : IsTurnOdd v)
    (hrel : ∀ γ : C(Circle, ↥(framesOn Z.orientation (S ∩ range e))),
      v (closedCurveClass ((ContinuousMap.inclusion (preimage_mono inter_subset_right)).comp γ)) =
        u (closedCurveClass ((ContinuousMap.inclusion (preimage_mono inter_subset_left)).comp γ)) +
          δ (closedCurveClass ((footOn Z.orientation (S ∩ range e)).comp γ)))
    {a : ℂ} (ha : a ≠ 0) {w : ℂ} (h : ¬ IsSpinNear Z S (e (0, w))) :
    δ (closedCurveClass (planeCircle he hmem ha w)) = 1 := by
  refine (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left fun h0 => h ?_
  have hz := eq_zero_of_apply_planeCircle he hei hmem ha h0
  obtain ⟨hpc, ⟨q₀⟩, -⟩ := exists_sub_overlap he hmem hu hv
  obtain ⟨w', hw, -, -⟩ := exists_isTurnOdd_union hE hS he.isOpen_range q₀ hu hv fun γ => by
    rw [hrel γ, hz, AddMonoidHom.zero_apply, add_zero]
  exact ⟨_, he.isOpen_range, mem_range_self _, w', hw⟩

/-- **Parity.**  A sphere tube whose fibres over finitely many points are all it has outside a
simply connected open spin set meets, on its core, an even number of points near which the set
does not stay spin. -/
theorem even_ncard_not_isSpinNear (hT : IsSphereTube Z T) (hS : IsOpen S)
    [SimplyConnectedSpace ↥S] (hsp : IsSpinOn Z.orientation S) (P : Finset S2)
    (hP : ∀ q, T q ∈ S ↔ q.1 ∉ P) :
    Even {p : S2 | p ∈ P ∧ ¬ IsSpinNear Z S (T (p, 0))}.ncard := by
  classical
  obtain ⟨u, hu⟩ := hsp
  obtain ⟨v, hv⟩ := isSpinOn_range_sphereTube hT
  obtain ⟨x₁, hx₁⟩ := (Set.Infinite.exists_notMem_finset (s := (univ : Set S2))
    (by
      have h := (injective_planeChart (⟨EuclideanSpace.single 2 1, by simp⟩ : S2))
      exact (Set.infinite_range_of_injective h).mono (subset_univ _)) P)
  obtain ⟨-, hx₁P⟩ := hx₁
  set o : S2 := -x₁ with hodef
  have hoP : -o ∉ P := by rwa [hodef, neg_neg]
  have hTc : Continuous T := hT.isLocalDiffeomorph.contMDiff.continuous
  -- the overlap
  set Y : Set Z.carrier := S ∩ range T
  have hYset : Y = T '' ((↑P : Set S2)ᶜ ×ˢ univ) := by
    ext y
    constructor
    · rintro ⟨hy, q, rfl⟩
      exact ⟨q, ⟨(hP q).1 hy, trivial⟩, rfl⟩
    · rintro ⟨q, ⟨hq, -⟩, rfl⟩
      exact ⟨(hP q).2 hq, mem_range_self q⟩
  have : PathConnectedSpace ↥Y := isPathConnected_iff_pathConnectedSpace.1
    (hYset ▸ ((isPathConnected_compl_finset P).prod isPathConnected_univ).image hTc)
  obtain ⟨p₀⟩ := nonempty_framesOn (Z := Z) (show T (-o, 0) ∈ Y from
    ⟨(hP _).2 hoP, mem_range_self _⟩)
  obtain ⟨δ, hδ⟩ := (hu.restrictHom inter_subset_left).exists_sub hE p₀
    (hv.restrictHom inter_subset_right)
  -- the punctured plane
  have hpc : ∀ p ∈ P, planeChart o (planeCoord o p) = p := fun p hp =>
    planeChart_planeCoord fun h => hoP (h ▸ hp)
  set P' : Finset ℂ := P.image (planeCoord o) with hP'
  have hmemP' : ∀ z, z ∈ P' ↔ planeChart o z ∈ P := fun z => by
    rw [hP', Finset.mem_image]
    exact ⟨fun ⟨p, hp, hz⟩ => by rw [← hz, hpc p hp]; exact hp,
      fun h => ⟨_, h, planeCoord_planeChart o z⟩⟩
  set e := chartTube T o
  have he := hT.isLocalDiffeomorph_chartTube o
  have hei := hT.injective_chartTube o
  have hemem : ∀ z, e z ∈ S ↔ z.1 ∉ P' := fun z => by
    rw [hmemP']
    exact hP _
  have hrT : range e ⊆ range T := range_subset_iff.2 fun z => mem_range_self _
  have hrad : ∀ p : ℂ, ∃ r, 0 < r ∧ ∀ z ∈ closedBall p (2 * r), z ≠ p → z ∉ P' := fun p => by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 ((P'.erase p).finite_toSet.isClosed.isOpen_compl) p
      (by simp)
    exact ⟨ε / 3, by positivity, fun z hz hne hzP => hsub
      (closedBall_subset_ball (by linarith) hz) (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hzP⟩))⟩
  choose r hr hdisj using hrad
  let f : C(↥(↑P' : Set ℂ)ᶜ, ↥Y) :=
    ⟨fun z => ⟨e ((z : ℂ), 0), (hemem _).2 z.2, hrT (mem_range_self _)⟩,
      (he.contMDiff.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩
  -- infinity
  obtain ⟨R, hR, hPR⟩ : ∃ R, 0 < R ∧ ∀ p ∈ P', ‖p‖ < R := by
    obtain ⟨M, hM⟩ := (P'.image fun p => ‖p‖).bddAbove
    exact ⟨max M 0 + 1, by positivity, fun p hp => by
      linarith [hM (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun p : ℂ => ‖p‖) hp)),
        le_max_left M 0]⟩
  obtain ⟨x, hxP, hxz⟩ := exists_infinity_map o hoP hR fun z h => hPR z ((hmemP' z).2 h)
  let g : C(ℂ, ↥Y) := ⟨fun w => ⟨T (x w, 0), (hP _).2 (hxP w), mem_range_self _⟩,
    (hTc.comp (x.continuous.prodMk continuous_const)).subtype_mk _⟩
  have hg : ∀ z : ↥(↑P' : Set ℂ)ᶜ, R ≤ ‖(z : ℂ)‖ → f z = g (z : ℂ)⁻¹ := fun z hz =>
    Subtype.ext (by
      show e ((z : ℂ), 0) = T (x (z : ℂ)⁻¹, 0)
      rw [hxz _ hz]
      simp [e, chartTube])
  -- the charts about the punctures
  set a : ℂ := Complex.exp (((-(3 * π / 4) : ℝ) : ℂ) * Complex.I)
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  let ε : ℂ → ℂ × ℂ → Z.carrier := fun p z =>
    e (OpenPartialHomeomorph.univBall p (2 * r p) z.1, z.2)
  have hεd : ∀ p, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (ε p) := fun p =>
    isLocalDiffeomorph_comp_univBall he p (by linarith [hr p])
  have hεi : ∀ p, Injective (ε p) := fun p z z' h => by
    have h' := Prod.ext_iff.1 (hei h)
    exact Prod.ext ((OpenPartialHomeomorph.univBall p (2 * r p)).injOn
      (by simp) (by simp) h'.1) h'.2
  have hball : ∀ p z, OpenPartialHomeomorph.univBall (E := ℂ) p (2 * r p) z ∈ ball p (2 * r p) :=
    fun p z => OpenPartialHomeomorph.univBall_target p (by linarith [hr p] : 0 < 2 * r p) ▸
      (OpenPartialHomeomorph.univBall p (2 * r p)).map_source (by simp)
  have hεmem : ∀ p ∈ P', ∀ z, ε p z ∈ S ↔ z.1 ≠ 0 := fun p hp z => by
    rw [show ε p z = e (_, z.2) from rfl, hemem, not_iff_not]
    refine ⟨fun h => ?_, fun h => by rw [h, OpenPartialHomeomorph.univBall_apply_zero]; exact hp⟩
    have h1 : OpenPartialHomeomorph.univBall p (2 * r p) z.1 = p := not_not.1 fun hne =>
      hdisj p _ (ball_subset_closedBall (hball p z.1)) hne h
    exact (OpenPartialHomeomorph.univBall p (2 * r p)).injOn (by simp) (by simp)
      (h1.trans (OpenPartialHomeomorph.univBall_apply_zero p (2 * r p)).symm)
  have hεT : ∀ p, S ∩ range (ε p) ⊆ Y := fun p => inter_subset_inter_right S
    (range_subset_iff.2 fun z => hrT (mem_range_self _))
  -- the difference on each chart
  have hεR : ∀ p, range (ε p) ⊆ range T := fun p => range_subset_iff.2 fun z =>
    hrT (mem_range_self _)
  let δp : ∀ p, singularHomology 1 ↥(S ∩ range (ε p)) →+ ZMod 2 := fun p =>
    δ.comp (singularHomologyMap 1 (ContinuousMap.inclusion (hεT p)))
  have hrel : ∀ p, ∀ γ : C(Circle, ↥(framesOn Z.orientation (S ∩ range (ε p)))),
      restrictHom (preimage_mono (hεR p)) v
          (closedCurveClass ((ContinuousMap.inclusion (preimage_mono inter_subset_right)).comp γ)) =
        u (closedCurveClass ((ContinuousMap.inclusion (preimage_mono inter_subset_left)).comp γ)) +
          δp p (closedCurveClass ((footOn Z.orientation (S ∩ range (ε p))).comp γ)) := fun p γ => by
    have h := hδ ((ContinuousMap.inclusion (preimage_mono (hεT p))).comp γ)
    rw [restrictHom_closedCurveClass, restrictHom_closedCurveClass] at h
    rw [restrictHom_closedCurveClass, AddMonoidHom.comp_apply,
      singularHomologyMap_closedCurveClass]
    exact h
  let γ : ℂ → C(Circle, ↥Y) := fun p => if hp : p ∈ P' then
    (ContinuousMap.inclusion (hεT p)).comp (planeCircle (hεd p) (hεmem p hp) ha0 0)
    else ContinuousMap.const _ ⟨T (-o, 0), (hP _).2 hoP, mem_range_self _⟩
  let c : ℂ → C(ℝ, ↥(↑P' : Set ℂ)ᶜ) := fun p => if hp : p ∈ P' then
    ⟨fun t => ⟨circleCurve p (√2 * r p) t, fun h => hdisj p _ (circleCurve_mem (hr p) le_rfl t).1
      (circleCurve_mem (hr p) le_rfl t).2 h⟩, (circleCurve p (√2 * r p)).continuous.subtype_mk _⟩
    else ContinuousMap.const _ ⟨(R : ℂ), fun h =>
      (hPR _ h).ne (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR])⟩
  have hγ : ∀ p ∈ P', ∀ t, f (c p t) = γ p (Circle.exp (2 * π * t)) := fun p hp t => by
    simp only [γ, c, dif_pos hp]
    refine Subtype.ext (congrArg e (Prod.ext ?_ rfl))
    show circleCurve p (√2 * r p) t =
      OpenPartialHomeomorph.univBall p (2 * r p) (a * (Circle.exp (2 * π * t) : ℂ))
    rw [univBall_mul_circle p (hr p) ha, Circle.coe_exp]
    simp only [circleCurve, ContinuousMap.coe_mk, a, ← Complex.exp_add, ← add_mul]
    push_cast
    ring_nf
  have hsum := eq_zero_of_circle_sum δ g hR hg hPR r (fun p _ => hr p) (fun p _ => hdisj p) c
    (fun p hp t => by simp only [c, dif_pos hp]; rfl) γ hγ
  -- the circle round a puncture is one exactly at the bad ones
  have hval : ∀ p ∈ P', δ (closedCurveClass (γ p)) =
      if IsSpinNear Z S (T (planeChart o p, 0)) then 0 else 1 := fun p hp => by
    have hcirc : δ (closedCurveClass (γ p)) =
        δp p (closedCurveClass (planeCircle (hεd p) (hεmem p hp) ha0 0)) := by
      simp only [γ, dif_pos hp]
      rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    have hpt : ε p (0, 0) = T (planeChart o p, 0) := by
      simp [ε, e, chartTube]
    rw [hcirc]
    split_ifs with h
    · rw [apply_eq_zero_of_isSpinNear (hεd p) (hεi p) (hεmem p hp) hu (hv.restrictHom (hεR p))
        (hrel p) (w := 0) (by rw [hpt]; exact h), AddMonoidHom.zero_apply]
    · exact apply_planeCircle_eq_one hS (hεd p) (hεi p) (hεmem p hp) hu (hv.restrictHom (hεR p))
        (hrel p) ha0 (w := 0) (by rw [hpt]; exact h)
  rw [Finset.sum_congr rfl hval, hP', Finset.sum_image (fun p hp q hq h => by
    rw [← hpc p hp, h, hpc q hq]), Finset.sum_congr rfl (fun p hp => by rw [hpc p hp]),
    Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_one,
    ZMod.natCast_eq_zero_iff_even] at hsum
  rwa [show {p : S2 | p ∈ P ∧ ¬ IsSpinNear Z S (T (p, 0))} =
    ↑(P.filter fun p => ¬ IsSpinNear Z S (T (p, 0))) by ext; simp, ncard_coe_finset]

end SimplyConnectedFour
