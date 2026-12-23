import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafShape
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.MirrorMap
import Canon.Other.Proofs.Lemmas.Manifold.Morse

/-!
# The mirror of a position

An inversion carries a position to one whose height is the reciprocal: maxima of the knot become
minima, as many, and the leaves of the height in one direction become leaves in the other. So a
leaf below may be treated as a leaf above.

## Main statements

* `Canon.BridgeSphere.exists_mirror`: the mirror position.
* `Canon.BridgeSphere.IsMirror.isLeaf`: leaves of a mirror position.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The conjugate by the inversion of an isotopy that fixes the origin and ends at the identity
outside a compact set. -/
lemma exists_inversionConj (θ : AmbientIsotopy) (hθ : θ.toFun 1 =ᶠ[cocompact E] id)
    (h0 : θ.toFun 1 0 = 0) :
    ∃ ψ : AmbientIsotopy, ∀ x, ψ.toFun 1 x = Tie.inversion (θ.toFun 1 (Tie.inversion x)) := by
  have h0' : θ.invFun 1 0 = 0 := by
    have h := θ.left_inv 1 0
    rwa [h0] at h
  have hevent : ∀ f : E → E, f =ᶠ[cocompact E] id → f 0 = 0 →
      (fun x => Tie.inversion (f (Tie.inversion x))) =ᶠ[𝓝 0] id := fun f hf hf0 => by
    rw [← Metric.cobounded_eq_cocompact] at hf
    obtain ⟨r, hr, hfr⟩ := ((Bornology.isBounded_compl_iff.2 hf).subset_closedBall_lt 1 (0 : E))
    filter_upwards [Metric.ball_mem_nhds (0 : E) (inv_pos.2 (zero_lt_one.trans hr))] with x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [Tie.inversion, hf0]
    have hfx : f (Tie.inversion x) = Tie.inversion x := by
      by_contra hne
      have hmem := hfr (show Tie.inversion x ∈ {y | f y = id y}ᶜ from hne)
      rw [Metric.mem_closedBall, dist_zero_right, Tie.norm_inversion] at hmem
      rw [Metric.mem_ball, dist_zero_right] at hx
      have := (lt_inv_comm₀ (norm_pos_iff.2 hx0) (zero_lt_one.trans hr)).1 hx
      linarith
    rw [hfx, Tie.inversion_inversion, id_eq]
  have hsmooth : ∀ (f g : E → E), ContDiff ℝ ∞ f → f =ᶠ[cocompact E] id → f 0 = 0 →
      (∀ x, g (f x) = x) → ContDiff ℝ ∞ fun x => Tie.inversion (f (Tie.inversion x)) :=
    fun f g hf hfc hf0 hgf => contDiff_iff_contDiffAt.2 fun x => by
      rcases eq_or_ne x 0 with rfl | hx
      · exact contDiffAt_id.congr_of_eventuallyEq (hevent f hfc hf0)
      · have hne : f (Tie.inversion x) ≠ 0 := fun h => Tie.inversion_ne_zero hx (by
          rw [← hgf (Tie.inversion x), h, ← hf0, hgf]; exact hf0.symm)
        exact ContDiffAt.comp (g := Tie.inversion) (f := fun y => f (Tie.inversion y)) x
          (Tie.contDiffAt_inversion hne) (hf.contDiffAt.comp x (Tie.contDiffAt_inversion hx))
  refine AmbientIsotopy.exists_eq_of_det_pos
    (Φ := fun x => Tie.inversion (θ.toFun 1 (Tie.inversion x)))
    (Ψ := fun x => Tie.inversion (θ.invFun 1 (Tie.inversion x)))
    (hsmooth _ _ (θ.smooth_at 1) hθ h0 (θ.left_inv 1))
    (hsmooth _ _ (θ.symm.smooth_at 1) (AmbientIsotopy.compactEnd_symm hθ) h0' (θ.right_inv 1))
    (fun x => by simp [Tie.inversion_inversion, θ.left_inv])
    (fun x => by simp [Tie.inversion_inversion, θ.right_inv]) ?_
  rw [(hevent _ hθ h0).fderiv_eq, fderiv_id]
  rw [ContinuousLinearMap.det]
  simp

/-- An isotopy that on the preimage of a compact set is the isotopy `φ` read through the map and
the inversion, provided `φ` sends the image of infinity to the origin. -/
lemma exists_mirrorIsotopy (φ : AmbientIsotopy) {c : E} (p : E) {A : E ≃L[ℝ] E}
    (hA : 0 < (A : E →L[ℝ] E).det) (h0 : φ.toFun 1 c = 0) {K : Set E} (hK : IsCompact K) :
    ∃ φ' : AmbientIsotopy, ∀ x, mirrorMap c p A x ∈ K →
      φ'.toFun 1 x = Tie.inversion (φ.toFun 1 (mirrorMap c p A x)) := by
  obtain ⟨α, hα⟩ := AmbientIsotopy.exists_eq_of_det_pos (Φ := fun v => (A : E →L[ℝ] E) v + c)
    (Ψ := fun z => (A.symm : E →L[ℝ] E) (z - c)) ((A : E →L[ℝ] E).contDiff.add contDiff_const)
    ((A.symm : E →L[ℝ] E).contDiff.comp (contDiff_id.sub contDiff_const)) (fun x => by simp)
    (fun y => by simp) (by rw [fderiv_add_const, ContinuousLinearMap.fderiv]; exact hA)
  have hθ : ∀ v, (α.trans φ).toFun 1 v = φ.toFun 1 (c + A v) := fun v => by
    show φ.toFun 1 (α.toFun 1 v) = _
    rw [hα, add_comm]
    rfl
  obtain ⟨θ, hθc, hθe⟩ := (α.trans φ).exists_compactEnd_eqOn
    ((hK.image (show Continuous fun z => A.symm (z - c) by fun_prop)).insert 0)
  have he : ∀ v ∈ insert 0 ((fun z => A.symm (z - c)) '' K),
      θ.toFun 1 v = φ.toFun 1 (c + A v) := fun v hv => (hθe.self_of_nhdsSet hv).trans (hθ v)
  obtain ⟨ψ, hψ⟩ := exists_inversionConj θ hθc (by
    rw [he 0 (mem_insert _ _), map_zero, add_zero, h0])
  refine ⟨(AmbientIsotopy.translation (-p)).trans ψ, fun x hx => ?_⟩
  show ψ.toFun 1 ((AmbientIsotopy.translation (-p)).toFun 1 x) = _
  rw [AmbientIsotopy.translation_toFun_one, ← sub_eq_add_neg, hψ,
    he _ (mem_insert_of_mem _ ⟨_, hx, by simp [mirrorMap]⟩)]
  rfl

/-- `φ'` is a mirror of `φ` by the map `μ`: a homeomorphism of the unit sphere that carries `M'` to
`M`, along which the heights are reciprocal and the critical points correspond. -/
structure IsMirror (M M' : Knot) (φ φ' : AmbientIsotopy) (μ μ' : E → E) : Prop where
  norm_eq_one : ∀ x, ‖μ x‖ = 1 ↔ ‖x‖ = 1
  left_inv : ∀ x, μ' (μ x) = x
  right_inv : ∀ z, μ (μ' z) = z
  contDiffAt : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ 2 μ x
  contDiffAt_inv : ∀ z, ‖z‖ = 1 → ContDiffAt ℝ 2 μ' z
  curve : ∀ t, μ (M'.curve t) = M.curve t
  height : ∀ x, ‖x‖ = 1 ∨ x ∈ range M'.curve →
    radialHeight φ' x = (radialHeight φ (μ x))⁻¹
  pos : ∀ x, ‖x‖ = 1 ∨ x ∈ range M'.curve → 0 < radialHeight φ (μ x)

variable {M M' : Knot} {φ φ' : AmbientIsotopy} {μ μ' : E → E}

/-- The inverse also keeps the sphere. -/
lemma IsMirror.norm_inv_eq_one (h : IsMirror M M' φ φ' μ μ') {z : E} :
    ‖μ' z‖ = 1 ↔ ‖z‖ = 1 := by
  rw [← h.norm_eq_one, h.right_inv]

/-- The stereographic inverse is smooth off its pole. -/
lemma contDiffAt_sphereChartInv (s : Bool) {x : E} (h : 1 + (if s then -1 else 1) * x 2 ≠ 0)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (sphereChartInv s) x := by
  have hp : ∀ j : Fin 3, ContDiffAt ℝ n (fun z : E => z j) x := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hd : ContDiffAt ℝ n (fun z : E => (1 + (if s then -1 else 1) * z 2)⁻¹) x :=
    (contDiffAt_const.add (contDiffAt_const.mul (hp 2))).inv h
  exact (hd.mul (hp 0)).prodMk (hd.mul (hp 1))

/-- The map in charts at a point of the sphere: a local diffeomorphism of the plane. -/
lemma IsMirror.exists_chartMap (h : IsMirror M M' φ φ' μ μ') (s : Bool) (y : ℝ × ℝ) :
    ∃ (s' : Bool) (T : ℝ × ℝ → ℝ × ℝ), ContDiffAt ℝ 2 T y ∧ Bijective (fderiv ℝ T y) ∧
      ∀ᶠ z in 𝓝 y, sphereChart s' (T z) = μ (sphereChart s z) := by
  set x := sphereChart s y
  obtain ⟨s', hs'⟩ := exists_sphereChart_den_pos (μ x)
  have hμx : ‖μ x‖ = 1 := (h.norm_eq_one x).2 (norm_sphereChart s y)
  set T := fun z => sphereChartInv s' (μ (sphereChart s z)) with hTdef
  have hμc : ContDiffAt ℝ 2 (fun z => μ (sphereChart s z)) y :=
    (h.contDiffAt x (norm_sphereChart s y)).comp y
      ((contDiff_sphereChart s).of_le (by norm_cast)).contDiffAt
  have hT : ContDiffAt ℝ 2 T y := ContDiffAt.comp (g := sphereChartInv s')
    (f := fun z => μ (sphereChart s z)) y (contDiffAt_sphereChartInv s' hs'.ne') hμc
  have hev : ∀ᶠ z in 𝓝 y, sphereChart s' (T z) = μ (sphereChart s z) := by
    have hcont : ContinuousAt (fun z => 1 + (if s' then -1 else 1) * μ (sphereChart s z) 2) y :=
      continuousAt_const.add (continuousAt_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp hμc.continuousAt))
    filter_upwards [hcont.eventually_ne hs'.ne'] with z hz
    exact sphereChart_sphereChartInv s' ((h.norm_eq_one _).2 (norm_sphereChart s z)) hz
  refine ⟨s', T, hT, ?_, hev⟩
  set T' := fun z => sphereChartInv s (μ' (sphereChart s' z))
  have hTy : sphereChart s' (T y) = μ x := hev.self_of_nhds
  have hT' : DifferentiableAt ℝ T' (T y) := by
    have h1 : DifferentiableAt ℝ μ' (sphereChart s' (T y)) :=
      (h.contDiffAt_inv _ (norm_sphereChart _ _)).differentiableAt (by simp)
    refine DifferentiableAt.comp (g := sphereChartInv s) (T y) ?_
      (h1.comp (T y) ((contDiff_sphereChart s').differentiable (by simp) _))
    show DifferentiableAt ℝ (sphereChartInv s) (μ' (sphereChart s' (T y)))
    rw [hTy, h.left_inv]
    exact differentiableAt_sphereChartInv s y
  have hid : T' ∘ T =ᶠ[𝓝 y] id := by
    filter_upwards [hev] with z hz
    show sphereChartInv s (μ' (sphereChart s' (T z))) = z
    rw [hz, h.left_inv, sphereChartInv_sphereChart]
  have hd : fderiv ℝ (T' ∘ T) y = fderiv ℝ id y := hid.fderiv_eq
  rw [fderiv_comp y hT' (hT.differentiableAt (by simp)), fderiv_id] at hd
  have hinj : Injective (fderiv ℝ T y) := fun u v e => by
    have hu := DFunLike.congr_fun hd u
    have hv := DFunLike.congr_fun hd v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
    rw [← hu, ← hv, e]
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ T y).toLinearMap)).1 hinj⟩

/-- In a chart the mirrored height is critical over a critical point of the height, and there
its second derivative is a non-zero multiple of the transported one. -/
lemma IsMirror.chart_critical (h : IsMirror M M' φ φ' μ μ') (s : Bool) (y : ℝ × ℝ) :
    ∃ (s' : Bool) (T : ℝ × ℝ → ℝ × ℝ), Bijective (fderiv ℝ T y) ∧
      sphereChart s' (T y) = μ (sphereChart s y) ∧
      (fderiv ℝ (radialHeight φ' ∘ sphereChart s) y = 0 ↔
        fderiv ℝ (radialHeight φ ∘ sphereChart s') (T y) = 0) ∧
      (fderiv ℝ (radialHeight φ ∘ sphereChart s') (T y) = 0 → ∃ k : ℝ, k ≠ 0 ∧ ∀ u v,
        fderiv ℝ (fderiv ℝ (radialHeight φ' ∘ sphereChart s)) y u v =
          k * fderiv ℝ (fderiv ℝ (radialHeight φ ∘ sphereChart s')) (T y)
            (fderiv ℝ T y u) (fderiv ℝ T y v)) := by
  obtain ⟨s', T, hT, hbij, hev⟩ := h.exists_chartMap s y
  set G := radialHeight φ ∘ sphereChart s'
  have hG : ContDiff ℝ ∞ G := (contDiff_radialHeight φ).comp (contDiff_sphereChart s')
  have hGpos : ∀ z, 0 < G z := fun z => by
    have := h.pos (μ' (sphereChart s' z)) (Or.inl (h.norm_inv_eq_one.2 (norm_sphereChart _ _)))
    rwa [h.right_inv] at this
  set Gn : ℝ × ℝ → ℝ := fun z => -(G z)⁻¹
  set Gi : ℝ × ℝ → ℝ := fun z => (G z)⁻¹
  have hGi : ContDiff ℝ ∞ Gi := hG.inv fun z => (hGpos z).ne'
  have hsc : IsScaled G Gn (T y) := by
    refine ⟨fun r => -r⁻¹, ((contDiffAt_id.inv (hGpos _).ne')).neg, ?_, EventuallyEq.rfl⟩
    rw [((hasDerivAt_inv (hGpos (T y)).ne').fun_neg).deriv]
    have := hGpos (T y)
    simp only [neg_neg]
    positivity
  obtain ⟨k, hk, h1, h2⟩ := hsc.fderiv_eq hG
  have hfun : fderiv ℝ Gi = fun z => -fderiv ℝ Gn z := funext fun z => by
    rw [show Gn = fun z => -Gi z from rfl, fderiv_fun_neg, neg_neg]
  have h1' : fderiv ℝ Gi (T y) = -(k • fderiv ℝ G (T y)) := by rw [hfun]; simp [h1]
  have hev' : radialHeight φ' ∘ sphereChart s =ᶠ[𝓝 y] Gi ∘ T := by
    filter_upwards [hev] with z hz
    show radialHeight φ' (sphereChart s z) = (radialHeight φ (sphereChart s' (T z)))⁻¹
    rw [hz, h.height _ (Or.inl (norm_sphereChart s z))]
  have hT1 : DifferentiableAt ℝ T y := hT.differentiableAt (by simp)
  refine ⟨s', T, hbij, hev.self_of_nhds, ?_, fun hz => ⟨-k, neg_ne_zero.2 hk.ne', fun u v => ?_⟩⟩
  · rw [hev'.fderiv_eq, fderiv_comp y ((hGi.differentiable (by simp)) _) hT1, h1']
    constructor
    · intro hz
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨u, rfl⟩ := hbij.surjective w
      simpa [hk.ne'] using DFunLike.congr_fun hz u
    · intro hz
      rw [show fderiv ℝ G (T y) = 0 from hz]
      simp
  · rw [hev'.fderiv.fderiv_eq, fderiv_fderiv_comp_apply (hGi.of_le (by norm_cast)).contDiffAt hT
      (by rw [h1', hz]; simp), hfun, fderiv_fun_neg, h2 hz]
    simp [G]

/-- The critical points on the sphere correspond. -/
theorem IsMirror.mem_sphereCritical_iff (h : IsMirror M M' φ φ' μ μ') {x : E} :
    x ∈ sphereCritical (radialHeight φ') ↔ μ x ∈ sphereCritical (radialHeight φ) := by
  have hd : ∀ ψ : AmbientIsotopy, Differentiable ℝ (radialHeight ψ) := fun ψ =>
    (contDiff_radialHeight ψ).differentiable (by simp)
  constructor <;> intro hx
  all_goals
    have hn : ‖x‖ = 1 := by
      first
        | exact norm_of_mem_sphereCritical hx
        | exact (h.norm_eq_one x).1 (norm_of_mem_sphereCritical hx)
    obtain ⟨s, hs⟩ := exists_sphereChart_den_pos x
    have hy := sphereChart_sphereChartInv s hn hs.ne'
    obtain ⟨s', T, -, hTy, hiff, -⟩ := h.chart_critical s (sphereChartInv s x)
    rw [hy] at hTy
  · rw [← hTy, ← fderiv_comp_sphereChart_eq_zero_iff_mem (hd φ), ← hiff,
      fderiv_comp_sphereChart_eq_zero_iff_mem (hd φ'), hy]
    exact hx
  · rw [← hy, ← fderiv_comp_sphereChart_eq_zero_iff_mem (hd φ'), hiff,
      fderiv_comp_sphereChart_eq_zero_iff_mem (hd φ), hTy]
    exact hx

/-- The height on the mirrored knot is the reciprocal of the height on the knot. -/
lemma IsMirror.radialHeight_curve (h : IsMirror M M' φ φ' μ μ') :
    (fun t => radialHeight φ' (M'.curve t)) = fun t => (radialHeight φ (M.curve t))⁻¹ :=
  funext fun t => by rw [h.height _ (Or.inr ⟨t, rfl⟩), h.curve]

/-- A mirror of a position is a position with as many maxima. -/
theorem IsMirror.isPosition (h : IsMirror M M' φ φ' μ μ') (hp : IsPosition M φ) :
    IsPosition M' φ' ∧ maxima φ' M' = maxima φ M := by
  set f := fun t => radialHeight φ (M.curve t) with hf_def
  have hf : ContDiff ℝ ∞ f := (contDiff_radialHeight φ).comp M.contDiff_curve
  have hM : HasSimpleCriticalPoints f := by
    rw [hf_def, Canon.BridgeSphere.radialHeight_curve]; exact hp.knot.simple
  have hper : Periodic f 1 := fun t => by simp [f, M.periodic_curve t]
  have hpos : ∀ t, 0 < f t := fun t => by
    have := h.pos (M'.curve t) (Or.inr ⟨t, rfl⟩)
    rwa [h.curve] at this
  have hnorm : ∀ t, ‖M'.curve t‖ = 1 ↔ ‖M.curve t‖ = 1 := fun t => by
    rw [← h.curve t, h.norm_eq_one]
  have hsimple : HasSimpleCriticalPoints fun t => (f t)⁻¹ := by
    have hn := hM.comp_left hf (g := fun r => -r⁻¹)
      (fun t => (contDiffAt_id.inv (hpos t).ne').neg) fun t => by
        rw [((hasDerivAt_inv (hpos t).ne').fun_neg).deriv]
        have := hpos t
        simp only [neg_neg]
        positivity
    simpa [comp_def] using hn.neg
  refine ⟨⟨⟨⟨fun t => ?_, ?_⟩, fun x hx hzero => ?_, fun s y hy u hu => ?_, fun t ht => ?_⟩,
    fun x hx y hy e => ?_, fun t ht x hx e => ?_, fun x hx y hy e => ?_⟩, ?_⟩
  · rw [Knot.move_curve_apply]
    intro hzero
    have := congrFun h.radialHeight_curve t
    simp [radialHeight, hzero] at this
    exact (hpos t).ne' (by simpa [f, radialHeight] using this.symm)
  · rw [← Canon.BridgeSphere.radialHeight_curve, h.radialHeight_curve]
    exact hsimple
  · have h' := h.height x (Or.inl hx)
    rw [radialHeight, hzero, norm_zero, eq_comm] at h'
    simp [(h.pos x (Or.inl hx)).ne'] at h'
  · obtain ⟨s', T, hbij, -, hiff, hsec⟩ := h.chart_critical s y
    obtain ⟨k, hk, hk2⟩ := hsec (hiff.1 hy)
    refine hbij.injective (Eq.trans ?_ (map_zero _).symm)
    refine hp.morse s' (T y) (hiff.1 hy) _ fun w => ?_
    obtain ⟨v, rfl⟩ := hbij.surjective w
    simpa [hk2, hk] using hu v
  · rw [h.radialHeight_curve, ((hf.differentiable (by simp) t).hasDerivAt.fun_inv (hpos t).ne').deriv]
    exact div_ne_zero (neg_ne_zero.2 (hp.deriv_ne_zero t ((hnorm t).1 ht)))
      (pow_ne_zero 2 (hpos t).ne')
  · rw [h.height x (Or.inl (norm_of_mem_sphereCritical hx)),
      h.height y (Or.inl (norm_of_mem_sphereCritical hy)), inv_inj] at e
    have := hp.injOn (h.mem_sphereCritical_iff.1 hx) (h.mem_sphereCritical_iff.1 hy) e
    rw [← h.left_inv x, this, h.left_inv]
  · rw [congrFun h.radialHeight_curve t, h.height x (Or.inl (norm_of_mem_sphereCritical hx)),
      inv_inj] at e
    exact hp.regular t ((hnorm t).1 ht) _ (h.mem_sphereCritical_iff.1 hx) e
  · obtain ⟨⟨a, rfl⟩, ha⟩ := hx
    obtain ⟨⟨b, rfl⟩, hb⟩ := hy
    rw [congrFun h.radialHeight_curve a, congrFun h.radialHeight_curve b, inv_inj] at e
    have := hp.injOn_punctures ⟨⟨a, rfl⟩, (hnorm a).1 ha⟩ ⟨⟨b, rfl⟩, (hnorm b).1 hb⟩ e
    rw [← h.left_inv (M'.curve a), h.curve, this, ← h.curve b, h.left_inv]
  · rw [maxima, maxima, h.radialHeight_curve]
    have : peaks (fun t => (f t)⁻¹) = peaks fun t => -f t := by
      simp only [peaks]
      refine congrArg _ (Set.ext fun t => ⟨fun H => H.mono fun u hu => ?_,
        fun H => H.mono fun u hu => ?_⟩)
      · exact neg_le_neg ((inv_le_inv₀ (hpos u) (hpos t)).1 hu)
      · exact (inv_le_inv₀ (hpos u) (hpos t)).2 (neg_le_neg_iff.1 hu)
    rw [this]
    exact hM.ncard_peaks_neg hf hper

/-- Mirroring reverses the directions on the sphere. -/
lemma IsMirror.directedHeight_lt_iff (h : IsMirror M M' φ φ' μ μ') (down : Bool) {a b : E}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    directedHeight (!down) φ' a < directedHeight (!down) φ' b ↔
      directedHeight down φ (μ a) < directedHeight down φ (μ b) := by
  have hpa := h.pos a (Or.inl ha)
  have hpb := h.pos b (Or.inl hb)
  cases down <;>
    simp [directedHeight, sign, h.height a (Or.inl ha), h.height b (Or.inl hb),
      inv_lt_inv₀ hpa hpb, inv_lt_inv₀ hpb hpa]

/-- The map carries the superlevel components of a mirrored direction to those of the direction. -/
lemma IsMirror.image_connectedComponentIn (h : IsMirror M M' φ φ' μ μ') (down : Bool) {σ x : E}
    (hσ : ‖σ‖ = 1)
    (hx : x ∈ {x | ‖x‖ = 1 ∧ directedHeight (!down) φ' σ < directedHeight (!down) φ' x}) :
    μ '' connectedComponentIn
        {x | ‖x‖ = 1 ∧ directedHeight (!down) φ' σ < directedHeight (!down) φ' x} x =
      connectedComponentIn
        {x | ‖x‖ = 1 ∧ directedHeight down φ (μ σ) < directedHeight down φ x} (μ x) := by
  set S := {x | ‖x‖ = 1 ∧ directedHeight (!down) φ' σ < directedHeight (!down) φ' x}
  set S' := {x | ‖x‖ = 1 ∧ directedHeight down φ (μ σ) < directedHeight down φ x}
  have hto : ∀ a, a ∈ S → μ a ∈ S' := fun a ha =>
    ⟨(h.norm_eq_one a).2 ha.1, (h.directedHeight_lt_iff down hσ ha.1).1 ha.2⟩
  have hinv : ∀ z, z ∈ S' → μ' z ∈ S := fun z hz =>
    ⟨h.norm_inv_eq_one.2 hz.1, (h.directedHeight_lt_iff down hσ (h.norm_inv_eq_one.2 hz.1)).2
      (by rw [h.right_inv]; exact hz.2)⟩
  refine Subset.antisymm ?_ fun z hz => ⟨μ' z, ?_, h.right_inv z⟩
  · refine (isPreconnected_connectedComponentIn.image μ fun a ha =>
      (h.contDiffAt a ((connectedComponentIn_subset S x ha).1)).continuousAt.continuousWithinAt
      ).subset_connectedComponentIn ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_
    rintro - ⟨a, ha, rfl⟩
    exact hto a (connectedComponentIn_subset S x ha)
  · refine (isPreconnected_connectedComponentIn.image μ' fun a ha =>
      (h.contDiffAt_inv a ((connectedComponentIn_subset S' _ ha).1)).continuousAt.continuousWithinAt
      ).subset_connectedComponentIn ⟨μ x, mem_connectedComponentIn (hto x hx), h.left_inv x⟩ ?_
      ⟨z, hz, rfl⟩
    rintro - ⟨a, ha, rfl⟩
    exact hinv a (connectedComponentIn_subset S' _ ha)

/-- The map carries closures in the sphere to closures. -/
lemma IsMirror.mem_closure_image_iff (h : IsMirror M M' φ φ' μ μ') {D : Set E} {x : E}
    (hx : ‖x‖ = 1) : μ x ∈ closure (μ '' D) ↔ x ∈ closure D := by
  refine ⟨fun hc => ?_, fun hc => mem_closure_image
    (h.contDiffAt x hx).continuousAt hc⟩
  have := mem_closure_image
    (h.contDiffAt_inv _ ((h.norm_eq_one x).2 hx)).continuousAt hc
  rwa [h.left_inv, image_image, show (fun a => μ' (μ a)) = id from funext h.left_inv,
    image_id] at this

/-- A leaf in one direction is the image of a leaf of the mirror in the other. -/
theorem IsMirror.isLeaf (h : IsMirror M M' φ φ' μ μ') {down : Bool} {σ m : E} {D : Set E}
    (hl : IsLeaf (directedHeight down φ) σ m D) :
    IsLeaf (directedHeight (!down) φ') (μ' σ) (μ' m) (μ' '' D) := by
  have hmc : m ∈ sphereCritical (directedHeight down φ) ∩ D := by rw [hl.critical]; rfl
  have hσ' : ‖μ' σ‖ = 1 := h.norm_inv_eq_one.2 (norm_of_mem_sphereCritical hl.saddle)
  have hcrit : ∀ x, x ∈ sphereCritical (directedHeight (!down) φ') ↔
      μ x ∈ sphereCritical (directedHeight down φ) := fun x => by
    rw [sphereCritical_directedHeight, sphereCritical_directedHeight, h.mem_sphereCritical_iff]
  have hlift : ∀ x, ‖x‖ = 1 → directedHeight down φ σ < directedHeight down φ x →
      μ' x ∈ {a | ‖a‖ = 1 ∧
        directedHeight (!down) φ' (μ' σ) < directedHeight (!down) φ' a} := fun x hx hlt =>
    ⟨h.norm_inv_eq_one.2 hx, (h.directedHeight_lt_iff down hσ' (h.norm_inv_eq_one.2 hx)).2
      (by rwa [h.right_inv, h.right_inv])⟩
  have himg : ∀ S : Set E, μ '' (μ' '' S) = S := fun S => by
    rw [image_image, show (fun a => μ (μ' a)) = id from funext h.right_inv, image_id]
  have hinj : Injective μ := LeftInverse.injective h.left_inv
  have hm : m ∈ {a | ‖a‖ = 1 ∧ directedHeight down φ σ < directedHeight down φ a} := by
    have := hl.component ▸ hmc.2
    exact connectedComponentIn_subset _ _ this
  refine ⟨(hcrit _).2 (by rw [h.right_inv]; exact hl.saddle), ?_, ?_, ?_, ?_⟩
  · refine hinj.image_injective ?_
    rw [himg, h.image_connectedComponentIn down hσ' (hlift m hm.1 hm.2), h.right_inv, h.right_inv]
    exact hl.component
  · refine Set.ext fun x => ⟨fun ⟨hx, a, ha, hax⟩ => ?_, fun hx => ?_⟩
    · subst hax
      have : a = m := by
        have h2 : a ∈ sphereCritical (directedHeight down φ) ∩ D :=
          ⟨by simpa [h.right_inv] using (hcrit _).1 hx, ha⟩
        rwa [hl.critical] at h2
      rw [mem_singleton_iff, this]
    · rw [mem_singleton_iff.1 hx]
      exact ⟨(hcrit _).2 (by rw [h.right_inv]; exact hmc.1), m, hmc.2, rfl⟩
  · rw [← h.mem_closure_image_iff hσ', himg, h.right_inv]
    exact hl.mem_closure
  · obtain ⟨y, hyD, hy, hlt, hcl⟩ := hl.twin
    refine ⟨μ' y, fun ⟨a, ha, e⟩ => hyD ?_, (hlift y hy hlt).1, (hlift y hy hlt).2, ?_⟩
    · rw [← h.right_inv y, ← e, h.right_inv]; exact ha
    · rw [← h.mem_closure_image_iff hσ', h.image_connectedComponentIn down hσ' (hlift y hy hlt),
        h.right_inv, h.right_inv]
      exact hcl

/-- The punctures in the closure of a part of the sphere correspond. -/
theorem IsMirror.image_closure_inter (h : IsMirror M M' φ φ' μ μ') {D : Set E}
    (hD : D ⊆ Metric.sphere 0 1) :
    μ' '' (closure D ∩ range M.curve) = closure (μ' '' D) ∩ range M'.curve := by
  have himg : μ '' (μ' '' D) = D := by
    rw [image_image, show (fun a => μ (μ' a)) = id from funext h.right_inv, image_id]
  have hcl : closure D ⊆ Metric.sphere 0 1 := closure_minimal hD Metric.isClosed_sphere
  have hcl' : closure (μ' '' D) ⊆ Metric.sphere 0 1 :=
    closure_minimal (image_subset_iff.2 fun z hz => by
      simpa using h.norm_inv_eq_one.2 (by simpa using hD hz)) Metric.isClosed_sphere
  ext x
  constructor
  · rintro ⟨-, ⟨hz, t, rfl⟩, rfl⟩
    have hn : ‖M.curve t‖ = 1 := by simpa using hcl hz
    refine ⟨mem_closure_image (h.contDiffAt_inv _ hn).continuousAt hz,
      t, ?_⟩
    rw [← h.curve t, h.left_inv]
  · rintro ⟨hx, t, rfl⟩
    have hn : ‖M'.curve t‖ = 1 := by simpa using hcl' hx
    refine ⟨M.curve t, ⟨?_, t, rfl⟩, by rw [← h.curve t, h.left_inv]⟩
    have := (h.mem_closure_image_iff hn).2 hx
    rwa [himg, h.curve] at this

/-- Every position of a sphere sum has a mirror, a position with as many maxima of a sphere sum
of the same summands up to isotopy and order. -/
theorem exists_mirror {A B M : Knot} (hs : IsSphereSum A B M) {φ : AmbientIsotopy}
    (hp : IsPosition M φ) :
    ∃ (A' B' M' : Knot) (φ' : AmbientIsotopy) (μ μ' : E → E), IsSphereSum A' B' M' ∧
      (A.1.IsIsotopic A'.1 ∧ B.1.IsIsotopic B'.1 ∨ A.1.IsIsotopic B'.1 ∧ B.1.IsIsotopic A'.1) ∧
      M.1.IsIsotopic M'.1 ∧ IsPosition M' φ' ∧ maxima φ' M' = maxima φ M ∧
      IsMirror M M' φ φ' μ μ' := by
  set q := φ.invFun 1 0 with hq_def
  have hq : φ.toFun 1 q = 0 := φ.right_inv 1 0
  have hq1 : ‖q‖ ≠ 1 := fun h => hp.ne_zero q h hq
  have hqM : q ∉ range M.curve := fun ⟨t, ht⟩ => hp.knot.ne_zero t (by
    rw [Knot.move_curve_apply, ht, hq])
  obtain ⟨c, p, L, A', B', M', ψ, hL, hc, hp1, hn, hs', hiso, hM', hid, hne, hψ, hfix⟩ :=
    exists_mirrorData hs hq1 hqM
  obtain ⟨φ', hφ'⟩ := exists_mirrorIsotopy (ψ.trans φ) p hL
    (show φ.toFun 1 (ψ.toFun 1 c) = 0 by rw [hψ, hq])
    ((isCompact_sphere (0 : E) 1).union (M.periodic_curve.compact_of_continuous one_ne_zero
      M.contDiff_curve.continuous))
  have hcases : ∀ x, ‖x‖ = 1 ∨ x ∈ range M'.curve →
      ‖mirrorMap c p L x‖ = 1 ∨ mirrorMap c p L x ∈ range M.curve := fun x hx =>
    hx.imp (hn x).2 fun ⟨t, ht⟩ => ⟨t, by rw [← ht, hid]⟩
  have hh : ∀ x, ‖x‖ = 1 ∨ x ∈ range M'.curve →
      radialHeight φ' x = (radialHeight φ (mirrorMap c p L x))⁻¹ := fun x hx => by
    rw [radialHeight, hφ' x ((hcases x hx).imp_left fun h => by simpa using h),
      Tie.norm_inversion, inv_pow]
    show (‖φ.toFun 1 (ψ.toFun 1 _)‖ ^ 2)⁻¹ = _
    rw [hfix _ (hcases x hx)]
    rfl
  have hpos : ∀ x, ‖x‖ = 1 ∨ x ∈ range M'.curve →
      0 < radialHeight φ (mirrorMap c p L x) := fun x hx => by
    refine pow_pos (norm_pos_iff.2 ?_) 2
    rcases hcases x hx with h | ⟨t, ht⟩
    · exact hp.ne_zero _ h
    · rw [← ht, ← Knot.move_curve_apply]; exact hp.knot.ne_zero t
  have hmir : IsMirror M M' φ φ' (mirrorMap c p L) (mirrorInv c p L) :=
    ⟨hn, mirrorInv_mirrorMap, mirrorMap_mirrorInv,
      fun x hx => contDiffAt_mirrorMap fun e => hp1 (by rw [← e]; exact hx),
      fun z hz => contDiffAt_mirrorInv fun e => hc (by rw [← e]; exact hz), hid, hh, hpos⟩
  obtain ⟨hpos', hmax⟩ := hmir.isPosition hp
  exact ⟨A', B', M', φ', _, _, hs', hiso, hM', hpos', hmax, hmir⟩

end Canon.BridgeSphere

end
