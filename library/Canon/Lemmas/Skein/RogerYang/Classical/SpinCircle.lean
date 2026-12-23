/-
The transport around a circle of vectors at one point.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.SpinTransport
import Canon.Lemmas.Surface.SpinTorsorGeneral
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The transport around a fibre circle

The circle of vectors at a point is homotopic to the velocities of a small circle of a chart
around it.  The directions along a small circle are homotopic to its chords, whose frame lift is
`-1`, and the frames in space make one turn, so they have the sign `-1`: the transport is the
identity.

## Main statements

* `Skein.RogerYang.Classical.IsTransport.fibreCircle_eq_one`: the transport around a fibre circle.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller FundamentalGroup Skein.FrameSign
open Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar]

/-- The tangent vector with coordinates `q` in the chart centred at `x₀`. -/
def chartVec (x₀ : Sbar) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    TangentBundle (𝓡 2) Sbar :=
  tangentMap (𝓡 2) (𝓡 2) (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).symm
    ((tangentBundleModelSpaceHomeomorph (𝓡 2)).symm q)

/-- It depends continuously on the coordinates. -/
theorem continuousOn_chartVec (x₀ : Sbar) :
    ContinuousOn (chartVec x₀)
      ((chartAt (EuclideanSpace ℝ (Fin 2)) x₀).target ×ˢ univ) := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) x₀
  have h1 : ContinuousOn (tangentMapWithin (𝓡 2) (𝓡 2) φ.symm φ.target)
      (Bundle.TotalSpace.proj ⁻¹' φ.target) :=
    (contMDiffOn_chart_symm (n := ∞) (x := x₀)).continuousOn_tangentMapWithin (by simp)
      φ.open_target.uniqueMDiffOn
  refine ContinuousOn.congr (h1.comp
    (tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.continuousOn
    fun q hq => hq.1) fun q hq => ?_
  exact (tangentMapWithin_eq_tangentMap (φ.open_target.uniqueMDiffWithinAt hq.1)
    (mdifferentiableAt_atlas_symm (chart_mem_atlas _ x₀) hq.1)).symm

/-- Nonzero coordinates give a nonzero vector. -/
theorem chartVec_ne_zero {x₀ : Sbar} {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).target) (hb : b ≠ 0) :
    (chartVec x₀ (a, b)).2 ≠ 0 := fun h => hb <|
  (mdifferentiable_chart x₀).symm.mfderiv_injective (I := 𝓡 2) (I' := 𝓡 2) ha
    (h.trans (map_zero _).symm)

/-- The velocity of a curve given in the chart. -/
theorem chartVec_eq_velocity {x₀ : Sbar} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {b : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ha : γ t ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).target) (hγ : HasDerivAt γ b t) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) ((chartAt (EuclideanSpace ℝ (Fin 2)) x₀).symm ∘ γ) t ∧
      (⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x₀).symm (γ t),
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((chartAt (EuclideanSpace ℝ (Fin 2)) x₀).symm ∘ γ) t (1 : ℝ)⟩ :
        TangentBundle (𝓡 2) Sbar) = chartVec x₀ (γ t, b) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).symm (γ t) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ x₀) ha
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ t :=
    mdifferentiableAt_iff_differentiableAt.2 hγ.differentiableAt
  refine ⟨h1.comp t h2, ?_⟩
  rw [mfderiv_comp t h1 h2, mfderiv_eq_fderiv]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  exact congrArg (mfderiv (𝓡 2) (𝓡 2) (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).symm (γ t))
    (by rw [hγ.hasFDerivAt.fderiv]; exact one_smul ℝ b)

/-- **The frames along a small circle of a chart make one turn.** -/
theorem seg_chartCircle {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
    (hF : Continuous (vectorFrame j N))
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    {x₀ : Sbar} {b₀ b₁ : EuclideanSpace ℝ (Fin 2)} (hb : LinearIndependent ℝ ![b₀, b₁]) {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin 2)) x₀ x₀)
      (r * (‖b₀‖ + ‖b₁‖)) ⊆ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).target) :
    seg (fun t => immersionFrame (𝓡 2) j N (chartVec x₀
      (chartAt (EuclideanSpace ℝ (Fin 2)) x₀ x₀ +
        r • (Real.sin (2 * Real.pi * t) • b₀ - Real.cos (2 * Real.pi * t) • b₁),
      (2 * Real.pi * r) • (Real.cos (2 * Real.pi * t) • b₀ + Real.sin (2 * Real.pi * t) • b₁))))
      0 1 = -1 := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) x₀
  set c₀ := φ x₀
  let σ : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun s t => c₀ + (σ s * r) •
    (Real.sin (2 * Real.pi * t) • b₀ - Real.cos (2 * Real.pi * t) • b₁)
  let w : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun s t =>
    ((1 - σ s) + σ s * (2 * Real.pi * r)) •
      (Real.cos (2 * Real.pi * t) • b₀ + Real.sin (2 * Real.pi * t) • b₁)
  have hγ : ∀ s t, γ s t ∈ φ.target := fun s t => hball (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hσ s).1 hr.le)]
    refine mul_le_mul (mul_le_of_le_one_left hr.le (hσ s).2)
      ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hr.le <;>
      rw [norm_smul, Real.norm_eq_abs]
    · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
  have hw : ∀ s t, w s t ≠ 0 := fun s t e0 => by
    rcases smul_eq_zero.1 e0 with h0 | h0
    · rcases (hσ s).1.eq_or_lt with h1 | h1
      · rw [← h1] at h0
        norm_num at h0
      · nlinarith [(hσ s).2, mul_pos h1 (mul_pos Real.two_pi_pos hr)]
    · obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hb _ _ h0
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [h1, h2] at this
      norm_num at this
  let G : ℝ × ℝ → PuncturedTangentBundle (𝓡 2) Sbar := fun q =>
    ⟨chartVec x₀ (γ q.1 q.2, w q.1 q.2), chartVec_ne_zero (hγ _ _) (hw _ _)⟩
  have hGc : Continuous G := ((continuousOn_chartVec x₀).comp_continuous
    (f := fun q : ℝ × ℝ => (γ q.1 q.2, w q.1 q.2)) (by fun_prop)
    fun q => mk_mem_prod (hγ _ _) (mem_univ _)).subtype_mk _
  have hloop : ∀ s, G (s, 0) = G (s, 1) := fun s => by simp [G, γ, w]
  have h1 := segValue_eq_of_homotopy_loop (φ := spin) (η := spider) (a := 0) (b := 1) (c := 0)
    (d := 1) (G := fun q : ℝ × ℝ => vectorFrame j N (G (q.2, q.1)))
    (hF.comp (hGc.comp continuous_swap)).continuousOn (fun s _ => by rw [hloop s])
  have e1 : ∀ t, G (1, t) = ⟨_, chartVec_ne_zero (hγ 1 t) (hw 1 t)⟩ := fun t => rfl
  have e1' : σ 1 = 1 := by simp [σ]
  simp only [e1, vectorFrame, γ, w, e1', sub_self, zero_add, one_mul] at h1
  refine h1.symm.trans ?_
  -- the shrunk circle
  set A := mfderiv (𝓡 2) (𝓡 2) φ.symm c₀
  set L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Fin 3 → ℝ :=
    (immersionDeriv (𝓡 2) j (φ.symm c₀)).comp A.toLinearMap
  have hL : Function.Injective L := (injective_immersionDeriv (hinj _)).comp
    ((mdifferentiable_chart x₀).symm.mfderiv_injective
      (φ.map_source (mem_chart_source _ _)))
  have hn : WithLp.ofLp (N (φ.symm c₀)) ∉ range L := fun ⟨u, hu⟩ =>
    notMem_range_immersionDeriv (htr _) ⟨A u, hu⟩
  have h3 := seg_flagFrame_turn (linearIndependent_apply_triple hL hn hb) 0
  have hFc : Continuous fun θ : ℝ => flagFrame (Real.cos θ • L b₀ + Real.sin θ • L b₁)
      (WithLp.ofLp (N (φ.symm c₀))) := by
    refine continuousOn_univ.1 (continuousOn_flagFrame_comp (by fun_prop) continuousOn_const
      fun θ _ => ?_)
    rw [crossProduct_ne_zero_iff_linearIndependent, ← map_smul, ← map_smul, ← map_add]
    refine linearIndependent_apply_pair hL hn fun e => ?_
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hb _ _ e
    have := Real.sin_sq_add_cos_sq θ
    rw [h1, h2] at this
    norm_num at this
  have h2 := segValue_comp (φ := spin) (η := spider) (a := 0) (b := 1) ordConnected_univ
    hFc.continuousOn (θ := fun t : ℝ => 2 * Real.pi * t) (by fun_prop) (mapsTo_univ _ _)
  rw [zero_add] at h3
  rw [mul_zero, mul_one] at h2
  refine (segValue_congr fun t _ => ?_).trans (h2.trans h3)
  show vectorFrame j N (G (0, t)) = _
  have e0 : γ 0 t = c₀ ∧ w 0 t =
      Real.cos (2 * Real.pi * t) • b₀ + Real.sin (2 * Real.pi * t) • b₁ := by simp [γ, w, σ]
  simp only [G, e0.1, e0.2, Function.comp_apply, vectorFrame, ← map_smul, ← map_add]
  rfl

variable {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S}
  {D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ}

/-- **The transport around a fibre circle is the identity.** -/
theorem IsTransport.fibreCircle_eq_one (hD : IsDirectionTransfer ι p D)
    (hι : IsOpenEmbedding ι) (hp : IsLocalHomeomorph p)
    (hF : Continuous (vectorFrame j N))
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    {z₀ : ℍ} {v : PuncturedTangentBundle (𝓡 2) Sbar} (hz : ι (p z₀) = v.1.1)
    {e : TangentSpace (𝓡 2) v.1.1} (h : LinearIndependent ℝ ![v.1.2, e]) {T : SL(2, ℝ)}
    (hT : IsTransport j N D
      (fun t => (z₀, Surface.fibreCircle v e h (Circle.exp (2 * Real.pi * t)))) 0 1 T) : T = 1 := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) v.1.1
  set c₀ := φ v.1.1
  have hc₀ : c₀ ∈ φ.target := φ.map_source (mem_chart_source _ _)
  have hx₀ : φ.symm c₀ = v.1.1 := φ.left_inv (mem_chart_source _ _)
  -- coordinates of the two vectors
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) φ.symm c₀
  have hsurj := (mdifferentiable_chart (I := 𝓡 2) v.1.1).symm.mfderiv_surjective hc₀
  obtain ⟨b₀, hb₀⟩ : ∃ b : EuclideanSpace ℝ (Fin 2), A b = v.1.2 := hsurj v.1.2
  obtain ⟨b₁, hb₁⟩ : ∃ b : EuclideanSpace ℝ (Fin 2), A b = e := hsurj e
  have hb : ∀ s t : ℝ, (s : ℝ) • (b₀ : EuclideanSpace ℝ (Fin 2)) + t • b₁ = 0 →
      s = 0 ∧ t = 0 := fun s t e0 => LinearIndependent.pair_iff.1 h s t (by
    have := congrArg A e0
    rw [map_add, map_smul, map_smul, hb₀, hb₁, map_zero] at this
    exact this)
  -- a lift near the point
  obtain ⟨ψ, hzψ, hψ⟩ := (hι.isLocalHomeomorph.comp hp) z₀
  set U := φ.target ∩ φ.symm ⁻¹' ψ.target
  have hUo : IsOpen U := φ.symm.isOpen_inter_preimage ψ.open_target
  have hcU : c₀ ∈ U := ⟨hc₀, by
    show φ.symm c₀ ∈ ψ.target
    rw [hx₀, ← hz, show ι (p z₀) = ψ z₀ from congrFun hψ z₀]
    exact ψ.map_source hzψ⟩
  have hlift : ∀ a ∈ U, ι (p (ψ.symm (φ.symm a))) = φ.symm a := fun a ha =>
    (congrFun hψ _).trans (ψ.right_inv ha.2)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hUo c₀ hcU
  set r := ρ / (‖b₀‖ + ‖b₁‖ + 1)
  have hr : 0 < r := by positivity
  -- the shrinking circles
  let σ : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun s t => c₀ + (σ s * r) •
    (Real.sin (2 * Real.pi * t) • b₀ - Real.cos (2 * Real.pi * t) • b₁)
  let w : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun s t =>
    ((1 - σ s) + σ s * (2 * Real.pi * r)) •
      (Real.cos (2 * Real.pi * t) • b₀ + Real.sin (2 * Real.pi * t) • b₁)
  have hγU : ∀ s t, γ s t ∈ U := fun s t => hρU (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hσ s).1 hr.le)]
    have h1 : ‖Real.sin (2 * Real.pi * t) • b₀ - Real.cos (2 * Real.pi * t) • b₁‖ ≤
        ‖b₀‖ + ‖b₁‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
      · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
      · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    have h2 : r * (‖b₀‖ + ‖b₁‖ + 1) = ρ := by
      simp only [r]
      field_simp
    calc σ s * r * _ ≤ 1 * r * (‖b₀‖ + ‖b₁‖) := by gcongr; exact (hσ s).2
      _ < ρ := by rw [one_mul, ← h2]; exact mul_lt_mul_of_pos_left (lt_add_one _) hr)
  have hw : ∀ s t, w s t ≠ 0 := fun s t e0 => by
    rcases smul_eq_zero.1 e0 with h0 | h0
    · rcases (hσ s).1.eq_or_lt with h1 | h1
      · rw [← h1] at h0
        norm_num at h0
      · nlinarith [(hσ s).2, mul_pos h1 (mul_pos Real.two_pi_pos hr)]
    · obtain ⟨h1, h2⟩ := hb _ _ h0
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [h1, h2] at this
      norm_num at this
  let G : ℝ × ℝ → ℍ × PuncturedTangentBundle (𝓡 2) Sbar := fun q =>
    (ψ.symm (φ.symm (γ q.1 q.2)),
      ⟨chartVec v.1.1 (γ q.1 q.2, w q.1 q.2), chartVec_ne_zero (hγU _ _).1 (hw _ _)⟩)
  have hGc : Continuous G := by
    have hγc : Continuous fun q : ℝ × ℝ => γ q.1 q.2 := by fun_prop
    exact (ψ.continuousOn_symm.comp_continuous (φ.continuousOn_symm.comp_continuous hγc
      fun q => (hγU _ _).1) fun q => (hγU _ _).2).prodMk
      (((continuousOn_chartVec v.1.1).comp_continuous
        (hγc.prodMk (by fun_prop : Continuous fun q : ℝ × ℝ => w q.1 q.2))
        fun q => mk_mem_prod (hγU _ _).1 (mem_univ _)).subtype_mk _)
  have hGm : ∀ q, G q ∈ tangentPoints ι p := fun q => hlift _ (hγU _ _)
  have hper : ∀ s t, G (s, t + 1) = G (s, t) := fun s t => by
    have h1 : γ s (t + 1) = γ s t := by simp [γ, mul_add]
    have h2 : w s (t + 1) = w s t := by simp [w, mul_add]
    simp only [G, h1, h2]
  have hloop : ∀ s, G (s, 0) = G (s, 1) := fun s => by simpa using (hper s 0).symm
  have hG0 : ∀ t, G (0, t) =
      (z₀, Surface.fibreCircle v e h (Circle.exp (2 * Real.pi * t))) := fun t => by
    have h1 : γ 0 t = c₀ := by simp [γ, σ]
    have h2 : w 0 t = Real.cos (2 * Real.pi * t) • b₀ + Real.sin (2 * Real.pi * t) • b₁ := by
      simp [w, σ]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show ψ.symm (φ.symm (γ 0 t)) = z₀
      rw [h1, hx₀, ← hz, show ι (p z₀) = ψ z₀ from congrFun hψ z₀, ψ.left_inv hzψ]
    · show chartVec v.1.1 (γ 0 t, w 0 t) = (⟨v.1.1, _⟩ : TangentBundle (𝓡 2) Sbar)
      rw [h1, h2]
      refine Bundle.TotalSpace.ext hx₀ (heq_of_eq ?_)
      show A (_ • b₀ + _ • b₁) = _
      rw [map_add, map_smul, map_smul, hb₀, hb₁, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      rfl
  have hpath : ∀ s, IsVectorPath ι p (fun t => G (s, t)) 0 1 := fun s =>
    ⟨(hGc.comp (by fun_prop)).continuousOn, fun t _ => hGm _⟩
  obtain ⟨T₁, hT₁⟩ := exists_isTransport (j := j) (N := N) hD zero_le_one (hpath 1)
  rw [← funext hG0] at hT
  rw [hT.eq_of_loop_family hD hF zero_le_one hGc.continuousOn (fun q _ => hGm q)
    (fun s _ => hloop s) hT₁]
  obtain ⟨M, hM, rfl⟩ := hT₁
  -- the frames in space make one turn
  have hseg : seg (fun t => vectorFrame j N (G (1, t)).2) 0 1 = -1 := by
    have hli : LinearIndependent ℝ ![b₀, b₁] := LinearIndependent.pair_iff.2 hb
    refine Eq.trans ?_ (seg_chartCircle hF hinj htr (x₀ := v.1.1) hli hr
      ((Metric.closedBall_subset_ball ?_).trans fun a ha => (hρU ha).1))
    · simp [G, γ, w, σ, vectorFrame, c₀, φ]
    · calc r * (‖b₀‖ + ‖b₁‖) < r * (‖b₀‖ + ‖b₁‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) hr
        _ = ρ := by simp only [r]; field_simp
  rw [hseg, signMatrix_neg_one]
  -- the chords
  have hder : ∀ t, HasDerivAt (γ 1) (w 1 t) t := fun t => by
    have e1 : σ 1 = 1 := by simp [σ]
    have hl : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hd := (((hl.sin.smul_const b₀).sub (hl.cos.smul_const b₁)).const_smul r).const_add c₀
    have hw1 : w 1 t = r • ((Real.cos (2 * Real.pi * t) * (2 * Real.pi)) • b₀ -
        (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) • b₁) := by
      simp only [w, e1]
      module
    rw [hw1]
    simpa only [γ, e1, one_mul, Pi.smul_apply, Pi.sub_apply] using hd
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ {0}
  obtain ⟨ε₀, hε₀, hch⟩ := hD.exists_chord K (isCompact_Icc.prod isCompact_singleton)
    (fun x => (G (1, x.1)).1) (fun x => (G (1, x.1)).2)
    (fun x δ => (G (1, x.1 + δ)).2.1.1) 1 one_pos
    (continuous_fst.comp (hGc.comp (by fun_prop))).continuousOn
    (continuous_snd.comp (hGc.comp (by fun_prop))).continuousOn
    (fun x _ => hGm _)
    (fun x _ δ _ => by
      have := (chartVec_eq_velocity (x₀ := v.1.1) (γ := fun u => γ 1 (x.1 + u)) (hγU _ _).1
        ((hder (x.1 + δ)).comp_const_add x.1 δ)).1
      exact this)
    (by
      refine ContinuousOn.congr (f := fun q : (ℝ × ℝ) × ℝ => (G (1, q.1.1 + q.2)).2.1)
        (continuous_subtype_val.comp (continuous_snd.comp (hGc.comp (by fun_prop)))).continuousOn
        fun q _ => ?_
      exact (chartVec_eq_velocity (x₀ := v.1.1) (γ := fun u => γ 1 (q.1.1 + u)) (hγU _ _).1
        ((hder (q.1.1 + q.2)).comp_const_add q.1.1 q.2)).2)
    (fun x _ => by
      have := (chartVec_eq_velocity (x₀ := v.1.1) (γ := fun u => γ 1 (x.1 + u)) (hγU _ _).1
        ((hder (x.1 + 0)).comp_const_add x.1 0)).2
      refine this.trans ?_
      show chartVec v.1.1 (γ 1 (x.1 + 0), w 1 (x.1 + 0)) = chartVec v.1.1 (γ 1 x.1, w 1 x.1)
      rw [add_zero])
  set ε := min ε₀ (1 / 2)
  have hε : 0 < ε := lt_min hε₀.1 one_half_pos
  obtain ⟨-, H, hHc, hH0, hHD, hH1, hHT⟩ := hch ε ⟨hε, min_le_left _ _⟩
    (fun x δ => (G (1, x.1 + δ)).1) (continuous_fst.comp (hGc.comp (by fun_prop))).continuousOn
    (fun x _ => by rw [add_zero]) (fun x _ δ _ => hGm _)
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ K := fun t ht => ⟨ht, rfl⟩
  let c : ℝ → ℍ := fun t => (G (1, t)).1
  have hcc : Continuous c := continuous_fst.comp (hGc.comp (by fun_prop))
  have hu : ContinuousOn (fun q : ℝ × ℝ => H ((q.2, 0), q.1)) (Icc 0 1 ×ˢ Icc 0 1) :=
    hHc.comp (by fun_prop) fun q hq => ⟨hK _ hq.2, hq.1⟩
  obtain ⟨M', hM'⟩ := exists_isFrameLiftOn zero_le_one hcc.continuousOn
    (hu.comp (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop)
      fun t ht => ⟨right_mem_Icc.2 zero_le_one, ht⟩)
    fun t ht => hH0 _ ⟨hK t ht, right_mem_Icc.2 zero_le_one⟩
  have hMM : M = M' := IsFrameLiftOn.eq_of_homotopy (c := fun _ => c)
    (u := fun s t => H ((t, 0), s)) zero_le_one (hcc.comp continuous_snd).continuousOn hu
    (fun q hq => hH0 _ ⟨hK _ hq.2, hq.1⟩) (T := 1)
    (fun s hs => hHT _ (hK 0 (left_mem_Icc.2 zero_le_one)) _
      (hK 1 (right_mem_Icc.2 zero_le_one)) 1 (fun _ => by rw [one_smul])
      (by rw [one_smul]; exact congrArg Prod.fst (hloop 1))
      (congrArg Prod.snd (hloop 1)).symm
      (fun δ _ => by rw [add_comm (1 : ℝ), hper, add_comm 0, add_zero]) s hs)
    (hM.congr (fun t _ => rfl) fun t ht => ⟨1, one_pos, by rw [hHD _ (hK t ht)]; simp⟩) hM'
  have hcinj : InjOn c (Ico 0 1) := by
    intro s hs t ht hst
    have h0 : γ 1 s = γ 1 t := φ.symm.injOn (hγU 1 s).1 (hγU 1 t).1 (by
      rw [← hlift _ (hγU 1 s), ← hlift _ (hγU 1 t)]
      exact congrArg (fun u => ι (p u)) hst)
    have e1 : σ 1 = 1 := by simp [σ]
    simp only [γ, e1, one_mul, add_right_inj] at h0
    have h1 := smul_right_injective _ hr.ne' h0
    obtain ⟨h2, h3⟩ := hb (Real.sin (2 * Real.pi * s) - Real.sin (2 * Real.pi * t))
      (Real.cos (2 * Real.pi * t) - Real.cos (2 * Real.pi * s)) (by
        rw [sub_smul, sub_smul]
        linear_combination (norm := module) h1)
    have h4 : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) := Circle.ext
      (Complex.ext
        (by simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]; linarith)
        (by simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]; linarith))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h4
    have h5 : s = t + m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have hlo : (-1 : ℤ) < m := by exact_mod_cast (by linarith [hs.1, ht.2] : (-1 : ℝ) < (m : ℝ))
    have hhi : m < 1 := by exact_mod_cast (by linarith [hs.2, ht.1] : (m : ℝ) < 1)
    rw [h5, show m = 0 by omega]
    simp
  have hM1 : M' = -1 := isFrameLiftOn_secantDir_eq_neg_one hcc
    (fun t => congrArg Prod.fst (hper 1 t)) hcinj hε (min_le_right _ _)
    (hM'.congr (fun t _ => rfl) fun t ht => ⟨1, one_pos, by
      simp [c, hH1 _ (hK t ht)]⟩)
  rw [hMM, hM1, neg_one_mul, neg_neg]

end Skein.RogerYang.Classical
