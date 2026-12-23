import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Manifold.Surface.PointPush
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath

/-!
# Every loop is pushed

On a manifold without boundary a point can be carried along every path by a smooth family of
diffeomorphisms that starts at the identity. So every loop class has a point push.

The path is cut into pieces lying in charts. In a chart a bump times a short vector gives the
family, whose track is homotopic to the piece because a vector space is simply connected.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.PointPush

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Some smooth family of diffeomorphisms from the identity, fixed on the boundary, carries `x`
along a path homotopic to `p`. -/
def IsCarried {x y : M} (p : Path x y) : Prop :=
  ∃ Φ : ℝ → (M ≃ₘ⟮I, I⟯ M), ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × M => Φ z.1 z.2) ∧
    (∀ z, Φ 0 z = z) ∧ (∀ t, ∀ z ∈ I.boundary M, Φ t z = z) ∧
      ∃ q : Path x y, (∀ t : unitInterval, q t = Φ t x) ∧ q.Homotopic p

variable {I} {x y z : M}

lemma IsCarried.of_homotopic {p p' : Path x y} (h : IsCarried I p) (hp : p.Homotopic p') :
    IsCarried I p' := by
  obtain ⟨Φ, hΦ, h0, hb, q, hq, hqp⟩ := h
  exact ⟨Φ, hΦ, h0, hb, q, hq, hqp.trans hp⟩

lemma isCarried_refl (x : M) : IsCarried I (Path.refl x) :=
  ⟨fun _ => Diffeomorph.refl I M ∞, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    Path.refl x, fun _ => rfl, .refl _⟩

/-- Two moves made at the same time carry a point along a path homotopic to the track of the first
followed by that of the second. -/
theorem homotopic_trans {Φ Ψ : ℝ → M → M} (hΦ : Continuous fun p : ℝ × M => Φ p.1 p.2)
    (hΨ : Continuous fun p : ℝ × M => Ψ p.1 p.2) (h0 : Φ 0 x = x) (k0 : ∀ w, Ψ 0 w = w)
    {q : Path x y} (hq : ∀ t : unitInterval, q t = Φ t x) {r : Path y z}
    (hr : ∀ t : unitInterval, r t = Ψ t y) {d : Path x z}
    (hd : ∀ t : unitInterval, d t = Ψ t (Φ t x)) : d.Homotopic (q.trans r) := by
  let F : ℝ × ℝ → M := fun s => Ψ s.1 (Φ s.2 x)
  have hF : Continuous F :=
    hΨ.comp (continuous_fst.prodMk (hΦ.comp (continuous_snd.prodMk continuous_const)))
  have hy : Φ 1 x = y := by simpa using (hq 1).symm.trans q.target
  have hz : Ψ 1 y = z := by simpa using (hr 1).symm.trans r.target
  refine ⟨{
    toFun := fun s => F ((1 - (s.1 : ℝ)) * s.2 + s.1 * max 0 (2 * (s.2 : ℝ) - 1),
      (1 - (s.1 : ℝ)) * s.2 + s.1 * min 1 (2 * (s.2 : ℝ)))
    continuous_toFun := hF.comp (by fun_prop)
    map_zero_left := fun t => by simp [F, hd]
    map_one_left := fun t => ?_
    prop' := fun s t ht => ?_ }⟩
  · simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, Path.coe_toContinuousMap,
      Path.trans_apply]
    split_ifs with h
    · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      simp [F, k0, hq]
    · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      simp [F, hy, hr]
  · obtain rfl | ht : t = 0 ∨ t = 1 := by simpa using ht
    · simp [F, h0, k0]
    · subst ht
      norm_num [F, hy, hz]

lemma IsCarried.trans {p : Path x y} {p' : Path y z} (h : IsCarried I p)
    (h' : IsCarried I p') : IsCarried I (p.trans p') := by
  obtain ⟨Φ, hΦ, h0, hb, q, hq, hqp⟩ := h
  obtain ⟨Ψ, hΨ, k0, kb, r, hr, hrp⟩ := h'
  have hy : Φ 1 x = y := by simpa using (hq 1).symm.trans q.target
  let d : Path x z :=
    { toFun := fun t => Ψ t (Φ t x)
      continuous_toFun := hΨ.continuous.comp (continuous_subtype_val.prodMk
        (hΦ.continuous.comp (continuous_subtype_val.prodMk continuous_const)))
      source' := by simp [h0, k0]
      target' := by simpa [hy] using (hr 1).symm.trans r.target }
  exact ⟨fun t => (Φ t).trans (Ψ t), hΨ.comp (contMDiff_fst.prodMk hΦ),
    fun x => by simp [h0, k0], fun t x hx => by simp [hb t x hx, kb t x hx], d, fun _ => rfl,
    (homotopic_trans (Φ := fun t => Φ t) (Ψ := fun t => Ψ t) hΦ.continuous hΨ.continuous
      (h0 x) k0 hq
      hr fun _ => rfl).trans
      (hqp.hcomp hrp)⟩

/-- A point push preserves orientations, being joined to the identity through diffeomorphisms. -/
theorem isOrientationPreserving [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (o : ManifoldOrientation I M) {x₀ : M} {γ : FundamentalGroup M x₀} {φ : M ≃ₘ⟮I, I⟯ M}
    (h : IsPointPush x₀ γ φ) : IsOrientationPreserving o o φ := by
  obtain ⟨Φ, hΦ, h0, h1, -⟩ := h
  intro w
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [show (φ : M → M) = Φ 1 from funext fun v => (h1 v).symm]
  refine preservesOrientation_family (f := fun z : ℝ × M => Φ z.1 z.2)
    (fun t => (hΦ.of_le (by simp)).contMDiffAt) (fun t => ?_) _ o ?_
  · exact bijective_differential_of_leftInverse ((Φ t).contMDiff.mdifferentiableAt (by simp))
      ((Φ t).symm.contMDiff.mdifferentiableAt (by simp)) (Φ t).symm_apply_apply
  · rw [show (fun v => Φ 0 v) = id from funext h0, h0]
    exact isOrientationPreserving_id o w

end Canon.PointPush

namespace Canon.PointPush

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Near a point every path is carried. -/
lemma exists_nhd_isCarried (x : M) : ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
    ∀ {y z : M} (p : Path y z), range p ⊆ W → IsCarried 𝓘(ℝ, E) p := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (chartAt E x).open_target _ (mem_chart_target E x)
  let e := (OpenPartialHomeomorph.univBall (chartAt E x x) r).trans (chartAt E x).symm
  have hbs : ∀ q, OpenPartialHomeomorph.univBall (chartAt E x x) r q ∈ (chartAt E x).target :=
    fun q => hball (by
      rw [← OpenPartialHomeomorph.univBall_target (chartAt E x x) hr]
      exact OpenPartialHomeomorph.map_source _ (by simp))
  have hes : e.source = univ := eq_univ_of_forall fun q => ⟨by simp, hbs q⟩
  have hdiff : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) := by
    refine OpenPartialHomeomorph.MDifferentiable.trans ⟨?_, ?_⟩
      (mdifferentiable_chart x).symm
    · exact (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.mdifferentiable
        (by simp) |>.mdifferentiableOn
    · rw [OpenPartialHomeomorph.univBall_target _ hr]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞)) |>.contMDiffOn
        |>.mdifferentiableOn (by simp)
  have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e :=
    contMDiffOn_chart_symm.comp_contMDiff
      (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff hbs
  have hemb : IsOpenEmbedding e := e.isOpenEmbedding hes
  have hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q) :=
    fun q => hdiff.mfderiv_bijective (by simp [hes])
  let g : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((g.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support
    (g.hasCompactSupport.fderiv ℝ)
  let δ : ℝ := min 1 (1 / (4 * (|C| + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨e '' Metric.ball 0 δ, hemb.isOpenMap _ Metric.isOpen_ball,
    ⟨0, Metric.mem_ball_self hδ, by simp [e]⟩, fun {y z} p hp => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hp (show y ∈ range p from ⟨0, p.source⟩)
  obtain ⟨b, hb, rfl⟩ := hp (show z ∈ range p from ⟨1, p.target⟩)
  rw [mem_ball_zero_iff] at ha hb
  let X : E → E := fun q => g q • (b - a)
  have hX : ContDiff ℝ ∞ X := g.contDiff.smul contDiff_const
  have hsmall : ∀ q, ‖fderiv ℝ X q‖₊ ≤ 1 / 2 := fun q => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_smul_const
      (g.contDiffAt (n := ⊤) |>.differentiableAt
      (by simp)), ContinuousLinearMap.norm_smulRight_apply]
    calc ‖fderiv ℝ g q‖ * ‖b - a‖ ≤ (|C| + 1) * (2 * (1 / (4 * (|C| + 1)))) := by
          refine mul_le_mul ((hC q).trans (by linarith [le_abs_self C])) ?_ (norm_nonneg _)
            (by positivity)
          linarith [norm_sub_le b a, min_le_right (1 : ℝ) (1 / (4 * (|C| + 1)))]
      _ = ((1 / 2 : NNReal) : ℝ) := by push_cast; field_simp; ring
  obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hT1, hfix⟩ := exists_isotopy_of_small hX hsmall
  have hX0 : ∀ q, q ∉ Metric.closedBall (0 : E) 2 → X q = 0 := fun q hq => by
    simp [X, g.zero_of_le_dist (x := q) (le_of_lt (not_le.1 (show ¬dist q 0 ≤ g.rOut from hq)))]
  have hTC : ∀ t q, q ∉ Metric.closedBall (0 : E) 2 → T t q = q := fun t q hq =>
    hfix t q (hX0 q hq)
  have hUC : ∀ t q, q ∉ Metric.closedBall (0 : E) 2 → U t q = q := fun t q hq => by
    conv_lhs => rw [← hTC t q hq, hUT]
  have hcpt := isCompact_closedBall (0 : E) 2
  have hext : ∀ {S R : ℝ → E → E} (t : ℝ) (w : M), (∀ q, S t (R t q) = q) →
      extendById e (S t) (extendById e (R t) w) = w := fun {S R} t w h => by
    by_cases hw : w ∈ range e
    · obtain ⟨q, rfl⟩ := hw
      rw [extendById_apply hemb.injective, extendById_apply hemb.injective, h]
    · simp only [extendById, extend_apply' _ _ _ hw, id]
  have hTs := contMDiff_extendById hφ hemb hbij (g := T) hT hcpt hTC
  have hUs := contMDiff_extendById hφ hemb hbij (g := U) hU hcpt hUC
  let Φ : ℝ → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) := fun t =>
    { toFun := extendById e (T t)
      invFun := extendById e (U t)
      left_inv := fun w => hext (S := U) t w (hUT t)
      right_inv := fun w => hext (S := T) t w (hTU t)
      contMDiff_toFun := hTs.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hUs.comp (contMDiff_const.prodMk contMDiff_id) }
  have ha' : g a = 1 := g.one_of_mem_closedBall
    (mem_closedBall_zero_iff.2 (ha.le.trans (min_le_left _ _)))
  let q₀ : Path a b :=
    { toFun := fun t => T t a
      continuous_toFun := hT.continuous.comp (continuous_subtype_val.prodMk continuous_const)
      source' := by simp [hT0]
      target' := by simp [hT1, X, ha'] }
  refine ⟨Φ, hTs, fun w => ?_, fun t w hw => ?_, q₀.map hφ.continuous,
    fun t => (extendById_apply hemb.injective _ a).symm, ?_⟩
  · show extendById e (T 0) w = w
    by_cases hw : w ∈ range e
    · obtain ⟨q, rfl⟩ := hw
      rw [extendById_apply hemb.injective, hT0]
    · simp only [extendById, extend_apply' _ _ _ hw, id]
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hw
  · have hp' : ∀ t, ∃ q, e q = p t := fun t => by
      obtain ⟨q, -, hq⟩ := hp (mem_range_self t)
      exact ⟨q, hq⟩
    choose l hl using hp'
    let p₀ : Path a b :=
      { toFun := l
        continuous_toFun := hemb.isInducing.continuous_iff.2
          (p.continuous.congr fun t => (hl t).symm)
        source' := hemb.injective ((hl 0).trans p.source)
        target' := hemb.injective ((hl 1).trans p.target) }
    have hpq : p₀.map hφ.continuous = p := Path.ext (funext hl)
    rw [← hpq]
    exact (SimplyConnectedSpace.paths_homotopic q₀ p₀).map ⟨e, hφ.continuous⟩

/-- Every path is carried. -/
theorem isCarried {x y : M} (p : Path x y) : IsCarried 𝓘(ℝ, E) p := by
  choose W hWo hxW hW using exists_nhd_isCarried (E := E) (M := M)
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun z => p ⁻¹' W z) (fun z => (hWo z).preimage p.continuous)
    (fun s _ => mem_iUnion.2 ⟨p s, hxW _⟩)
  have hstep : ∀ k, IsCarried 𝓘(ℝ, E) (p.subpath 0 (t k)) := fun k => by
    induction k with
    | zero => rw [ht0, Path.subpath_self]; exact isCarried_refl _
    | succ k ih =>
      obtain ⟨z, hz⟩ := hc k
      refine (ih.trans (hW z (p.subpath (t k) (t (k + 1))) ?_)).of_homotopic
        ⟨Path.Homotopy.subpathTransSubpath p _ _ _⟩
      rw [Path.range_subpath_of_le _ _ _ (htm (Nat.le_succ k))]
      exact image_subset_iff.2 hz
  have h := hstep n
  rw [hn n le_rfl, Path.subpath_zero_one] at h
  obtain ⟨Φ, hΦ, h0, hb, q, hq, hqp⟩ := h
  exact ⟨Φ, hΦ, h0, hb, q.cast p.source.symm p.target.symm,
    fun t => by simpa [p.source] using hq t, hqp.pathCast p.source.symm p.target.symm⟩

/-- Every loop class of a manifold without boundary is pushed by some diffeomorphism. -/
theorem exists_isPointPush (x₀ : M) (γ : FundamentalGroup M x₀) :
    ∃ φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsPointPush x₀ γ φ := by
  obtain ⟨p, rfl⟩ : ∃ p : Path x₀ x₀, FundamentalGroup.fromPath (.mk p) = γ :=
    Quotient.inductionOn γ fun p => ⟨p, rfl⟩
  obtain ⟨Φ, hΦ, h0, hb, q, hq, hqp⟩ := isCarried (E := E) p
  exact ⟨Φ 1, Φ, hΦ, h0, fun _ => rfl, hb, q, hq,
    congrArg _ (Path.Homotopic.Quotient.eq.2 hqp)⟩

end Canon.PointPush

end
