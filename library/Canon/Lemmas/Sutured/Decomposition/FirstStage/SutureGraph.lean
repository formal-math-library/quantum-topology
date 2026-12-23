/-
Near a suture the surface of a balanced diagram is a graph over depth and angle.
-/
import Canon.Lemmas.Analysis.MonotoneRoot
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Sutured.Decomposition.FirstStage.SutureCoordinates

/-!
# The surface as a graph near the sutures

In the coordinates `(r, θ, t)` at a suture the height increases along `t`, so near the suture the
level zero is the graph `t = root (r, θ)` of a function that is continuous up to `r = 0` and smooth
for `r > 0`.

## Main definitions and results

* `Sutured.BalancedDiagram.SutureGraph`: the collar and the graphs.
* `Sutured.BalancedDiagram.exists_sutureGraph`: they exist.
* `Sutured.SuturedManifold.exists_leftInverse_collarPoint`: the coordinates have smooth local left
  inverses off the boundary.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- The closed half-space of depths. -/
def depthDomain : Set (ℝ × ℝ × ℝ) := {x | 0 ≤ x.1}

theorem uniqueDiffOn_depthDomain : UniqueDiffOn ℝ depthDomain := by
  have h : depthDomain = Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ)) := by ext x; simp [depthDomain]
  rw [h]
  exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

namespace SuturedManifold

variable (γ : SuturedManifold o) {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M}

/-- Off the boundary the coordinates have a smooth left inverse near each of their points. -/
theorem exists_leftInverse_collarPoint
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (i : Fin γ.numAnnuli)
    (x : ℝ × ℝ × ℝ) (hx : 0 < x.1) :
    ∃ L : M → ℝ × ℝ × ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ L (γ.collarPoint c i x) ∧
      ∀ᶠ y in 𝓝 x, L (γ.collarPoint c i y) = y := by
  obtain ⟨Φc, hxc, hec⟩ := hc (Manifold.halfLineMk x.1,
    γ.collarToBoundary i (Circle.exp x.2.1, x.2.2))
  obtain ⟨Φb, hxb, heb⟩ := γ.isLocalDiffeomorph_collarToBoundary i (Circle.exp x.2.1, x.2.2)
  obtain ⟨Φe, hxe, hee⟩ := Manifold.isLocalDiffeomorph_circleExp (n := ∞) x.2.1
  refine ⟨fun q => (Manifold.halfLineCoord (Φc.symm q).1, Φe.symm (Φb.symm (Φc.symm q).2).1,
    (Φb.symm (Φc.symm q).2).2), ?_, ?_⟩
  · have e1 : Φc.symm (γ.collarPoint c i x) =
        (Manifold.halfLineMk x.1, γ.collarToBoundary i (Circle.exp x.2.1, x.2.2)) := by
      rw [collarPoint, hec hxc]
      exact Φc.left_inv hxc
    have e2 : Φb.symm (γ.collarToBoundary i (Circle.exp x.2.1, x.2.2)) =
        (Circle.exp x.2.1, x.2.2) := by
      rw [heb hxb]
      exact Φb.left_inv hxb
    have hmem : γ.collarPoint c i x ∈ Φc.target := by
      rw [collarPoint, hec hxc]
      exact Φc.map_source hxc
    have h1 : ContMDiffAt (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) ∞ Φc.symm (γ.collarPoint c i x) :=
      Φc.contMDiffOn_invFun.contMDiffAt (Φc.open_target.mem_nhds hmem)
    have hmemb : γ.collarToBoundary i (Circle.exp x.2.1, x.2.2) ∈ Φb.target := by
      rw [heb hxb]
      exact Φb.map_source hxb
    have h2 : ContMDiffAt (𝓡∂ 3) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (fun q => Φb.symm (Φc.symm q).2)
        (γ.collarPoint c i x) :=
      (Φb.contMDiffOn_invFun.contMDiffAt (Φb.open_target.mem_nhds hmemb)).comp_of_eq h1.snd
        (by rw [e1])
    have hmeme : Circle.exp x.2.1 ∈ Φe.target := by
      rw [hee hxe]
      exact Φe.map_source hxe
    have h3 : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun q => Φe.symm (Φb.symm (Φc.symm q).2).1)
        (γ.collarPoint c i x) :=
      (Φe.contMDiffOn_invFun.contMDiffAt (Φe.open_target.mem_nhds hmeme)).comp_of_eq h2.fst
        (by rw [e1, e2])
    exact (Manifold.contMDiff_halfLineCoord.contMDiffAt.comp _ h1.fst).prodMk_space
      (h3.prodMk_space h2.snd)
  · have hcb : Continuous fun y : ℝ × ℝ × ℝ => (Circle.exp y.2.1, y.2.2) := by fun_prop
    have hcc : Continuous fun y : ℝ × ℝ × ℝ =>
        (Manifold.halfLineMk y.1, γ.collarToBoundary i (Circle.exp y.2.1, y.2.2)) :=
      (Manifold.continuous_halfLineMk.comp continuous_fst).prodMk
        ((γ.contMDiff_collarToBoundary i).continuous.comp hcb)
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds (show x.1 ∈ Ioi (0 : ℝ) from hx),
      (Φc.open_source.preimage hcc).mem_nhds hxc,
      (Φb.open_source.preimage hcb).mem_nhds hxb,
      (Φe.open_source.preimage (continuous_fst.comp continuous_snd)).mem_nhds hxe] with y hy hyc hyb hye
    rw [collarPoint, hec hyc]
    have e1 := Φc.left_inv hyc
    have e2 : Φb.symm (γ.collarToBoundary i (Circle.exp y.2.1, y.2.2)) =
        (Circle.exp y.2.1, y.2.2) := by
      rw [heb hyb]
      exact Φb.left_inv hyb
    have e3 : Φe.symm (Circle.exp y.2.1) = y.2.1 := by
      have hye' : y.2.1 ∈ Φe.source := hye
      rw [hee hye']
      exact Φe.left_inv hye'
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show Manifold.halfLineCoord (Φc.symm (Φc _)).1 = _
      rw [show Φc.symm (Φc _) = _ from e1]
      exact Manifold.halfLineCoord_mk_of_nonneg (le_of_lt hy)
    · show Φe.symm (Φb.symm (Φc.symm (Φc _)).2).1 = _
      rw [show Φc.symm (Φc _) = _ from e1, e2, e3]
    · show (Φb.symm (Φc.symm (Φc _)).2).2 = _
      rw [show Φc.symm (Φc _) = _ from e1, e2]

/-- The coordinates determine depth, suture, angle up to whole turns and the coordinate across. -/
theorem collarPoint_eq_iff (hci : Injective c) {i j : Fin γ.numAnnuli} {r r' θ θ' t t' : ℝ}
    (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    γ.collarPoint c i (r, θ, t) = γ.collarPoint c j (r', θ', t') ↔
      i = j ∧ r = r' ∧ Circle.exp θ = Circle.exp θ' ∧ t = t' := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hci h)
    obtain ⟨rfl, h3⟩ : i = j ∧ (Circle.exp θ, t) = (Circle.exp θ', t') := by
      have hval := congrArg Subtype.val h2
      have hij : i = j := by
        by_contra hne
        exact disjoint_left.1 (γ.collar_disjoint hne) ⟨_, rfl⟩ ⟨_, hval.symm⟩
      subst hij
      exact ⟨rfl, (γ.collar_isEmbedding i).injective hval⟩
    obtain ⟨h4, h5⟩ := Prod.mk.inj h3
    have h6 := congrArg Manifold.halfLineCoord h1
    rw [Manifold.halfLineCoord_mk_of_nonneg hr, Manifold.halfLineCoord_mk_of_nonneg hr'] at h6
    exact ⟨rfl, h6, h4, h5⟩
  · rintro ⟨rfl, rfl, h, rfl⟩
    simp [collarPoint, h]

end SuturedManifold

namespace BalancedDiagram

variable {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The height in the coordinates at a suture. -/
def coordinateHeight (c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M) (i : Fin γ.numAnnuli)
    (x : ℝ × ℝ × ℝ) : ℝ :=
  D.height (γ.collarPoint c i x)

/-- A collar of the manifold in whose coordinates the surface is a graph near each suture. -/
structure SutureGraph where
  /-- The collar. -/
  collar : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ collar
  /-- It is an open embedding. -/
  isOpenEmbedding : Topology.IsOpenEmbedding collar
  /-- It starts at the boundary. -/
  collar_zero : ∀ y, collar (Manifold.halfLineMk 0, y) = y
  /-- Its positive part is in the interior. -/
  isInteriorPoint : ∀ t y, 0 < Manifold.halfLineCoord t →
    (𝓡∂ 3).IsInteriorPoint (collar (t, y))
  /-- The depth of the boxes. -/
  depth : ℝ
  /-- It is positive. -/
  depth_pos : 0 < depth
  /-- The half width of the boxes. -/
  width : ℝ
  /-- It is positive. -/
  width_pos : 0 < width
  /-- The coordinate of the surface. -/
  root : Fin γ.numAnnuli → ℝ × ℝ → ℝ
  /-- It is continuous up to the boundary. -/
  continuousOn_root : ∀ i, ContinuousOn (root i) (Icc 0 depth ×ˢ univ)
  /-- It lies in the box. -/
  root_mem : ∀ i, ∀ r ∈ Icc 0 depth, ∀ θ, root i (r, θ) ∈ Ioo (-width) width
  /-- It is the only zero of the height in the box. -/
  root_iff : ∀ i, ∀ r ∈ Icc 0 depth, ∀ θ, ∀ t ∈ Icc (-width) width,
    D.coordinateHeight collar i (r, θ, t) = 0 ↔ t = root i (r, θ)
  /-- The height increases across. -/
  deriv_pos : ∀ i, ∀ r ∈ Icc 0 depth, ∀ θ, ∀ t ∈ Icc (-width) width,
    0 < deriv (fun s => D.coordinateHeight collar i (r, θ, s)) t

theorem contDiffOn_coordinateHeight {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (i : Fin γ.numAnnuli) :
    ContDiffOn ℝ ∞ (D.coordinateHeight c i) depthDomain :=
  (D.isGradientLike.2.1.comp_contMDiffOn (γ.contMDiffOn_collarPoint hc i)).contDiffOn

theorem coordinateHeight_periodic (c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M)
    (i : Fin γ.numAnnuli) (r θ t : ℝ) (n : ℤ) :
    D.coordinateHeight c i (r, θ + n * (2 * Real.pi), t) = D.coordinateHeight c i (r, θ, t) := by
  have h : Circle.exp (θ + n * (2 * Real.pi)) = Circle.exp θ :=
    Circle.exp_eq_exp.2 ⟨n, rfl⟩
  simp [coordinateHeight, SuturedManifold.collarPoint, h]

theorem hasDerivAt_coordinateHeight {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (i : Fin γ.numAnnuli) {r : ℝ} (hr : 0 ≤ r)
    (θ t : ℝ) :
    HasDerivAt (fun s => D.coordinateHeight c i (r, θ, s))
      (fderivWithin ℝ (D.coordinateHeight c i) depthDomain (r, θ, t) (0, 0, 1)) t := by
  have hd : HasFDerivWithinAt (D.coordinateHeight c i)
      (fderivWithin ℝ (D.coordinateHeight c i) depthDomain (r, θ, t)) depthDomain (r, θ, t) :=
    (((D.contDiffOn_coordinateHeight hc i) (r, θ, t) hr).differentiableWithinAt
      (by simp)).hasFDerivWithinAt
  have hl : HasDerivAt (fun s : ℝ => (r, θ, s)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t r).prodMk ((hasDerivAt_const t θ).prodMk (hasDerivAt_id t))
  exact hd.comp_hasDerivAt_of_eq t hl (Eventually.of_forall fun _ => hr) rfl

/-- Near each suture the surface is a graph. -/
theorem exists_sutureGraph : Nonempty D.SutureGraph := by
  obtain ⟨c, hc, hco, hc0, hint⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  change EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M at c
  change IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c at hc
  have hcs := hc.contMDiff
  set H := D.coordinateHeight c
  let G : Fin γ.numAnnuli → ℝ × ℝ × ℝ → ℝ := fun i x =>
    fderivWithin ℝ (H i) depthDomain x (0, 0, 1)
  have hG : ∀ i, ContinuousOn (G i) depthDomain := fun i =>
    ((D.contDiffOn_coordinateHeight hcs i).continuousOn_fderivWithin uniqueDiffOn_depthDomain
      (by simp)).clm_apply continuousOn_const
  have hsut : ∀ i θ, H i (0, θ, 0) = 0 := fun i θ => by
    show D.height _ = 0
    rw [γ.collarPoint_zero hc0]
    exact D.isGradientLike.2.2.2.2.2.2.1.2.2.2 i _
  have hG0 : ∀ i θ, 0 < G i (0, θ, 0) := fun i θ => by
    have hd := D.hasDerivAt_coordinateHeight hcs i le_rfl θ 0
    have e : (fun s => H i (0, θ, s)) = D.height ∘ fun s => γ.collar i (Circle.exp θ, s) :=
      funext fun s => by
        show D.height _ = _
        rw [γ.collarPoint_zero hc0]
        rfl
    have hcv : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun s : ℝ => γ.collar i (Circle.exp θ, s) :=
      (γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have hcomp := mfderiv_comp_apply (0 : ℝ)
      ((D.isGradientLike.2.1 _).mdifferentiableAt (by simp))
      ((hcv 0).mdifferentiableAt (by simp)) (1 : ℝ)
    rw [← e, mfderiv_eq_fderiv] at hcomp
    show 0 < fderivWithin ℝ (H i) depthDomain (0, θ, 0) (0, 0, 1)
    rw [← hd.deriv, ← fderiv_apply_one_eq_deriv]
    exact lt_of_lt_of_eq (D.height_velocity_pos i (Circle.exp θ)) hcomp.symm
  -- a box on which the derivative is positive
  obtain ⟨δ, hδ, hbox⟩ : ∃ δ > (0 : ℝ), ∀ i, ∀ r ∈ Icc 0 δ, ∀ θ ∈ Icc 0 (2 * Real.pi),
      ∀ t ∈ Icc (-δ) δ, 0 < G i (r, θ, t) := by
    have hev : ∀ i, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc 0 d, ∀ θ ∈ Icc 0 (2 * Real.pi),
        ∀ t ∈ Icc (-d) d, 0 < G i (r, θ, t) := by
      intro i
      have h : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ᶠ z in 𝓝 (((0 : ℝ), (0 : ℝ)), θ),
          0 ≤ z.1.1 → 0 < G i (z.1.1, z.2, z.1.2) := fun θ _ => by
        have hd : ContinuousWithinAt (G i) depthDomain (0, θ, 0) :=
          hG i _ (show (0 : ℝ) ≤ 0 from le_rfl)
        have h1 := eventually_nhdsWithin_iff.1 (hd.eventually (Ioi_mem_nhds (hG0 i θ)))
        have h2 : Continuous fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2, z.1.2) := by fun_prop
        exact (h2.tendsto' (((0 : ℝ), (0 : ℝ)), θ) ((0 : ℝ), θ, (0 : ℝ)) rfl).eventually h1
      have h1 := isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun (z : ℝ × ℝ) θ => 0 ≤ z.1 → 0 < G i (z.1, θ, z.2)) h
      rw [nhds_prod_eq, eventually_prod_iff] at h1
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := h1
      obtain ⟨a, ha, hsa⟩ := Metric.eventually_nhds_iff.1 hpa
      obtain ⟨b, hb, hsb⟩ := Metric.eventually_nhds_iff.1 hpb
      filter_upwards [Ioo_mem_nhdsGT (lt_min ha hb)] with d hd r hr θ hθ t ht
      refine hab (hsa ?_) (hsb ?_) θ hθ hr.1
      · rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
        exact hr.2.trans_lt (hd.2.trans_le (min_le_left _ _))
      · rw [Real.dist_eq, sub_zero]
        exact (abs_le.2 ht).trans_lt (hd.2.trans_le (min_le_right _ _))
    obtain ⟨δ, h, hδ⟩ := ((eventually_all.2 hev).and eventually_mem_nhdsWithin).exists
    exact ⟨δ, hδ, h⟩
  -- by periodicity the derivative is positive at every angle
  have hpos : ∀ i, ∀ r ∈ Icc 0 δ, ∀ θ, ∀ t ∈ Icc (-δ) δ,
      0 < deriv (fun s => H i (r, θ, s)) t := by
    intro i r hr θ t ht
    set n := ⌊θ / (2 * Real.pi)⌋
    have hn1 := Int.floor_le (θ / (2 * Real.pi))
    have hn2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
    rw [le_div_iff₀ Real.two_pi_pos] at hn1
    rw [div_lt_iff₀ Real.two_pi_pos] at hn2
    have e : (fun s => H i (r, θ, s)) = fun s => H i (r, θ + ((-n : ℤ) : ℝ) * (2 * Real.pi), s) :=
      funext fun s => (D.coordinateHeight_periodic c i r θ s (-n)).symm
    rw [e, (D.hasDerivAt_coordinateHeight hcs i hr.1 _ t).deriv]
    refine hbox i r hr _ ⟨?_, ?_⟩ t ht <;> push_cast <;> linarith
  have hmono : ∀ i, ∀ r ∈ Icc 0 δ, ∀ θ, StrictMonoOn (fun t => H i (r, θ, t)) (Icc (-δ) δ) :=
    fun i r hr θ => strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (D.hasDerivAt_coordinateHeight hcs i hr.1 θ t).continuousAt.continuousWithinAt)
      fun t ht => hpos i r hr θ t (interior_subset ht)
  -- the signs at the two ends near the suture
  obtain ⟨ε, hε, hεδ, hsign⟩ : ∃ ε > (0 : ℝ), ε ≤ δ ∧ ∀ i, ∀ r ∈ Icc 0 ε, ∀ θ,
      H i (r, θ, -δ) < 0 ∧ 0 < H i (r, θ, δ) := by
    have hev : ∀ i, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc 0 d, ∀ θ ∈ Icc 0 (2 * Real.pi),
        H i (r, θ, -δ) < 0 ∧ 0 < H i (r, θ, δ) := by
      intro i
      have hH := (D.contDiffOn_coordinateHeight hcs i).continuousOn
      have h : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ᶠ z in 𝓝 ((0 : ℝ), θ),
          0 ≤ z.1 → H i (z.1, z.2, -δ) < 0 ∧ 0 < H i (z.1, z.2, δ) := by
        intro θ _
        have hm := hmono i 0 ⟨le_rfl, hδ.le⟩ θ
        have h0 : -δ < (0 : ℝ) ∧ (0 : ℝ) < δ := ⟨neg_lt_zero.2 hδ, hδ⟩
        have hn : H i (0, θ, -δ) < 0 := lt_of_lt_of_eq
          (hm ⟨le_rfl, by linarith⟩ ⟨h0.1.le, h0.2.le⟩ h0.1) (hsut i θ)
        have hp : 0 < H i (0, θ, δ) := lt_of_eq_of_lt (hsut i θ).symm
          (hm ⟨h0.1.le, h0.2.le⟩ ⟨by linarith, le_rfl⟩ h0.2)
        have hline : ∀ a : ℝ, ContinuousWithinAt (fun z : ℝ × ℝ => H i (z.1, z.2, a))
            {z | 0 ≤ z.1} ((0 : ℝ), θ) := fun a =>
          hH.comp (f := fun z : ℝ × ℝ => (z.1, z.2, a)) (Continuous.continuousOn (by fun_prop))
            (fun _ hz => hz) _ (show (0 : ℝ) ≤ 0 from le_rfl)
        exact eventually_nhdsWithin_iff.1 (((hline _).eventually (Iio_mem_nhds hn)).and
          ((hline _).eventually (Ioi_mem_nhds hp)))
      have h1 := isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun r θ => 0 ≤ r → H i (r, θ, -δ) < 0 ∧ 0 < H i (r, θ, δ)) h
      obtain ⟨a, ha, hsa⟩ := Metric.eventually_nhds_iff.1 h1
      filter_upwards [Ioo_mem_nhdsGT ha] with d hd r hr θ hθ
      refine hsa (y := r) ?_ θ hθ hr.1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact hr.2.trans_lt hd.2
    obtain ⟨ε, ⟨h, hε⟩, hεδ⟩ := ((eventually_all.2 hev).and eventually_mem_nhdsWithin).and
      (Ioo_mem_nhdsGT hδ) |>.exists
    refine ⟨ε, hε, hεδ.2.le, fun i r hr θ => ?_⟩
    set n := ⌊θ / (2 * Real.pi)⌋
    have hn1 := Int.floor_le (θ / (2 * Real.pi))
    have hn2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
    rw [le_div_iff₀ Real.two_pi_pos] at hn1
    rw [div_lt_iff₀ Real.two_pi_pos] at hn2
    show D.coordinateHeight c i (r, θ, -δ) < 0 ∧ 0 < D.coordinateHeight c i (r, θ, δ)
    rw [← D.coordinateHeight_periodic c i r θ (-δ) (-n),
      ← D.coordinateHeight_periodic c i r θ δ (-n)]
    refine h i r hr _ ⟨?_, ?_⟩ <;> push_cast <;> linarith
  -- the roots
  have hroot : ∀ i, ∃ τ : ℝ × ℝ → ℝ, ContinuousOn τ (Icc 0 ε ×ˢ univ) ∧
      ∀ p ∈ Icc 0 ε ×ˢ (univ : Set ℝ), τ p ∈ Ioo (-δ) δ ∧
        ∀ t ∈ Icc (-δ) δ, H i (p.1, p.2, t) = 0 ↔ t = τ p := fun i => by
    refine MonotoneRoot.exists_continuousOn_root (by linarith : -δ < δ)
      (f := fun (p : ℝ × ℝ) t => H i (p.1, p.2, t)) ?_ (fun p hp => ?_) (fun p hp => ?_)
      fun p hp => ?_
    · exact (D.contDiffOn_coordinateHeight hcs i).continuousOn.comp
        (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) (Continuous.continuousOn (by fun_prop))
        fun q hq => hq.1.1.1
    · exact hmono i p.1 ⟨hp.1.1, hp.1.2.trans hεδ⟩ p.2
    · exact (hsign i p.1 hp.1 p.2).1
    · exact (hsign i p.1 hp.1 p.2).2
  choose τ hτc hτ using hroot
  exact ⟨{
    collar := c
    isLocalDiffeomorph := hc
    isOpenEmbedding := hco
    collar_zero := hc0
    isInteriorPoint := hint
    depth := ε
    depth_pos := hε
    width := δ
    width_pos := hδ
    root := τ
    continuousOn_root := hτc
    root_mem := fun i r hr θ => (hτ i (r, θ) ⟨hr, mem_univ _⟩).1
    root_iff := fun i r hr θ t ht => (hτ i (r, θ) ⟨hr, mem_univ _⟩).2 t ht
    deriv_pos := fun i r hr θ t ht => hpos i r ⟨hr.1, hr.2.trans hεδ⟩ θ t ht }⟩

end BalancedDiagram

end Sutured
