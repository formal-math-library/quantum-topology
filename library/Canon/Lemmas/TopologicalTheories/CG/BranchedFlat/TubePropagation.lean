/-
Total branching along a connected flat surface.
-/
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.FlatTubes
import Canon.TopManifold.Boundary

/-!
# Total branching propagates

If in a covering of the complement of a flat surface a point over a punctured tube is joined to
its translate, then so is a point over every smaller punctured tube inside it: deform the big one
into the small one and lift.  So along a connected surface total branching at one point is total
branching everywhere.

## Main results

* `FarTopology.CG.exists_joinedIn_of_tube`: inside one tube.
* `FarTopology.CG.isTotallyBranched_of_isPreconnected`: along a connected surface.
* `FarTopology.CG.IsTotallyBranched.exists_joinedIn_boundary`: in the boundary.
-/

open Set Metric Topology Filter TopManifold unitInterval

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X] {Z : Set X} {E : Type} [TopologicalSpace E]
  {p : E → ↥Zᶜ} {T : E ≃ₜ E}

/-- A deformation carries a path to a translate to another one. -/
theorem exists_joinedIn_of_deformation (hp : IsCoveringMap p) (hT : ∀ a, p (T a) = p a)
    {W W' : Set ↥Zᶜ} (H : C(I × ↥W, ↥Zᶜ)) (hH0 : ∀ w, H (0, w) = w) (hH1 : ∀ w, H (1, w) ∈ W')
    {e : E} (he : JoinedIn (p ⁻¹' W) e (T e)) : ∃ e', JoinedIn (p ⁻¹' W') e' (T e') := by
  obtain ⟨γ, hγ⟩ := he
  let G : C(I × I, ↥Zᶜ) := H.comp
    ⟨fun q => (q.1, ⟨p (γ q.2), hγ q.2⟩), continuous_fst.prodMk
      ((hp.continuous.comp (γ.continuous.comp continuous_snd)).subtype_mk _)⟩
  have hG0 : ∀ t, G (0, t) = p ((γ : C(I, E)) t) := fun t => hH0 _
  let L := hp.liftHomotopy G (γ : C(I, E)) hG0
  have hL : ∀ q, p (L q) = G q := fun q => congrFun (hp.liftHomotopy_lifts G _ hG0) q
  have hL0 : ∀ t, L (0, t) = γ t := fun t => hp.liftHomotopy_zero G _ hG0 t
  have key : (fun s => L (s, 1)) = fun s => T (L (s, 0)) := by
    refine hp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun s => ?_) 0 ?_
    · show p (L (s, 1)) = p (T (L (s, 0)))
      rw [hT, hL, hL]
      show H (s, ⟨p (γ 1), hγ 1⟩) = H (s, ⟨p (γ 0), hγ 0⟩)
      simp only [γ.source, γ.target, hT]
    · show L (0, 1) = T (L (0, 0))
      rw [hL0, hL0, γ.source, γ.target]
  refine ⟨L (1, 0), ⟨⟨fun t => L (1, t), by fun_prop⟩, rfl, congrFun key 1⟩, fun t => ?_⟩
  show p (L (1, t)) ∈ W'
  rw [hL]
  exact hH1 _

/-- **Inside one tube.**  A path to a translate over a punctured tube gives one over every
neighbourhood of a point of its middle, inside the fibre of the tube at that point. -/
theorem exists_joinedIn_of_tube (hp : IsCoveringMap p) (hT : ∀ a, p (T a) = p a) {A : Type}
    [TopologicalSpace A] [ContractibleSpace A] {r : ℝ} (hr : 0 < r)
    {ι : A × ↥(ball (0 : ℂ) r) → X} (hι : IsOpenEmbedding ι)
    (hZ : ∀ y, ι y ∈ Z ↔ (y.2 : ℂ) = 0) {e : E}
    (he : JoinedIn (p ⁻¹' (Subtype.val ⁻¹' range ι)) e (T e)) {x : A × ↥(ball (0 : ℂ) r)}
    (hxZ : ι x ∈ Z) {U : Set X} (hU : U ∈ 𝓝 (ι x)) :
    ∃ e', JoinedIn (p ⁻¹' (Subtype.val ⁻¹' (U ∩ ι '' {y | y.1 = x.1}))) e' (T e') := by
  obtain ⟨a, v⟩ := x
  have hv : (v : ℂ) = 0 := (hZ _).1 hxZ
  -- a small disc over `a`
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ w : ↥(ball (0 : ℂ) r), ‖(w : ℂ)‖ < ε → ι (a, w) ∈ U := by
    have h : (fun w : ↥(ball (0 : ℂ) r) => ι (a, w)) ⁻¹' U ∈ 𝓝 v :=
      (hι.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 h
    refine ⟨ε, hε, fun w hw => hεU ?_⟩
    rw [mem_ball, Subtype.dist_eq, hv, dist_zero_right]
    exact hw
  set δ : ℝ := min 1 (ε / r)
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hr)
  -- the contraction of the first factor to `a`
  obtain ⟨c, ⟨K⟩⟩ := id_nullhomotopic A
  let P : Path c a := PathConnectedSpace.somePath c a
  let K' : ContinuousMap.Homotopy (ContinuousMap.id A) (ContinuousMap.const A a) := K.trans
    { toFun := fun q => P q.1
      continuous_toFun := P.continuous.comp continuous_fst
      map_zero_left := fun _ => P.source
      map_one_left := fun _ => P.target }
  let scale : I → ℝ := fun s => 1 - (s : ℝ) * (1 - δ)
  have hscale : ∀ s, 0 < scale s ∧ scale s ≤ 1 := fun s => by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 := s.2.1
    have h3 := s.2.2
    exact ⟨by simp only [scale]; nlinarith, by simp only [scale]; nlinarith⟩
  let θ := hι.isEmbedding.toHomeomorph
  let W : Set ↥Zᶜ := Subtype.val ⁻¹' range ι
  let θ' : C(↥W, A × ↥(ball (0 : ℂ) r)) := ⟨fun w => θ.symm ⟨w.1.1, w.2⟩,
    θ.symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  have hθ : ∀ w : ↥W, ι (θ' w) = w.1.1 := fun w =>
    congrArg Subtype.val (θ.apply_symm_apply ⟨w.1.1, w.2⟩)
  have hne : ∀ w : ↥W, ((θ' w).2 : ℂ) ≠ 0 := fun w h => w.1.2 (hθ w ▸ (hZ _).2 h)
  let F : I × ↥W → A × ↥(ball (0 : ℂ) r) := fun q => (K' (q.1, (θ' q.2).1),
    ⟨(scale q.1 : ℂ) * (θ' q.2).2, mem_ball_zero_iff.2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hscale q.1).1.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hscale q.1).2)
        (mem_ball_zero_iff.1 (θ' q.2).2.2))⟩)
  have hF : Continuous F := by
    refine (K'.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp (θ'.continuous.comp continuous_snd)))).prodMk ?_
    refine Continuous.subtype_mk ?_ _
    simp only [scale]
    fun_prop
  have hFZ : ∀ q, ι (F q) ∉ Z := fun q h => by
    have h1 : (scale q.1 : ℂ) * (θ' q.2).2 = 0 := (hZ _).1 h
    exact hne q.2 ((mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 (hscale q.1).1.ne'))
  refine exists_joinedIn_of_deformation hp hT (W := W)
    ⟨fun q => ⟨ι (F q), hFZ q⟩, (hι.continuous.comp hF).subtype_mk _⟩ (fun w => ?_) (fun w => ?_) he
  · refine Subtype.ext ((congrArg ι (Prod.ext ?_ (Subtype.ext ?_))).trans (hθ w))
    · exact K'.apply_zero _
    · show ((1 - ((0 : I) : ℝ) * (1 - δ) : ℝ) : ℂ) * _ = _
      simp
  · show ι (F (1, w)) ∈ U ∩ ι '' {y | y.1 = a}
    refine ⟨?_, mem_image_of_mem ι (K'.apply_one _)⟩
    rw [show F (1, w) = (a, (F (1, w)).2) from Prod.ext (K'.apply_one _) rfl]
    refine hεU _ ?_
    show ‖((1 - ((1 : I) : ℝ) * (1 - δ) : ℝ) : ℂ) * (θ' w).2‖ < ε
    rw [Icc.coe_one, one_mul, sub_sub_cancel, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    calc δ * ‖((θ' w).2 : ℂ)‖ < δ * r :=
          mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 (θ' w).2.2) hδ
      _ ≤ ε / r * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
      _ = ε := div_mul_cancel₀ ε hr.ne'

/-- **Along a connected surface.**  A covering of the complement of a connected surface, flat
inside and at the boundary, is totally branched if it is so at one point. -/
theorem isTotallyBranched_of_isPreconnected (hp : IsCoveringMap p) (hT : ∀ a, p (T a) = p a)
    (htrans : ∀ a b, p a = p b → ∃ k : ℤ, (T ^ k) a = b)
    (hflat : ∀ z ∈ Z, HasFlatChartAt 4 2 Z z ∨ HasBoundaryChartAt 4 2 Z z)
    (hZ : IsPreconnected Z) {z₀ : X} (hz₀ : z₀ ∈ Z)
    (hgood : ∀ U ∈ 𝓝 z₀, ∃ e, JoinedIn (p ⁻¹' (Subtype.val ⁻¹' U)) e (T e)) :
    IsTotallyBranched p T := by
  let G : ↥Z → Prop := fun z =>
    ∀ U ∈ 𝓝 (z : X), ∃ e, JoinedIn (p ⁻¹' (Subtype.val ⁻¹' U)) e (T e)
  have hloc : IsLocallyConstant G := by
    rw [IsLocallyConstant.iff_exists_open]
    intro z
    obtain ⟨V, hVo, hzV, hV⟩ : ∃ V, IsOpen V ∧ (z : X) ∈ V ∧ ∀ x ∈ V, x ∈ Z →
        ∀ y ∈ V, y ∈ Z → (∀ U ∈ 𝓝 x, ∃ e, JoinedIn (p ⁻¹' (Subtype.val ⁻¹' U)) e (T e)) →
          ∀ U ∈ 𝓝 y, ∃ e, JoinedIn (p ⁻¹' (Subtype.val ⁻¹' U)) e (T e) := by
      rcases hflat z z.2 with ⟨Φ, hx, hΦ⟩ | ⟨-, Φ, hx, -, hΦ⟩
      · obtain ⟨b, r, hr, ι, -, hι, -, hι0, hιZ, -⟩ := exists_tube planeTubeCoordinates
          planeTubeCoordinates_mem_coordPlane Φ hx hΦ z.2 Filter.univ_mem
        have : ContractibleSpace ↥(ball b r) :=
          (convex_ball b r).contractibleSpace ⟨b, mem_ball_self hr⟩
        refine ⟨range ι, hι.isOpen_range, ⟨_, hι0⟩, fun x hxι _ y hy hyZ h U hU => ?_⟩
        obtain ⟨e, he⟩ := h _ (hι.isOpen_range.mem_nhds hxι)
        obtain ⟨w, rfl⟩ := hy
        obtain ⟨e', he'⟩ := exists_joinedIn_of_tube hp hT hr hι hιZ he hyZ hU
        exact ⟨e', he'.mono (preimage_mono (preimage_mono inter_subset_left))⟩
      · obtain ⟨b, r, hr, ι, -, hι, -, hι0, hιZ, -⟩ := exists_tube halfPlaneTubeCoordinates
          (P := {y | y.1 ∈ coordPlane 4 2}) halfPlaneTubeCoordinates_mem_coordPlane Φ hx hΦ z.2
          Filter.univ_mem
        have : ContractibleSpace ↥(ball b r) := (contractible_ball_subtype
          (convex_halfSpace_ge (LinearMap.isLinear (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0)) 0) b hr).1
        refine ⟨range ι, hι.isOpen_range, ⟨_, hι0⟩, fun x hxι _ y hy hyZ h U hU => ?_⟩
        obtain ⟨e, he⟩ := h _ (hι.isOpen_range.mem_nhds hxι)
        obtain ⟨w, rfl⟩ := hy
        obtain ⟨e', he'⟩ := exists_joinedIn_of_tube hp hT hr hι hιZ he hyZ hU
        exact ⟨e', he'.mono (preimage_mono (preimage_mono inter_subset_left))⟩
    refine ⟨Subtype.val ⁻¹' V, hVo.preimage continuous_subtype_val, hzV, fun y hy => ?_⟩
    exact propext ⟨hV y hy y.2 z hzV z.2, hV z hzV z.2 y hy y.2⟩
  have : PreconnectedSpace ↥Z := isPreconnected_iff_preconnectedSpace.1 hZ
  refine ⟨hT, htrans, fun x hx => ?_⟩
  show G ⟨x, hx⟩
  rw [hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨z₀, hz₀⟩]
  exact hgood

/-- **In the boundary.**  Near a point of the branch set on the boundary some point is joined
to its translate over the boundary. -/
theorem IsTotallyBranched.exists_joinedIn_boundary (h : IsTotallyBranched p T)
    (hp : IsCoveringMap p) {z : X} (hz : z ∈ Z) (hb : HasBoundaryChartAt 4 2 Z z) {U : Set X}
    (hU : U ∈ 𝓝 z) :
    ∃ e, JoinedIn (p ⁻¹' (Subtype.val ⁻¹' (U ∩ boundary 4 X))) e (T e) := by
  obtain ⟨-, Φ, hx, hx0, hΦ⟩ := hb
  obtain ⟨b, r, hr, ι, hb', hι, -, hι0, hιZ, hιΦ⟩ := exists_tube halfPlaneTubeCoordinates
    (P := {y | y.1 ∈ coordPlane 4 2}) halfPlaneTubeCoordinates_mem_coordPlane Φ hx hΦ hz
    Filter.univ_mem
  have : ContractibleSpace ↥(ball b r) := (contractible_ball_subtype
    (convex_halfSpace_ge (LinearMap.isLinear (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0)) 0) b hr).1
  obtain ⟨e, he⟩ := h.2.2 z hz (range ι) (hι.isOpen_range.mem_nhds ⟨_, hι0⟩)
  obtain ⟨e', he'⟩ := exists_joinedIn_of_tube hp h.1 hr hι hιZ he (hι0.symm ▸ hz)
    (hι0.symm ▸ hU)
  refine ⟨e', he'.mono (preimage_mono (preimage_mono (inter_subset_inter_right U ?_)))⟩
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨Φ, (hιΦ y).1, ?_⟩
  rw [(hιΦ y).2, halfPlaneTubeCoordinates_apply_zero,
    show ((y.1 : ↥(ball b r)) : ↥{a : EuclideanSpace ℝ (Fin 2) | 0 ≤ a 0}) = b from
      congrArg Subtype.val hy, ← halfPlaneTubeCoordinates_apply_zero (b, 0), ← hb']
  exact hx0

end FarTopology.CG
