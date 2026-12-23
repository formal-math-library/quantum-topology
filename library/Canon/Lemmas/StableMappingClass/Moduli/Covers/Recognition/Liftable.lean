/-
The points where a cover can be inverted along converging curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.ChartOrder
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Lift

/-!
# Liftable points

Let curves converge to nodal data by maps `h a`, and functions `G a` with simple poles at points
`q a` tending to the poles of `f` converge to `f` through these maps, uniformly on compact sets
away from the special points and the poles.  Then `G a`, read in following coordinates, converges
uniformly, at a pole after inversion, so `f` can be inverted along the curves at its simple poles
and at the points where it is not ramified.

## Main results

* `StableMappingClass.Moduli.IsCoordinateLimit.tendstoUniformlyOn_comp_symm`
* `StableMappingClass.Moduli.isLiftablePoint_of_converges`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α : Type*} {Y : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {l : Filter α} {h : ∀ a, X → Y a}
  {f : X → ℂ} {G : ∀ a, Y a → ℂ}

/-- A function followed by converging functions on a set is followed by them in following
coordinates, uniformly on compact sets over the inner half disc. -/
theorem IsCoordinateLimit.tendstoUniformlyOn_comp_symm {z : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {r : ℝ} {φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ} (hz : IsCoordinateLimit l h z c r φ)
    {Ω : Set X} (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hconv : ∀ K, IsCompact K → K ⊆ Ω → TendstoUniformlyOn (fun a x => G a (h a x)) f l K)
    {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ ball c (r / 2)) (hKΩ : z.symm '' K ⊆ Ω) :
    TendstoUniformlyOn (fun a => G a ∘ (φ a).symm) (f ∘ z.symm) l K := by
  have hS : IsOpen (ball c r ∩ z.symm ⁻¹' Ω) :=
    (z.continuousOn_symm.mono (ball_subset_closedBall.trans hz.subset_target)).isOpen_inter_preimage
      isOpen_ball hΩ
  obtain ⟨δ, hδ, hδS⟩ := hK.exists_cthickening_subset_open hS fun w hw =>
    ⟨ball_subset_ball (by linarith [hz.pos]) (hKr hw), hKΩ ⟨w, hw, rfl⟩⟩
  set L := cthickening δ K
  have hL : IsCompact L := hK.cthickening
  have hLc : ContinuousOn (f ∘ z.symm) L := hf.comp (z.continuousOn_symm.mono fun w hw =>
    hz.subset_target (ball_subset_closedBall (hδS hw).1)) fun w hw => (hδS hw).2
  have hKL : K ⊆ L := self_subset_cthickening K
  refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
  obtain ⟨η, hη, hηe⟩ := Metric.uniformContinuousOn_iff.1
    (hL.uniformContinuousOn_of_continuous hLc) (e / 2) (half_pos he)
  filter_upwards [hz.eventually_chart,
    Metric.tendstoUniformlyOn_iff.1 hz.tendsto (min η δ) (lt_min hη hδ),
    Metric.tendstoUniformlyOn_iff.1 (hconv (z.symm '' L) (hL.image_of_continuousOn
      (z.continuousOn_symm.mono fun w hw => hz.subset_target
        (ball_subset_closedBall (hδS hw).1))) (by rintro _ ⟨w, hw, rfl⟩; exact (hδS hw).2))
      (e / 2) (half_pos he)] with a ha hclose hG w hw
  obtain ⟨-, -, htgt, himg⟩ := ha
  obtain ⟨_, ⟨v, hv, rfl⟩, hvw⟩ := himg (mem_image_of_mem _ (hKr hw))
  have h1 : dist v w < min η δ := by
    have := hclose v hv
    rwa [id, hvw, (φ a).right_inv (htgt (hKr hw))] at this
  have hvL : v ∈ L := mem_cthickening_of_dist_le v w δ K hw (h1.le.trans (min_le_right _ _))
  have h2 := hηe w (hKL hw) v hvL (by rw [dist_comm]; exact h1.trans_le (min_le_left _ _))
  have h3 := hG _ ⟨v, hvL, rfl⟩
  change dist (f (z.symm w)) (G a ((φ a).symm w)) < e
  rw [← hvw]
  calc dist (f (z.symm w)) (G a (h a (z.symm v)))
      ≤ dist (f (z.symm w)) (f (z.symm v)) + dist (f (z.symm v)) (G a (h a (z.symm v))) :=
        dist_triangle _ _ _
    _ < e / 2 + e / 2 := add_lt_add h2 h3
    _ = e := add_halves e

variable [RiemannSurface X] [∀ a, IsManifold 𝓘(ℂ) ω (Y a)] {κ : Type*}
  {κ' : α → Type*} {node : κ → X × X} {nodeY : ∀ a, κ' a → Y a × Y a} {B : Set X}
  {P : Finset X}

/-- **The cover can be inverted along the curves** at a simple pole, where `f` is set to `0`, and
at a point where it is holomorphic and unramified, off the special points. -/
theorem isLiftablePoint_of_converges (H : IsCurveLimit l node nodeY h B)
    (hPB : Disjoint (P : Set X) B) (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hpole : ∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ))
    (hf0 : ∀ p ∈ P, f p = 0)
    {q : ∀ a, P → Y a} (hq : IsPoleFamily l h ((↑) : P → X) q)
    (hG : ∀ a, G a ∈ polarFunctions (nodeY a) (q a))
    (hconv : ∀ K, IsCompact K → Disjoint K (B ∪ P) →
      TendstoUniformlyOn (fun a x => G a (h a x)) f l K) {x : X} (hx : x ∉ B)
    (hreg : x ∈ P ∨ RiemannSurface.order (fun v => f v - f x) x = ((1 : ℤ) : WithTop ℤ)) :
    IsLiftablePoint l h f G x := by
  classical
  set Ω : Set X := (B ∪ P)ᶜ
  have hΩ : IsOpen Ω := (H.finite_special.union P.finite_toSet).isClosed.isOpen_compl
  have hfΩ : ContinuousOn f Ω := fun v hv =>
    (hhol v fun hP => hv (Or.inr hP)).continuousAt.continuousWithinAt
  have hconv' : ∀ K, IsCompact K → K ⊆ Ω →
      TendstoUniformlyOn (fun a v => G a (h a v)) f l K := fun K hK hKΩ =>
    hconv K hK (disjoint_left.2 fun v hv => hKΩ hv)
  have hW : (B ∪ (↑(P.erase x) : Set X))ᶜ ∈ 𝓝 x :=
    (H.finite_special.union (P.erase x).finite_toSet).isClosed.isOpen_compl.mem_nhds
      (by simp [hx])
  obtain ⟨z, r₀, φ, hxz, hz₀, hsub⟩ := H.exists_coordinates_subset hx hW
  have hzat := hz₀.mem_atlas
  set c := z x with hc
  have hzc : z.symm c = x := z.left_inv hxz
  -- off the centre the disc avoids the poles and the special points
  have hoff : ∀ w ∈ closedBall c r₀, w ≠ c → z.symm w ∈ Ω := fun w hw hne hB => by
    have h1 := hsub ⟨w, hw, rfl⟩
    simp only [mem_compl_iff, mem_union, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe,
      mem_singleton_iff, not_or, not_and, not_not] at h1
    rcases hB with hB | hB
    · exact h1.1 hB
    · exact hne (by rw [hc, ← h1.2 hB, z.right_inv (hz₀.subset_target hw)])
  have hana : ∀ w ∈ closedBall c r₀, z.symm w ∈ Ω → AnalyticAt ℂ (f ∘ z.symm) w := by
    intro w hw hwΩ
    have hwt := hz₀.subset_target hw
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [z.open_target.mem_nhds hwt,
      (z.continuousAt_symm hwt).eventually_mem (hΩ.mem_nhds hwΩ)] with v hv hvΩ
    exact mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) v
      (hhol _ fun hP => hvΩ (Or.inr hP))
      (((contMDiffOn_symm_of_mem_maximalAtlas hzat).mdifferentiableOn (n := ω) (by simp) v
        hv).mdifferentiableAt (z.open_target.mem_nhds hv)))
  set Z : Set X := z.symm '' closedBall c r₀
  have hZ : IsCompact Z :=
    (isCompact_closedBall c r₀).image_of_continuousOn (z.continuousOn_symm.mono hz₀.subset_target)
  have hZB : Disjoint Z B := disjoint_left.2 fun v hv hB => hsub hv (Or.inl hB)
  -- small compact neighbourhoods of the other poles
  have := ChartedSpace.locallyCompactSpace ℂ X
  have hcpt : ∀ i : P, (i : X) ≠ x → ∃ C ∈ 𝓝 (i : X), C ⊆ (Z ∪ B)ᶜ ∧ IsCompact C := fun i hi =>
    local_compact_nhds ((hZ.isClosed.union H.finite_special.isClosed).isOpen_compl.mem_nhds
      (not_or.2 ⟨fun hiZ => hsub hiZ (Or.inr (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hi, i.2⟩))),
        disjoint_left.1 hPB i.2⟩))
  choose! C hC hCZ hCc using hcpt
  set K₀ : Set X := Z ∪ ⋃ i ∈ {i : P | (i : X) ≠ x}, C i
  have hK₀ : IsCompact K₀ :=
    hZ.union ((Set.toFinite _).isCompact_biUnion fun i hi => hCc i hi)
  have hK₀B : Disjoint K₀ B := disjoint_union_left.2
    ⟨hZB, disjoint_left.2 fun v hv hB => by
      obtain ⟨i, hi, hvi⟩ := mem_iUnion₂.1 hv
      exact hCZ i hi hvi (Or.inr hB)⟩
  -- in a following disc the only pole is that which tends to the centre
  have hpoles : ∀ᶠ a in l, ∀ w ∈ ball c (r₀ / 2), ∀ i, (φ a).symm w = q a i → (i : X) = x := by
    filter_upwards [hz₀.eventually_chart, H.eventually_injOn K₀ hK₀ hK₀B,
      eventually_all.2 fun i : {i : P // (i : X) ≠ x} => hq i _ (hC i i.2)]
      with a ha hinj hqa w hw i hi
    by_contra hix
    obtain ⟨_, ⟨v, hv, rfl⟩, hvw⟩ := ha.2.2.2 (mem_image_of_mem _ hw)
    obtain ⟨u, hu, huq⟩ := hqa ⟨i, hix⟩
    have hvu : z.symm v = u := hinj.1 (Or.inl ⟨v, ball_subset_closedBall hv, rfl⟩)
      (Or.inr (mem_iUnion₂.2 ⟨i, hix, hu⟩)) (hvw.trans (hi.trans huq.symm))
    exact hCZ i hix hu (Or.inl ⟨v, ball_subset_closedBall hv, hvu⟩)
  rcases em (x ∈ P) with hxP | hxP
  · -- a pole: the numerators converge by the maximum principle
    have hord := hpole x hxP
    rw [order_eq_meromorphicOrderAt_of_mem_atlas f hzat hxz] at hord
    have hmer : MeromorphicAt (f ∘ z.symm) c :=
      meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hord]; simp)
    obtain ⟨g, hg, hg0, hgf⟩ := (meromorphicOrderAt_eq_int_iff hmer).1 hord
    obtain ⟨e, he, hgball⟩ := nhds_basis_closedBall.mem_iff.1 (show
      {w | AnalyticAt ℂ g w ∧ g w ≠ 0 ∧ (w ≠ c → f (z.symm w) = g w / (w - c))} ∈ 𝓝 c from by
        filter_upwards [hg.eventually_analyticAt, hg.continuousAt.eventually_ne hg0,
          eventually_nhdsWithin_iff.1 hgf] with w h1 h2 h3
        refine ⟨h1, h2, fun hne => ?_⟩
        rw [← Function.comp_apply (f := f), h3 hne, zpow_neg_one, smul_eq_mul, inv_mul_eq_div])
    set r := min r₀ e
    have hr : 0 < r := lt_min hz₀.pos he
    have hz := hz₀.mono hr (min_le_left _ _)
    have hball : closedBall c r ⊆ closedBall c r₀ := closedBall_subset_closedBall (min_le_left _ _)
    have hgd : ∀ w ∈ closedBall c r, AnalyticAt ℂ g w ∧ g w ≠ 0 ∧
        (w ≠ c → f (z.symm w) = g w / (w - c)) :=
      fun w hw => hgball (closedBall_subset_closedBall (min_le_right _ _) hw)
    set b : α → ℂ := fun a => φ a (q a ⟨x, hxP⟩)
    have hqx : ∀ δ > 0, ∀ᶠ a in l, ∃ v ∈ ball c (min δ r), h a (z.symm v) = q a ⟨x, hxP⟩ :=
      fun δ hδ => (hq ⟨x, hxP⟩ (z.symm '' ball c (min δ r))
        ((z.isOpen_image_symm_of_subset_target isOpen_ball ((ball_subset_ball (min_le_right _ _)
          ).trans (ball_subset_closedBall.trans hz.subset_target))).mem_nhds
            ⟨c, mem_ball_self (lt_min hδ hr), hzc⟩)).mono fun a ha => by
        obtain ⟨_, ⟨v, hv, rfl⟩, hvq⟩ := ha
        exact ⟨v, hv, hvq⟩
    have hb : Tendsto b l (𝓝 c) := Metric.tendsto_nhds.2 fun δ hδ => by
      filter_upwards [hqx (δ / 2) (half_pos hδ),
        Metric.tendstoUniformlyOn_iff.1 hz.tendsto (δ / 2) (half_pos hδ)] with a ha hu
      obtain ⟨v, hv, hvq⟩ := ha
      have h1 := hu v (ball_subset_ball (min_le_right _ _) hv)
      rw [id, hvq, dist_comm] at h1
      linarith [dist_triangle (b a) v c, mem_ball.1 hv, min_le_left (δ / 2) r,
        show dist (b a) v < δ / 2 from h1]
    have hH : ∀ᶠ a in l, ∃ N : ℂ → ℂ, DifferentiableOn ℂ N (ball c (r / 2)) ∧
        G a ((φ a).symm (b a)) = 0 ∧ ∀ w ∈ ball c (r / 2), w ≠ b a →
          G a ((φ a).symm w) = N w / (w - b a) := by
      filter_upwards [hz.eventually_chart, hpoles, hqx r hr,
        hb.eventually (ball_mem_nhds c (half_pos hr))] with a ha hp hqa hba
      have hhx : q a ⟨x, hxP⟩ ∈ (φ a).source := by
        obtain ⟨v, hv, hvq⟩ := hqa
        exact hvq ▸ ha.2.1 (ball_subset_ball (min_le_right _ _) hv)
      obtain ⟨N, hN, hNeq⟩ := polarFunctions.exists_eq_div (hG a) ha.1 (j := ⟨x, hxP⟩) hhx
        (U := ball c (r / 2)) isOpen_ball hba ha.2.2.1 fun w hw hne hrg => hne (by
          obtain ⟨i, hi⟩ := hrg
          have := hp w (ball_subset_ball (by linarith [min_le_left r₀ e]) hw) i hi.symm
          change w = φ a (q a ⟨x, hxP⟩)
          rw [← show i = ⟨x, hxP⟩ from Subtype.ext this, hi, (φ a).right_inv (ha.2.2.1 hw)])
      exact ⟨N, hN, (congrArg (G a) ((φ a).left_inv hhx)).trans ((hG a).2.1 ⟨x, hxP⟩), hNeq⟩
    choose! N hN using fun a (ha : ∃ N : ℂ → ℂ, DifferentiableOn ℂ N (ball c (r / 2)) ∧
        G a ((φ a).symm (b a)) = 0 ∧ ∀ w ∈ ball c (r / 2), w ≠ b a →
          G a ((φ a).symm w) = N w / (w - b a)) => ha
    have hq : r / 4 < r / 2 := by linarith
    have hsph : TendstoUniformlyOn (fun a => G a ∘ (φ a).symm) (f ∘ z.symm) l (sphere c (r / 4)) :=
      hz.tendstoUniformlyOn_comp_symm hΩ hfΩ hconv' (isCompact_sphere c _)
        (sphere_subset_closedBall.trans (closedBall_subset_ball hq)) (by
          rintro _ ⟨w, hw, rfl⟩
          refine hoff w (hball (closedBall_subset_closedBall (by linarith)
            (sphere_subset_closedBall hw))) (ne_of_mem_sphere hw (by linarith)))
    -- the numerators tend to that of the limit
    have hNlim : TendstoUniformlyOn N g l (closedBall c (r / 4)) := by
      refine Metric.tendstoUniformlyOn_iff.2 fun e' he' => ?_
      obtain ⟨M, hM⟩ := (isCompact_sphere c (r / 4)).exists_bound_of_continuousOn
        (hfΩ.comp (z.continuousOn_symm.mono fun w hw => hz.subset_target
          (closedBall_subset_closedBall (by linarith) (sphere_subset_closedBall hw)))
          (fun w hw => hoff w (hball (closedBall_subset_closedBall (by linarith)
            (sphere_subset_closedBall hw))) (ne_of_mem_sphere hw (by linarith))))
      have hδ : 0 < min (r / 8) (e' / (4 * (|M| + 1))) := lt_min (by linarith) (by positivity)
      filter_upwards [hH, Metric.tendstoUniformlyOn_iff.1 hsph (e' / (4 * (r + 1))) (by positivity),
        hb.eventually (ball_mem_nhds c hδ)] with a ha hGa hba w hw
      obtain ⟨hNd, -, hNeq⟩ := hN a ha
      rw [dist_eq_norm] at hba
      rw [dist_eq_norm, norm_sub_rev]
      refine lt_of_le_of_lt ?_ (half_lt_self he')
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball c (r / 4))
        (f := fun w => N a w - g w) isBounded_ball
        (DifferentiableOn.diffContOnCl ?_) (fun v hv => ?_) (by
          rwa [closure_ball c (by linarith : r / 4 ≠ 0)])
      · have hsub2 : closure (ball c (r / 4)) ⊆ ball c (r / 2) :=
          closure_ball_subset_closedBall.trans (closedBall_subset_ball hq)
        exact (hNd.mono hsub2).sub fun v hv => (hgd v (closedBall_subset_closedBall (by linarith)
          (closure_ball_subset_closedBall hv))).1.differentiableAt.differentiableWithinAt
      · have hv' : v ∈ sphere c (r / 4) := frontier_ball_subset_sphere hv
        have hvc : ‖v - c‖ = r / 4 := mem_sphere_iff_norm.1 hv'
        have hlt : ‖b a - c‖ < r / 8 := hba.trans_le (min_le_left _ _)
        have hvb : v ≠ b a := fun he2 => by rw [← he2] at hlt; linarith
        have hvc' : v ≠ c := ne_of_mem_sphere hv' (by linarith)
        have hgv := (hgd v (closedBall_subset_closedBall (by linarith)
          (sphere_subset_closedBall hv'))).2.2 hvc'
        have e1 := hNeq v (sphere_subset_closedBall.trans (closedBall_subset_ball hq) hv') hvb
        rw [eq_div_iff (sub_ne_zero.2 hvb)] at e1
        rw [eq_div_iff (sub_ne_zero.2 hvc')] at hgv
        have hclose := hGa v hv'
        rw [dist_eq_norm, norm_sub_rev] at hclose
        simp only [Function.comp_apply] at hclose
        have hMv : ‖f (z.symm v)‖ ≤ |M| := (hM v hv').trans (le_abs_self M)
        rw [← e1, ← hgv, show G a ((φ a).symm v) * (v - b a) - f (z.symm v) * (v - c) =
          (G a ((φ a).symm v) - f (z.symm v)) * (v - b a) + f (z.symm v) * (c - b a) by ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_sub_rev c]
        have h1 : ‖v - b a‖ ≤ r + 1 := by
          have := norm_sub_le_norm_sub_add_norm_sub v c (b a)
          rw [norm_sub_rev c (b a)] at this
          linarith
        have h2 : ‖b a - c‖ ≤ e' / (4 * (|M| + 1)) := (hba.trans_le (min_le_right _ _)).le
        calc ‖G a ((φ a).symm v) - f (z.symm v)‖ * ‖v - b a‖ + ‖f (z.symm v)‖ * ‖b a - c‖
            ≤ e' / (4 * (r + 1)) * (r + 1) + (|M| + 1) * (e' / (4 * (|M| + 1))) :=
              add_le_add (mul_le_mul hclose.le h1 (norm_nonneg _) (by positivity))
                (mul_le_mul (hMv.trans (by linarith)) h2 (norm_nonneg _) (by positivity))
          _ = e' / 2 := by field_simp; ring
    have hr2 : 0 < r / 2 := half_pos hr
    have hq' : r / 2 / 2 = r / 4 := by ring
    have hgc : ContinuousOn g (closedBall c (r / 4)) := fun w hw =>
      (hgd w (closedBall_subset_closedBall (by linarith) hw)).1.continuousAt.continuousWithinAt
    obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_closedBall c (r / 4)).exists_isMinOn
      ⟨c, mem_closedBall_self (by linarith)⟩ hgc.norm
    have hm0 : 0 < ‖g w₀‖ :=
      norm_pos_iff.2 (hgd w₀ (closedBall_subset_closedBall (by linarith) hw₀)).2.1
    have hlow : ∀ᶠ a in l, ∀ w ∈ closedBall c (r / 4), ‖g w₀‖ / 2 < ‖N a w‖ := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hNlim _ (half_pos hm0)] with a ha w hw
      have h1 := ha w hw
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (g w) (N a w)
      have h3 : ‖g w₀‖ ≤ ‖g w‖ := hmin hw
      linarith
    -- the inverse of the functions on the curves
    have hform : ∀ᶠ a in l, ∀ w ∈ ball c (r / 4),
        (G a ((φ a).symm w))⁻¹ = (w - b a) / N a w := by
      filter_upwards [hH] with a ha w hw
      obtain ⟨-, h0, hNeq⟩ := hN a ha
      rcases eq_or_ne w (b a) with rfl | hne
      · simp [h0]
      · rw [hNeq w (ball_subset_ball hq.le hw) hne, inv_div]
    have hlimform : ∀ w ∈ ball c (r / 2), (f (z.symm w))⁻¹ = (w - c) / g w := fun w hw => by
      rcases eq_or_ne w c with rfl | hne
      · simp [hzc, hf0 x hxP]
      · rw [(hgd w (closedBall_subset_closedBall (by linarith)
          (ball_subset_closedBall hw))).2.2 hne, inv_div]
    refine ⟨z, r / 2, φ, (·⁻¹), hxz, hz.mono hr2 (by linarith), inv_injective, ?_, ?_, ?_, ?_⟩
    · refine DifferentiableOn.congr ?_ hlimform
      exact fun w hw => ((differentiableAt_id.sub_const c).div
        (hgd w (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw))
          ).1.differentiableAt (hgd w (closedBall_subset_closedBall (by linarith)
            (ball_subset_closedBall hw))).2.1).differentiableWithinAt
    · have hev : ((·⁻¹) ∘ f ∘ z.symm) =ᶠ[𝓝 c] fun w => (w - c) / g w :=
        eventually_of_mem (ball_mem_nhds c hr2) hlimform
      have hg' := hgd c (mem_closedBall_self hr.le)
      rw [hev.deriv_eq, ((hasDerivAt_id' c).sub_const c |>.fun_div
        hg'.1.differentiableAt.hasDerivAt hg'.2.1).deriv]
      simp [hg'.2.1]
    · rw [hq']
      filter_upwards [hH, hform, hlow] with a ha hfa hla
      refine DifferentiableOn.congr ?_ hfa
      refine (differentiableOn_id.sub (differentiableOn_const _)).div
        ((hN a ha).1.mono (ball_subset_ball hq.le)) fun w hw => ?_
      exact norm_pos_iff.1 ((half_pos hm0).trans (hla w (ball_subset_closedBall hw)))
    · rw [hq']
      refine Metric.tendstoUniformlyOn_iff.2 fun e' he' => ?_
      set m := ‖g w₀‖
      have hδ : 0 < e' * m ^ 2 / (4 * (m + r + 1)) := by positivity
      filter_upwards [hform, hlow, Metric.tendstoUniformlyOn_iff.1 hNlim _ hδ,
        hb.eventually (ball_mem_nhds c hδ)] with a hfa hla hNa hba w hw
      have hw' := ball_subset_closedBall hw
      have hgm : m ≤ ‖g w‖ := hmin hw'
      have hg0' : g w ≠ 0 := norm_pos_iff.1 (hm0.trans_le hgm)
      have hN0 : N a w ≠ 0 := norm_pos_iff.1 ((half_pos hm0).trans (hla w hw'))
      have h1 := hNa w hw'
      rw [dist_eq_norm] at h1
      rw [dist_eq_norm] at hba
      simp only [Function.comp_apply]
      rw [dist_eq_norm, hfa w hw, hlimform w (ball_subset_ball hq.le hw),
        show (w - c) / g w - (w - b a) / N a w =
          ((b a - c) * g w - (w - c) * (g w - N a w)) / (g w * N a w) by field_simp; ring,
        norm_div, norm_mul, div_lt_iff₀ (mul_pos (norm_pos_iff.2 hg0') (norm_pos_iff.2 hN0))]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_mul, norm_mul]
      have hwc : ‖w - c‖ ≤ r := by
        linarith [mem_closedBall_iff_norm.1 hw']
      set δ := e' * m ^ 2 / (4 * (m + r + 1))
      have hδm : δ * (m + r + 1) * 4 = e' * m ^ 2 := by simp only [δ]; field_simp
      have t1 : ‖b a - c‖ * ‖g w‖ ≤ δ * ‖g w‖ := mul_le_mul_of_nonneg_right hba.le (norm_nonneg _)
      have t2 : ‖w - c‖ * ‖g w - N a w‖ ≤ r * δ := mul_le_mul hwc h1.le (norm_nonneg _) hr.le
      have t3 : e' * (‖g w‖ * (m / 2)) ≤ e' * (‖g w‖ * ‖N a w‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hla w hw').le (norm_nonneg _)) he'.le
      have h5 : δ * (m + r) < e' * m * (m / 2) := by nlinarith
      have h6 : (δ * ‖g w‖ + r * δ) * m < e' * (‖g w‖ * (m / 2)) * m := calc
        (δ * ‖g w‖ + r * δ) * m ≤ δ * (m + r) * ‖g w‖ := by
          nlinarith [mul_le_mul_of_nonneg_left hgm (mul_nonneg hr.le hδ.le)]
        _ < e' * m * (m / 2) * ‖g w‖ := mul_lt_mul_of_pos_right h5 (hm0.trans_le hgm)
        _ = e' * (‖g w‖ * (m / 2)) * m := by ring
      linarith [lt_of_mul_lt_mul_right h6 hm0.le]
  · -- an unramified point
    have hxΩ : z.symm c ∈ Ω := by
      rw [hzc]
      exact not_or.2 ⟨hx, hxP⟩
    have hall : ∀ w ∈ closedBall c r₀, z.symm w ∈ Ω := fun w hw => by
      rcases eq_or_ne w c with rfl | hne
      exacts [hxΩ, hoff w hw hne]
    have hr0 := hz₀.pos
    have hz := hz₀.mono (half_pos hr0) (by linarith)
    have hball : closedBall c (r₀ / 2) ⊆ closedBall c r₀ :=
      closedBall_subset_closedBall (by linarith)
    refine ⟨z, r₀ / 2, φ, id, hxz, hz, Function.injective_id, ?_, ?_, ?_, ?_⟩
    · exact fun w hw => (hana w (hball (ball_subset_closedBall hw))
        (hall w (hball (ball_subset_closedBall hw)))).differentiableAt.differentiableWithinAt
    · exact deriv_comp_symm_ne_zero hzat hxz (hana c (mem_closedBall_self hr0.le) hxΩ)
        (hreg.resolve_left hxP)
    · filter_upwards [hz.eventually_chart, hpoles] with a ha hp
      exact polarFunctions.differentiableOn_comp_symm (hG a) ha.1 ha.2.2.1
        fun w hw hrg => by
          obtain ⟨i, hi⟩ := hrg
          exact hxP (hp w (ball_subset_ball (by linarith) hw) i hi.symm ▸ i.2)
    · exact (hz₀.tendstoUniformlyOn_comp_symm hΩ hfΩ hconv' (isCompact_closedBall c (r₀ / 4))
        (closedBall_subset_ball (by linarith))
        (by rintro _ ⟨w, hw, rfl⟩
            exact hall w (closedBall_subset_closedBall (by linarith) hw))).mono
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))

end StableMappingClass.Moduli
