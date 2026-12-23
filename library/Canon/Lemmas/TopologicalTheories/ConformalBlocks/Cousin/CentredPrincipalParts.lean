/-
Principal parts at one of the points which carry the bounded poles.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.FamilyPrincipalParts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Estimates
import Canon.Lemmas.Manifold.FiniteSetChart

/-!
# Principal parts at one of the given points

Coordinate families at a fixed point can be centred there.  So the functions with one high pole
exist also at one of the given points, even when it is the only one of its component: an auxiliary
point takes its place among the given points, and the poles of bounded order at that point are
removed by finitely many functions with one pole there.

## Main results

* `FarTopology.ConformalBlocks.IsCoordinateFamilyNear.exists_centred`: centred coordinates.
* `FarTopology.ConformalBlocks.eventually_exists_principalParts_bound_at`: the functions.
-/

noncomputable section

open Set Filter Metric BordismB
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- A pole of order `a` written with the larger order `N`. -/
theorem inv_pow_mul_pow_sub_mul {w : ℂ} (hw : w ≠ 0) {a N : ℕ} (h : a ≤ N) (v : ℂ) :
    (w ^ N)⁻¹ * (w ^ (N - a) * v) = (w ^ a)⁻¹ * v := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc]
  field_simp

variable {P : Type*} [TopologicalSpace P] {S : BordismB.ClosedOrientedManifold 2}
  {C : P → ComplexStructure S} {s₀ : P}

/-- Coordinates at a fixed point less their values there form a coordinate family. -/
theorem IsCoordinateFamilyNear.exists_centred {ζ : P → OpenPartialHomeomorph S.carrier ℂ}
    (hζ : IsCoordinateFamilyNear C s₀ ζ) {y : S.carrier} (hy : y ∈ (ζ s₀).source) :
    ∃ ζ', IsCoordinateFamilyNear C s₀ ζ' ∧
      ∀ᶠ s in 𝓝 s₀, y ∈ (ζ' s).source ∧ ζ' s y = 0 := by
  have hK : ∀ O, IsOpen O → ζ s₀ y ∈ O →
      ∀ᶠ s in 𝓝 s₀, y ∈ (ζ s).source ∧ ζ s y ∈ O := fun O hO hyO =>
    (hζ.eventually_apply {y} isCompact_singleton (singleton_subset_iff.2 hy) O hO
      (by simpa using hyO)).mono fun s hs => ⟨hs.1 rfl, hs.2 (mem_image_of_mem _ rfl)⟩
  have hball : ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, dist (ζ s y) (ζ s₀ y) < ε := fun ε hε =>
    (hK (ball (ζ s₀ y) ε) isOpen_ball (mem_ball_self hε)).mono fun s hs => hs.2
  have hsymm : ∀ a w : ℂ, (Homeomorph.addRight (-a)).symm w = w + a := fun a w =>
    (Homeomorph.addRight (-a)).injective (by simp [add_assoc])
  refine ⟨fun s => ζ s ≫ₕ (Homeomorph.addRight (-(ζ s y))).toOpenPartialHomeomorph,
    ⟨hζ.mem_maximalAtlas.mono fun s hs => StructureGroupoid.trans_mem_maximalAtlas hs
      (addRight_mem_contDiffGroupoid ω _), fun K hKc hKt O hO hKO => ?_,
    fun K hKc hKs O hO hKO => ?_⟩, ?_⟩
  · obtain ⟨ε, hε, hsub⟩ := (hKc.image (continuous_id.add (continuous_const (y := ζ s₀ y)))
      ).exists_cthickening_subset_open ((ζ s₀).isOpen_inter_preimage_symm hO) (by
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨by simpa [hsymm] using (hKt hw).2,
          by simpa [hsymm] using hKO (mem_image_of_mem _ hw)⟩)
    filter_upwards [hζ.eventually_symm _ (hKc.image
        (continuous_id.add (continuous_const (y := ζ s₀ y)))).cthickening
        (hsub.trans inter_subset_left) O hO (image_subset_iff.2 (hsub.trans inter_subset_right)),
      hball ε hε] with s hs hd
    have hmem : ∀ w ∈ K, w + ζ s y ∈
        cthickening ε ((fun w : ℂ => w + ζ s₀ y) '' K) := fun w hw =>
      mem_cthickening_of_dist_le _ (w + ζ s₀ y) ε _ (mem_image_of_mem _ hw)
        (by rw [dist_add_left]; exact hd.le)
    refine ⟨fun w hw => ⟨mem_univ _, by simpa [hsymm] using hs.1 (hmem w hw)⟩, image_subset_iff.2
      fun w hw => ?_⟩
    simpa [hsymm] using hs.2 (mem_image_of_mem _ (hmem w hw))
  · have hKi := hKc.image_of_continuousOn ((ζ s₀).continuousOn.mono fun z hz => (hKs hz).1)
    obtain ⟨ε, hε, hsub⟩ := hKi.exists_thickening_subset_open
      (hO.preimage (continuous_id.sub (continuous_const (y := ζ s₀ y)))) (by
        rintro _ ⟨z, hz, rfl⟩
        simpa [sub_eq_add_neg] using hKO (mem_image_of_mem _ hz))
    filter_upwards [hζ.eventually_apply K hKc (fun z hz => (hKs hz).1)
        (thickening (ε / 2) (ζ s₀ '' K)) isOpen_thickening (self_subset_thickening (half_pos hε) _),
      hball (ε / 2) (half_pos hε)] with s hs hd
    refine ⟨fun z hz => ⟨hs.1 hz, mem_univ _⟩, image_subset_iff.2 fun z hz => ?_⟩
    obtain ⟨u, hu, hzu⟩ := mem_thickening_iff.1 (hs.2 (mem_image_of_mem _ hz))
    have h : ζ s z - ζ s y + ζ s₀ y ∈ thickening ε (ζ s₀ '' K) := by
      refine mem_thickening_iff.2 ⟨u, hu, ?_⟩
      calc dist (ζ s z - ζ s y + ζ s₀ y) u
          ≤ dist (ζ s z - ζ s y + ζ s₀ y) (ζ s z) + dist (ζ s z) u := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          refine add_lt_add ?_ hzu
          rw [dist_eq_norm, show ζ s z - ζ s y + ζ s₀ y - ζ s z = -(ζ s y - ζ s₀ y) by ring,
            norm_neg, ← dist_eq_norm]
          exact hd
        _ = ε := add_halves ε
    simpa [sub_eq_add_neg] using hsub h
  · exact (hK univ isOpen_univ (mem_univ _)).mono fun s hs =>
      ⟨⟨hs.1, mem_univ _⟩, by simp⟩

/-- Near a point of the domain the other points are reached by nonzero values of a coordinate
centred at it. -/
theorem tendsto_nhdsNE_of_apply_eq_zero {X : Type*} [TopologicalSpace X]
    {ζ : OpenPartialHomeomorph X ℂ} {y : X} (hy : y ∈ ζ.source) (hy0 : ζ y = 0) :
    Tendsto ζ (𝓝[≠] y) (𝓝[≠] (0 : ℂ)) ∧ Tendsto ζ.symm (𝓝[≠] (0 : ℂ)) (𝓝[≠] y) := by
  have h0 : (0 : ℂ) ∈ ζ.target := hy0 ▸ ζ.map_source hy
  have hs : ζ.symm 0 = y := by rw [← hy0, ζ.left_inv hy]
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨hy0 ▸ (ζ.continuousAt hy).tendsto.mono_left
    nhdsWithin_le_nhds, ?_⟩, tendsto_nhdsWithin_iff.2 ⟨hs ▸
      (ζ.continuousAt_symm h0).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩⟩
  · filter_upwards [nhdsWithin_le_nhds (ζ.open_source.mem_nhds hy), self_mem_nhdsWithin]
      with z hz (hzy : z ≠ y) h
    exact hzy (ζ.injOn hz hy (h.trans hy0.symm))
  · filter_upwards [nhdsWithin_le_nhds (ζ.open_target.mem_nhds h0), self_mem_nhdsWithin]
      with w hw (hw0 : w ≠ 0) h
    exact hw0 (ζ.symm.injOn hw h0 ((show ζ.symm w = y from h).trans hs.symm))

/-- **Principal parts at one of the given points.**  With fixed points `x j` on every component
and coordinate families `η j` there, one `n`, one `M` and one `R` serve for every parameter near
`s₀` and every `k`: a function holomorphic for `C s` off the points is at most `M R ^ k` on `K`,
and is at the points `η ^ (-n)` times a holomorphic function, plus `η ^ (-k)` at the point `x l`. -/
theorem eventually_exists_principalParts_bound_at
    (hC : ∀ y : S.carrier, ∃ ζ, IsCoordinateFamilyNear C s₀ ζ ∧ y ∈ (ζ s₀).source)
    {κ : Type*} [Finite κ] [DecidableEq κ] {x : κ → S.carrier} (hxi : Function.Injective x)
    (hx : ∀ y, ∃ j, x j ∈ connectedComponent y)
    {η : κ → P → OpenPartialHomeomorph S.carrier ℂ} (hη : ∀ j, IsCoordinateFamilyNear C s₀ (η j))
    (hηx : ∀ j, ∀ᶠ s in 𝓝 s₀, x j ∈ (η j s).source ∧ η j s (x j) = 0) (l : κ)
    {K : Set S.carrier} (hK : IsCompact K) (hKx : ∀ j, x j ∉ K) :
    ∃ (n : ℕ) (M R : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ ∀ᶠ s in 𝓝 s₀, ∀ k : ℕ, ∃ g : S.carrier → ℂ,
      (∀ y, (∀ j, x j ≠ y) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (C s).Curve) g y) ∧
      (∀ j, j ≠ l → ∃ h, AnalyticAt ℂ h 0 ∧
        g ∘ (η j s).symm =ᶠ[𝓝[≠] 0] fun w => (w ^ n)⁻¹ * h w) ∧
      (∃ h, AnalyticAt ℂ h 0 ∧
        g ∘ (η l s).symm =ᶠ[𝓝[≠] 0] fun w => (w ^ k)⁻¹ + (w ^ n)⁻¹ * h w) ∧
      ∀ y ∈ K, ‖g y‖ ≤ M * R ^ k := by
  classical
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace ℂ (C s₀).Curve
  obtain ⟨hls, hl0⟩ := (hηx l).self_of_nhds
  -- the auxiliary point
  obtain ⟨w₁, ⟨hw₁c, hw₁x⟩, hw₁ne⟩ : ∃ w : ℂ,
      ((η l s₀).symm w ∈ connectedComponent (x l) ∩ Kᶜ ∧
        (η l s₀).symm w ∈ (x '' {j | j ≠ l})ᶜ) ∧ (η l s₀).symm w ∈ ({x l}ᶜ : Set _) :=
    ((tendsto_nhdsNE_of_apply_eq_zero hls hl0).2.eventually
      (((Filter.eventually_of_mem (inter_mem (isOpen_connectedComponent.mem_nhds
        mem_connectedComponent) (hK.isClosed.isOpen_compl.mem_nhds (hKx l))) fun _ h => h).and
        ((toFinite (x '' {j | j ≠ l})).isClosed.isOpen_compl.mem_nhds
          fun ⟨j, hj, hjl⟩ => hj (hxi hjl))).filter_mono nhdsWithin_le_nhds
        |>.and self_mem_nhdsWithin)).exists
  set y := (η l s₀).symm w₁
  have hxy : ∀ j, x j ≠ y := fun j h => by
    rcases eq_or_ne j l with rfl | hj
    exacts [hw₁ne h.symm, hw₁x ⟨j, hj, h⟩]
  obtain ⟨ζ₀, hζ₀, hy₀⟩ := hC y
  obtain ⟨ζ, hζ, hζy⟩ := hζ₀.exists_centred hy₀
  obtain ⟨hys, hy0⟩ := hζy.self_of_nhds
  have hy0t : (0 : ℂ) ∈ (ζ s₀).target := hy0 ▸ (ζ s₀).map_source hys
  have hys0 : (ζ s₀).symm 0 = y := by rw [← hy0, (ζ s₀).left_inv hys]
  -- its disc, free of the points
  obtain ⟨ε, hε, hεsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem ((ζ s₀).open_target.mem_nhds hy0t)
      (((ζ s₀).continuousAt_symm hy0t).preimage_mem_nhds
        ((finite_range x).isClosed.isOpen_compl.mem_nhds (by
          rw [hys0]; rintro ⟨j, hj⟩; exact hxy j hj))))
  obtain ⟨L, hL, hsL, hLp⟩ := exists_compact_between ((isCompact_sphere (0 : ℂ) ε
    ).image_of_continuousOn ((ζ s₀).continuousOn_symm.mono fun w hw =>
      (hεsub (sphere_subset_closedBall hw)).1))
    ((finite_range x).union (finite_singleton y)).isClosed.isOpen_compl (by
      rintro _ ⟨w, hw, rfl⟩ (h | h)
      · exact (hεsub (sphere_subset_closedBall hw)).2 h
      · have h0 := (ζ s₀).symm.injOn (hεsub (sphere_subset_closedBall hw)).1 hy0t
          (h.trans hys0.symm)
        rw [h0, mem_sphere, dist_self] at hw
        exact hε.ne hw)
  have hxL : ∀ j, x j ∉ K ∪ L := fun j h => h.elim (hKx j) fun h => hLp h (Or.inl ⟨j, rfl⟩)
  have hyL : y ∉ K ∪ L := fun h => h.elim hw₁c.2 fun h => hLp h (Or.inr rfl)
  -- the auxiliary point among the others
  set x' := Function.update x l y
  have hx'l : x' l = y := Function.update_self ..
  have hx'ne : ∀ j, j ≠ l → x' j = x j := fun j hj => Function.update_of_ne hj ..
  have hx'i : Function.Injective x' := fun i j h => by
    rcases eq_or_ne i l with rfl | hi <;> rcases eq_or_ne j i with rfl | hj
    · rfl
    · rw [hx'l, hx'ne j hj] at h
      exact absurd h.symm (hxy j)
    · rfl
    · rcases eq_or_ne j l with rfl | hjl
      · rw [hx'l, hx'ne i hi] at h
        exact absurd h (hxy i)
      · rw [hx'ne i hi, hx'ne j hjl] at h
        exact hxi h
  have hx'c : ∀ z, ∃ j, x' j ∈ connectedComponent z := fun z => by
    obtain ⟨j, hj⟩ := hx z
    refine ⟨j, ?_⟩
    rcases eq_or_ne j l with rfl | hjl
    · rw [hx'l, connectedComponent_eq hj]
      exact hw₁c.1
    · rwa [hx'ne j hjl]
  set η' := Function.update η l ζ
  have hη'l : η' l = ζ := Function.update_self ..
  have hη'ne : ∀ j, j ≠ l → η' j = η j := fun j hj => Function.update_of_ne hj ..
  have hl0' : (0 : ℂ) ∈ (η l s₀).target := hl0 ▸ (η l s₀).map_source hls
  have hls0 : (η l s₀).symm 0 = x l := by rw [← hl0, (η l s₀).left_inv hls]
  have hxlx' : ∀ j, x' j ≠ x l := fun j => by
    rcases eq_or_ne j l with rfl | hj
    · rw [hx'l]
      exact (hxy j).symm
    · rw [hx'ne j hj]
      exact hxi.ne hj
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem ((η l s₀).open_target.mem_nhds hl0')
      (((η l s₀).continuousAt_symm hl0').preimage_mem_nhds
        ((finite_range x').isClosed.isOpen_compl.mem_nhds (by
          rw [hls0]; rintro ⟨j, hj⟩; exact hxlx' j hj))))
  obtain ⟨n₁, M₁, R₁, hM₁, hR₁, hev₁⟩ := eventually_exists_principalParts_bound hC hx'i hx'c
    (η := η') (fun j => by
      rcases eq_or_ne j l with rfl | hj
      exacts [hη'l ▸ hζ, hη'ne j hj ▸ hη j])
    (fun j => by
      rcases eq_or_ne j l with rfl | hj
      · simpa only [hη'l, hx'l] using hζy
      · simpa only [hη'ne j hj, hx'ne j hj] using hηx j)
    (p := x l) hxlx' (hη l) (hηx l) hr (fun w hw => (hrsub hw).1)
    (fun j => by rintro ⟨w, hw, hwj⟩; exact (hrsub hw).2 ⟨j, hwj.symm⟩)
    (hK.union hL) (hxL l) fun j => by
      rcases eq_or_ne j l with rfl | hj
      exacts [hx'l ▸ hyL, hx'ne j hj ▸ hxL j]
  obtain ⟨n₂, M₂, R₂, hM₂, hR₂, hev₂⟩ := eventually_exists_principalParts_bound hC hxi hx hη hηx
    (p := y) hxy hζ hζy hε (fun w hw => (hεsub hw).1)
    (fun j => by rintro ⟨w, hw, hwj⟩; exact (hεsub hw).2 ⟨j, hwj.symm⟩) hK hw₁c.2 hKx
  set B : ℝ := ∑ i ∈ Finset.range n₁, ε ^ (i + 1) * (M₂ * R₂ ^ (i + 1))
  refine ⟨max n₁ n₂, M₁ * (1 + B), R₁,
    mul_nonneg hM₁ (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => by positivity)), hR₁, ?_⟩
  filter_upwards [hev₁, hev₂, hζy, eventually_all.2 hηx, hζ.mem_maximalAtlas,
    hζ.eventually_symm _ (isCompact_closedBall (0 : ℂ) ε) (fun w hw => (hεsub hw).1) (range x)ᶜ
      (finite_range x).isClosed.isOpen_compl (image_subset_iff.2 fun w hw => (hεsub hw).2),
    hζ.eventually_symm _ (isCompact_sphere (0 : ℂ) ε)
      (fun w hw => (hεsub (sphere_subset_closedBall hw)).1) (interior L) isOpen_interior hsL]
    with s hg hG ⟨hyss, hys₀⟩ hxs hζm ⟨hεt, hεx⟩ ⟨_, hεL⟩ k
  obtain ⟨g, hgd, hgη, ⟨hgl, hgla, hgleq, -⟩, hgK⟩ := hg k
  choose G hGd hGη hGy hGK using fun i : ℕ => hG (i + 1)
  choose hGa hGan hGaeq using hGy
  have hsy : (ζ s).symm 0 = y := by rw [← hys₀, (ζ s).left_inv hyss]
  have hyt : (0 : ℂ) ∈ (ζ s).target := hys₀ ▸ (ζ s).map_source hyss
  -- the expansion at the auxiliary point
  obtain ⟨hy', hy'a, hy'eq⟩ := hgη l
  rw [hη'l] at hy'eq
  obtain ⟨dy, hdy, hdy0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt hy'a
  set d : LaurentSeries ℂ := HahnSeries.single (-(n₁ : ℤ)) (1 : ℂ) * dy
  have hd : d.IsExpansionAtZero (g ∘ (ζ s).symm) :=
    ((LaurentSeries.isExpansionAtZero_monomial (-(n₁ : ℤ)) (1 : ℂ)).mul_series hdy
      ).of_eventuallyEq (by
        filter_upwards [hy'eq] with w hw
        rw [hw]
        simp [zpow_neg])
  have hd0 : ∀ j < -(n₁ : ℤ), d.coeff j = 0 := fun j hj => by
    rw [HahnSeries.coeff_single_mul, one_mul]
    exact hdy0 _ (by omega)
  have hdb : ∀ i : ℕ, ‖d.coeff (-((i + 1 : ℕ) : ℤ))‖ ≤ M₁ * R₁ ^ k * ε ^ (i + 1) := fun i => by
    refine (hd.norm_coeff_le (B := M₁ * R₁ ^ k) hε (fun w hw hw0 => ?_) (fun w hw => ?_)
      _).trans_eq ?_
    · have hwx : ∀ j, x j ≠ (ζ s).symm w := fun j h => hεx ⟨w, hw, rfl⟩ ⟨j, h⟩
      refine mdifferentiableAt_iff_differentiableAt.1 ((hgd _ (hwx l).symm fun j h => ?_).comp w
        (((contMDiffOn_symm_of_mem_maximalAtlas hζm).mdifferentiableOn (by simp) w
          (hεt hw)).mdifferentiableAt ((ζ s).open_target.mem_nhds (hεt hw))))
      rcases eq_or_ne j l with rfl | hj
      · rw [hx'l, ← hsy] at h
        exact hw0 ((ζ s).symm.injOn hyt (hεt hw) h).symm
      · rw [hx'ne j hj] at h
        exact hwx j h
    · exact hgK _ (Or.inr (interior_subset (hεL ⟨w, hw, rfl⟩)))
    · rw [neg_neg, zpow_natCast]
  set c : ℕ → ℂ := fun i => d.coeff (-((i + 1 : ℕ) : ℤ))
  set f₀ : S.carrier → ℂ := fun z => g z - ∑ i ∈ Finset.range n₁, c i * G i z
  -- the poles at the auxiliary point cancel
  choose e he he0 using fun i => LaurentSeries.exists_isExpansionAtZero_of_analyticAt
    ((hGan i).differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hε)))
  set D : LaurentSeries ℂ := d - ∑ i ∈ Finset.range n₁,
    c i • (HahnSeries.single (-((i + 1 : ℕ) : ℤ)) (1 : ℂ) + e i)
  have hD : D.IsExpansionAtZero (f₀ ∘ (ζ s).symm) := by
    have h1 := hd.add_series ((LaurentSeries.isExpansionAtZero_sum_smul (Finset.range n₁) c _ _
      fun i _ => (LaurentSeries.isExpansionAtZero_monomial (-((i + 1 : ℕ) : ℤ)) (1 : ℂ)).add_series
        (he i)).smul_series (-1 : ℂ))
    rw [show D = d + (-1 : ℂ) • ∑ i ∈ Finset.range n₁,
        c i • (HahnSeries.single (-((i + 1 : ℕ) : ℤ)) (1 : ℂ) + e i) by
      ext j; simp [D, sub_eq_add_neg]]
    refine h1.of_eventuallyEq ?_
    filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ) hε), self_mem_nhdsWithin]
      with w hw (hw0 : w ≠ 0)
    simp only [f₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, neg_one_mul,
      ← sub_eq_add_neg]
    refine congrArg (fun v => g ((ζ s).symm w) - v) (Finset.sum_congr rfl fun i _ => ?_)
    rw [(hGaeq i).1 w hw hw0, zpow_neg, zpow_natCast, one_mul]
  have hD0 : ∀ j < (0 : ℤ), D.coeff j = 0 := fun j hj => by
    simp only [D, HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul,
      HahnSeries.coeff_add, he0 _ j hj, add_zero]
    rcases lt_or_ge j (-(n₁ : ℤ)) with h | h
    · rw [hd0 j h, Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        rw [HahnSeries.coeff_single_of_ne (by omega), mul_zero], sub_zero]
    · rw [Finset.sum_eq_single_of_mem ((-j).toNat - 1) (Finset.mem_range.2 (by omega)) fun i _ hi =>
        by rw [HahnSeries.coeff_single_of_ne (by omega), mul_zero],
        show -((((-j).toNat - 1) + 1 : ℕ) : ℤ) = j by omega, HahnSeries.coeff_single_same, mul_one,
        sub_eq_zero]
      simp only [c]
      rw [show -((((-j).toNat - 1) + 1 : ℕ) : ℤ) = j by omega]
  obtain ⟨A, hA, hfA, -⟩ := hD.exists_eq_zpow_mul (N := 0) hD0
  set f : S.carrier → ℂ := Function.update f₀ y (A 0)
  have hfne : ∀ z, z ≠ y → f z = f₀ z := fun z hz => Function.update_of_ne hz ..
  refine ⟨f, fun z hz => ?_, fun j hj => ?_, ?_, fun z hz => ?_⟩
  · -- holomorphic off the given points
    by_cases hzy : z = y
    · subst hzy
      refine ((mdifferentiableAt_iff_differentiableAt.2 (hys₀ ▸ hA.differentiableAt)).comp
        (M := (C s).Curve) y (((contMDiffOn_of_mem_maximalAtlas hζm).mdifferentiableOn (by simp) y
          hyss).mdifferentiableAt ((ζ s).open_source.mem_nhds hyss))).congr_of_eventuallyEq ?_
      have h := (tendsto_nhdsNE_of_apply_eq_zero hyss hys₀).1.eventually hfA
      rw [eventually_nhdsWithin_iff] at h
      filter_upwards [h, (ζ s).open_source.mem_nhds hyss] with z hz hzs
      by_cases hzy : z = y
      · rw [hzy]
        show f y = A (ζ s y)
        rw [hys₀]
        exact Function.update_self ..
      · have h' := hz hzy
        rw [Function.comp_apply, (ζ s).left_inv hzs, zpow_zero, one_mul] at h'
        rw [hfne z hzy, h']
        rfl
    · have hev : f =ᶠ[𝓝 z] f₀ := by
        filter_upwards [isOpen_ne.mem_nhds hzy] with v hv
        exact hfne v hv
      refine MDifferentiableAt.congr_of_eventuallyEq (M := (C s).Curve) ?_ hev
      have hg' := hgd z (hz l).symm fun j => by
        rcases eq_or_ne j l with rfl | hj
        · rw [hx'l]; exact Ne.symm hzy
        · rw [hx'ne j hj]; exact hz j
      have hsum : ∀ t : Finset ℕ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (C s).Curve)
          (fun v => ∑ i ∈ t, c i * G i v) z := fun t => by
        induction t using Finset.induction_on with
        | empty => simpa using mdifferentiableAt_const
        | insert i t hi ih =>
          simp only [Finset.sum_insert hi]
          exact ((hGd i z hzy hz).const_smul (c i)).add ih
      exact hg'.sub (hsum _)
  · -- the poles of bounded order
    obtain ⟨hj₁, hja, hjeq⟩ := hgη j
    rw [hη'ne j hj] at hjeq
    choose H hH hHeq using fun i => hGη i j
    refine ⟨fun w => w ^ (max n₁ n₂ - n₁) * hj₁ w -
        ∑ i ∈ Finset.range n₁, c i * (w ^ (max n₁ n₂ - n₂) * H i w),
      ((analyticAt_id.pow _).mul hja).sub (Finset.analyticAt_fun_sum _ fun i _ =>
        analyticAt_const.mul ((analyticAt_id.pow _).mul (hH i))), ?_⟩
    filter_upwards [hjeq, (Finset.range n₁).eventually_all.2 fun i _ => hHeq i,
      (tendsto_nhdsNE_of_apply_eq_zero (hxs j).1 (hxs j).2).2.eventually
        (nhdsWithin_le_nhds (isOpen_ne.mem_nhds (hxy j))), self_mem_nhdsWithin]
      with w hw hwG hwy (hw0 : w ≠ 0)
    simp only [Function.comp_apply] at hw hwG hwy ⊢
    rw [hfne _ hwy]
    simp only [f₀]
    rw [hw, mul_sub, Finset.mul_sum, inv_pow_mul_pow_sub_mul hw0 (le_max_left _ _)]
    refine congrArg (fun v => _ - v) (Finset.sum_congr rfl fun i hi => ?_)
    rw [hwG i hi, mul_left_comm ((w ^ max n₁ n₂)⁻¹), inv_pow_mul_pow_sub_mul hw0 (le_max_right _ _)]
  · choose H hH hHeq using fun i => hGη i l
    refine ⟨fun w => w ^ max n₁ n₂ * hgl w -
        ∑ i ∈ Finset.range n₁, c i * (w ^ (max n₁ n₂ - n₂) * H i w),
      ((analyticAt_id.pow _).mul (hgla.differentiableOn.analyticAt
        (isOpen_ball.mem_nhds (mem_ball_self hr)))).sub (Finset.analyticAt_fun_sum _ fun i _ =>
          analyticAt_const.mul ((analyticAt_id.pow _).mul (hH i))), ?_⟩
    filter_upwards [(Finset.range n₁).eventually_all.2 fun i _ => hHeq i,
      (tendsto_nhdsNE_of_apply_eq_zero (hxs l).1 (hxs l).2).2.eventually
        (nhdsWithin_le_nhds (isOpen_ne.mem_nhds (hxy l))),
      nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
      with w hwG hwy hwr (hw0 : w ≠ 0)
    simp only [Function.comp_apply] at hwG hwy ⊢
    rw [hfne _ hwy]
    simp only [f₀]
    rw [hgleq w hwr hw0, mul_sub, Finset.mul_sum, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hw0), one_mul, add_sub_assoc]
    refine congrArg (fun v => _ + (_ - v)) (Finset.sum_congr rfl fun i hi => ?_)
    rw [hwG i hi, mul_left_comm ((w ^ max n₁ n₂)⁻¹), inv_pow_mul_pow_sub_mul hw0 (le_max_right _ _)]
  · have hzy : z ≠ y := fun h => hw₁c.2 (h ▸ hz)
    rw [hfne z hzy]
    refine (norm_sub_le _ _).trans ((add_le_add (hgK z (Or.inl hz))
      (norm_sum_le_of_le _ fun i _ => (norm_mul _ _).trans_le
        (mul_le_mul (hdb i) (hGK i z hz) (norm_nonneg _) (by positivity)))).trans_eq ?_)
    simp only [B, Finset.mul_sum, mul_add, add_mul, mul_one, Finset.sum_mul]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => by ring)

end FarTopology.ConformalBlocks

end
