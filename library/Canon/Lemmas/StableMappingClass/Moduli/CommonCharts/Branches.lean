/-
The branches of a node in coordinates `u v = t`.
-/
import Canon.Lemmas.RiemannSurface.DegreeOne
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarTestPoints
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Glued
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Plumbing

/-!
# Node coordinates

A nodal curve is mapped to a space `E`, so that just the two branches of each node are identified.
Two functions on a part of `E` are coordinates in which it is the curve `u v = t`.  If `t ≠ 0`, then
each of the functions is a coordinate on the curve, and if `t = 0`, then the functions are
coordinates on the two branches of a node.

## Main definitions

* `StableMappingClass.Moduli.IsNodeCoordinate`: the two functions.
* `StableMappingClass.Moduli.IsBranchChart`: the charts that they give.

## Main results

* `StableMappingClass.Moduli.IsNodeCoordinate.exists_isBranchChart`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- Near a zero of a holomorphic function that is not identically zero there are no others. -/
theorem eventually_ne_zero_of_mdifferentiableOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {O : Set X} {f : X → ℂ} (hO : IsOpen O)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f O) {x : X} (hx : x ∈ O) (hne : ¬ ∀ᶠ y in 𝓝 x, f y = 0) :
    ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := by
  set φ := chartAt ℂ x
  have hxs : x ∈ φ.source := mem_chart_source ℂ x
  have ha : AnalyticAt ℂ (f ∘ φ.symm) (φ x) :=
    RiemannSurface.DegreeOne.analyticAt_comp_symm hO hf x (φ.map_source hxs)
      (by rwa [φ.left_inv hxs])
  have hφ : ∀ᶠ y in 𝓝 x, y ∈ φ.source := φ.open_source.mem_nhds hxs
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · refine absurd ?_ hne
    filter_upwards [(φ.continuousAt hxs).eventually h0, hφ] with y hy hys
    simpa [φ.left_inv hys] using hy
  · have hmap : Tendsto φ (𝓝[≠] x) (𝓝[≠] φ x) :=
      tendsto_nhdsWithin_iff.2 ⟨(φ.continuousAt hxs).mono_left nhdsWithin_le_nhds,
        (eventually_nhdsWithin_of_eventually_nhds hφ).mp <| eventually_nhdsWithin_of_forall
          fun y hy hys he => hy (φ.injOn hys hxs he)⟩
    filter_upwards [hmap.eventually h0, eventually_nhdsWithin_of_eventually_nhds hφ] with y hy hys
    simpa [φ.left_inv hys] using hy

variable {g n : ℕ} {D : StableNodalCurve g n}

/-- A holomorphic function on a part of the normalisation of a nodal curve is injective if it takes
different values at all pairs of points of which one is no branch. -/
theorem injOn_of_notMem_branchSet {V : Set D.carrier} (hV : IsOpen V) {X : D.carrier → ℂ}
    (hX : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) X V)
    (h : ∀ x ∈ V, ∀ y ∈ V, X x = X y → x ∉ D.branchSet → x = y) : InjOn X V := by
  intro y hy y' hy' he
  by_contra hne
  have hS := finite_branchSet D
  have hm : ∀ z ∈ V, ∀ N ∈ 𝓝 z, X '' N ∈ 𝓝 (X z) := fun z hz N hN =>
    RiemannSurface.DegreeOne.nhds_le_map_nhds hV hX hz (fun hc => by
        obtain ⟨W, hWV, hW, hzW⟩ := _root_.mem_nhds_iff.1 (hc.and (hV.mem_nhds hz))
        obtain ⟨a, ha, haS⟩ := (dense_compl_of_finite hS).inter_open_nonempty W hW ⟨z, hzW⟩
        obtain ⟨b, hb, hbS⟩ :=
          (dense_compl_of_finite (finite_singleton a)).inter_open_nonempty W hW ⟨z, hzW⟩
        exact hbS (h a (hWV ha).2 b (hWV hb).2 ((hWV ha).1.trans (hWV hb).1.symm) haS).symm)
      (image_mem_map hN)
  obtain ⟨P, P', hP, hP', hyP, hyP', hd⟩ := t2_separation hne
  have hA := inter_mem (hm y hy _ ((hP.inter hV).mem_nhds ⟨hyP, hy⟩))
    (he ▸ hm y' hy' _ ((hP'.inter hV).mem_nhds ⟨hyP', hy'⟩))
  obtain ⟨_, ⟨⟨a, ha, rfl⟩, b, hb, hab⟩, hw⟩ :=
    ((infinite_of_mem_nhds _ hA).sdiff (hS.image X)).nonempty
  obtain rfl := h a ha.2 b hb.2 hab.symm fun h => hw (mem_image_of_mem X h)
  exact disjoint_left.1 hd ha.1 hb.1

variable {E : Type*} [TopologicalSpace E] {j : D.carrier → E}
  {O : Set E} {u : Bool → E → ℂ} {t : ℂ}

/-- The nodal curve `D` is mapped to `E` by `j`, which identifies just the two branches of each
node. The functions `u false` and `u true` on `O` are **node coordinates**: on them `O` is the part
of the curve `v false * v true = t` in a bidisc or larger, and where both are small one is near the
point where they vanish. -/
structure IsNodeCoordinate (j : D.carrier → E) (O : Set E) (u : Bool → E → ℂ) (t : ℂ) : Prop where
  continuous : Continuous j
  apply_eq_iff : ∀ x y, j x = j y ↔ D.toGlued x = D.toGlued y
  isOpen : IsOpen O
  mdifferentiableOn : ∀ β, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => u β (j y)) (j ⁻¹' O)
  mul_eq : ∀ y, j y ∈ O → u false (j y) * u true (j y) = t
  ext : ∀ y y', j y ∈ O → j y' ∈ O → (∀ β, u β (j y) = u β (j y')) → j y = j y'
  exists_eq : ∀ v : Bool → ℂ, (∀ β, ‖v β‖ ≤ 1) → v false * v true = t →
    ∃ y, j y ∈ O ∧ ∀ β, u β (j y) = v β
  eventually_mem : ∀ y, j y ∈ O → (∀ β, u β (j y) = 0) → ∀ N ∈ 𝓝 (j y), ∃ δ > 0,
    ∀ y', j y' ∈ O → (∀ β, ‖u β (j y')‖ < δ) → j y' ∈ N

/-- The charts `ψ β` of the nodal curve `D` are given by the node coordinates `u β`: if `t = 0` they
are charts at the two branches of a node. -/
structure IsBranchChart (j : D.carrier → E) (O : Set E) (u : Bool → E → ℂ) (t : ℂ)
    (ψ : Bool → OpenPartialHomeomorph D.carrier ℂ) : Prop where
  mem_atlas : ∀ β, ψ β ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.carrier
  apply_eq : ∀ β, ∀ y ∈ (ψ β).source, j y ∈ O ∧ ψ β y = u β (j y)
  mem_source : ∀ β y, j y ∈ O → u β (j y) ≠ 0 → y ∈ (ψ β).source
  mem_target : ∀ β w, ‖t‖ ≤ ‖w‖ → ‖w‖ ≤ 1 → w ∈ (ψ β).target
  mem_nodePairs : t = 0 → s((ψ false).symm 0, (ψ true).symm 0) ∈ D.nodePairs
  cover : ∀ y, j y ∈ O → ∃ β, y ∈ (ψ β).source

namespace IsNodeCoordinate

variable (h : IsNodeCoordinate j O u t)

include h

/-- The product of the coordinates is `t`. -/
theorem mul_not_eq (β : Bool) {y : D.carrier} (hy : j y ∈ O) : u β (j y) * u (!β) (j y) = t := by
  cases β
  exacts [h.mul_eq y hy, (mul_comm _ _).trans (h.mul_eq y hy)]

/-- A coordinate that does not vanish determines the point of `E`. -/
theorem eq_of_ne_zero {β : Bool} {y y' : D.carrier} (hy : j y ∈ O) (hy' : j y' ∈ O)
    (h0 : u β (j y) ≠ 0) (he : u β (j y) = u β (j y')) : j y = j y' := by
  refine h.ext y y' hy hy' fun β' => ?_
  obtain rfl | rfl : β' = β ∨ β' = !β := by cases β <;> cases β' <;> simp
  · exact he
  · refine mul_left_cancel₀ h0 ?_
    rw [h.mul_not_eq _ hy, he, h.mul_not_eq _ hy']

/-- The points where a coordinate does not vanish form an open set. -/
theorem isOpen_ne (β : Bool) : IsOpen {y | j y ∈ O ∧ u β (j y) ≠ 0} :=
  (h.mdifferentiableOn β).continuousOn.isOpen_inter_preimage (h.isOpen.preimage h.continuous)
    _root_.isOpen_ne

/-- **A coordinate is injective where it does not vanish.** -/
theorem injOn (β : Bool) : InjOn (fun y => u β (j y)) {y | j y ∈ O ∧ u β (j y) ≠ 0} :=
  injOn_of_notMem_branchSet (h.isOpen_ne β) ((h.mdifferentiableOn β).mono fun _ hy => hy.1)
    fun _ ha _ hb hab haS => eq_of_toGlued_eq haS ((h.apply_eq_iff _ _).1
      (h.eq_of_ne_zero ha.1 hb.1 ha.2 hab))

variable [T2Space E]

/-- If `t = 0`, then each coordinate vanishes at just one branch of the node. -/
theorem exists_eventually_ne (ht : t = 0) (β : Bool) :
    ∃ p, j p ∈ O ∧ (∀ β', u β' (j p) = 0) ∧ ∀ᶠ y in 𝓝[≠] p, u β (j y) ≠ 0 := by
  have := D.compactSpace
  obtain ⟨q, hqO, hq⟩ := h.exists_eq 0 (by simp) (by simp [ht])
  have hex : ∀ w : ℂ, ∃ y, ‖w‖ ≤ 1 → j y ∈ O ∧ u β (j y) = w ∧ u (!β) (j y) = 0 := by
    intro w
    by_cases hw : ‖w‖ ≤ 1
    · obtain ⟨y, hy, hyv⟩ := h.exists_eq (fun β' => if β' = β then w else 0)
        (fun β' => by split_ifs <;> simp [hw]) (by cases β <;> simp [ht])
      exact ⟨y, fun _ => ⟨hy, by simp [hyv], by simp [hyv]⟩⟩
    · exact ⟨q, fun h => absurd h hw⟩
  choose y hy using hex
  have hsmall : ∀ δ > 0, ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖w‖ < δ ∧ ‖w‖ ≤ 1 ∧ w ≠ 0 := fun δ hδ => by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hδ),
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds 0 one_pos)] with w h1 h2 h3
    exact ⟨mem_ball_zero_iff.1 h2, mem_closedBall_zero_iff.1 h3, h1⟩
  obtain ⟨p, hp⟩ := exists_clusterPt_of_compactSpace (map y (𝓝[≠] 0))
  have hlim : Tendsto (fun w => j (y w)) (𝓝[≠] 0) (𝓝 (j q)) := fun N hN => by
    obtain ⟨δ, hδ, hδN⟩ := h.eventually_mem q hqO hq N hN
    refine mem_map.2 ((hsmall δ hδ).mono fun w hw => hδN _ (hy w hw.2.1).1 fun β' => ?_)
    obtain rfl | rfl : β' = β ∨ β' = !β := by cases β <;> cases β' <;> simp
    · exact (hy w hw.2.1).2.1.symm ▸ hw.1
    · rw [(hy w hw.2.1).2.2, norm_zero]
      exact hδ
  have hpq : j p = j q := by
    by_contra hne
    obtain ⟨N, N', hN, hN', hpN, hqN', hd⟩ := t2_separation hne
    obtain ⟨_, h1, w, h2, rfl⟩ := clusterPt_iff_nonempty.1 hp ((hN.preimage h.continuous).mem_nhds
      hpN) (image_mem_map (hlim (hN'.mem_nhds hqN')))
    exact disjoint_left.1 hd h1 h2
  have hpO : j p ∈ O := hpq ▸ hqO
  refine ⟨p, hpO, fun β' => hpq ▸ hq β', eventually_ne_zero_of_mdifferentiableOn
    (h.isOpen.preimage h.continuous) (h.mdifferentiableOn β) hpO fun h0 => ?_⟩
  obtain ⟨_, h1, w, ⟨-, hw, hw0⟩, rfl⟩ :=
    clusterPt_iff_nonempty.1 hp h0 (image_mem_map (hsmall 1 one_pos))
  exact hw0 ((hy w hw).2.1.symm.trans h1)

/-- **Node coordinates are coordinates** of the curve. -/
theorem exists_isBranchChart (ht : ‖t‖ ≤ 1) : ∃ ψ, IsBranchChart j O u t ψ := by
  have key : ∀ β, ∃ V : Set D.carrier, IsOpen V ∧ V ⊆ j ⁻¹' O ∧ V.Nonempty ∧
      {y | j y ∈ O ∧ u β (j y) ≠ 0} ⊆ V ∧ InjOn (fun y => u β (j y)) V ∧
      (t = 0 → ∃ p ∈ V, (∀ β', u β' (j p) = 0) ∧ ∀ᶠ y in 𝓝[≠] p, u β (j y) ≠ 0) := by
    intro β
    by_cases h0 : t = 0
    · obtain ⟨p, hpO, hp, hev⟩ := h.exists_eventually_ne h0 β
      refine ⟨insert p {y | j y ∈ O ∧ u β (j y) ≠ 0}, ?_, ?_, insert_nonempty _ _,
        subset_insert _ _, ?_, fun _ => ⟨p, mem_insert _ _, hp, hev⟩⟩
      · refine isOpen_iff_mem_nhds.2 ?_
        rintro y (rfl | hy)
        · refine insert_mem_nhds_iff.2 ?_
          filter_upwards [hev, mem_nhdsWithin_of_mem_nhds
            ((h.isOpen.preimage h.continuous).mem_nhds hpO)] with y h1 h2 using ⟨h2, h1⟩
        · exact mem_of_superset ((h.isOpen_ne β).mem_nhds hy) (subset_insert _ _)
      · rintro y (rfl | hy)
        exacts [hpO, hy.1]
      · rintro y (rfl | hy) y' (rfl | hy') he
        exacts [rfl, absurd (he.symm.trans (hp β)) hy'.2, absurd (he.trans (hp β)) hy.2,
          h.injOn β hy hy' he]
    · obtain ⟨y, hy, hyv⟩ := h.exists_eq (fun β' => if β' = β then 1 else t)
        (fun β' => by split_ifs <;> simp [ht]) (by cases β <;> simp)
      refine ⟨_, h.isOpen_ne β, fun y hy => hy.1, ⟨y, hy, by simp [hyv]⟩, Subset.rfl, h.injOn β,
        fun h => absurd h h0⟩
  choose V hV hVO hVne hVu hinj hp using key
  choose ψ hψ hsource htarget hψe using fun β => Necks.exists_chart_of_injOn (hV β)
    ((h.mdifferentiableOn β).mono (hVO β)) (hinj β) (hVne β)
  have hnode : t = 0 → ∃ p : Bool → D.carrier, (∀ β, p β ∈ (ψ β).source) ∧
      (∀ β β', u β' (j (p β)) = 0) ∧ s(p false, p true) ∈ D.nodePairs := fun h0 => by
    choose p hpV hp hev using fun β => hp β h0
    refine ⟨p, fun β => hsource β ▸ hpV β, hp, (toGlued_eq_iff.1 ((h.apply_eq_iff _ _).1 (h.ext _ _
      (hVO _ (hpV false)) (hVO _ (hpV true)) fun β => by rw [hp, hp]))).resolve_left fun he => ?_⟩
    have : (𝓝[≠] p false).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (dense_compl_of_finite (finite_singleton _) _)
    obtain ⟨y, ⟨h1, h2⟩, h3⟩ := ((hev false).and (he ▸ hev true)).and
      (mem_nhdsWithin_of_mem_nhds ((hV false).mem_nhds (hpV false))) |>.exists
    exact mul_ne_zero h1 h2 ((h.mul_eq y (hVO _ h3)).trans h0)
  refine ⟨ψ, hψ, fun β y hy => ⟨hVO β (hsource β ▸ hy), hψe β y⟩,
    fun β y hy h0 => hsource β ▸ hVu β ⟨hy, h0⟩, fun β w hw hw1 => ?_, fun h0 => ?_, fun y hy => ?_⟩
  · by_cases hw0 : w = 0
    · obtain ⟨p, hp, hp0, -⟩ := hnode (by simpa [hw0] using hw)
      rw [hw0, ← hp0 β β, ← hψe]
      exact (ψ β).map_source (hp β)
    · obtain ⟨y, hy, hyv⟩ := h.exists_eq (fun β' => if β' = β then w else t / w) (fun β' => by
          split_ifs
          exacts [hw1, (norm_div t w).trans_le (div_le_one_of_le₀ hw (norm_nonneg w))])
        (by cases β <;> simp [hw0, mul_div_cancel₀])
      have hyw : u β (j y) = w := by simp [hyv]
      rw [← hyw, ← hψe]
      exact (ψ β).map_source (hsource β ▸ hVu β ⟨hy, hyw ▸ hw0⟩)
  · obtain ⟨p, hp, hp0, hpn⟩ := hnode h0
    have hs : ∀ β, (ψ β).symm 0 = p β := fun β => by
      rw [← hp0 β β, ← hψe, (ψ β).left_inv (hp β)]
    rwa [hs, hs]
  · by_cases hu : ∃ β, u β (j y) ≠ 0
    · exact hu.imp fun β hβ => hsource β ▸ hVu β ⟨hy, hβ⟩
    · simp only [not_exists, not_not] at hu
      obtain ⟨p, hp, hp0, hpn⟩ := hnode (by rw [← h.mul_eq y hy, hu, zero_mul])
      have hpO : j (p false) ∈ O := hVO _ (hsource false ▸ hp false)
      rcases toGlued_eq_iff.1 ((h.apply_eq_iff _ _).1 (h.ext _ _ hpO hy fun β => by rw [hp0, hu]))
        with he | he
      · exact ⟨false, he ▸ hp false⟩
      · have := Sym2.congr_right.1
          (eq_of_mem_nodePairs he hpn (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))
        exact ⟨true, this ▸ hp true⟩

end IsNodeCoordinate

end StableMappingClass.Moduli
