import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscModels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.LiftableMaps
import Mathlib.Topology.TietzeExtension

/-!
# Gluing a disc to a planar region

A disc glued to a planar region along one arc of its frontier gives a planar region. In a surface
with liftable maps all arcs along which a disc meets a planar region lie over one hole, as
otherwise some map to the circle would not lift.
-/

noncomputable section

open Complex Set Metric Function
open scoped Topology Real

namespace Canon

variable {S : Type*} [TopologicalSpace S] [T2Space S] [Nonempty S] {K : Set S} {f : S → TwoSphere}
  {ι : Type} [Finite ι] {g : ι → ℂ → TwoSphere} {p : ℂ → S}

/-- The holes after a disc is glued over the hole `i` and leaves the discs `c` in it. -/
def glueHoles (g : ι → ℂ → TwoSphere) (i : ι) {κ : Type} (c : κ → ℂ → ℂ) :
    {j // j ≠ i} ⊕ κ → ℂ → TwoSphere :=
  Sum.elim (fun j ↦ g j) fun j ↦ g i ∘ c j

omit [Nonempty S] [Finite ι] in
/-- A disc that fits into one hole of a planar region glues to give a planar region, whose holes
are the other holes and what remains of that one. -/
theorem IsPlanarRegion.glue (h : IsPlanarRegion K f g) (hp : IsDiscMap p) (i : ι) {ψ : ℂ → ℂ}
    (hψ : IsDiscMap ψ) (hψm : MapsTo ψ (closedBall 0 1) (closedBall 0 1))
    (hK : ∀ z ∈ closedBall (0 : ℂ) 1, p z ∈ K → f (p z) = g i (ψ z))
    (hout : ∀ z ∈ closedBall (0 : ℂ) 1, ‖ψ z‖ = 1 → p z ∈ K)
    {κ : Type} [Finite κ] {c : κ → ℂ → ℂ} (hc : ∀ j, IsDiscMap (c j))
    (hcm : ∀ j, MapsTo (c j) (closedBall 0 1) (closedBall 0 1))
    (hcd : Pairwise fun a b ↦ Disjoint (c a '' closedBall 0 1) (c b '' closedBall 0 1))
    (hcim : (⋃ j, c j '' ball 0 1) = ball 0 1 \ ψ '' closedBall 0 1) :
    ∃ f', IsPlanarRegion (K ∪ p '' closedBall 0 1) f' (glueHoles g i c) ∧
      (∀ x ∈ K, f' x = f x) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, f' (p z) = g i (ψ z) := by
  classical
  set f' : S → TwoSphere := fun x ↦ if x ∈ K then f x else
    g i (ψ (invFunOn p (closedBall 0 1) x))
  have e1 : ∀ x ∈ K, f' x = f x := fun x hx ↦ if_pos hx
  have e2 : ∀ z ∈ closedBall (0 : ℂ) 1, f' (p z) = g i (ψ z) := fun z hz ↦ by
    by_cases hx : p z ∈ K
    · rw [e1 _ hx, hK z hz hx]
    · simp only [f', if_neg hx, hp.injOn.leftInvOn_invFunOn hz]
  have hinv := continuousOn_invFunOn (isCompact_closedBall _ _) hp.continuousOn hp.injOn
  have hout' : ∀ z ∈ closedBall (0 : ℂ) 1, p z ∉ K → ψ z ∈ ball (0 : ℂ) 1 := fun z hz hzK ↦
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hψm hz)).lt_of_ne fun h1 ↦ hzK (hout z hz h1))
  have hmix : ∀ x ∈ K, ∀ z ∈ closedBall (0 : ℂ) 1, p z ∉ K → f x ≠ g i (ψ z) :=
    fun x hx z hz hzK he ↦ h.notMem_image_of_mem_ball i (mem_ball_zero_iff.1 (hout' z hz hzK))
      (he ▸ mem_image_of_mem f hx)
  refine ⟨f',
    { isCompact := h.isCompact.union hp.isCompact_image
      continuousOn := ?_
      injOn := ?_
      isDiscMap := fun j ↦ ?_
      disjoint := ?_
      image_eq := ?_ }, e1, e2⟩
  · refine (h.continuousOn.congr e1).union_of_isClosed ?_ h.isCompact.isClosed
      hp.isCompact_image.isClosed
    refine ((h.isDiscMap i).continuousOn.comp (hψ.continuousOn.comp hinv fun x hx ↦ invFunOn_mem hx)
      fun x hx ↦ hψm (invFunOn_mem hx)).congr fun x hx ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hx
    simp only [e2 z hz, comp_apply, hp.injOn.leftInvOn_invFunOn hz]
  · intro x hx y hy hxy
    by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
    · rw [e1 x hxK, e1 y hyK] at hxy
      exact h.injOn hxK hyK hxy
    · obtain ⟨z, hz, rfl⟩ := hy.resolve_left hyK
      rw [e1 x hxK, e2 z hz] at hxy
      exact absurd hxy (hmix x hxK z hz hyK)
    · obtain ⟨z, hz, rfl⟩ := hx.resolve_left hxK
      rw [e1 y hyK, e2 z hz] at hxy
      exact absurd hxy.symm (hmix y hyK z hz hxK)
    · obtain ⟨z, hz, rfl⟩ := hx.resolve_left hxK
      obtain ⟨w, hw, rfl⟩ := hy.resolve_left hyK
      rw [e2 z hz, e2 w hw] at hxy
      rw [hψ.injOn hz hw ((h.isDiscMap i).injOn (hψm hz) (hψm hw) hxy)]
  · rcases j with j | j
    · exact h.isDiscMap j
    · exact (h.isDiscMap i).comp (hc j) (hcm j)
  · have hsub : ∀ j, (g i ∘ c j) '' closedBall 0 1 ⊆ g i '' closedBall 0 1 := fun j ↦ by
      rw [image_comp]
      exact image_mono (hcm j).image_subset
    rintro (a | a) (b | b) hab
    · exact h.disjoint fun hh ↦ hab (by rw [Subtype.ext hh])
    · exact (h.disjoint a.2).mono_right (hsub b)
    · exact (h.disjoint b.2.symm).mono_left (hsub a)
    · simp only [glueHoles, Sum.elim_inr, image_comp]
      exact (hcd fun hh ↦ hab (by rw [hh])).image (h.isDiscMap i).injOn (hcm a).image_subset
        (hcm b).image_subset
  · have himp : f' '' (p '' closedBall 0 1) = g i '' (ψ '' closedBall 0 1) := by
      simp only [image_image]
      exact image_congr fun z hz ↦ e2 z hz
    rw [image_union, image_congr e1, himp, h.image_eq]
    refine compl_injective ?_
    rw [compl_union, compl_compl, compl_compl, iUnion_sum]
    simp only [glueHoles, Sum.elim_inl, Sum.elim_inr, image_comp, ← image_iUnion]
    rw [hcim]
    ext y
    simp only [mem_inter_iff, mem_iUnion, mem_compl_iff, mem_union, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨⟨j, z, hz, rfl⟩, hy⟩
      by_cases hj : j = i
      · subst hj
        exact Or.inr ⟨z, ⟨hz, fun hzψ ↦ hy (mem_image_of_mem _ hzψ)⟩, rfl⟩
      · exact Or.inl ⟨j, hj, z, hz, rfl⟩
    · rintro (⟨j, hj, z, hz, rfl⟩ | ⟨z, ⟨hz, hzψ⟩, rfl⟩)
      · refine ⟨⟨j, z, hz, rfl⟩, fun ⟨w, hw, hwz⟩ ↦ ?_⟩
        simp only at hwz
        exact disjoint_left.1 (h.disjoint hj) (mem_image_of_mem _ (ball_subset_closedBall hz))
          (hwz ▸ mem_image_of_mem _ (hψm.image_subset hw))
      · refine ⟨⟨i, z, hz, rfl⟩, fun ⟨w, hw, hwz⟩ ↦ hzψ ?_⟩
        rwa [← (h.isDiscMap i).injOn (hψm.image_subset hw) (ball_subset_closedBall hz) hwz]

/-- A point of the region that is a limit of points outside it lies on a circle. -/
lemma IsPlanarRegion.exists_mem_circle (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S)
    (hp : IsDiscMap p) (hball : Disjoint (p '' ball 0 1) K) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hzK : p z ∈ K) : ∃ i, p z ∈ IsPlanarRegion.circle K f g i := by
  by_contra! hne
  obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 (hp.mem_closure_image_ball hz) _ isOpen_interior
    ((h.mem_interior_iff hS hzK).2 hne)
  exact disjoint_left.1 hball hy' (interior_subset hy)

/-- A preconnected part of the union of the circles lies on one of them. -/
lemma IsPlanarRegion.subset_circle (h : IsPlanarRegion K f g) {T : Set S} (hT : IsPreconnected T)
    (hsub : T ⊆ ⋃ j, IsPlanarRegion.circle K f g j) {i : ι} {x : S} (hx : x ∈ T)
    (hi : x ∈ IsPlanarRegion.circle K f g i) : T ⊆ IsPlanarRegion.circle K f g i := by
  intro y hy
  by_contra hyi
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
  have hji : j ≠ i := fun e ↦ hyi (e ▸ hj)
  obtain ⟨w, -, hwi, hwo⟩ := isPreconnected_closed_iff.1 hT (IsPlanarRegion.circle K f g i)
    (⋃ k ∈ ({i}ᶜ : Set ι), IsPlanarRegion.circle K f g k) (h.isCompact_circle i).isClosed
    ((toFinite _).isClosed_biUnion fun k _ ↦ (h.isCompact_circle k).isClosed)
    (fun a ha ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub ha)
      by_cases hki : k = i
      · exact Or.inl (hki ▸ hk)
      · exact Or.inr (mem_biUnion hki hk))
    ⟨x, hx, hi⟩ ⟨y, hy, mem_biUnion hji hj⟩
  obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.1 hwo
  exact hk (h.eq_of_mem_circle hwk hwi)

/-- All points where a disc from outside touches the region are over one hole. -/
theorem IsPlanarRegion.eq_of_mem_circle_of_disc (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S)
    (hl : HasLiftableMaps S) (hp : IsDiscMap p) (hball : Disjoint (p '' ball 0 1) K) {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) {i j : ι} (hi : p z ∈ IsPlanarRegion.circle K f g i)
    (hj : p w ∈ IsPlanarRegion.circle K f g j) : i = j := by
  classical
  by_contra hij
  have : CompactSpace K := isCompact_iff_compactSpace.1 h.isCompact
  set Ci : Set K := Subtype.val ⁻¹' IsPlanarRegion.circle K f g i
  set Co : Set K := Subtype.val ⁻¹' ⋃ k ∈ ({i}ᶜ : Set ι), IsPlanarRegion.circle K f g k
  have hCi : IsClosed Ci := (h.isCompact_circle i).isClosed.preimage continuous_subtype_val
  have hCo : IsClosed Co := ((toFinite _).isClosed_biUnion fun k _ ↦
    (h.isCompact_circle k).isClosed).preimage continuous_subtype_val
  have hd : Disjoint Ci Co := disjoint_left.2 fun x hxi hxo ↦ by
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hxo
    exact hk (h.eq_of_mem_circle hxk hxi)
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed hCo hCi hd.symm
  set τ : S → ℝ := fun x ↦ if hx : x ∈ K then u ⟨x, hx⟩ else 0
  have hτc : ContinuousOn τ K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact u.continuous.congr fun x ↦ by simp [τ, x.2]
  have hτi : ∀ x ∈ IsPlanarRegion.circle K f g i, τ x = 1 := fun x hx ↦ by
    simp only [τ, dif_pos hx.1]; exact hu1 (show (⟨x, hx.1⟩ : K) ∈ Ci from hx)
  have hτo : ∀ k ≠ i, ∀ x ∈ IsPlanarRegion.circle K f g k, τ x = 0 := fun k hk x hx ↦ by
    simp only [τ, dif_pos hx.1]
    exact hu0 (show (⟨x, hx.1⟩ : K) ∈ Co from mem_biUnion hk hx)
  set F : S → Circle := fun x ↦ if x ∈ K then Circle.exp (2 * π * τ x) else 1
  have hfront : ∀ x ∈ frontier K, F x = 1 := fun x hx ↦ by
    rw [h.frontier_eq hS, mem_iUnion] at hx
    obtain ⟨k, hk⟩ := hx
    simp only [F, if_pos hk.1]
    by_cases hki : k = i
    · rw [hτi x (hki ▸ hk)]; simp
    · rw [hτo k hki x hk]; simp
  have hFout : ∀ x ∈ closure Kᶜ, F x = 1 := fun x hx ↦ by
    by_cases hxK : x ∈ K
    · exact hfront x ⟨subset_closure hxK, by
        rw [← compl_compl (interior K), ← closure_compl]; exact fun h' ↦ h' hx⟩
    · simp [F, hxK]
  have hFc : Continuous F := by
    rw [← continuousOn_univ, show (univ : Set S) = K ∪ closure Kᶜ from
      (eq_univ_of_forall fun x ↦ (em (x ∈ K)).imp_right fun hx ↦ subset_closure hx).symm]
    refine (ContinuousOn.congr ?_ fun x hx ↦ if_pos hx).union_of_isClosed
      (continuousOn_const.congr hFout) h.isCompact.isClosed isClosed_closure
    exact Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul hτc)
  obtain ⟨G, hG⟩ := hl.exists_lift_circle ⟨F, hFc⟩ ⟨K, h.isCompact, 1, fun x hx ↦ if_neg hx⟩
  have hconstK : ∀ x ∈ K, ∃ n : ℤ, G x - 2 * π * τ x = n * (2 * π) := fun x hx ↦ by
    have := hG x
    simp only [ContinuousMap.coe_mk, F, if_pos hx] at this
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 this
    exact ⟨m, by linarith⟩
  have hint : ∀ {T : Set S} {H : S → ℝ}, IsPreconnected T → ContinuousOn H T →
      (∀ x ∈ T, ∃ n : ℤ, H x = n * (2 * π)) → ∀ x ∈ T, ∀ y ∈ T, H x = H y := by
    intro T H hT hH hn x hx y hy
    choose! n hn using hn
    have hnc : ContinuousOn n T := by
      rw [Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
      refine (hH.div_const (2 * π)).congr fun a ha ↦ ?_
      simp [hn a ha, Real.pi_ne_zero]
    rw [hn x hx, hn y hy, hT.constant hnc hx hy]
  have hP : ∀ x ∈ p '' closedBall 0 1, ∃ n : ℤ, G x = n * (2 * π) := fun x hx ↦ by
    have hF1 : F x = 1 := hFout x <| by
      obtain ⟨a, ha, rfl⟩ := hx
      exact closure_mono (fun b hb ↦ disjoint_left.1 hball hb)
        (hp.mem_closure_image_ball (mem_closedBall_zero_iff.1 ha))
    have := hG x
    simp only [ContinuousMap.coe_mk, hF1] at this
    rw [← Circle.exp_zero] at this
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 this
    exact ⟨m, by linarith⟩
  have h1 := hint (h.isPreconnected hS) (G.continuous.continuousOn.sub
    (continuousOn_const.mul hτc)) hconstK _ hi.1 _ hj.1
  have h2 := hint hp.isPreconnected_image G.continuous.continuousOn hP _
    (mem_image_of_mem p (mem_closedBall_zero_iff.2 hz)) _
    (mem_image_of_mem p (mem_closedBall_zero_iff.2 hw))
  simp only [Pi.sub_apply, Pi.mul_apply] at h1
  rw [hτi _ hi, hτo j (Ne.symm hij) _ hj, h2] at h1
  linarith [Real.pi_pos]

/-- **One arc**: a disc meeting a planar region in one arc of the circle glues to give a planar
region, inside which the interior points of the arc are. -/
theorem IsPlanarRegion.glue_arc (h : IsPlanarRegion K f g) (hS : HasPlaneCharts S)
    (hp : IsDiscMap p) {w a b : ℝ} (hwa : w < a) (hab : a < b) (hbw : b < w + 2 * π)
    (harc : ∀ z ∈ closedBall (0 : ℂ) 1, p z ∈ K ↔ z ∈ anglePoint '' Icc a b) :
    IsPlanar (K ∪ p '' closedBall 0 1) ∧
      ∀ t ∈ Ioo a b, p (anglePoint t) ∈ interior (K ∪ p '' closedBall 0 1) := by
  have hπ := Real.pi_pos
  set φ : ℝ → ℝ := fun t ↦ a + (b - a) / π * (t - π)
  have hk : 0 < (b - a) / π := div_pos (sub_pos.2 hab) hπ
  have hφ0 : φ π = a := by simp [φ]
  have hφ1 : φ (2 * π) = b := by simp [φ]; field_simp; ring
  obtain ⟨R, hR, hRe⟩ := exists_homeomorph_lowerArc_angle (c := w) (φ := φ)
    (by fun_prop) (fun s _ t _ hst ↦ by simp only [φ]; nlinarith) (by rw [hφ0]; exact hwa)
    (by rw [hφ1]; exact hbw)
  have hRarc : R '' lowerArc = anglePoint '' Icc a b := by
    rw [lowerArc, image_image]
    refine (image_congr fun t ht ↦ hRe t ht).trans ?_
    rw [← image_image anglePoint φ]
    congr 1
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨t, ht, rfl⟩
      simp only [φ]
      constructor
      · nlinarith [ht.1]
      · have : (b - a) / π * (t - π) ≤ b - a := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hπ]; nlinarith [ht.2]
        linarith
    · refine ⟨π + (y - a) / ((b - a) / π), ⟨?_, ?_⟩, ?_⟩
      · have : 0 ≤ (y - a) / ((b - a) / π) := div_nonneg (sub_nonneg.2 hy.1) hk.le
        linarith
      · have : (y - a) / ((b - a) / π) ≤ π := by
          rw [div_le_iff₀ hk, mul_div_cancel₀ _ hπ.ne']; linarith [hy.2]
        linarith
      · simp only [φ, add_sub_cancel_left, mul_div_cancel₀ _ hk.ne', add_sub_cancel]
  set p' := p ∘ R
  have hRm : MapsTo R (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, hR]; exact mem_closedBall_zero_iff.1 hz
  have hp' : IsDiscMap p' := hp.comp ⟨R.continuous.continuousOn, R.injective.injOn⟩ hRm
  have himg : p' '' closedBall 0 1 = p '' closedBall 0 1 := by
    rw [image_comp]
    congr 1
    refine hRm.image_subset.antisymm fun z hz ↦ ⟨R.symm z, ?_, R.apply_symm_apply z⟩
    rw [mem_closedBall_zero_iff, ← hR (R.symm z), R.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 hz
  have harc' : ∀ z ∈ closedBall (0 : ℂ) 1, p' z ∈ K ↔ z ∈ lowerArc := fun z hz ↦ by
    show p (R z) ∈ K ↔ _
    rw [harc _ (hRm hz), ← hRarc, R.injective.mem_set_image]
  have hball : Disjoint (p' '' ball 0 1) K := disjoint_left.2 <| by
    rintro _ ⟨z, hz, rfl⟩ hzK
    exact (mem_ball_zero_iff.1 hz).ne
      (mem_lowerArc_iff.1 ((harc' z (ball_subset_closedBall hz)).1 hzK)).1
  have hlow : lowerArc ⊆ closedBall 0 1 := fun z hz ↦
    mem_closedBall_zero_iff.2 (mem_lowerArc_iff.1 hz).1.le
  have hcirc : p' '' lowerArc ⊆ ⋃ j, IsPlanarRegion.circle K f g j := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_iUnion.2 (h.exists_mem_circle hS hp' hball (mem_closedBall_zero_iff.1 (hlow hz))
      ((harc' z (hlow hz)).2 hz))
  have hne : (anglePoint π) ∈ lowerArc := mem_image_of_mem _ ⟨le_rfl, by linarith⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcirc (mem_image_of_mem p' hne))
  have hall := h.subset_circle ((isPreconnected_Icc.image anglePoint
    continuous_anglePoint.continuousOn).image _ (hp'.continuousOn.mono hlow)) hcirc
    (mem_image_of_mem p' hne) hi
  set α : ℂ → ℂ := fun z ↦ invFunOn (g i) (closedBall 0 1) (f (p' z))
  have hmemg : ∀ z ∈ lowerArc, f (p' z) ∈ g i '' sphere 0 1 := fun z hz ↦
    (hall (mem_image_of_mem p' hz)).2
  have hα : ∀ z ∈ lowerArc, ‖α z‖ = 1 ∧ g i (α z) = f (p' z) := fun z hz ↦ by
    obtain ⟨y, hy, hye⟩ := hmemg z hz
    simp only [α, ← hye, (h.isDiscMap i).injOn.leftInvOn_invFunOn (sphere_subset_closedBall hy)]
    exact ⟨mem_sphere_zero_iff_norm.1 hy, trivial⟩
  have hαc : ContinuousOn α lowerArc := by
    refine ((continuousOn_invFunOn (isCompact_closedBall _ _) (h.isDiscMap i).continuousOn
      (h.isDiscMap i).injOn).comp ((h.continuousOn.comp (hp'.continuousOn.mono hlow)) fun z hz ↦
        (harc' z (hlow hz)).2 hz) fun z hz ↦ ?_)
    exact image_mono sphere_subset_closedBall (hmemg z hz)
  have hαi : InjOn α lowerArc := fun z hz y hy he ↦ hp'.injOn (hlow hz) (hlow hy)
    (h.injOn ((harc' z (hlow hz)).2 hz) ((harc' y (hlow hy)).2 hy)
      (by rw [← (hα z hz).2, he, (hα y hy).2]))
  obtain ⟨T, hT, hTe⟩ := exists_homeomorph_extend_lowerArc hαc hαi fun z hz ↦ (hα z hz).1
  set ψ := T ∘ squashDown
  set c : Unit → ℂ → ℂ := fun _ ↦ T ∘ squashUp
  have hTm : MapsTo T (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, hT]; exact mem_closedBall_zero_iff.1 hz
  have hTd : IsDiscMap T := ⟨T.continuous.continuousOn, T.injective.injOn⟩
  have hsd : MapsTo squashDown (closedBall 0 1) (closedBall 0 1) := fun z hz ↦
    mem_closedBall_zero_iff.2 (squashDown_props (mem_closedBall_zero_iff.1 hz)).1
  have hsu : MapsTo squashUp (closedBall 0 1) (closedBall 0 1) := fun z hz ↦
    mem_closedBall_zero_iff.2 (squashUp_props (mem_closedBall_zero_iff.1 hz)).1
  have hfix : ∀ z ∈ lowerArc, squashDown z = z := fun z hz ↦
    (squashDown_props (mem_lowerArc_iff.1 hz).1.le).2.2.2.1 (mem_lowerArc_iff.1 hz).1
      (mem_lowerArc_iff.1 hz).2
  have hψK : ∀ z ∈ closedBall (0 : ℂ) 1, p' z ∈ K → f (p' z) = g i (ψ z) := fun z hz hzK ↦ by
    have hzl := (harc' z hz).1 hzK
    simp only [ψ, comp_apply, hfix z hzl, hTe hzl, (hα z hzl).2]
  have hψout : ∀ z ∈ closedBall (0 : ℂ) 1, ‖ψ z‖ = 1 → p' z ∈ K := fun z hz h1 ↦ by
    simp only [ψ, comp_apply, hT] at h1
    exact (harc' z hz).2
      (mem_lowerArc_iff.2 ((squashDown_props (mem_closedBall_zero_iff.1 hz)).2.2.1 h1))
  have hcover : (⋃ j, c j '' ball 0 1) = ball 0 1 \ ψ '' closedBall 0 1 := by
    simp only [iUnion_const, c, ψ, image_comp]
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [mem_ball_zero_iff] at hz
      obtain ⟨h1, -, h3, -, h5⟩ := squashUp_props hz.le
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, hT]
        exact h1.lt_of_ne fun e ↦ hz.ne (h3 e).1
      · rintro ⟨_, ⟨u, hu, rfl⟩, hue⟩
        have := (squashDown_props (mem_closedBall_zero_iff.1 hu)).2.1
        rw [T.injective hue] at this
        linarith [h5 hz]
    · rintro ⟨hy, hn⟩
      rw [mem_ball_zero_iff] at hy
      have hy' : ‖T.symm y‖ < 1 := by rwa [← hT (T.symm y), T.apply_symm_apply]
      have hpos : 0 < (T.symm y).im := by
        by_contra! hle
        obtain ⟨u, hu, hue, -⟩ := exists_squashDown_eq hy'.le hle
        exact hn ⟨T.symm y, ⟨u, mem_closedBall_zero_iff.2 hu, hue⟩, T.apply_symm_apply y⟩
      obtain ⟨u, -, hue, hult⟩ := exists_squashUp_eq hy'.le hpos.le
      exact ⟨T.symm y, ⟨u, mem_ball_zero_iff.2 (hult hy' hpos), hue⟩, T.apply_symm_apply y⟩
  obtain ⟨f', hf', -, hf'p⟩ := h.glue hp' i (hTd.comp isDiscMap_squashDown hsd) (hTm.comp hsd) hψK
    hψout (c := c) (fun _ ↦ hTd.comp isDiscMap_squashUp hsu) (fun _ ↦ hTm.comp hsu)
    (fun a b hab ↦ absurd (Subsingleton.elim a b) hab) hcover
  rw [himg] at hf'
  refine ⟨⟨f', _, inferInstance, _, hf'⟩, fun t ht ↦ ?_⟩
  obtain ⟨z, hz, hzt⟩ : anglePoint t ∈ R '' lowerArc :=
    hRarc ▸ mem_image_of_mem _ (Ioo_subset_Icc_self ht)
  obtain ⟨hz1, hz2⟩ := mem_lowerArc_iff.1 hz
  have hzlt : z.im < 0 := by
    refine lt_of_le_of_ne hz2 fun h0 ↦ ?_
    obtain ⟨s, hs, rfl⟩ := hz
    rw [anglePoint_im] at h0
    rcases eq_or_lt_of_le hs.1 with e | e
    · subst e
      rw [hRe π hs, hφ0] at hzt
      linarith [ht.1, injOn_anglePoint hwa hbw.le (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht)
        hzt]
    rcases eq_or_lt_of_le hs.2 with e' | e'
    · subst e'
      rw [hRe _ hs, hφ1] at hzt
      linarith [ht.2, injOn_anglePoint hwa hbw.le (right_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht)
        hzt]
    · have := Real.sin_neg_of_neg_of_neg_pi_lt (x := s - 2 * π) (by linarith) (by linarith)
      rw [Real.sin_sub_two_pi] at this
      linarith
  have hzc : z ∈ closedBall (0 : ℂ) 1 := hlow hz
  have hx : p (anglePoint t) = p' z := by simp only [p', comp_apply, hzt]
  rw [hx]
  have hmem : p' z ∈ K ∪ p '' closedBall 0 1 := Or.inl ((harc' z hzc).2 hz)
  rw [hf'.mem_interior_iff hS hmem]
  rintro (⟨j, hj⟩ | j) ⟨-, y, hy, hye⟩
  · rw [hf'p z hzc] at hye
    have hye' : g j y = g i (ψ z) := hye
    exact disjoint_left.1 (h.disjoint hj) (mem_image_of_mem _ (sphere_subset_closedBall hy))
      (hye' ▸ mem_image_of_mem _ (hTm.comp hsd hzc))
  · rw [hf'p z hzc] at hye
    have h2 := (h.isDiscMap i).injOn ((hTm.comp hsu) (sphere_subset_closedBall hy))
      (hTm.comp hsd hzc) hye
    have h3 := (squashUp_props (mem_sphere_zero_iff_norm.1 hy).le).2.1
    rw [T.injective h2, hfix z hz] at h3
    linarith

end Canon

end
