import Canon.Other.Proofs.Lemmas.Manifold.Surface.CappedAnnulus
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CappedDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComplementaryDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SemilocallySimplyConnected

/-!
# A surface whose group is carried by a boundary circle

A compact connected surface, orientable or not, whose fundamental group is not trivial and comes
from one of its boundary circles is an annulus. Capped it has liftable maps, so it is a sphere;
two further circles would give a map to the circle without a lift, and without a further circle
it would be a disc.

Route: `CircleBoundary.subsingleton_of_homeomorph_sphere` assumes a simply connected surface;
its argument is run here with the existence of lifts as the hypothesis.

## Main results

* `Canon.CircleBoundary.eq_of_homeomorph_sphere_of_lift`
* `Canon.nonempty_homeomorph_annulus_of_surjective_circle`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped unitInterval

namespace Canon

namespace CircleBoundary

variable {S : Type*} [TopologicalSpace S] {κ : Type*} [Fintype κ] [CompactSpace S]
  (B : CircleBoundary S κ)

/-- The rim of the closed unit disc. -/
def rimMap : C(Circle, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩,
    continuous_subtype_val.subtype_mk _⟩

omit [Fintype κ] in
/-- A cap has the boundary circle for its rim. -/
theorem cap_rimMap (i : κ) (z : Circle) :
    B.cap i (rimMap z) = B.inclusion (B.circle i z) := by
  rw [B.cap_of_norm_eq_one (d := rimMap z) (Circle.norm_coe z)]
  exact congrArg (fun u => B.inclusion (B.circle i u))
    (show circleDir (z : ℂ) = z by simpa using circleDir_mul one_pos z)

/-- A map from the disc is null-homotopic on the rim. -/
theorem nullhomotopic_comp_rimMap {C : Type*} [TopologicalSpace C]
    (g : C(closedBall (0 : ℂ) 1, C)) : (g.comp rimMap).Nullhomotopic := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨y, hy⟩ := id_nullhomotopic (closedBall (0 : ℂ) 1)
  exact ⟨g y, (ContinuousMap.Homotopic.refl g).comp (hy.comp (ContinuousMap.Homotopic.refl rimMap))⟩

/-- A map of the capped surface lifts through a covering as soon as it lifts on the surface: the
lifts of the caps agree with it on the circles. -/
theorem exists_lift_cappedSet_of_lift (h : IsTopologicalManifoldWithBoundary 2 S)
    {E C : Type*} [TopologicalSpace E] [TopologicalSpace C] {p : E → C} (hp : IsCoveringMap p)
    (g : C(B.cappedSet, C)) {L : C(S, E)} (hL : p ∘ L = g.comp B.inclusion) :
    ∃ G : C(B.cappedSet, E), ∀ y, p (G y) = g y := by
  have := h.t2Space
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let rim : Circle → closedBall (0 : ℂ) 1 := fun z => ⟨z, by simp [Circle.norm_coe]⟩
  have hrim : Continuous rim := continuous_subtype_val.subtype_mk _
  have hrd : ∀ i z, B.cap i (rim z) = B.inclusion (B.circle i z) := fun i z => by
    rw [B.cap_of_norm_eq_one (by simp [rim, Circle.norm_coe])]
    congr 2
    conv_lhs => rw [show ((rim z : ℂ)) = ((1 : ℝ) : ℂ) * z by simp [rim]]
    exact circleDir_mul one_pos z
  have hc : ∀ i, ∃ M : C(closedBall (0 : ℂ) 1, E), (∀ d, p (M d) = g (B.cap i d)) ∧
      ∀ z, M (rim z) = L (B.circle i z) := fun i => by
    obtain ⟨M, ⟨hM1, hM⟩, -⟩ := hp.existsUnique_continuousMap_lifts (g.comp (B.cap i)) (rim 1)
      (L (B.circle i 1)) ((congrFun hL _).trans (congrArg g (hrd i 1).symm))
    refine ⟨M, congrFun hM, congrFun (hp.eq_of_comp_eq (M.continuous.comp hrim)
      (L.continuous.comp (B.circle i).continuous) (funext fun z => ?_) 1 hM1)⟩
    exact (congrFun hM _).trans ((congrArg g (hrd i z)).trans (congrFun hL _).symm)
  choose M hMl hMr using hc
  let Ψ : C(S ⊕ (Σ _ : κ, closedBall (0 : ℂ) 1), B.cappedSet) :=
    ⟨Sum.elim B.inclusion fun a => B.cap a.1 a.2,
      B.inclusion.continuous.sumElim (continuous_sigma fun i => (B.cap i).continuous)⟩
  let Λ : C(S ⊕ (Σ _ : κ, closedBall (0 : ℂ) 1), E) :=
    ⟨Sum.elim L fun a => M a.1 a.2,
      L.continuous.sumElim (continuous_sigma fun i => (M i).continuous)⟩
  have hΨ : Surjective Ψ := fun y => by
    rcases B.exists_inclusion_or_cap y with ⟨x, hx⟩ | ⟨i, d, hd⟩
    exacts [⟨Sum.inl x, hx⟩, ⟨Sum.inr ⟨i, d⟩, hd⟩]
  have hcap : ∀ i d x, B.cap i d = B.inclusion x → M i d = L x := fun i d x hdx => by
    obtain ⟨h1, rfl⟩ := B.capPoint_eq_surfacePoint (congrArg Subtype.val hdx)
    conv_lhs => rw [show d = rim (circleDir d) from Subtype.ext (by
      simpa [rim, h1] using (norm_mul_circleDir d.1).symm)]
    exact hMr i _
  have hΛ : FactorsThrough Λ Ψ := by
    rintro (x | ⟨i, d⟩) (y | ⟨j, e⟩) hxy
    · exact congrArg L (B.isEmbedding_inclusion.injective hxy)
    · exact (hcap j e x hxy.symm).symm
    · exact hcap i d y hxy
    · have hd : ‖(d : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 d.2
      rcases hd.lt_or_eq with hd | hd
      · obtain ⟨rfl, hde⟩ := B.capPoint_inj hd (congrArg Subtype.val hxy)
        rw [Subtype.ext hde]
      · have h1 := B.cap_of_norm_eq_one (i := i) hd
        exact (hcap i d _ h1).trans (hcap j e _ (hxy.symm.trans h1)).symm
  have hq : IsQuotientMap Ψ := Ψ.continuous.isClosedMap.isQuotientMap Ψ.continuous hΨ
  refine ⟨hq.lift Λ hΛ, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := hΨ y
  rw [show (hq.lift Λ hΛ) (Ψ a) = Λ a from DFunLike.congr_fun (hq.lift_comp Λ hΛ) a]
  rcases a with x | ⟨i, d⟩
  exacts [congrFun hL x, hMl i d]

/-- When the capped surface is a sphere and a map to the circle has a lift to the line as soon as
it is null-homotopic on the boundary circles other than `i` and `j`, then `i = j`. -/
theorem eq_of_homeomorph_sphere_of_lift [ConnectedSpace S]
    (φ : B.cappedSet ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i j : κ)
    (hlift : ∀ D : C(S, Circle), (∀ k, k ≠ i → k ≠ j → (D.comp (B.circle k)).Nullhomotopic) →
      ∃ G : C(S, ℝ), ∀ x, Circle.exp (G x) = D x) : i = j := by
  classical
  by_contra hij
  obtain ⟨ψ, χ, hψ, hχ, hχψ⟩ := exists_plane_of_homeomorph_sphere φ (B.apex j)
  set w₀ := ψ (B.apex i) with hw₀
  have hne0 : ∀ x, ψ (B.inclusion x) - w₀ ≠ 0 := fun x h0 => B.inclusion_ne_apex i x (by
    rw [← hχψ _ (B.inclusion_ne_apex j x), sub_eq_zero.1 h0, hw₀,
      hχψ (B.apex i) (B.apex_ne_cap hij _)])
  have hs : Continuous fun x => ψ (B.inclusion x) - w₀ :=
    (hψ.comp_continuous B.inclusion.continuous fun x => B.inclusion_ne_apex j x).sub
      continuous_const
  let D : C(S, Circle) := ⟨fun x => circleDir (ψ (B.inclusion x) - w₀),
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := circleDir)
      (f := fun x => ψ (B.inclusion x) - w₀) (continuousAt_circleDir (hne0 x)) hs.continuousAt⟩
  have hcapD : ∀ k, k ≠ i → k ≠ j → (D.comp (B.circle k)).Nullhomotopic := fun k hki hkj => by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
    have hs' : Continuous fun d => ψ (B.cap k d) - w₀ :=
      (hψ.comp_continuous (B.cap k).continuous fun d => B.apex_ne_cap hkj d).sub continuous_const
    have hne' : ∀ d, ψ (B.cap k d) - w₀ ≠ 0 := fun d h0 => B.apex_ne_cap hki d (by
      rw [← hχψ _ (B.apex_ne_cap hkj d), sub_eq_zero.1 h0, hw₀,
        hχψ (B.apex i) (B.apex_ne_cap hij _)])
    let D' : C(closedBall (0 : ℂ) 1, Circle) := ⟨fun d => circleDir (ψ (B.cap k d) - w₀),
      continuous_iff_continuousAt.2 fun d => ContinuousAt.comp (g := circleDir)
        (f := fun d => ψ (B.cap k d) - w₀) (continuousAt_circleDir (hne' d)) hs'.continuousAt⟩
    rw [show D.comp (B.circle k) = D'.comp rimMap from ContinuousMap.ext fun z =>
      congrArg (fun p => circleDir (ψ p - w₀)) (B.cap_rimMap k z).symm]
    exact nullhomotopic_comp_rimMap D'
  obtain ⟨G, hG⟩ := hlift D hcapD
  -- the lift, coned over the `i`-th cap
  let K : ℂ → ℝ := fun d => ‖d‖ * G (B.circle i (circleDir d))
  have hK : Continuous K := continuous_iff_continuousAt.2 fun d => by
    rcases eq_or_ne d 0 with rfl | hd
    · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
        (isCompact_range G.continuous).isBounded
      simp only [ContinuousAt, K, norm_zero, zero_mul]
      refine squeeze_zero_norm (a := fun d : ℂ => ‖d‖ * C) (fun d => ?_) ?_
      · rw [norm_mul, norm_norm]
        exact mul_le_mul_of_nonneg_left (hC _ (mem_range_self _)) (norm_nonneg _)
      · simpa using (continuous_norm.tendsto (0 : ℂ)).mul_const C
    · exact continuous_norm.continuousAt.mul ((G.continuous.comp
        (B.circle i).continuous).continuousAt.comp (continuousAt_circleDir hd))
  let inv : B.cappedSet → ℂ := fun p =>
    if hp : p ∈ range (B.cap i) then
      ((B.isEmbedding_cap i).toHomeomorph.symm ⟨p, hp⟩ : closedBall (0 : ℂ) 1)
    else 0
  have hinv : ContinuousOn inv (range (B.cap i)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp
      (B.isEmbedding_cap i).toHomeomorph.symm.continuous).congr fun p => ?_
    simp only [Set.domRestrict_apply, inv, dif_pos p.2]
    rfl
  have hinvcap : ∀ d, inv (B.cap i d) = d := fun d => by
    simp only [inv, dif_pos (mem_range_self d)]
    exact congrArg Subtype.val ((B.isEmbedding_cap i).toHomeomorph.symm_apply_apply d)
  let C₁ : Set ℂ := χ ⁻¹' range (B.cap i)
  let C₂ : Set ℂ := χ ⁻¹' {p | p.1.2 i ≤ 0}
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hC₁ : IsClosed C₁ :=
    (isCompact_range (B.cap i).continuous).isClosed.preimage χ.continuous
  have hC₂ : IsClosed C₂ := (isClosed_le ((continuous_apply i).comp
    (continuous_snd.comp continuous_subtype_val)) continuous_const).preimage χ.continuous
  have hcover : C₁ ∪ C₂ = univ := eq_univ_of_forall fun w => by
    rcases B.exists_inclusion_or_cap (χ w) with ⟨x, hx⟩ | ⟨l, d, hd⟩
    · refine Or.inr ?_
      simp [C₂, ← hx, inclusion, surfacePoint]
    · by_cases hl : l = i
      · exact Or.inl ⟨d, hl ▸ hd⟩
      · refine Or.inr ?_
        simp [C₂, ← hd, cap, capPoint, Pi.single_eq_of_ne (Ne.symm hl)]
  have hw₀C : ∀ w ∈ C₂, w - w₀ ≠ 0 := fun w hw h0 => by
    have hw' : (χ w).1.2 i ≤ 0 := hw
    rw [sub_eq_zero.1 h0, hw₀, hχψ (B.apex i) (B.apex_ne_cap hij _)] at hw'
    simp [apex, cap, capPoint] at hw'
    linarith
  let f₁ : ℂ → Circle := fun w => Circle.exp (K (inv (χ w)))
  let f₂ : ℂ → Circle := fun w => circleDir (w - w₀)
  have hf₁ : ContinuousOn f₁ C₁ := (Circle.exp.continuous.comp hK).comp_continuousOn
    (hinv.comp χ.continuous.continuousOn fun w hw => hw)
  have hf₂ : ContinuousOn f₂ C₂ := fun w hw =>
    (ContinuousAt.comp (g := circleDir) (f := fun v : ℂ => v - w₀)
      (continuousAt_circleDir (hw₀C w hw))
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  have hagree : ∀ w ∈ C₁ ∩ C₂, f₁ w = f₂ w := by
    rintro w ⟨⟨d, hd⟩, hw⟩
    have hd1 : ‖(d : ℂ)‖ = 1 := by
      have hw' : (χ w).1.2 i ≤ 0 := hw
      rw [← hd] at hw'
      simp [cap, capPoint] at hw'
      exact le_antisymm (mem_closedBall_zero_iff.1 d.2) (by linarith)
    simp only [f₁, f₂, ← hd, hinvcap, K, hd1, one_mul, hG]
    show circleDir (ψ (B.inclusion (B.circle i (circleDir d))) - w₀) = _
    rw [← B.cap_of_norm_eq_one hd1, hd, (hχ w).2]
  let g : ℂ → Circle := C₁.piecewise f₁ f₂
  have hg : Continuous g := by
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed (hf₁.congr fun w hw => piecewise_eq_of_mem _ _ _ hw)
      (hf₂.congr fun w hw => ?_) hC₁ hC₂
    by_cases hw' : w ∈ C₁
    · simp only [g, piecewise_eq_of_mem _ _ _ hw', hagree w ⟨hw', hw⟩]
    · simp only [g, piecewise_eq_of_notMem _ _ _ hw']
  have hC₁c : IsCompact C₁ := by
    refine ((isCompact_range (B.cap i).continuous).image_of_continuousOn
      (hψ.mono ?_)).of_isClosed_subset
      hC₁ fun w hw => ⟨χ w, hw, (hχ w).2⟩
    rintro _ ⟨d, rfl⟩
    exact B.apex_ne_cap hij d
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hC₁c.isBounded
  set R := max M ‖w₀‖ + 1 with hR
  have hR₁ : M < R := by linarith [le_max_left M ‖w₀‖]
  have hR₂ : ‖w₀‖ < R := by linarith [le_max_right M ‖w₀‖]
  have hR₀ : 0 < R := (norm_nonneg _).trans_lt hR₂
  have hnorm : ∀ z : Circle, ‖((R : ℂ) * z)‖ = R := fun z => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀]
  let f : C(Circle, Circle) := ⟨fun z => g ((R : ℂ) * z), hg.comp (by fun_prop)⟩
  have hnull : (ContinuousMap.id Circle).Nullhomotopic := by
    refine ⟨g 0, ContinuousMap.Homotopic.trans (g := f) ⟨⟨⟨fun p =>
      circleDir ((R : ℂ) * p.2 - (p.1 : ℝ) * w₀), ?_⟩, fun z => ?_, fun z => ?_⟩⟩
      ⟨⟨⟨fun p => g ((((1 - (p.1 : ℝ)) * R : ℝ) : ℂ) * p.2), hg.comp (by fun_prop)⟩,
        fun z => ?_, fun z => ?_⟩⟩⟩
    · refine continuous_iff_continuousAt.2 fun p => (continuousAt_circleDir ?_).comp (by fun_prop)
      intro h0
      have h1 := congrArg norm (sub_eq_zero.1 h0)
      rw [hnorm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p.1.2.1] at h1
      nlinarith [p.1.2.2, norm_nonneg w₀]
    · simpa using circleDir_mul hR₀ z
    · show circleDir ((R : ℂ) * z - (1 : ℝ) * w₀) = f z
      have : (R : ℂ) * z ∉ C₁ := fun hmem => absurd (hM _ hmem) (by rw [hnorm]; linarith)
      simp [f, g, f₂, piecewise_eq_of_notMem _ _ _ this]
    · simp [f]
    · simp
  exact one_ne_zero (Circle.eq_zero_of_nullhomotopic_zpow (n := 1) (f := ContinuousMap.id Circle)
    (fun z => (zpow_one z).symm) hnull)

end CircleBoundary

open CircleBoundary in
/-- A compact connected surface with non-trivial fundamental group onto which that of a boundary
circle maps is an annulus. -/
theorem nonempty_homeomorph_annulus_of_surjective_circle {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [ConnectedSpace S] (h : IsTopologicalManifoldWithBoundary 2 S)
    (c : C(Circle, S)) (hcb : ∀ z, c z ∈ manifoldBoundary 2 S)
    (hsurj : Surjective (FundamentalGroup.map c 1))
    [Nontrivial (FundamentalGroup S (c 1))] : Nonempty (Circle × I ≃ₜ S) := by
  classical
  have := h.t2Space
  have : LocallyPathConnectedSpace S := by
    choose e he using h.exists_chart
    let : ChartedSpace (EuclideanHalfSpace 2) S :=
      { atlas := range e
        chartAt := e
        mem_chart_source := he
        chart_mem_atlas := fun x => mem_range_self x }
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨κ, _, ⟨B⟩⟩ := h.nonempty_circleBoundary
  -- the circle is one of the boundary circles
  obtain ⟨i, hi⟩ := mem_iUnion.1 (B.iUnion_circle.ge (hcb 1))
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have hcs : range c ⊆ range (B.circle i) := by
    have hcl : ∀ k, IsClosed (range (B.circle k)) := fun k =>
      (isCompact_range (B.circle k).continuous).isClosed
    intro x hx
    by_contra hxi
    set R := ⋃ k ∈ ({i}ᶜ : Set κ), range (B.circle k)
    have hR : IsClosed R := (toFinite _).isClosed_biUnion fun k _ => hcl k
    have hsub : range c ⊆ range (B.circle i) ∪ R := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 (B.iUnion_circle.ge (hcb z))
      by_cases hki : k = i
      · exact Or.inl (hki ▸ hk)
      · exact Or.inr (mem_biUnion hki hk)
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 (isPreconnected_range c.continuous) _ _
      (hcl i) hR hsub ⟨c 1, mem_range_self _, hi⟩ ⟨x, hx, (hsub hx).resolve_left hxi⟩
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy'
    exact disjoint_left.1 (B.disjoint_circle hk) hyk hy
  set e := ((B.circle i).continuous.isClosedEmbedding
    (B.circle_injective i)).isEmbedding.toHomeomorph
  let τ : C(Circle, Circle) := ⟨fun z => e.symm ⟨c z, hcs (mem_range_self z)⟩,
    e.symm.continuous.comp (c.continuous.subtype_mk _)⟩
  have hτ : (B.circle i).comp τ = c := ContinuousMap.ext fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨c z, hcs (mem_range_self z)⟩)
  -- a map that is null-homotopic on the circle lifts through coverings
  have hlift : ∀ {E C : Type} [TopologicalSpace E] [TopologicalSpace C] {p : E → C},
      IsCoveringMap p → Surjective p → ∀ f : C(S, C), (f.comp (B.circle i)).Nullhomotopic →
        ∃ L : C(S, E), p ∘ L = f := by
    intro E C _ _ p hp hps f hf
    obtain ⟨e₀, he₀⟩ := hps (f (c 1))
    have hnull : (f.comp c).Nullhomotopic := by
      obtain ⟨y, hy⟩ := hf
      refine ⟨y, ?_⟩
      rw [← hτ]
      exact hy.comp (ContinuousMap.Homotopic.refl τ)
    obtain ⟨L, ⟨-, hL⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le he₀ (by
      rintro _ ⟨g, rfl⟩
      obtain ⟨a, rfl⟩ := hsurj g
      induction a using Path.Homotopic.Quotient.ind with | mk ℓ =>
      exact ⟨1, (map_one _).trans
        (Path.Homotopic.Quotient.eq.2 (hnull.path_map_homotopic (Path.refl 1) ℓ))⟩)
    exact ⟨L, hL⟩
  have hcapnull : ∀ {C : Type} [TopologicalSpace C] (g : C(B.cappedSet, C)),
      ((g.comp B.inclusion).comp (B.circle i)).Nullhomotopic := by
    intro C _ g
    rw [show (g.comp B.inclusion).comp (B.circle i) = (g.comp (B.cap i)).comp rimMap from
      ContinuousMap.ext fun z => congrArg g (B.cap_rimMap i z).symm]
    exact nullhomotopic_comp_rimMap _
  -- so the capped surface is a sphere
  have : CompactSpace B.cappedSet := isCompact_iff_compactSpace.1 B.isCompact_cappedSet
  have : ConnectedSpace B.cappedSet := B.connectedSpace_cappedSet
  have hl : HasLiftableMaps B.cappedSet :=
    ⟨fun g _ => by
      obtain ⟨L, hL⟩ := hlift Circle.isCoveringMap_exp Circle.exp_surjective _ (hcapnull g)
      exact B.exists_lift_cappedSet_of_lift h Circle.isCoveringMap_exp g hL,
    fun g _ => by
      obtain ⟨L, hL⟩ := hlift RealProjectivePlane.isCoveringMap_mk
        RealProjectivePlane.surjective_mk _ (hcapnull g)
      exact B.exists_lift_cappedSet_of_lift h RealProjectivePlane.isCoveringMap_mk g hL⟩
  obtain ⟨φ⟩ := nonempty_homeomorph_sphere_of_hasLiftableMaps (B.manifoldInterior_cappedSet h) hl
  have huniq : ∀ j k, j ≠ i → k ≠ i → j = k := fun j k hj hk =>
    B.eq_of_homeomorph_sphere_of_lift φ j k fun D hD => by
      obtain ⟨L, hL⟩ := hlift Circle.isCoveringMap_exp Circle.exp_surjective D
        (hD i hj.symm hk.symm)
      exact ⟨L, congrFun hL⟩
  by_cases hj : ∃ j, j ≠ i
  · obtain ⟨j, hj⟩ := hj
    exact B.nonempty_homeomorph_annulus h φ (Ne.symm hj) fun k =>
      (em (k = i)).imp_right fun hk => huniq k j hk hj
  · push Not at hj
    have hκ : ∀ k, k = i := hj
    -- the surface is the complement of the open cap in the sphere
    let p : ℂ → closedBall (0 : ℂ) 1 := fun d =>
      if hd : d ∈ closedBall (0 : ℂ) 1 then ⟨d, hd⟩ else ⟨0, mem_closedBall_self zero_le_one⟩
    have hp : ∀ d (hd : d ∈ closedBall (0 : ℂ) 1), p d = ⟨d, hd⟩ := fun d hd => dif_pos hd
    let g : ℂ → TwoSphere := fun d => φ (B.cap i (p d))
    have hg : IsDiscMap g := by
      refine ⟨?_, fun d hd e he hde => ?_⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        refine (φ.continuous.comp (B.cap i).continuous).congr fun d => ?_
        show φ (B.cap i d) = φ (B.cap i (p d))
        rw [hp d d.2]
      · have := (B.isEmbedding_cap i).injective (φ.injective hde)
        rw [hp d hd, hp e he] at this
        exact congrArg Subtype.val this
    obtain ⟨G, hG, hGs, hGb⟩ := hg.exists_compl
    have hrange : range (φ ∘ B.inclusion) = G '' closedBall 0 1 := by
      rw [← ball_union_sphere, image_union, hGs, hGb]
      ext w
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hw : φ (B.inclusion x) ∈ g '' closedBall 0 1
        · obtain ⟨d, hd, hdx⟩ := hw
          refine Or.inr ⟨d, ?_, hdx⟩
          have h1 := φ.injective hdx
          rw [hp d hd] at h1
          exact mem_sphere_zero_iff_norm.2 (B.capPoint_eq_surfacePoint (congrArg Subtype.val h1)).1
        · exact Or.inl hw
      · rintro (hw | ⟨d, hd, rfl⟩)
        · rcases B.exists_inclusion_or_cap (φ.symm w) with ⟨x, hx⟩ | ⟨k, d, hd⟩
          · exact ⟨x, by simp [hx]⟩
          · obtain rfl := hκ k
            exact absurd ⟨d, d.2, by simp [g, hp d d.2, hd]⟩ hw
        · exact ⟨B.circle i (circleDir d), (congrArg φ (by
            rw [hp d (sphere_subset_closedBall hd),
              B.cap_of_norm_eq_one (d := ⟨d, sphere_subset_closedBall hd⟩)
                (mem_sphere_zero_iff_norm.1 hd)])).symm⟩
    let G' : C(closedBall (0 : ℂ) 1, TwoSphere) :=
      ⟨fun d => G d, hG.continuousOn.comp_continuous continuous_subtype_val fun d => d.2⟩
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    have hG' : IsEmbedding G' := (G'.continuous.isClosedEmbedding
      fun a b hab => Subtype.ext (hG.injOn a.2 b.2 hab)).isEmbedding
    let ψ : S ≃ₜ closedBall (0 : ℂ) 1 :=
      (φ.isEmbedding.comp B.isEmbedding_inclusion).toHomeomorph.trans
        ((Homeomorph.setCongr (by rw [hrange, image_eq_range]; rfl)).trans hG'.toHomeomorph.symm)
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have : ContractibleSpace S := ψ.contractibleSpace
    exact absurd (inferInstance : Subsingleton (FundamentalGroup S (c 1)))
      (not_subsingleton _)

end Canon

end
