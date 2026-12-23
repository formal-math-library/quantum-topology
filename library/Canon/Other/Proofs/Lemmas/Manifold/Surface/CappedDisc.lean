import Canon.Other.Proofs.Lemmas.Manifold.Circle.Power
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A simply connected surface which caps to a sphere is a disc

If the capped surface of a simply connected surface with boundary is a 2-sphere, then there is
only one boundary circle, as a second one would give a map to the circle without a lift, and the
surface is the closed disc which that circle bounds, by the Jordan–Schoenflies theorem.
-/

noncomputable section

open Set Function Filter Topology Metric

namespace Canon

/-- A space homeomorphic to the 2-sphere less one of its points is a plane. -/
theorem exists_plane_of_homeomorph_sphere {P : Type*} [TopologicalSpace P]
    (φ : P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (a : P) :
    ∃ (ψ : P → ℂ) (χ : C(ℂ, P)), ContinuousOn ψ {a}ᶜ ∧ (∀ w, χ w ≠ a ∧ ψ (χ w) = w) ∧
      ∀ p, p ≠ a → χ (ψ p) = p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let σ := stereographic' 2 (φ a)
  let e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  have hsrc : σ.source = {φ a}ᶜ := stereographic'_source _
  have htgt : σ.target = univ := stereographic'_target _
  have hmem : ∀ {p}, p ≠ a → φ p ∈ σ.source := fun hp => hsrc ▸ fun h => hp (φ.injective h)
  refine ⟨fun p => e.symm (σ (φ p)), ⟨fun w => φ.symm (σ.symm (e w)),
    φ.symm.continuous.comp ((continuousOn_univ.1 (htgt ▸ σ.continuousOn_symm)).comp e.continuous)⟩,
    e.symm.continuous.comp_continuousOn (σ.continuousOn.comp φ.continuous.continuousOn
      fun p hp => hmem hp), fun w => ⟨?_, ?_⟩, fun p hp => ?_⟩
  · intro hw
    have h1 : σ.symm (e w) ∈ σ.source := σ.map_target (htgt ▸ mem_univ _)
    rw [hsrc] at h1
    exact h1 (by simpa using congrArg φ hw)
  · simp [σ.right_inv (show e w ∈ σ.target from htgt ▸ mem_univ _)]
  · simp [σ.left_inv (hmem hp)]

namespace CircleBoundary

variable {S : Type*} [TopologicalSpace S] {κ : Type*} [Fintype κ] [CompactSpace S]
  (B : CircleBoundary S κ)

/-- The tip of the cone on the `i`-th circle. -/
def apex (i : κ) : B.cappedSet := B.cap i ⟨0, by simp⟩

/-- A tip is off the surface. -/
lemma inclusion_ne_apex (i : κ) (x : S) : B.inclusion x ≠ B.apex i := fun h => by
  simpa using (B.capPoint_eq_surfacePoint (congrArg Subtype.val h).symm).1

/-- Only the centre of a cap is its tip. -/
lemma cap_ne_apex {i : κ} {d : closedBall (0 : ℂ) 1} (hd : (d : ℂ) ≠ 0) :
    B.cap i d ≠ B.apex i := fun h =>
  hd (congrArg Subtype.val ((B.isEmbedding_cap i).injective h))

/-- A tip is off the other caps. -/
lemma apex_ne_cap {i j : κ} (hij : i ≠ j) (d : closedBall (0 : ℂ) 1) : B.cap i d ≠ B.apex j :=
  fun h => hij (B.capPoint_inj (by simp) (congrArg Subtype.val h).symm).1.symm

variable (h : IsTopologicalManifoldWithBoundary 2 S)

include h in
/-- When the capped surface of a simply connected surface is a sphere, there is at most one
boundary circle. -/
theorem subsingleton_of_homeomorph_sphere [SimplyConnectedSpace S]
    (φ : B.cappedSet ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Subsingleton κ := by
  classical
  refine ⟨fun i j => ?_⟩
  by_contra hij
  have := h.t2Space
  have : LocallyPathConnectedSpace S := by
    choose e he using h.exists_chart
    let : ChartedSpace (EuclideanHalfSpace 2) S :=
      { atlas := range e
        chartAt := e
        mem_chart_source := he
        chart_mem_atlas := fun x => mem_range_self x }
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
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
  obtain ⟨G, hG⟩ := HasLiftableMaps.of_simplyConnected.exists_lift_circle D
    ⟨univ, isCompact_univ, 1, fun y hy => absurd (mem_univ y) hy⟩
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

include h in
/-- When the capped surface of a simply connected surface with boundary is a sphere, the surface
is a closed disc. -/
theorem nonempty_homeomorph_closedBall [SimplyConnectedSpace S]
    (hb : (manifoldBoundary 2 S).Nonempty)
    (φ : B.cappedSet ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Nonempty (S ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  classical
  have := h.t2Space
  have := B.subsingleton_of_homeomorph_sphere h φ
  obtain ⟨i, -⟩ : ∃ i, (range (B.circle i)).Nonempty := by
    obtain ⟨y, hy⟩ := hb
    rw [← B.iUnion_circle] at hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact ⟨i, y, hi⟩
  obtain ⟨ψ, χ, hψ, hχ, hχψ⟩ := exists_plane_of_homeomorph_sphere φ (B.apex i)
  let E : S → ℂ := fun x => ψ (B.inclusion x)
  have hE : Continuous E :=
    hψ.comp_continuous B.inclusion.continuous fun x => B.inclusion_ne_apex i x
  have hEi : Injective E := fun x y hxy => B.isEmbedding_inclusion.injective (by
    rw [← hχψ _ (B.inclusion_ne_apex i x), ← hχψ _ (B.inclusion_ne_apex i y)]
    exact congrArg χ hxy)
  obtain ⟨F, hFc, hFi, hFS, hFo, hFb, -, hfr⟩ := exists_jordan_disc
    (γ := E ∘ B.circle i) (hE.comp (B.circle i).continuous) (hEi.comp (B.circle_injective i))
  set Ω := F '' ball 0 1 with hΩ
  have hsplit : ∀ A : Set ℂ, IsPreconnected A → Disjoint A (range (E ∘ B.circle i)) →
      (A ∩ Ω).Nonempty → A ⊆ Ω := fun A hA hd hne => by
    refine hA.subset_left_of_subset_union hFo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun w hw => ?_) hne
    by_contra hw'
    rw [mem_union, mem_compl_iff, not_or, not_not] at hw'
    exact disjoint_left.1 hd hw (hfr ▸ hFo.frontier_eq ▸ ⟨hw'.2, hw'.1⟩)
  -- the cap less its tip
  let m : ℝ × Circle → closedBall (0 : ℂ) 1 := fun p =>
    ⟨((max 0 (min p.1 1) : ℝ) : ℂ) * p.2, by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_right _ _)⟩
  have hm : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set Circle), ‖(m p : ℂ)‖ = p.1 := fun p hp => by
    show ‖((max 0 (min p.1 1) : ℝ) : ℂ) * p.2‖ = p.1
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      min_eq_left hp.1.2.le, max_eq_right hp.1.1.le, abs_of_pos hp.1.1]
  let Q := (fun p => ψ (B.cap i (m p))) '' (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Circle))
  have hne : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set Circle), B.cap i (m p) ≠ B.apex i := fun p hp =>
    B.cap_ne_apex fun h0 => by
      have := hm p hp
      rw [h0, norm_zero] at this
      linarith [hp.1.1]
  have hQ : IsPreconnected Q := by
    have : PreconnectedSpace Circle :=
      (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
    refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (hψ.comp
      ((B.cap i).continuous.comp (Continuous.subtype_mk (by fun_prop) _)).continuousOn hne)
  have hQγ : Disjoint Q (range (E ∘ B.circle i)) := disjoint_left.2 <| by
    rintro _ ⟨p, hp, rfl⟩ ⟨z, hz⟩
    have e1 := congrArg χ hz
    simp only [E, Function.comp_apply] at e1
    rw [hχψ _ (B.inclusion_ne_apex i _), hχψ _ (hne p hp)] at e1
    have h1 := (B.capPoint_eq_surfacePoint (congrArg Subtype.val e1).symm).1
    rw [hm p hp] at h1
    linarith [hp.1.2]
  have hcov : ∀ w, w ∈ range E ∨ w ∈ Q := fun w => by
    rcases B.exists_inclusion_or_cap (χ w) with ⟨x, hx⟩ | ⟨l, d, hd⟩
    · exact Or.inl ⟨x, by simp only [E, hx, (hχ w).2]⟩
    · obtain rfl := Subsingleton.elim l i
      have hd1 : ‖(d : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 d.2
      rcases hd1.lt_or_eq with hlt | heq
      · have h0 : 0 < ‖(d : ℂ)‖ := norm_pos_iff.2 fun h0 => (hχ w).1 (by
          rw [← hd]
          exact congrArg (B.cap l) (Subtype.ext h0))
        refine Or.inr ⟨(‖(d : ℂ)‖, circleDir d), ⟨⟨h0, hlt⟩, mem_univ _⟩, ?_⟩
        have : m (‖(d : ℂ)‖, circleDir d) = d := Subtype.ext (by
          simp [m, min_eq_left hd1, norm_mul_circleDir])
        simp only [this, hd, (hχ w).2]
      · exact Or.inl ⟨B.circle l (circleDir d), by
          simp only [E, ← B.cap_of_norm_eq_one heq, hd, (hχ w).2]⟩
  have hQΩ : Disjoint Q Ω := disjoint_left.2 fun w hwQ hwΩ => by
    have hQb : Bornology.IsBounded Q := hFb.subset (hsplit Q hQ hQγ ⟨w, hwQ, hwΩ⟩)
    exact NormedSpace.unbounded_univ ℝ ℂ (((isCompact_range hE).isBounded.union hQb).subset
      fun v _ => hcov v)
  let J := E '' manifoldInterior 2 S
  have hJγ : Disjoint J (range (E ∘ B.circle i)) := disjoint_left.2 <| by
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz⟩
    obtain rfl := hEi hz
    exact (B.iUnion_circle.subset (mem_iUnion_of_mem i ⟨z, rfl⟩)) hx
  have hΩJ : Ω ⊆ J := fun w hw => by
    rcases hcov w with ⟨x, rfl⟩ | hwQ
    · refine ⟨x, by_contra fun hx => ?_, rfl⟩
      obtain ⟨l, z, rfl⟩ := mem_iUnion.1 (B.iUnion_circle.symm.subset hx)
      obtain rfl := Subsingleton.elim l i
      have hf : E (B.circle l z) ∈ frontier Ω := hfr.symm ▸ ⟨z, rfl⟩
      rw [hFo.frontier_eq] at hf
      exact hf.2 hw
    · exact absurd hw (disjoint_left.1 hQΩ hwQ)
  have hJΩ : J ⊆ Ω := by
    refine hsplit J ((h.isPreconnected_manifoldInterior).image _ hE.continuousOn) hJγ ?_
    have h0 : F 0 ∈ Ω := mem_image_of_mem F (mem_ball_self one_pos)
    exact ⟨F 0, hΩJ h0, h0⟩
  have hrange : range E = F '' closedBall 0 1 := by
    rw [← ball_union_sphere, image_union, hFS, ← hΩ]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ manifoldInterior 2 S
      · exact Or.inl (hJΩ ⟨x, hx, rfl⟩)
      · obtain ⟨l, z, rfl⟩ := mem_iUnion.1 (B.iUnion_circle.symm.subset hx)
        obtain rfl := Subsingleton.elim l i
        exact Or.inr ⟨z, rfl⟩
    · exact union_subset (fun w hw => image_subset_range E _ (hΩJ hw)) (range_comp_subset_range _ E)
  let e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let F' : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun d => F d, hFc.comp_continuous continuous_subtype_val fun d => d.2⟩
  have hF' : IsEmbedding F' := (F'.continuous.isClosedEmbedding
    fun a b hab => Subtype.ext (hFi a.2 b.2 hab)).isEmbedding
  exact ⟨(hE.isClosedEmbedding hEi).isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr (by rw [hrange, image_eq_range]; rfl)).trans
      (hF'.toHomeomorph.symm.trans (e.toHomeomorph.subtype (q := (· ∈ closedBall 0 1))
        fun d => by simp)))⟩

end CircleBoundary

end Canon
