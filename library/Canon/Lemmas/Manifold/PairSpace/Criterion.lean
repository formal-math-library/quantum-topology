/-
Two-forms with boundary values on polar domains are two-forms on a manifold with corners.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ChartPullback
import Canon.Lemmas.Manifold.DifferentialForm.DenseExtension
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.Manifold.Propagator.BoundaryValue
import Canon.Lemmas.Manifold.PullbackCongr

/-!
# Boundary values on polar domains and on a manifold with corners

Let `β : C → M × M` be a smooth map from a manifold with corners that is a diffeomorphism over an
open set `D` of pairs of points, and let `γ` be a map from the rest of `C` to the unit sphere of
`ℝ³`.  Let polar maps to `M × M` lift to `C` and have smooth local sections there.  Then a two-form
on `D` has on all polar domains the boundary values given by their directions
(`Manifold.HasBoundaryValue`) if and only if it extends to a smooth form on `C` which restricts on
the rest of `C` to the pull-back by `γ` of the invariant form of the sphere.

## Main definitions

* `Manifold.IsPolarMap D Q dom depth G`: `Q` is a polar map for `D`.
* `Manifold.LiftsTo J β γ Q dom depth G`: it lifts to `C`.
* `Manifold.HasSectionAt J β c Q dom`: it has a smooth section near the point `c`.
* `Manifold.RestrictsToDirection J B γ θ`: the restriction of `θ` to `B` is the pull-back by `γ`.

## Main results

* `Manifold.hasBoundaryValue_of_isSmoothForm`: a form on `C` has boundary values on polar domains.
* `Manifold.exists_isSmoothFormOn_of_hasBoundaryValue`: boundary values give a form near a point of
  `C`.
* `Manifold.exists_isSmoothForm_of_forall_local`: such local forms give a form on `C`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {C : Type*} [TopologicalSpace C] [ChartedSpace H C]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}

/-- The map `Q` from the part `dom` of a normed space where the linear forms `depth` are not
negative is smooth, sends the points where they are positive, and no others, to `D`, and `G` is
smooth without zeros on the faces. -/
structure IsPolarMap (D : Set (M × M)) (Q : P → M × M) (dom : Set P) (depth : Fin k → P →L[ℝ] ℝ)
    (G : P → E₃) : Prop where
  /-- The domain is open in the set where the linear forms are not negative. -/
  exists_isOpen : ∃ V, IsOpen V ∧ dom = V ∩ {q | ∀ i, 0 ≤ depth i q}
  /-- The linear forms are independent. -/
  exists_depth : ∀ x : Fin k → ℝ, ∃ w, ∀ i, depth i w = x i
  /-- The map is smooth. -/
  contMDiffAt : ∀ q ∈ dom, ContMDiffAt 𝓘(ℝ, P) I₂ ∞ Q q
  /-- The faces are the preimage of the complement of `D`. -/
  mem_iff : ∀ q ∈ dom, Q q ∈ D ↔ ∀ i, 0 < depth i q
  /-- The direction is smooth on the faces. -/
  contDiffAt : ∀ q ∈ dom, (∃ i, depth i q = 0) → ContDiffAt ℝ ∞ G q
  /-- The direction has no zeros there. -/
  ne_zero : ∀ q ∈ dom, (∃ i, depth i q = 0) → G q ≠ 0

namespace IsPolarMap

variable {D : Set (M × M)} {Q : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : P → E₃}

/-- The linear forms are not negative on the domain. -/
theorem depth_nonneg (h : IsPolarMap D Q dom depth G) {q : P} (hq : q ∈ dom) (i : Fin k) :
    0 ≤ depth i q := by
  obtain ⟨V, -, rfl⟩ := h.exists_isOpen
  exact hq.2 i

/-- Directions in which the linear forms do not decrease lead into the domain. -/
theorem eventually_mem (h : IsPolarMap D Q dom depth G) {q : P} (hq : q ∈ dom) {w : P}
    (hw : ∀ i, 0 ≤ depth i w) : ∀ᶠ t : ℝ in 𝓝[>] 0, q + t • w ∈ dom := by
  have hc : Tendsto (fun t : ℝ => q + t • w) (𝓝[>] 0) (𝓝 q) := by
    have : Continuous fun t : ℝ => q + t • w := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨V, hV, rfl⟩ := h.exists_isOpen
  filter_upwards [hc.eventually (hV.mem_nhds hq.1), self_mem_nhdsWithin] with t ht ht0
  exact ⟨ht, fun i => by
    rw [map_add, map_smul, smul_eq_mul]
    exact add_nonneg (hq.2 i) (mul_nonneg (le_of_lt ht0) (hw i))⟩

/-- The points where the linear forms are positive are dense in the domain. -/
theorem subset_closure (h : IsPolarMap D Q dom depth G) :
    dom ⊆ closure {q | q ∈ dom ∧ ∀ i, 0 < depth i q} := fun q hq => by
  obtain ⟨w, hw⟩ := h.exists_depth fun _ => 1
  have hc : Tendsto (fun t : ℝ => q + t • w) (𝓝[>] 0) (𝓝 q) := by
    have : Continuous fun t : ℝ => q + t • w := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [h.eventually_mem hq fun i => by rw [hw]; exact zero_le_one, self_mem_nhdsWithin]
    with t ht ht0
  refine ⟨ht, fun i => ?_⟩
  rw [map_add, map_smul, smul_eq_mul, hw, mul_one]
  exact add_pos_of_nonneg_of_pos (h.depth_nonneg hq i) ht0

/-- The domain of a polar map has unique differentials. -/
theorem uniqueDiffOn (h : IsPolarMap D Q dom depth G) : UniqueDiffOn ℝ dom := by
  obtain ⟨V, hV, rfl⟩ := h.exists_isOpen
  obtain ⟨w, hw⟩ := h.exists_depth fun _ => 1
  have hconv : Convex ℝ {q | ∀ i, 0 ≤ depth i q} := by
    rw [ofPred_forall]
    exact convex_iInter fun i => (convex_Ici (0 : ℝ)).is_linear_preimage (depth i).isLinear
  have hint : (interior {q | ∀ i, 0 ≤ depth i q}).Nonempty := by
    refine ⟨w, mem_interior_iff_mem_nhds.2 (eventually_all.2 fun i => ?_)⟩
    have h1 : 0 < depth i w := by rw [hw]; exact one_pos
    exact ((depth i).continuous.continuousAt.eventually (lt_mem_nhds h1)).mono fun _ => le_of_lt
  rw [inter_comm]
  exact (uniqueDiffOn_convex hconv hint).inter hV

end IsPolarMap

/-- Near the points of its faces the polar map `Q` lifts through `β` to maps to `C`, smooth in the
charts, at whose values on the faces `γ` is the normalised direction `G`. -/
def LiftsTo (β : C → M × M) (γ : C → E₃) (Q : P → M × M) (dom : Set P)
    (depth : Fin k → P →L[ℝ] ℝ) (G : P → E₃) : Prop :=
  ∀ a ∈ dom, (∃ i, depth i a = 0) → ∃ (c : C) (U : Set P) (ν : P → E),
    IsOpen U ∧ a ∈ U ∧ ContDiffOn ℝ ∞ ν (U ∩ dom) ∧ ∀ b ∈ U ∩ dom,
      ν b ∈ (extChartAt J c).target ∧ β ((extChartAt J c).symm (ν b)) = Q b ∧
        ((∃ i, depth i b = 0) → G b = ‖G b‖ • γ ((extChartAt J c).symm (ν b)))

/-- Near the point `c` the map `β` factors through the polar map `Q`, smoothly in the chart. -/
def HasSectionAt (β : C → M × M) (c : C) (Q : P → M × M) (dom : Set P) : Prop :=
  ∃ (U : Set E) (σ : E → P), IsOpen U ∧ extChartAt J c c ∈ U ∧ ContDiffOn ℝ ∞ σ U ∧
    ∀ z ∈ U ∩ (extChartAt J c).target, σ z ∈ dom ∧ Q (σ z) = β ((extChartAt J c).symm z)

/-- The restriction of the two-form `θ` to the subset `B` is the pull-back by `γ` of the form of
total integral one on the sphere: so is its pull-back to every smooth surface in `B`. -/
def RestrictsToDirection (B : Set C) (γ : C → E₃)
    (θ : (c : C) → TangentSpace J c [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin 2) → C, ContMDiff (𝓡 2) J ∞ f → (∀ u, f u ∈ B) →
    pullback (𝓡 2) J f θ = directionAngle (𝓡 2) (γ ∘ f)

variable {J} [IsManifold J ∞ C] {β : C → M × M} {γ : C → E₃} {D : Set (M × M)} {Q : P → M × M}
  {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : P → E₃}
  {η : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A map applied to a pair of vectors. -/
private theorem comp_pair {V : Type*} (L : P → V) (a b : P) : L ∘ ![a, b] = ![L a, L b] := by
  ext j : 1
  fin_cases j <;> rfl

omit [TopologicalSpace M] [ChartedSpace E₃ M] in
/-- The solid angle of a map is that of its direction. -/
theorem directionAngle_eq_of_eq_norm_smul {q : P} (hG : DifferentiableAt ℝ G q) (h0 : G q ≠ 0)
    {ε : P → E₃} (h : ∀ᶠ x in 𝓝 q, G x = ‖G x‖ • ε x) :
    directionAngle 𝓘(ℝ, P) ε q = directionAngle 𝓘(ℝ, P) G q := by
  have hε : ε =ᶠ[𝓝 q] fun x => ‖G x‖⁻¹ • G x := by
    filter_upwards [h, hG.continuousAt.eventually_ne h0] with x hx hx0
    rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.2 hx0), ← hx]
  rw [directionAngle_congr hε]
  exact directionAngle_smul (c := fun x => ‖G x‖⁻¹) hG
    ((hG.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)) (inv_pos.2 (norm_pos_iff.2 h0))

/-- **Boundary values give a form near a point of `C`.**  If the two-form `η` has boundary values on
the domain of a polar map which lifts to `C` and has a section near `c`, its pull-back extends near
`c` to a smooth form, the restriction of which is the pull-back by `γ`. -/
theorem exists_isSmoothFormOn_of_hasBoundaryValue [T2Space C] (hdense : Dense (β ⁻¹' D))
    (hinj : InjOn β (β ⁻¹' D)) (hQ : IsPolarMap D Q dom depth G)
    (hL : LiftsTo J β γ Q dom depth G) {c : C} (hc : β c ∉ D) (hS : HasSectionAt J β c Q dom)
    (hη : HasBoundaryValue η Q dom depth G) :
    ∃ (W : Set C) (θ : (c : C) → TangentSpace J c [⋀^Fin 2]→L[ℝ] ℝ), IsOpen W ∧ c ∈ W ∧
      IsSmoothFormOn J W θ ∧ (∀ y ∈ W, β y ∈ D → θ y = pullback J I₂ β η y) ∧
      ∀ f : EuclideanSpace ℝ (Fin 2) → C, ContMDiff (𝓡 2) J ∞ f → (∀ u, β (f u) ∉ D) →
        ∀ u, f u ∈ W → pullback (𝓡 2) J f θ u = directionAngle (𝓡 2) (γ ∘ f) u := by
  obtain ⟨U, σ, hU, hcU, hσ, hσD⟩ := hS
  obtain ⟨F, hF, hFe, hFG⟩ := hη
  set φ := extChartAt J c with hφ
  set s : C → P := σ ∘ φ with hs
  have hW₀ : IsOpen (φ.source ∩ φ ⁻¹' U) :=
    (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c) hU
  have hsW : ∀ y ∈ φ.source ∩ φ ⁻¹' U, s y ∈ dom ∧ Q (s y) = β y := fun y hy => by
    have := hσD (φ y) ⟨hy.2, φ.map_source hy.1⟩
    rwa [φ.left_inv hy.1] at this
  have hsm : ∀ y ∈ φ.source ∩ φ ⁻¹' U, ContMDiffAt J 𝓘(ℝ, P) ∞ s y := fun y hy => by
    have h1 : ContMDiffAt J 𝓘(ℝ, E) ∞ φ y := contMDiffAt_extChartAt' (by
      rw [← extChartAt_source (I := J)]
      exact hy.1)
    exact ((hσ.contDiffAt (hU.mem_nhds hy.2)).contMDiffAt).comp y h1
  have hcW : c ∈ φ.source ∩ φ ⁻¹' U := ⟨mem_extChartAt_source c, hcU⟩
  have hface : ∀ y ∈ φ.source ∩ φ ⁻¹' U, β y ∉ D → ∃ i, depth i (s y) = 0 := fun y hy hyD => by
    by_contra h
    push Not at h
    obtain ⟨hdom, hQy⟩ := hsW y hy
    refine hyD (hQy ▸ (hQ.mem_iff _ hdom).2 fun i => lt_of_le_of_ne ?_ (h i).symm)
    exact hQ.depth_nonneg hdom i
  -- the lift of the section is the identity
  obtain ⟨c', U', ν, hU', hcU', hν, hνD⟩ := hL _ (hsW c hcW).1 (hface c hcW hc)
  set W : Set C := (φ.source ∩ φ ⁻¹' U) ∩ s ⁻¹' U' with hWdef
  have hsc : ContinuousOn s (φ.source ∩ φ ⁻¹' U) := fun y hy =>
    (hsm y hy).continuousAt.continuousWithinAt
  have hW : IsOpen W := hsc.isOpen_inter_preimage hW₀ hU'
  have hid : EqOn ((extChartAt J c').symm ∘ ν ∘ s) id W := by
    have hcont : ContinuousOn ((extChartAt J c').symm ∘ ν ∘ s) W :=
      (continuousOn_extChartAt_symm c').comp
        ((hν.continuousOn.comp (hsc.mono inter_subset_left)) fun y hy => ⟨hy.2, (hsW y hy.1).1⟩)
        fun y hy => (hνD _ ⟨hy.2, (hsW y hy.1).1⟩).1
    refine EqOn.of_subset_closure (s := W ∩ β ⁻¹' D) (fun y hy => ?_) hcont continuousOn_id
      inter_subset_left (hdense.open_subset_closure_inter hW)
    have h1 : β ((extChartAt J c').symm (ν (s y))) = β y :=
      (hνD _ ⟨hy.1.2, (hsW y hy.1.1).1⟩).2.1.trans (hsW y hy.1.1).2
    exact hinj (by rw [mem_preimage, Function.comp_apply, Function.comp_apply, h1]; exact hy.2) hy.2
      h1
  have hγ : ∀ y ∈ W, β y ∉ D → G (s y) = ‖G (s y)‖ • γ y := fun y hy hyD => by
    have := (hνD _ ⟨hy.2, (hsW y hy.1).1⟩).2.2 (hface y hy.1 hyD)
    rwa [show (extChartAt J c').symm (ν (s y)) = y from hid hy] at this
  refine ⟨W, pullback J 𝓘(ℝ, P) s F, hW, ⟨hcW, hcU'⟩,
    isSmoothFormOn_pullback_of_contDiffOn hW (fun y hy => hsm y hy.1) (fun y hy => (hsW y hy.1).1)
      hF, fun y hy hyD => ?_, fun f hf hfD u hu => ?_⟩
  · have hpos : ∀ i, 0 < depth i (s y) :=
      (hQ.mem_iff _ (hsW y hy.1).1).1 (by rw [(hsW y hy.1).2]; exact hyD)
    rw [pullback_apply_congr (I' := 𝓘(ℝ, P)) (η := F) (η' := pullback 𝓘(ℝ, P) I₂ Q η)
      (hFe _ (hsW y hy.1).1 hpos),
      pullback_pullback_apply ((hsm y hy.1).mdifferentiableAt (by simp))
        ((hQ.contMDiffAt _ (hsW y hy.1).1).mdifferentiableAt (by simp))]
    exact pullback_congr (eventually_of_mem (hW₀.mem_nhds hy.1) fun z hz => (hsW z hz).2) η
  · set g : EuclideanSpace ℝ (Fin 2) → P := s ∘ f with hg
    have hfW : ∀ᶠ u' in 𝓝 u, f u' ∈ W := hf.continuous.continuousAt.eventually (hW.mem_nhds hu)
    have hgd : DifferentiableAt ℝ g u := by
      have := (hsm _ hu.1).comp u (hf u)
      exact (contMDiffAt_iff_contDiffAt.1 this).differentiableAt (by simp)
    obtain ⟨i, hi⟩ := hface _ hu.1 (hfD u)
    -- the depth has a minimum
    have hker : ∀ v, depth i (fderiv ℝ g u v) = 0 := fun v => by
      have hmin : IsLocalMin (fun u' => depth i (g u')) u := by
        filter_upwards [hfW] with u' hu'
        show depth i (s (f u)) ≤ depth i (s (f u'))
        rw [hi]
        exact hQ.depth_nonneg (hsW _ hu'.1).1 i
      have h1 := hmin.fderiv_eq_zero
      have h2 : HasFDerivAt (fun u' => depth i (g u')) ((depth i).comp (fderiv ℝ g u)) u :=
        (depth i).hasFDerivAt.comp u hgd.hasFDerivAt
      rw [h2.fderiv] at h1
      exact DFunLike.congr_fun h1 v
    have hdom := (hsW _ hu.1).1
    have hGs : ContDiffAt ℝ ∞ G (g u) := hQ.contDiffAt _ hdom ⟨i, hi⟩
    have hG0 : G (g u) ≠ 0 := hQ.ne_zero _ hdom ⟨i, hi⟩
    have hGd : DifferentiableAt ℝ G (g u) := hGs.differentiableAt (by simp)
    have hGg : DifferentiableAt ℝ (G ∘ g) u := hGd.comp u hgd
    refine (pullback_pullback_apply ((hf u).mdifferentiableAt (by simp))
      ((hsm _ hu.1).mdifferentiableAt (by simp)) (I'' := 𝓘(ℝ, P)) F).trans (Eq.trans ?_
        (directionAngle_eq_of_eq_norm_smul (ε := γ ∘ f) hGg hG0
          (hfW.mono fun u' hu' => hγ _ hu' (hfD u'))).symm)
    rw [directionAngle_self]
    refine ContinuousAlternatingMap.ext fun (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) => ?_
    obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨v 0, v 1, by ext i : 1; fin_cases i <;> rfl⟩
    have h1 : pullback (𝓡 2) 𝓘(ℝ, P) (s ∘ f) F u ![a, b] =
        F (g u) (⇑(fderiv ℝ g u) ∘ ![a, b]) :=
      (pullback_apply (I' := 𝓘(ℝ, P)) _ F u _).trans (by rw [mfderiv_eq_fderiv]; rfl)
    have h2 := hFG i (g u) hdom hi (fderiv ℝ g u a) (fderiv ℝ g u b) (hker a) (hker b)
    refine h1.trans ?_
    rw [comp_pair, h2]
    show _ = solidAngleForm (G (g u)) (⇑(fderiv ℝ (G ∘ g) u) ∘ ![a, b])
    rw [comp_pair, fderiv_comp u hGd hgd]
    rfl

/-- **Boundary values give a form on `C`**, if they do near every point over the complement of
`D`. -/
theorem exists_isSmoothForm_of_forall_local [IsManifold (𝓡 3) ∞ M] (hβ : ContMDiff J I₂ ∞ β)
    (hD : IsOpen D) (hdense : Dense (β ⁻¹' D)) (hη : IsSmoothFormOn I₂ D η)
    (hloc : ∀ c, β c ∉ D → ∃ (W : Set C) (θ : (c : C) → TangentSpace J c [⋀^Fin 2]→L[ℝ] ℝ),
      IsOpen W ∧ c ∈ W ∧ IsSmoothFormOn J W θ ∧ (∀ y ∈ W, β y ∈ D → θ y = pullback J I₂ β η y) ∧
        ∀ f : EuclideanSpace ℝ (Fin 2) → C, ContMDiff (𝓡 2) J ∞ f → (∀ u, β (f u) ∉ D) →
          ∀ u, f u ∈ W → pullback (𝓡 2) J f θ u = directionAngle (𝓡 2) (γ ∘ f) u) :
    ∃ θ : (c : C) → TangentSpace J c [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm J θ ∧
      (∀ c, β c ∈ D → θ c = pullback J I₂ β η c) ∧ RestrictsToDirection J (β ⁻¹' D)ᶜ γ θ := by
  obtain ⟨θ, hθ, he⟩ := exists_isSmoothForm_of_local (η := pullback J I₂ β η) hdense fun c => by
    by_cases hc : β c ∈ D
    · exact ⟨β ⁻¹' D, pullback J I₂ β η, hD.preimage hβ.continuous, hc,
        hη.pullback (hD.preimage hβ.continuous) (fun x _ => hβ x) fun _ hx => hx, fun _ _ => rfl⟩
    · obtain ⟨W, θ, hW, hcW, hθ, he, -⟩ := hloc c hc
      exact ⟨W, θ, hW, hcW, hθ, fun y hy => he y hy.1 hy.2⟩
  refine ⟨θ, hθ, he, fun f hf hfD => funext fun u => ?_⟩
  obtain ⟨W, θ', hW, hcW, hθ', he', hr⟩ := hloc _ (hfD u)
  rw [← hr f hf hfD u hcW]
  exact pullback_apply_congr ((hθ.isSmoothFormOn W).eq_of_dense hW hθ' hdense
    (fun y hy => (he y hy.2).trans (he' y hy.1 hy.2).symm) hcW)

/-- Near a point of an open set there is a smooth map from the plane to the set whose differential
at the origin sends the standard basis to two given vectors, and which stays in the plane they
span. -/
theorem exists_surface {U : Set P} (hU : IsOpen U) {q : P} (hq : q ∈ U) (a b : P) :
    ∃ m : EuclideanSpace ℝ (Fin 2) → P, ContDiff ℝ ∞ m ∧ m 0 = q ∧ (∀ u, m u ∈ U) ∧
      (∀ u, ∃ x y : ℝ, m u = q + (x • a + y • b)) ∧
      fderiv ℝ m 0 (EuclideanSpace.single 0 1) = a ∧
      fderiv ℝ m 0 (EuclideanSpace.single 1 1) = b := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU q hq
  set R : ℝ := δ / (‖a‖ + ‖b‖ + 1) with hR
  have hab : 0 < ‖a‖ + ‖b‖ + 1 := by positivity
  have hR0 : 0 < R := div_pos hδ hab
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨R / 2, R, by positivity, by linarith⟩
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight b
  have hL : ∀ u, L u = u 0 • a + u 1 • b := fun u => rfl
  have hLn : ∀ u, ‖L u‖ ≤ ‖u‖ * (‖a‖ + ‖b‖) := fun u => by
    rw [hL, mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul] <;>
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ _) (norm_nonneg _)
  have hd : fderiv ℝ (fun u => q + χ u • L u) 0 = L := by
    have h1 : (fun u => q + χ u • L u) =ᶠ[𝓝 0] fun u => q + L u := by
      filter_upwards [χ.eventuallyEq_one] with u hu
      rw [hu, Pi.one_apply, one_smul]
    rw [h1.fderiv_eq]
    exact (L.hasFDerivAt.const_add q).fderiv
  refine ⟨fun u => q + χ u • L u, contDiff_const.add (χ.contDiff.smul L.contDiff), by simp,
    fun u => hδU ?_, fun u => ⟨χ u * u 0, χ u * u 1, by
      simp only [hL, smul_add, smul_smul]⟩, by rw [hd, hL]; simp, by rw [hd, hL]; simp⟩
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
  by_cases hu : ‖u‖ < R
  · calc χ u * ‖L u‖ ≤ 1 * (‖u‖ * (‖a‖ + ‖b‖)) :=
        mul_le_mul χ.le_one (hLn u) (norm_nonneg _) zero_le_one
      _ ≤ R * (‖a‖ + ‖b‖) := by rw [one_mul]; gcongr
      _ < R * (‖a‖ + ‖b‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hR0
      _ = δ := by rw [hR, div_mul_cancel₀ _ hab.ne']
  · rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.1 hu), zero_mul]
    exact hδ

/-- **A form on `C` has boundary values on polar domains.** -/
theorem hasBoundaryValue_of_isSmoothForm [IsManifold (𝓡 3) ∞ M] (hβ : ContMDiff J I₂ ∞ β)
    (hη : IsSmoothFormOn I₂ D η) (hQ : IsPolarMap D Q dom depth G)
    (hL : LiftsTo J β γ Q dom depth G) {θ : (c : C) → TangentSpace J c [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : IsSmoothForm J θ) (he : ∀ c, β c ∈ D → θ c = pullback J I₂ β η c)
    (hr : RestrictsToDirection J (β ⁻¹' D)ᶜ γ θ) : HasBoundaryValue η Q dom depth G := by
  obtain ⟨V, hV, hVdom⟩ := hQ.exists_isOpen
  set T : Set P := {q | q ∈ dom ∧ ∀ i, 0 < depth i q} with hT
  have hTo : IsOpen T := by
    have h1 : T = V ∩ ⋂ i, {q | 0 < depth i q} := by
      ext q
      simp only [hT, hVdom, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun i => (h.2 i).le⟩, h.2⟩⟩
    rw [h1]
    exact hV.inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (depth i).continuous)
  set f : P → P [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    (η (Q q)).compContinuousLinearMap (mfderiv 𝓘(ℝ, P) I₂ Q q) with hf
  have hloc : ∀ q ∈ dom, ∃ U, IsOpen U ∧ q ∈ U ∧ ∃ Φ : P → P [⋀^Fin 2]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ Φ (dom ∩ U) ∧ (∀ x ∈ T ∩ U, Φ x = f x) ∧
      ∀ i, depth i q = 0 → (∀ j, j ≠ i → 0 < depth j q) → ∀ a b, depth i a = 0 → depth i b = 0 →
        Φ q ![a, b] = solidAngleForm (G q) ![fderiv ℝ G q a, fderiv ℝ G q b] := by
    intro q hq
    by_cases hq0 : ∃ i, depth i q = 0
    · obtain ⟨c, U, ν, hU, hqU, hν, hνD⟩ := hL q hq hq0
      have hUd : UniqueDiffOn ℝ (U ∩ dom) := by
        rw [inter_comm]
        exact hQ.uniqueDiffOn.inter hU
      refine ⟨U, hU, hqU, fun b => (formInChartB J c θ (ν b)).compContinuousLinearMap
        (fderivWithin ℝ ν (U ∩ dom) b), ?_, fun x hx => ?_, fun i hi hj a b ha hb => ?_⟩
      · rw [show dom ∩ U = U ∩ dom from inter_comm _ _]
        exact contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
          (((hθ c).comp hν fun b hb => (hνD b hb).1).prodMk (hν.fderivWithin hUd (by simp)))
      · have hTU : ∀ᶠ y in 𝓝 x, y ∈ T ∩ U := (hTo.inter hU).mem_nhds hx
        have hUx : U ∩ dom ∈ 𝓝 x := hTU.mono fun y hy => ⟨hy.2, hy.1.1⟩
        have hνx : ContDiffAt ℝ ∞ ν x := hν.contDiffAt hUx
        have hs : ContMDiffAt 𝓘(ℝ, P) J ∞ ((extChartAt J c).symm ∘ ν) x :=
          ((contMDiffOn_extChartAt_symm c).comp hν.contMDiffOn
            fun y hy => (hνD y hy).1).contMDiffAt hUx
        have hβx : β (((extChartAt J c).symm ∘ ν) x) = Q x := (hνD x ⟨hx.2, hx.1.1⟩).2.1
        refine Eq.trans ?_ ((pullback_extChartAt_symm_comp (hνx.differentiableAt (by simp))
          (eventually_of_mem hUx fun y hy => (hνD y hy).1) θ).symm.trans ?_)
        · exact congrArg (ContinuousAlternatingMap.compContinuousLinearMap _)
            (fderivWithin_of_mem_nhds hUx)
        rw [pullback_apply_congr (η' := pullback J I₂ β η)
            (he _ (hβx ▸ (hQ.mem_iff x hx.1.1).2 hx.1.2)),
          pullback_pullback_apply (hs.mdifferentiableAt (by simp))
            ((hβ _).mdifferentiableAt (by simp))]
        exact pullback_congr (eventually_of_mem hUx fun y hy => (hνD y hy).2.1) η
      · -- a surface in the face
        have hO : IsOpen (V ∩ U ∩ {x | ∀ j, j ≠ i → 0 < depth j x}) := by
          refine (hV.inter hU).inter ?_
          have : {x : P | ∀ j, j ≠ i → 0 < depth j x} =
              ⋂ j : {j // j ≠ i}, {x | 0 < depth j x} := by
            ext x
            simp
          rw [this]
          exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (depth j).continuous
        obtain ⟨m, hm, hm0, hmO, hmspan, hma, hmb⟩ :=
          exists_surface hO ⟨⟨(hVdom ▸ hq).1, hqU⟩, hj⟩ a b
        have hmi : ∀ u, depth i (m u) = 0 := fun u => by
          obtain ⟨x, y, hxy⟩ := hmspan u
          rw [hxy, map_add, map_add, map_smul, map_smul, hi, ha, hb]
          simp
        have hmdom : ∀ u, m u ∈ U ∩ dom := fun u => ⟨(hmO u).1.2, by
          rw [hVdom]
          refine ⟨(hmO u).1.1, fun j => ?_⟩
          rcases eq_or_ne j i with rfl | hji
          · exact (hmi u).ge
          · exact ((hmO u).2 j hji).le⟩
        have hνm : ContDiff ℝ ∞ (ν ∘ m) := hν.comp_contDiff hm hmdom
        have hft := (contMDiffOn_extChartAt_symm c).comp_contMDiff hνm.contMDiff
          (fun u => (hνD _ (hmdom u)).1) (I := 𝓡 2) (n := ∞)
        have key := congrFun (hr _ hft fun u hu => by
          have h1 : Q (m u) ∈ D := by rw [← (hνD _ (hmdom u)).2.1]; exact hu
          exact ((hQ.mem_iff _ (hmdom u).2).1 h1 i).ne' (hmi u)) 0
        have hmd : DifferentiableAt ℝ m 0 := hm.contDiffAt.differentiableAt (by simp)
        have hGm : DifferentiableAt ℝ (G ∘ m) 0 := by
          refine DifferentiableAt.comp 0 ?_ hmd
          rw [hm0]
          exact (hQ.contDiffAt q hq ⟨i, hi⟩).differentiableAt (by simp)
        have h1 := pullback_extChartAt_symm_comp (c := c)
          (hνm.contDiffAt.differentiableAt (by simp) : DifferentiableAt ℝ (ν ∘ m) 0)
          (Eventually.of_forall fun u => (hνD _ (hmdom u)).1) θ
        have h2 := directionAngle_eq_of_eq_norm_smul hGm
          (ε := γ ∘ (extChartAt J c).symm ∘ ν ∘ m)
          (by rw [Function.comp_apply, hm0]; exact hQ.ne_zero q hq ⟨i, hi⟩)
          (Eventually.of_forall fun u => (hνD _ (hmdom u)).2.2 ⟨i, hmi u⟩)
        have h3 : formInChartB J c θ (ν (m 0)) (⇑(fderiv ℝ (ν ∘ m) 0) ∘
              ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]) =
            solidAngleForm (G (m 0)) (⇑(fderiv ℝ (G ∘ m) 0) ∘
              ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]) :=
          DFunLike.congr_fun (h1.symm.trans (key.trans (h2.trans (directionAngle_self _ _))))
            ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
        have hqUd : q ∈ U ∩ dom := ⟨hqU, hq⟩
        have hνd : fderiv ℝ (ν ∘ m) 0 = (fderivWithin ℝ ν (U ∩ dom) q).comp (fderiv ℝ m 0) := by
          have h4 : HasFDerivWithinAt ν (fderivWithin ℝ ν (U ∩ dom) q) (U ∩ dom) (m 0) := by
            rw [hm0]
            exact ((hν q hqUd).differentiableWithinAt (by simp)).hasFDerivWithinAt
          exact (hasFDerivWithinAt_univ.1 (h4.comp 0 hmd.hasFDerivAt.hasFDerivWithinAt
            fun u _ => hmdom u)).fderiv
        have hGd : fderiv ℝ (G ∘ m) 0 = (fderiv ℝ G q).comp (fderiv ℝ m 0) := by
          have h4 : DifferentiableAt ℝ G (m 0) := by
            rw [hm0]
            exact (hQ.contDiffAt q hq ⟨i, hi⟩).differentiableAt (by simp)
          rw [fderiv_comp 0 h4 hmd, hm0]
        rw [comp_pair, comp_pair, hνd, hGd, hm0] at h3
        simp only [ContinuousLinearMap.comp_apply, hma, hmb] at h3
        show formInChartB J c θ (ν q) (⇑(fderivWithin ℝ ν (U ∩ dom) q) ∘ ![a, b]) = _
        rw [comp_pair]
        exact h3
    · push Not at hq0
      have hqT : q ∈ T := ⟨hq, fun i => (hQ.depth_nonneg hq i).lt_of_ne' (hq0 i)⟩
      refine ⟨T, hTo, hqT, f, fun x hx => ?_, fun x _ => rfl, fun i hi => absurd hi (hq0 i)⟩
      exact (contDiffAt_comp_mfderiv (eventually_of_mem (hTo.mem_nhds hx.2) fun y hy =>
        hQ.contMDiffAt y hy.1) (hη _ ((hQ.mem_iff x hx.1).2 hx.2.2))).contDiffWithinAt
  choose! U hUo hqU Φ hΦ hΦf hΦface using hloc
  obtain ⟨F, hF, hFT, hFG⟩ := exists_extension_of_local (S := dom) (T := T) hQ.subset_closure
    (fun q hq => hq.1) f (G := Φ)
    (fun q hq => by
      filter_upwards [inter_mem_nhdsWithin dom ((hUo q hq).mem_nhds (hqU q hq))] with x hx hxT
        using hΦf q hq x ⟨hxT, hx.2⟩)
    (fun q hq => ⟨U q, hUo q hq, hqU q hq, hΦ q hq⟩)
  refine ⟨F, hF, fun q hq hpos => hFT q ⟨hq, hpos⟩, fun i q hq h0 a b ha hb => ?_⟩
  -- the points of one face only are dense in the face
  obtain ⟨w, hw⟩ := hQ.exists_depth fun j => if j = i then 0 else 1
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, q + t • w ∈ dom := hQ.eventually_mem hq fun j => by
    rw [hw]
    split_ifs
    exacts [le_rfl, zero_le_one]
  have hc : Tendsto (fun t : ℝ => q + t • w) (𝓝[>] 0) (𝓝[dom] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hmem⟩
    have : Continuous fun t : ℝ => q + t • w := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hG := hQ.contDiffAt q hq ⟨i, h0⟩
  have hS : ContDiffAt ℝ ∞ (fun x => (solidAngleForm (G x)).compContinuousLinearMap
      (fderiv ℝ G x)) q :=
    contDiff_alternating_compContinuousLinearMap.contDiffAt.comp q
      (((contDiffAt_solidAngleForm (hQ.ne_zero q hq ⟨i, h0⟩)).comp q hG).prodMk
        (hG.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)))
  have hev : Continuous fun A : P [⋀^Fin 2]→L[ℝ] ℝ => A ![a, b] := by fun_prop
  have l1 := ((hev.tendsto _).comp ((hF.continuousOn q hq).tendsto.comp hc))
  have l2 := ((hev.tendsto _).comp (hS.continuousAt.tendsto.comp
    (hc.mono_right nhdsWithin_le_nhds)))
  have l3 := tendsto_nhds_unique (l1.congr' ?_) l2
  · rw [l3]
    exact congrArg (solidAngleForm (G q)) (comp_pair _ a b)
  · filter_upwards [hmem, self_mem_nhdsWithin] with t ht ht0
    have hdi : depth i (q + t • w) = 0 := by
      rw [map_add, map_smul, h0, hw, if_pos rfl, smul_zero, add_zero]
    have hdj : ∀ j, j ≠ i → 0 < depth j (q + t • w) := fun j hj => by
      rw [map_add, map_smul, hw, if_neg hj, smul_eq_mul, mul_one]
      exact add_pos_of_nonneg_of_pos (hQ.depth_nonneg hq j) ht0
    show F (q + t • w) ![a, b] = _
    rw [hFG _ ht, hΦface _ ht i hdi hdj a b ha hb]
    exact (congrArg (solidAngleForm (G (q + t • w))) (comp_pair _ a b)).symm

end Manifold

end
