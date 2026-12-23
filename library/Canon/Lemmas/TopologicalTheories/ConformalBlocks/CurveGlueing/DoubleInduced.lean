/-
The subgroups induced along two disjoint cuts in either order.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Classes

/-!
# Subgroups induced along two cuts

Let a surface be cut along two disjoint circles in either order, to one surface.  A subgroup of
the classes of that surface induces the same subgroup of the first surface in both orders: a class
which comes in the one order dies on both circles, so comes in the other, and on the twice cut
surface the two classes agree off four points, hence everywhere.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.eq_zero_of_map_eq_zero_of_finite_compl`: classes of
  degree one do not see finitely many points.
* `FarTopology.ConformalBlocks.CurveGlueing.induced_le_induced_of_square`: the inclusion, in a
  form symmetric in the two orders.
-/

open AlgebraicTopology Set Function Filter Topology Metric Manifold
open SingularSimplex SingularCochain
open BordismB (ClosedOrientedManifold Pinch pinchMap)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- **Finitely many points of a surface carry no classes of degree one**: a class which dies on
an open part with finite complement is zero. -/
theorem eq_zero_of_map_eq_zero_of_finite_compl {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace E₂ X] [T2Space X] {f : C(Y, X)}
    (hf : Topology.IsOpenEmbedding f) (hfin : (range f)ᶜ.Finite)
    {d : singularCohomologyB ℤ X ℤ 1} (hd : singularCohomologyB.map ℤ ℤ 1 f d = 0) : d = 0 := by
  classical
  obtain ⟨β, rfl⟩ := singularCohomologyB.exists_mk_eq d
  have hβ := singularCocyclesB_mem_oneCocycles β
  set φ' := singularCocycleMap ℤ ℤ 1 f β
  obtain ⟨G, hG⟩ := exists_potential_of_forall_ofPath_eq_zero
    (singularCocyclesB_mem_oneCocycles φ') (U := univ) fun x γ _ => by
      have e := congrArg (singularCohomologyB.evalLoop ℤ ℤ γ) hd
      rw [map_zero] at e
      exact e
  cases isEmpty_or_nonempty Y with
  | inl hY =>
    have huniv : (univ : Set X).Finite := by simpa [range_eq_empty f] using hfin
    refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ ℤ _ fun x γ => ?_
    have : Finite X := Set.finite_univ_iff.1 huniv
    have hconst : ∀ t, γ t = x := fun t =>
      (isPreconnected_range γ.continuous).subsingleton (mem_range_self t) ⟨0, γ.source⟩
    rw [show γ = Path.refl x from Path.ext (funext hconst)]
    exact map_ofPath_refl hβ _
  | inr hY =>
  let ρ : X → Y := invFun f
  have hρ : ∀ {x}, x ∈ range f → f (ρ x) = x := fun {x} hx => invFun_eq hx
  have hρc : ∀ x ∈ range f, ContinuousAt ρ x := by
    rintro _ ⟨y, rfl⟩
    rw [ContinuousAt, ← hf.map_nhds_eq, tendsto_map'_iff]
    exact tendsto_id.congr' (.of_forall fun z => (leftInverse_invFun hf.injective z).symm) |>.trans
      (congrArg 𝓝 (leftInverse_invFun hf.injective y).symm).le
  have hG₀ : ∀ (a b : X) (γ : Path a b), (∀ t, γ t ∈ range f) →
      (β : singularCochain X ℤ 1) (ofPath γ) = G (ρ b) - G (ρ a) := by
    intro a b γ hγ
    let δ : Path (ρ a) (ρ b) :=
      { toFun := fun t => ρ (γ t)
        continuous_toFun := continuous_iff_continuousAt.2 fun t =>
          (hρc _ (hγ t)).comp γ.continuous.continuousAt
        source' := congrArg ρ γ.source
        target' := congrArg ρ γ.target }
    refine Eq.trans ?_ (hG _ _ δ fun _ => mem_univ _)
    show _ = singularCochainMap ℤ ℤ 1 f _ (ofPath δ)
    rw [singularCochainMap_apply, toSSet_map_ofPath]
    have ea : a = f (ρ a) := (hρ (γ.source ▸ hγ 0)).symm
    have eb : b = f (ρ b) := (hρ (γ.target ▸ hγ 1)).symm
    rw [← ofPath_cast (δ.map f.continuous) ea eb]
    exact congrArg (fun γ' : Path a b => (β : singularCochain X ℤ 1) (ofPath γ'))
      (Path.ext (funext fun t => (hρ (hγ t)).symm))
  have hplane : ∀ x : X, ∃ ι : E₂ → X, IsOpenEmbedding ι ∧ ι 0 = x ∧
      range ι ⊆ ((range f)ᶜ \ {x})ᶜ := fun x =>
    exists_isOpenEmbedding_plane (hfin.sdiff).isClosed.isOpen_compl fun h => h.2 rfl
  choose ι hι hι0 hιU using hplane
  choose pot hpot using fun x => exists_potential_plane hβ (hι x)
  have hsub : ∀ x, range (ι x) \ {ι x 0} ⊆ range f := fun x y hy => by_contra fun h =>
    hιU x hy.1 ⟨h, fun e => hy.2 (e.trans (hι0 x).symm)⟩
  have hconst : ∀ x, ∃ r, ∀ y ∈ range (ι x) \ {ι x 0}, G (ρ y) = pot x y + r := fun x => by
    have hPC := isPathConnected_range_diff (hι x)
    obtain ⟨y₀, hy₀⟩ := hPC.nonempty
    refine ⟨G (ρ y₀) - pot x y₀, fun y hy => ?_⟩
    have := potential_sub_eq hPC (fun a b γ hγ => hpot x a b γ fun t => (hγ t).1)
      (f' := fun z => G (ρ z)) (fun a b γ hγ => hG₀ a b γ fun t => hsub x (hγ t)) hy₀ hy
    linarith
  choose r hr using hconst
  let P : X → ℤ := fun x => if x ∈ range f then G (ρ x) else pot x x + r x
  have hP : ∀ x ∉ range f, ∀ y ∈ range (ι x), P y = pot x y + r x := fun x hx y hy => by
    by_cases hyx : y = ι x 0
    · rw [hyx, hι0]
      simp only [P, if_neg hx]
    · simp only [P, if_pos (hsub x ⟨hy, hyx⟩)]
      exact hr x y ⟨hy, hyx⟩
  refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ ℤ _ fun x γ => ?_
  refine (map_ofPath_eq_sub_of_local hβ P (fun z => ?_) γ).trans (sub_self _)
  by_cases hz : z ∈ range f
  · refine ⟨range f, hf.isOpen_range.mem_nhds hz, fun a c δ hδ => ?_⟩
    simp only [P, if_pos (δ.target ▸ hδ 1 : c ∈ range f), if_pos (δ.source ▸ hδ 0 : a ∈ range f)]
    exact hG₀ a c δ hδ
  · refine ⟨range (ι z), (hι z).isOpen_range.mem_nhds ⟨0, hι0 z⟩, fun a c δ hδ => ?_⟩
    rw [hpot z a c δ hδ, hP z hz c (δ.target ▸ hδ 1), hP z hz a (δ.source ▸ hδ 0)]
    ring

variable {M M₁ M₂ A : ClosedOrientedManifold 2} {φ ψ : E₂ → M.carrier}
  {k : Bool → E₂ → M₁.carrier} {l : Bool → E₂ → M₂.carrier} {i j : Bool → E₂ → A.carrier}
  {R ε₁ ε₂ ε δ : ℝ} {c₁₂ : M.carrier → M₁.carrier} {c₂₁ : M.carrier → M₂.carrier}
  {c₁ : M₁.carrier → A.carrier} {c₂ : M₂.carrier → A.carrier}

/-- **Two orders of cutting induce the same subgroups**: one inclusion, the hypotheses being
symmetric in the two orders. -/
theorem induced_le_induced_of_square (hR : 1 < R)
    (h₁₂ : IsCutAlong M.orientation ψ M₁.orientation k R ε₁ c₁₂)
    (h₂₁ : IsCutAlong M.orientation φ M₂.orientation l R ε₂ c₂₁)
    (h₁ : IsCutAlong M₁.orientation (c₁₂ ∘ φ) A.orientation i R ε c₁)
    (h₂ : IsCutAlong M₂.orientation (c₂₁ ∘ ψ) A.orientation j R δ c₂)
    (hφ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hφi : InjOn φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hψ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ ψ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hψi : InjOn ψ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hφ₁ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ (c₁₂ ∘ φ) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hφ₁i : InjOn (c₁₂ ∘ φ) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hψ₂ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ (c₂₁ ∘ ψ) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hψ₂i : InjOn (c₂₁ ∘ ψ) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hdisj : Disjoint (φ '' sphere 0 1) (ψ '' sphere 0 1))
    (hcomm : ∀ y ∉ φ '' sphere 0 1, y ∉ ψ '' sphere 0 1 → c₂ (c₂₁ y) = c₁ (c₁₂ y))
    (hk₁₂ : Continuous fun y => pinchMap (k true 0) (k false 0) (c₁₂ y))
    (hk₂₁ : Continuous fun y => pinchMap (l true 0) (l false 0) (c₂₁ y))
    (hk₁ : Continuous fun y => pinchMap (i true 0) (i false 0) (c₁ y))
    (hk₂ : Continuous fun y => pinchMap (j true 0) (j false 0) (c₂ y))
    (L : Submodule ℤ (singularCohomologyB ℤ A.carrier ℤ 1)) :
    (((L.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap (i true 0) (i false 0)))).map
        (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk₁⟩)).comap
        (singularCohomologyB.map ℤ ℤ 1 (pinchMap (k true 0) (k false 0)))).map
      (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk₁₂⟩) ≤
    (((L.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap (j true 0) (j false 0)))).map
        (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk₂⟩)).comap
        (singularCohomologyB.map ℤ ℤ 1 (pinchMap (l true 0) (l false 0)))).map
      (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk₂₁⟩) := by
  set n₁ := pinchMap (i true 0) (i false 0)
  set n₂ := pinchMap (j true 0) (j false 0)
  set n₁₂ := pinchMap (k true 0) (k false 0)
  set n₂₁ := pinchMap (l true 0) (l false 0)
  set k₁ : C(M₁.carrier, Pinch (i true 0) (i false 0)) := ⟨_, hk₁⟩
  set k₂ : C(M₂.carrier, Pinch (j true 0) (j false 0)) := ⟨_, hk₂⟩
  set k₁₂ : C(M.carrier, Pinch (k true 0) (k false 0)) := ⟨_, hk₁₂⟩
  set k₂₁ : C(M.carrier, Pinch (l true 0) (l false 0)) := ⟨_, hk₂₁⟩
  rintro _ ⟨γ, ⟨δ₁, hδ₁, hδγ⟩, rfl⟩
  set x := singularCohomologyB.map ℤ ℤ 1 k₁₂ γ
  let L₂ : ℂ ≃ₗᵢ[ℝ] E₂ := Complex.orthonormalBasisOneI.repr
  have hcircle : ∀ {P : Type} [TopologicalSpace P] [ChartedSpace E₂ P] {χ : E₂ → P},
      IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ χ {v | R⁻¹ < ‖v‖ ∧ ‖v‖ < R} →
        Continuous fun z : Circle => χ (L₂ z) := fun {P} _ _ {χ} hχ =>
    continuous_iff_continuousAt.2 fun z => (hχ ⟨_, by
      rw [mem_ofPred_eq, L₂.norm_map, Circle.norm_coe]
      exact ⟨inv_lt_one_of_one_lt₀ hR, hR⟩⟩).contMDiffAt.continuousAt.comp
      (f := fun z : Circle => L₂ z) (L₂.continuous.comp continuous_subtype_val).continuousAt
  let γφ : C(Circle, M.carrier) := ⟨_, hcircle hφ⟩
  let γψ : C(Circle, M.carrier) := ⟨_, hcircle hψ⟩
  let γφ₁ : C(Circle, M₁.carrier) := ⟨_, hcircle hφ₁⟩
  let γψ₂ : C(Circle, M₂.carrier) := ⟨_, hcircle hψ₂⟩
  have hx : singularCohomologyB.map ℤ ℤ 1 γφ x = 0 := by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show k₁₂.comp γφ = n₁₂.comp γφ₁ from rfl, singularCohomologyB.map_comp, LinearMap.comp_apply,
      ← hδγ]
    exact (h₁.map_circle_eq_zero_iff hR hφ₁ hφ₁i hk₁ (fun _ => rfl) _).2 ⟨_, rfl⟩
  obtain ⟨η, hη⟩ := (h₂₁.map_circle_eq_zero_iff hR hφ hφi hk₂₁ (fun _ => rfl) x).1 hx
  change singularCohomologyB.map ℤ ℤ 1 k₂₁ η = x at hη
  have hy : singularCohomologyB.map ℤ ℤ 1 γψ₂ (singularCohomologyB.map ℤ ℤ 1 n₂₁ η) = 0 := by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show n₂₁.comp γψ₂ = k₂₁.comp γψ from rfl, singularCohomologyB.map_comp, LinearMap.comp_apply,
      hη]
    exact (h₁₂.map_circle_eq_zero_iff hR hψ hψi hk₁₂ (fun _ => rfl) x).2 ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ := (h₂.map_circle_eq_zero_iff hR hψ₂ hψ₂i hk₂ (fun _ => rfl) _).1 hy
  change singularCohomologyB.map ℤ ℤ 1 k₂ ζ = singularCohomologyB.map ℤ ℤ 1 n₂₁ η at hζ
  refine ⟨η, ⟨ζ, ?_, hζ⟩, hη⟩
  -- the complement of the two circles
  have hsub : sphere (0 : E₂) 1 ⊆ {v | R⁻¹ < ‖v‖ ∧ ‖v‖ < R} := fun v hv => by
    rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hv]
    exact ⟨inv_lt_one_of_one_lt₀ hR, hR⟩
  have hclosed : ∀ {χ : E₂ → M.carrier},
      IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ χ {v | R⁻¹ < ‖v‖ ∧ ‖v‖ < R} →
        IsClosed (χ '' sphere 0 1) := fun {χ} hχ =>
    ((isCompact_sphere _ _).image_of_continuousOn fun v hv =>
      (hχ ⟨v, hsub hv⟩).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  set W : Set M.carrier := (φ '' sphere 0 1 ∪ ψ '' sphere 0 1)ᶜ
  have hWo : IsOpen W := ((hclosed hφ).union (hclosed hψ)).isOpen_compl
  have hWC : ∀ w : W, (w : M.carrier) ∉ φ '' sphere 0 1 := fun w h => w.2 (Or.inl h)
  have hWD : ∀ w : W, (w : M.carrier) ∉ ψ '' sphere 0 1 := fun w h => w.2 (Or.inr h)
  have hW₁ : ∀ w : W, c₁₂ w ∉ (c₁₂ ∘ φ) '' sphere 0 1 := by
    rintro w ⟨v, hv, he⟩
    refine hWC w ⟨v, hv, ?_⟩
    exact h₁₂.bijOn_collapse.injOn (fun h => disjoint_left.1 hdisj ⟨v, hv, rfl⟩ h) (hWD w) he
  let g₁ : C(W, M₁.carrier) := ⟨fun w => c₁₂ w, continuous_iff_continuousAt.2 fun w =>
    (h₁₂.isLocalDiffeomorphAt_collapse _ (hWD w)).contMDiffAt.continuousAt.comp
      continuous_subtype_val.continuousAt⟩
  let g₂ : C(W, M₂.carrier) := ⟨fun w => c₂₁ w, continuous_iff_continuousAt.2 fun w =>
    (h₂₁.isLocalDiffeomorphAt_collapse _ (hWC w)).contMDiffAt.continuousAt.comp
      continuous_subtype_val.continuousAt⟩
  let v : C(W, M.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hd : ∀ w : W, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (c₁ ∘ c₁₂) w := fun w =>
    (h₁₂.isLocalDiffeomorphAt_collapse _ (hWD w)).comp (𝓡 2) A.carrier
      (h₁.isLocalDiffeomorphAt_collapse _ (hW₁ w))
  let f : C(W, A.carrier) := ⟨fun w => c₁ (c₁₂ w), continuous_iff_continuousAt.2 fun w =>
    (hd w).contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt⟩
  have hf : IsOpenEmbedding f := .of_continuous_injective_isOpenMap f.continuous
    (fun w w' h => Subtype.ext (h₁₂.bijOn_collapse.injOn (hWD w) (hWD w')
      (h₁.bijOn_collapse.injOn (hW₁ w) (hW₁ w') h)))
    (isOpenMap_iff_nhds_le.2 fun w => by
      obtain ⟨Φ, hwΦ, hΦ⟩ := hd w
      rw [show (f : W → A.carrier) = (c₁ ∘ c₁₂) ∘ Subtype.val from rfl, ← Filter.map_map,
        hWo.isOpenEmbedding_subtypeVal.map_nhds_eq,
        Filter.map_congr (eventually_of_mem (Φ.open_source.mem_nhds hwΦ) hΦ), comp_apply, hΦ hwΦ]
      exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hwΦ).ge)
  have hfin : (range f)ᶜ.Finite := by
    refine (((Set.finite_singleton (c₁ (k false 0))).insert (c₁ (k true 0))).insert
      (i false 0)).insert (i true 0) |>.subset fun a ha => by_contra fun h => ha ?_
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    obtain ⟨u, hu, rfl⟩ := h₁.bijOn_collapse.surjOn
      (show a ∈ ({i true 0, i false 0} : Set A.carrier)ᶜ by simp [h.1, h.2.1])
    obtain ⟨z, hz, rfl⟩ := h₁₂.bijOn_collapse.surjOn
      (show u ∈ ({k true 0, k false 0} : Set M₁.carrier)ᶜ by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨fun e => h.2.2.1 (congrArg c₁ e), fun e => h.2.2.2 (congrArg c₁ e)⟩)
    exact ⟨⟨z, fun h' => h'.elim (fun ⟨v, hv, e⟩ => hu ⟨v, hv, congrArg c₁₂ e⟩) hz⟩, rfl⟩
  have e₁ : singularCohomologyB.map ℤ ℤ 1 f (singularCohomologyB.map ℤ ℤ 1 n₁ δ₁) =
      singularCohomologyB.map ℤ ℤ 1 v x := by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show n₁.comp f = k₁.comp g₁ from rfl, singularCohomologyB.map_comp, LinearMap.comp_apply,
      hδγ, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show n₁₂.comp g₁ = k₁₂.comp v from rfl, singularCohomologyB.map_comp, LinearMap.comp_apply]
  have e₂ : singularCohomologyB.map ℤ ℤ 1 f (singularCohomologyB.map ℤ ℤ 1 n₂ ζ) =
      singularCohomologyB.map ℤ ℤ 1 v x := by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show n₂.comp f = k₂.comp g₂ from ContinuousMap.ext fun w =>
        congrArg n₂ (hcomm _ (hWC w) (hWD w)).symm, singularCohomologyB.map_comp,
      LinearMap.comp_apply, hζ, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show n₂₁.comp g₂ = k₂₁.comp v from rfl, singularCohomologyB.map_comp, LinearMap.comp_apply,
      hη]
  have heq : singularCohomologyB.map ℤ ℤ 1 n₂ ζ = singularCohomologyB.map ℤ ℤ 1 n₁ δ₁ :=
    sub_eq_zero.1 (eq_zero_of_map_eq_zero_of_finite_compl hf hfin
      (by rw [map_sub, e₁, e₂, sub_self]))
  show singularCohomologyB.map ℤ ℤ 1 n₂ ζ ∈ L
  rw [heq]
  exact hδ₁

end FarTopology.ConformalBlocks.CurveGlueing

end
