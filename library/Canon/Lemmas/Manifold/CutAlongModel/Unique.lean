/-
A manifold cut along a hypersurface is unique.
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Manifold.CutAlong
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.ExtendFrom

/-!
# The cut manifold is unique

A manifold `X₁` with the gluing map `π₁ : X₁ → X` is `X` cut along `e : Y → X`.  Off the two copies
of `Y` it is determined by `X`, and near a copy its interior points lie on one side of the
hypersurface.  So a second cut of `X` along `e` is diffeomorphic to it over `X`, in exactly one way.

## Main results

* `Manifold.IsCutAlong.existsUnique_diffeomorph_over`: two cuts of one manifold along one
  hypersurface are diffeomorphic over the manifold, by exactly one diffeomorphism.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.IsCutAlong

variable {n : ℕ} [NeZero n] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {EY HY : Type*} [NormedAddCommGroup EY]
  [NormedSpace ℝ EY] [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {X₁ : Type*} [TopologicalSpace X₁] [ChartedSpace (EuclideanHalfSpace n) X₁]
  {X₂ : Type*} [TopologicalSpace X₂] [ChartedSpace (EuclideanHalfSpace n) X₂]
  {e : Y → X} {π₁ : X₁ → X} {a₁ b₁ : Y → X₁} {π₂ : X₂ → X} {a₂ b₂ : Y → X₂}

/-- Interior points of the cut manifold do not lie over the hypersurface. -/
theorem notMem_range_of_mem_interior (h₁ : IsCutAlong I (𝓡∂ n) J e π₁ a₁ b₁) {x : X₁}
    (hx : x ∈ (𝓡∂ n).interior X₁) : π₁ x ∉ range e := by
  obtain ⟨-, -, -, -, -, -, ⟨-, -, hpre, -⟩, hb⟩ := h₁
  intro hm
  have hxb : x ∈ (𝓡∂ n).boundary X₁ := hb ▸ Or.inr (hpre ▸ hm)
  exact disjoint_left.1 ((𝓡∂ n).disjoint_interior_boundary (M := X₁)) hx hxb

/-- Maps over `X` between two cuts of `X` agree when they are continuous. -/
theorem eq_of_comp_eq [IsManifold (𝓡∂ n) ∞ X₁] [T2Space X₂]
    (h₁ : IsCutAlong I (𝓡∂ n) J e π₁ a₁ b₁) (h₂ : IsCutAlong I (𝓡∂ n) J e π₂ a₂ b₂)
    {f g : X₁ → X₂} (hf : Continuous f) (hg : Continuous g) (hfπ : π₂ ∘ f = π₁)
    (hgπ : π₂ ∘ g = π₁) : f = g := by
  refine hf.ext_on (ModelWithCorners.dense_interior (I := 𝓡∂ n) (M := X₁)) hg fun x hx => ?_
  have hx' := h₁.notMem_range_of_mem_interior hx
  obtain ⟨-, -, -, -, -, -, ⟨-, -, -, hinj⟩, -⟩ := h₂
  have hfx : π₂ (f x) = π₁ x := congrFun hfπ x
  have hgx : π₂ (g x) = π₁ x := congrFun hgπ x
  exact hinj (fun hm => hx' (hfx ▸ hm)) (fun hm => hx' (hgx ▸ hm)) (hfx.trans hgx.symm)

/-- A choice of preimages in the second cut has a limit at every point of the first, along the
interior points. -/
theorem exists_tendsto_preimage [IsManifold (𝓡∂ n) ∞ X₁] [T2Space X₂]
    (h₁ : IsCutAlong I (𝓡∂ n) J e π₁ a₁ b₁) (h₂ : IsCutAlong I (𝓡∂ n) J e π₂ a₂ b₂)
    {g : X₁ → X₂} (hg : ∀ x, π₂ (g x) = π₁ x) (x : X₁) :
    ∃ y, Tendsto g (𝓝[(𝓡∂ n).interior X₁] x) (𝓝 y) := by
  have hπ₁ : Continuous π₁ := h₁.2.2.2.2.2.1.1.continuous
  obtain ⟨-, ⟨-, he, -, -⟩, -, -, -, ⟨-, hp, -, -⟩, ⟨hpa, hpb, hpre, hinj⟩, -⟩ := id h₂
  -- near `z` the chosen preimages lie in any open set containing the preimages of `π₁ z`
  have hnear : ∀ (z : X₁) (V : Set X₂), IsOpen V → (∀ w, π₂ w = π₁ z → w ∈ V) →
      ∀ᶠ z' in 𝓝 z, g z' ∈ V := by
    intro z V hV hzV
    have hcl : IsClosed (π₂ '' Vᶜ) := hp.isClosedMap _ hV.isClosed_compl
    have hz : π₁ z ∈ (π₂ '' Vᶜ)ᶜ := by
      rintro ⟨w, hw, hwz⟩
      exact hw (hzV w hwz)
    filter_upwards [hπ₁.continuousAt.eventually (hcl.isOpen_compl.mem_nhds hz)] with z' hz'
    by_contra hg'
    exact hz' ⟨g z', hg', hg z'⟩
  have hcont : ∀ z, π₁ z ∉ range e → ContinuousAt g z := by
    intro z hz
    rw [ContinuousAt, tendsto_nhds]
    intro V hV hgV
    refine hnear z V hV fun w hw => ?_
    have hwz : w = g z := hinj (fun hm => hz (hw ▸ hm)) (fun hm => hz (hg z ▸ hm))
      (hw.trans (hg z).symm)
    exact hwz ▸ hgV
  by_cases hx : π₁ x ∈ range e
  · obtain ⟨y₀, hy₀⟩ := hx
    have hfib : ∀ w, π₂ w = π₁ x → w = a₂ y₀ ∨ w = b₂ y₀ := by
      intro w hw
      have hm : w ∈ π₂ ⁻¹' range e := ⟨y₀, hy₀.trans hw.symm⟩
      rw [hpre] at hm
      rcases hm with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · have hy : e y = π₁ x := (congrFun hpa y).symm.trans hw
        exact Or.inl (congrArg a₂ (he.injective (hy.trans hy₀.symm)))
      · have hy : e y = π₁ x := (congrFun hpb y).symm.trans hw
        exact Or.inr (congrArg b₂ (he.injective (hy.trans hy₀.symm)))
    have hne : a₂ y₀ ≠ b₂ y₀ := fun hab =>
      disjoint_left.1 h₂.2.2.2.2.1 ⟨y₀, rfl⟩ ⟨y₀, hab.symm⟩
    obtain ⟨V, W, hV, hW, haV, hbW, hVW⟩ := t2_separation hne
    obtain ⟨B, hB, hxB, hBs, hBc⟩ := HalfSpace.exists_isOpen_isPreconnected_inter_interior
      (n := n) x
      (hnear x (V ∪ W) (hV.union hW) fun w hw => by
        rcases hfib w hw with rfl | rfl
        exacts [Or.inl haV, Or.inr hbW])
    have hsub : g '' (B ∩ (𝓡∂ n).interior X₁) ⊆ V ∪ W := by
      rintro _ ⟨z, hz, rfl⟩
      exact hBs hz.1
    have hpc : IsPreconnected (g '' (B ∩ (𝓡∂ n).interior X₁)) := hBc.image g fun z hz =>
      (hcont z (h₁.notMem_range_of_mem_interior hz.2)).continuousWithinAt
    -- the limit is the copy whose neighbourhood contains the chosen preimages
    have key : ∀ (p q : X₂) (P Q : Set X₂), (∀ w, π₂ w = π₁ x → w = p ∨ w = q) → IsOpen Q →
        q ∈ Q → Disjoint P Q → g '' (B ∩ (𝓡∂ n).interior X₁) ⊆ P →
        Tendsto g (𝓝[(𝓡∂ n).interior X₁] x) (𝓝 p) := by
      intro p q P Q hpq hQ hqQ hPQ hgP
      rw [tendsto_nhds]
      intro O hO hpO
      have h1 : ∀ᶠ z in 𝓝 x, g z ∈ O ∪ Q := hnear x (O ∪ Q) (hO.union hQ) fun w hw => by
        rcases hpq w hw with rfl | rfl
        exacts [Or.inl hpO, Or.inr hqQ]
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (hB.mem_nhds hxB),
        self_mem_nhdsWithin] with z hz hzB hzi
      exact hz.resolve_right fun hzQ => disjoint_left.1 hPQ (hgP ⟨z, ⟨hzB, hzi⟩, rfl⟩) hzQ
    rcases hpc.subset_or_subset hV hW hVW hsub with h | h
    · exact ⟨a₂ y₀, key _ _ V W hfib hW hbW hVW h⟩
    · exact ⟨b₂ y₀, key _ _ W V (fun w hw => (hfib w hw).symm) hV haV hVW.symm h⟩
  · exact ⟨g x, (hcont x hx).mono_left nhdsWithin_le_nhds⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ X] [T2Space X] [IsManifold (𝓡∂ n) ∞ X₁]
  [IsManifold (𝓡∂ n) ∞ X₂]

/-- Between two cuts of one manifold there is a smooth map over the manifold. -/
theorem exists_contMDiff_over [T2Space X₂] (h₁ : IsCutAlong I (𝓡∂ n) J e π₁ a₁ b₁)
    (h₂ : IsCutAlong I (𝓡∂ n) J e π₂ a₂ b₂) :
    ∃ f : X₁ → X₂, ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ f ∧ π₂ ∘ f = π₁ := by
  obtain ⟨-, -, -, -, -, ⟨hs₁, -, -, -⟩, -, -⟩ := id h₁
  obtain ⟨-, -, -, -, -, ⟨hs₂, -, hsur, hbij⟩, -, -⟩ := id h₂
  choose g hg using fun x => hsur (π₁ x)
  have : LocallyCompactSpace X₂ := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ n)
  have hd := ModelWithCorners.dense_interior (I := 𝓡∂ n) (M := X₁)
  have hlim := h₁.exists_tendsto_preimage h₂ hg
  set f := extendFrom ((𝓡∂ n).interior X₁) g with hf
  have hfc : Continuous f := continuous_extendFrom hd hlim
  have hfπ : π₂ ∘ f = π₁ := by
    funext x
    have h3 := tendsto_extendFrom (hlim x)
    have : (𝓝[(𝓡∂ n).interior X₁] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd x)
    refine tendsto_nhds_unique ((hs₂.continuous.tendsto _).comp h3) ?_
    rw [show π₂ ∘ g = π₁ from funext hg]
    exact (hs₁.continuous.tendsto x).mono_left nhdsWithin_le_nhds
  refine ⟨f, fun x => ?_, hfπ⟩
  let b : SmoothBumpFunction I (π₂ (f x)) := Classical.arbitrary _
  have hc : ContMDiff I 𝓘(ℝ, E) ∞ fun z => b z • extChartAt I (π₂ (f x)) z :=
    b.contMDiff_smul contMDiffOn_extChartAt
  refine contMDiffAt_of_comp_eq_of_injective_mfderiv (hc.comp hs₂)
    (g := (fun z => b z • extChartAt I (π₂ (f x)) z) ∘ π₁) (hc.comp hs₁) hfc
    (fun m => congrArg (fun z => b z • extChartAt I (π₂ (f x)) z) (congrFun hfπ m)) ?_
  have h1 : (fun z => b z • extChartAt I (π₂ (f x)) z) =ᶠ[𝓝 (π₂ (f x))]
      extChartAt I (π₂ (f x)) := by
    filter_upwards [b.eventuallyEq_one] with z hz
    rw [hz, Pi.one_apply, one_smul]
  rw [mfderiv_comp _ (hc.mdifferentiable (by simp) _) (hs₂.mdifferentiable (by simp) _),
    h1.mfderiv_eq]
  exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).injective.comp (hbij (f x)).1

/-- **The cut manifold is unique**: two manifolds that are `X` cut along the same hypersurface are
diffeomorphic over `X`, by exactly one diffeomorphism. -/
theorem existsUnique_diffeomorph_over [T2Space X₁] [T2Space X₂]
    (h₁ : IsCutAlong I (𝓡∂ n) J e π₁ a₁ b₁) (h₂ : IsCutAlong I (𝓡∂ n) J e π₂ a₂ b₂) :
    ∃! Φ : X₁ ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ X₂, π₂ ∘ Φ = π₁ := by
  obtain ⟨f, hf, hfπ⟩ := h₁.exists_contMDiff_over h₂
  obtain ⟨g, hg, hgπ⟩ := h₂.exists_contMDiff_over h₁
  have hgf : g ∘ f = id := h₁.eq_of_comp_eq h₁ (hg.continuous.comp hf.continuous) continuous_id
    (by rw [← comp_assoc, hgπ, hfπ]) rfl
  have hfg : f ∘ g = id := h₂.eq_of_comp_eq h₂ (hf.continuous.comp hg.continuous) continuous_id
    (by rw [← comp_assoc, hfπ, hgπ]) rfl
  exact ⟨⟨⟨f, g, congrFun hgf, congrFun hfg⟩, hf, hg⟩, hfπ, fun Ψ hΨ =>
    Diffeomorph.ext fun x => congrFun (h₁.eq_of_comp_eq h₂ Ψ.continuous hf.continuous hΨ hfπ) x⟩

end Manifold.IsCutAlong

end
