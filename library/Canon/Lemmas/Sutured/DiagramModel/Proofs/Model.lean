/-
Every balanced diagram is the diagram of a sutured manifold.
-/
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Sutured.DiagramModel.Proofs.ModelDiagram
import Canon.Lemmas.Sutured.DiagramModel.Proofs.OnSurface
import Canon.Lemmas.Sutured.DiagramModel.Shell
import Canon.Lemmas.Sutured.DiagramModel.Tubes

/-!
# Sutured manifolds of diagrams

A compact oriented surface with as many circles `α i` as circles `β j` that cross transversally,
such that every component of the surface without the circles of one family reaches the boundary, is
a balanced diagram of a sutured manifold.

## Main results

* `Sutured.exists_model`
-/

open Set Function Filter Topology Manifold Published2
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

namespace DiagramModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {θ : S → X}

/-- A circle in the interior of a surface is embedded in a larger surface. -/
theorem isSmoothEmbedding_comp_interior [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] (hθ : Injective θ)
    (hθi : ∀ x ∈ (𝓡∂ 2).interior S, IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ θ x) {c : Circle → S}
    (hc : IsSmoothEmbedding (𝓡 1) (𝓡∂ 2) ∞ c) (hci : ∀ z, c z ∈ (𝓡∂ 2).interior S) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (θ ∘ c) := by
  refine isSmoothEmbedding_of_injective_mfderiv (by simp)
    (fun z => (hθi _ (hci z)).contMDiffAt.comp z (hc.contMDiff z))
    (hθ.comp hc.isEmbedding.injective) fun z => ?_
  have h1 := hθi _ (hci z)
  rw [mfderiv_comp z (h1.contMDiffAt.mdifferentiableAt (by simp))
    ((hc.contMDiff z).mdifferentiableAt (by simp))]
  exact (h1.mfderivToContinuousLinearEquiv (by simp)).injective.comp
    ((hc.isImmersion.isImmersionAt z).mfderiv_injective (by simp))

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Transverse circles in the interior of a surface are transverse in a larger surface. -/
theorem transverse_comp_interior (hθ : Injective θ)
    (hθi : ∀ x ∈ (𝓡∂ 2).interior S, IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ θ x)
    {c c' : Circle → S} (hc : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ c) (hc' : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ c')
    (hci : ∀ z, c z ∈ (𝓡∂ 2).interior S) (h : Transverse (𝓡 1) (𝓡 1) (𝓡∂ 2) c c') :
    Transverse (𝓡 1) (𝓡 1) 𝓘(ℝ, ℂ) (θ ∘ c) (θ ∘ c') := by
  intro z z' hz v
  have hz' : c z = c' z' := hθ hz
  have h1 := hθi _ (hci z)
  have h2 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) θ (c z) := h1.contMDiffAt.mdifferentiableAt (by simp)
  obtain ⟨L, hL⟩ : ∃ L : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ,
      ∀ x, L x = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) θ x := ⟨fun x => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) θ x, fun _ => rfl⟩
  obtain ⟨v, rfl⟩ : ∃ u, L (c z) u = v := by
    rw [hL]
    exact (h1.mfderivToContinuousLinearEquiv (by simp)).surjective v
  obtain ⟨u, rfl⟩ := h z z' hz' v
  refine ⟨u, ?_⟩
  have e1 := mfderiv_comp_apply z h2 ((hc z).mdifferentiableAt (by simp)) u.1
  have e2 := mfderiv_comp_apply z' (hz' ▸ h2) ((hc' z').mdifferentiableAt (by simp)) u.2
  rw [← hL] at e1 e2
  rw [← hz'] at e2
  exact (congrArg₂ (fun x y : ℂ => x + y) e1 e2).trans (map_add (L (c z)) _ _).symm

omit [IsManifold (𝓡∂ 2) ∞ S] [ChartedSpace ℂ X] in
/-- Where a surface without circles reaches its boundary, so it does in a larger surface. -/
theorem exists_isPreconnected_of_reachesBoundary {n : ℕ} {c : Fin n → Circle → S}
    (h : ReachesBoundary c) (hθ : IsEmbedding θ) {x : S} (hx : ∀ i z, c i z ≠ x) :
    ∃ C : Set X, IsPreconnected C ∧ θ x ∈ C ∧ (∀ y ∈ C, y ∈ range θ ∧ ∀ i z, θ (c i z) ≠ y) ∧
      ∃ y ∈ (𝓡∂ 2).boundary S, θ y ∈ C := by
  have hx' : x ∉ ⋃ i, range (c i) := fun h => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
    exact hx i z hz
  obtain ⟨y, hyC, hy⟩ := h x hx'
  refine ⟨θ '' connectedComponentIn (⋃ i, range (c i))ᶜ x,
    isPreconnected_connectedComponentIn.image _ hθ.continuous.continuousOn,
    mem_image_of_mem θ (mem_connectedComponentIn hx'), ?_, y, hy, mem_image_of_mem θ hyC⟩
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨mem_range_self p, fun i z hz => connectedComponentIn_subset _ _ hp
    (mem_iUnion.2 ⟨i, z, hθ.injective hz⟩)⟩

end DiagramModel

variable [T2Space S] {m n : ℕ} {oS : Manifold.Orientation (𝓡∂ 2) S} {α : Fin m → Circle → S}
  {β : Fin n → Circle → S}

open DiagramModel in
/-- **Every balanced diagram is the diagram of a sutured manifold**, up to the general position of
its circles. -/
theorem exists_model (h : Heegaard.IsSuturedDiagram oS α β)
    (ht : ∀ i j, Manifold.Transverse (𝓡 1) (𝓡 1) (𝓡∂ 2) (α i) (β j)) (hmn : m = n)
    (hα : ReachesBoundary α) (hβ : ReachesBoundary β) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N)
      (_ : IsManifold (𝓡∂ 3) ∞ N) (_ : CompactSpace N) (_ : T2Space N)
      (oN : Manifold.Orientation (𝓡∂ 3) N) (δ : SuturedManifold oN) (D : BalancedDiagram δ)
      (e : S → N), D.IsOn oS α β e := by
  subst hmn
  have := h.compactSpace
  have hcα := fun i => (h.isSmoothEmbedding_left i).contMDiff
  have hcβ := fun i => (h.isSmoothEmbedding_right i).contMDiff
  -- the open surface
  obtain ⟨X, _, _, _, _, _, oX, θ, ρ, hθ, hθi, hρ, hρ0, hρr, hρb, hρK, hρreg⟩ := exists_shell oS
    (K := (⋃ i, range (α i)) ∪ ⋃ i, range (β i))
    ((isCompact_iUnion fun i => isCompact_range (hcα i).continuous).union
      (isCompact_iUnion fun i => isCompact_range (hcβ i).continuous)) (by
        rintro _ (hx | hx)
        · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
          exact h.isInteriorPoint_left i z
        · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
          exact h.isInteriorPoint_right i z)
  have : IsManifold 𝓘(ℝ, ℂ) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hθl := fun x hx => (hθi x hx).1
  -- the tubes
  have hdisj : ∀ {c c' : Circle → S}, Disjoint (range c) (range c') →
      Disjoint (range (θ ∘ c)) (range (θ ∘ c')) := fun h => by
    rw [range_comp, range_comp]
    exact (disjoint_image_iff hθ.injective).2 h
  obtain ⟨a, ha, haW, ha0⟩ := exists_isSignedTubes oX (A := fun i => θ ∘ α i)
    (B := fun i => θ ∘ β i)
    (fun i => isSmoothEmbedding_comp_interior hθ.injective hθl (h.isSmoothEmbedding_left i)
      (h.isInteriorPoint_left i))
    (fun i => isSmoothEmbedding_comp_interior hθ.injective hθl (h.isSmoothEmbedding_right i)
      (h.isInteriorPoint_right i))
    (fun i i' hi => hdisj (h.disjoint_left hi)) (fun i i' hi => hdisj (h.disjoint_right hi))
    (W := interior {y | ρ y = 0}) isOpen_interior
    (fun i => by
      rintro _ ⟨z, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (hρK _ (Or.inl (mem_iUnion.2 ⟨i, z, rfl⟩))))
    fun i => by
      rintro _ ⟨z, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (hρK _ (Or.inr (mem_iUnion.2 ⟨i, z, rfl⟩)))
  have hshell : IsShell a ρ := ⟨hρ, hρ0,
    fun i z => (interior_subset (haW i ⟨z, rfl⟩) : a i z ∈ {y | ρ y = 0}),
    hρr ▸ isCompact_range hθ.continuous, hρreg⟩
  -- the model
  obtain ⟨N, _, _, _, _, _, _, oN, j, k, P, hj⟩ := ha.exists_space oX
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨s, R, H, V, D⟩ := ha.exists_isRegion P hshell
  have hl : ∀ i z, a (Sum.inl i) (z, 0) = θ (α i z) := fun i z => ha0 (Sum.inl i) z
  have hu : ∀ i z, a (Sum.inr i) (z, 0) = θ (β i z) := fun i z => ha0 (Sum.inr i) z
  obtain ⟨M, _, _, _, _, _, o, γ, e, B, he, hB, hw, hBα, hBβ⟩ := D.exists_diagram oN
    (l := Sum.inl) (u := Sum.inr) (fun _ => rfl) (fun _ => rfl) Sum.inl_injective Sum.inr_injective
    range_inl_union_range_inr
    (fun i i' => by
      simp only [hl, hu]
      exact transverse_comp_interior hθ.injective hθl (hcα i) (hcβ i') (h.isInteriorPoint_left i)
        (ht i i'))
    fun σ hσ y hy hyσ => by
      obtain ⟨x, rfl⟩ := hρr.superset hy
      rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
      · obtain ⟨C, hC, hxC, hC', p, hp, hpC⟩ := exists_isPreconnected_of_reachesBoundary hβ
          hθ.isEmbedding fun i z hz => hyσ (Sum.inr i) z rfl ((hu i z).trans (congrArg θ hz))
        refine ⟨C, hC, hxC, fun q hq => ⟨hρr.subset (hC' q hq).1, ?_⟩, _, hpC, (hρb p).2 hp⟩
        rintro (i | i) z hi
        · exact absurd (show (-1 : ℝ) = 1 from hi) (by norm_num)
        · exact hu i z ▸ (hC' q hq).2 i z
      · obtain ⟨C, hC, hxC, hC', p, hp, hpC⟩ := exists_isPreconnected_of_reachesBoundary hα
          hθ.isEmbedding fun i z hz => hyσ (Sum.inl i) z rfl ((hl i z).trans (congrArg θ hz))
        refine ⟨C, hC, hxC, fun q hq => ⟨hρr.subset (hC' q hq).1, ?_⟩, _, hpC, (hρb p).2 hp⟩
        rintro (i | i) z hi
        · exact hl i z ▸ (hC' q hq).2 i z
        · exact absurd (show (1 : ℝ) = -1 from hi) (by norm_num)
  simp only [hl] at hBα
  simp only [hu] at hBβ
  obtain ⟨e', he'⟩ := D.exists_isOn hj hθ hθi hρr hρb he hB hw hBα hBβ
  exact ⟨M, _, _, _, _, _, o, γ, B, e', he'⟩

end Sutured

end
