import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.NotInjectiveStep
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Deletion

/-!
# Simplifying a labelled surface with the labels on the boundary kept

Compressions and the deletion of spheres that bound balls happen in the interior. So a labelled
surface can be made π₁-injective and free of spheres without changing its trace on the boundary
or the labels there.

## Main results

* `Canon.IsSmoothTwoSidedSurface.exists_reduced_keeping_boundary`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {V E : Type*} {actV : FundamentalGroup M x₀ → V → V}
  {actE : FundamentalGroup M x₀ → E → E}

/-- A sphere component that bounds a ball is deleted without a change on the boundary. -/
theorem IsSmoothTwoSidedSurface.exists_lt_of_sphere [T2Space M] [CompactSpace M] {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) (Lc : Labelling actV Sᶜ) (Ls : Labelling actE S) {x : M}
    (hx : x ∈ S)
    (hsphere : Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hball : BoundsBall (connectedComponentIn S x)) :
    ∃ S', IsSmoothTwoSidedSurface S' ∧
      S' ∩ manifoldBoundary 3 M = S ∩ manifoldBoundary 3 M ∧
      surfaceMeasure S' < surfaceMeasure S ∧
      ∃ (Lc' : Labelling actV S'ᶜ) (Ls' : Labelling actE S'),
        (∀ y (hy' : y ∈ S'ᶜ) (hy : y ∈ Sᶜ), y ∈ manifoldBoundary 3 M →
          ∀ p, Lc'.toFun y hy' p = Lc.toFun y hy p) ∧
        ∀ y (hy' : y ∈ S') (hy : y ∈ S), y ∈ manifoldBoundary 3 M →
          ∀ p, Ls'.toFun y hy' p = Ls.toFun y hy p := by
  classical
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  set C := connectedComponentIn S x with hC
  have hM : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  have hCS : C ⊆ S := connectedComponentIn_subset S x
  obtain ⟨hCcl, hrest⟩ := hS.isClosed_component x
  have hCo : IsOpen (Subtype.val ⁻¹' C : Set S) := by
    have : (Subtype.val ⁻¹' C : Set S) = (Subtype.val ⁻¹' (S \ C))ᶜ := by
      ext y; simp
    rw [this]
    exact (hrest.preimage continuous_subtype_val).isOpen_compl
  obtain ⟨c, hc, hc₀, hcS⟩ := hS.isTwoSided.exists_collar hCS hCo
  obtain ⟨f, hf, hfC⟩ := hball
  obtain ⟨hK, hKC, hCK, hKi, L', hL'⟩ :=
    exists_labelling_of_ball hM hS.1 hc hc₀ hcS hsphere hf hfC Lc
  -- the component and its ball lie in the interior
  obtain ⟨e⟩ := hsphere
  have hCb : Disjoint C (manifoldBoundary 3 M) := by
    rw [disjoint_iff_inter_eq_empty, ← (hS.component x).boundary_eq,
      image_eq_empty, ← image_manifoldBoundary e.symm, image_eq_empty]
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact manifoldBoundary_eq_empty_iff.2 (manifoldInterior_eq_univ_of_chartedSpace (n := 2))
  have hKb : ∀ y ∈ manifoldBoundary 3 M, y ∉ range f := by
    intro y hy hyK
    by_cases hyC : y ∈ C
    · exact disjoint_left.1 hCb hyC hy
    exact hy (hKi ⟨hyK, hyC⟩)
  obtain ⟨hS', hlt⟩ := hS.surfaceMeasure_diff_lt hx hK hKC hCK
  refine ⟨S \ range f, hS', ?_, hlt, L', Ls.restrict sdiff_subset,
    fun y hy' hy hyb p => hL' y hy' hy (hKb y hyb) p, fun y _ _ _ _ => rfl⟩
  ext y
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hKb y h.2⟩, h.2⟩⟩

/-- When spheres bound balls, a labelled surface can be made π₁-injective and free of sphere
components with the same trace on the boundary and the same labels there. -/
theorem IsSmoothTwoSidedSurface.exists_reduced_keeping_boundary [T2Space M] [CompactSpace M]
    (hirr : ∀ S : Set M, IsSmoothTwoSidedSurface S → ∀ x ∈ S,
      Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        BoundsBall (connectedComponentIn S x))
    {S : Set M} (hS : IsSmoothTwoSidedSurface S) (Lc : Labelling actV Sᶜ)
    (Ls : Labelling actE S) :
    ∃ S', IsSmoothTwoSidedSurface S' ∧
      S' ∩ manifoldBoundary 3 M = S ∩ manifoldBoundary 3 M ∧ IsPi1Injective S' ∧
      (∀ x ∈ S', IsEmpty
        (connectedComponentIn S' x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      ∃ (Lc' : Labelling actV S'ᶜ) (Ls' : Labelling actE S'),
        (∀ y (hy' : y ∈ S'ᶜ) (hy : y ∈ Sᶜ), y ∈ manifoldBoundary 3 M →
          ∀ p, Lc'.toFun y hy' p = Lc.toFun y hy p) ∧
        ∀ y (hy' : y ∈ S') (hy : y ∈ S), y ∈ manifoldBoundary 3 M →
          ∀ p, Ls'.toFun y hy' p = Ls.toFun y hy p := by
  induction hm : surfaceMeasure S using WellFoundedLT.induction generalizing S with
  | _ m ih =>
    set Goal : Prop := ∃ S', IsSmoothTwoSidedSurface S' ∧
      S' ∩ manifoldBoundary 3 M = S ∩ manifoldBoundary 3 M ∧ IsPi1Injective S' ∧
      (∀ x ∈ S', IsEmpty
        (connectedComponentIn S' x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      ∃ (Lc' : Labelling actV S'ᶜ) (Ls' : Labelling actE S'),
        (∀ y (hy' : y ∈ S'ᶜ) (hy : y ∈ Sᶜ), y ∈ manifoldBoundary 3 M →
          ∀ p, Lc'.toFun y hy' p = Lc.toFun y hy p) ∧
        ∀ y (hy' : y ∈ S') (hy : y ∈ S), y ∈ manifoldBoundary 3 M →
          ∀ p, Ls'.toFun y hy' p = Ls.toFun y hy p with hGoal
    -- a smaller surface that agrees with this one on the boundary does the job by induction
    have step : ∀ S₁, IsSmoothTwoSidedSurface S₁ →
        S₁ ∩ manifoldBoundary 3 M = S ∩ manifoldBoundary 3 M →
        surfaceMeasure S₁ < surfaceMeasure S →
        ∀ (Lc₁ : Labelling actV S₁ᶜ) (Ls₁ : Labelling actE S₁),
        (∀ y (hy' : y ∈ S₁ᶜ) (hy : y ∈ Sᶜ), y ∈ manifoldBoundary 3 M →
          ∀ p, Lc₁.toFun y hy' p = Lc.toFun y hy p) →
        (∀ y (hy' : y ∈ S₁) (hy : y ∈ S), y ∈ manifoldBoundary 3 M →
          ∀ p, Ls₁.toFun y hy' p = Ls.toFun y hy p) → Goal := by
      intro S₁ h₁ hb hlt Lc₁ Ls₁ hc₁ hs₁
      obtain ⟨S', h', hb', hinj, hns, Lc', Ls', hc', hs'⟩ := ih _ (hm ▸ hlt) h₁ Lc₁ Ls₁ rfl
      refine ⟨S', h', hb'.trans hb, hinj, hns, Lc', Ls', fun y hy' hy hyb p => ?_,
        fun y hy' hy hyb p => ?_⟩
      · have hy₁ : y ∈ S₁ᶜ := fun h => hy (hb.le ⟨h, hyb⟩).1
        rw [hc' y hy' hy₁ hyb p, hc₁ y hy₁ hy hyb p]
      · have hy₁ : y ∈ S₁ := (hb'.le ⟨hy', hyb⟩).1
        rw [hs' y hy' hy₁ hyb p, hs₁ y hy₁ hy hyb p]
    by_cases hinj : IsPi1Injective S
    · by_cases hsph : ∃ x ∈ S,
          Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      · obtain ⟨x, hx, hsphere⟩ := hsph
        obtain ⟨S₁, h₁, hb, hlt, Lc₁, Ls₁, hc₁, hs₁⟩ :=
          hS.exists_lt_of_sphere Lc Ls hx hsphere (hirr S hS x hx hsphere)
        exact step S₁ h₁ hb hlt Lc₁ Ls₁ hc₁ hs₁
      · exact ⟨S, hS, rfl, hinj, fun x hx => not_nonempty_iff.1 fun h => hsph ⟨x, hx, h⟩,
          Lc, Ls, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    · obtain ⟨e, he, hS', hlt⟩ := hS.exists_compressionChart_of_not_isPi1Injective hinj
      obtain ⟨Lc₁, hc₁⟩ := he.exists_labelling_compl Lc
      obtain ⟨Ls₁, hs₁⟩ := he.exists_labelling Ls
      have hcore : ∀ y ∈ manifoldBoundary 3 M,
          y ∉ e '' (closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)) := fun y hy hy' => by
        rw [manifoldBoundary_eq_boundary] at hy
        exact disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary
          (he.target_subset (he.image_core_subset hy')) hy
      exact step _ hS' he.compressed_inter_boundary hlt Lc₁ Ls₁
        (fun y hy' hy hyb => hc₁ y hy' hy (hcore y hyb))
        fun y hy' hy hyb => hs₁ y hy' hy (hcore y hyb)

end Canon

end
