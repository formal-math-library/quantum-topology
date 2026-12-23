/-
The components of a manifold cut along an annulus.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Frame
import Canon.Manifold3.TorusDecomposition.Proofs.EssentialAnnulus
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic

/-!
# The components of a manifold cut along an annulus

In a connected space every component of the cut manifold holds a side of the band, and the
circles of a side torus that follow an essential annulus are not null-homotopic.

## Main results

* `NormalSurfaces.AnnulusCut.exists_side_inter_component`
* `NormalSurfaces.AnnulusCut.not_nullhomotopic_sideTorus_circle`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace NormalSurfaces.AnnulusCut

open TorusUniqueness

variable {X : Type} [TopologicalSpace X] {c : (Circle × I) × ℝ → X}

/-- Every component of the cut manifold holds a side of the band. -/
theorem exists_side_inter_component [ConnectedSpace X] (hc : IsBand c)
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 X)
    {x : X} (hx : x ∈ cut c) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (side c s ∩ connectedComponentIn (cut c) x).Nonempty := by
  by_contra! hno
  have := (hc.isTopologicalManifoldWithBoundary_cut hM).locallyPathConnectedSpace
  set Z := connectedComponentIn (cut c) x with hZ
  have hsub : Z ⊆ cut c := connectedComponentIn_subset _ _
  have hopen : IsOpen (Subtype.val ⁻¹' Z : Set (cut c)) := by
    have : (Subtype.val ⁻¹' Z : Set (cut c)) = connectedComponent ⟨x, hx⟩ := by
      rw [hZ, connectedComponentIn_eq_image hx, Subtype.val_injective.preimage_image]
    rw [this]
    exact isOpen_connectedComponent
  have hclosed : IsClosed Z := isClosed_of_closure_subset
    ((isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal hsub hc.isClosed_cut))
  obtain ⟨O, hO, hOZ⟩ := isOpen_induced_iff.1 hopen
  have hoff : Z ⊆ (c '' {q | |q.2| ≤ 1})ᶜ := by
    rintro _ hz ⟨⟨p, s⟩, hs, rfl⟩
    have h1 : 1 ≤ |s| := hc.mem_cut_iff.1 (hsub hz)
    rcases (abs_eq zero_le_one).1 (le_antisymm hs h1) with rfl | rfl
    · exact eq_empty_iff_forall_notMem.1 (hno 1 (.inl rfl)) _ ⟨⟨p, rfl⟩, hz⟩
    · exact eq_empty_iff_forall_notMem.1 (hno (-1) (.inr rfl)) _ ⟨⟨p, rfl⟩, hz⟩
  have heq : Z = O ∩ (c '' {q | |q.2| ≤ 1})ᶜ := by
    refine Subset.antisymm (fun z hz => ⟨?_, hoff hz⟩) fun z hz => ?_
    · have h : (⟨z, hsub hz⟩ : cut c) ∈ Subtype.val ⁻¹' O := by rw [hOZ]; exact hz
      exact h
    · have hzc : z ∈ cut c := fun ⟨q, hq, hqz⟩ => hz.2 ⟨q, (show |q.2| < 1 from hq).le, hqz⟩
      have h : (⟨z, hzc⟩ : cut c) ∈ Subtype.val ⁻¹' Z := by rw [← hOZ]; exact hz.1
      exact h
  have := hM.t2Space
  have hZo : IsOpen Z := heq ▸ hO.inter hc.isCompact_closedBand.isClosed.isOpen_compl
  rcases isClopen_iff.1 ⟨hclosed, hZo⟩ with h | h
  · exact eq_empty_iff_forall_notMem.1 h x (mem_connectedComponentIn hx)
  · exact hc.mem_cut_iff.1 (hsub (h ▸ mem_univ (c (((1 : Circle), 0), 0)))) |>.not_gt (by simp)

/-- The circles of a side torus are not null-homotopic. -/
theorem not_nullhomotopic_sideTorus_circle {a : C(Circle × I, X)} (ha : IsEssentialAnnulus a)
    [T2Space X] (hc : IsBand c) (hca : ∀ p, c (p, 0) = a p) {Φ : C(Circle × Circle, X)}
    (hΦ : Injective Φ) {s : ℝ} {u₀ : Circle}
    (hu : (range fun z => Φ (u₀, z)) = corner c 0 s) (u : Circle) :
    ¬ (Φ.comp ((ContinuousMap.const Circle u).prodMk (ContinuousMap.id Circle))).Nullhomotopic := by
  intro hn
  let sl : Circle → C(Circle, X) := fun u =>
    Φ.comp ((ContinuousMap.const Circle u).prodMk (ContinuousMap.id Circle))
  have hhom : (sl u₀).Homotopic (sl u) := by
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    obtain ⟨γ⟩ := PathConnectedSpace.joined u₀ u
    exact ⟨{ toFun := fun q => Φ (γ q.1, q.2)
             continuous_toFun := by fun_prop
             map_zero_left := fun z => by simp [sl]
             map_one_left := fun z => by simp [sl] }⟩
  let cs : C(Circle, X) :=
    ⟨fun z => c ((z, 0), s), hc.isOpenEmbedding.continuous.comp (by fun_prop)⟩
  obtain ⟨k, hk⟩ := exists_reparam cs.continuous (sl u₀).continuous
    (fun z w h => congrArg (fun q => q.1.1) (hc.isOpenEmbedding.injective h))
    (fun z w h => congrArg Prod.snd (hΦ h)) hu.symm
  have hks : (sl u₀).comp (k : C(Circle, Circle)) = cs := ContinuousMap.ext hk
  have hca' : (rim a 0).Homotopic cs :=
    ⟨{ toFun := fun q => c ((q.2, 0), q.1 * s)
       continuous_toFun := hc.isOpenEmbedding.continuous.comp (by fun_prop)
       map_zero_left := fun z => by simp [rim, hca]
       map_one_left := fun z => by simp [cs] }⟩
  obtain ⟨y, hy⟩ := hn
  refine ha.not_nullhomotopic_rim (.inl rfl) ⟨y, hca'.trans ?_⟩
  rw [← hks]
  have := (hhom.trans hy).comp (ContinuousMap.Homotopic.refl (k : C(Circle, Circle)))
  simpa using this

end NormalSurfaces.AnnulusCut
