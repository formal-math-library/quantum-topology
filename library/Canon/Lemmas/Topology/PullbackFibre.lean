import Mathlib.Topology.VectorBundle.Riemannian

/-!
# The pullback of a vector bundle with inner products

The pullback of a vector bundle whose fibres carry continuously varying inner products is a bundle
of this kind.  Its fibres are given by a definition of their own, so that they carry the inner
products of the bundle as instances.

## Main definitions

* `Bundle.PullbackFibre f E`: the fibres of the pullback of `E` along `f`.
-/

open Topology

noncomputable section

namespace Bundle

/-- The fibres of the pullback of the bundle `E` along the map `f`. -/
def PullbackFibre {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] (f : C(Y, X))
    (E : X → Type*) (y : Y) : Type _ := E (f y)

namespace PullbackFibre

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] (f : C(Y, X)) {F : Type*}
  [NormedAddCommGroup F] {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]

instance (y : Y) : NormedAddCommGroup (PullbackFibre f E y) :=
  inferInstanceAs (NormedAddCommGroup (E (f y)))

instance [∀ x, InnerProductSpace ℝ (E x)] (y : Y) : InnerProductSpace ℝ (PullbackFibre f E y) :=
  inferInstanceAs (InnerProductSpace ℝ (E (f y)))

variable [TopologicalSpace (TotalSpace F E)]

instance : TopologicalSpace (TotalSpace F (PullbackFibre f E)) :=
  inferInstanceAs (TopologicalSpace (TotalSpace F (f *ᵖ E)))

variable [FiberBundle F E]

instance : FiberBundle F (PullbackFibre f E) :=
  FiberBundle.pullback (F := F) (E := E) f

/-- The trivialisations of the pullback are those of the bundle. -/
theorem symm_trivializationAt {y₀ y : Y} (hy : f y ∈ (trivializationAt F E (f y₀)).baseSet)
    (v : F) : (trivializationAt F (PullbackFibre f E) y₀).symm y v =
      (trivializationAt F E (f y₀)).symm (f y) v := by
  have h : ((trivializationAt F E (f y₀)) ⟨f y,
      (trivializationAt F (PullbackFibre f E) y₀).symm y v⟩).2 = v :=
    congrArg Prod.snd ((trivializationAt F (PullbackFibre f E) y₀).apply_mk_symm (b := y) hy v)
  conv_rhs => rw [← h]
  exact ((trivializationAt F E (f y₀)).symm_apply_apply_mk (b := f y) hy _).symm

variable [NormedSpace ℝ F] [∀ x, InnerProductSpace ℝ (E x)] [VectorBundle ℝ F E]

instance : VectorBundle ℝ F (PullbackFibre f E) :=
  VectorBundle.pullback ℝ (F := F) (E := E) f

instance [IsContinuousRiemannianBundle F E] :
    IsContinuousRiemannianBundle F (PullbackFibre f E) := by
  obtain ⟨g, hg, hg'⟩ := IsContinuousRiemannianBundle.exists_continuous (F := F) (E := E)
  let g' : ∀ y, PullbackFibre f E y →L[ℝ] PullbackFibre f E y →L[ℝ] ℝ := fun y => g (f y)
  refine ⟨g', continuous_iff_continuousAt.2 fun y₀ => ?_, fun y => hg' (f y)⟩
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  have h := (continuousAt_hom_bundle (RingHom.id ℝ) (x₀ := f y₀)
    (fun x : X => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (g x))).1 hg.continuousAt
  have hf := f.continuous.continuousAt (x := y₀)
  refine (h.2.comp hf).congr_of_eventuallyEq ?_
  filter_upwards [hf.preimage_mem_nhds ((trivializationAt F E (f y₀)).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F E (f y₀)))] with y hy
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  refine (inCoordinates_apply_eq₂ (E₁ := PullbackFibre f E) (E₂ := PullbackFibre f E)
    (E₃ := Bundle.Trivial Y ℝ) (x₀ := y₀) (x := y) (ϕ := g' y) hy hy (Set.mem_univ _)).trans
      (Eq.trans ?_ (inCoordinates_apply_eq₂ (E₁ := E) (E₂ := E) (E₃ := Bundle.Trivial X ℝ)
        (x₀ := f y₀) (x := f y) (ϕ := g (f y)) hy hy (Set.mem_univ _)).symm)
  rw [symm_trivializationAt f hy, symm_trivializationAt f hy]
  rfl

end PullbackFibre

end Bundle
