/-
The action of mapping classes on the fundamental group at a point of the boundary.
-/
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Surface.SurfaceRelator
import Canon.Lemmas.Surface.MapOfEqConj
import Canon.Surface.MappingClassGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Mapping classes acting at a boundary point

A diffeomorphism fixing the boundary fixes a base point on it, so it acts on the fundamental
group there, and isotopic ones act alike.  In a marking of the group in which a loop of the
boundary is the surface relator, the action fixes the relator.

## Main definitions

* `StableMappingClass.boundaryAction`: the homomorphism `Mod o ∅ →* MulAut π`.
* `StableMappingClass.markedAction`: the same read in a marking.

## Main results

* `StableMappingClass.boundaryAction_mk_apply`, `StableMappingClass.markedAction_mk_apply`.
* `StableMappingClass.markedAction_mem_stabilizer`: the relator is fixed.
-/

open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {x₀ : S}

/-- The action of a diffeomorphism fixing the boundary on the loops at a boundary point. -/
def diffeoBoundaryAction (hx₀ : x₀ ∈ I.boundary S) :
    diffeoGroup o (∅ : Set S) →* MulAut (FundamentalGroup S x₀) where
  toFun f :=
    { toFun := FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀)
      invFun := FundamentalGroup.mapOfEq (((f⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) : C(S, S))
        ((f⁻¹).2.1.2 x₀ hx₀)
      left_inv := fun a => by
        refine (DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp _ _ (f.2.1.2 x₀ hx₀)
          ((f⁻¹).2.1.2 x₀ hx₀) (by
            show (f : S ≃ₜ S).symm ((f : S ≃ₜ S) x₀) = x₀
            simp)) a).trans ?_
        simp only [show (((f⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) : C(S, S)).comp
          ((f : S ≃ₜ S) : C(S, S)) = ContinuousMap.id S from
            ContinuousMap.ext (f : S ≃ₜ S).symm_apply_apply]
        exact Surface.MapOfEq.mapOfEq_id a
      right_inv := fun a => by
        refine (DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp _ _ ((f⁻¹).2.1.2 x₀ hx₀)
          (f.2.1.2 x₀ hx₀) (by
            show (f : S ≃ₜ S) ((f : S ≃ₜ S).symm x₀) = x₀
            simp)) a).trans ?_
        simp only [show ((f : S ≃ₜ S) : C(S, S)).comp
          (((f⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) : C(S, S)) = ContinuousMap.id S from
            ContinuousMap.ext (f : S ≃ₜ S).apply_symm_apply]
        exact Surface.MapOfEq.mapOfEq_id a
      map_mul' := fun a b => map_mul _ a b }
  map_one' := MulEquiv.ext fun a => Surface.MapOfEq.mapOfEq_id a
  map_mul' f f' := MulEquiv.ext fun a =>
    (DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp ((f' : S ≃ₜ S) : C(S, S))
      ((f : S ≃ₜ S) : C(S, S)) (f'.2.1.2 x₀ hx₀) (f.2.1.2 x₀ hx₀) ((f * f').2.1.2 x₀ hx₀)) a).symm

/-- The value of the action is the induced map. -/
theorem diffeoBoundaryAction_apply (hx₀ : x₀ ∈ I.boundary S) (f : diffeoGroup o (∅ : Set S))
    (a : FundamentalGroup S x₀) :
    diffeoBoundaryAction hx₀ f a =
      FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) a :=
  rfl

/-- Diffeomorphisms isotopic to the identity act trivially. -/
theorem smoothIsotopicToOne_le_ker (hx₀ : x₀ ∈ I.boundary S) :
    smoothIsotopicToOne o (∅ : Set S) ≤ (diffeoBoundaryAction hx₀).ker := by
  intro f hf
  obtain ⟨F, hF, hs, h0, h1⟩ := hf
  refine MulEquiv.ext fun a => ?_
  refine (DFunLike.congr_fun (FundamentalGroup.mapOfEq_eq_of_homotopicRel
    (k := ((1 : S ≃ₜ S) : C(S, S))) ⟨⟨⟨⟨fun p => F (p.1 : ℝ) p.2, ?_⟩, ?_, ?_⟩, ?_⟩⟩
    (f.2.1.2 x₀ hx₀) rfl) a).trans (Surface.MapOfEq.mapOfEq_id a)
  · exact hs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro x
    simp [h0]
  · intro x
    simp [h1]
  · intro t x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ((hF t).1.2 _ hx₀).trans (f.2.1.2 _ hx₀).symm

/-- The action of mapping classes on the fundamental group at a boundary point. -/
def boundaryAction (hx₀ : x₀ ∈ I.boundary S) :
    Mod o (∅ : Set S) →* MulAut (FundamentalGroup S x₀) :=
  QuotientGroup.lift _ (diffeoBoundaryAction hx₀) (smoothIsotopicToOne_le_ker hx₀)

/-- The class of a diffeomorphism acts by its induced map. -/
theorem boundaryAction_mk_apply (hx₀ : x₀ ∈ I.boundary S) (f : diffeoGroup o (∅ : Set S))
    (a : FundamentalGroup S x₀) :
    boundaryAction (o := o) hx₀ (QuotientGroup.mk f) a =
      FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) a :=
  rfl

/-- The classes of loops in the boundary are fixed. -/
theorem boundaryAction_apply_fromPath (hx₀ : x₀ ∈ I.boundary S) (φ : Mod o (∅ : Set S))
    {γ : Path x₀ x₀} (hγ : ∀ t, γ t ∈ I.boundary S) :
    boundaryAction hx₀ φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rw [boundaryAction_mk_apply, FundamentalGroup.mapOfEq_apply,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg _ (Path.ext (funext fun t => f.2.1.2 _ (hγ t)))

variable {G : Type*} [Group G]

/-- The action of mapping classes read in a marking of the fundamental group. -/
def markedAction (hx₀ : x₀ ∈ I.boundary S) (μ : FundamentalGroup S x₀ ≃* G) :
    Mod o (∅ : Set S) →* MulAut G :=
  (MulAut.congr μ).toMonoidHom.comp (boundaryAction hx₀)

/-- The marked action of the class of a diffeomorphism. -/
theorem markedAction_mk_apply (hx₀ : x₀ ∈ I.boundary S) (μ : FundamentalGroup S x₀ ≃* G)
    (f : diffeoGroup o (∅ : Set S)) (a : FundamentalGroup S x₀) :
    markedAction (o := o) hx₀ μ (QuotientGroup.mk f) (μ a) =
      μ (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) a) := by
  show μ (boundaryAction (o := o) hx₀ (QuotientGroup.mk f) (μ.symm (μ a))) = _
  rw [μ.symm_apply_apply, boundaryAction_mk_apply]

/-- In a marking which sends a loop of the boundary to the surface relator the action fixes the
relator. -/
theorem markedAction_mem_stabilizer {g : ℕ} (hx₀ : x₀ ∈ I.boundary S)
    (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) {γ : Path x₀ x₀}
    (hγ : ∀ t, γ t ∈ I.boundary S)
    (hμ : μ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = surfaceRelator g)
    (φ : Mod o (∅ : Set S)) :
    markedAction hx₀ μ φ ∈
      MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g) := by
  show μ (boundaryAction hx₀ φ (μ.symm (surfaceRelator g))) = surfaceRelator g
  rw [← hμ, μ.symm_apply_apply, boundaryAction_apply_fromPath hx₀ φ hγ]

end StableMappingClass
