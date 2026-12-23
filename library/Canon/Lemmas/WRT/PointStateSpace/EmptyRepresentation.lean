/-
The quantum representation of a surface without banded points, from a theory with framed links.
-/
import Canon.Lemmas.Bordism.MappingCylinderMap
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpace.MappedFilling
import Canon.WRT.IntegralLattice
import Canon.WRT.MappingClassOperator

/-!
# The quantum representation of a surface without banded points

A theory with framed links on the spaces of `θ_p` in which gluing acts on vectors gives the
representation of the extended mapping class group by mapping cylinders.

## Main results

* `WRT.PointStateSpace.exists_isQuantumRepresentation`: the representation exists.
* `WRT.PointStateSpace.image_rationalForm_eq`: it keeps the rational form.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT.PointStateSpace

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface}

/-- A theory with framed links in which gluing acts on vectors gives the quantum
representation. -/
theorem exists_isQuantumRepresentation (Z : ExtendedLinkTQFT (StateSpace p A))
    (hmap : ∀ (S S' : ExtendedSurface) (W : ExtendedBordismB S S')
      (LW : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) (E : ExtendedSurface)
      [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
      (LM : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (X : ExtendedBordismB E S')
      (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
      (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W.toBordismB.carrier → X.toBordismB.carrier),
      M.IsGluing W X j₁ j₂ →
      (LX : Set X.toBordismB.carrier) =
        j₁ '' (LM : Set M.toBordismB.carrier) ∪ j₂ '' (LW : Set W.toBordismB.carrier) →
      Z.linkMap W LW (StateSpace.mk p A M LM) = StateSpace.mk p A X LX) :
    ∃ ρ : S.extendedMappingClassGroup →* (PointStateSpace p A (BandedPoints.empty S) ≃ₗ[ℂ]
        PointStateSpace p A (BandedPoints.empty S)), IsQuantumRepresentation p A S ρ := by
  obtain ⟨e, he⟩ := exists_linearEquiv_stateSpace S p A
  obtain ⟨ρ₀, hρ₀⟩ := Z.toExtendedTQFTB.exists_monoidHom_mappingCylinder S
  refine ⟨
    { toFun := fun φ => (e.symm.trans (ρ₀ φ)).trans e
      map_one' := LinearEquiv.ext fun v => by simp
      map_mul' := fun φ ψ => LinearEquiv.ext fun v => by simp }, ?_⟩
  refine fun f n => ⟨⟨1, fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
  rintro ⟨⟨E, hE⟩, M, L, hL⟩ X LX hLX j₁ j₂ hg hLXeq
  obtain ⟨L', rfl⟩ := (isTangle_empty_outCollar_iff M L).1 hL
  obtain ⟨LX', rfl⟩ := (isTangle_empty_outCollar_iff X LX).1 hLX
  have hstr : (BandedPoints.empty S).slidStrands f.1 = ∅ := BandedPoints.slidStrands_empty _
  have hX := hmap S S { ExtendedBordismB.mappingCylinder f.1 f.2 with weight := n } ∅ E M L' X LX'
    j₁ j₂ hg (by
      rw [hLXeq, hstr]
      refine congrArg (fun T => j₁ '' (L' : Set M.toBordismB.carrier) ∪ j₂ '' T) ?_
      rfl)
  rw [Z.linkMap_empty, ← hρ₀ f n] at hX
  have e₁ := he E hE M L'
  have e₂ := he E hE X LX'
  show e (ρ₀ (ClosedOrientedManifold.IsotopyClass.mk f, n)
      (e.symm (mk p A ⟨⟨E, hE⟩, M, L', hL⟩))) = mk p A ⟨⟨E, hE⟩, X, LX', hLX⟩
  rw [← e₁, LinearEquiv.symm_apply_apply, ← e₂]
  exact congrArg e hX

/-- A quantum representation keeps the rational form. -/
theorem image_rationalForm_eq
    {ρ : S.extendedMappingClassGroup →* (PointStateSpace p A (BandedPoints.empty S) ≃ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S))} (hρ : IsQuantumRepresentation p A S ρ)
    (φ : S.extendedMappingClassGroup) :
    ρ φ '' (rationalForm p A (BandedPoints.empty S) :
        Set (PointStateSpace p A (BandedPoints.empty S))) =
      rationalForm p A (BandedPoints.empty S) := by
  have key : ∀ φ : S.extendedMappingClassGroup, ∀ x ∈ rationalForm p A (BandedPoints.empty S),
      ρ φ x ∈ rationalForm p A (BandedPoints.empty S) := by
    rintro ⟨c, n⟩
    induction c using Quot.ind with | mk f => ?_
    set T := (ρ (ClosedOrientedManifold.IsotopyClass.mk f, n)).toLinearMap with hT
    show ∀ x ∈ rationalForm p A (BandedPoints.empty S),
      T x ∈ rationalForm p A (BandedPoints.empty S)
    refine fun x hx => Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h h' => ?_)
      (fun r _ _ h => ?_) hx
    · rintro _ ⟨F, rfl⟩
      have hfP : (BandedPoints.empty S).IsCarried (BandedPoints.empty S) f.1 :=
        ⟨1, fun i => i.elim0, fun i => i.elim0⟩
      obtain ⟨j₁, j₂, hg, hu⟩ := F.exists_isGluing_mapped f.2 hfP n
      exact Submodule.subset_span
        ⟨_, ((hρ f n).2 F (F.mapped f.2 hfP n).2.1 _ (F.mapped f.2 hfP n).2.2.2 j₁ j₂ hg
          (hfP.slidStrands_eq.symm ▸ hu)).symm⟩
    · rw [map_add]
      exact add_mem h h'
    · rw [LinearMap.map_smul_of_tower]
      exact Submodule.smul_mem _ r h
  refine Subset.antisymm (image_subset_iff.2 (key φ)) fun y hy => ⟨ρ φ⁻¹ y, key _ y hy, ?_⟩
  rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

end WRT.PointStateSpace
