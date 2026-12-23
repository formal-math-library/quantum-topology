import Canon.Bordism.Extended
import Canon.Bordism.OpenClosed.Cylinder
import Canon.Bordism.TwoMappingCylinder
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# Cylinders: bordisms, bordisms between bordisms, open-closed cobordisms

Cylinders and mapping cylinders are defined for closed manifolds, for bordisms and for compact
curves. Where two of these definitions speak about the same manifold they give the same cylinder.

## Main definitions

* `SharedLemmasB.toCurve S`: a bordism of dimension one as a compact oriented curve.

## Main results

* `SharedLemmasB.exists_diffeomorph_cylinder`: over a curve, the cylinder of the bordism bicategory
  is the cylinder of the open-closed category; its two sides are the free boundary.
* `SharedLemmasB.exists_diffeomorph_mappingCylinder`: over closed surfaces, the mapping cylinder of
  the bordism bicategory is the mapping cylinder of extended surfaces.
-/

open Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB

section Curve

variable {M N : BordismB.ClosedOrientedManifold 0}

/-- A bordism between finite sets of signed points, as a compact oriented curve. -/
def toCurve (S : BordismB M N) : CompactOrientedCurve :=
  haveI : SecondCountableTopology (EuclideanHalfSpace 1) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  haveI : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 1) S.carrier
  { carrier := S.carrier, orientation := S.orientation }

/-- Over a bordism of dimension one, the cylinder between bordisms and the open-closed cylinder are
the same surface: the source and the target are the two ends, and the two sides are the free
boundary. -/
theorem exists_diffeomorph_cylinder (S : BordismB M N) :
    ∃ ψ : (BordismB.TwoBordism.cylinder S).carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯
        (OpenClosedBordism.cylinder (toCurve S)).carrier,
      (BordismB.TwoBordism.cylinder S).orientation.Preserves
          (OpenClosedBordism.cylinder (toCurve S)).orientation ψ ∧
        (∀ p : S.carrier, ψ ((BordismB.TwoBordism.cylinder S).sourceCollar (halfLineMk 0, p)) =
          (OpenClosedBordism.cylinder (toCurve S)).inEnd p) ∧
        (∀ p : S.carrier, ψ ((BordismB.TwoBordism.cylinder S).targetCollar (halfLineMk 0, p)) =
          (OpenClosedBordism.cylinder (toCurve S)).outEnd p) ∧
        ψ '' ((BordismB.TwoBordism.cylinder S).inCollar '' {p | p.1.1 0 = 0} ∪
            (BordismB.TwoBordism.cylinder S).outCollar '' {p | p.1.1 0 = 0}) =
          (OpenClosedBordism.cylinder (toCurve S)).freeBoundary := by
  refine ⟨Diffeomorph.refl quarterPlane (Icc (0 : ℝ) 1 × S.carrier) ∞,
    Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => rfl, fun _ => rfl, ?_⟩
  have hside : (BordismB.TwoBordism.cylinder S).inCollar '' {p | p.1.1 0 = 0} ∪
      (BordismB.TwoBordism.cylinder S).outCollar '' {p | p.1.1 0 = 0} =
        (univ : Set (Icc (0 : ℝ) 1)) ×ˢ (𝓡∂ 1).boundary S.carrier := by
    refine (congrArg₂ _ (BordismB.image_sideCollar_comp (BordismB.cylinderDiffeomorph M) S.inCollar)
      (BordismB.image_sideCollar_comp (BordismB.cylinderDiffeomorph N) S.outCollar)).trans ?_
    exact prod_union.symm.trans (congrArg _ S.boundary_eq.symm)
  refine (image_id _).trans (hside.trans ?_)
  have hin : ∀ x : S.carrier, (OpenClosedBordism.cylinder (toCurve S)).inEnd x =
      ((⟨0, by simp⟩, x) : Icc (0 : ℝ) 1 × S.carrier) := fun x =>
    Prod.ext (Subtype.ext ((BordismB.cylinderInCollar_fst_eq_zero_iff _).2 (by simp))) rfl
  have hout : ∀ x : S.carrier, (OpenClosedBordism.cylinder (toCurve S)).outEnd x =
      ((⟨1, by simp⟩, x) : Icc (0 : ℝ) 1 × S.carrier) := fun x =>
    Prod.ext (Subtype.ext ((BordismB.cylinderOutCollar_fst_eq_one_iff _).2 (by simp))) rfl
  have hd := disjoint_left.1
    (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 1) (M := S.carrier))
  have hb : quarterPlane.boundary (Icc (0 : ℝ) 1 × S.carrier) =
      univ ×ˢ (𝓡∂ 1).boundary S.carrier ∪ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ×ˢ univ :=
    ModelWithCorners.boundary_prod
  refine Set.ext fun (p : Icc (0 : ℝ) 1 × S.carrier) => ⟨fun hp => ⟨?_, ?_⟩, fun hp => ?_⟩
  · exact hb.symm.subset (Or.inl hp)
  · rintro (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
    · have e2 : x = p.2 := congrArg Prod.snd ((hin x).symm.trans e)
      exact hd hx (e2 ▸ hp.2)
    · have e2 : x = p.2 := congrArg Prod.snd ((hout x).symm.trans e)
      exact hd hx (e2 ▸ hp.2)
  · refine ⟨mem_univ _, ?_⟩
    by_contra hx
    have hi : p.2 ∈ (𝓡∂ 1).interior S.carrier := by
      rw [← ModelWithCorners.compl_boundary]
      exact hx
    rcases hb.subset hp.1 with h | ⟨h, -⟩
    · exact hx h.2
    · rw [boundary_Icc] at h
      rcases h with h | h
      · exact hp.2 (Or.inl ⟨p.2, hi, (hin p.2).trans (Prod.ext h.symm rfl)⟩)
      · exact hp.2 (Or.inr ⟨p.2, hi, (hout p.2).trans (Prod.ext h.symm rfl)⟩)

end Curve

section Closed

variable {M N : BordismB.ClosedOrientedManifold 1} {A A' : BordismB M N}
  {S S' : BordismB.ExtendedSurface}

/-- A closed oriented surface is also a bordism of dimension two without ends. For a diffeomorphism
`f` of closed surfaces, read as a diffeomorphism `ψ` of such bordisms, the mapping cylinder between
bordisms and the mapping cylinder between extended surfaces are the same manifold, with the same
collars of the source and of the target. -/
theorem exists_diffeomorph_mappingCylinder (a : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ A.carrier)
    (a' : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ A'.carrier)
    (ha' : S'.surface.orientation.Preserves A'.orientation a')
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (ψ : A.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ A'.carrier) (hψ : A.orientation.Preserves A'.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (A.inCollar p) = A'.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (A.outCollar p) = A'.outCollar p) (h : ∀ s, ψ (a s) = a' (f s)) :
    ∃ Θ : (BordismB.TwoBordism.mappingCylinder ψ hψ hin hout).carrier
        ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 2), 𝓡∂ 3⟯
          (BordismB.ExtendedBordismB.mappingCylinder f hf).toBordismB.carrier,
      (BordismB.TwoBordism.mappingCylinder ψ hψ hin hout).orientation.Preserves
          (BordismB.ExtendedBordismB.mappingCylinder f hf).toBordismB.orientation Θ ∧
        (∀ t s, Θ ((BordismB.TwoBordism.mappingCylinder ψ hψ hin hout).sourceCollar (t, a s)) =
          (BordismB.ExtendedBordismB.mappingCylinder f hf).toBordismB.inCollar (t, s)) ∧
        ∀ t s, Θ ((BordismB.TwoBordism.mappingCylinder ψ hψ hin hout).targetCollar (t, a' s)) =
          (BordismB.ExtendedBordismB.mappingCylinder f hf).toBordismB.outCollar (t, s) := by
  let e : (Icc (0 : ℝ) 1 × A.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 2), (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × S'.surface.carrier) :=
    (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr (ψ.trans a'.symm)
  let Θ := e.trans (ProdOverHalfSpace.diffeomorph 2 (Icc (0 : ℝ) 1 × S'.surface.carrier) ∞)
  refine ⟨Θ, ?_, fun t s => ?_, fun t s => ?_⟩
  · have he : ((Manifold.Orientation.icc 0 1).prod A.orientation).Preserves
        ((Manifold.Orientation.icc 0 1).prod S'.surface.orientation) e :=
      (Manifold.Orientation.preserves_diffeomorph_refl _).prodMap
        (hψ.diffeomorph_trans ha'.diffeomorph_symm)
        ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).mdifferentiable (by simp))
        ((ψ.trans a'.symm).mdifferentiable (by simp))
    exact he.diffeomorph_trans (ModelChange.preserves_equiv _ _ _)
  · have h1 : a'.symm (ψ (a s)) = f s := by rw [h, a'.symm_apply_apply]
    exact Prod.ext rfl h1
  · have h1 : a'.symm (ψ (ψ.symm (a' s))) = s := by
      rw [ψ.apply_symm_apply, a'.symm_apply_apply]
    exact Prod.ext rfl h1

end Closed

end SharedLemmasB
