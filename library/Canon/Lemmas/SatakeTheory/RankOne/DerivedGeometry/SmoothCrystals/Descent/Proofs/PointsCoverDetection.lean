import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.Proofs.CoverDetection
import Canon.Lemmas.InfinityCat.NerveReflection
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.PointsInOpen

/-!
# Affine coverings detect zero modules at classical points

Let `X` be smooth and separated over `k` and covered by affine opens.  A module over the resolved
algebra of a classical point of `X` is zero when its transports along the universal maps to the
classical points in the opens are.

## Main results

* `DerivedGeometry.ReductionPoint.isZero_hoObj_of_forall_landsIn`.
* `DerivedGeometry.ReductionPoint.exists_reflective_parts`: the reflections to the points in the
  opens, along whose tracks zero modules are detected.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry
  MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.ReductionPoint

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- **Affine coverings detect zero modules at classical points.** -/
theorem isZero_hoObj_of_forall_landsIn [Smooth X.hom] [IsSeparated X.hom] {ι : Sort*}
    (W : ι → X.left.Opens) (hW : ∀ i, IsAffineOpen (W i)) (hcover : ∀ p, ∃ i, p ∈ W i)
    {z : ReductionPoint X} {N : ∀ i, (landsIn (W i)).FullSubcategory}
    (η : ∀ i, z ⟶ (landsIn (W i)).ι.obj (N i))
    (hη : ∀ i, (landsIn (W i)).ι.IsUniversalArrowTo (η i))
    (x : (InfinityCat.fibre (moduleOneProj k) ((nerveMap (forget X) ≫ resolvedPoints k).app _
      (nerveEquiv.symm z : (nerve (ReductionPoint X) : SSet.{u + 1}) _⦋0⦌)) :
        SSet.{u + 1}) _⦋0⦌)
    (h : ∀ i (f : SSet.Edge
        ((nerveMap (forget X) ≫ resolvedPoints k).app _
          (nerveEquiv.symm z : (nerve (ReductionPoint X) : SSet.{u + 1}) _⦋0⦌))
        ((nerveMap (forget X) ≫ resolvedPoints k).app _
          (nerveEquiv.symm ((landsIn (W i)).ι.obj (N i)) :
            (nerve (ReductionPoint X) : SSet.{u + 1}) _⦋0⦌))),
      f.edge = (nerveMap (forget X) ≫ resolvedPoints k).app _ (nerve.edgeMk (η i)).edge →
      ∀ F, IsAssociatedFunctor (moduleOneProj k) f F → IsZero (SSet.hoObj (F.app _ x))) :
    IsZero (SSet.hoObj x) := by
  obtain ⟨l, hl⟩ := exists_lift z
  refine isZero_hoObj_of_forall_resolved_transport (fun i => (η i).val.hom) (fun i => ?_)
    (fun p => ?_) (congrArg ((resolvedPoints k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
    (fun i => congrArg ((resolvedPoints k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)) x
    fun i f hf => h i f (hf.trans (congrArg ((resolvedPoints k).app (op ⦋1⦌))
      (nerveMap_app_mk₁ (forget X) (η i)).symm))
  · have := isOpenImmersion_of_isUniversalArrowTo (hW i) (hη i)
    have : Flat ((algSpec (CommRingCat.of k)).map (η i).val.hom.op).left := inferInstance
    exact HasRingHomProperty.Spec_iff.1 this
  · obtain ⟨i, hi⟩ := hcover (l.left p)
    have hp : p ∈ Set.range ((algSpec (CommRingCat.of k)).map (η i).val.hom.op).left :=
      (range_of_isUniversalArrowTo (hW i) (hη i) hl).ge hi
    exact ⟨i, hp⟩

/-- The classical points in an open, as a part of the nerve of all classical points. -/
abbrev landsInPart (W : X.left.Opens) : (nerve (ReductionPoint X) : SSet.{u + 1}).Subcomplex :=
  InfinityCat.fullSubcomplex (nerve (ReductionPoint X)) (nerveVertices (landsIn W))

/-- **The classical points in the opens of an affine covering are reflective parts of all classical
points, along whose tracks zero modules are detected.** -/
theorem exists_reflective_parts [Smooth X.hom] [IsSeparated X.hom] {ι : Type}
    (W : ι → X.left.Opens) (hW : ∀ i, IsAffineOpen (W i)) (hcover : ∀ p, ∃ i, p ∈ W i) :
    ∃ (r : ∀ i, (nerve (ReductionPoint X) : SSet.{u + 1}) ⟶
        (landsInPart (W i) : SSet.{u + 1}))
      (H : ι → ((Δ[1] : SSet.{u + 1}) ⊗ nerve (ReductionPoint X) ⟶ nerve (ReductionPoint X))),
      (∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H i = 𝟙 _) ∧
      (∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H i =
        r i ≫ (landsInPart (W i)).ι) ∧
      (∀ i, Δ[1] ◁ (landsInPart (W i)).ι ≫ H i =
        snd _ _ ≫ (landsInPart (W i)).ι) ∧
      (∀ i (y : (nerve (ReductionPoint X) : SSet.{u + 1}) _⦋0⦌),
        (nerve (ReductionPoint X)).IsInvertibleEdge (SSet.yonedaEquiv
          (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const y) ≫ H i ≫ r i ≫
            (landsInPart (W i)).ι))) ∧
      (∀ i (y : (nerve (ReductionPoint X) : SSet.{u + 1}) _⦋0⦌),
        ∃ (N : (landsIn (W i)).FullSubcategory) (η : nerveEquiv y ⟶ (landsIn (W i)).ι.obj N),
          (landsIn (W i)).ι.IsUniversalArrowTo η ∧
            SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const y) ≫ H i) =
              ComposableArrows.mk₁ η) ∧
      ∀ (y : (nerve (ReductionPoint X) : SSet.{u + 1}) _⦋0⦌)
        (x : (InfinityCat.fibre (moduleOneProj k)
          ((nerveMap (forget X) ≫ resolvedPoints k).app _ y) : SSet.{u + 1}) _⦋0⦌),
        (∀ i (τ : SSet.Edge y ((landsInPart (W i)).ι.app _ ((r i).app _ y))),
          τ.edge = SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const y) ≫ H i) →
          ∀ T', IsAssociatedFunctor (moduleOneProj k)
              (τ.map (nerveMap (forget X) ≫ resolvedPoints k)) T' →
            IsZero (SSet.hoObj (T'.app _ x))) →
        IsZero (SSet.hoObj x) := by
  choose r H h₀ h₁ hA hinv htrack using fun i => exists_reflection_deformation fun z =>
    (exists_lift z).elim fun l hl => (exists_isUniversalArrowTo_landsIn (hW i) l hl).imp
      fun _ => Exists.imp fun _ => And.left
  refine ⟨r, H, h₀, h₁, hA, hinv, fun i y => ?_, fun y x h => ?_⟩
  · obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective y
    rw [Equiv.apply_symm_apply]
    exact htrack i z
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective y
  choose N η hη hτ using fun i => htrack i z
  refine isZero_hoObj_of_forall_landsIn W hW hcover η hη x fun i => ?_
  have e : (nerveEquiv.symm ((landsIn (W i)).ι.obj (N i)) :
      (nerve (ReductionPoint X) : SSet.{u + 1}) _⦋0⦌) =
        (landsInPart (W i)).ι.app _
          ((r i).app (op ⦋0⦌) (nerveEquiv.symm z)) := by
    have := congrArg (fun g => g.app (op ⦋0⦌) (nerveEquiv.symm z)) (h₁ i)
    refine Eq.trans ?_ this
    refine (nerve.edgeMk (η i)).tgt_eq.symm.trans ?_
    rw [show (nerve.edgeMk (η i)).edge =
      SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (nerveEquiv.symm z)) ≫ H i) from (hτ i).symm]
    refine (δ_yonedaEquiv_eq_app _ 0).trans (congrArg ((H i).app _) ?_)
    exact Prod.ext (stdSimplex.obj₀Equiv.injective rfl) rfl
  have key : ∀ (w : (nerve (ReductionPoint X) : SSet.{u + 1}) _⦋0⦌),
      nerveEquiv.symm ((landsIn (W i)).ι.obj (N i)) = w →
      (∀ τ : SSet.Edge (nerveEquiv.symm z) w, τ.edge = (nerve.edgeMk (η i)).edge →
        ∀ T', IsAssociatedFunctor (moduleOneProj k)
            (τ.map (nerveMap (forget X) ≫ resolvedPoints k)) T' →
          IsZero (SSet.hoObj (T'.app _ x))) →
      ∀ f, f.edge = (nerveMap (forget X) ≫ resolvedPoints k).app _ (nerve.edgeMk (η i)).edge →
        ∀ F, IsAssociatedFunctor (moduleOneProj k)
            (f : SSet.Edge ((nerveMap (forget X) ≫ resolvedPoints k).app _
                (nerveEquiv.symm z : (nerve (ReductionPoint X) : SSet.{u + 1}) _⦋0⦌))
              ((nerveMap (forget X) ≫ resolvedPoints k).app _
                (nerveEquiv.symm ((landsIn (W i)).ι.obj (N i)) :
                  (nerve (ReductionPoint X) : SSet.{u + 1}) _⦋0⦌))) F →
          IsZero (SSet.hoObj (F.app _ x)) := by
    rintro _ rfl hw f hf F hF
    obtain rfl : f = (nerve.edgeMk (η i)).map (nerveMap (forget X) ≫ resolvedPoints k) :=
      SSet.Edge.ext hf
    exact hw _ rfl F hF
  exact key _ e fun τ hτ' => h i τ (hτ'.trans (hτ i).symm)

end SatakeTheory.RankOne.DerivedGeometry.ReductionPoint

end
