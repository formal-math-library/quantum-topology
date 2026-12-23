import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.TorsorValues
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.Unique
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.MarkedRestriction
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.FirstPower
import Canon.MainEquivalence.PowerRestriction

/-!
# The objects given by restricted representations

A homomorphism of groups, given on functions, takes the trivial torsors of a power of the one group
to those of the other, and changes of frames act on a restricted representation through it.  So for
a map of classifying stacks that the homomorphism induces, the object given by a representation
restricts to the object given by the restricted representation.

## Main definitions

* `MainEquivalence.restrictTorsor φ m`: the trivial torsors along a homomorphism.

## Main results

* `MainEquivalence.isRepresentationSheaf_pullback`: the sheaf of a representation, pulled back.
* `MainEquivalence.isGivenByRepresentation_restriction`: the objects given by representations.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory InfinityCat
  CartesianMonoidalCategory DerivedGeometry LanglandsStatement LanglandsTheory SSet
open DerivedGeometry.Prestack (dgPoints dgPointsMap sheafSingle sectionMap underlyingPullback)
open SSet.Truncated (mapHomotopyCategory)
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] (φ : H₁ →ₐc[k] H₂) {m : ℕ}

variable (m) in
/-- The power of a homomorphism of groups, on points. -/
def powerPrecomp : powerGroup k H₂ m ⟶ powerGroup k H₁ m where
  app R := GrpCat.ofHom
    { toFun := fun g i => pointsPrecomp φ R (g i)
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _ }
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => funext fun _ => Units.ext rfl)

variable (m) in
/-- The trivial torsors of a power along a homomorphism of groups. -/
abbrev restrictTorsor : PowerTorsor k H₂ m ⥤ PowerTorsor k H₁ m :=
  (ClassicalPrestack.classifyingHom (powerPrecomp φ m)).toFunctor

/-- The points of a factor act on a restricted representation through the homomorphism. -/
theorem factorAction_restrictPower (V : PowerRepresentation k H₁ m) (R : CommAlgCat.{u} k)
    (i : Fin m) (g : HopfAlgebra.Points k H₂ R) :
    (restrictPower φ V).factorAction R i g = V.factorAction R i (pointsPrecomp φ R g) := by
  refine congrArg (fun z => LinearMap.liftBaseChange R
    ((TensorProduct.comm k V.carrier R).toLinearMap ∘ₗ z)) ?_
  exact (LinearMap.comp_assoc _ _ _).symm.trans
    (congrArg (· ∘ₗ V.coact i) (LinearMap.lTensor_comp _ _ _).symm)

/-- Changes of frames act on a restricted representation through the homomorphism. -/
theorem frameChange_restrictPower (V : PowerRepresentation k H₁ m) {o o' : PowerTorsor k H₂ m}
    (f : o ⟶ o') : (restrictPower φ V).frameChange f =
      V.frameChange ((restrictTorsor φ m).map f) :=
  congrArg (fun z : Module.End o'.base (o'.base ⊗[k] V.carrier) =>
      z.restrictScalars k ∘ₗ TensorProduct.mk k o'.base V.carrier 1)
    (congrArg (fun z : Fin m → Module.End o'.base (o'.base ⊗[k] V.carrier) => (List.ofFn z).prod)
      (funext fun i => factorAction_restrictPower φ V o'.base i (f.elem i)))

variable [CharZero k]

/-- The classes of a representation, along the torsors that come from the other group, are those
of the restricted representation. -/
theorem hasActionClasses_restrictPower {V : PowerRepresentation k H₁ m} {T : PowerTorsor k H₁ m ⥤
      ((truncation 2).obj (singleModules k : SSet.{u + 1})).HomotopyCategory}
    (h : HasActionClasses V T) :
    HasActionClasses (restrictPower φ V) (restrictTorsor φ m ⋙ T) := by
  obtain ⟨θ, cls, hcls, hfree, hnat⟩ := h
  refine ⟨fun o => θ ((restrictTorsor φ m).obj o), fun o => cls ((restrictTorsor φ m).obj o),
    fun o => hcls _, fun o => hfree _, fun {o o'} f => ⟨(hnat ((restrictTorsor φ m).map f)).1,
      fun v => ((hnat ((restrictTorsor φ m).map f)).2 v).trans ?_⟩⟩
  rw [frameChange_restrictPower]
  rfl

/-- **The sheaf of a representation, pulled back along a map of prestacks** that a homomorphism of
groups induces, is that of the restricted representation. -/
theorem isRepresentationSheaf_pullback {Y Y' : Prestack k} {η : powerClassifying k H₁ m ⟶ Y.obj}
    {η' : powerClassifying k H₂ m ⟶ Y'.obj} {f : Y' ⟶ Y}
    (hf : AreNaturallyEquivalentOver Y.proj (η'.left ≫ f.hom.left)
      (nerveMap (restrictTorsor φ m) ≫ η.left)) {V : PowerRepresentation k H₁ m}
    {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} {S : PowerTorsor k H₁ m ⥤
      ((truncation 2).obj (dgPoints Y : SSet.{u + 1})).HomotopyCategory}
    (α : S ⋙ mapHomotopyCategory ((truncation 2).map (dgPoints.point Y)) ≅
      nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map η.left))
    (hA : HasActionClasses V (S ⋙ mapHomotopyCategory ((truncation 2).map (sheafSingle E)))) :
    IsRepresentationSheaf η' (restrictPower φ V) ((underlyingPullback f).app _ E) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  let L := mapHomotopyCategory ((truncation 2).map (dgPoints.point Y))
  let L' := mapHomotopyCategory ((truncation 2).map (dgPoints.point Y'))
  have : L.IsEquivalence := isEquivalence_hoFunctor_map (Prestack.isEquivalence_dgPoints_fst hT Y)
  have : L'.IsEquivalence :=
    isEquivalence_hoFunctor_map (Prestack.isEquivalence_dgPoints_fst hT Y')
  let D := mapHomotopyCategory ((truncation 2).map (dgPointsMap f))
  let Q := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map η'.left)
  let α' : (Q ⋙ L'.inv) ⋙ L' ≅ Q :=
    Functor.isoWhiskerLeft Q L'.asEquivalence.counitIso ≪≫ Q.rightUnitor
  have : Quasicategory (powerClassifying k H₂ m).left :=
    inferInstanceAs (Quasicategory (nerve (PowerTorsor k H₂ m)))
  obtain ⟨β⟩ := hf.areNaturallyEquivalent.nonempty_iso_hoFunctor
  refine isRepresentationSheaf_of_lifts α' hT ?_
  let P := mapHomotopyCategory ((truncation 2).map f.hom.left)
  let K := mapHomotopyCategory ((truncation 2).map (sheafSingle E))
  have hD : D ⋙ L = L' ⋙ P :=
    (mapHomotopyCategory_comp _ _).symm.trans ((congrArg (fun t => mapHomotopyCategory
      ((truncation 2).map t)) (Prestack.dgPointsMap_point f)).trans (mapHomotopyCategory_comp _ _))
  let γ : (Q ⋙ L'.inv) ⋙ D ≅ restrictTorsor φ m ⋙ S := Functor.fullyFaithfulCancelRight L
    (Functor.isoWhiskerLeft (Q ⋙ L'.inv) (eqToIso hD) ≪≫ Functor.isoWhiskerRight α' P ≪≫
      Functor.isoWhiskerLeft nerveToHo (eqToIso (mapHomotopyCategory_comp _ _).symm ≪≫ β) ≪≫
        eqToIso (SatakeTheory.comp_nerveToHo_map (restrictTorsor φ m) η.left).symm ≪≫
          Functor.isoWhiskerLeft (restrictTorsor φ m) α.symm)
  have e : D ⋙ K =
      mapHomotopyCategory ((truncation 2).map (sheafSingle ((underlyingPullback f).app _ E))) := by
    rw [← mapHomotopyCategory_comp]
    refine congrArg (fun t => mapHomotopyCategory ((truncation 2).map t))
      ((cancel_mono (singleModules k).ι).1 ?_)
    rw [Category.assoc, sheafSingle, sheafSingle, Subcomplex.lift_ι, Subcomplex.lift_ι,
      SatakeTheory.sectionMap_pullback]
  exact (hasActionClasses_restrictPower φ hA).of_iso
    (Functor.isoWhiskerRight γ.symm K ≪≫ Functor.isoWhiskerLeft (Q ⋙ L'.inv) (eqToIso e))

variable {φ} {BG₁ BG₂ : Prestack k} {η₁ : classifyingPoints k H₁ ⟶ BG₁.obj}
  {η₂ : classifyingPoints k H₂ ⟶ BG₂.obj} {r : BG₂ ⟶ BG₁}

omit [CharZero k] in
/-- The power of an induced map of classifying stacks is induced by the power of the
homomorphism. -/
theorem areNaturallyEquivalentOver_powerMap (hr : IsInducedClassifyingMap φ η₂ η₁ r) :
    AreNaturallyEquivalentOver (prestackPower BG₁ m).proj
      ((powerClassifyingMap η₂ m).left ≫ (powerMap r m).hom.left)
      (nerveMap (restrictTorsor φ m) ≫ (powerClassifyingMap η₁ m).left) := by
  refine areNaturallyEquivalentOver_power (F := powerClassifyingMap η₂ m ≫ (powerMap r m).hom)
    (G := ClassicalPrestack.animatedPointsMap
      (ClassicalPrestack.classifyingHom (powerPrecomp φ m)) ≫ powerClassifyingMap η₁ m) fun i => ?_
  rw [Category.assoc, Category.assoc, powerMap_powerEval, powerClassifyingMap_powerEval,
    ← Category.assoc, powerClassifyingMap_powerEval]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left (powerClassifyingProj i).left hr

/-- **The object given by a representation restricts to the object given by the restricted
representation**, for a map of classifying stacks that a homomorphism of groups induces. -/
theorem isGivenByRepresentation_restriction {X : Over (Spec (CommRingCat.of k))}
    (hη₁ : IsClassifyingStack k H₁ η₁) (hr : IsInducedClassifyingMap φ η₂ η₁ r) {n : ℕ}
    {V : PowerRepresentation k H₁ (n + 1)} {F : (representationFamily X BG₁ : SSet.{u + 1}) _⦋0⦌}
    (hF : IsGivenByRepresentation X η₁ n V F) :
    IsGivenByRepresentation X η₂ n (restrictPower φ V)
      ((representationRestriction X r).app _ F) := by
  obtain ⟨h, E, hE, e⟩ := hF
  obtain ⟨E₀, S, ⟨α⟩, hA⟩ := exists_sheaf_actionClasses hη₁ V
  have hE₀ := isRepresentationSheaf_of_lifts α (isEquivalence_toAnimated k) hA
  refine ⟨h, (underlyingPullback (powerMap r (n + 1))).app _ E₀,
    isRepresentationSheaf_pullback φ (areNaturallyEquivalentOver_powerMap hr) α hA, ?_⟩
  obtain ⟨σ, s, hs⟩ := F
  obtain rfl : σ = wholeVertex n := h
  have e₁ := CatTransfer.areNaturallyEquivalentOver_comp_left (restrictedPoints X r n)
    (CatTransfer.areNaturallyEquivalentOver_trans (isCoCartesianFamily_moduleFamilyProj k).1 e
      (CatTransfer.areNaturallyEquivalentOver_comp_left (markedEvaluation X BG₁ n)
        (areNaturallyEquivalentOver_sectionMap_of_isRepresentationSheaf hη₁ hE hE₀)))
  have eL : 𝟙 _ ≫ restrictedPoints X r n ≫ s = restrictedPoints X r n ≫ 𝟙 _ ≫ s := by
    rw [Category.id_comp, Category.id_comp]
  have eR : markedEvaluation X BG₂ n ≫
        sectionMap _ ((underlyingPullback (powerMap r (n + 1))).app _ E₀) =
      restrictedPoints X r n ≫ markedEvaluation X BG₁ n ≫ sectionMap _ E₀ := by
    rw [SatakeTheory.sectionMap_pullback, ← Category.assoc, ← restrictedPoints_markedEvaluation,
      Category.assoc]
  exact (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) eL eR).mpr e₁

end MainEquivalence
