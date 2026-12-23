import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ImagedCurves
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedArrows
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingArrows
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SourcePoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ReducedChains
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.PartPoints
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SeenParts
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.StrictBaseParts

/-!
# Induced chains that lose a given degree

Let `M → G` be a map of groups.  The chains for `M` that lose a given degree, with their last bundle
in an open part, are read with chosen images, together with the chains that they induce for `G`.
With their last bundle they are an embedded part of the chains for `M` over this open part, and of
the chains for `G`.  The points off these parts are chains for `M` that do not lose the degree, and
chains for `G` that do not come from chains for `M` that lose it.

## Main definitions

* `MainEquivalence.losingPairsι`: the chains that lose a given degree.
* `MainEquivalence.losingPairsLast`: their last bundles.

## Main results

* `MainEquivalence.isEmbeddedPart_losingFirst`, `MainEquivalence.isEmbeddedPart_losingSecond`: these
  are embedded parts.
* `MainEquivalence.isSeenAtFields_imagedFirst`, `MainEquivalence.isSeenAtFields_imagedSecond`:
  objects over the open part are zero if they vanish at fields.
* `MainEquivalence.exists_mem_pointsOff_first`, `MainEquivalence.exists_mem_pointsOff_second`: the
  points off these parts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductMap restrictPoints
  restrictPointsι)

namespace MainEquivalence

section Curve

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ))}
  {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ} {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ}
  {χ' : RatioFamily.{u, u + 1} L} {hχ' : IsDetRatio χ'}
  {hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  {A : ObjectProperty (rootedCurveFibre L ρ).obj}
  {hA : ∀ {x y : (rootedCurveFibre L ρ).obj}, (x ⟶ y) → A x → A y}
  {T : ObjectProperty (imagedPairs i hG hM σ).obj}
  {hT : ∀ {x y : (imagedPairs i hG hM σ).obj}, (x ⟶ y) → T x → T y}

/-- **Points of the second group off a part of the induced pairs** are points off a part of the
chains on the curve. -/
theorem exists_curveLift_mem_pointsOff {x : (fiberProduct (imagedPart hG o)
      ((restrictPointsι _ T hT).comp (imagedSecond i hG hM σ))).obj}
    (hx : x ∈ pointsOff (pairLift
      ((restrictPointsι _ (fun z => A ((imagedCurve i hG hM ρ).obj z) ∧
          T ((imagedAlong (ModuleOperation.toOperation.map o)).obj z)) fun m hz =>
            ⟨hA ((imagedCurve i hG hM ρ).map m) hz.1, hT ((imagedAlong _).map m) hz.2⟩).comp
        (imagedSecond i hG hM ρ))
      (restrictedMap (hT := hT) fun _ hz => hz.2)
      (eqToHom (restrictedMap_comp _
        (imagedAlong_imagedMap (PairedChain.toSecond_comp _) _ _).symm)))) :
    ∃ z ∈ pointsOff ((restrictPointsι _ A hA).comp
        ((twistedFibre (StackLine.Iso.refl _) ρ).comp (toCurveLifts i o))),
      (curveLifts i o).p.obj z = (fiberProduct _ _).p.obj x ∧
        Nonempty ((imagedFibre hG ρ).obj x.fst ⟶ (chainInclusion hG ρ).obj z.fst) ∧
          Nonempty ((twistedFibre (StackLine.Iso.refl _) σ).obj
            ((imagedCurve i hG hM σ).obj x.snd.obj) ⟶ z.snd) := by
  obtain ⟨Ψ, hΨ, ⟨α⟩, ⟨β⟩, ⟨γ⟩⟩ := exists_inducedLifts i o hG hM
  let y := (fiberProductMap _ _ (restrictPointsι _ T hT)).obj x
  refine ⟨Ψ.obj y, map_mem_pointsOff_restrictPoints hΨ (isPointEquivalence_imagedCurve i hG hM ρ) α
    fun z hz hz' => isEmpty_hom_of_mem_pointsOff
      (S := A.inverseImage (imagedCurve i hG hM ρ).toFunctor)
      (hS := fun m => hA ((imagedCurve i hG hM ρ).map m)) hx hz hz', Ψ.w_obj y, ⟨?_⟩,
    ⟨(invTransformation γ).toNatTrans.app y⟩⟩
  exact eqToHom (curveInclusion_curveObj χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) ρ _).symm ≫
      (chainInclusion hG ρ).map ((invTransformation β).toNatTrans.app y)

variable (i hG hM o) in
/-- Chains of the first group with a part that comes from induced pairs are chains on the curve. -/
theorem isPointEquivalence_firstChain :
    IsPointEquivalence ((fiberProductFst (imagedPart hM o) (imagedFirst i hG hM σ)).comp
      ((imagedFibre hM ρ).comp (chainProjection hM ρ))) :=
  (IsPointEquivalence.fiberProductFst _ (isPointEquivalence_sourceMap i hG hM σ)).comp
    ((isPointEquivalence_forgetImages _ _ (existsUnique_factor_of_leftFibrations hM) _).comp
      (isPointEquivalence_chainProjection hM ρ))

/-- **Points of the first group off a part of the induced pairs** are chains on the curve outside
this part. -/
theorem exists_curve_of_mem_pointsOff {x : (fiberProduct (imagedPart hM o)
      ((restrictPointsι _ T hT).comp (imagedFirst i hG hM σ))).obj}
    (hx : x ∈ pointsOff (pairLift
      ((restrictPointsι _ (fun z => A ((imagedCurve i hG hM ρ).obj z) ∧
          T ((imagedAlong (ModuleOperation.toOperation.map o)).obj z)) fun m hz =>
            ⟨hA ((imagedCurve i hG hM ρ).map m) hz.1, hT ((imagedAlong _).map m) hz.2⟩).comp
        (imagedFirst i hG hM ρ))
      (restrictedMap (hT := hT) fun _ hz => hz.2)
      (eqToHom (restrictedMap_comp _ (imagedAlong_imagedMap rfl _ _).symm))))
    (hf : IsField ((fiberProduct _ _).p.obj x)) :
    ∃ z : (rootedCurveFibre L ρ).obj, ¬ A z ∧ IsField ((rootedCurveFibre L ρ).p.obj z) ∧
      Nonempty ((imagedFibre hM ρ).obj x.fst ⟶ (chainInclusion hM ρ).obj z) := by
  have h := map_mem_pointsOff_restrictPoints (isPointEquivalence_firstChain i o hG hM)
    (isPointEquivalence_imagedCurve i hG hM ρ)
    (Φ := pairLift (imagedFirst i hG hM ρ) (imagedAlong (ModuleOperation.toOperation.map o))
      (eqToHom (imagedAlong_imagedMap rfl _ _).symm)) (Φ' := BasedFunctor.id _) (hS := hA) (𝟙 _)
    (x := (fiberProductMap _ _ (restrictPointsι _ T hT)).obj x) fun z hz hz' =>
      isEmpty_hom_of_mem_pointsOff (S := A.inverseImage (imagedCurve i hG hM ρ).toFunctor)
        (hS := fun m => hA ((imagedCurve i hG hM ρ).map m)) hx hz hz'
  let F := (imagedFibre hM ρ).comp (chainProjection hM ρ)
  have hf' : IsField ((rootedCurveFibre L ρ).p.obj (F.obj x.fst)) := (F.w_obj x.fst).symm ▸ hf
  exact ⟨F.obj x.fst, fun hz => (h ⟨_, hz⟩ hf').false (𝟙 _), hf',
    ⟨eqToHom (curveInclusion_curveObj χ' hχ' (exists_isHomLift_of_leftFibrations hM)
      (existsUnique_factor_of_leftFibrations hM) _ _).symm⟩⟩

end Curve

section Losing

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))

/-- The last part of chains with chosen images. -/
abbrev imagedChainsLast (ρ : ModuleOperation.{u + 1}) := imagedPart hG (toLastPart ρ)

variable (ρ : ModuleOperation.{u + 1})

/-- The last part of induced chains. -/
abbrev imagedPairsLast :
    (imagedPairs i hG hM ρ).toBasedCategory ⥤ᵇ (imagedPairs i hG hM (lastPart ρ)).toBasedCategory :=
  imagedAlong (hlift := InducedPair.exists_isHomLift hG hM)
    (hfac := InducedPair.existsUnique_factor hG hM)
    (ModuleOperation.toOperation.map (toLastPart ρ))

/-- The last bundle of the first group. -/
abbrev imagedBundle : (imagedPairs i hG hM (lastPart ρ)).toBasedCategory ⥤ᵇ
    (bunStack X (hopfGroup k H₁)).toBasedCategory :=
  (imagedCurve i hG hM (lastPart ρ)).comp
    ((forgetCurveRoots L (lastPart ρ)).comp (cutFunctor (GlobalCut.start _)))

variable {O : ObjectProperty (bunStack X (hopfGroup k H₁)).obj}
  (hO : (bunStack X (hopfGroup k H₁)).IsOpenPart O)

/-- The last parts with their bundle in an open part. -/
abbrev bundlesOver := restrictPointsι (imagedPairs i hG hM (lastPart ρ))
  (O.inverseImage (imagedBundle i hG hM ρ).toFunctor)
  (hO.inverseImage (imagedBundle i hG hM ρ)).of_hom

variable {n s : ℕ} (e : Fin (n + 1) → Fin s) (W : FDComod.{u, u} k H₁) (w : ℤ)

/-- The induced chains whose chain of the first group loses a given degree. -/
abbrev losingPairs :
    ObjectProperty (imagedPairs i hG hM (mapOperation (colourAction.{u + 1} n e))).obj :=
  (losesDegree L e W w).inverseImage (imagedCurve i hG hM _).toFunctor

variable {i hG hM e W w} in
/-- These chains are closed under maps. -/
theorem losingPairs.of_hom {x y} (f : x ⟶ y) (h : losingPairs i hG hM e W w x) :
    losingPairs i hG hM e W w y :=
  losesDegree.of_hom L e W w ((imagedCurve i hG hM _).map f) h

/-- The chains that lose a given degree, with their last bundle in an open part. -/
abbrev losingOver (O : ObjectProperty (bunStack X (hopfGroup k H₁)).obj) :
    ObjectProperty (imagedPairs i hG hM (mapOperation (colourAction.{u + 1} n e))).obj := fun z =>
  losingPairs i hG hM e W w z ∧
    O.inverseImage (imagedBundle i hG hM _).toFunctor ((imagedPairsLast i hG hM _).obj z)

include hO in
variable {i hG hM e W w} in
/-- These chains are closed under maps. -/
theorem losingOver.of_hom {x y} (f : x ⟶ y) (h : losingOver i hG hM e W w O x) :
    losingOver i hG hM e W w O y :=
  ⟨losingPairs.of_hom f h.1, (hO.inverseImage (imagedBundle i hG hM _)).of_hom
    ((imagedPairsLast i hG hM _).map f) h.2⟩

/-- **The chains that lose a given degree**, with their last bundle in an open part. -/
abbrev losingPairsι := restrictPointsι _ (losingOver i hG hM e W w O) (losingOver.of_hom hO)

/-- Their last parts. -/
abbrev losingPairsLast : (restrictPoints _ (losingOver i hG hM e W w O)
      (losingOver.of_hom hO)).toBasedCategory ⥤ᵇ (restrictPoints _ _
        (hO.inverseImage (imagedBundle i hG hM (mapOperation (colourAction.{u + 1} n e)))
          ).of_hom).toBasedCategory :=
  restrictedMap (q := imagedPairsLast i hG hM _) fun _ h => h.2

/-- The last parts of the chains that they induce. -/
theorem losingPairsLast_comp_second : ((losingPairsι i hG hM hO e W w).comp
      (imagedSecond i hG hM _)).comp (imagedChainsLast hG _) =
    (losingPairsLast i hG hM hO e W w).comp
      ((bundlesOver i hG hM _ hO).comp (imagedSecond i hG hM _)) :=
  restrictedMap_comp _ (imagedAlong_imagedMap (PairedChain.toSecond_comp _) _ _).symm

/-- The last parts of their chains for the first group. -/
theorem losingPairsLast_comp_first : ((losingPairsι i hG hM hO e W w).comp
      (imagedFirst i hG hM _)).comp (imagedChainsLast hM _) =
    (losingPairsLast i hG hM hO e W w).comp
      ((bundlesOver i hG hM _ hO).comp (imagedFirst i hG hM _)) :=
  restrictedMap_comp _ (imagedAlong_imagedMap rfl _ _).symm

end Losing

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  {n s : ℕ} (e : Fin (n + 1) → Fin s) {W : FDComod.{u, u} k H₁} (hW : Module.finrank k W = 1)
  (w : ℤ) {O : ObjectProperty (bunStack X (hopfGroup k H₁)).obj}
  (hO : (bunStack X (hopfGroup k H₁)).IsOpenPart O)

include hW in
/-- The chains that lose a given degree are an embedded part. -/
theorem isEmbeddedPart_losingPairs : IsEmbeddedPart (restrictPointsι
    (imagedPairs i hG hM (mapOperation (colourAction.{u + 1} n e))) (losingPairs i hG hM e W w)
      losingPairs.of_hom) :=
  isEmbeddedPart_of_cutOut ((cutOut_losesDegree L e hW w).preimage (imagedCurve i hG hM _))

include hW in
/-- **The chains of the first group that lose a given degree** are an embedded part of its chains
over an open part of the last bundles. -/
theorem isEmbeddedPart_losingFirst : IsEmbeddedPart (pairLift
    ((losingPairsι i hG hM hO e W w).comp (imagedFirst i hG hM _))
      (losingPairsLast i hG hM hO e W w)
      (eqToHom (losingPairsLast_comp_first i hG hM hO e W w))) :=
  isEmbeddedPart_restrictedMap_over (isEmbeddedPart_losingPairs i hG hM e hW w)
    (isEmbeddedPart_of_isPointEquivalence (isPointEquivalence_sourcePairs i hG hM (toLastPart _)))

omit [IsAlgClosed k] [CharZero k] in
/-- **Points of the first group off the chains that lose a given degree** are chains on the curve
that do not lose it. -/
theorem exists_mem_pointsOff_first {y : (fiberProduct (imagedChainsLast hM _)
      ((bundlesOver i hG hM _ hO).comp (imagedFirst i hG hM _))).obj}
    (hy : y ∈ pointsOff (pairLift
      ((losingPairsι i hG hM hO e W w).comp (imagedFirst i hG hM _))
        (losingPairsLast i hG hM hO e W w)
        (eqToHom (losingPairsLast_comp_first i hG hM hO e W w))))
    (hf : IsField ((fiberProduct _ _).p.obj y)) :
    ∃ z : (labelsActionFibre L e).obj, ¬ losesDegree L e W w z ∧
      IsField ((labelsActionFibre L e).p.obj z) ∧
        Nonempty ((imagedFibre hM _).obj y.fst ⟶ (chainInclusion hM _).obj z) :=
  exists_curve_of_mem_pointsOff (hA := losesDegree.of_hom L e W w) hy hf

omit [IsAlgClosed k] [CharZero k] in
/-- **Points of the second group off the chains that lose a given degree** are chains on the curve,
with a reduction of their last bundle to the open part, that do not come from such chains. -/
theorem exists_mem_pointsOff_second {y : (fiberProduct (imagedChainsLast hG _)
      ((bundlesOver i hG hM _ hO).comp (imagedSecond i hG hM _))).obj}
    (hy : y ∈ pointsOff (pairLift
      ((losingPairsι i hG hM hO e W w).comp (imagedSecond i hG hM _))
        (losingPairsLast i hG hM hO e W w)
        (eqToHom (losingPairsLast_comp_second i hG hM hO e W w))))
    (hf : IsField ((fiberProduct _ _).p.obj y)) :
    ∃ z ∈ pointsOff ((losesDegreeι L e W w).comp (twistedLifts i _)),
      IsField ((curveLifts i (toLastPart _)).p.obj z) ∧ O (lastLift z) ∧
        Nonempty ((imagedFibre hG _).obj y.fst ⟶ (chainInclusion hG _).obj z.fst) := by
  obtain ⟨z, hz, h, g, ⟨f⟩⟩ := exists_curveLift_mem_pointsOff (hA := losesDegree.of_hom L e W w) hy
  exact ⟨z, hz, h ▸ hf, hO.of_hom (((forgetCurveRoots _ _).comp
    (cutFunctor (GlobalCut.start _))).map f) y.snd.property, g⟩

variable [ConnectedSpace (PrimeSpectrum H₁)] (hH₁ : IsReductive k H₁)

include hH₁ in
/-- **Chains of the first group over an open part of the last bundles** are seen at fields. -/
theorem isSeenAtFields_imagedFirst : IsSeenAtFields (fiberProduct
    (imagedChainsLast hM (mapOperation (colourAction.{u + 1} n e)))
      ((bundlesOver i hG hM _ hO).comp (imagedFirst i hG hM _))) :=
  isSeenAtFields_restrictPoints (exists_finiteType_of_isPointEquivalence
    (isPointEquivalence_firstChain i (toLastPart _) hG hM)
      (exists_descended_rootedCurve hH₁ fun a _ b _ => Subsingleton.elim (α := Fin 1) a b))
    (hO.inverseImage _)

variable [ConnectedSpace (PrimeSpectrum H₂)] (hφ : IsIntegralHom (isogenyHom φ).left)
  (hH₂ : IsReductive k H₂)

include hH₁ hH₂ in
/-- **Chains of the second group over an open part of the last bundles** are seen at fields. -/
theorem isSeenAtFields_imagedSecond : IsSeenAtFields (fiberProduct
    (imagedChainsLast hG (mapOperation (colourAction.{u + 1} n e)))
      ((bundlesOver i hG hM _ hO).comp (imagedSecond i hG hM _))) := by
  obtain ⟨Ψ, hΨ, -⟩ := exists_inducedLifts i (toLastPart (mapOperation (colourAction.{u + 1} n e)))
    hG hM
  exact isSeenAtFields_restrictPoints (exists_finiteType_of_isPointEquivalence hΨ
    (exists_descended_curveLifts i hH₁ hH₂)) (hO.inverseImage _)

include hφ hH₁ hH₂ hW in
/-- **The chains induced by those that lose a given degree** are an embedded part of the chains of
the second group over an open part of the last bundles. -/
theorem isEmbeddedPart_losingSecond : IsEmbeddedPart (pairLift
    ((losingPairsι i hG hM hO e W w).comp (imagedSecond i hG hM _))
      (losingPairsLast i hG hM hO e W w)
      (eqToHom (losingPairsLast_comp_second i hG hM hO e W w))) :=
  isEmbeddedPart_restrictedMap_over (isEmbeddedPart_losingPairs i hG hM e hW w)
    (isEmbeddedPart_inducedPairs i hφ hH₁ hH₂ (o := toLastPart (mapOperation _)) rfl hG hM)

end MainEquivalence

end
