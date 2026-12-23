import Canon.Lemmas.MainEquivalence.Families.Proofs.ForgottenOutputs
import Canon.Lemmas.MainEquivalence.Families.Proofs.MappedReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.OwnMaps
import Canon.Lemmas.MainEquivalence.Families.Proofs.ZeroReadings
import Canon.Lemmas.MainEquivalence.Hecke.ModulesAlone
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RepresentationsAlone
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SatakeModules

/-!
# The module beside representations alone

Representations alone stand beside a module with one endomorphism.  So they are read as zero at the
position of the module, at all objects that a functor carries to chains: over each map of positions
there is one map to them.

## Main results

* `SatakeTheory.MainEquivalence.IsZeroTuple.existsUnique_isHomLift`: maps to zero.
* `SatakeTheory.MainEquivalence.isZeroTuple_alone`: representations alone, at the chains of the group.
* `SatakeTheory.MainEquivalence.existsUnique_read_alone`: maps to representations alone.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands HopfAlgebra
  InfinityCat InfinityCat.Operators LanglandsStatement LanglandsTheory SatakeTheory.ModuleFibre
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **There is one map to zero** over each map of positions. -/
theorem IsZeroTuple.existsUnique_isHomLift {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    {w b : ((truncation 2).obj (valueTensor Y).total).HomotopyCategory} (h : IsZeroTuple w)
    {n : FinPtd.{u + 1}} (hn : (valuePositions Y).obj w = n) (f : (valuePositions Y).obj b ⟶ n) :
    ∃! φ : b ⟶ w, (valuePositions Y).IsHomLift f φ := by
  subst hn
  obtain ⟨N, hN, ⟨j⟩⟩ := id h
  let V := (valueColours Y).obj N
  let ψ : (valuePositions Y).obj b ⟶ FinPtd.of 1 := f ≫ (valuePositions Y).map j.hom ≫ eqToHom V.2
  obtain ⟨c, l, hl⟩ := (isOperatorCategory_homotopyIndex (valueTensor Y)).exists_lift b ψ
  let c' : Colour (valuePositions Y) := ⟨c, IsHomLift.codomain_eq (valuePositions Y) ψ l⟩
  let e : c' ⟶ V := ((valueColours Y).objObjPreimageIso c').inv ≫
    (valueColours Y).map (hN.from_ _)
  have h₁ : (valuePositions Y).map (l ≫ e.1 ≫ j.inv) = f := by
    have h₂ := IsHomLift.fac' (valuePositions Y) ψ l
    have h₃ := map_colourHom e
    rw [(valuePositions Y).map_comp, (valuePositions Y).map_comp, h₂, h₃]
    simp [ψ]
  exact ⟨_, h₁ ▸ IsHomLift.map (valuePositions Y) _, fun φ hφ => h.eq_of_map_eq
    ((IsHomLift.eq_of_isHomLift (valuePositions Y) f φ).symm.trans h₁.symm)⟩

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hS hG hL hA

/-- The tuple of the value of a module with representations. -/
theorem obj_satakeValues {x Y}
    (hx : (indexFunctor (plainProj (satakeFamily.proj hχ S))).obj x = Y) :
    (indexFunctor (globalAutomorphicFamily.proj χ hχ)).obj ((satakeValues hχ S).obj x) =
      PlainOperator.toHecke.obj Y := by
  have := (keepsLifts_satakeValues hχ hS hG hL hA).isHomLift (IsHomLift.id hx)
  exact IsHomLift.domain_eq _ (PlainOperator.toHecke.map (𝟙 Y)) ((satakeValues hχ S).map (𝟙 x))

/-- **The module beside representations alone** is read as zero. -/
theorem isZeroTuple_toModule (z : RepresentationsAlone hχ S)
    {A : BaseChange PlainOperator.colours (indexFunctor (representationFamily.proj X BG))} {v}
    {a : z.alone.obj A ⟶ v} (ha : (indexFunctor (plainProj
      (satakeFamily.proj hχ S))).IsStronglyCocartesian A.base.toModule a) (hv) :
    IsZeroTuple (((ownReadings hG hA).read (Operation.identity (PlainOperator.toHecke.obj
      (PlainOperator.moduleObject A.base.size)) (ModuleOperation.modulePosition _))).obj
        ⟨RootTuple.output _, (satakeValues hχ S).obj v, hv⟩) := by
  have hv' := IsHomLift.codomain_eq (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    A.base.toModule a
  refine (readsMaps_ownReadings hG hA (ModuleOperation.modulePosition _) _ _).isZeroTuple
    hv fun b hb => ?_
  obtain ⟨b', ⟨hb', rfl⟩, -⟩ := existsUnique_map_satakeValues hχ hS hG hL hA hv' hv' hb
  have h := z.eq_id (isColouring_satakeFamily hχ hS hG hL hA) ha hb'
  exact (congrArg (satakeValues hχ S).map h).trans ((satakeValues hχ S).map_id v)

variable {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ HeckeOperationWithAlgebra k}
  {hlift : ∀ (a : Q) {d : HeckeOperationWithAlgebra k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ HeckeChain χ hχ} (hF : F ⋙ HeckeChain.toBase χ hχ = q)
  [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  (z : RepresentationsAlone hχ S)

include hH

/-- **Representations alone are read as zero** at the module, at the chains of the group. -/
theorem isZeroTuple_alone {ρ : HeckeOperation.{u}}
    {A : BaseChange PlainOperator.colours (indexFunctor (representationFamily.proj X BG))}
    (v : ρ ⟶ Operation.identity A.base.operator (ModuleOperation.modulePosition _)) {h} :
    IsZeroTuple ((((keepsLifts_satakeValues hχ hS hG hL hA).readings (ownReadings hG hA)).read
      ρ).obj ⟨RootTuple.single v, z.alone.obj A, h⟩) := by
  have h₁ := (isColouring_satakeFamily hχ hS hG hL hA).exists_lift A.base.toModule (z.obj_eq A)
  refine Exists.elim h₁ fun w h₁ => Exists.elim h₁ fun a ha => ?_
  have hw := obj_satakeValues hS hG hL hA (IsHomLift.codomain_eq (indexFunctor (plainProj
    (satakeFamily.proj hχ S))) A.base.toModule a)
  have hm (p) : InfinityCat.positionMap HeckeActionOperad.toFinPtd.{u + 1}
      (PlainOperator.toHecke.map A.base.toModule) p = some (ModuleOperation.modulePosition _) ↔
        p = ModuleOperation.modulePosition _ :=
    positionsMap_forgetting_iff (PlainOperator.toHecke.map A.base.toModule) rfl (fun _ => rfl) p _
  have hf : IsIdle (mapOperation (PlainOperator.toHecke.map A.base.toModule)) :=
    Set.eq_empty_of_forall_notMem fun i hi => Bool.false_ne_true hi.1
  have ha' := (keepsLifts_satakeValues hχ hS hG hL hA).isStronglyCocartesian ha
  have hA' := obj_satakeValues hS hG hL hA (z.obj_eq A)
  exact isZeroTuple_single hm ha'.toIsHomLift hA' hw
    (isStronglyCocartesian_ownReadings hG hA hH hf ha' hA' hw _)
    (@Functor.IsEquivalence.faithful _ _ _ _ _ (isEquivalence_pullImaged _
      (objectsCorrespond_of_isNodeBijective hG
        (ρ := mapOperation (PlainOperator.toHecke.map A.base.toModule))
        (ρ' := identityOperation _) _
          (isNodeBijective_of_pre_eq _ rfl (fun _ => rfl) Function.bijective_id))))
    (isZeroTuple_toModule hS hG hL hA z ha hw) v

/-- **Representations alone are read as zero** at the module, at objects that are carried to chains
of the group. -/
theorem isZeroTuple_read_alone {ρ : HeckeOperation.{u}}
    {A : BaseChange PlainOperator.colours (indexFunctor (representationFamily.proj X BG))}
    (v : ρ ⟶ Operation.identity A.base.operator (ModuleOperation.modulePosition _)) {h} :
    IsZeroTuple (((satakeReadings hS hG hL hA hlift hfac hF).read ρ).obj
      ⟨RootTuple.single v, z.alone.obj A, h⟩) := by
  have h₀ := (isZeroTuple_alone hS hG hL hA hH z v (h := h)).pull (ClassicalPrestack.deRhamMap
    (imagedMap (hlift := hlift) (hfac := hfac) (hlift' := exists_isHomLift_of_leftFibrations hG)
      (hfac' := existsUnique_factor_of_leftFibrations hG) hF ρ))
  have e := Functor.congr_obj (homotopyReading_imagedMap (hlift := hlift) (hfac := hfac)
    (hlift' := exists_isHomLift_of_leftFibrations hG)
    (hfac' := existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ) hF ρ hA
      (globalAutomorphicFamily χ hχ).ι rfl) ⟨RootTuple.single v,
        (satakeValues hχ S).obj (z.alone.obj A), obj_satakeValues hS hG hL hA (z.obj_eq A)⟩
  exact (congrArg IsZeroTuple e).mp h₀

/-- **Maps to representations alone** at the module: there is one over each map of positions. -/
theorem existsUnique_read_alone {ρ : HeckeOperation.{u}}
    {A : BaseChange PlainOperator.colours (indexFunctor (representationFamily.proj X BG))}
    (v : ρ ⟶ Operation.identity A.base.operator (ModuleOperation.modulePosition _))
    {x : ((truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory}
    (f : (imagedIndex hlift hfac ρ).obj x ⟶ (RootTuple.part ρ).obj (RootTuple.single v)) :
    ∃! φ : x ⟶ ((z.readings (satakeReadings hS hG hL hA hlift hfac hF)).read ρ).obj
      ⟨RootTuple.single v, A, rfl⟩, (imagedIndex hlift hfac ρ).IsHomLift f φ := by
  have h₁ : IsZeroTuple (((z.readings (satakeReadings hS hG hL hA hlift hfac hF)).read ρ).obj
      ⟨RootTuple.single v, A, rfl⟩) :=
    isZeroTuple_read_alone (hlift := hlift) (hfac := hfac) hS hG hL hA hF hH z v
  exact h₁.existsUnique_isHomLift (Functor.congr_obj
    ((z.readings (satakeReadings hS hG hL hA hlift hfac hF)).read_index ρ)
      ⟨RootTuple.single v, A, rfl⟩) f

end SatakeTheory.MainEquivalence

end
