import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ConvolvedKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelClasses
import Canon.Lemmas.MainEquivalence.Local.Proofs.JoinedUnits
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.UnitColours

/-!
# The unit kernel on chains of two steps

A Satake functor takes the trivial representations over all tuples of colours to sheaves that are
carried to each other by all operations and whose crystals are units.  On the chains whose bundles
agree the crystal of a join of such sheaves is the product of those at the inputs.  So on chains of
two steps whose bundles agree on the discs the kernel of the structure sheaf with several labels is
the product of the kernels of the two colours.

See more: Section 5 of the paper of Mirković and Vilonen on the geometric Satake equivalence.

## Main results

* `SatakeTheory.MainEquivalence.prod_pullbackClass_of_isChainUnit`: joins of units.
* `SatakeTheory.MainEquivalence.isChainUnit_unitRepresentations_pair`: the trivial representations.
* `MainEquivalence.IsActionKernelClass.pullbackClass_joinOfPair_unit`: the kernel of a join.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  ClassicalLanglands SSet LanglandsStatement LanglandsTheory Simplicial Opposite
  LanglandsStatement.HeckeActionOperad
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.RanTuples (wholeObj Labels)
open SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι restrictPointsLift)

namespace SatakeTheory.MainEquivalence

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The trivial representations over two tuples have a strongly cocartesian arrow over every
operation, and so have their values. -/
theorem exists_isStronglyCocartesian_unit
    (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z)
    {x y : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hx : x = S.app _ ((unitRepresentations X BG).app (op ⦋0⦌) (nerveEquiv.symm Y)))
    (hy : y = S.app _ ((unitRepresentations X BG).app (op ⦋0⦌) (nerveEquiv.symm Z))) :
    ∃ θ : HomotopyCategory.mk (V := (truncation 2).obj (automorphicFamily k H X : SSet.{u + 1})) x ⟶
      HomotopyCategory.mk y, (twistedIndex k H X).IsStronglyCocartesian f θ := by
  subst hx hy
  have := hA.1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hU : (unitRepresentations X BG ≫ S) ≫ automorphicFamily.proj k H X = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (unitRepresentations X BG ≫ ·) hS.choose).trans
      (unitRepresentations_proj X BG))
  exact ⟨_, IsCoCartesianEdge.isStronglyCocartesian_homMk
    (e := (nerve.edgeMk f).map (unitRepresentations X BG ≫ S))
    ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).2 (hS.choose_spec.1 _
      ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge
        (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG) _).1
          (isCoCartesianEdge_unitRepresentations X BG _)))) f
    (ConcreteCategory.congr_hom (NatTrans.congr_app hU (op ⦋1⦌)) _)⟩

variable {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H} [InnerFibration (automorphicFamily.proj k H X)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {A : Type u} [CommRing A] [HopfAlgebra k A]
  {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)} {η : classifyingPoints k A ⟶ BG.obj}

/-- Classes that agree on a part of a prestack agree on what goes there. -/
theorem pullbackClass_eq_of_restrictPoints {k : Type u} [Field k] [CharZero k]
    {Y : ClassicalPrestack k} {P : ObjectProperty Y.obj} {hP : ∀ {a b : Y.obj}, (a ⟶ b) → P a → P b}
    {a b : SheafClasses Y.deRham}
    (h : pullbackClass (deRhamMap (restrictPointsι Y P hP)) a =
      pullbackClass (deRhamMap (restrictPointsι Y P hP)) b) {W : ClassicalPrestack k}
    (T : W.toBasedCategory ⥤ᵇ Y.toBasedCategory) (hT : ∀ w, P (T.obj w)) :
    pullbackClass (deRhamMap T) a = pullbackClass (deRhamMap T) b := by
  have h₀ : (restrictPointsLift (hP := hP) T hT).comp (restrictPointsι Y P hP) = T := rfl
  rw [← h₀, Tori.pullbackClass_deRhamMap_comp, h, ← Tori.pullbackClass_deRhamMap_comp]

/-- **On the chains whose bundles agree a join of units is their product.** -/
theorem prod_pullbackClass_of_isChainUnit
    [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))]
    {Y Z : FactorisationOperad.{u + 1}} {x y : TwistedHo k H X} {θ : x ⟶ y} {f : Y ⟶ Z}
    {c : Fin Z.index.card}
    (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c)
    (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ)
    (hx : (twistedIndex k H X).obj x = Y) (hy : (twistedIndex k H X).obj y = Z)
    {D : ∀ a, (QCoh (localFibre hL (colourIdentity Y a)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hD : ∀ a, sheafClass (D a) = pullbackClass (chainsIso hL (colourIdentity Y a)).hom
      (crystalClass hL hx a)) (hD' : ∀ a, IsChainUnit hL hH (D a)) {W : ClassicalPrestack k}
    (T : W.toBasedCategory ⥤ᵇ (localFibre hL ⟨Y, Z, f, c⟩).toBasedCategory)
    (hT : ∀ w, T.obj w ∈ agreeing hL Set.univ) :
    pullbackClass (deRhamMap (T.comp (localTransport hL (toOutputIdentity c f))))
        (pullbackClass (chainsIso hL (colourIdentity Z c)).hom (crystalClass hL hy c)) =
      ∏ a, pullbackClass (deRhamMap (T.comp (localTransport hL (toInputIdentity (h a)))))
        (pullbackClass (chainsIso hL (colourIdentity Y a)).hom (crystalClass hL hx a)) := by
  obtain ⟨K, J, η, hη, hK, hJ, eK, eJ⟩ :=
    _root_.MainEquivalence.exists_isUniversalArrowTo_of_isStronglyCocartesian hL hH h hθ hx hy
  have hK' : IsChainUnit hL hH K := .of_prod (i := id) (fun a => iff_of_true (h a) ⟨a, rfl⟩) hD'
    (eK.trans (Finset.prod_congr rfl fun a _ =>
      (congrArg _ (hD a).symm).trans (pullbackClass_sheafClass _ _)))
  let ρ : FactorisationOperation.{u + 1} := ⟨Y, Z, f, c⟩
  have := isIso_map_idleFibreι hH (isUniversallyLeftAdjointable_toOutputIdentity hL hH f c)
    (Hecke.inputsBelow_toOutputPart ρ).ge (fun j => ⟨j, Hecke.labelMap_toOutputPart ρ j⟩) rfl hK
      hK'.zeroOver hJ hη
  have e : pullbackClass (deRhamMap (idleFibreι hL)) (sheafClass K) =
      pullbackClass (deRhamMap (idleFibreι hL)) (pullbackClass (deRhamMap (localTransport hL
        (toOutputIdentity c f))) (sheafClass J)) := by
    rw [pullbackClass_sheafClass, pullbackClass_sheafClass, pullbackClass_sheafClass]
    exact sheafClass_eq_iff.2 ⟨@asIso _ _ _ _ _ this⟩
  rw [Tori.pullbackClass_deRhamMap_comp, ← eJ, ← pullbackClass_eq_of_restrictPoints
    (hP := fun φ => mem_agreeing_of_hom hL φ) e T hT, eK, map_prod]
  exact Finset.prod_congr rfl fun a _ => (Tori.pullbackClass_deRhamMap_comp _ _ _).symm

/-- **The crystals of the trivial representations** at the colours of a tuple are units. -/
theorem isChainUnit_unitRepresentations_pair (hS : IsSatakeMap P Pd η S) {n r : ℕ} (a : Fin 2)
    {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (pairObject.{u + 1} n r).points) :
        SSet.{u + 1}) _⦋0⦌}
    (hx : x.1 = (S.app _ ((unitRepresentations X BG).app (op ⦋0⦌)
      (nerveEquiv.symm (pairObject.{u + 1} n r).points))).1) :
    IsChainUnit hL hH ((colourCrystal hL hH (pairObject.{u + 1} n r).points a).app _ x) := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  have := quasicategory_localHeckeSheaves (X := X) hH
  let R := localRealisation hL hH hq
  let U := unitRepresentations X BG ≫ S ≫ (automorphicFamily k H X).ι
  have hU : U ≫ sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (unitRepresentations X BG ≫ ·)
      ((Category.assoc _ _ _).trans hS.1.choose)).trans (unitRepresentations_proj X BG))
  have hU' (e : (nerve FactorisationOperad.{u + 1}) _⦋1⦌) : IsCoCartesianEdge (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) (U.app _ e) :=
    Tori.isCoCartesianEdge_representation_ι hH hS.1 _ (isCoCartesianEdge_unitRepresentations X BG e)
  let v (Y : FactorisationOperad.{u + 1}) : (fibre (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
        (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨U.app _ (nerveEquiv.symm Y), (vertex_mem_fibre_iff _ _ _).2
      (ConcreteCategory.congr_hom (NatTrans.congr_app hU (op ⦋0⦌)) _)⟩
  have key {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z) :
      Nonempty ((sheafTransport hq f).obj (hoObj (v Y)) ≅ hoObj (v Z)) :=
    ⟨(R.exists_iso_of_isStronglyCocartesian _ (R.isStronglyCocartesian f _) _
      (IsCoCartesianEdge.isStronglyCocartesian_homMk (e := (nerve.edgeMk f).map U) (hU' _) f
        (ConcreteCategory.congr_hom (NatTrans.congr_app hU (op ⦋1⦌)) _))).choose⟩
  obtain rfl : x = v (pairObject.{u + 1} n r).points := Subtype.ext hx
  refine IsChainUnit.of_positionMap hq (A := hoObj (v (pairObject.{u + 1} n r).points)) ?_
  obtain rfl | rfl := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) a
  · obtain ⟨i⟩ := key (SatakeTheory.positionMap (pairObject.{u + 1} n r).points (0 : Fin 2))
    exact (isChainUnit_unitRepresentations_whole hS (x := v (wholeObj n)) rfl).of_iso
      ((colourCrystalHo hL hH (wholeObj.{u} n) (0 : Fin 1)).mapIso i.symm)
  · obtain ⟨i⟩ := key (SatakeTheory.positionMap (pairObject.{u + 1} n r).points (1 : Fin 2))
    exact (isChainUnit_unitRepresentations_whole hS (x := v (wholeObj r)) rfl).of_iso
      ((colourCrystalHo hL hH (wholeObj.{u} r) (0 : Fin 1)).mapIso i.symm)

end SatakeTheory.MainEquivalence

namespace MainEquivalence

open SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.Tori

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hH : HopfAlgebra.IsReductive k H) (hS : IsSatakeMap P Pd η S) {n r t s : ℕ}

omit [ConnectedSpace (PrimeSpectrum H)] in
include hL hS in
/-- The kernel of the structure sheaf is that of the value at the trivial representations. -/
theorem IsActionKernelClass.exists_unit {e : Fin (n + 1) → Fin s}
    {f : SheafClasses (labelsActionFibre L e).deRham} (h : IsActionKernelClass S hG e 1 f) :
    ∃ c : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
        (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌,
      ((toFullFibre _ _).app _ c).1 = S.app _ ((unitRepresentations X BG).app (op ⦋0⦌)
        (nerveEquiv.symm (heckeObject n).points)) ∧
      f = sheafClass ((chainSheaves hG e).app _ c) := by
  obtain ⟨c, hc⟩ := SatakeTheory.Tori.exists_toFullFibre_eq ((fibreMap S hS.1.choose _).app _
    ((fromSpreadSheaves X BG n).app _ (structureSheaf _)))
  exact ⟨c, (congrArg Subtype.val hc).trans (congrArg (S.app _) fromSpreadSheaves_structureSheaf),
    h.unique hS.1.choose hL ⟨_, c, sheafClass_structureSheaf _, congrArg Subtype.val hc, rfl⟩⟩

include hL hH hS

/-- **The kernel of the unit on chains of two steps**: where their discs agree it is the product of
those of two units. -/
theorem IsActionKernelClass.pullbackClass_joinOfPair_unit {q : Fin (n + r + 1 + 1) → Fin (t + 1)}
    {hq : Function.Surjective q} {e : Fin (t + 1) → Fin s}
    {f : SheafClasses (labelsActionFibre L (e ∘ q ∘ leftLabel n r)).deRham}
    {f' : SheafClasses (labelsActionFibre L (e ∘ q ∘ rightLabel n r)).deRham}
    {f'' : SheafClasses (labelsActionFibre L e).deRham}
    (h : IsActionKernelClass S hG (e ∘ q ∘ leftLabel n r) 1 f)
    (h' : IsActionKernelClass S hG (e ∘ q ∘ rightLabel n r) 1 f')
    (h'' : IsActionKernelClass S hG e 1 f'')
    {ψ : (pairFibre L q hq e).toBasedCategory ⥤ᵇ (joinDisc hL (pairJoin q hq)).toBasedCategory}
    (hψ : IsJointDisc hG hL (pairJoin q hq) e ψ) {Z : ClassicalPrestack k}
    (T : Z.toBasedCategory ⥤ᵇ (pairFibre L q hq e).toBasedCategory)
    (hT : ∀ z, ψ.obj (T.obj z) ∈ agreeing hL Set.univ) :
    pullbackClass (deRhamMap (T.comp (joinOfPair L q hq e))) f'' =
      pullbackClass (deRhamMap (T.comp (firstOfPair L q hq e))) f *
        pullbackClass (deRhamMap (T.comp (laterOfPair L q hq e))) f' := by
  obtain ⟨c, hc, rfl⟩ := h.exists_unit hL hS
  obtain ⟨c', hc', rfl⟩ := h'.exists_unit hL hS
  obtain ⟨c'', hc'', rfl⟩ := h''.exists_unit hL hS
  have hE := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hE (isPushforwardClosed_isHalfTwisted hH)
  have := hE.1
  have := hA.1
  -- the units and the arrows between them
  obtain ⟨θ, hθ⟩ := exists_isStronglyCocartesian_unit hA hS.1 (keepFirst n r) rfl hc
  obtain ⟨θ', hθ'⟩ :=
    exists_isStronglyCocartesian_unit hA hS.1 (Hom.points (actFirstMap n r)) rfl hc'
  obtain ⟨θ'', hθ''⟩ := exists_isStronglyCocartesian_unit hA hS.1 (pairJoin q hq) rfl hc''
  have hx := IsHomLift.domain_eq (twistedIndex k H X) (keepFirst n r) θ
  have hy := IsHomLift.codomain_eq (twistedIndex k H X) (keepFirst n r) θ
  have hy' := IsHomLift.codomain_eq (twistedIndex k H X) (Hom.points (actFirstMap n r)) θ'
  have hy'' := IsHomLift.codomain_eq (twistedIndex k H X) (pairJoin q hq) θ''
  have hp (a : Fin 2) : InfinityCat.positionMap FactorisationOperad.toFinPtd
    (pairJoin.{u} q hq) a = some (0 : Fin 1) := rfl
  let v : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (pairObject.{u + 1} n r).points) :
        SSet.{u + 1}) _⦋0⦌ := ⟨(S.app _ ((unitRepresentations X BG).app (op ⦋0⦌)
          (nerveEquiv.symm (pairObject.{u + 1} n r).points))).1, (vertex_mem_fibre_iff _ _ _).2
            (nerveEquiv.injective (hx.trans (Equiv.apply_symm_apply _ _).symm))⟩
  have e₁ := prod_pullbackClass_of_isChainUnit (hL := hL) (hH := hH)
    (Y := (pairObject.{u + 1} n r).points) (Z := (heckeObject.{u + 1} t).points)
    (f := pairJoin q hq) (c := (0 : Fin 1)) hp hθ'' hx hy''
    (fun a => sheafClass_colourCrystal_eq hL hH (x := v) rfl hx a)
    (fun a => isChainUnit_unitRepresentations_pair hS a rfl) (T.comp ψ) hT
  obtain ⟨κ, -⟩ := exists_joinPair hH hG hL (pairJoin q hq) e
    (not_isKeptPosition_join hp (zero_ne_one (α := Fin 2))) hψ
  have key {V : ClassicalPrestack k} (G : (joinDisc hL (pairJoin q hq)).toBasedCategory ⥤ᵇ
        V.toBasedCategory) (m) :
      pullbackClass (deRhamMap T) (pullbackClass (deRhamMap (ψ.comp G)) m) =
        pullbackClass (deRhamMap ((T.comp ψ).comp G)) m := by
    rw [pullbackClass_deRhamMap_comp, pullbackClass_deRhamMap_comp, pullbackClass_deRhamMap_comp]
  have key' (m) : pullbackClass (deRhamMap (T.comp (joinOfPair L q hq e)))
      (pullbackClass (deRhamMap (actionDisc hG hL e)) m) =
        pullbackClass (deRhamMap ((T.comp ψ).comp (joinTransport hL (pairJoin q hq)))) m :=
    (pullbackClass_deRhamMap_comp T _ _).trans ((congrArg _ ((pullbackClass_deRhamMap_comp
      (joinOfPair L q hq e) (actionDisc hG hL e) m).symm.trans
        (DFunLike.congr_fun (pullbackClass_eq_of_natTrans κ).symm m))).trans (key _ m))
  refine ((congrArg _ (sheafClass_chainSheaves hG hL e c'' hy'')).trans (key' _)).trans
    (e₁.trans ((Fin.prod_univ_two _).trans (congrArg₂ (· * ·) ?_ ?_)))
  · exact ((key _ _).symm.trans ((congrArg _ (pullbackClass_firstOfPair hG hL hp hψ hx hH hθ
      hy).symm).trans (pullbackClass_deRhamMap_comp _ _ _).symm)).trans
        (congrArg _ (sheafClass_chainSheaves hG hL _ c hy).symm)
  · exact ((key _ _).symm.trans ((congrArg _ (pullbackClass_laterOfPair hG hL hp hψ hx hH hθ'
      hy').symm).trans (pullbackClass_deRhamMap_comp _ _ _).symm)).trans
        (congrArg _ (sheafClass_chainSheaves hG hL _ c' hy').symm)

end MainEquivalence

end
