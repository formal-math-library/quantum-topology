import Canon.Lemmas.MainEquivalence.Commutators.PairsInTurn
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ConvolutionArrows
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.JoinedKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TrivialPairDiscs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UnitOfTuple
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UnitPairs

/-!
# The kernel of a product with the unit

The kernel of the product of a representation with the trivial one gets a universal arrow from the
product of their kernels.  It is an isomorphism on the chains by which the trivial representation
acts trivially.

## Main results

* `MainEquivalence.IsActionKernelClass.isIso_map_later`: the trivial representation acts second.
* `MainEquivalence.IsActionKernelClass.isIso_map_first`: it acts first.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands SSet Simplicial DerivedGeometry
  LanglandsStatement LanglandsTheory LanglandsStatement.HeckeActionOperad LanglandsSpectral
  SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.Tori Opposite
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass QCoh SheafClasses exists_sheafClass_eq)
open SatakeTheory.LocalHecke
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.RanTuples (wholeObj Labels)
open SatakeTheory.OneLabel (ZeroOver)
open LanglandsTheory.Kashiwara (avoiding)

namespace MainEquivalence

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

include hH hS in
/-- The crystal of a tuple at a colour vanishes off the trivial chains when the colour is that of
the trivial representation. -/
theorem exists_zeroOver_of_unit [InnerFibration (automorphicFamily.proj k H X)]
    {Y : FactorisationOperad.{u + 1}} {b : Fin Y.index.card}
    {d : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (hZ : FactorisationOperad.single (Y.colour b) = (heckeObject.{u + 1} r).points)
    {g : Y ⟶ (heckeObject.{u + 1} r).points} (hg : positionMap Y b ≫ eqToHom hZ = g)
    {c : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject r).points) :
      SSet.{u + 1}) _⦋0⦌}
    (hc : c.1 = S.app _ ((unitRepresentations X BG).app (op ⦋0⦌)
      (nerveEquiv.symm (heckeObject r).points)))
    (hd : Carries (K := Δ[0]) (automorphicFamily.proj k H X) g (SSet.const d) (SSet.const c))
    (hx : (twistedIndex k H X).obj (HomotopyCategory.mk d.1) = Y) :
    ∃ D : (QCoh (localFibre hL (colourIdentity Y b)).deRham : SSet.{u + 1}) _⦋0⦌,
      sheafClass D = pullbackClass (chainsIso hL (colourIdentity Y b)).hom
          (crystalClass hL hx b) ∧
        ZeroOver (avoiding _ (agreeing hL Set.univ)) (hoObj D) := by
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  obtain ⟨θ, hθ⟩ := exists_isStronglyCocartesian_of_carries hd
  replace hθ : (twistedIndex k H X).IsStronglyCocartesian g θ := hθ
  have hy := IsHomLift.codomain_eq (twistedIndex k H X) g θ
  let v {Y : FactorisationOperad.{u + 1}} {z : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
      (hz : (twistedIndex k H X).obj (HomotopyCategory.mk z) = Y) :
      (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨z.1, (vertex_mem_fibre_iff _ _ _).2
      (nerveEquiv.injective (hz.trans (Equiv.apply_symm_apply _ _).symm))⟩
  have hu : IsChainUnit hL hH ((colourCrystal hL hH (wholeObj.{u} r) (0 : Fin 1)).app _ (v hy)) :=
    isChainUnit_unitRepresentations_whole hS (congrArg Subtype.val hc)
  have hD := sheafClass_colourCrystal_eq hL hH (x := v hx) rfl hx b
  exact ⟨_, hD, (IsChainUnit.of_isStronglyCocartesian (hL := hL) (hH := hH) hZ hg hθ hx hy hD
    (sheafClass_colourCrystal_eq hL hH (x := v hy) rfl hy (0 : Fin 1)) hu).zeroOver⟩

include hH hS in
/-- The universal arrow to the kernel of a product of two sheaves is an isomorphism where one of the
two colours acts by trivial chains, if the crystal of this colour vanishes off these. -/
private theorem isIso_map_of_zeroOver [InnerFibration (automorphicFamily.proj k H X)]
    {q : Fin (n + r + 1 + 1) → Fin (t + 1)} {hq : Function.Surjective q} {e : Fin (t + 1) → Fin s}
    {A : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    {A' : (QCoh (spreadPrestack X BG (Labels.{u} r)) : SSet.{u + 1}) _⦋0⦌}
    {c : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌}
    {c' : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject r).points) : SSet.{u + 1}) _⦋0⦌}
    (hc : ((toFullFibre _ _).app _ c).1 =
      ((fibreMap S hS.1.choose _).app _ ((fromSpreadSheaves X BG n).app _ A)).1)
    (hc' : ((toFullFibre _ _).app _ c').1 =
      ((fibreMap S hS.1.choose _).app _ ((fromSpreadSheaves X BG r).app _ A')).1) {b : Fin 2}
    (hu : ∀ {d : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (pairObject n r).points) :
        SSet.{u + 1}) _⦋0⦌},
      Carries (K := Δ[0]) (automorphicFamily.proj k H X) (keepFirst n r) (SSet.const d)
        (SSet.const ((toFullFibre _ _).app _ c)) →
      Carries (K := Δ[0]) (automorphicFamily.proj k H X) (Hom.points (actFirstMap n r))
        (SSet.const d) (SSet.const ((toFullFibre _ _).app _ c')) →
      ∀ hx : (twistedIndex k H X).obj (HomotopyCategory.mk d.1) = (pairObject n r).points,
        ∃ D : (QCoh (localFibre hL (colourIdentity (pairObject n r).points b)).deRham :
            SSet.{u + 1}) _⦋0⦌,
          sheafClass D = pullbackClass (chainsIso hL (colourIdentity (pairObject n r).points b)).hom
              (crystalClass hL hx b) ∧
            ZeroOver (avoiding _ (agreeing hL Set.univ)) (hoObj D))
    {M : sheafColours (pairFibre L q hq e).deRham} {N : sheafColours (labelsActionFibre L e).deRham}
    {ζ : M ⟶ (colourPullback (deRhamMap (joinOfPair L q hq e))).obj N}
    (hζ : (colourPullback (deRhamMap (joinOfPair L q hq e))).IsUniversalArrowTo ζ)
    (hM : toSkeleton M = pullbackClass (deRhamMap (firstOfPair L q hq e))
        (sheafClass ((chainSheaves hG (e ∘ q ∘ leftLabel n r)).app _ c)) *
      pullbackClass (deRhamMap (laterOfPair L q hq e))
        (sheafClass ((chainSheaves hG (e ∘ q ∘ rightLabel n r)).app _ c')))
    {Z : ClassicalPrestack k} {T : Z.toBasedCategory ⥤ᵇ (pairFibre L q hq e).toBasedCategory}
    (hp : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd (pairJoin.{u} q hq) a =
      some (0 : Fin 1))
    (hT : ∀ {ψ : (pairFibre L q hq e).toBasedCategory ⥤ᵇ
        (joinDisc hL (pairJoin q hq)).toBasedCategory}, IsJointDisc hG hL (pairJoin q hq) e ψ →
      ∀ z, (localTransport hL (toInputIdentity (hp b))).obj (ψ.obj (T.obj z)) ∈
        agreeing hL Set.univ) : IsIso ((colourPullback (deRhamMap T)).map ζ) := by
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  obtain ⟨A'', hA''⟩ := exists_sheafClass_eq (pullbackClass (spreadDiagonal X BG
    fun i : Labels.{u} n => (⟨q (leftLabel n r i.down)⟩ : Labels.{u} t)) (sheafClass A) *
      pullbackClass (spreadDiagonal X BG fun i : Labels.{u} r =>
        (⟨q (rightLabel n r i.down)⟩ : Labels.{u} t)) (sheafClass A'))
  obtain ⟨d, h₁, h₂, h₃⟩ := exists_joinedSheafColours hS.1 hA hq hA''
  obtain ⟨c'', hc''⟩ := exists_toFullFibre_eq ((fibreMap S hS.1.choose _).app _
    ((fromSpreadSheaves X BG t).app _ A''))
  have key {l : ℕ} {g : (pairObject n r).points ⟶ (heckeObject l).points}
      {x y : (fibre (automorphicFamily.proj k H X) (ComposableArrows.mk₀ (heckeObject l).points) :
        SSet.{u + 1}) _⦋0⦌}
      (h : Carries (K := Δ[0]) (automorphicFamily.proj k H X) g (SSet.const d) (SSet.const y))
      (hx : x.1 = y.1) :
      Carries (K := Δ[0]) (automorphicFamily.proj k H X) g (SSet.const d) (SSet.const x) :=
    Subtype.ext hx ▸ h
  have hx : (twistedIndex k H X).obj (HomotopyCategory.mk d.1) = (pairObject n r).points :=
    (congrArg nerveEquiv ((vertex_mem_fibre_iff _ _ _).1 d.2)).trans (Equiv.apply_symm_apply _ _)
  obtain ⟨ψ, hψ⟩ := exists_isJointDisc hG hL (pairJoin q hq) e
  obtain ⟨D, hD, hz⟩ := hu (key h₁ hc) (key h₂ hc') hx
  exact isIso_map_chainSheaves hH hG hL q hq e (key h₁ hc) (key h₂ hc')
    (key h₃ (congrArg Subtype.val hc'')) hx hD hz hp hψ hζ hM (hT hψ)

include hL hH hS

/-- **The universal arrow to the kernel of a product with the unit**, the unit acting second, is an
isomorphism where the second step is trivial. -/
theorem IsActionKernelClass.isIso_map_later {q : Fin (n + r + 1 + 1) → Fin (t + 1)}
    {hq : Function.Surjective q} {e : Fin (t + 1) → Fin s}
    {a : SheafClasses (spreadPrestack X BG (Labels.{u} n))}
    {f : SheafClasses (labelsActionFibre L (e ∘ q ∘ leftLabel n r)).deRham}
    {f' : SheafClasses (labelsActionFibre L (e ∘ q ∘ rightLabel n r)).deRham}
    (h : IsActionKernelClass S hG (e ∘ q ∘ leftLabel n r) a f)
    (h' : IsActionKernelClass S hG (e ∘ q ∘ rightLabel n r) 1 f')
    {M : sheafColours (pairFibre L q hq e).deRham} {N : sheafColours (labelsActionFibre L e).deRham}
    {ζ : M ⟶ (colourPullback (deRhamMap (joinOfPair L q hq e))).obj N}
    (hζ : (colourPullback (deRhamMap (joinOfPair L q hq e))).IsUniversalArrowTo ζ)
    (hM : toSkeleton M = pullbackClass (deRhamMap (firstOfPair L q hq e)) f *
      pullbackClass (deRhamMap (laterOfPair L q hq e)) f')
    {Z : ClassicalPrestack k} {T : Z.toBasedCategory ⥤ᵇ (pairFibre L q hq e).toBasedCategory}
    (hT : ∀ z, (actionDisc hG hL _).obj ((laterOfPair L q hq e).obj (T.obj z)) ∈
      agreeing hL Set.univ) : IsIso ((colourPullback (deRhamMap T)).map ζ) := by
  have : InnerFibration (automorphicFamily.proj k H X) :=
    (isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)).1
  obtain ⟨A, c, rfl, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'.exists_unit hL hS
  exact isIso_map_of_zeroOver hL hH hS hc (hc'.trans (congrArg (S.app _)
    fromSpreadSheaves_structureSheaf.symm)) (fun _ hd hx => exists_zeroOver_of_unit hL hH hS rfl
      ((Category.comp_id _).trans positionMap_pairObject_one) hc' hd hx) hζ hM (fun _ => rfl)
        fun hψ z => mem_agreeing_laterOfPair (fun _ => rfl) hψ (hT z)

/-- **The universal arrow to the kernel of a product with the unit**, the unit acting first, is an
isomorphism where the first step is trivial. -/
theorem IsActionKernelClass.isIso_map_first {q : Fin (n + r + 1 + 1) → Fin (t + 1)}
    {hq : Function.Surjective q} {e : Fin (t + 1) → Fin s}
    {a : SheafClasses (spreadPrestack X BG (Labels.{u} r))}
    {f : SheafClasses (labelsActionFibre L (e ∘ q ∘ leftLabel n r)).deRham}
    {f' : SheafClasses (labelsActionFibre L (e ∘ q ∘ rightLabel n r)).deRham}
    (h : IsActionKernelClass S hG (e ∘ q ∘ leftLabel n r) 1 f)
    (h' : IsActionKernelClass S hG (e ∘ q ∘ rightLabel n r) a f')
    {M : sheafColours (pairFibre L q hq e).deRham} {N : sheafColours (labelsActionFibre L e).deRham}
    {ζ : M ⟶ (colourPullback (deRhamMap (joinOfPair L q hq e))).obj N}
    (hζ : (colourPullback (deRhamMap (joinOfPair L q hq e))).IsUniversalArrowTo ζ)
    (hM : toSkeleton M = pullbackClass (deRhamMap (firstOfPair L q hq e)) f *
      pullbackClass (deRhamMap (laterOfPair L q hq e)) f')
    {Z : ClassicalPrestack k} {T : Z.toBasedCategory ⥤ᵇ (pairFibre L q hq e).toBasedCategory}
    (hT : ∀ z, (actionDisc hG hL _).obj ((firstOfPair L q hq e).obj (T.obj z)) ∈
      agreeing hL Set.univ) : IsIso ((colourPullback (deRhamMap T)).map ζ) := by
  have : InnerFibration (automorphicFamily.proj k H X) :=
    (isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)).1
  obtain ⟨c, hc, rfl⟩ := h.exists_unit hL hS
  obtain ⟨A', c', rfl, hc', rfl⟩ := h'
  exact isIso_map_of_zeroOver hL hH hS (hc.trans (congrArg (S.app _)
    fromSpreadSheaves_structureSheaf.symm)) hc' (fun hd _ hx => exists_zeroOver_of_unit hL hH hS rfl
      ((Category.comp_id _).trans positionMap_pairObject_zero) hc hd hx) hζ hM (fun _ => rfl)
        fun hψ z => mem_agreeing_firstOfPair (fun _ => rfl) hψ (hT z)

end MainEquivalence

end
