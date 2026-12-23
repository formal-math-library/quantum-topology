import Canon.Lemmas.MainEquivalence.StandardChains.ImagePoles
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.ImageRanges
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClassSupport
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartClasses

/-!
# Small poles at a member of a tuple

Small poles do not see transport of chains with roots that keeps all labels and inputs.  So the
chains over a colour of a tuple at which the crystal of a half-twisted sheaf does not vanish have
small poles when this holds for the sheaf at this colour alone.

## Main results

* `MainEquivalence.hasSmallPoles_localTransport_iff`, `MainEquivalence.HasSmallPoles.of_iso`
* `MainEquivalence.hasSmallPoles_of_member`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory.Hecke
  SatakeTheory SatakeTheory.LocalHecke
open LanglandsTheory hiding hoPullback
open FactorisationOperation
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace MainEquivalence

section

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : HopfAlgebra.BorelTorus k H Λ} {κ : Λ →+ ℤ} {ρ σ : FactorisationOperation.{u + 1}}

/-- **Small poles do not see transport** that keeps all labels and inputs. -/
theorem hasSmallPoles_localTransport_iff {o : ρ ⟶ σ} (ho : inputsBelow o = heckeInputs ρ)
    (ho' : Function.Surjective (labelMap o))
    (hσ : (FactorisationOperation.colour σ).isHecke = true) (y : (localFibre hL ρ).obj) :
    HasSmallPoles T κ ((localTransport hL o).obj y).1.chain ↔ HasSmallPoles T κ y.1.chain := by
  let m := RootedChainPoint.Hom.chain (toImage hL o y)
  have : IsIso m.map := isIso_map_toImage hL o y
  have hm : m.operation = _ := operation_toImage hL o y
  have h₁ : inputsBelow m.operation = heckeInputs y.1.chain.operation := by
    rw [hm]
    exact inputsBelow_conj _ _ ho
  have h₂ : Function.Surjective (labelMap m.operation) := by
    rw [hm]
    exact surjective_labelMap_conj _ _ ho'
  exact ⟨.of_image m h₁ h₂ ((congrArg (fun σ => (FactorisationOperation.colour σ).isHecke = true)
    ((localTransport hL o).obj y).2).mpr hσ), .image m h₁ h₂⟩

/-- They do not see isomorphisms. -/
theorem HasSmallPoles.of_iso {y z : (localFibre hL ρ).obj} (i : y ≅ z)
    (h : HasSmallPoles T κ y.1.chain) : HasSmallPoles T κ z.1.chain := by
  let m := RootedChainPoint.Hom.chain i.hom.1
  have : IsIso m.map := ((localFibre hL ρ).p.mapIso i).isIso_hom
  have hm : m.operation = eqToHom y.2 ≫ 𝟙 ρ ≫ eqToHom z.2.symm :=
    (fiber_map_fst (RootedChainPoint.toBase k H X) i.hom).trans (by simp)
  have h₁ : inputsBelow m.operation = heckeInputs y.1.chain.operation := by
    rw [hm]
    exact inputsBelow_conj _ _ inputsBelow_id
  have h₂ : Function.Surjective (labelMap m.operation) := by
    rw [hm]
    exact surjective_labelMap_conj _ _ fun i => ⟨i, rfl⟩
  exact .image m h₁ h₂ h

end

section

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- Chains over a part with the same labels, nodes and runs come from chains over the whole. -/
theorem exists_localTransport_iso {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}
    (ho : IsBijectivePart o) (z : (localFibre hL σ).obj) :
    ∃ b : (localFibre hL ρ).obj, b.1.chain.algebra = z.1.chain.algebra ∧
      Nonempty ((localTransport hL o).obj b ≅ z) := by
  have h := Hecke.isEquivalence_fiber_rootedTransport_of_isBijectivePart
    (invertible_runDet_chainPoint hH) (fun {_ _} f {_ _} e => exists_runPushMap hH f e)
    (fun P _ _ _ e => RunMul.exists_runCompositeMap hH P e)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ e e' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ e e')
    (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) ho
      ((localFibre hL σ).p.obj z)
  obtain ⟨b, ⟨i⟩⟩ := h.essSurj.mem_essImage (Functor.Fiber.mk (p := (localFibre hL σ).p) rfl)
  exact ⟨b.1, b.2, ⟨Functor.Fiber.fiberInclusion.mapIso i⟩⟩

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Classes of crystals vanish at an image exactly when their pullbacks do at the chain. -/
theorem vanishesAt_localTransport_iff {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ)
    {c : SheafClasses (operationPrestack _ _ (leftFibrations_localPoints hL) σ)}
    {b : (localFibre hL ρ).obj} :
    VanishesAt (pullbackClass (chainsIso hL σ).hom c) ((localTransport hL o).obj b) ↔
      VanishesAt (pullbackClass (chainsIso hL ρ).hom
        (pullbackClass (pointTransport hL o) c)) b := by
  rw [← vanishesAt_pullbackClass_iff, pullbackClass_pullbackClass, ← chainsIso_pointTransport,
    pullbackClass_pullbackClass]

variable [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : HopfAlgebra.BorelTorus k H Λ} {κ : Λ →+ ℤ} {S : FactorisationOperad.{u + 1}}
  {r : Fin (FactorisationOperad.toFinPtd.obj S).card} (hS : (S.colour r).isHecke = true)
  {x y : TwistedHo k H X} {θ : x ⟶ y}
  (hθ : (twistedIndex k H X).IsStronglyCocartesian (SatakeTheory.positionMap S r) θ)
  (hx : (twistedIndex k H X).obj x = S)
  (hy : (twistedIndex k H X).obj y = FactorisationOperad.single (S.colour r))

include hH hA hS hθ in
/-- **Small poles at a member of a tuple**, where its crystal does not vanish, are those of the
member alone. -/
theorem hasSmallPoles_of_member {K : CommAlgCat.{u} k}
    (hV : ∀ {z : (localFibre hL (colourIdentity (FactorisationOperad.single (S.colour r))
      (alone (S.colour r)))).obj}, (z.1.chain.algebra ≅ K) →
        ¬ VanishesAt (pullbackClass (chainsIso hL _).hom
          (crystalClass hL hy (alone (S.colour r)))) z → HasSmallPoles T κ z.1.chain)
    {z : (localFibre hL (colourIdentity S r)).obj} (e : z.1.chain.algebra ≅ K)
    (hz : ¬ VanishesAt (pullbackClass (chainsIso hL (colourIdentity S r)).hom
      (crystalClass hL hx r)) z) : HasSmallPoles T κ z.1.chain := by
  have hI : IsBijectivePart (toMember S r) := isBijectivePart_toInputIdentity S r _
  obtain ⟨b, hb, ⟨i⟩⟩ := exists_localTransport_iso hL hH hI z
  have h₁ : ¬ VanishesAt (pullbackClass (chainsIso hL (colourIdentity S r)).hom
      (crystalClass hL hx r)) ((localTransport hL (toMember S r)).obj b) :=
    fun h => hz (h.of_hom i.inv)
  have h₂ := mt (fun h => (vanishesAt_localTransport_iff hL (toMember S r)).2
    ((congrArg (fun c => VanishesAt (pullbackClass (chainsIso hL _).hom c) b)
      (pullbackClass_toMember hL hH hA r hθ hx hy)).mpr
        ((vanishesAt_localTransport_iff hL (toAlone S r)).1 h))) h₁
  refine .of_iso hL i ((hasSmallPoles_localTransport_iff hL ?_ hI.bijective_labelMap.2 hS b).2 ?_)
  · exact Set.Subset.antisymm FactorisationOperation.inputsBelow_subset fun a ha =>
      ⟨ha.1, a, trivial, rfl, congrArg some (eq_of_positionIndex ha.2)⟩
  · have key := hasSmallPoles_localTransport_iff (T := T) (κ := κ) hL
      (o := toAlone S r) (inputsBelow_toOutputPart _) (fun i => ⟨i, rfl⟩) hS b
    have := isIso_map_toImage hL (toAlone S r) b
    exact key.1 (hV ((asIso (RootedChainPoint.Hom.chain (toImage hL (toAlone S r) b)).map).symm ≪≫
      eqToIso hb ≪≫ e) h₂)

end

end MainEquivalence

end
