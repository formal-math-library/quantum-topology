import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedChains
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClassSupport
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartClasses
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GenericLocus
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.SeparatedValues

/-!
# Joins of crystals that vanish off an isogeny

The half-twisted sheaves of a reductive group are restricted to the Beilinson–Drinfeld
Grassmannians.  If the values of a functor of one label vanish at the points over fields that do not
lift along an isogeny, so do all joins of values: such a point lies in a stratum, where some labels
agree and the others are disjoint, and there the join is the product of one value at each label.

## Main definitions and results

* `MainEquivalence.VanishesOff`: classes on chains that vanish at those that do not lift.
* `MainEquivalence.vanishesOff_join`: joins at disjoint labels.
* `MainEquivalence.isZeroAtFields_of_isValueJoin`: joins of values.
-/

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry HopfAlgebra SSet Simplicial DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  SatakeTheory SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack hiding deRhamMap
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (colour labelMap Label)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hφ : DetTransfer.{u, u + 1} φ)
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))

/-- A class on the chains over an operation **vanishes off the lifts** if it does so at the chains
with a frame over fields that do not lift along the isogeny. -/
def VanishesOff {σ : FactorisationOperation.{u + 1}} (hσ : IsParallel σ)
    (s : SheafClasses (operationPrestack _ _ (leftFibrations_localPoints hL₂) σ)) : Prop :=
  ∀ a ∈ pointsOff (firstChainsMap hφ hL₁ hL₂ hσ), IsField ((firstChains hL₂ hσ).p.obj a) →
    VanishesAt (firstClass hL₂ hσ s) a

/-- Points that do not lift have extensions that do not. -/
theorem pointsOff_of_hom {k : Type u} [Field k] {E P : ClassicalPrestack k}
    {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {a b : P.obj} (f : a ⟶ b)
    (ha : a ∈ pointsOff Φ) : b ∈ pointsOff Φ :=
  fun c hc => ⟨fun g => (ha c hc).false (f ≫ g)⟩

variable {ρ σ τ : FactorisationOperation.{u + 1}} (hρ : IsParallel ρ) (hσ : IsParallel σ)
  (hτ : IsParallel τ) {hφ hL₁ hL₂}

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H₂)] in
/-- Classes on parts vanish at a chain exactly when the class does so at its part. -/
theorem vanishesAt_firstTransport_iff {o : ρ ⟶ σ}
    {s : SheafClasses (operationPrestack _ _ (leftFibrations_localPoints hL₂) σ)} {b} :
    VanishesAt (firstClass hL₂ hρ (pullbackClass (pointTransport hL₂ o) s)) b ↔
      VanishesAt (firstClass hL₂ hσ s) ((firstTransport hL₂ hρ hσ o).obj b) := by
  rw [← pullbackClass_firstTransport hL₂ hρ hσ, vanishesAt_pullbackClass_iff]

include hρ in
/-- A class vanishes at a chain that does not lift if one that agrees with it on a common part with
all steps **vanishes off the lifts**. -/
theorem VanishesOff.vanishesAt (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) {o : ρ ⟶ σ}
    {o' : ρ ⟶ τ} (ho : ReachesSteps o) (ho' : ReachesSteps o') {s t}
    (hst : pullbackClass (pointTransport hL₂ o) s = pullbackClass (pointTransport hL₂ o') t)
    (ht : VanishesOff hφ hL₁ hL₂ hτ t) {a : (firstChains hL₂ hσ).obj}
    (ha : a ∈ pointsOff (firstChainsMap hφ hL₁ hL₂ hσ))
    (ha' : IsField ((firstChains hL₂ hσ).p.obj a))
    (hl : a.1 ∈ (labelledPoints hL₂ σ).locus (Setoid.ker (labelMap o))
      ((colour ρ).cluster.comap (labelMap o))) : VanishesAt (firstClass hL₂ hσ s) a := by
  obtain ⟨b, ψ, hψ⟩ := exists_hom_firstTransport hL₂ hH₂ hρ hσ ho hl
  have := BunPicard.isIso_of_isHomLift_id (firstChains hL₂ hσ) ψ
    (R := (firstChains hL₂ hσ).p.obj a)
  refine VanishesAt.of_hom ?_ (inv ψ)
  rw [← vanishesAt_firstTransport_iff, hst, vanishesAt_firstTransport_iff hρ hτ]
  refine ht _ (firstTransport_mem_pointsOff hφ hL₁ hL₂ hρ hτ hH₁ hH₂ ho'
    (mem_pointsOff_of_firstTransport hφ hL₁ hL₂ hρ hσ (pointsOff_of_hom (inv ψ) ha))) ?_
  have hb := IsHomLift.domain_eq (firstChains hL₂ hσ).p (𝟙 ((firstChains hL₂ hσ).p.obj a)) ψ
  exact (((firstTransport hL₂ hρ hτ o').w_obj b).trans
    (((firstTransport hL₂ hρ hσ o).w_obj b).symm.trans hb)) ▸ ha'

section Sheaves

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
  (automorphicPoints.toAlgebras k H₂ X))] [InnerFibration (automorphicFamily.proj k H₂ X)]

/-- **The class of a join** at disjoint labels is the product of those of the inputs. -/
theorem firstClass_join (hH₂ : IsReductive k H₂) {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
    {c : Fin Z.index.card}
    (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c)
    (ho : JoinsApart (toOutputIdentity c f)) {x y : TwistedHo k H₂ X} {θ : x ⟶ y}
    (hθ : (twistedIndex k H₂ X).IsStronglyCocartesian f θ) (hx : (twistedIndex k H₂ X).obj x = Y)
    (hy : (twistedIndex k H₂ X).obj y = Z) (hρ : IsParallel ⟨Y, Z, f, c⟩) :
    firstClass hL₂ hρ (pullbackClass (pointTransport hL₂ (toOutputIdentity c f))
        (crystalClass hL₂ hy c)) =
      ∏ a, firstClass hL₂ hρ
        (pullbackClass (pointTransport hL₂ (toInputIdentity (h a))) (crystalClass hL₂ hx a)) := by
  obtain ⟨K, J, η, -, hK, hJ⟩ := exists_iso_of_isStronglyCocartesian hL₂ hH₂ h ho hθ hx hy
  have e := (pullbackClass_sheafClass (deRhamMap (localTransport hL₂ (toOutputIdentity c f)))
    J).trans (sheafClass_eq_iff.2 ⟨η.symm⟩)
  refine (pullbackClass_elementsProj hL₂ hρ (toOutputIdentity c f) _).symm.trans ?_
  refine (congrArg _ ((congrArg _ hJ.symm).trans (e.trans hK))).trans ((map_prod _ _ _).trans ?_)
  exact Finset.prod_congr rfl fun a _ => pullbackClass_elementsProj hL₂ hρ _ _

/-- **Joins at disjoint labels vanish** off the lifts when the steps do. -/
theorem vanishesOff_join (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) {n : ℕ}
    {x y : TwistedHo k H₂ X} {θ : x ⟶ y}
    (hθ : (twistedIndex k H₂ X).IsStronglyCocartesian (separateSteps n) θ)
    (hx : (twistedIndex k H₂ X).obj x = steps (n + 1))
    (hy : (twistedIndex k H₂ X).obj y = FactorisationOperad.single ⟨n, ⊥, true⟩)
    (h : ∀ a : Fin (n + 1), VanishesOff hφ hL₁ hL₂
      (isParallel_colourIdentity (steps (n + 1)) a rfl) (crystalClass hL₂ hx a)) :
    VanishesOff hφ hL₁ hL₂ (isParallel_colourIdentity (FactorisationOperad.single ⟨n, ⊥, true⟩)
      (0 : Fin 1) rfl) (crystalClass hL₂ hy (0 : Fin 1)) := by
  intro a ha ha'
  have hρ := isParallel_apartSteps.{u} n
  have hσ := isParallel_colourIdentity.{u} (FactorisationOperad.single ⟨n, ⊥, true⟩) (0 : Fin 1) rfl
  let T := firstTransport hL₂ hρ hσ (toOutputIdentity (0 : Fin 1) (separateSteps n))
  have hT : CoversLocus T Set.univ := coversLocus_firstTransport hL₂ hρ hσ
    (fun i => ⟨i, labelMap_toOutputPart (apartSteps.{u} n) i⟩)
      (coversLocus_toOutputIdentity hL₂ hH₂ n)
  have := ha'.nontrivial
  have : IsReduced ((firstChains hL₂ hσ).p.obj a) := by
    let := ha'.toField
    infer_instance
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum ((firstChains hL₂ hσ).p.obj a)) := inferInstance
  obtain ⟨b, m, -, q, -⟩ := hT.exists_smooth a trivial inferInstance p
  have : Nontrivial ((firstChains hL₂ hρ).p.obj b) := T.w_obj b ▸ q.nontrivial
  obtain ⟨z, f, -, hz, -⟩ := ClassicalPrestack.exists_isField b (AlgHom.id k _)
  refine VanishesAt.of_hom ?_ (m ≫ T.map f)
  refine (vanishesAt_firstTransport_iff hρ hσ).1 ?_
  refine (congrArg (VanishesAt · z) (firstClass_join hH₂ (f := separateSteps n)
    (c := (0 : Fin 1)) (positionMap_separateSteps n) (joinsApart_toOutputPart (ρ := apartSteps n)
      (eq_of_meets_apartSteps n)) hθ hx hy hρ)).mpr ?_
  obtain ⟨i, hi⟩ := exists_firstTransport_mem_pointsOff hφ hL₁ hL₂ hρ hH₁ hH₂
    (fun a => isParallel_colourIdentity (steps (n + 1)) a.1 rfl) (fun a => isInputPart_toStep n a.1)
      hz (mem_pointsOff_of_firstTransport hφ hL₁ hL₂ hρ hσ (pointsOff_of_hom (m ≫ T.map f) ha))
  exact VanishesAt.prod (i := i.1) ((vanishesAt_firstTransport_iff hρ _).2
    (h i.1 _ hi ((firstTransport hL₂ hρ _ (toStep n i.1)).w_obj z ▸ hz)))

end Sheaves

section Grassmannian

variable (n : ℕ)

variable (hL₁ hL₂) in
/-- **Points of the Grassmannian lift** when the chains with a frame do. -/
theorem firstGrassmannian_mem_pointsOff_iff (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    {b : (firstChains hL₂ (isParallel_identity n)).obj} :
    (firstGrassmannian hL₂ hH₂ n).obj b ∈ pointsOff (grassmannianMap hφ n hH₂) ↔
      b ∈ pointsOff (firstChainsMap hφ hL₁ hL₂ (isParallel_identity n)) :=
  have h (c : (firstChains hL₁ (isParallel_identity n)).obj) :
      Nonempty ((grassmannianMap hφ n hH₂).obj ((firstGrassmannian hL₁ hH₁ n).obj c) ≅
        (firstGrassmannian hL₂ hH₂ n).obj
          ((firstChainsMap hφ hL₁ hL₂ (isParallel_identity n)).obj c)) := ⟨Iso.refl _⟩
  ⟨mem_pointsOff_of_obj h, obj_mem_pointsOff h
    (fun a b => ((isPointEquivalence_firstGrassmannian hL₂ hH₂ n).1 a b).2)
      fun _ c _ => (isPointEquivalence_firstGrassmannian hL₁ hH₁ n).2 c⟩

variable {n} [InnerFibration (automorphicFamily.proj k H₂ X)]

variable (hL₁ hL₂) in
/-- **Restrictions to the Grassmannian vanish** off the lifts when the classes on chains do. -/
theorem vanishesOff_identity_iff (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    {M : (automorphicFamily k H₂ X : SSet.{u + 1}) _⦋0⦌}
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))
    (hx : (twistedIndex k H₂ X).obj (HomotopyCategory.mk M) =
      FactorisationOperad.single (heckeColour.{u} n)) :
    VanishesOff hφ hL₁ hL₂ (isParallel_identity n)
        (crystalClass hL₂ hx (alone (heckeColour.{u} n))) ↔
      IsZeroAtFields (pointsOff (grassmannianMap hφ n hH₂)) (grassmannianRestriction M.1 hM) := by
  have e (b) := (vanishesAt_pullbackClass_iff (s := sheafClass (grassmannianRestriction M.1 hM))
    (firstGrassmannian hL₂ hH₂ n) (a := b)).symm.trans
      (iff_of_eq (congrArg (VanishesAt · b) (pullbackClass_firstGrassmannian hL₂ hH₂ n M hM hx)))
  rw [isZeroAtFields_iff_vanishesAt]
  refine ⟨fun h a ha ha' => ?_, fun h b hb hb' => (e b).1 (h _
    ((firstGrassmannian_mem_pointsOff_iff hL₁ hL₂ n hH₁ hH₂).2 hb) hb')⟩
  obtain ⟨b, ψ, hψ⟩ := (isPointEquivalence_firstGrassmannian hL₂ hH₂ n).2 a
  have := BunPicard.isIso_of_isHomLift_id (grassmannianGerbe k H₂ X n) ψ
    (R := (grassmannianGerbe k H₂ X n).p.obj a)
  have hb := IsHomLift.domain_eq (grassmannianGerbe k H₂ X n).p
    (𝟙 ((grassmannianGerbe k H₂ X n).p.obj a)) ψ
  exact ((e b).2 (h b ((firstGrassmannian_mem_pointsOff_iff hL₁ hL₂ n hH₁ hH₂).1
    (pointsOff_of_hom (inv ψ) ha)) (hb ▸ ha'))).of_hom (inv ψ)

variable (hA : IsCoCartesianFibration (automorphicFamily.proj k H₂ X))

include hA in
/-- **Steps of a tuple vanish** off the lifts when the restriction of the member does. -/
theorem vanishesOff_member (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) (a : Fin (n + 1))
    {x : TwistedHo k H₂ X} {M : (automorphicFamily k H₂ X : SSet.{u + 1}) _⦋0⦌}
    {θ : x ⟶ HomotopyCategory.mk M} (hθ : (twistedIndex k H₂ X).IsStronglyCocartesian
      (SatakeTheory.positionMap (steps (n + 1)) a) θ)
    (hx : (twistedIndex k H₂ X).obj x = steps (n + 1))
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} 0)))
    (h : IsZeroAtFields (pointsOff (grassmannianMap hφ 0 hH₂)) (grassmannianRestriction M.1 hM)) :
    VanishesOff hφ hL₁ hL₂ (isParallel_colourIdentity (steps (n + 1)) a rfl)
      (crystalClass hL₂ hx a) := by
  intro b hb hb'
  have hy := IsHomLift.codomain_eq (twistedIndex k H₂ X)
    (SatakeTheory.positionMap (steps (n + 1)) a) θ
  refine VanishesOff.vanishesAt (isParallel_memberOperation n a) _ (isParallel_identity 0) hH₁ hH₂
    (o := memberStep n a) (o' := aloneStep n a) (reachesSteps_memberStep n a)
    (reachesSteps_aloneStep n a) (pullbackClass_toMember hL₂ hH₂ hA (S := steps (n + 1)) a hθ hx hy)
    ((vanishesOff_identity_iff hL₁ hL₂ hH₁ hH₂ hM hy).2 h) hb hb' ⟨fun i j _ => ?_,
      fun _ _ hij => absurd trivial hij⟩
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  rfl

include hA in
/-- **Joins of values vanish** off the lifts when the values do. -/
theorem isZeroAtFields_of_isValueJoin {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    {R : OneLabelFunctor C (twistedIndex k H₂ X)}
    (hR : ∀ (V : C) (M : (automorphicFamily k H₂ X : SSet.{u + 1}) _⦋0⦌) (hM),
      R.toFunctor.obj V = HomotopyCategory.mk M →
        IsZeroAtFields (pointsOff (grassmannianMap hφ 0 hH₂))
          (grassmannianRestriction (n := 0) M.1 hM)) {n p : ℕ} {V : Fin p → C}
    {g : steps p ⟶ FactorisationOperad.single (heckeColour.{u} n)}
    {M : (automorphicFamily k H₂ X : SSet.{u + 1}) _⦋0⦌}
    (hJ : R.IsValueJoin V g (HomotopyCategory.mk M)) (hM) :
    IsZeroAtFields (pointsOff (grassmannianMap hφ n hH₂))
      (grassmannianRestriction (n := n) M.1 hM) := by
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH₂).1
  have hL₁ := (leftFibrations_chains (X := X) hH₁).1
  have hL₂ := (leftFibrations_chains (X := X) hH₂).1
  have hP := hasTuples_automorphicFamily hH₂ hA
  have hx := hJ.obj_eq
  refine (vanishesOff_identity_iff hL₁ hL₂ hH₁ hH₂ hM hx).1 fun a ha ha' => ?_
  let x := firstLabels hL₂ (isParallel_identity n)
  obtain ⟨b, m, hdis, hb, -, -⟩ := x.exists_localisation ha'.isDomain
  obtain ⟨z, f, -, hz, -⟩ := ClassicalPrestack.exists_isField b (AlgHom.id k _)
  refine VanishesAt.of_hom ?_ (m ≫ f)
  let S : Setoid (Fin (n + 1)) := Setoid.ker fun i => x.point i a
  obtain ⟨l, q, ι, hq, hι, hqι⟩ := exists_surjective_injective fun i => (Quotient.mk S i).out
  have hqS : ∀ i j, q i = q j ↔ x.point i a = x.point j a := fun i j => by
    rw [← hι.eq_iff, hqι, hqι]
    exact Quotient.out_inj.trans Quotient.eq
  obtain ⟨N, θ, hθ⟩ := hP.hasImages (identifyLabels q hq) (HomotopyCategory.mk M) hx
  obtain ⟨y, ζ, hζ⟩ := hP.hasImages (separateLabels l) N
    (IsHomLift.codomain_eq (twistedIndex k H₂ X) (identifyLabels q hq) θ)
  have hN : R.IsValueJoin V (g ≫ identifyLabels q hq) N := by
    obtain ⟨T, t, hT, ht⟩ := hJ
    exact ⟨T, t ≫ θ, hT, isStronglyCocartesian_comp ht hθ rfl⟩
  obtain ⟨W, hW⟩ := hN.exists_separate hP hζ
  obtain ⟨U, hU⟩ := OneLabelFunctor.exists_isValueTuple (F := R) hP W
  obtain ⟨T, t, ht⟩ := hP.hasImages (joinSteps l (Equiv.refl _)) U hU.1
  obtain ⟨ζ', hζ'⟩ := hW ⟨U, t, hU, ht⟩
  have hy := IsHomLift.codomain_eq (twistedIndex k H₂ X) (separateLabels l) ζ
  have hjoin := vanishesOff_join (hφ := hφ) (hL₁ := hL₁) (hL₂ := hL₂) hH₁ hH₂
    (isStronglyCocartesian_comp ht hζ' rfl) hU.1 hy fun i => by
      obtain ⟨M', hM'⟩ := HomotopyCategory.mk_surjective (R.toFunctor.obj (W i))
      have h := hU.2 i
      rw [← hM'] at h
      obtain ⟨π, hπ⟩ := h
      have hM₁ : M'.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} 0)) :=
        ComposableArrows.ext₀ ((congrArg (twistedIndex k H₂ X).obj hM').trans
          (R.obj_toFunctor (W i)))
      exact vanishesOff_member hA hH₁ hH₂ i hπ hU.1 hM₁ (hR (W i) M' hM₁ hM'.symm)
  have hu := (isUnaryMap_identifyLabels.{u + 1} q hq).comp (isUnaryMap_separateLabels l)
  refine VanishesOff.vanishesAt (isParallel_of_isUnaryMap hu (0 : Fin 1) rfl)
    (isParallel_identity n) _ hH₁ hH₂ (hu.reachesSteps_toInputIdentity rfl)
    (hu.reachesSteps_toOutputIdentity (0 : Fin 1)) (pullbackClass_crystalClass_alone hL₂ hH₂ hA
      (g := identifyLabels q hq ≫ separateLabels l) rfl (isStronglyCocartesian_comp hθ hζ rfl)
        hx hy).symm hjoin (pointsOff_of_hom (m ≫ f) ha) hz ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · exact (x.map_point i (m ≫ f)).symm.trans
      ((congrArg (_ ≫ ·) ((hqS i j).1 hij)).trans (x.map_point j (m ≫ f)))
  · exact (hdis i j fun h => hij ((hqS i j).2 h)).of_hom f

end Grassmannian

end MainEquivalence

end
