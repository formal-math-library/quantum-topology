import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FramelessChains
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwistedRetracts
import Canon.Lemmas.SatakeTheory.Existence.Assembly.JoinedGenerators.FibreRetracts
import Canon.Lemmas.SatakeTheory.Existence.GeneratorCriterion
import Canon.Lemmas.SatakeTheory.Existence.Haar.StepCovers
import Canon.Lemmas.SatakeTheory.Existence.Strata.Restrictions

/-!
# Vanishing off an isogeny from objects with one label

Let a functor to the half-twisted sheaves of a group keep the universal images under the operations
of the factorisation operad, and let every object over a tuple with separate labels be a direct
summand of a product of objects with one label, from some class, and of objects over base colours.
If the values on this class vanish at the points over fields that do not lift along an isogeny, all
values do so: a point over a field lies in a stratum, where some labels agree and the others are
disjoint, and there the value is a direct summand of a product.

## Main results

* `MainEquivalence.pullbackClass_of_isUnaryMap`: classes of restrictions.
* `MainEquivalence.vanishesOff_of_strata`: restrictions to strata are enough.
* `MainEquivalence.vanishesOff_of_isOrderless`: products over different labels.
* `MainEquivalence.VanishesOff.of_retract`: direct summands.
* `MainEquivalence.vanishesOff_of_generators`: objects with one label are enough.
-/

universe v₁ u₁ u

open CategoryTheory AlgebraicGeometry HopfAlgebra SSet Simplicial DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  SatakeTheory SatakeTheory.LocalHecke
open DerivedGeometry.Prestack hiding deRhamMap
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (colour labelMap)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace MainEquivalence

/-- Labels that agree over a nonzero algebra are not disjoint. -/
theorem not_isDisjoint_of_point_eq {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {W : ClassicalPrestack k} {ι : Type*} {x : PointLabels X W ι} {a : W.obj}
    (ha : Nontrivial (W.p.obj a)) {i j : ι} (h : x.point i a = x.point j a) :
    ¬ x.IsDisjoint i j a := fun h' => by
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum (W.p.obj a)) := inferInstance
  exact h' p ⟨⟩ (congrArg (_ ≫ ·) ((congrArg Over.Hom.left h).symm.trans (Category.id_comp _).symm))

/-- **A step with one label** is a part of an operation with one input. -/
theorem isInputPart_toInputIdentity {U Z : FactorisationOperad.{u + 1}} {g : U ⟶ Z}
    {a : Fin U.index.card} {c : Fin Z.index.card} (h : g.index a = some c) (ha : IsSingleStep U a) :
    Factorisation.IsInputPart (toInputIdentity (f := g) h) a where
  inputsBelow_eq := Set.Subset.antisymm
    (fun _ ⟨_, _, _, h, h'⟩ => Option.some_injective _ (h.trans h'))
    (Set.singleton_subset_iff.2 ⟨ha.1, a, trivial, rfl, rfl⟩)
  injective _ _ _ := ha.subsingleton.elim _ _
  cluster_map {i i'} _ := (congrArg (fun i => (Z.colour c).cluster _ (g.label a c h i))
    (ha.subsingleton.elim i i')).mp ((Z.colour c).cluster.refl _)

/-- **Retracts vanish** where the whole does. -/
theorem VanishesAt.of_retract {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}
    {M N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (r : Retract (hoObj M) (hoObj N)) {a : P.obj}
    (h : VanishesAt (sheafClass N) a) : VanishesAt (sheafClass M) a := by
  obtain ⟨b, hb, f, h⟩ := h
  refine ⟨b, hb, f, fun K hK => ?_⟩
  obtain ⟨i⟩ := sheafClass_eq_iff.1 hK
  exact (OneLabel.ZeroOver.of_retract (h N rfl) ⟨r.i, r.r, r.retract⟩).of_iso i.symm

section Classes

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))

include hH hA in
/-- **The class at the end of a restriction** to one colour. -/
theorem pullbackClass_of_isUnaryMap {Y Z : FactorisationOperad.{u + 1}} {g : Y ⟶ Z}
    (hg : IsUnaryMap g) {a : Fin Y.index.card} {c : Fin Z.index.card} (h : g.index a = some c)
    (hc : ∀ c', c' = c) {x y : TwistedHo k H X} {θ : x ⟶ y}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian g θ) (hx : (twistedIndex k H X).obj x = Y)
    (hy : (twistedIndex k H X).obj y = Z) :
    pullbackClass (pointTransport hL (toInputIdentity (f := g) h)) (crystalClass hL hx a) =
      pullbackClass (pointTransport hL (toOutputIdentity c g)) (crystalClass hL hy c) := by
  have ho : IsBijectivePart (toOutputIdentity c g) :=
    isBijectivePart_pushHom (σ := ComposableArrows.mk₁ g) fun _ _ hp hq =>
      (hg.existsUnique c).unique hp hq
  refine ((pullbackClass_crystalClass hL hH hA (c := c) (fun c' => (hc c').symm) (n := 1)
    (input := fun _ => a) (Subsingleton.strictMono _) (fun a' => ⟨fun h' => ⟨0,
      (hg.existsUnique c).unique h h'⟩, ?_⟩) ho hθ hx hy).trans (Fin.prod_univ_one _)).symm
  rintro ⟨-, rfl⟩
  exact h

end Classes

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hφ : DetTransfer.{u, u + 1} φ}
  {hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X))}
  {hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X))}
  [InnerFibration (automorphicFamily.proj k H₂ X)]

/-- **Retracts vanish off the lifts** when the whole does. -/
theorem VanishesOff.of_retract [InnerFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H₂ X) (automorphicPoints.toAlgebras k H₂ X))]
    (hH₂ : IsReductive k H₂) {Z : FactorisationOperad.{u + 1}} {c : Fin Z.index.card}
    (hc : (Z.colour c).isHecke = true) {y y' : TwistedHo k H₂ X} (s : Retract y y')
    (hi : (twistedIndex k H₂ X).IsHomLift (𝟙 Z) s.i)
    (hr : (twistedIndex k H₂ X).IsHomLift (𝟙 Z) s.r) (hy : (twistedIndex k H₂ X).obj y = Z)
    (hy' : (twistedIndex k H₂ X).obj y' = Z)
    (h : VanishesOff hφ hL₁ hL₂ (isParallel_colourIdentity Z c hc) (crystalClass hL₂ hy' c)) :
    VanishesOff hφ hL₁ hL₂ (isParallel_colourIdentity Z c hc) (crystalClass hL₂ hy c) := by
  have hF := isFibreModel_fibreHo (p := automorphicFamily.proj k H₂ X) Z
  obtain ⟨x, rfl⟩ := hF.exists_obj_eq y hy
  obtain ⟨x', rfl⟩ := hF.exists_obj_eq y' hy'
  obtain ⟨s₀, -⟩ := exists_retract_of_isFibreModel hF s hi hr
  obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective x
  obtain ⟨v', rfl⟩ := HomotopyCategory.mk_surjective x'
  have hι : (automorphicFamily k H₂ X).ι ≫ sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
    (automorphicPoints.toAlgebras k H₂ X) = automorphicFamily.proj k H₂ X := rfl
  let I : (fibre (automorphicFamily.proj k H₂ X) (nerveEquiv.symm Z) : SSet.{u + 1}) ⟶
      (fibre (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
        (automorphicPoints.toAlgebras k H₂ X)) (nerveEquiv.symm Z) : SSet.{u + 1}) :=
    InfinityCat.fibreMap (automorphicFamily k H₂ X).ι hι (nerveEquiv.symm Z)
  have e := sheafClass_colourCrystal_eq hL₂ hH₂ (M := v.1) (x := I.app _ v) rfl hy c
  have e' := sheafClass_colourCrystal_eq hL₂ hH₂ (M := v'.1) (x := I.app _ v') rfl hy' c
  exact fun a ha ha' => (vanishesAt_firstClass_iff hL₂).2 ((congrArg (VanishesAt · a.1) e).mp
    (VanishesAt.of_retract (s₀.map (mapHo (I ≫ colourCrystal hL₂ hH₂ Z c)))
      ((congrArg (VanishesAt · a.1) e').mpr ((vanishesAt_firstClass_iff hL₂).1 (h a ha ha')))))

variable [ConnectedSpace (PrimeSpectrum H₁)] (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)

include hH₁ hH₂

section Restrictions

variable (hA : IsCoCartesianFibration (automorphicFamily.proj k H₂ X))
  {Y Z : FactorisationOperad.{u + 1}} {a : Fin Y.index.card} (ha : (Y.colour a).isHecke = true)
  {y : TwistedHo k H₂ X} (hy : (twistedIndex k H₂ X).obj y = Y)

include hA

/-- **Classes vanish** at a chain off the lifts when their restriction to one colour does, if the
labels of the chain agree and are disjoint as those of the restriction. -/
theorem vanishesAt_of_isUnaryMap {g : Y ⟶ Z} {c : Fin Z.index.card} (hg : IsUnaryMap g)
    (hac : g.index a = some c) (hc : ∀ c', c' = c) {z : TwistedHo k H₂ X} {θ : y ⟶ z}
    (hθ : (twistedIndex k H₂ X).IsStronglyCocartesian g θ) (hz : (twistedIndex k H₂ X).obj z = Z)
    (h : VanishesOff hφ hL₁ hL₂ (isParallel_colourIdentity Z c
      ((hg.isHecke_eq a c hac).trans ha)) (crystalClass hL₂ hz c))
    {b : (firstChains hL₂ (isParallel_colourIdentity Y a ha)).obj}
    (hb : b ∈ pointsOff (firstChainsMap hφ hL₁ hL₂ (isParallel_colourIdentity Y a ha)))
    (hb' : IsField ((firstChains hL₂ (isParallel_colourIdentity Y a ha)).p.obj b))
    (hl : b.1 ∈ (labelledPoints hL₂ (colourIdentity Y a)).locus (Setoid.ker (g.label a c hac))
      ((Z.colour c).cluster.comap (g.label a c hac))) :
    VanishesAt (firstClass hL₂ (isParallel_colourIdentity Y a ha) (crystalClass hL₂ hy a)) b := by
  let o : ⟨Y, Z, g, c⟩ ⟶ colourIdentity Y a := toInputIdentity (f := g) hac
  have hl' : b.1 ∈ (labelledPoints hL₂ (colourIdentity Y a)).locus (Setoid.ker (labelMap o))
    ((colour ⟨Y, Z, g, c⟩).cluster.comap (labelMap o)) := hl
  have hk := (hg.isHecke_eq a c hac).trans ha
  exact VanishesOff.vanishesAt (isParallel_of_isUnaryMap hg c hk) (isParallel_colourIdentity Y a ha)
    (isParallel_colourIdentity Z c hk) hH₁ hH₂ (o := o) (o' := toOutputIdentity c g)
    (hg.reachesSteps_toInputIdentity hac) (hg.reachesSteps_toOutputIdentity c)
    (pullbackClass_of_isUnaryMap hL₂ hH₂ hA hg hac hc hθ hy hz) h hb hb' hl'

/-- **Classes vanish off the lifts** when their restrictions to all strata do, where some labels
agree and the others are disjoint. -/
theorem vanishesOff_of_strata (h : ∀ (Z : FactorisationOperad.{u + 1}) (g : Y ⟶ Z)
      (c : Fin Z.index.card) (hc : (Z.colour c).isHecke = true), IsUnaryMap g → IsSeparateAt Z c →
        ∃ (z : TwistedHo k H₂ X) (θ : y ⟶ z) (hz : (twistedIndex k H₂ X).obj z = Z),
          (twistedIndex k H₂ X).IsStronglyCocartesian g θ ∧
            VanishesOff hφ hL₁ hL₂ (isParallel_colourIdentity Z c hc) (crystalClass hL₂ hz c)) :
    VanishesOff hφ hL₁ hL₂ (isParallel_colourIdentity Y a ha) (crystalClass hL₂ hy a) := by
  intro b hb hb'
  let x := firstLabels hL₂ (isParallel_colourIdentity Y a ha)
  obtain ⟨b', m, hdis, hdom, -, -⟩ := x.exists_localisation hb'.isDomain
  obtain ⟨z, f, -, hz, -⟩ := ClassicalPrestack.exists_isField b' (AlgHom.id k _)
  refine VanishesAt.of_hom ?_ (m ≫ f)
  -- the labels that agree
  let R : Setoid (Y.colour a).Label := Setoid.ker fun i => x.point i b
  have hR : R ≤ (Y.colour a).cluster := fun {i j} hij => by
    by_contra hc
    exact not_isDisjoint_of_point_eq (x := x) hb'.nontrivial hij
      (isDisjoint_labelledPoints hL₂ hc b.1)
  obtain ⟨Z, g, hg⟩ := exists_restrictsTo Y a (le_refl R) hR
  obtain ⟨c, hac, hc, hgR, hgC⟩ := hg.exists_label
  obtain ⟨w, θ, hw, hθ, hv⟩ := h Z g c ((hg.isHecke_eq a c hac).trans ha) hg.toIsUnaryMap
    ⟨hc, Setoid.ext fun i j => by
      obtain ⟨i, rfl⟩ := hg.surjective a c hac i
      obtain ⟨j, rfl⟩ := hg.surjective a c hac j
      exact (hgC i j).trans (hgR i j).symm⟩
  exact vanishesAt_of_isUnaryMap hH₁ hH₂ hA ha hy hg.toIsUnaryMap hac hc hθ hw hv
    (pointsOff_of_hom (m ≫ f) hb) hz ⟨fun i j hij => (x.map_point i (m ≫ f)).symm.trans
      ((congrArg (_ ≫ ·) ((hgR i j).1 hij)).trans (x.map_point j (m ≫ f))), fun i j hij =>
        (hdis i j fun h => hij ((hgC i j).2 h)).of_hom f⟩

end Restrictions

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
  (automorphicPoints.toAlgebras k H₂ X))]

/-- **Products over different labels vanish off the lifts** when the steps do. -/
theorem vanishesOff_of_isOrderless {U Z : FactorisationOperad.{u + 1}} {g : U ⟶ Z}
    (hU : HasSingleSteps U) (hg : IsOrderless g) {c : Fin Z.index.card}
    (hc : ∀ a, g.index a = some c) (hk : (Z.colour c).isHecke = true) {x y : TwistedHo k H₂ X}
    {θ : x ⟶ y} (hθ : (twistedIndex k H₂ X).IsStronglyCocartesian g θ)
    (hx : (twistedIndex k H₂ X).obj x = U) (hy : (twistedIndex k H₂ X).obj y = Z)
    (h : ∀ (a : Fin U.index.card) (ha : (U.colour a).isHecke = true),
      VanishesOff hφ hL₁ hL₂ (isParallel_colourIdentity U a ha) (crystalClass hL₂ hx a)) :
    VanishesOff hφ hL₁ hL₂ (isParallel_colourIdentity Z c hk) (crystalClass hL₂ hy c) := by
  intro a ha ha'
  let ρ : FactorisationOperation.{u + 1} := ⟨U, Z, g, c⟩
  have hm {i a b} (ha : FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i a)
      (hb : FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i b) : a = b := by
    by_contra hab
    exact (g.before_total c i a b ha hb hab).elim (hg c i a b) (hg c i b a)
  have hρ : IsParallel ρ := ⟨hk, fun a b ⟨i, hi⟩ => hg c i a b hi⟩
  have hσ := isParallel_colourIdentity Z c hk
  let T := firstTransport hL₂ hρ hσ (toOutputIdentity c g)
  have hT : CoversLocus T Set.univ := coversLocus_firstTransport hL₂ hρ hσ
    (fun i => ⟨i, labelMap_toOutputPart ρ i⟩)
      (OneLabel.HoldsSmoothLocally.coversLocus_univ (holdsSmoothLocally_toOutputPart hH₂ hL₂
        (ρ := ρ) hk hm))
  let := ha'.toField
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum ((firstChains hL₂ hσ).p.obj a)) := inferInstance
  obtain ⟨b, m, -, q, -⟩ := hT.exists_smooth a trivial inferInstance p
  have : Nontrivial ((firstChains hL₂ hρ).p.obj b) := T.w_obj b ▸ q.nontrivial
  obtain ⟨z, f, -, hz, -⟩ := ClassicalPrestack.exists_isField b (AlgHom.id k _)
  refine VanishesAt.of_hom ?_ (m ≫ T.map f)
  refine (vanishesAt_firstTransport_iff hρ hσ).1 ?_
  refine (congrArg (VanishesAt · z) (firstClass_join hH₂ (f := g) (c := c) hc
    (joinsApart_toOutputPart (ρ := ρ) hm) hθ hx hy hρ)).mpr ?_
  obtain ⟨i, hi⟩ := exists_firstTransport_mem_pointsOff hφ hL₁ hL₂ hρ hH₁ hH₂
    (σ := fun i => colourIdentity U i.1) (fun i => isParallel_colourIdentity U i.1 i.2.1)
    (f := fun i => toInputIdentity (f := g) (hc i.1))
    (fun i => isInputPart_toInputIdentity (hc i.1) ⟨i.2.1, hU _ i.2.1⟩) hz
    (mem_pointsOff_of_firstTransport hφ hL₁ hL₂ hρ hσ (pointsOff_of_hom (m ≫ T.map f) ha))
  exact VanishesAt.prod (i := i.1) ((vanishesAt_firstTransport_iff hρ _).2
    (h i.1 i.2.1 _ hi ((firstTransport hL₂ hρ _ _).w_obj z ▸ hz)))

/-- **Objects with one label are enough.** -/
theorem vanishesOff_of_generators {𝒳 : Type u₁} [Category.{v₁} 𝒳]
    {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {G : 𝒳 ⥤ TwistedHo k H₂ X}
    (hA : IsCoCartesianFibration (automorphicFamily.proj k H₂ X)) (hG : G ⋙ twistedIndex k H₂ X = P)
    (hP : HasLifts P) (hk : ∀ ⦃Y Z : FactorisationOperad.{u + 1}⦄ (f : Y ⟶ Z) (x : 𝒳),
      KeepsAt P (twistedIndex k H₂ X) G f x) {𝒱 : ObjectProperty 𝒳}
    (hv : ∀ v, 𝒱 v → ∀ h : (twistedIndex k H₂ X).obj (G.obj v) = steps 1,
      VanishesOff hφ hL₁ hL₂ (isParallel_colourIdentity (steps 1) (0 : Fin 1) rfl)
        (crystalClass hL₂ h (0 : Fin 1)))
    (hr : ∀ (Z : FactorisationOperad.{u + 1}), IsSeparate Z → ∀ y, P.obj y = Z →
      ∃ (U : FactorisationOperad.{u + 1}) (u : U ⟶ Z) (z z' : 𝒳) (ψ : z ⟶ z') (s : Retract y z'),
        IsStepCover u ∧ HasStepsIn P 𝒱 U z ∧ P.IsStronglyCocartesian u ψ ∧
          P.IsHomLift (𝟙 Z) s.i ∧ P.IsHomLift (𝟙 Z) s.r)
    {x : 𝒳} {Y : FactorisationOperad.{u + 1}} (hx : (twistedIndex k H₂ X).obj (G.obj x) = Y)
    {a : Fin Y.index.card} (ha : (Y.colour a).isHecke = true) :
    VanishesOff hφ hL₁ hL₂ (isParallel_colourIdentity Y a ha) (crystalClass hL₂ hx a) := by
  subst hG
  refine vanishesOff_of_strata hH₁ hH₂ hA ha hx fun Z g c hc hg hZ => ?_
  obtain ⟨y, θ, hθ⟩ := hP g hx
  have hy := IsHomLift.codomain_eq (G ⋙ twistedIndex k H₂ X) g θ
  refine ⟨G.obj y, G.map θ, hy, hk g x θ hθ, ?_⟩
  -- the image of `y` is a direct summand of a product of steps
  obtain ⟨U, u, z, z', ψ, s, hu, hz, hψ, hi, hr⟩ := hr Z (fun d => hZ.1 d ▸ hZ.2) y hy
  have hzU := IsHomLift.domain_eq (G ⋙ twistedIndex k H₂ X) u ψ
  refine VanishesOff.of_retract hH₂ hc (s.map G) (isHomLift_map_of_comp G _ (𝟙 Z) s.i)
    (isHomLift_map_of_comp G _ (𝟙 Z) s.r) _ (IsHomLift.codomain_eq (G ⋙ twistedIndex k H₂ X) u ψ) ?_
  refine vanishesOff_of_isOrderless hH₁ hH₂ hu.hasSingleSteps hu.isOrderless (fun a => ?_) hc
    (hk u z ψ hψ) hzU _ fun a ha b hb hb' => ?_
  · obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 (hu.index_ne_none a)
    rw [hc', hZ.1 c']
  · have ha' : IsSingleStep U a := ⟨ha, hu.hasSingleSteps a ha⟩
    have := ha'.subsingleton
    obtain ⟨v, χ, hχ⟩ := hP (stepAt a ha') hzU
    have hv' := IsHomLift.codomain_eq (G ⋙ twistedIndex k H₂ X) (stepAt a ha') χ
    have hg' : IsUnaryMap (stepAt a ha') := isUnaryMap_stepsAt _ fun _ => ha'
    have hac : (stepAt a ha').index a = some (0 : Fin 1) := positionAt_eq_some_iff.2 rfl
    have hl : b.1 ∈ (labelledPoints hL₂ (colourIdentity U a)).locus
        (Setoid.ker ((stepAt a ha').label a (0 : Fin 1) hac)) (((steps.{u + 1} 1).colour
          (0 : Fin 1)).cluster.comap ((stepAt a ha').label a (0 : Fin 1) hac)) :=
      ⟨fun i j _ => congrArg (fun i => (labelledPoints hL₂ (colourIdentity U a)).point i b.1)
        (ha'.subsingleton.elim i j), fun _ _ h => absurd trivial h⟩
    exact vanishesAt_of_isUnaryMap hH₁ hH₂ hA ha hzU hg' hac
      (fun _ => Subsingleton.elim (α := Fin 1) _ _) (hk _ z χ hχ) hv' (hv v (hz a ha' χ hχ) hv') hb
        hb' hl

end MainEquivalence

end
