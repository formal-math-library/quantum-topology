import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CrystalSquares
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.CarriedJoins
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison

/-!
# Joins of two colours near a chain that carries them

Two half-twisted sheaves for one label each are joined at different labels.  The product of their
crystals has an arrow to the crystal of the join, on the chains over the join, which is natural.
Near a chain that carries the join it is an isomorphism.

## Main results

* `SatakeTheory.MainEquivalence.isIso_colourPullback_map_of_carries`: universal arrows near a chain.
* `SatakeTheory.MainEquivalence.exists_joinArrows`: the arrows of a join.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  InfinityCat LanglandsSpectral SatakeTheory.LocalHecke Simplicial FactorisationOperad
  LanglandsTheory.Hecke MonoidalCategory
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj)
open LanglandsTheory.RanTuples (wholeObj)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H}

/-- Along equivalences of both categories a universal arrow is isomorphic to the image of one. -/
theorem exists_universal_arrow_iso {C D C' D' : Type*} [Category* C] [Category* D] [Category* C']
    [Category* D'] {G : D ⥤ C} {G' : D' ⥤ C'} {F : C ⥤ C'} {U : D ⥤ D'} [F.IsEquivalence]
    [U.IsEquivalence] (e : G ⋙ F ≅ U ⋙ G') {M : C} {N : D} {P : C'} (i : F.obj M ≅ P)
    {η : P ⟶ G'.obj (U.obj N)} (hη : G'.IsUniversalArrowTo η) :
    ∃ θ : M ⟶ G.obj N, G.IsUniversalArrowTo θ ∧ Nonempty (Arrow.mk (F.map θ) ≅ Arrow.mk η) := by
  obtain ⟨θ, hθ⟩ := F.map_surjective (i.hom ≫ η ≫ e.inv.app N)
  have h : F.map θ ≫ e.hom.app N = i.hom ≫ η := by simp [hθ]
  exact ⟨θ, (Functor.IsUniversalArrowTo.map_equivalence_iff e θ).1
    (h ▸ (Functor.IsUniversalArrowTo.precomp_iff i.hom η).2 hη),
    ⟨Arrow.isoMk i (e.app N) h.symm⟩⟩

include hH in
/-- **Universal arrows near a chain that carries the crystal**, in the monoidal categories of
crystals. -/
theorem isIso_colourPullback_map_of_carries {ρ : FactorisationOperation.{u + 1}}
    {w : (localFibre hL ρ).obj} (hw : Algebra.FiniteType k w.1.chain.algebra)
    (hw' : _root_.IsReduced w.1.chain.algebra) {M : HoCrystals (localFibre hL ρ)}
    (hM : negatedAtInputs hL ρ M) {N : HoCrystals (localFibre hL (outputPart ρ))}
    (hN : negatedAtInputs hL (outputPart ρ) N) {P : sheafColours (localFibre hL ρ).deRham}
    (i : (toSheafColours _).obj M ≅ P) {Q : sheafColours (localFibre hL (outputPart ρ)).deRham}
    (hQ : Q = (toSheafColours _).obj N) {η : P ⟶ (chainPullback hL (toOutputPart ρ)).obj Q}
    (hη : (chainPullback hL (toOutputPart ρ)).IsUniversalArrowTo η)
    (hs : ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] {y : (localFibre hL ρ).obj},
      (y.1.chain.algebra ≅ CommAlgCat.of k K) →
        ¬ _root_.MainEquivalence.VanishesAt (toSkeleton P) y →
        ∀ t : (chainMaps hL ((localTransport hL (toOutputPart ρ)).obj w)).obj
          ((localTransport hL (toOutputPart ρ)).obj y),
          t ∈ Set.range ((chainImage hL (toOutputPart ρ) w).app y)) :
    IsIso ((colourPullback (deRhamMap (elementsProj _ (chainMaps hL w)))).map η) := by
  subst hQ
  have hE (Y : Prestack k) : (toSheafColours Y).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor Y)
  let e {Y Z : Prestack k} (φ : Y ⟶ Z) :
      Prestack.sheafPullback φ ⋙ toSheafColours Y ≅ toSheafColours Z ⋙ colourPullback φ :=
    (Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)).symm
  obtain ⟨θ, hθ, ⟨j⟩⟩ := exists_universal_arrow_iso
    (e (deRhamMap (localTransport hL (toOutputPart ρ)))) i hη
  let φ := deRhamMap (elementsProj (localFibre hL ρ) (chainMaps hL w))
  have h : IsIso ((Prestack.sheafPullback φ).map θ) :=
    _root_.MainEquivalence.isIso_map_elementsProj_chainMaps hL hH hw hw' hM hN hθ
      fun e hy => hs e fun h => hy ((congrArg (_root_.MainEquivalence.VanishesAt · _)
        (toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩)).mpr h)
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    ((colourPullback φ).mapArrow.mapIso j)).1 ((NatIso.isIso_map_iff (e φ) θ).1
      (Functor.map_isIso (toSheafColours _) ((Prestack.sheafPullback φ).map θ)))

variable [InnerFibration (automorphicFamily.proj k H X)]

variable (hL hH) in
/-- The crystals of a half-twisted sheaf over a tuple of colours are those of a vertex. -/
theorem exists_colourCrystals_obj {Y : FactorisationOperad.{u + 1}}
    (x : (twistedIndex k H X).Fiber Y) :
    ∃ x₀ : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌,
      IsHalfTwisted x₀.1 ∧ ∀ a, (colourCrystals hL hH Y a).obj x =
        (toSheafColours _).obj (hoObj ((colourCrystal hL hH Y a).app _ x₀)) := by
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have := isEquivalence_fibreToFiber (automorphicFamily.proj k H X) (nerveEquiv.symm Y)
  let y := ((fibreToFiber (automorphicFamily.proj k H X) (nerveEquiv.symm Y)).inv.obj x).as.as
  exact ⟨(fibreMap (p := automorphicFamily.proj k H X)
    (q := sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (automorphicFamily k H X).ι rfl
        (nerveEquiv.symm Y)).app _ y,
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.1.2, fun a => rfl⟩

omit [IsAlgClosed k] in
/-- Products of crystals vanish where one of them does. -/
theorem vanishesAt_toSkeleton_tensor {P : ClassicalPrestack k} {A B : sheafColours P.deRham}
    {y : P.obj} (h : _root_.MainEquivalence.VanishesAt (toSkeleton A) y ∨
      _root_.MainEquivalence.VanishesAt (toSkeleton B) y) :
    _root_.MainEquivalence.VanishesAt (toSkeleton (A ⊗ B)) y := by
  let s : Fin 2 → Prestack.SheafClasses P.deRham := ![toSkeleton A, toSkeleton B]
  have e : ∏ j, s j = toSkeleton (A ⊗ B) :=
    (Fin.prod_univ_two s).trans (Skeleton.toSkeleton_tensorObj A B).symm
  exact e ▸ h.elim (fun h => .prod (s := s) (i := (0 : Fin 2)) h)
    fun h => .prod (s := s) (i := (1 : Fin 2)) h

section Pair

variable {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {c : Fin Z.index.card}
  {a b : Fin Y.index.card} (ha : InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c)
  (hb : InfinityCat.positionMap FactorisationOperad.toFinPtd f b = some c) (hab : a ≠ b)
  (h : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some c → i = a ∨ i = b)

include hab h in
/-- The product of the crystals at the two inputs is negated at the steps. -/
theorem negatedAtInputs_of_iso_tensor {x : (twistedIndex k H X).Fiber Y}
    {M : HoCrystals (localFibre hL ⟨Y, Z, f, c⟩)}
    (i : (toSheafColours _).obj M ≅
      (colourCrystals hL hH Y a ⋙ chainPullback hL (toInputIdentity ha)).obj x ⊗
        (colourCrystals hL hH Y b ⋙ chainPullback hL (toInputIdentity hb)).obj x) :
    negatedAtInputs hL ⟨Y, Z, f, c⟩ M := by
  obtain ⟨x₀, hx₀, ex⟩ := exists_colourCrystals_obj hL hH x
  have hr (j) : InfinityCat.positionMap FactorisationOperad.toFinPtd f j = some c ↔
      j ∈ Set.range ![a, b] :=
    ⟨fun hj => (h j hj).elim (fun e => ⟨0, e.symm⟩) fun e => ⟨1, e.symm⟩,
      by rintro ⟨l, rfl⟩; exact (Fin.forall_fin_two (p := fun l => InfinityCat.positionMap
        FactorisationOperad.toFinPtd f (![a, b] l) = some c)).2 ⟨ha, hb⟩ l⟩
  let φ := deRhamMap (localTransport hL (toInputIdentity ha))
  let ψ := deRhamMap (localTransport hL (toInputIdentity hb))
  have e := isTensorOf_pullback_hoObj φ ψ (T := M.as.as)
    (i ≪≫ eqToIso (congrArg₂ (fun A B => (externalSheaf φ ψ).obj (A, B)) (ex a) (ex b)))
  refine negatedAtInputs_of_isTensorOf hL hH hr ?_ hx₀ (K := M.as.as)
    ((congrArg (IsTensorOf _ · _) (funext fun j => ?_)).mp e)
  · intro i j hij
    fin_cases i <;> fin_cases j
    exacts [rfl, (hab hij).elim, (hab hij.symm).elim, rfl]
  · fin_cases j <;> rfl

include hab h in
/-- **The arrow to a join of two colours** is an isomorphism near a chain that carries the join. -/
theorem isIso_colourPullback_joinArrow {x : (twistedIndex k H X).Fiber Y}
    {z : (twistedIndex k H X).Fiber Z}
    {η : (colourCrystals hL hH Y a ⋙ chainPullback hL (toInputIdentity ha)).obj x ⊗
        (colourCrystals hL hH Y b ⋙ chainPullback hL (toInputIdentity hb)).obj x ⟶
      (colourCrystals hL hH Z c ⋙ chainPullback hL (toOutputIdentity c f)).obj z}
    (hη : (chainPullback hL (toOutputIdentity c f)).IsUniversalArrowTo η)
    {w : (localFibre hL ⟨Y, Z, f, c⟩).obj} (hw : Algebra.FiniteType k w.1.chain.algebra)
    (hw' : _root_.IsReduced w.1.chain.algebra)
    (hs : ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
      {y : (localFibre hL ⟨Y, Z, f, c⟩).obj}, (y.1.chain.algebra ≅ CommAlgCat.of k K) →
        ¬ _root_.MainEquivalence.VanishesAt (toSkeleton ((colourCrystals hL hH Y a ⋙
          chainPullback hL (toInputIdentity ha)).obj x)) y →
        ¬ _root_.MainEquivalence.VanishesAt (toSkeleton ((colourCrystals hL hH Y b ⋙
          chainPullback hL (toInputIdentity hb)).obj x)) y →
        ∀ t : (chainMaps hL ((localTransport hL (toOutputIdentity c f)).obj w)).obj
          ((localTransport hL (toOutputIdentity c f)).obj y),
          t ∈ Set.range ((chainImage hL (toOutputIdentity c f) w).app y)) :
    IsIso ((colourPullback (deRhamMap (elementsProj _ (chainMaps hL w)))).map η) := by
  obtain ⟨z₀, hz₀, ez⟩ := exists_colourCrystals_obj hL hH z
  have hE : (toSheafColours (localFibre hL ⟨Y, Z, f, c⟩).deRham).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor _)
  let i := (toSheafColours (localFibre hL ⟨Y, Z, f, c⟩).deRham).objObjPreimageIso
    ((colourCrystals hL hH Y a ⋙ chainPullback hL (toInputIdentity ha)).obj x ⊗
      (colourCrystals hL hH Y b ⋙ chainPullback hL (toInputIdentity hb)).obj x)
  exact isIso_colourPullback_map_of_carries (hH := hH) hw hw'
    (negatedAtInputs_of_iso_tensor ha hb hab h i) (negatedAtInputs_colourCrystal hL hH hz₀ c) i
    (ez c) hη fun e hy => hs e (fun hv => hy (vanishesAt_toSkeleton_tensor (.inl hv)))
      fun hv => hy (vanishesAt_toSkeleton_tensor (.inr hv))

end Pair

variable (hH) in
/-- **The arrows to a join** are natural, and isomorphisms near the chains that carry it. -/
theorem exists_joinArrows (o : Equiv.Perm (Fin 2))
    {x x' : (twistedIndex k H X).Fiber (pairColours.{u + 1} 0 0)}
    {z z' : (twistedIndex k H X).Fiber (wholeObj.{u} 1)} {θ : x.1 ⟶ z.1} {θ' : x'.1 ⟶ z'.1}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian (joinPair areJointlySurjective_pair o) θ)
    (hθ' : (twistedIndex k H X).IsStronglyCocartesian (joinPair areJointlySurjective_pair o) θ')
    {u : x ⟶ x'} {v : z ⟶ z'} (e : u.1 ≫ θ' = θ ≫ v.1) :
    ∃ (η : (joinMember hL hH o 0).obj x ⊗ (joinMember hL hH o 1).obj x ⟶ (joinValue hL hH o).obj z)
      (η' : (joinMember hL hH o 0).obj x' ⊗ (joinMember hL hH o 1).obj x' ⟶
        (joinValue hL hH o).obj z'),
      ((joinMember hL hH o 0).map u ⊗ₘ (joinMember hL hH o 1).map u) ≫ η' =
        η ≫ (joinValue hL hH o).map v ∧
      ∀ {w : (localFibre hL (labelledJoin.{u + 1} o)).obj},
        Algebra.FiniteType k w.1.chain.algebra → _root_.IsReduced w.1.chain.algebra →
          (CarriesJoin hL hH o x w → IsIso ((colourPullback (ClassicalPrestack.deRhamMap
            (elementsProj _ (chainMaps hL w)))).map η)) ∧
          (CarriesJoin hL hH o x' w → IsIso ((colourPullback (ClassicalPrestack.deRhamMap
            (elementsProj _ (chainMaps hL w)))).map η')) := by
  have h (i : Fin (FactorisationOperad.toFinPtd.obj (pairColours.{u + 1} 0 0)).card)
      (_ : InfinityCat.positionMap FactorisationOperad.toFinPtd
        (joinPair.{u + 1} areJointlySurjective_pair o) i = some (0 : Fin 1)) :
      i = (0 : Fin 2) ∨ i = (1 : Fin 2) :=
    (Fin.forall_fin_two (p := fun i => i = 0 ∨ i = 1)).2 ⟨.inl rfl, .inr rfl⟩ i
  obtain ⟨η, η', hη, hη', hs⟩ := exists_joinSquare hL hH hθ hθ' e (c := (0 : Fin 1))
    (a := (0 : Fin 2)) (b := (1 : Fin 2)) rfl rfl (by decide) h
  exact ⟨η, η', hs, fun hw hw' =>
    ⟨fun hc => isIso_colourPullback_joinArrow rfl rfl (by decide) h hη hw hw' fun e h₀ h₁ =>
      hc e (Fin.forall_fin_two.2 ⟨h₀, h₁⟩),
    fun hc => isIso_colourPullback_joinArrow rfl rfl (by decide) h hη' hw hw' fun e h₀ h₁ =>
      hc e (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)⟩⟩

end SatakeTheory.MainEquivalence
