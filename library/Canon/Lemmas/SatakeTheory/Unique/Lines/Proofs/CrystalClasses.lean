import Canon.Lemmas.LanglandsTheory.TuplePullback
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.CurvePoints
import Canon.Lemmas.SatakeTheory.Unique.Lines.TupleImages

/-!
# Classes of half-twisted sheaves over tuples

A half-twisted sheaf over a tuple of colours has a crystal at each colour.  The class of the crystal
of the image of a tuple under an operation is a product of classes, when the points over the
operation are those at its output.

## Main definitions and results

* `SatakeTheory.LocalHecke.crystalClass`: the class of the crystal at a colour.
* `SatakeTheory.LocalHecke.pullbackClass_crystalClass`: strongly cocartesian arrows.
* `SatakeTheory.LocalHecke.exists_imageClass`: images of tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (labelMap Label)

noncomputable section

namespace SatakeTheory.LocalHecke

/-- The position of a colour alone. -/
abbrev alone (c : FactorisationColour.{u + 1}) :
    Fin (FactorisationOperad.toFinPtd.obj (FactorisationOperad.single c)).card :=
  (0 : Fin 1)

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
  {c : Fin (FactorisationOperad.toFinPtd.obj Z).card}

/-- The maps of points at an output, by transport. -/
def transportMaps {n : ℕ} {input : Fin n → Fin (FactorisationOperad.toFinPtd.obj Y).card}
    (hi : StrictMono input)
    (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c ↔
      a ∈ Set.range input) : OutputMaps (leftFibrations_localPoints hL) f c where
  card := n
  input := input
  strictMono := hi
  mem_range := h
  toInput i := pointTransport hL (toInputPosition ((h (input i)).2 ⟨i, rfl⟩))
  isOperationMap_toInput _ := isOperationMap_pointTransport hL _
  toOutput := pointTransport hL (toOutputPosition f c)
  isOperationMap_toOutput := isOperationMap_pointTransport hL _

variable (k H X) in
/-- The homotopy category of half-twisted sheaves. -/
abbrev TwistedHo : Type (u + 1) :=
  ((truncation 2).obj (automorphicFamily k H X : SSet.{u + 1})).HomotopyCategory

variable (k H X) in
/-- The tuples of colours under half-twisted sheaves. -/
abbrev twistedIndex : TwistedHo k H X ⥤ FactorisationOperad.{u + 1} :=
  indexFunctor (automorphicFamily.proj k H X)

variable [InnerFibration (automorphicFamily.proj k H X)] {x y : TwistedHo k H X}

/-- The class of the crystal at a colour of a half-twisted sheaf over a tuple. -/
def crystalClass (hy : (twistedIndex k H X).obj y = Z)
    (c : Fin (FactorisationOperad.toFinPtd.obj Z).card) :
    SheafClasses (positionPrestack (leftFibrations_localPoints hL) (ComposableArrows.mk₀ Z) c) :=
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  objectClass (P := halfTwistedObjects k H X) (leftFibrations_localPoints hL)
    isClosedUnderEquivalences_isHalfTwisted hy c

/-- Objects over one position whose crystals have one class are isomorphic. -/
theorem exists_iso_of_crystalClass_eq (hc : ∀ c', c = c')
    (hx : (twistedIndex k H X).obj x = Z)
    (hy : (twistedIndex k H X).obj y = Z)
    (h : crystalClass hL hx c = crystalClass hL hy c) :
    ∃ e : x ≅ y, (twistedIndex k H X).IsHomLift (𝟙 Z) e.hom := by
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  exact exists_iso_of_objectClass_eq (P := halfTwistedObjects k H X)
    (leftFibrations_localPoints hL) isClosedUnderEquivalences_isHalfTwisted hc hx hy h

/-- **Every class over a base colour** is that of an object. -/
theorem exists_crystalClass_eq {κ : FactorisationColour.{u + 1}} (hκ : κ.isHecke = false)
    (s : SheafClasses (positionPrestack (leftFibrations_localPoints hL)
      (ComposableArrows.mk₀ (FactorisationOperad.single κ)) (alone κ))) :
    ∃ (y : TwistedHo k H X) (hy : (twistedIndex k H X).obj y = FactorisationOperad.single κ),
      crystalClass hL hy (alone κ) = s := by
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  exact exists_objectClass_eq (P := halfTwistedObjects k H X) (Z := FactorisationOperad.single κ)
    (leftFibrations_localPoints hL) isClosedUnderEquivalences_isHalfTwisted
    (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (fun v => isHalfTwisted_of_forall_base _ fun _ => hκ) s

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
  {c : Fin (FactorisationOperad.toFinPtd.obj Z).card}
  {x y : TwistedHo k H X}

include hH hA in
/-- **Strongly cocartesian arrows multiply classes**, when the points over the operation are those
at the output. -/
theorem pullbackClass_crystalClass (hc : ∀ c', c = c') {n : ℕ}
    {input : Fin n → Fin (FactorisationOperad.toFinPtd.obj Y).card} (hi : StrictMono input)
    (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c ↔
      a ∈ Set.range input) (ho : IsBijectivePart (toOutputPosition f c)) {θ : x ⟶ y}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ)
    (hx : (twistedIndex k H X).obj x = Y)
    (hy : (twistedIndex k H X).obj y = Z) :
    pullbackClass (pointTransport hL (toOutputPosition f c)) (crystalClass hL hy c) =
      ∏ i, pullbackClass (pointTransport hL (toInputPosition ((h (input i)).2 ⟨i, rfl⟩)))
        (crystalClass hL hx (input i)) := by
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  exact pullbackClass_objectClass (P := halfTwistedObjects k H X) (leftFibrations_localPoints hL)
    isClosedUnderEquivalences_isHalfTwisted hA
    (fun e he hx => isHalfTwisted_end_of_isUniversalLocalEdge hL e he hx)
    (fun c' => transportMaps hL hi (hc c' ▸ h))
    (fun c' => hc c' ▸ isPointwiseEquivalence_pointTransport hL hH ho) hθ hx hy c

/-- The map from the part over a member of a tuple to the member. -/
abbrev toMember (S : FactorisationOperad.{u + 1})
    (r : Fin (FactorisationOperad.toFinPtd.obj S).card) :
    operationAtOutput (SatakeTheory.positionMap S r) (alone (S.colour r)) ⟶
      Sections.positionOperation (ComposableArrows.mk₀ S) r :=
  toInputPosition ((positionMap_eq_some_iff S r r).2 rfl)

/-- The map from the part over a member of a tuple to the member alone. -/
abbrev toAlone (S : FactorisationOperad.{u + 1})
    (r : Fin (FactorisationOperad.toFinPtd.obj S).card) :
    operationAtOutput (SatakeTheory.positionMap S r) (alone (S.colour r)) ⟶
      Sections.positionOperation (ComposableArrows.mk₀ (FactorisationOperad.single (S.colour r)))
        (alone (S.colour r)) :=
  toOutputPosition (SatakeTheory.positionMap S r) (alone (S.colour r))

include hH hA in
/-- **The class at a member of a tuple** is that of the member alone. -/
theorem exists_memberClass (S : FactorisationOperad.{u + 1})
    (r : Fin (FactorisationOperad.toFinPtd.obj S).card) :
    ∃ T : SheafClasses (positionPrestack (leftFibrations_localPoints hL)
          (ComposableArrows.mk₀ (FactorisationOperad.single (S.colour r))) (alone (S.colour r))) →
        SheafClasses (positionPrestack (leftFibrations_localPoints hL)
          (ComposableArrows.mk₀ S) r),
      (∀ {x y : TwistedHo k H X} {θ : x ⟶ y},
        (twistedIndex k H X).IsStronglyCocartesian (SatakeTheory.positionMap S r) θ →
        ∀ (hx : (twistedIndex k H X).obj x = S)
          (hy : (twistedIndex k H X).obj y = FactorisationOperad.single (S.colour r)),
            crystalClass hL hx r = T (crystalClass hL hy (alone (S.colour r)))) ∧
      ∀ i j s, labelMap (toMember S r) i = labelMap (toAlone S r) j →
        T (pullbackClass (toCurve hL j) s) = pullbackClass (toCurve hL i) s := by
  have hI : IsBijectivePart (toMember S r) := isBijectivePart_toInputIdentity S r _
  have hO : IsBijectivePart (toAlone S r) :=
    isBijectivePart_pushHom (σ := ComposableArrows.mk₁ (SatakeTheory.positionMap S r))
      fun p q hp hq => ((positionMap_eq_some_iff S r p).1 hp).trans
        ((positionMap_eq_some_iff S r q).1 hq).symm
  let e := Equiv.ofBijective _ (bijective_pullbackClass
    (isPointwiseEquivalence_pointTransport hL hH hI))
  refine ⟨fun s => e.symm (pullbackClass (pointTransport hL (toAlone S r)) s),
    fun {x y θ} hθ hx hy => e.eq_symm_apply.2 ?_, fun i j s h => e.symm_apply_eq.2 ?_⟩
  · refine ((pullbackClass_crystalClass hL hH hA (c := alone (S.colour r))
      (fun _ => Subsingleton.elim (α := Fin 1) _ _) (n := 1) (input := fun _ => r)
      (Subsingleton.strictMono _) (fun a => ?_) hO hθ hx hy).trans (Fin.prod_univ_one _)).symm
    exact (positionMap_eq_some_iff S r a).trans ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  · refine (pullbackClass_pullbackClass _ _ s).trans (Eq.trans ?_
      (pullbackClass_pullbackClass _ _ s).symm)
    rw [pointTransport_toCurve, pointTransport_toCurve, h]

include hH hA in
/-- **The class of the image of a tuple** under an operation with all inputs, when the points over
the operation are those at its output. -/
theorem exists_imageClass {S : FactorisationOperad.{u + 1}} {κ : FactorisationColour.{u + 1}}
    {f : S ⟶ FactorisationOperad.single κ}
    (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some (alone κ))
    (ho : IsBijectivePart (toOutputPosition f (alone κ)))
    (hl : ∀ i i' : Label (operationAtOutput f (alone κ)), i = i') :
    ∃ T : ∀ a, SheafClasses (positionPrestack (leftFibrations_localPoints hL)
          (ComposableArrows.mk₀ (FactorisationOperad.single (S.colour a))) (alone (S.colour a))) →
        SheafClasses (outputPrestack (leftFibrations_localPoints hL) f (alone κ)),
      (∀ (A : Fin S.index.card → TwistedHo k H X) (y : TwistedHo k H X),
        IsImage (twistedIndex k H X) f A y →
        ∀ (hB : ∀ a, (twistedIndex k H X).obj (A a) = FactorisationOperad.single (S.colour a))
          (hy : (twistedIndex k H X).obj y = FactorisationOperad.single κ),
          pullbackClass (pointTransport hL (toOutputPosition f (alone κ)))
              (crystalClass hL hy (alone κ)) =
            ∏ a, T a (crystalClass hL (hB a) (alone (S.colour a)))) ∧
      ∀ a i j s, T a (pullbackClass (toCurve hL j) s) =
        pullbackClass (pointTransport hL (toOutputPosition f (alone κ)))
          (pullbackClass (toCurve hL i) s) := by
  choose T hT hT' using exists_memberClass hL hH hA S
  have hI : ∀ a, a ∈ Set.range (id : Fin (FactorisationOperad.toFinPtd.obj S).card → _) :=
    fun a => ⟨a, rfl⟩
  refine ⟨fun a s => pullbackClass (pointTransport hL (toInputPosition (h a))) (T a s),
    fun A y hA' hB hy => ?_, fun a i j s => ?_⟩
  · obtain ⟨x, π, φ, hπ, hφ⟩ := hA'
    refine (pullbackClass_crystalClass hL hH hA (fun _ => Subsingleton.elim (α := Fin 1) _ _)
      strictMono_id (fun a => iff_of_true (h a) (hI a)) ho hφ
      (IsHomLift.domain_eq _ f φ) hy).trans (Finset.prod_congr rfl fun a _ => ?_)
    exact congrArg _ (hT a (hπ a) _ (hB a))
  · obtain ⟨i', hi'⟩ := (isBijectivePart_toInputIdentity S a
      ((positionMap_eq_some_iff S a a).2 rfl)).bijective_labelMap.2 (labelMap (toAlone S a) j)
    refine (congrArg _ (hT' a i' j s hi')).trans ((pullbackClass_pullbackClass _ _ s).trans
      (Eq.trans ?_ (pullbackClass_pullbackClass _ _ s).symm))
    exact congrArg (fun m => pullbackClass m s) ((pointTransport_toCurve hL
      (toInputPosition (h a)) i').trans ((congrArg (toCurve hL) (hl _ _)).trans
        (pointTransport_toCurve hL (toOutputPosition f (alone κ)) i).symm))

end SatakeTheory.LocalHecke

end
