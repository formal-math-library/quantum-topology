import Canon.Lemmas.ComplementaryLemmas.EtalePush.Comp
import Canon.Lemmas.RefinedNotions.StratifiedComplexes.Triangulated

/-!
# Refinements of stratifications with local systems

A pair `(T', L')` refines `(T, L)` if every stratum of `T'` lies in a stratum of `T`, where the
sheaves of `L` have constituents in `L'`. Then every `(T, L)`-constructible sheaf is
`(T', L')`-constructible, so `D_{T,L}` lies in `D_{T',L'}`.

## Main definition

* `RefinedNotions.StratifiedComplexes.Refines`

## Main results

* `RefinedNotions.StratifiedComplexes.Refines.isConstructible`
* `RefinedNotions.StratifiedComplexes.Refines.stratifiedConstructibleComplexes_le`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace RefinedNotions.StratifiedComplexes

variable (R : Type u) [CommRing R]

/-- Inverse images compose. -/
def pullComp {W Z X : Scheme.{u}} (q : W ⟶ Z) (i : Z ⟶ X) : pull R i ⋙ pull R q ≅ pull R (q ≫ i) :=
  Adjunction.leftAdjointUniq (((pullPushAdj R i).comp (pullPushAdj R q)).ofNatIsoRight
    (Functor.sheafPushforwardContinuousComp' (ComplementaryLemmas.etaleBaseChangeComp q i _ rfl)
      (ModuleCat.{u} R) _ _ _)) (pullPushAdj R (q ≫ i))

variable {R} {X S : Scheme.{u}} {s : X ⟶ S}

/-- The pair `(T', L')` refines `(T, L)`: every stratum of `T'` lies in a stratum of `T`, where the
sheaves that `L` names have constituents in `L'`. -/
def Refines (T' T : EtaleConstructibilityDatum R s) : Prop :=
  ∀ t', ∃ (t : T.ι) (q : T'.stratum t' ⟶ T.stratum t), q ≫ T.incl t = T'.incl t' ∧
    ∀ l, ObjectProperty.IsIteratedExtension (fun G => ∃ l', Nonempty (G ≅ T'.sheaf t' l'))
      ((pull R q).obj (T.sheaf t l))

/-- An exact functor takes iterated extensions to iterated extensions. -/
theorem isIteratedExtension_map {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {P : ObjectProperty C} {Q : ObjectProperty D} (h : ∀ A, P A → Q.IsIteratedExtension (F.obj A))
    {A : C} (hA : P.IsIteratedExtension A) : Q.IsIteratedExtension (F.obj A) := by
  induction hA with
  | zero hA => exact .zero (F.map_isZero hA)
  | extension S hS _ h₃ ih =>
    exact isIteratedExtension_of_shortExact (h _ h₃) (hS.map_of_exact F) ih (Iso.refl _)

/-- Sheaves that are constructible for a pair are constructible for every refinement. -/
theorem Refines.isConstructible [IsNoetherianRing R] {T' T : EtaleConstructibilityDatum R s}
    (h : Refines T' T) {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}
    (hF : T.IsConstructible F) : T'.IsConstructible F := (isConstructible_iff R).2 fun t' => by
  obtain ⟨t, q, hq, hL⟩ := h t'
  have e : (pull R q).obj ((pull R (T.incl t)).obj F) ≅ (pull R (T'.incl t')).obj F :=
    (pullComp R q (T.incl t)).app F ≪≫ eqToIso (by rw [hq])
  have hT := isIteratedExtension_of_iso e (isIteratedExtension_map (pull R q)
    (fun A ⟨l, ⟨a⟩⟩ => isIteratedExtension_of_iso ((pull R q).mapIso a.symm) (hL l))
      ((isConstructible_iff R).1 hF t).2)
  exact ⟨isLocallyConstantFinite_of_isIteratedExtension hT, hT⟩

/-- A refinement has more complexes. -/
theorem Refines.stratifiedConstructibleComplexes_le [IsNoetherianRing R]
    [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))]
    {T' T : EtaleConstructibilityDatum R s} (h : Refines T' T) :
    stratifiedConstructibleComplexes T.toEtaleConstructibilityPair ≤
      stratifiedConstructibleComplexes T'.toEtaleConstructibilityPair :=
  fun _ hK => ⟨hK.1, fun i => h.isConstructible (hK.2 i)⟩

end RefinedNotions.StratifiedComplexes
