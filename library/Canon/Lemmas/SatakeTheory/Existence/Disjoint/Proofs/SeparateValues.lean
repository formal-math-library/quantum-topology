import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.ChartDimension
import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.SeparateProducts
import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.TensorBounds
import Canon.Lemmas.SatakeTheory.Existence.Duals.AttachedColimits
import Canon.Lemmas.SatakeTheory.Existence.Duals.SummedJoins
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TrivialCoaisle
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.SeparatedValues

/-!
# Joins of values over separate labels at the trivial chains

At the trivial chains the join of values over separate labels is an external product of the values.
So if the values have no homology in positive degrees there, at the points over fields, then neither
have their joins over separate labels, and these satisfy the bound at charts.

## Main definitions and results

* `SatakeTheory.triviallyCoconnective`: sheaves without homology in positive degrees there.
* `SatakeTheory.triviallyCoconnective_transport`: external products.
* `SatakeTheory.valueJoins_le_trivialCoaisle_of_values`: joins of values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke Simplicial
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap dmodPullback)
open DerivedGeometry.Prestack (valueTuple)
open LanglandsTheory.CrystalPoint (dgPoint mapPoints valueTuple_pullback_deRhamMap)
open SatakeTheory.LocalHecke
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

/-- **Values of pullbacks around a square** of maps of prestacks that commutes up to a
transformation agree. -/
theorem forall_homologyVanishes_iff_of_square {k : Type u} [Field k] [CharZero k]
    {E P P' Q : ClassicalPrestack k} {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {Ψ : P.toBasedCategory ⥤ᵇ Q.toBasedCategory} {Φ' : E.toBasedCategory ⥤ᵇ P'.toBasedCategory}
    {Ψ' : P'.toBasedCategory ⥤ᵇ Q.toBasedCategory} (α : Φ.comp Ψ ⟶ Φ'.comp Ψ')
    (F : (Prestack.QCoh Q.deRham : SSet.{u + 1}) _⦋0⦌) (w : CrystalPoint E) (n : ℤ) :
    (∀ i, ((valueTuple P.deRham ((dmodPullback Ψ).app _ F) (dgPoint ((mapPoints Φ).obj w))).obj
        i).toDGModule.HomologyVanishes n) ↔
      ∀ i, ((valueTuple P'.deRham ((dmodPullback Ψ').app _ F) (dgPoint ((mapPoints Φ').obj w))).obj
        i).toDGModule.HomologyVanishes n := by
  have := (Prestack.isStableCategory_qcoh Q.deRham).quasicategory
  have := (Prestack.isStableCategory_qcoh E.deRham).quasicategory
  obtain ⟨e⟩ := (areNaturallyEquivalent_underlyingPullback_deRhamMap α).nonempty_iso_hoFunctor
  have h := forall_homologyVanishes_iff_of_hoObj_iso (e.app (hoObj F)) (dgPoint w) n
  let V (t : SemifreeTuple k) : Prop := ∀ i, (t.obj i).toDGModule.HomologyVanishes n
  have e₁ := congrArg V ((valueTuple_pullback_deRhamMap (Φ.comp Ψ) F w).trans
    (valueTuple_pullback_deRhamMap Ψ F ((mapPoints Φ).obj w)).symm)
  have e₂ := congrArg V ((valueTuple_pullback_deRhamMap (Φ'.comp Ψ') F w).trans
    (valueTuple_pullback_deRhamMap Ψ' F ((mapPoints Φ').obj w)).symm)
  exact (iff_of_eq e₁).symm.trans (h.trans (iff_of_eq e₂))

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- The sheaves whose crystal at the trivial chains over a colour has no homology in positive
degrees at the points over fields. -/
def triviallyCoconnective (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card) :
    ObjectProperty (StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)) :=
  fun A => ∀ w : CrystalPoint (ofFunctor (colourTuples X (Y.colour r))), IsField w.alg →
    ∀ n : ℤ, 0 < n → ∀ i, ((valueTuple _ ((trivialCrystalHo hL hH Y r).obj A).as.as
      (dgPoint w)).obj i).toDGModule.HomologyVanishes n

variable {hL hH} {Y Z : FactorisationOperad.{u + 1}}
  {A B : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) Y)}

theorem triviallyCoconnective.of_iso {r : Fin Y.index.card} (hA : triviallyCoconnective hL hH Y r A)
    (i : A ≅ B) : triviallyCoconnective hL hH Y r B := fun w hw n hn =>
  (forall_homologyVanishes_iff_of_hoObj_iso ((trivialCrystalHo hL hH Y r).mapIso i)
    (dgPoint w) n).1 (hA w hw n hn)

/-- Sheaves without positive values at the trivial chains have the bound at charts. -/
theorem trivialCoaisle_of_triviallyCoconnective (hA : ∀ r, triviallyCoconnective hL hH Y r A) :
    trivialCoaisle hL hH Y A := fun r => hasChartBound_of_fieldPoints (hA r)

omit [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))] in
/-- The values of a transported crystal at trivial chains are those of the crystal at trivial
chains. -/
theorem forall_homologyVanishes_trivialFibre_iff {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ)
    (F : (Prestack.QCoh (localFibre hL σ).deRham : SSet.{u + 1}) _⦋0⦌)
    (w : CrystalPoint (ofFunctor (colourTuples X ρ.colour))) (n : ℤ) :
    (∀ i, ((valueTuple _ ((dmodPullback (localTransport hL o)).app _ F)
        (dgPoint ((mapPoints (trivialFibre hL hH ρ)).obj w))).obj
          i).toDGModule.HomologyVanishes n) ↔
      ∀ i, ((valueTuple _ ((dmodPullback (trivialFibre hL hH σ)).app _ F)
        (dgPoint ((mapPoints (ofFunctorMap (restrictTuples X o))).obj w))).obj
          i).toDGModule.HomologyVanishes n := by
  obtain ⟨α⟩ := nonempty_trivialFibre_transport hL hH o
  exact forall_homologyVanishes_iff_of_square α F w n

variable (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))

/-- **External products of sheaves without positive values** at the trivial chains have none. -/
theorem triviallyCoconnective_transport {f : Y ⟶ Z} {c : Fin Z.index.card}
    (ho : JoinsApart (toOutputIdentity c f)) (hA𝒬 : IsHalfTwisted A.as.as.1)
    (hA : ∀ r, InfinityCat.positionMap FactorisationOperad.toFinPtd f r = some c →
      triviallyCoconnective hL hH Y r A) :
    triviallyCoconnective hL hH Z c ((sheafTransport hq f).obj A) := fun w hw n hn => by
  obtain ⟨m, i, h, -, hK⟩ := exists_isTensorOf_transport hL hH f c hq ho
  obtain ⟨K, hK, η, -⟩ := hK A.as.as hA𝒬
  let w' := (mapPoints (trivialFibre hL hH ⟨Y, Z, f, c⟩)).obj w
  have h₁ := forall_homologyVanishes_trivialFibre_iff (hL := hL) (hH := hH) (toOutputIdentity c f)
    ((colourCrystalHo hL hH Z c).obj ((sheafTransport hq f).obj A)).as.as w n
  have h₂ := forall_homologyVanishes_iff_of_hoObj_iso η (dgPoint w') n
  let _ : Field w.alg := hw.toField
  have h₃ := homologyVanishes_of_isTensorOf (isFieldAlgebra_resolvedAlgebra w.alg)
    (CrystalPoint.algebra_dgPoint w') hK (fun j n hn => by
      have hj := (h (i j)).2 ⟨j, rfl⟩
      have e := forall_homologyVanishes_trivialFibre_iff (hL := hL) (hH := hH) (toInputIdentity hj)
        ((colourCrystal hL hH Y (i j)).app _ A.as.as) w n
      exact e.2 (hA (i j) hj
        ((mapPoints (ofFunctorMap (restrictTuples X (toInputIdentity hj)))).obj w) hw n hn)) hn
  exact h₁.1 (h₂.1 h₃)

/-- Sheaves have no positive values at the trivial chains over a colour if this holds after a
transport that does not restrict the colour. -/
theorem triviallyCoconnective_of_restrictsTo {f : Y ⟶ Z} {r : Fin Y.index.card}
    (hf : RestrictsTo f r ⊥ (Y.colour r).cluster)
    (hA : ∀ s, triviallyCoconnective hL hH Z s ((sheafTransport hq f).obj A)) :
    triviallyCoconnective hL hH Y r A := by
  obtain ⟨s, hs, hsu, -, -, -, hlift⟩ := hf.exists_tuple X
  rintro ⟨R, ⟨B, x⟩, hB⟩ hw n hn
  obtain ⟨y, rfl⟩ := hlift x (fun i j h => congrArg x.1 h) x.2
  let w : CrystalPoint (ofFunctor (colourTuples X (Z.colour s))) := ⟨R, ⟨B, y⟩, hB⟩
  obtain ⟨e⟩ := nonempty_trivialCrystalHo_iso hL hH hq hs hsu hf.toIsUnaryMap A
  have h := (forall_homologyVanishes_iff_of_hoObj_iso e (dgPoint w) n).1 (hA s w hw n hn)
  have e' := valueTuple_pullback_deRhamMap (ofFunctorMap (restrictTuples X (toInputIdentity hs)))
    ((trivialCrystal hL hH Y r).app _ A.as.as) w
  exact e' ▸ h

variable {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞]
  {F : OneLabelFunctor 𝒞 (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}

/-- **Joins of values over separate labels** satisfy the bound at the trivial chains if the values
have no homology in positive degrees there. -/
theorem valueJoins_le_trivialCoaisle_of_values (hF𝒬 : ∀ V, halfTwisted k H X (F.toFunctor.obj V))
    (hF : ∀ V, ∃ A, ((hasColourStrata_sheafTransport (localLabelledSpace hL hH) hq).realisation.incl
      (steps 1)).obj A = F.toFunctor.obj V ∧ triviallyCoconnective hL hH (steps 1) (0 : Fin 1) A)
    (hZ : IsSeparate Z) :
    F.valueJoins (hasColourStrata_sheafTransport (localLabelledSpace hL hH) hq).realisation Z ≤
      trivialCoaisle hL hH Z := by
  let M := (hasColourStrata_sheafTransport (localLabelledSpace hL hH) hq).realisation
  have hP := hasTuples_localHeckeSheaves (X := X) hH
  rintro A ⟨p, V, f, T₀, a, hT₀, ha⟩
  obtain ⟨g, hg, -⟩ := existsUnique_comp_joinLabels f hZ
  obtain ⟨T, t, ht⟩ := hP.hasImages g T₀ hT₀.1
  obtain ⟨W, hW⟩ := OneLabelFunctor.IsValueJoin.exists_isValueTuple hP ⟨T₀, t, hT₀, ht⟩
  obtain ⟨c, hc, e⟩ := exists_fac ht ha.toIsHomLift hg.symm
  have hc' := isStronglyCocartesian_of_fac ht hc (e ▸ ha) hg.symm
  obtain ⟨B, φ, hφ⟩ := M.exists_iso T hW.1
  choose π hπ using hW.2
  have hπ' (r : Fin (labelCount Z)) :=
    isStronglyCocartesian_comp (.of_isIso _ (𝟙 _) φ.inv) (hπ r) (Category.id_comp _).symm
  have hB : (halfTwisted k H X) ((M.incl (steps (labelCount Z))).obj B) :=
    (isTupleClass_halfTwisted hH).tuple (M.obj_incl B) hπ' fun r => hF𝒬 (W r)
  have hm (r : Fin (labelCount Z)) : triviallyCoconnective hL hH (steps (labelCount Z)) r B := by
    obtain ⟨C, hC, hC'⟩ := hF (W r)
    have key {y} (π : (M.incl (steps (labelCount Z))).obj B ⟶ y)
        (hπ : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian
            (positionMap (steps (labelCount Z)) r) π)
        (e : (M.incl (steps 1)).obj C = y) : triviallyCoconnective hL hH _ r B := by
      subst e
      obtain ⟨j, -⟩ := M.exists_iso_of_isStronglyCocartesian (Y := steps 1) _ hπ _
        (M.isStronglyCocartesian (positionMap (steps (labelCount Z)) r) B)
      refine triviallyCoconnective_of_restrictsTo (Z := steps 1) hq
        (restrictsTo_positionMap (steps (labelCount Z)) r) fun s => ?_
      obtain rfl : (0 : Fin 1) = s := Subsingleton.elim (α := Fin 1) _ _
      exact hC'.of_iso j
    exact key _ (hπ' r) hC
  have h := isStronglyCocartesian_comp (.of_isIso _ (𝟙 _) φ.inv) hc' (Category.id_comp _).symm
  obtain ⟨i, -⟩ := M.exists_iso_of_isStronglyCocartesian _
    (M.isStronglyCocartesian (joinLabels Z) B) _ h
  exact trivialCoaisle_of_triviallyCoconnective fun c => .of_iso
    (triviallyCoconnective_transport hq (joinsApart_joinLabels hZ c) hB fun r _ => hm r) i

end SatakeTheory

end
