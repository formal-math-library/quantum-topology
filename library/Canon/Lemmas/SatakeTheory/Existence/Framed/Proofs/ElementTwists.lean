import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.SeparateProducts
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ElementCrystals
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ElementPushes
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow

/-!
# Half-twisted sheaves on chains with elements

Let the changes of the signs of the roots keep the elements of a functor on the chains of
modifications with roots.  A sheaf on the chains with an element over a tuple of colours is
half-twisted when these changes negate its crystals at the colours of Hecke kind.  Transport along
an operator keeps such sheaves.

## Main definitions and results

* `SatakeTheory.negatedCrystals_of_adjunction`: left adjoints of pullback keep negated crystals.
* `SatakeTheory.elementTwisted`: half-twisted sheaves over a tuple of colours.
* `SatakeTheory.elementTwisted_sheafTransport`: transport keeps them.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke SatakeTheory.LocalHecke Simplicial
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback hoCentre_app_eq_neg_iff)
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory

attribute [local instance] preadditiveCrystals

/-- Elements of the centres that a right adjoint relates are minus one together on the values of its
left adjoint. -/
theorem app_eq_neg_of_adjunction {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [Preadditive B] {L : A ⥤ B} {R : B ⥤ A} [R.Additive] (adj : L ⊣ R) {c : CatCenter A}
    {d : CatCenter B} (h : ∀ N, R.map (d.app N) = c.app (R.obj N)) {M : A} (hM : c.app M = -𝟙 M) :
    d.app (L.obj M) = -𝟙 (L.obj M) := by
  have e : adj.unit.app M ≫ c.app (R.obj (L.obj M)) = c.app M ≫ adj.unit.app M :=
    CatCenter.naturality c (adj.unit.app M)
  refine (adj.homEquiv _ _).injective ?_
  rw [adj.homEquiv_unit, adj.homEquiv_unit, h, Functor.map_neg, CategoryTheory.Functor.map_id, e,
    hM, Preadditive.neg_comp, Preadditive.comp_neg]
  exact congrArg Neg.neg ((Category.id_comp _).trans (Category.comp_id _).symm)

section Adjunction

variable {k : Type u} [Field k] [CharZero k] {A B : ClassicalPrestack k}
  (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) {β : A.baseCenter} {γ : B.baseCenter}

/-- Crystals isomorphic to negated ones are negated. -/
theorem negatedCrystals_of_iso {c : CatCenter (HoCrystals A)} {M N : HoCrystals A} (e : M ≅ N)
    (h : negatedCrystals c M) : negatedCrystals c N :=
  (negatedCrystals c).prop_of_iso e h

/-- **The left adjoint of pullback keeps negated crystals.** -/
theorem negatedCrystals_of_adjunction (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P))
    {L : HoCrystals A ⥤ HoCrystals B} (adj : L ⊣ hoPullback F) {M : HoCrystals A}
    (hM : negatedCrystals (A.hoCentre β) M) : negatedCrystals (B.hoCentre γ) (L.obj M) := by
  have := (isStableCategory_qcoh A.deRham).quasicategory
  have := (isStableCategory_qcoh B.deRham).quasicategory
  exact app_eq_neg_of_adjunction adj (fun N => sheafPullback_map_hoCentre_app F β γ h N) hM

end Adjunction

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {F : RootedChainPoint.{u, u + 1} k H X ⥤ Type (u + 1)}
  (hF : ∀ (A : RootedChainPoint.{u, u + 1} k H X) (m : ℕ), F.map (markNeg A m) = 𝟙 _)

/-- The change of the signs at an input changes nothing over the others, for chains with an
element. -/
theorem elementTransport_map_elementCentre_eq_id {ρ : FactorisationOperation.{u + 1}}
    {a b : Fin ρ.src.index.card} (ha : (ρ.src.colour a).isHecke = true)
    (hb : ρ.hom.index b = some ρ.root) (hab : a ≠ b) (P : (elementFibre hL F ρ).obj) :
    (elementTransport hL F (toInputIdentity (f := ρ.hom) (s := ρ.root) hb)).map
      ((elementCentre hL F ha hF).1.app P) = 𝟙 _ := by
  let o := toInputIdentity (f := ρ.hom) (s := ρ.root) hb
  let e := ((BasedNatTrans.forgetful _ _).mapIso (elementForgetTransport hL F o)).app P
  refine (elementForget hL F _).toFunctor.map_injective ((cancel_mono e.hom).1 ?_)
  refine ((elementForgetTransport hL F o).hom.naturality ((elementCentre hL F ha hF).1.app P)).trans
    (((congrArg (e.hom ≫ ·) (localTransport_map_inputCentre_eq_id hL ha hb hab
      ((elementForget hL F ρ).obj P))).trans (Category.comp_id _)).trans ?_)
  exact ((congrArg (· ≫ e.hom) ((elementForget hL F _).toFunctor.map_id _)).trans
    (Category.id_comp _)).symm

variable [CharZero k] [InnerFibration (sheafFamily.proj (elementOperation F) (elementAlgebras F))]

/-- **Half-twisted sheaves** on chains with an element, over a tuple of colours: the changes of the
signs of the roots negate the crystals at the colours of Hecke kind. -/
def elementTwisted (Y : FactorisationOperad.{u + 1}) : ObjectProperty (StableHomotopy
    (isStableCategory_fibreQCat (elementOperation F) (elementAlgebras F) Y)) := fun A =>
  ∀ (r : Fin Y.index.card) (hr : (Y.colour r).isHecke = true),
    negatedCrystals ((elementFibre hL F (colourIdentity Y r)).hoCentre (elementCentre hL F hr hF))
      ((elementCrystalHo hL F Y r).obj A)

variable {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {r : Fin Z.index.card} {n : ℕ}
  {i : Fin n → Fin Y.index.card}
  (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some r ↔ a ∈ Set.range i)

/-- The tensor product of the crystals of a half-twisted sheaf is negated at the inputs. -/
theorem negatedCrystals_of_isTensorOf (hi : Function.Injective i)
    {A : StableHomotopy (isStableCategory_fibreQCat (elementOperation F) (elementAlgebras F) Y)}
    (hA : elementTwisted hL hF Y A)
    {K : (Prestack.QCoh (elementFibre hL F ⟨Y, Z, f, r⟩).deRham : SSet.{u + 1}) _⦋0⦌}
    (hK : IsTensorOf (Prestack.qcohProj _) (fun j => ((elementCrystal hL F Y (i j) ≫
      dmodPullback (elementTransport hL F (toInputIdentity ((h (i j)).2 ⟨j, rfl⟩)))).app _
        A.as.as).1) K.1) {a : Fin Y.index.card} (ha : (Y.colour a).isHecke = true)
    (har : InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some r) :
    negatedCrystals ((elementFibre hL F ⟨Y, Z, f, r⟩).hoCentre (elementCentre hL F ha hF))
      (hoObj K) := by
  obtain ⟨j, rfl⟩ := (h a).1 har
  obtain ⟨s, hs, θ, hθ⟩ := hK
  choose π hπ using hs
  refine (hoCentre_app_eq_neg_iff _ _ (elementCentre_mul_self hL F _ hF) K).2
    (isNegatedBy_tensor _ _ (elementCentre_mul_self hL F _ hF) π hπ θ hθ j ?_ fun l hl => ?_)
  · intro e he
    let o : (⟨Y, Z, f, r⟩ : FactorisationOperation.{u + 1}) ⟶ colourIdentity Y (i j) :=
      toInputIdentity ((h (i j)).2 ⟨j, rfl⟩)
    have hm (P) : (elementTransport hL F o).map ((elementCentre hL F ha hF).1.app P) =
        (elementCentre hL F ha hF).1.app ((elementTransport hL F o).obj P) :=
      elementTransport_map_elementCentre hL F o ha hF ha rfl P
    have hN := (hoCentre_app_eq_neg_iff _ _ (elementCentre_mul_self hL F ha hF)
      ((elementCrystal hL F Y (i j)).app _ A.as.as)).1 (hA (i j) ha) _
        (automorphismLoops_image (elementTransport hL F o) hm he)
    exact hN
  · refine ⟨_, elementTransport hL F (toInputIdentity ((h (i l)).2 ⟨l, rfl⟩)), _, fun P => ?_, rfl⟩
    exact elementTransport_map_elementCentre_eq_id hL hF _ ((h (i l)).2 ⟨l, rfl⟩) (hi.ne hl.symm) P

/-- **Transport keeps half-twisted sheaves** on chains with an element. -/
theorem elementTwisted_sheafTransport
    (hq : IsCoCartesianFibration (sheafFamily.proj (elementOperation F) (elementAlgebras F)))
    (hU : ∀ r, Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (elementTransport hL F (toOutputIdentity r f))))
    {A : StableHomotopy (isStableCategory_fibreQCat (elementOperation F) (elementAlgebras F) Y)}
    (hA : elementTwisted hL hF Y A) : elementTwisted hL hF Z ((sheafTransport hq f).obj A) :=
  fun r hr => by
  obtain ⟨n, i, h, x, pr, b, t, hi, hb, L, adj, ⟨φ⟩⟩ := exists_elementTransport hL hq f hU r
  obtain ⟨a, har, -, ha, -⟩ := f.exists_eq_label r hr 0
  have hM := negatedCrystals_of_isTensorOf hL hF h hi.injective hA (isTensorOf_app hb A.as.as) ha
    har
  have hm (P) := elementTransport_map_elementCentre hL F (toOutputIdentity r f) ha hF hr har P
  have e : L.obj (hoObj (b.app _ A.as.as)) ≅
      (elementCrystalHo hL F Z r).obj ((sheafTransport hq f).obj A) := (φ.app A).symm
  exact negatedCrystals_of_iso e
    (negatedCrystals_of_adjunction (elementTransport hL F (toOutputIdentity r f)) hm adj hM)

end SatakeTheory

end
