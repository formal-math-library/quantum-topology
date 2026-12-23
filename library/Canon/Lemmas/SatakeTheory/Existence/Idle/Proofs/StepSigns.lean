import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusTrivial
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TensorSigns
import Canon.Lemmas.SatakeTheory.Existence.Proofs.ColourTwist

/-!
# The signs at two inputs of an operation

Over an operation with two inputs of Hecke kind the signs of the roots change at both inputs at
once.  Where both inputs become one, this changes nothing, so it fixes all sheaves pulled back from
there.  At one of the inputs alone it is the change of the sign of the root, so it is minus one on
half-twisted sheaves pulled back from an input, and it fixes the tensor product of two of them.

## Main definitions and results

* `SatakeTheory.LocalHecke.pairCentre`: the change of signs at two inputs.
* `SatakeTheory.LocalHecke.hoCentre_pairCentre_of_index_eq`: sheaves from the union are fixed.
* `SatakeTheory.LocalHecke.hoCentre_pairCentre_toInputIdentity`: half-twisted sheaves from an input
  are negated.
* `SatakeTheory.LocalHecke.hoCentre_pairCentre_of_isPointwiseTensorOf`: their tensor products are
  fixed.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open DerivedGeometry.Prestack (sheafPullback)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- Over the identity of a colour the signs at another colour change nothing. -/
theorem inputCentre_eq_one {Y : FactorisationOperad.{u + 1}} {r b : Fin Y.index.card}
    (hb : (Y.colour b).isHecke = true) (h : b ≠ r) :
    inputCentre (ρ := colourIdentity Y r) hL hb = 1 :=
  Subtype.ext (NatTrans.ext (funext fun P => Functor.Fiber.hom_ext
    (markNeg_eq_id (not_hasMark_of_hom_eq_id P.2 fun e => h (Fin.ext e)))))

section Pair

variable {ρ σ : FactorisationOperation.{u + 1}} {a b : Fin ρ.src.index.card}
  (ha : (ρ.src.colour a).isHecke = true) (hb : (ρ.src.colour b).isHecke = true)

/-- The change of the signs of the roots at two inputs of an operation. -/
def pairCentre : (localFibre hL ρ).baseCenter :=
  inputCentre hL ha * inputCentre hL hb

theorem pairCentre_comm : pairCentre hL ha hb = pairCentre hL hb ha :=
  Subtype.ext (mul_comm' _ _)

theorem pairCentre_mul_self : pairCentre hL ha hb * pairCentre hL ha hb = 1 := by
  have h : inputCentre hL hb * inputCentre hL ha = inputCentre hL ha * inputCentre hL hb :=
    pairCentre_comm hL hb ha
  rw [pairCentre, mul_assoc, ← mul_assoc (inputCentre hL hb), h, mul_assoc, inputCentre_mul_self,
    mul_one, inputCentre_mul_self]

/-- Transport takes it to the change of the signs at the images of the inputs. -/
theorem localTransport_map_pairCentre (o : ρ ⟶ σ) {a' b' : Fin σ.src.index.card}
    (ha' : (σ.src.colour a').isHecke = true) (hb' : (σ.src.colour b').isHecke = true)
    (h : o.pre.index a = some a') (h' : o.pre.index b = some b') (P : (localFibre hL ρ).obj) :
    (localTransport hL o).map ((pairCentre hL ha hb).1.app P) =
      (pairCentre hL ha' hb').1.app ((localTransport hL o).obj P) :=
  ((localTransport hL o).map_comp _ _).trans (congrArg₂ (· ≫ ·)
    (localTransport_map_inputCentre hL hb o hb' h' P)
    (localTransport_map_inputCentre hL ha o ha' h P))

/-- Where the two inputs become one it changes nothing. -/
theorem localTransport_map_pairCentre_eq_id (o : ρ ⟶ σ) {c : Fin σ.src.index.card}
    (h : o.pre.index a = some c) (h' : o.pre.index b = some c) (P : (localFibre hL ρ).obj) :
    (localTransport hL o).map ((pairCentre hL ha hb).1.app P) = 𝟙 _ := by
  have hc : (σ.src.colour c).isHecke = true := by
    rcases hc : (σ.src.colour c).isHecke with _ | _
    · exact (o.pre.isHecke_eq_false a c h hc).symm.trans ha
    · rfl
  rw [localTransport_map_pairCentre hL ha hb o hc hc h h', pairCentre, inputCentre_mul_self]
  rfl

/-- **Sheaves pulled back from where the two inputs become one are fixed.** -/
theorem hoCentre_pairCentre_of_index_eq [CharZero k]
    [Quasicategory (Prestack.QCoh (localFibre hL ρ).deRham : SSet.{u + 1})]
    (o : ρ ⟶ σ) {c : Fin σ.src.index.card} (h : o.pre.index a = some c)
    (h' : o.pre.index b = some c) (M : Prestack.qcohHo.obj (op (localFibre hL σ).deRham)) :
    ((localFibre hL ρ).hoCentre (pairCentre hL ha hb)).app
      ((sheafPullback (deRhamMap (localTransport hL o))).obj M) = 𝟙 _ := by
  have := Prestack.quasicategory_qcoh (localFibre hL σ).deRham
  refine (sheafPullback_map_hoCentre_app (localTransport hL o) (pairCentre hL ha hb) 1
    (localTransport_map_pairCentre_eq_id hL ha hb o h h') M).symm.trans ?_
  rw [map_one]
  exact CategoryTheory.Functor.map_id _ _

end Pair

section Inputs

variable {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {a b r : Fin Y.index.card}
  {s : Fin Z.index.card} (ha : (Y.colour a).isHecke = true) (hb : (Y.colour b).isHecke = true)
  (hr : (Y.colour r).isHecke = true) (h : positionMap FactorisationOperad.toFinPtd f r = some s)
  (hab : a ≠ b) (hrab : r = a ∨ r = b)

include hab hrab in
/-- At one of the two inputs it is the change of the sign of the root. -/
theorem localTransport_toInputIdentity_map_pairCentre
    (P : (localFibre hL ⟨Y, Z, f, s⟩).obj) :
    (localTransport hL (toInputIdentity h)).map
        ((pairCentre (ρ := ⟨Y, Z, f, s⟩) hL ha hb).1.app P) =
      (colourCentre hL hr).1.app ((localTransport hL (toInputIdentity h)).obj P) := by
  refine (localTransport_map_pairCentre hL (ρ := ⟨Y, Z, f, s⟩) (σ := colourIdentity Y r) ha hb
    (toInputIdentity h) ha hb rfl rfl P).trans ?_
  obtain rfl | rfl := hrab
  · rw [pairCentre, inputCentre_eq_one hL hb hab.symm, mul_one]
    rfl
  · rw [pairCentre, inputCentre_eq_one hL ha hab, one_mul]
    rfl

variable [CharZero k]

include hab hrab in
/-- **Half-twisted sheaves pulled back from one of the inputs are negated.** -/
theorem hoCentre_pairCentre_toInputIdentity
    [Preadditive (hoFunctor.obj
      (Prestack.QCoh (localFibre hL ⟨Y, Z, f, s⟩).deRham : SSet.{u + 1}))]
    (N : (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) _⦋0⦌)
    (hN : ∀ e ∈ automorphismLoops (colourCentre hL hr).1.app, Prestack.IsNegatedBy _ N e) :
    edgeHoClass (MonoidAction.actEdge (localFibre hL ⟨Y, Z, f, s⟩).centreAction
        (localFibre hL ⟨Y, Z, f, s⟩).lift_basePoint_centreAction
        (pairCentre (ρ := ⟨Y, Z, f, s⟩) hL ha hb)
        ((dmodPullback (localTransport hL (toInputIdentity h))).app _ N)) =
      -𝟙 (SSet.hoObj ((dmodPullback (localTransport hL (toInputIdentity h))).app _ N) :
        hoFunctor.obj (Prestack.QCoh (localFibre hL ⟨Y, Z, f, s⟩).deRham : SSet.{u + 1})) :=
  (ClassicalPrestack.hoCentre_app_eq_neg_iff _ _ (pairCentre_mul_self hL ha hb) _).2 fun e he =>
    (NegationHomotopy.isNegatedBy_underlyingPullback _ N e).2 (hN _ (automorphismLoops_image _
      (localTransport_toInputIdentity_map_pairCentre hL ha hb hr h hab hrab) he))

include hab in
/-- **The tensor product of evenly many half-twisted sheaves from the two inputs is fixed.** -/
theorem hoCentre_pairCentre_of_isPointwiseTensorOf
    [Quasicategory (Prestack.QCoh (localFibre hL ⟨Y, Z, f, s⟩).deRham : SSet.{u + 1})]
    {n : ℕ} (hn : Even n) {i : Fin n → Fin Y.index.card} (hi : ∀ j, i j = a ∨ i j = b)
    (hs : ∀ j, positionMap FactorisationOperad.toFinPtd f (i j) = some s)
    (hr : ∀ j, (Y.colour (i j)).isHecke = true) {K : SSet.{u + 1}}
    {N : ∀ j, K ⟶ (Prestack.QCoh (localFibre hL (colourIdentity Y (i j))).deRham : SSet.{u + 1})}
    {x pr B t} (hB : IsPointwiseTensorOf (Prestack.qcohProj (localFibre hL ⟨Y, Z, f, s⟩).deRham)
      (fun j => N j ≫ dmodPullback (localTransport hL (toInputIdentity (hs j)))) x pr B t)
    (z : K _⦋0⦌) (hN : ∀ j, ∀ e ∈ automorphismLoops (colourCentre hL (hr j)).1.app,
      Prestack.IsNegatedBy _ ((N j).app _ z) e) :
    ((localFibre hL ⟨Y, Z, f, s⟩).hoCentre (pairCentre (ρ := ⟨Y, Z, f, s⟩) hL ha hb)).app
      (HomotopyCategory.mk (B.app _ z)) = 𝟙 _ := by
  let _ := hoPreadditive (Prestack.isStableCategory_qcoh (localFibre hL ⟨Y, Z, f, s⟩).deRham)
  have key {g : NFin.{u + 1} _⦋1⦌} {h : K ⊗ Δ[1] ⟶ _} (hh : IsCoCartesianTransformation
      (Prestack.qcohProj (localFibre hL ⟨Y, Z, f, s⟩).deRham) g h) :
      (Prestack.qcohProj (localFibre hL ⟨Y, Z, f, s⟩).deRham).app _
        (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ h)) = g := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hh.1, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  exact hoCentre_app_eq_id_of_tensor _ _ (pairCentre_mul_self hL ha hb) hn
    (fun j => MapEdge.component (pr j) (hB.1.ι₀_proj j) (hB.1.ι₁_proj j) z)
    (fun j => ⟨(hB.1.isCoCartesian j).2 z, key (hB.1.isCoCartesian j)⟩)
    (MapEdge.component t hB.2.1.ι₀_eq hB.2.1.ι₁_eq z) ⟨hB.2.2.2 z, key hB.2.2⟩ fun j =>
      hoCentre_pairCentre_toInputIdentity hL ha hb (hr j) (hs j) hab (hi j) _ (hN j)

end Inputs

end SatakeTheory.LocalHecke

end
