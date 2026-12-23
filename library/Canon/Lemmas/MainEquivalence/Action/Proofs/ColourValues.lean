import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColourProved
import Canon.Lemmas.MainEquivalence.Action.Proofs.DualColours
import Canon.Lemmas.MainEquivalence.Action.Proofs.ExteriorFunctors
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.TupleProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialColour
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ExteriorFunctors

/-!
# Left adjoints of Langlands functors and colours

A functor with labels takes the action of a colour to the tensor product with its restriction to
local systems, and keeps exterior products with crystals on the tuples of points.  So do left
adjoints: the left adjoint of the functor with labels takes the product of a colour with the
pullback of a sheaf on local systems to the value of the colour at the left adjoint of this sheaf.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_leftAdjoint_colourValue`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory ClassicalLanglands
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsTheory LanglandsSpectral
  LanglandsStatement SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.Tori SSet
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The class of a value of a functor that is a tensor product of two others. -/
private theorem sheafClass_app_of_eq {k : Type u} [Field k] [CharZero k]
    [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k} {K : SSet.{u + 1}}
    {T : (QCoh Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
    (hT : (qcohMonoidal hm Y).IsTensorProduct T) {R P Q : K ⟶ (QCoh Y : SSet.{u + 1})}
    (h : R = CartesianMonoidalCategory.lift P Q ≫ T) (v : K _⦋0⦌) :
    sheafClass (R.app (op ⦋0⦌) v) = sheafClass (P.app _ v) * sheafClass (Q.app _ v) := by
  rw [h, sheafClass_lift_tensor hT]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  {a : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (ha : IsColourValue hS.1 hG' a)
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X BG (Labels.{u} m))}

include hG ha in
/-- **The left adjoint of a Langlands functor takes products with colours to their values.** -/
theorem exists_leftAdjoint_colourValue (hL : IsDetLine L) (hη : IsClassifyingStack k Hd η)
    (hLS : IsPerfectArtinStack (localSystems X BG)) (hc : SSet.PreservesSmallColimits.{u} c)
    (hc₁ : IsLabelledFunctor hS.1 hG' c c₁)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)} (adj : e ⊣ StableHomotopy.map _ _ c) :
    ∃ (e₁ : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))) ⥤
        StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))))
      (_ : e₁ ⊣ StableHomotopy.map _ _ c₁), ∀ (j : Labels.{u} m) (V A : sheafColours BG)
        (_ : ExactPairing V A) (N : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
        (O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
        (Z : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌)
        (M : (QCoh (localSystemsWithTuples X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌),
          sheafClass O = pullbackClass (spreadProj X BG _) (sheafClass N) *
            pullbackClass (entryValue X BG j) (toSkeleton V) →
          sheafClass M = pullbackClass (forgetTuple X BG _) (sheafClass Z) *
            pullbackClass (restrictToTuple X BG _) (sheafClass O) →
          Nonempty (e₁.obj (hoObj M) ≅ ((StableHomotopy.map₂ (isStableCategory_qcoh _)
            (isStableCategory_halfTwisted L) (isStableCategory_halfTwistedProd L _) a).obj
              (hoObj O)).obj (e.obj (hoObj Z))) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hL' := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hG' hL' hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ hG' hL' hA)
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham)
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (localSystemsWithTuples X BG (Labels.{u} m)))
  obtain ⟨E, hE, -⟩ := exists_exteriorPairs (L := L) (ι := Labels.{u} m) hT
  obtain ⟨e₁, adj₁, ⟨κ⟩⟩ := MainEquivalence.exists_leftAdjoint_tuples hG hL hLS hT hE hT' hc
    hc₁.preservesSmallColimits (hc₁.areNaturallyEquivalent_exterior hS.2.1 hU hL' hA hT hE hT') adj
  refine ⟨e₁, adj₁, fun j V A _ N O Z M hO hM => ?_⟩
  obtain ⟨O₁, hO₁⟩ := exists_sheafClass_eq (pullbackClass (entryValue X BG j) (toSkeleton V))
  obtain ⟨v, hv⟩ := exists_isSheafAction hS.1 hG' hL' hA O₁
  have hone {s : ℕ} (e : Fin (0 + 1) → Fin s)
      {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
      (hO : sheafClass O = 1) (N) := isAction_of_sheafClass_eq_one hG' hL' hG hS hA e N hO
  obtain ⟨i₁⟩ := hc₁.nonempty_tensorClass_comp_iso hv hG hone j V A hO₁ adj₁
  obtain ⟨t, ht⟩ := exists_tensorCrystal L hT N
  obtain ⟨i₂⟩ := ha.nonempty_iso_tensor_action hG hS.2.1 hT ht (hO.trans (by rw [hO₁])) hv hone
  let Q : (QCoh (localSystemsWithTuples X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌ :=
    (MainEquivalence.exteriorSheaves T').app (op ⦋0⦌) (N, Z)
  have hQ : sheafClass Q = pullbackClass (restrictToTuple X BG _ ≫ spreadProj X BG _)
      (sheafClass N) * pullbackClass (forgetTuple X BG _) (sheafClass Z) := by
    rw [restrictToTuple_comp_spreadProj]
    exact (sheafClass_lift_tensor hT' _ _ _).trans
      (congrArg₂ (· * ·) (pullbackClass_sheafClass _ _).symm (pullbackClass_sheafClass _ _).symm)
  obtain ⟨i₃⟩ : Nonempty ((tensorClass (pullbackClass (restrictToTuple X BG _)
      (sheafClass O₁))).obj (hoObj Q) ≅ hoObj M) := by
    refine Tori.nonempty_tensorClass_obj_iso ?_
    rw [hM, hO, hO₁, hQ, map_mul, pullbackClass_pullbackClass (restrictToTuple X BG _)
      (spreadProj X BG _), ← mul_assoc]
    exact congrArg (· * _) (mul_comm _ _)
  let F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌ := (e.obj (hoObj Z)).as.as
  let W := E.app (op ⦋0⦌) (N, F)
  let W' := t.app (op ⦋0⦌) ((halfTwistedFst L (pointsStack X (Labels.{u} m))).app _ F)
  obtain ⟨i₄⟩ : Nonempty (hoObj W ≅ (hoObj W' : HoHalfTwistedProd L _)) := by
    refine nonempty_iso_of_sheafClass_eq ?_
    refine (sheafClass_app_of_eq hT hE (N, F)).trans ((mul_comm _ _).trans
      (Eq.trans ?_ (sheafClass_app_of_eq hT ht _).symm))
    rw [SSet.const_app_vertex]
    rfl
  have i₅ := (κ.app (hoObj N)).app (hoObj Z)
  exact ⟨e₁.mapIso i₃.symm ≪≫ i₁.app _ ≪≫ (StableHomotopy.map _ _ v).mapIso (i₅ ≪≫ i₄) ≪≫
    (i₂.app _).symm⟩

end SatakeTheory.MainEquivalence
