import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColourProved
import Canon.Lemmas.LanglandsTheory.PuncturedDiscSeries
import Canon.Lemmas.MainEquivalence.Action.BalancedScalars
import Canon.Lemmas.MainEquivalence.Action.Proofs.ExteriorFunctors
import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ActionLaws
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.BundleProducts

/-!
# Langlands functors are linear over the ground field

A functor with labels keeps exterior products with crystals on the curve.  A scalar on one factor of
such a product is the same scalar on the other factor.  So the functor is linear over the ground
field.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.IsLabelledFunctor.linear`
* `SatakeTheory.CoarseFunctor.IsLabelledFunctor.linear_leftAdjoint`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.MainEquivalence
  SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)

noncomputable section

/-- Left adjoints of linear functors are linear. -/
theorem CategoryTheory.Adjunction.linear_leftAdjoint {R C D : Type*} [Semiring R] [Category* C]
    [Category* D] [Preadditive C] [Preadditive D] [Linear R C] [Linear R D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) [G.Linear R] : F.Linear R :=
  (Functor.linear_iff R F).2 fun X r => (adj.homEquiv _ _).injective (by
    rw [adj.homEquiv_unit, adj.homEquiv_unit, adj.unit_naturality, Functor.map_smul]
    simp)

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours monoidalPreadditiveColours linearColours
  monoidalLinearColours

section Products

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {A C : SSet.{u + 1}} {hA : IsStableCategory A}
  {hC : IsStableCategory C} [Linear k (StableHomotopy hA)] [Linear k (StableHomotopy hC)]
  {Y : Prestack k} {T} (hT : (qcohMonoidal hm Y).IsTensorProduct T) {p : A ⟶ QCoh Y}
  {q : C ⟶ QCoh Y} [(StableHomotopy.map hA (isStableCategory_qcoh Y) p).Linear k]

include hT

/-- Tensor products of two linear functors to sheaves balance scalars. -/
theorem balancesScalars_map₂ [(StableHomotopy.map hC (isStableCategory_qcoh Y) q).Linear k] :
    (StableHomotopy.map₂ hA hC (isStableCategory_qcoh Y)
      (lift (fst _ _ ≫ p) (snd _ _ ≫ q) ≫ T)).BalancesScalars k := by
  obtain ⟨i⟩ := nonempty_hoPair_tensor_iso hT p q
  let P := StableHomotopy.map hA (isStableCategory_qcoh Y) p ⋙ toColours hm Y
  let Q := StableHomotopy.map hC (isStableCategory_qcoh Y) q ⋙ toColours hm Y
  have h : (Functor.curry.obj (P.prod Q ⋙ tensor _)).BalancesScalars k :=
    Functor.balancesScalars_tensor
  exact .of_comp (F := toColours hm Y) fun a X Z => h.of_iso (Functor.curry.mapIso i) a X Z

/-- If the tensor product of two functors to sheaves balances scalars, and the first one is linear
and takes the structure sheaf as a value, the second one is linear. -/
theorem map_smul_id_of_balancesScalars
    (h : (StableHomotopy.map₂ hA hC (isStableCategory_qcoh Y)
      (lift (fst _ _ ≫ p) (snd _ _ ≫ q) ≫ T)).BalancesScalars k) {X : StableHomotopy hA}
    (hX : (StableHomotopy.map hA (isStableCategory_qcoh Y) p).obj X = unitObject Y) (a : k)
    (Z : StableHomotopy hC) : (StableHomotopy.map hC (isStableCategory_qcoh Y) q).map (a • 𝟙 Z) =
      a • 𝟙 ((StableHomotopy.map hC (isStableCategory_qcoh Y) q).obj Z) := by
  obtain ⟨i⟩ := nonempty_hoPair_tensor_iso hT p q
  obtain ⟨j⟩ := nonempty_toColours_unitObject_iso hm Y
  let P := StableHomotopy.map hA (isStableCategory_qcoh Y) p ⋙ toColours hm Y
  let Q := StableHomotopy.map hC (isStableCategory_qcoh Y) q ⋙ toColours hm Y
  have h' : (Functor.curry.obj (P.prod Q ⋙ tensor _)).BalancesScalars k :=
    Functor.BalancesScalars.of_iso (G := StableHomotopy.map₂ hA hC (isStableCategory_qcoh Y)
      (lift (fst _ _ ≫ p) (snd _ _ ≫ q) ≫ T) ⋙ (Functor.whiskeringRight _ _ _).obj
        (toColours hm Y)) (h.comp _) (Functor.curry.mapIso i.symm)
  refine (toColours hm Y).map_injective ((h'.map_smul_id (X := X)
    (eqToIso (congrArg (toColours hm Y).obj hX) ≪≫ j) a Z).trans ?_)
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

end Products

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {η : classifyingPoints k Hd ⟶ BG.obj} {hS : IsSatakeMap P Pd η S} {m : ℕ}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X BG (Labels.{u} m))}

/-- **Functors with labels are linear** over the ground field. -/
theorem IsLabelledFunctor.linear (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k Hd η) (hc : IsLabelledFunctor hS.1 hG c c₁) :
    (StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c).Linear k := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hC := isStableCategory_halfTwisted L
  have hD := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hG hL hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hH hS hχ hG hL hA)
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (rootedTuples L (m + 1)).deRham)
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} m)))
  obtain ⟨E, hE, -⟩ := exists_exteriorPairs (L := L) (ι := Labels.{u} m) hT
  obtain ⟨κ⟩ := StableHomotopy.nonempty_map₂_iso (hA := isStableCategory_qcoh _) (hC := hC)
    (hD := isStableCategory_qcoh _)
    (hc.areNaturallyEquivalent_exterior hS.2.1 hU hL hA hT hE hT')
  -- exterior products of half-twisted crystals balance scalars
  have := quasicategory_qcoh ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham
  let J := StableHomotopy.map hD (isStableCategory_qcoh _)
    (halfTwistedProd L (pointsStack X (Labels.{u} m))).ι
  have : J.Faithful := (OneLabel.full_faithful_fullSubcomplex_ι _).2
  have : (StableHomotopy.map hC (isStableCategory_qcoh _) (halfTwistedFst L (pointsStack X
      (Labels.{u} m)) ≫ (halfTwistedProd L (pointsStack X (Labels.{u} m))).ι)).Linear k := by
    rw [halfTwistedFst_ι, StableHomotopy.map_comp (hD := isStableCategory_qcoh _)]
    exact inferInstanceAs ((ofHalfTwisted L ⋙ hoPull (ClassicalPrestack.deRhamMap
      (ClassicalPrestack.fiberProductFst (squareRootGerbe L).toFinal
        (pointsStack X (Labels.{u} m)).toFinal))).Linear k)
  have h₁ : (StableHomotopy.map₂ (isStableCategory_qcoh _) hC hD E).BalancesScalars k := by
    refine .of_comp (F := J) ?_
    rw [← StableHomotopy.map₂_comp, hE]
    exact balancesScalars_map₂ hT
  have h₂ := h₁.comp (StableHomotopy.map hD (isStableCategory_qcoh _) c₁)
  rw [← StableHomotopy.map₂_comp] at h₂
  have : (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh
      (localSystemsWithTuples X BG (Labels.{u} m))) (underlyingPullback
        (prod.snd (localSystems X BG) (tuplesDeRham X (Labels.{u} m))))).Linear k :=
    inferInstanceAs ((hoPull (prod.snd _ _)).Linear k)
  have h₃ := @map_smul_id_of_balancesScalars k _ _ _ _ _ _ _ _ _ _ _ _ hT' _ _ this (h₂.of_iso κ) _
    (hoPull_obj_unitObject _)
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at h₃
  -- local systems are a retract of those with a tuple of points
  obtain ⟨x⟩ := LanglandsTheory.nonempty_rationalPoint X
  obtain ⟨z, -⟩ := exists_point_withConstant fun _ : Labels.{u} m => x
  have hs : hoPull (forgetTuple X BG (Labels.{u} m)) ⋙
      hoPull (prod.lift (𝟙 (localSystems X BG)) (toPoint _ ≫ z)) = 𝟭 _ :=
    (sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback (prod.lift_fst _ _)).trans
      (sheafPullback_id _))
  have : (hoPull (forgetTuple X BG (Labels.{u} m))).Faithful := Functor.Faithful.of_comp_eq hs
  refine (Functor.linear_iff k _).2 fun F a => (hoPull (forgetTuple X BG _)).map_injective
    ((h₃ a F).trans ?_)
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

/-- **Left adjoints of functors with labels are linear** over the ground field. -/
theorem IsLabelledFunctor.linear_leftAdjoint (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k Hd η) (hc : IsLabelledFunctor hS.1 hG c c₁)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)} (adj : e ⊣ StableHomotopy.map _ _ c) :
    e.Linear k :=
  have := hc.linear hH (hS := hS) hη
  adj.linear_leftAdjoint

end SatakeTheory.CoarseFunctor

end
