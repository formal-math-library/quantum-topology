import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Pushes
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CurveFactor
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.FactorLine
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.FactorProducts
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.TransformAction
import Canon.Lemmas.SatakeTheory.Tori.Proofs.CharacterActions
import Canon.Lemmas.SatakeTheory.Tori.Proofs.LanglandsForTori
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusEquivalence

/-!
# The colours of characters act at points

For a torus, a Satake functor sends the sheaf of a character of the dual group to a Hecke colour
that shifts the degrees of bundles and acts there by a line bundle on the curve.  Twisting a kernel
by these line bundles gives transforms of sheaves on local systems with tuples of points.  On them
the colour acts at a point of the tuple as the product with the character there.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.Tori.torus_torusCoordinates_symm`, `SatakeTheory.Tori.torus_coordinate`: the characters
  of a torus in coordinates.
* `SatakeTheory.Tori.exists_actsAtPoints`: the transforms.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.TrivialisedTorsor Simplicial Opposite Limits
  DerivedGeometry DerivedGeometry.Prestack InfinityCat ClassicalLanglands LanglandsStatement SSet
  HopfAlgebra LanglandsTheory LanglandsTheory.BunPicard LanglandsTheory.CrystalPoint LanglandsTheory.Hecke
  LanglandsSpectral LanglandsStatement.HeckeActionOperad LanglandsStatement.ModuleOperation
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.Tori

section Coordinates

variable {k : Type u} [Field k] [IsAlgClosed k] {H Λ : Type u} [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (hT : Function.Injective P.torus) {r : ℕ} (b : Module.Basis (Fin r) ℤ Λ)

/-- The character with given coordinates. -/
theorem torus_torusCoordinates_symm (μ : Λ) :
    P.torus ((torusCoordinates hT b).symm (AddMonoidAlgebra.single (b.equivFun μ) (1 : k))) =
      AddMonoidAlgebra.single μ 1 := by
  have h := (torusCoordinates hT b).apply_symm_apply
    (AddMonoidAlgebra.single (b.equivFun μ) (1 : k))
  refine (AddMonoidAlgebra.domCongrBialgEquiv k k b.equivFun.toAddEquiv).injective ?_
  exact h.trans (AddMonoidAlgebra.mapDomain_single ..).symm

/-- The coordinates are the characters of the basis. -/
theorem torus_coordinate (i : Fin r) :
    P.torus (coordinate (torusCoordinates hT b) i (AddMonoidAlgebra.single 1 (1 : k))) =
      AddMonoidAlgebra.single (b i) 1 := by
  have h : b.equivFun (b i) = Pi.single i 1 := by
    rw [b.equivFun_apply, b.repr_self, Finsupp.single_eq_pi_single]
  refine Eq.trans (congrArg (fun x => P.torus ((torusCoordinates hT b).symm x)) ?_)
    (torus_torusCoordinates_symm hT b (b i))
  exact (AddMonoidAlgebra.mapDomain_single ..).trans
    (congrArg (AddMonoidAlgebra.single · (1 : k)) h.symm)

end Coordinates

section Torus

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The colours of characters act at points** on the transforms of a torus, for one class on the
product of local systems and bundles that is trivial at the trivial bundle. -/
theorem exists_actsAtPoints [Coalgebra.IsCocomm k H] (hG : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k Hd η) (hT : Function.Injective P.torus)
    (hTd : Function.Injective Pd.torus)
    (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
    (hχt : ∀ {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
      {B : ColourChain.{u, u + 1} X (hopfGroup k H)} (f : CrossChain A B)
      (D : RootSet B.chain.operation) (a : f.LineRatio L D.before D.after rfl rfl),
        runScalar B.chain D (χ f D a) = f.map.hom (lineScalar t f a))
    (hS : IsSatakeMap P Pd η S)
    [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    {Z : Prestack k} {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hM : IsGeneratingLineBundle Z M)
    (hM₁ : ∀ N : ComoduleComplex k (AddMonoidAlgebra k ℤ), N.IsWeightLine (1 : ℤ) →
      IsRepresentationClass ζ N (sheafClass M))
    {O : OffDiagonal X (ClassicalLanglands.ClassifyingStack.multiplicativeGroup k)}
    (hO : Scheme.LineClass.mk _ O.torsor.isInvertible_characterLine =
      (Autoduality.graphIdealClass (𝟙 X))⁻¹)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : ClassicalLanglands.HasTensorValues m) (hm' : IsGroupTensorMap m)
    {Q : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hQ : HasPoincareLaws M (O.pointFunctor.comp (bunLineMap X)) m Q)
    (hW₁ : IsPerfectArtinStack (localSystems X Z)) (hQ' : IsTransformKernel hq Q) {r : ℕ}
    (b : Module.Basis (Fin r) ℤ Λ) {f : Fin r → (BG ⟶ Z)}
    (hf : ∀ i, IsInducedClassifyingMap (coordinate (torusCoordinates hTd b.dualBasis) i) η ζ (f i))
    {g : (SheafClasses Z)ˣ} (hg : g.val = sheafClass M)
    {ψ : Multiplicative (Module.Dual ℤ Λ) →* (SheafClasses BG)ˣ}
    (hψ : ∀ l, ψ (.ofAdd l) =
      ∏ i, Units.map (pullbackClass (f i)) (g ^ b.dualBasis.equivFun l i)) :
    ∃ (κ : SheafClasses (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham))
      (D : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
        (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1})),
      (∀ s : point k ⟶ (ClassicalPrestack.base k).deRham,
        pullbackClass (prod.lift (𝟙 (localSystems X BG)) (toPoint (localSystems X BG) ≫
          s ≫ ClassicalPrestack.deRhamMap (trivialBundle X (hopfGroup k H)))) κ = 1) ∧
      (∀ n, IsTupleTransform (ULift.{u} (Fin n)) hq t κ (D n)) ∧ (∀ n, IsEquivalence (D n)) ∧
      ActsAtPoints (hχ := hχ) hS.1 ((leftFibrations_chains (X := X) hG).2 L χ hχ) ψ D := by
  let e := torusCoordinates hT b
  let ed := torusCoordinates hTd b.dualBasis
  have hW := isPerfectArtinStack_localSystems X hη ed
  have hL := (leftFibrations_chains (X := X) hG).1
  have hF := (leftFibrations_chains (X := X) hG).2 L χ hχ
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have hU := isUniversallyLeftAdjointable_push_of_reductive hG χ hχ hF
  have hu := isUnitalAt_satakeFamily_of_actsAsProjection hχ hF hL hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ hF hL hA)
  -- the colours of the characters
  have h₁ : ∀ μ, ∃ (g : Hd) (hg : IsGroupLikeElem k g),
      Pd.torus g = AddMonoidAlgebra.single μ 1 ∧
        IsRepresentationClass η (degreeZero (characterComodule g hg)) (ψ (.ofAdd μ)).val := by
    intro μ
    have hl := AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k)
      (b.dualBasis.equivFun μ)
    refine ⟨_, hl.map (ed.symm : AddMonoidAlgebra k (Fin r → ℤ) →ₐc[k] Hd),
      torus_torusCoordinates_symm hTd b.dualBasis μ, ?_⟩
    rw [hψ]
    exact isRepresentationClass_characterComodule hη hζ ed hf (hg.symm ▸ hM₁) _ _
  have hn (μ : Module.Dual ℤ Λ) (i : Fin r) : P.cocharacterHom μ.toAddMonoidHom
      (coordinate e i (.single 1 1)) = AddMonoidAlgebra.single (-(-μ (b i))) (1 : k) :=
    (cocharacterHom_coordinate e (torus_coordinate hT b) i).trans
      (congrArg (AddMonoidAlgebra.single · (1 : k)) (neg_neg _).symm)
  -- their factors on the curve
  obtain ⟨τ, hfac⟩ := exists_colourFactors hG hF hL hA hU t e hT hS hu (torus_coordinate hT b) h₁
    fun {μ _} hO {v hv} h₀ => exists_curveFactor hG hL hF t e hT (hn μ) hv hχt fun F hF' =>
      isUnit_discFactor hG t hF hL hA hU hT hS hu e (torus_coordinate hT b) h₁ hO h₀ (fun _ => rfl)
        F hF'
  have hτ (μ : Module.Dual ℤ Λ) : τ (.ofAdd μ) = ∏ i, τ (.ofAdd (b.dualBasis i)) ^ μ (b i) := by
    have h : μ = ∑ i, μ (b i) • b.dualBasis i :=
      (b.dualBasis.sum_equivFun μ).symm.trans (Finset.sum_congr rfl fun i _ => by
        rw [b.dualBasis_equivFun])
    refine (congrArg (fun μ => τ (.ofAdd μ)) h).trans ?_
    rw [ofAdd_sum, map_prod]
    exact Finset.prod_congr rfl fun i _ => (congrArg τ (ofAdd_zsmul _ _)).trans (map_zpow _ _ _)
  choose E hE using fun μ : Module.Dual ℤ Λ => exists_sheafClass_eq
    (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (ψ (.ofAdd μ)).val)
  choose v hv h₀ using fun μ => exists_colourSection ((fibreMap S hS.1.choose _).app _
    ((fromSpreadSheaves X BG 0).app _ (E μ)))
  have hN (μ : Module.Dual ℤ Λ) : ∃ N, IsLineBundle _ N ∧ sheafClass N = (τ (.ofAdd μ)).val := by
    obtain ⟨g, hg, hμ, hc⟩ := h₁ μ
    exact exists_isLineBundle_of_factor hG t hF hL hT (isSimpleOfWeightAt_of_character hS hg hμ hc
      (hE μ) (h₀ μ)) e (hn μ) (Units.isUnit _) fun F hF' => (hfac (hE μ) (h₀ μ) _ F hF').trans
        ((pullbackClass_pullbackClass _ _ _).trans
          (congrArg (fun f => pullbackClass f _) (Category.assoc _ _ _)))
  choose N hN hNτ using hN
  obtain ⟨K, hK₁, hK₂, hK₃, hK₄⟩ := exists_chainKernel (hq := hq) hζ hM hO hm hm' hQ hW₁ hQ' hη ed e
    hf hg (fun i => hN (b.dualBasis i)) (τ := fun i => τ (.ofAdd (b.dualBasis i)))
      fun i => (hNτ _).symm
  choose D hD using fun n => exists_isTupleTransform (X := X) (hq := hq) (ULift.{u} (Fin n)) t
    (sheafClass K) hW
  obtain ⟨π, w, -⟩ := exists_trivialLocalSystem X η
  refine ⟨sheafClass K, D, hK₃, hD, fun n => (hD n).isEquivalence hW w hK₁ hK₂, ?_⟩
  intro s j μ O' hO' M₁ M₂ hM₂
  have hO₁ : sheafClass O' = sheafClass (E μ) := by
    have : Subsingleton (Labels.{u} 0) := inferInstanceAs (Subsingleton (ULift.{u} (Fin 1)))
    rw [hE, hO', characterClass_apply, Units.coe_prod]
    exact Fintype.prod_subsingleton _ (⟨0⟩ : Labels.{u} 0)
  have hK := hK₄ (s := s) (j := j) (μ := fun i => μ (b i)) (l := fun i => -μ (b i)) (fun _ => rfl)
    (F := shiftInclusion H e X _ _) fun v _ => v.property
  have key := isAction_transform_of_shift hG hF (hv μ) hL hA hU
    (c₀ := (fibreMap S hS.1.choose _).app _ ((fromSpreadSheaves X BG 0).app _ (E μ))) (h₀ μ) t e
    (l := fun i => -μ (b i)) (fun c d d' _ hc hc' hd => vanishesAt_satakeColour hG t hF hL hA hU hT hS
      hu e (torus_coordinate hT b) h₁ (hE μ) (h₀ μ) (fun _ => rfl) hc hc' hd)
    (shiftInclusion H e X _ _) (fun v _ _ hn hd hd' => v.property.eq_add hn hd hd')
    (isEquivalence_dmodPullback_lastPair e (isStep_oneLabel j) _) hW
    (hD s) (ν := pullbackClass (valueAtPoint X BG (ULift.up j)) (ψ (.ofAdd μ)))
    ((Units.isUnit _).map _) (hfac (hE μ) (h₀ μ) (fun _ => j) (shiftInclusion H e X _ _)
      fun v _ _ hn hd hd' => v.property.eq_add hn hd hd') ?_ hM₂
  · have e₁ (M : (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌) :
        AreNaturallyEquivalent (SSet.const ((D s).app _ M) ≫ crystalsToFibre hF s : Δ[0] ⟶ _)
          (SSet.const M ≫ D s ≫ crystalsToFibre hF s) :=
      (congrArg (AreNaturallyEquivalent _) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ crystalsToFibre hF s) (SSet.const_comp M (D s))))).mpr
          (areNaturallyEquivalent_refl _)
    have e₂ : (SSet.const (E μ) ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.1.choose _ :
        Δ[0] ⟶ _) = SSet.const ((fibreMap S hS.1.choose _).app _
          ((fromSpreadSheaves X BG 0).app _ (E μ))) :=
      SSet.const_comp _ _
    exact key.of_areNaturallyEquivalent hA hR.1 (e₂ ▸ (areNaturallyEquivalent_const_of_class
      hO₁.symm).comp_right _) (e₁ M₁) (e₁ M₂)
  · have h₃ : ψ (.ofAdd μ) = ∏ i, Units.map (pullbackClass (f i)) (g ^ μ (b i)) :=
      (hψ μ).trans (Finset.prod_congr rfl fun i _ => by rw [b.dualBasis_equivFun])
    rw [h₃, hτ μ]
    exact hK

end Torus

end SatakeTheory.Tori
