/-
Comparisons of the chosen tensor products of nets and of defects with any others.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorCategories.Defects

/-!
# Comparisons of tensor products of nets and defects

The chosen product of two nets is compared with any tensor product of them by the isomorphism that
keeps both factors. The comparisons are compatible with the associator and the unitors, and those of
the two nets of a tensor product of defects come from an isomorphism of defects.

## Main definitions

* `StatementNotions.ConformalNets.netComparison`: the comparison of nets.

## Main results

* `StatementNotions.ConformalNets.netComparison_assoc`,
  `StatementNotions.ConformalNets.netComparison_rightUnit`,
  `StatementNotions.ConformalNets.netComparison_leftUnit`: the constraints.
* `StatementNotions.ConformalNets.exists_defectComparison`: defects.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets
open Functor.LaxMonoidal (ε μ)

noncomputable section

namespace StatementNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable (N : SpatialTensor) {a b c T U P : FiniteNet}

/-- The comparison of the chosen product of two nets with any tensor product of them. -/
def netComparison (τ : Net.TensorProduct a.net b.net T.net) : N.net a b ⟶ T :=
  (existsUnique_netIso_tensor (N.product₀ a b) τ (𝟙 a) (𝟙 b)).exists.choose

/-- It keeps both factors. -/
theorem isTensorMap_netComparison (τ : Net.TensorProduct a.net b.net T.net) (I : Interval) :
    IsTensorMap ((N.product₀ a b).iso I) (τ.iso I) (NormalStarAlgHom.id _) (NormalStarAlgHom.id _)
      (NetIso.hom (netComparison N τ) I) :=
  (existsUnique_netIso_tensor (N.product₀ a b) τ (𝟙 a) (𝟙 b)).exists.choose_spec I

/-- It is the only isomorphism that keeps both factors. -/
theorem eq_netComparison {τ : Net.TensorProduct a.net b.net T.net} {f : N.net a b ⟶ T}
    (hf : ∀ I, IsTensorMap ((N.product₀ a b).iso I) (τ.iso I) (NormalStarAlgHom.id _)
      (NormalStarAlgHom.id _) (NetIso.hom f I)) : f = netComparison N τ :=
  (existsUnique_netIso_tensor (N.product₀ a b) τ (𝟙 a) (𝟙 b)).unique hf
    (isTensorMap_netComparison N τ)

/-- The comparisons of threefold products agree along the associator. -/
theorem netComparison_assoc {τ : Net.TensorProduct a.net b.net T.net}
    {σ : Net.TensorProduct b.net c.net U.net} {π : Net.TensorProduct T.net c.net P.net}
    {π' : Net.TensorProduct a.net U.net P.net} (h : τ.IsAssociated σ π π') :
    N.map₀ (netComparison N τ) (𝟙 c) ≫ netComparison N π =
      N.associator₀ a b c ≫ N.map₀ (𝟙 a) (netComparison N σ) ≫ netComparison N π' := by
  refine NetIso.ext fun I z => ?_
  have hτ := isTensorMap_netComparison N τ I
  have hσ := isTensorMap_netComparison N σ I
  have hπ := isTensorMap_netComparison N π I
  have hπ' := isTensorMap_netComparison N π' I
  have hc := N.isTensorMap_map₀ (netComparison N τ) (𝟙 c) I
  have ha := N.isTensorMap_map₀ (𝟙 a) (netComparison N σ) I
  have hα := N.isReassociationMap_associator₀ a b c I
  refine congrArg (fun Φ : NormalStarAlgHom ((N.net (N.net a b) c).net.alg I).alg
      (P.net.alg I).alg => Φ z)
    (homExt_three (Φ := NetIso.hom (N.map₀ (netComparison N τ) (𝟙 c) ≫ netComparison N π) I)
      (Ψ := NetIso.hom (N.associator₀ a b c ≫ N.map₀ (𝟙 a) (netComparison N σ) ≫
        netComparison N π') I)
      ((N.product₀ a b).bijective I) ((N.product₀ (N.net a b) c).bijective I)
      (fun p t x hp ht => (π'.bijective I).1 ?_) (fun p t y hp ht => (π'.bijective I).1 ?_)
      fun p w hp => (π'.bijective I).1 ?_)
  · exact ((h I).1 x _ _ (hτ.1 t x ht) (hπ.1 _ _ (hc.1 p t hp))).trans
      (hπ'.1 _ x (ha.1 _ x (hα.1 x t p ht hp))).symm
  · obtain ⟨u, hu⟩ := ((N.product₀ b c).bijective I).2 (leftFactor _ y)
    exact ((h I).2.1 y _ _ _ (hτ.2 t y ht) (hπ.1 _ _ (hc.1 p t hp)) (hσ.1 u y hu)).trans
      (hπ'.2 _ _ (ha.2 _ u (hα.2 y t p u ht hp hu))).symm
  · obtain ⟨u, hu⟩ := ((N.product₀ b c).bijective I).2 (rightFactor _ w)
    exact ((h I).2.2 w _ _ (hπ.2 _ w (hc.2 p w hp)) (hσ.2 u w hu)).trans
      (hπ'.2 _ _ (ha.2 _ u (hα.3 w p u hp hu))).symm

/-- The comparison with a product with the trivial net is the right unitor. -/
theorem netComparison_rightUnit {ρ : Net.TensorProduct a.net FiniteNet.trivial.net a.net}
    (h : ∀ I x, ρ.iso I x = leftFactor _ x) : netComparison N ρ = N.rightUnitor₀ a := by
  refine NetIso.ext fun I z => ?_
  obtain ⟨x, hx⟩ :=
    surjective_leftFactorHom TensorUnit.isScalar_scalarAlgebra ((N.product₀ a _).iso I z)
  refine Eq.trans ((ρ.bijective I).1 ?_) ((N.isRightUnitMap_rightUnitor₀ a I).left z x hx.symm).symm
  exact ((isTensorMap_netComparison N ρ I).1 z x hx.symm).trans (h I x).symm

/-- The comparison with a product with the trivial net on the left is the left unitor. -/
theorem netComparison_leftUnit {κ : Net.TensorProduct FiniteNet.trivial.net a.net a.net}
    (h : ∀ I x, κ.iso I x = rightFactor _ x) :
    netComparison N κ = N.braiding₀ FiniteNet.trivial a ≫ N.rightUnitor₀ a := by
  refine NetIso.ext fun I z => ?_
  obtain ⟨x, hx⟩ :=
    surjective_rightFactorHom TensorUnit.isScalar_scalarAlgebra ((N.product₀ _ a).iso I z)
  have hr : NetIso.hom (N.braiding₀ FiniteNet.trivial a ≫ N.rightUnitor₀ a) I z = x :=
    (N.isRightUnitMap_rightUnitor₀ a I).left _ x
      ((N.isExchangeMap_braiding₀ FiniteNet.trivial a I).right z x hx.symm)
  refine Eq.trans ((κ.bijective I).1 ?_) hr.symm
  exact ((isTensorMap_netComparison N κ I).2 z x hx.symm).trans (h I x).symm

/-- The comparisons of the two nets of a tensor product of defects come from an isomorphism of
defects. -/
theorem exists_defectComparison {X Y Z : DefectObj}
    {τ : Net.TensorProduct X.src.net Y.src.net Z.src.net}
    {σ : Net.TensorProduct X.tgt.net Y.tgt.net Z.tgt.net}
    (φ : BicolouredNet.TensorProduct τ σ X.defect.net Y.defect.net Z.defect.net) :
    ∃ θ : N.obj₁ X Y ⟶ Z, DefectObj.srcFunctor.map θ = netComparison N τ ∧
      DefectObj.tgtFunctor.map θ = netComparison N σ := by
  obtain ⟨η, -, -⟩ := existsUnique_defectIso_tensor (α := NetIso.id _) (α' := NetIso.id _)
    (β := NetIso.id _) (β' := NetIso.id _) (γ := netComparison N τ) (δ := netComparison N σ)
    (N.product₁ X Y) φ (isTensorMap_netComparison N τ) (isTensorMap_netComparison N σ)
    (DefectIsoOver.id X.defect.net) (DefectIsoOver.id Y.defect.net)
  exact ⟨⟨netComparison N τ, netComparison N σ, η⟩, rfl, rfl⟩

section Functor

variable {W : Type*} [Category W] [MonoidalCategory W] (F : FiniteNet ⥤ W)
  [letI := N.monoidalCategory₀; F.Monoidal]

/-- The comparison of tensor products of nets in a monoidal category that reads nets. -/
def readComparison (τ : Net.TensorProduct a.net b.net T.net) : F.obj a ⊗ F.obj b ≅ F.obj T :=
  letI := N.monoidalCategory₀
  Functor.Monoidal.μIso F a b ≪≫ F.mapIso (asIso (netComparison N τ))

/-- The comparison of the unit with the trivial net there. -/
def readUnit : 𝟙_ W ≅ F.obj FiniteNet.trivial :=
  letI := N.monoidalCategory₀
  Functor.Monoidal.εIso F

/-- The comparisons of threefold products agree there. -/
theorem readComparison_assoc {τ : Net.TensorProduct a.net b.net T.net}
    {σ : Net.TensorProduct b.net c.net U.net} {π : Net.TensorProduct T.net c.net P.net}
    {π' : Net.TensorProduct a.net U.net P.net} (h : τ.IsAssociated σ π π') :
    (readComparison N F τ).hom ▷ F.obj c ≫ (readComparison N F π).hom =
      (α_ (F.obj a) (F.obj b) (F.obj c)).hom ≫
        F.obj a ◁ (readComparison N F σ).hom ≫ (readComparison N F π').hom := by
  let := N.monoidalCategory₀
  have e : F.map (netComparison N τ ▷ c ≫ netComparison N π) =
      F.map ((α_ a b c).hom ≫ a ◁ netComparison N σ ≫ netComparison N π') :=
    congrArg F.map (netComparison_assoc N h)
  simp only [Functor.map_comp] at e
  simp [readComparison, e]

/-- The comparison with a product with the trivial net is the right unitor there. -/
theorem readComparison_rightUnit {ρ : Net.TensorProduct a.net FiniteNet.trivial.net a.net}
    (h : ∀ I x, ρ.iso I x = leftFactor _ x) :
    F.obj a ◁ (readUnit N F).hom ≫ (readComparison N F ρ).hom = (ρ_ (F.obj a)).hom := by
  let := N.monoidalCategory₀
  exact (congrArg (fun f => F.obj a ◁ ε F ≫ μ F a FiniteNet.trivial ≫ F.map f)
    (netComparison_rightUnit N h)).trans (Functor.LaxMonoidal.right_unitality F a).symm

/-- The comparison with a product with the trivial net on the left is the left unitor there. -/
theorem readComparison_leftUnit {κ : Net.TensorProduct FiniteNet.trivial.net a.net a.net}
    (h : ∀ I x, κ.iso I x = rightFactor _ x) :
    (readUnit N F).hom ▷ F.obj a ≫ (readComparison N F κ).hom = (λ_ (F.obj a)).hom := by
  let := N.monoidalCategory₀
  exact (congrArg (fun f => ε F ▷ F.obj a ≫ μ F FiniteNet.trivial a ≫ F.map f)
    (netComparison_leftUnit N h)).trans (Functor.LaxMonoidal.left_unitality F a).symm

end Functor

end StatementNotions.ConformalNets
