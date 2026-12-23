import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.Duals
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.Coresolution
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.EndsFibration
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyRealisations
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallModuleComposites
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UnitAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UnderlyingRestriction
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UnitAlgebra

/-!
# The right adjoint of a small module

In the Morita category of presentable infinity-categories the module of presheaves on a small module
has a right adjoint, if the objects of the small monoidal infinity-category that acts have duals.

## Main results

* `Supplements.PointedMorita.hasRightAdjointArrow_small`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat ComparisonTheorems.CompositeAlgebra

noncomputable section

namespace Supplements

/-- The ends of a degenerate edge. -/
theorem δ_σ_vertex {X : SSet.{1}} (y : X _⦋0⦌) (i : Fin 2) : X.δ i (X.σ 0 y) = y := by
  revert i
  exact Fin.forall_fin_two.2
    ⟨SSet.δ_comp_σ_self_apply (0 : Fin 1) y, SSet.δ_comp_σ_succ_apply (0 : Fin 1) y⟩

/-- A pair of vertices, in two ways. -/
theorem lift_const_app_vertex {A B : SSet.{1}} (x : A _⦋0⦌) (y : B _⦋0⦌) :
    (CartesianMonoidalCategory.lift (𝟙 A) (SSet.const y)).app (op ⦋0⦌) x =
      (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 B)).app (op ⦋0⦌) y := by
  have h₁ : (SSet.const x : B ⟶ A).app (op ⦋0⦌) y = x := InfinityCat.const_app_vertex x y
  have h₂ : (SSet.const y : A ⟶ B).app (op ⦋0⦌) x = y := InfinityCat.const_app_vertex y x
  exact Prod.ext h₁.symm h₂

section Values

variable {T : SSet.{1}} {I J : Fin 1 → SimplexCategory}

/-- The letters of a composite algebra, as members of its diagram. -/
theorem letterValue_app {S : PrLModel} {f : (deltaUnderlying 1 (deltaPower.proj S.proj 1 (1 : ℕ)) :
    SSet.{1}) ⟶ underlying S.proj} (hf : f ≫ (underlying S.proj).ι = (deltaUnderlying 1 _).ι ≫
      powerValue S.proj 1) (y : (compositeAlgebras S.proj I : SSet.{1}) _⦋0⦌)
    (ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of I) :
    ((homVertexEquiv _ _).symm y.1 ≫ powerValue S.proj 1).app (op ⦋0⦌) (corollaVertex ξ).1 =
      (f.app _ ((compositeValue _ I (corollaVertex ξ).1 : _ ⟶ (deltaUnderlying 1
        (deltaPower.proj S.proj 1 (1 : ℕ)) : SSet.{1})).app _ y)).1 := by
  have e₁ := congrArg (fun g => g.app (op ⦋0⦌) y) (letterValue_ι hf (𝟙 _) ξ)
  have e₂ : (homVertexEquiv _ _).symm y.1 ≫ powerValue S.proj 1 =
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const y) ≫
        wordDiagrams (𝟙 (compositeAlgebras S.proj I : SSet.{1})) := by
    have e' : (homVertexEquiv _ _).symm y.1 = CartesianMonoidalCategory.lift (𝟙 _) (SSet.const y) ≫
        MonoidalClosed.uncurry (compositeAlgebras S.proj I).ι :=
      homVertexEquiv_symm_app_eq_lift_comp_uncurry (compositeAlgebras S.proj I).ι y
    rw [e', wordDiagrams, Category.id_comp, Category.assoc]
  rw [e₂]
  refine Eq.trans ?_ e₁.symm
  exact congrArg ((wordDiagrams (𝟙 _)).app (op ⦋0⦌))
    (lift_const_app_vertex (corollaVertex ξ).1 y)

/-- The diagram of a restricted algebra. -/
theorem restrAlg_diagram {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    (hst : PredStable (deltaPower.proj q 1 (1 : ℕ)) (DeltaAlg.IsComposite _)) (g : I ⟶ J)
    (y : (compositeAlgebras q J : SSet.{1}) _⦋0⦌) :
    (homVertexEquiv _ _).symm ((restrAlg hst g).app _ y).1 ≫ powerValue q 1 =
      NDelta.overMap g ≫ (homVertexEquiv _ _).symm y.1 ≫ powerValue q 1 :=
  rfl

end Values

end Supplements

namespace Supplements.PointedMorita

variable {S : PrLModel} {W : SSet.{1}} {w : W ⟶ S.V} (P : PointedMorita S.proj w 1)
  (h : IsPointing S.proj w)

/-- The underlying object of a bimodule is dualisable. -/
def HasDualisableObject (x : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌) : Prop :=
  IsDualisable S.proj ((exists_letterValue S).choose.app _ ((P.underlyingObject h).app _ x))

/-- The underlying object is the value of the diagram at the identity. -/
theorem arrowDiagram_app_id (x : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌) :
    (P.arrowDiagram h x).app (op ⦋0⦌) (corollaVertex (𝟙 (DeltaN.corolla.{1} 1))).1 =
      ((exists_letterValue S).choose.app _ ((P.underlyingObject h).app _ x)).1 :=
  letterValue_app (exists_letterValue S).choose_spec.2 ((P.arrowValue h).app _ x) _

/-- The diagram of a restricted arrow. -/
theorem arrowDiagram_map (g : ⦋1⦌ ⟶ ⦋1⦌) (x : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌) :
    P.arrowDiagram h (((lastFamily (P.plain.obj (1 : ℕ))).map g.op).app _ x) =
      NDelta.overMap (fun _ : Fin 1 => g) ≫ P.arrowDiagram h x := by
  have hst := (exists_predStable_deltaPower h.isSymmetricMonoidal le_rfl
    h.hasGoodRelativeTensorProducts).1 (1 : ℕ)
  have hn : (lastFamily (P.plain.obj (1 : ℕ))).map g.op ≫ P.arrowValue h =
      P.arrowValue h ≫ restrAlg hst (fun _ : Fin 1 => g) :=
    (P.familyIso h le_rfl).hom.naturality g.op
  have hx : (P.arrowValue h).app _ (((lastFamily (P.plain.obj (1 : ℕ))).map g.op).app _ x) =
      (restrAlg hst (fun _ : Fin 1 => g)).app _ ((P.arrowValue h).app _ x) :=
    congrArg (fun f => f.app (op ⦋0⦌) x) hn
  rw [arrowDiagram, hx]
  exact restrAlg_diagram hst _ _

/-- Restriction keeps dualisability of the underlying object. -/
theorem HasDualisableObject.restrict {ψ : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋1⦌}
    (hψ : SSet.IsCartesianEdge (segalFamilyEnds (lastFamily (P.plain.obj (1 : ℕ)))) ψ)
    (hd : P.HasDualisableObject h ((lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌).δ 0 ψ)) :
    P.HasDualisableObject h ((lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌).δ 1 ψ) := by
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory (underlying S.proj : SSet.{1}) := quasicategory_fibre S.proj _
  have := quasicategory_underlyingObjects (n := 1) h
  let f := (exists_letterValue S).choose
  let c : CrossingLetter.{1} 1 := ⟨idLetter, idLetter_ne⟩
  let e := (SSet.Edge.mk' ψ).map (P.underlyingObject h ≫ f)
  have he : IsInvertibleEdge e := by
    refine isInvertibleEdge_of_edge_eq ?_
      ((P.isInvertibleEdge_underlyingObjects h le_rfl hψ).map (Pi.π _ c ≫ f))
    have := P.underlyingObjects_π h c
    exact congrArg (fun g => (g ≫ f).app (op ⦋1⦌) ψ) this
  have := (SSet.isInvertibleEdge_iff_isIso_homMk e).1 ((isInvertibleEdge_iff_edge e).1 he)
  exact Operators.isDualisable_of_iso (C := ⟨S.V, S.proj, S.isSymmetricMonoidal⟩)
    (@asIso _ _ _ _ _ this) hd

/-- Infinity-categories of presheaves are dualisable. -/
theorem isDualisable_of_mem_range (F : PresheafFunctor S.proj S.toPrL)
    (v : (underlying S.proj : SSet.{1}) _⦋0⦌) (hv : v.1 ∈ Set.range (F.functor.app (op ⦋0⦌))) :
    IsDualisable S.proj v := by
  obtain ⟨x, hx⟩ := hv
  have hx' : x ∈ (underlying CatInftyTimes.proj.{0}).obj (op ⦋0⦌) := by
    refine (vertex_mem_fibre_iff _ _ _).2 ?_
    rw [← (vertex_mem_fibre_iff _ _ _).1 v.2, ← hx, ← F.functor_proj]
    rfl
  exact (congrArg (IsDualisable S.proj) (Subtype.ext hx)).mp
    (PresheafFunctor.isDualisable S F ⟨x, hx'⟩)

/-- **A small module has a right adjoint**, if the objects that act on it have duals. -/
theorem hasRightAdjointArrow_small (F : PresheafFunctor S.proj S.toPrL)
    {N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0}}
    (hN₀ : IsWordAlgebra CatInftyTimes.proj N₀)
    (hr : IsRigid (lastEndWords ⋙ liftDiagram smallPointsProj N₀))
    {N : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌}
    (hN : P.arrowDiagram h N = N₀ ≫ F.functor) : HasRightAdjointArrow N := by
  have hdual := isDualisable_of_mem_range F
  let Φ := lastFamily (P.plain.obj (1 : ℕ))
  have hΦ : IsSegalFamily Φ := P.isSegalFamily h le_rfl
  have hC : IsCartesianFibration (segalFamilyEnds Φ) := P.isCartesianFibration_ends h le_rfl
  have hR : HasRealisations Φ := P.hasRealisations h le_rfl
    (isCompatibleWithColimitsOfShape_of_prLTensor S.isSymmetricMonoidal.isCoCartesianFibration
      S.isEquivalence S.comp_proj small_nDelta_one isSifted_nDelta_one)
  have hV : HasColimitsOfShape (NDelta.{1} 1)
      (SSet.opFunctor.obj (underlying S.proj : SSet.{1})) :=
    have := S.isSymmetricMonoidal.isCoCartesianFibration.1
    have : SSet.Quasicategory (underlying S.proj : SSet.{1}) := quasicategory_fibre S.proj _
    S.hasSmallLimits_underlying.hasColimitsOfShape_op small_nDelta_one
  have hK := isSifted_nDelta_one.{1}
  have := quasicategory_underlyingObjects (n := 1) h
  let ev := P.underlyingObjects h le_rfl
  have hev := P.isConservative_underlyingObjects h le_rfl
  have hev' (ψ) (hψ : SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ) :
      IsInvertibleEdge (SSet.Edge.mk' (ev.app _ ψ)) :=
    P.isInvertibleEdge_underlyingObjects h le_rfl hψ
  have lift (y : Φ _⦋1⦌ _⦋0⦌) (a b : Φ _⦋0⦌ _⦋1⦌) (ha : (Φ _⦋0⦌).δ 0 a = (Φ.δ 1).app _ y)
      (hb : (Φ _⦋0⦌).δ 0 b = (Φ.δ 0).app _ y) : ∃ ψ : Φ _⦋1⦌ _⦋1⦌, (Φ _⦋1⦌).δ 0 ψ = y ∧
        (Φ.δ 1).app _ ψ = a ∧ (Φ.δ 0).app _ ψ = b ∧ SSet.IsCartesianEdge (segalFamilyEnds Φ) ψ := by
    obtain ⟨ψ, h₀, h₁, h₂⟩ := hC.2 y (a, b) (Prod.ext ha hb)
    exact ⟨ψ, h₀, congrArg Prod.fst h₁, congrArg Prod.snd h₁,
      (isCartesianEdge_iff_isCoCartesianEdge_op _).2 h₂⟩
  -- the unit algebras
  obtain ⟨v, hv₀, hv⟩ := P.exists_unitAlgebra h ((Φ.δ 0).app _ N)
  obtain ⟨v', hv₀', hv'⟩ := P.exists_unitAlgebra h ((Φ.δ 1).app _ N)
  have hσ (y : Φ _⦋0⦌ _⦋0⦌) (i : Fin 2) : (Φ.δ i).app _ ((Φ.σ 0).app _ y) = y := by
    have : Φ.σ 0 ≫ Φ.δ i = 𝟙 _ := by
      fin_cases i
      · exact SimplicialObject.δ_comp_σ_self Φ
      · exact SimplicialObject.δ_comp_σ_succ Φ
    exact congrArg (fun g => g.app (op ⦋0⦌) y) this
  have hδ (i j : Fin 2) (ψ : Φ _⦋1⦌ _⦋1⦌) :
      (Φ.δ i).app _ ((Φ _⦋1⦌).δ j ψ) = (Φ _⦋0⦌).δ j ((Φ.δ i).app _ ψ) :=
    SSet.δ_naturality_apply _ _ _
  have hσ' (y : Φ _⦋0⦌ _⦋0⦌) (i : Fin 2) : (Φ _⦋0⦌).δ i ((Φ _⦋0⦌).σ 0 y) = y := δ_σ_vertex y i
  obtain ⟨ψ, hψ, hψ₁, hψ₀, hψc⟩ := lift N ((Φ _⦋0⦌).σ 0 ((Φ.δ 1).app _ N)) v (hσ' _ _) hv₀
  obtain ⟨θ, hθ, hθ₁, hθ₀, hθc⟩ := lift ((Φ.σ 0).app _ ((Φ.δ 0).app _ N)) v v
    (hv₀.trans (hσ _ _).symm) (hv₀.trans (hσ _ _).symm)
  obtain ⟨ψ', hψ', hψ₁', hψ₀', hψc'⟩ := lift ((Φ _⦋1⦌).δ 1 ψ) v' ((Φ _⦋0⦌).σ 0 ((Φ _⦋0⦌).δ 1 v))
    (by rw [hδ, hψ₁, hσ', hv₀']) (by rw [hδ, hψ₀, hσ'])
  -- the underlying objects
  have hdual' (y : Φ _⦋1⦌ _⦋0⦌) (g : ⦋1⦌ ⟶ ⦋1⦌) (hy : (Φ.map g.op).app _ N = y) :
      P.HasDualisableObject h y := by
    refine hdual _ ?_
    rw [← P.arrowDiagram_app_id h, ← hy, P.arrowDiagram_map h, hN]
    exact ⟨_, rfl⟩
  have hdN : P.HasDualisableObject h N := hdual' N (𝟙 _)
    (congrArg (fun f => f.app (op ⦋0⦌) N) (Φ.map_id (op ⦋1⦌)))
  have hdS : P.HasDualisableObject h ((Φ.σ 0).app _ ((Φ.δ 0).app _ N)) :=
    hdual' _ (SimplexCategory.σ 0 ≫ SimplexCategory.δ 0)
      (congrArg (fun f => f.app (op ⦋0⦌) N)
        (Φ.map_comp (SimplexCategory.δ 0).op (SimplexCategory.σ 0).op))
  have htriv (x : Φ _⦋1⦌ _⦋0⦌) (h₀ : ∀ i, (Φ.δ i).app _ x = (Φ _⦋0⦌).δ 1 v ∨
      (Φ.δ i).app _ x = (Φ _⦋0⦌).δ 1 v') (hx : P.HasDualisableObject h x) :
      HasRightAdjointArrow x :=
    P.hasRightAdjointArrow_of_trivialEnds h x (fun i e => by
      rcases h₀ i with h₀ | h₀
      · exact h₀ ▸ hv e
      · exact h₀ ▸ hv' e) _ (P.arrowDiagram_app_id h x) hx
  have hN' : HasRightAdjointArrow ((Φ _⦋1⦌).δ 1 ψ) := by
    rw [← hψ']
    refine hasRightAdjointArrow_of_isCartesianEdge hΦ hR hC ev hev hev' ψ' hψc'
      (by rw [hψ₀', hψ', hδ, hψ₀]) (htriv _ (fun i => ?_) ?_)
    · fin_cases i
      · exact Or.inl (by rw [hδ]; exact (congrArg _ hψ₀').trans (hσ' _ _))
      · exact Or.inr (by rw [hδ]; exact congrArg _ hψ₁')
    · exact HasDualisableObject.restrict P h hψc' (hψ' ▸
        HasDualisableObject.restrict P h hψc (hψ.symm ▸ hdN))
  have := hasRightAdjointArrow_of_restrictions hΦ hR hC ev hev hev'
    (P.hasColimitsOfShape_op_arrowsBetween h le_rfl hK hV)
    (P.preservesColimitsOfShape_op_underlyingObjects h le_rfl hK hV) ψ θ hψc (by rw [hψ₁, hψ]) hψ₀
    (fun b => by
      rw [hψ]
      exact P.preservesColimitsOfShape_op_composeAfter_small h F hdual hN₀ hr hN b)
    hN' hθc hθ₁ hθ₀ (by rw [hθ, hv₀]) (htriv _ (fun i => Or.inl ?_)
      (HasDualisableObject.restrict P h hθc (hθ.symm ▸ hdS)))
  · rwa [hψ] at this
  · fin_cases i
    · exact (hδ _ _ _).trans (congrArg _ hθ₀)
    · exact (hδ _ _ _).trans (congrArg _ hθ₁)

end Supplements.PointedMorita

end
