import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Values

/-!
# Values of algebras along inert maps

## Main results

* `Supplements.isCoCartesianEdge_powerValues_of_isInert`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

namespace Supplements

variable {n : ℕ} {V : SSet.{u}} {q : V ⟶ NFin.{u}} {k : SegalGamma}

/-- Evaluation at the identity of `⟨k⟩` keeps coCartesian edges. -/
theorem isCoCartesianEdge_deltaPower_identity (hq : IsCoCartesianFibration q)
    {e : (deltaPower q n k : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (deltaPower.proj q n k) e) :
    IsCoCartesianEdge q ((powerValues q k (𝟙 _)).app (op ⦋1⦌)
      ((gammaUnder.{u}.obj (op k)).σ 0
        (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj k)))), e)) := by
  let x := (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj k))) :
    (gammaUnder.{u}.obj (op k)) _⦋0⦌)
  let g := lift (SSet.const x) (𝟙 (NDelta.{u} n)) ≫ gammaBase.{u} n k
  obtain ⟨a, ha₁, ha₂, ha⟩ := hq.exists_evaluation_trivialFibration
    (P := Under (FinPtd.ofGamma.{u}.obj k)) (g := gammaBase.{u} n k) Under.mkIdInitial
    (IsPullback.of_hasPullback q g)
  have he' : IsCoCartesianEdge (pullback.snd q g) (a.app _ e) := by
    refine (isCoCartesianEdge_comp_iff_of_rlp ha _ e).1 ?_
    exact (congrArg (fun φ => IsCoCartesianEdge φ e) ha₁).mpr he
  have h := IsCoCartesianEdge.app_of_isPullback (IsPullback.of_hasPullback q g) hq he'
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app ha₂ (op ⦋1⦌)) e
  have h₂ := (congrArg (IsCoCartesianEdge q) h₁).mp h
  refine (congrArg (fun z => IsCoCartesianEdge q ((powerValues q k (𝟙 _)).app (op ⦋1⦌) (z, e)))
    (const_app_one x e)).mp ?_
  rw [powerValues, Category.id_comp]
  exact h₂

/-- A map of two variables sends a pair of edges to a coCartesian edge if it does so when one of
them is constant. -/
theorem isCoCartesianEdge_app_pair {G O X S : SSet.{u}} {p : X ⟶ S} [SSet.Quasicategory S]
    (hp : SSet.InnerFibration p) (F : G ⊗ O ⟶ X) (e₁ : G _⦋1⦌) (e₂ : O _⦋1⦌)
    (h₁ : IsCoCartesianEdge p (F.app (op ⦋1⦌) (G.σ 0 (G.δ 1 e₁), e₂)))
    (h₂ : IsCoCartesianEdge p (F.app (op ⦋1⦌) (e₁, O.σ 0 (O.δ 0 e₂)))) :
    IsCoCartesianEdge p (F.app (op ⦋1⦌) (e₁, e₂)) := by
  let z : (G ⊗ O : SSet.{u}) _⦋2⦌ := (G.σ 0 e₁, O.σ 1 e₂)
  have hz (i : Fin 3) (x : G _⦋1⦌) (y : O _⦋1⦌) (hx : G.δ i (G.σ 0 e₁) = x)
      (hy : O.δ i (O.σ 1 e₂) = y) : X.δ i (F.app _ z) = F.app _ (x, y) := by
    subst hx hy
    exact (SSet.δ_naturality_apply F i z).symm
  have d₂ := hz 2 (G.σ 0 (G.δ 1 e₁)) e₂ (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _)
    (SSet.δ_comp_σ_succ_apply (1 : Fin 2) _)
  have d₁ := hz 1 e₁ e₂ (SSet.δ_comp_σ_succ_apply (0 : Fin 2) _)
    (SSet.δ_comp_σ_self_apply (1 : Fin 2) _)
  have d₀ := hz 0 e₁ (O.σ 0 (O.δ 0 e₂)) (SSet.δ_comp_σ_self_apply (0 : Fin 2) _)
    (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _)
  rw [← d₁]
  exact IsCoCartesianEdge.long_of_triangle hp _ (d₂ ▸ h₁) (d₀ ▸ h₂)

variable {I : Fin n → SimplexCategory} {M : NDelta.over.{u} I ⟶ (deltaPower q n k : SSet.{u})}

/-- **The values of an algebra along inert maps are coCartesian.** -/
theorem isCoCartesianEdge_powerValues_of_isInert (hq : IsCoCartesianFibration q)
    (hM : IsDeltaAlg (NDelta.overProj I) (deltaPower.proj q n k) M)
    {a : Under (FinPtd.ofGamma.{u}.obj k)} (f : Under.mk (𝟙 _) ⟶ a)
    {b c : Over (DeltaN.of.{u} I)} (g : c ⟶ b) (hg : DeltaN.IsInert g.left) :
    IsCoCartesianEdge q ((powerValues q k M).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f, ComposableArrows.mk₁ g.op)) := by
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u}))
  refine isCoCartesianEdge_app_pair hq.1 (powerValues q k M) _ _ ?_
    (isCoCartesianEdge_powerValues M _ _)
  have he : IsCoCartesianEdge (NDelta.overProj.{u} I) (ComposableArrows.mk₁ g.op) :=
    isCoCartesianEdge_nerveMap_over_forget_op _ g.op
  have h := isCoCartesianEdge_deltaPower_identity hq (hM.2 _ he hg)
  have hM' : powerValues q k M = gammaUnder.{u}.obj (op k) ◁ M ≫ powerValues q k (𝟙 _) := by
    rw [← powerValues_comp, Category.comp_id]
  have hδ : (gammaUnder.{u}.obj (op k)).δ 1 (ComposableArrows.mk₁ f) =
      nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj k))) := ComposableArrows.ext₀ rfl
  rw [hM', hδ]
  exact h

end Supplements

end
