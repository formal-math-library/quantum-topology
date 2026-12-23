import Canon.Lemmas.InfinityCat.Straightening.ExtensionAlong
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Restrictions
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.LastDirection

/-!
# Forgetting the points of algebras is a coCartesian fibration

The lifted algebras of a shape form a coCartesian fibration over the composite algebras.  A map of
lifted algebras is coCartesian if its value at an initial vertex of the shape is, and then all its
values are.  So restriction to other shapes keeps coCartesian maps.

## Main results

* `Supplements.IsMonoidalFibration.isCoCartesianFibration_forgetAlg`
* `Supplements.IsMonoidalFibration.isCoCartesianEdge_forgetAlg_iff`
* `Supplements.IsMonoidalFibration.isCoCartesianEdge_restrAlg`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat
open SSet (δ_naturality_apply δ_comp_σ_succ_apply δ_comp_σ_of_gt_apply δ_comp_σ_of_le_apply
  δ_comp_σ_self_apply)

noncomputable section

namespace Supplements

/-- A transformation of diagrams of coCartesian edges has coCartesian members if one of them, at an
initial vertex, is coCartesian. -/
theorem isCoCartesianEdge_of_start {K X V W : SSet.{u}} {w : W ⟶ V} (hw : IsCoCartesianFibration w)
    (Ψ : K ⊗ X ⟶ W) (hΨ : ∀ (k : K _⦋1⦌) (x : X _⦋0⦌), IsCoCartesianEdge w (Ψ.app _ (k, X.σ 0 x)))
    {v : K _⦋0⦌} (hv : IsStronglyInitial v) {e : X _⦋1⦌}
    (he : IsCoCartesianEdge w (Ψ.app _ (K.σ 0 v, e))) (k : K _⦋0⦌) :
    IsCoCartesianEdge w (Ψ.app _ (K.σ 0 k, e)) := by
  obtain ⟨g⟩ := hv.nonempty_edge k
  have hg := isCoCartesianEdge_of_sides hw Ψ g.edge e (by rw [g.src_eq]; exact he) (hΨ _ _)
  let t : W _⦋2⦌ := Ψ.app _ (K.σ 1 g.edge, X.σ 0 e)
  have hδ : ∀ (i : Fin 3) (k' : K _⦋1⦌) (x' : X _⦋1⦌), K.δ i (K.σ 1 g.edge) = k' →
      X.δ i (X.σ 0 e) = x' → W.δ i t = Ψ.app _ (k', x') := by
    rintro i _ _ rfl rfl
    exact (δ_naturality_apply Ψ i _).symm
  have h₀ := Straightening.isCoCartesianEdge_second hw t
    ((hδ 2 g.edge (X.σ 0 (X.δ 1 e)) (δ_comp_σ_succ_apply (n := 1) (1 : Fin 2) _)
      (δ_comp_σ_of_gt_apply (n := 0) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _)) ▸ hΨ _ _)
    ((hδ 1 g.edge e (δ_comp_σ_self_apply (n := 1) (1 : Fin 2) _)
      (δ_comp_σ_succ_apply (n := 1) 0 _)) ▸ hg)
  rwa [hδ 0 (K.σ 0 k) e ((δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1))
    le_rfl _).trans (congrArg _ g.tgt_eq)) (δ_comp_σ_self_apply (n := 1) 0 _)] at h₀

namespace IsMonoidalFibration

variable {n : ℕ} {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (h : IsMonoidalFibration q w)
  (k : SegalGamma) (I : Fin n → SimplexCategory)

/-- **Forgetting the points of lifted algebras is a coCartesian fibration.** -/
theorem isCoCartesianFibration_forgetAlg : IsCoCartesianFibration (h.forgetAlg k I) := by
  have := Straightening.isCoCartesianFibration_comp_of_rlp
    (h.rlp_lift_pointAt k I (isStronglyInitial_identityPlace k I))
    (h.fibration.of_isPullback (IsPullback.of_hasPullback w (pointAt _ : composite q k I ⟶ V)))
  rwa [pullback.lift_snd] at this

variable {k I} {e : (h.lifted k I) _⦋1⦌}

/-- A map of lifted algebras is coCartesian if its value at an initial vertex is. -/
theorem isCoCartesianEdge_forgetAlg_iff_of_isStronglyInitial
    {v : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋0⦌} (hv : IsStronglyInitial v) :
    IsCoCartesianEdge (h.forgetAlg k I) e ↔ IsCoCartesianEdge w ((pointAt v).app _ e) := by
  have sq := IsPullback.of_hasPullback w (pointAt v : composite q k I ⟶ V)
  have he := isCoCartesianEdge_comp_iff_of_rlp (h.rlp_lift_pointAt k I hv) (pullback.snd _ _) e
  rw [pullback.lift_snd] at he
  have e₁ : (pullback.fst w (pointAt v)).app _ ((pullback.lift (pointAt v) (h.forgetAlg k I)
      (h.forgetAlg_comp_pointAt k I v).symm).app _ e) = (pointAt v).app _ e := by
    rw [← NatTrans.comp_app_apply, pullback.lift_fst]
  rw [he, ← e₁, Straightening.isCoCartesianEdge_app_iff_of_isPullback h.fibration sq]

/-- **A map of lifted algebras is coCartesian if and only if all its values are.** -/
theorem isCoCartesianEdge_forgetAlg_iff : IsCoCartesianEdge (h.forgetAlg k I) e ↔
    ∀ v : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋0⦌,
      IsCoCartesianEdge w ((pointAt v).app _ e) := by
  have hI := isStronglyInitial_identityPlace k I
  have hv (v : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋0⦌) : (pointAt v).app _ e =
      (algFamily (𝟙 (h.lifted k I))).app _ ((_ : SSet.{u}).σ 0 v, e) :=
    congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (algFamily (𝟙 (h.lifted k I))).app _
      ((_ : SSet.{u}).map r.op v, e)) (Subsingleton.elim _ _)
  simp only [h.isCoCartesianEdge_forgetAlg_iff_of_isStronglyInitial hI, hv]
  exact ⟨isCoCartesianEdge_of_start h.fibration _ (h.isCoCartesianEdge_algFamily k I _) hI,
    fun he => he _⟩

/-- **Restriction keeps coCartesian maps** of lifted algebras. -/
theorem isCoCartesianEdge_restrAlg (hn : 1 ≤ n) {I' : Fin n → SimplexCategory} (g : I' ⟶ I)
    (he : IsCoCartesianEdge (h.forgetAlg k I) e) : IsCoCartesianEdge (h.forgetAlg k I')
      ((restrAlg (h.predStable_isLifted hn k) g).app _ e) := by
  rw [h.isCoCartesianEdge_forgetAlg_iff_of_isStronglyInitial (isStronglyInitial_identityPlace k I'),
    ← NatTrans.comp_app_apply, restrAlg_comp_pointAt]
  exact h.isCoCartesianEdge_forgetAlg_iff.1 he _

end IsMonoidalFibration

end Supplements

end
