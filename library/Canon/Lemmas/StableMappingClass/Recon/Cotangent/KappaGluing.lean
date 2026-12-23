/-
The classes `κ_j` under relabelling and gluing.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Kappa

/-!
# `κ_j` is additive under gluing

A point added to a curve with a node goes to one side.  So when push-forward by forgetting commutes
with gluing, one side at a time, the pullback of `κ_j` along a separating gluing is the sum of the
classes of the two sides, and along a non-separating one the class of the glued curve.

## Main definitions

* `StableMappingClass.Recon.glueSepLeft`, `glueSepRight`, `glueNonsepNew`: gluing with a new
  point on one side, which gets the last label.
* `StableMappingClass.Recon.RelabelFacts M`, `GluingBaseChange M`: the facts used.

## Main results

* `pullback_relabel_kappaClass`, `pullback_glueSep_kappaClass`, `pullback_glueNonsep_kappaClass`.
-/

open AlgebraicTopology ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1})

/-- A permutation of the points extended by fixing one more. -/
def extendPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  finSumFinEquiv.permCongr (σ.sumCongr (1 : Equiv.Perm (Fin 1)))

/-- The extension fixes the last point. -/
theorem extendPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendPerm σ (Fin.last n) = Fin.last n := by
  simpa [extendPerm, Equiv.permCongr_apply] using Fin.ext (by simp)

/-- The inverse extends to the inverse. -/
theorem extendPerm_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendPerm σ.symm = (extendPerm σ).symm := rfl

/-- The extension moves the other points by the permutation. -/
theorem extendPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPerm σ i.castSucc = (σ i).castSucc := by
  simpa [extendPerm, Equiv.permCongr_apply] using Fin.ext (by simp)

/-- Separating gluing with a new point on the first curve. -/
def glueSepLeft {g n g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) :
    C(M.space g₁ (n₁ + 2) × M.space g₂ (n₂ + 1), M.space g (n + 1)) :=
  (M.relabel (Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last n))⁻¹).hom.comp
    ((M.glueSep (n₁ := n₁ + 1) (n₂ := n₂) h (by omega)).hom.comp
      ((M.relabel (g := g₁) (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))).hom.prodMap
        (ContinuousMap.id _)))

/-- Separating gluing with a new point on the second curve. -/
def glueSepRight {g n g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) :
    C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2), M.space g (n + 1)) :=
  (M.glueSep (n₁ := n₁) (n₂ := n₂ + 1) h (by omega)).hom.comp
    ((ContinuousMap.id _).prodMap
      (M.relabel (g := g₂) (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom)

/-- Non-separating gluing with a new point. -/
def glueNonsepNew {g g' n : ℕ} (h : g' + 1 = g) : C(M.space g' (n + 3), M.space g (n + 1)) :=
  (M.glueNonsep (n := n + 1) h).hom.comp
    (M.relabel (g := g') (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)))).hom

/-- **The facts about relabelling**: it keeps the integrals and commutes with forgetting. -/
structure RelabelFacts : Prop where
  /-- The integral of a relabelled class. -/
  integral_relabel : ∀ (g n : ℕ), 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n))
    (x : ComplexCohomology (M.space g n)),
      M.integral g n (ComplexCohomology.pullback (M.relabel (g := g) σ).hom x) = M.integral g n x
  /-- Forgetting commutes with relabelling the points which stay. -/
  forget_relabel : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n)),
    (M.forget h).comp (M.relabel (g := g) (extendPerm σ)).hom =
      (M.relabel (g := g) σ).hom.comp (M.forget h)

/-- **Push-forward by forgetting commutes with gluing**, for a class which on each side is pulled
back from the curve with the new point. -/
structure GluingBaseChange : Prop where
  /-- Separating gluing. -/
  glueSep : ∀ (g n g₁ n₁ g₂ n₂ : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (hs : 2 < 2 * g + n)
    (hs₁ : 2 < 2 * g₁ + (n₁ + 1)) (hs₂ : 2 < 2 * g₂ + (n₂ + 1))
    (α : ComplexCohomology (M.space g (n + 1))) (β : ComplexCohomology (M.space g n))
    (a₁ : ComplexCohomology (M.space g₁ (n₁ + 2))) (b₁ : ComplexCohomology (M.space g₁ (n₁ + 1)))
    (a₂ : ComplexCohomology (M.space g₂ (n₂ + 2))) (b₂ : ComplexCohomology (M.space g₂ (n₂ + 1))),
      IsPushforward (M.forget hs) (M.integral g (n + 1)) (M.integral g n) α β →
      IsPushforward (M.forget hs₁) (M.integral g₁ (n₁ + 2)) (M.integral g₁ (n₁ + 1)) a₁ b₁ →
      IsPushforward (M.forget hs₂) (M.integral g₂ (n₂ + 2)) (M.integral g₂ (n₂ + 1)) a₂ b₂ →
      ComplexCohomology.pullback (glueSepLeft M h h') α =
        ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 2) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 2)))
          a₁ →
      ComplexCohomology.pullback (glueSepRight M h h') α =
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2), M.space g₂ (n₂ + 2)))
          a₂ →
      ComplexCohomology.pullback (M.glueSep h h').hom β =
        ComplexCohomology.pullback
            (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
            b₁ +
          ComplexCohomology.pullback
            (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
            b₂
  /-- Non-separating gluing. -/
  glueNonsep : ∀ (g g' n : ℕ) (h : g' + 1 = g) (hs : 2 < 2 * g + n)
    (hs' : 2 < 2 * g' + (n + 2)) (α : ComplexCohomology (M.space g (n + 1)))
    (β : ComplexCohomology (M.space g n)),
      IsPushforward (M.forget hs) (M.integral g (n + 1)) (M.integral g n) α β →
        IsPushforward (M.forget hs') (M.integral g' (n + 3)) (M.integral g' (n + 2))
          (ComplexCohomology.pullback (glueNonsepNew M h) α)
          (ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom β)

variable {M}

/-- The class at the new point on the first curve. -/
theorem pullback_glueSepLeft_psiClass_last (hF : PsiGluingFacts M) {g n g₁ n₁ g₂ n₂ : ℕ}
    (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (hs₁ : 2 < 2 * g₁ + (n₁ + 1))
    (hs₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    ComplexCohomology.pullback (glueSepLeft M h h') (M.psiClass (Fin.last n)) =
      ComplexCohomology.pullback
        (ContinuousMap.fst : C(M.space g₁ (n₁ + 2) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 2)))
        (M.psiClass (Fin.last (n₁ + 1))) := by
  have hs : 2 < 2 * g + (n + 1) := by omega
  rw [glueSepLeft, ← singularCohomologyRingMap_map, ← singularCohomologyRingMap_map,
    hF.relabel g (n + 1) hs, ← Equiv.Perm.inv_def, inv_inv,
    Fin.cycleIcc_of_last (Fin.le_last _)]
  have e := hF.glueSep_left g (n + 1) g₁ (n₁ + 1) g₂ n₂ h (by omega) (by omega) hs₂ (Fin.last n₁)
  rw [show (⟨n₁, by omega⟩ : Fin (n + 1)) =
    Fin.cast (show n₁ + 1 + n₂ = n + 1 by omega) (Fin.castAdd n₂ (Fin.last n₁)) from rfl, e,
    singularCohomologyRingMap_map]
  conv_rhs => rw [show M.psiClass (g := g₁) (Fin.last (n₁ + 1)) =
    ComplexCohomology.pullback
      (M.relabel (g := g₁) (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))).hom
      (M.psiClass (Fin.last n₁).castSucc) by
        rw [hF.relabel g₁ (n₁ + 2) (by omega), Equiv.symm_swap, Equiv.swap_apply_left]]
  rw [singularCohomologyRingMap_map]
  rfl

/-- The class at the new point on the second curve. -/
theorem pullback_glueSepRight_psiClass_last (hF : PsiGluingFacts M) {g n g₁ n₁ g₂ n₂ : ℕ}
    (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (hs₁ : 2 < 2 * g₁ + (n₁ + 1))
    (hs₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    ComplexCohomology.pullback (glueSepRight M h h') (M.psiClass (Fin.last n)) =
      ComplexCohomology.pullback
        (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2), M.space g₂ (n₂ + 2)))
        (M.psiClass (Fin.last (n₂ + 1))) := by
  have e := hF.glueSep_right g (n + 1) g₁ n₁ g₂ (n₂ + 1) h (by omega) hs₁ (by omega) (Fin.last n₂)
  rw [glueSepRight, ← singularCohomologyRingMap_map, show Fin.last n =
    Fin.cast (show n₁ + (n₂ + 1) = n + 1 by omega) (Fin.natAdd n₁ (Fin.last n₂)) from
      Fin.ext (by simp; omega), e, singularCohomologyRingMap_map]
  conv_rhs => rw [show M.psiClass (g := g₂) (Fin.last (n₂ + 1)) =
    ComplexCohomology.pullback
      (M.relabel (g := g₂) (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom
      (M.psiClass (Fin.last n₂).castSucc) by
        rw [hF.relabel g₂ (n₂ + 2) (by omega), Equiv.symm_swap, Equiv.swap_apply_left]]
  rw [singularCohomologyRingMap_map]
  rfl

/-- The class at the new point beside a non-separating node. -/
theorem pullback_glueNonsepNew_psiClass_last (hF : PsiGluingFacts M) {g g' n : ℕ}
    (h : g' + 1 = g) (hs' : 2 < 2 * g' + (n + 2)) :
    ComplexCohomology.pullback (glueNonsepNew M h) (M.psiClass (Fin.last n)) =
      M.psiClass (Fin.last (n + 2)) := by
  rw [glueNonsepNew, ← singularCohomologyRingMap_map,
    hF.glueNonsep g g' (n + 1) h (by omega), hF.relabel g' (n + 3) (by omega)]
  congr 1
  rw [Equiv.symm_apply_eq, Fin.cycleIcc_of_last (Fin.le_last _)]

variable (hpush : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1))),
    ∃ β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β)
  (hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
    (∀ c, M.integral g n (a * c) = 0) → a = 0)

include hpush in
/-- **`κ_j` is additive under separating gluing.** -/
theorem pullback_glueSep_kappaClass (hF : PsiGluingFacts M) (hB : GluingBaseChange M) (j : ℕ)
    {g n g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (hs₁ : 2 < 2 * g₁ + (n₁ + 1)) (hs₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    ComplexCohomology.pullback (M.glueSep h h').hom (kappaClass M j g n) =
      ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
          (kappaClass M j g₁ (n₁ + 1)) +
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
          (kappaClass M j g₂ (n₂ + 1)) := by
  refine hB.glueSep g n g₁ n₁ g₂ n₂ h h' (by omega) hs₁ hs₂ _ _ _ _ _ _
    (isPushforward_kappaClass (j := j) M _ (hpush g n (by omega) _))
    (isPushforward_kappaClass (j := j) M hs₁ (hpush _ _ hs₁ _))
    (isPushforward_kappaClass (j := j) M hs₂ (hpush _ _ hs₂ _)) ?_ ?_
  · rw [map_pow, pullback_glueSepLeft_psiClass_last hF h h' hs₁ hs₂, map_pow]
  · rw [map_pow, pullback_glueSepRight_psiClass_last hF h h' hs₁ hs₂, map_pow]

include hpush hpair in
/-- **`κ_j` pulls back to itself along non-separating gluing.** -/
theorem pullback_glueNonsep_kappaClass (hF : PsiGluingFacts M) (hB : GluingBaseChange M) (j : ℕ)
    {g g' n : ℕ} (h : g' + 1 = g) (hs' : 2 < 2 * g' + (n + 2)) :
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (kappaClass M j g n) =
      kappaClass M j g' (n + 2) := by
  refine eq_kappaClass M hs' (hpair _ _ hs') ?_
  have e := hB.glueNonsep g g' n h (by omega) hs' _ _
    (isPushforward_kappaClass (j := j) M _ (hpush g n (by omega) _))
  rwa [map_pow, pullback_glueNonsepNew_psiClass_last hF h hs'] at e

include hpush hpair in
/-- **`κ_j` is invariant under relabelling.** -/
theorem pullback_relabel_kappaClass (hF : PsiGluingFacts M) (hR : RelabelFacts M) (j : ℕ)
    {g n : ℕ} (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n)) :
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (kappaClass M j g n) =
      kappaClass M j g n := by
  refine eq_kappaClass M h (hpair _ _ h) fun γ => ?_
  have hc : ∀ (m : ℕ) (τ : Equiv.Perm (Fin m)) (x : ComplexCohomology (M.space g m)),
      ComplexCohomology.pullback (M.relabel (g := g) τ).hom
        (ComplexCohomology.pullback (M.relabel (g := g) τ.symm).hom x) = x := fun m τ x => by
    rw [singularCohomologyRingMap_map, ← TopCat.hom_comp, ← M.relabel_mul, ← Equiv.Perm.inv_def,
      inv_mul_cancel, M.relabel_one, TopCat.hom_id, singularCohomologyRingMap_id]
    rfl
  conv_lhs => rw [← hc n σ γ, ← map_mul, hR.integral_relabel g n h σ,
    isPushforward_kappaClass (j := j) M h (hpush g n h _)]
  rw [singularCohomologyRingMap_map, ← hR.forget_relabel g n h, ← singularCohomologyRingMap_map]
  conv_lhs => rw [← hR.integral_relabel g (n + 1) (by omega) (extendPerm σ), map_mul, map_pow,
    hF.relabel g (n + 1) (by omega), ← extendPerm_symm, extendPerm_last, extendPerm_symm, hc]

end StableMappingClass.Recon
