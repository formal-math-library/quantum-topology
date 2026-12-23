import Canon.Lemmas.Soergel.Yified.BasepointSplit
import Canon.Lemmas.Soergel.Yified.TautologicalQuotient
import Canon.Lemmas.Soergel.Yified.TautologicalRel

/-!
# Invariance of reduced homology with the tautological operators

Over a `ℚ`-algebra, when two braid words that close to knots have isomorphic y-ified homologies
with `x`, `y`, `θ` and the tautological operators, their reduced homologies with the descended
operators are isomorphic after the same shift of the three gradings: reduced homology is the
image of the exterior generator of the base point on the quotient by `x` and `y`.

## Main results

* `Soergel.exists_reducedEquiv_of_tautologicalRel`.
-/

noncomputable section

namespace Soergel

section Restriction

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- An isomorphism of two doubles that intertwines the maps `(w₁, w₂) ↦ (0, w₁)` restricts to
the second copies. -/
theorem exists_equiv_of_prod (e : (A × A) ≃ₗ[R] (B × B))
    (he : ∀ w, e (0, w.1) = (0, (e w).1)) : ∃ g : A ≃ₗ[R] B, ∀ a, e (0, a) = (0, g a) := by
  have h₁ : ∀ a, e (0, a) = (0, (e (0, a)).2) := fun a =>
    Prod.ext (congrArg Prod.fst (he (a, 0)) :) rfl
  have h₂ : ∀ b, e.symm (0, b) = (0, (e.symm (0, b)).2) := fun b => by
    have h := congrArg e.symm (he (e.symm (b, 0)))
    rw [e.symm_apply_apply, e.apply_symm_apply] at h
    exact Prod.ext (congrArg Prod.fst h.symm :) rfl
  refine ⟨LinearEquiv.ofLinearMap (LinearMap.snd R B B ∘ₗ e.toLinearMap ∘ₗ LinearMap.inr R A A)
    (LinearMap.snd R A A ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.inr R B B) ?_ ?_, h₁⟩
  · refine LinearMap.ext fun b => ?_
    show (e (0, (e.symm (0, b)).2)).2 = b
    rw [← h₂, e.apply_symm_apply]
  · refine LinearMap.ext fun a => ?_
    show (e.symm (0, (e (0, a)).2)).2 = a
    rw [← h₁, e.symm_apply_apply]

/-- Two graded modules with surjections onto doubles that intertwine operators `θ` with
`(w₁, w₂) ↦ (0, w₁)`: an isomorphism of the modules that matches the kernels restricts to the
second copies. -/
theorem exists_equiv_of_surjective_prod {H H' : Type*} [AddCommGroup H] [Module R H]
    [AddCommGroup H'] [Module R H'] (φ : H →ₗ[R] A × A) (φ' : H' →ₗ[R] B × B)
    (hφ : Function.Surjective φ) (hφ' : Function.Surjective φ') (e : H ≃ₗ[R] H')
    (hker : (LinearMap.ker φ).map e.toLinearMap = LinearMap.ker φ')
    {θ : Module.End R H} {θ' : Module.End R H'} (hθ : ∀ z, φ (θ z) = (0, (φ z).1))
    (hθ' : ∀ z, φ' (θ' z) = (0, (φ' z).1)) (heθ : ∀ z, e (θ z) = θ' (e z)) :
    ∃ g : A ≃ₗ[R] B,
      (∀ (F : Module.End R H) (F' : Module.End R H') (G : Module.End R A) (G' : Module.End R B),
        (∀ z, φ (F z) = (G (φ z).1, G (φ z).2)) →
        (∀ z, φ' (F' z) = (G' (φ' z).1, G' (φ' z).2)) → (∀ z, e (F z) = F' (e z)) →
          ∀ w, g (G w) = G' (g w)) ∧
      ∀ (P : Submodule R H) (P' : Submodule R H') (Q₁ Q₂ : Submodule R A) (Q₁' Q₂' : Submodule R B),
        P.map φ = Q₁.prod Q₂ → P'.map φ' = Q₁'.prod Q₂' → P.map e.toLinearMap = P' →
          Q₂.map g.toLinearMap = Q₂' := by
  let E := (φ.quotKerEquivOfSurjective hφ).symm.trans
    ((Submodule.Quotient.equiv _ _ e hker).trans (φ'.quotKerEquivOfSurjective hφ'))
  have hE : ∀ z, E (φ z) = φ' (e z) := fun z => by
    show φ'.quotKerEquivOfSurjective hφ' (Submodule.Quotient.equiv _ _ e hker
      ((φ.quotKerEquivOfSurjective hφ).symm (φ z))) = _
    rw [show (φ.quotKerEquivOfSurjective hφ).symm (φ z) = Submodule.Quotient.mk z from
      (LinearEquiv.symm_apply_eq _).mpr rfl]
    rfl
  obtain ⟨g, hg⟩ := exists_equiv_of_prod E fun w => by
    obtain ⟨z, rfl⟩ := hφ w
    rw [← hθ, hE, hE, heθ, hθ']
  have hEP : ∀ (P : Submodule R H) (P' : Submodule R H'), P.map e.toLinearMap = P' →
      (P.map φ).map E.toLinearMap = P'.map φ' := fun P P' heP => by
    rw [← heP, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (fun f => Submodule.map f P) (LinearMap.ext hE)
  refine ⟨g, fun F F' G G' hF hF' heF w => ?_, fun P P' Q₁ Q₂ Q₁' Q₂' hP hP' heP =>
    le_antisymm ?_ ?_⟩
  · obtain ⟨z, hz⟩ := hφ (0, w)
    have h : E (φ (F z)) = φ' (F' (e z)) := by rw [hE, heF]
    rw [hF, hF', ← hE, hz, map_zero, hg, hg] at h
    exact congrArg Prod.snd h
  all_goals replace hEP := hEP P P' heP
  all_goals rw [hP, hP'] at hEP
  · rintro _ ⟨w, hw, rfl⟩
    have h : E (0, w) ∈ Q₁'.prod Q₂' := hEP.le ⟨_, ⟨zero_mem _, hw⟩, rfl⟩
    rw [hg] at h
    exact h.2
  · intro w hw
    obtain ⟨v, hv, hvw⟩ := hEP.ge (show ((0, w) : B × B) ∈ Q₁'.prod Q₂' from ⟨zero_mem _, hw⟩)
    obtain rfl : v = (0, g.symm w) := E.injective (hvw.trans (by rw [hg, g.apply_symm_apply]))
    exact ⟨g.symm w, hv.2, g.apply_symm_apply w⟩

end Restriction

open BimoduleComplex in
/-- Reduced homology with the operators `F l` for `2 ≤ l` depends only on the y-ified homology
with the variables and the tautological operators. -/
theorem exists_reducedEquiv_of_tautologicalRel (k : Type) [CommRing k] [Algebra ℚ k] {ι : Type}
    (x y : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) (h : TautologicalRel k x y)
    (r : Fin x.1) (hσ : ∀ i, (Braid.BraidGroup.toPerm x.1
      (Braid.BraidGroup.mk x.1 (FreeGroup.mk x.2.1)))⁻¹.SameCycle r i)
    (r' : Fin y.1) (hσ' : ∀ i, (Braid.BraidGroup.toPerm y.1
      (Braid.BraidGroup.mk y.1 (FreeGroup.mk y.2.1)))⁻¹.SameCycle r' i) :
    ∃ (Δa Δj Δb : ℤ) (e : (rouquierEH k x.1 x.2.1).BasepointHomology (Finset.univ.erase r) r ≃ₗ[k]
        (rouquierEH k y.1 y.2.1).BasepointHomology (Finset.univ.erase r') r'),
      (∀ (l : ℕ) (hl : 2 ≤ l) z,
        e ((rouquierAction k x.1 x.2.1).basepointClass r (Finset.Subset.refl _) hσ l hl z) =
          (rouquierAction k y.1 y.2.1).basepointClass r' (Finset.Subset.refl _) hσ' l hl (e z)) ∧
      (∀ a j b : ℤ, ((rouquierEH k x.1 x.2.1).basepointPiece (Finset.univ.erase r) r a j b).map
          e.toLinearMap = (rouquierEH k y.1 y.2.1).basepointPiece (Finset.univ.erase r') r'
            (a + Δa) (j + Δj) (b + Δb)) ∧
      IsMarkovShift x y Δa Δj Δb := by
  obtain ⟨Δa, Δj, Δb, e, hshift, hpiece, hx, hy, hθ, hF⟩ := h.2 r hσ r' hσ'
  let T := rouquierAction k x.1 x.2.1
  let T' := rouquierAction k y.1 y.2.1
  obtain ⟨p, hp, hpF, hpθ⟩ := exists_quotientEquiv_basepointHomology_rouquier (k := k)
    x.1 x.2.1 r hσ
  obtain ⟨p', hp', hpF', hpθ'⟩ := exists_quotientEquiv_basepointHomology_rouquier (k := k)
    y.1 y.2.1 r' hσ'
  obtain ⟨q, hq, hqG, hqθ⟩ := T.exists_basepointHomologyEquiv_prod hσ
  obtain ⟨q', hq', hqG', hqθ'⟩ := T'.exists_basepointHomologyEquiv_prod hσ'
  let J := LinearMap.range (T.xAct r) ⊔ LinearMap.range (T.yAct (Quotient.mk _ r))
  let J' := LinearMap.range (T'.xAct r') ⊔ LinearMap.range (T'.yAct (Quotient.mk _ r'))
  have hrange : ∀ {f : Module.End k T.YifiedHomology} {g : Module.End k T'.YifiedHomology},
      e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap →
        (LinearMap.range f).map e.toLinearMap = LinearMap.range g := fun hfg => by
    rw [← LinearMap.range_comp, hfg, LinearMap.range_comp_of_range_eq_top _ e.range]
  have hJ : J.map e.toLinearMap = J' := by
    rw [Submodule.map_sup, hrange hx, hrange hy]
  let φ := q.toLinearMap ∘ₗ p.toLinearMap ∘ₗ J.mkQ
  let φ' := q'.toLinearMap ∘ₗ p'.toLinearMap ∘ₗ J'.mkQ
  have hs : Function.Surjective φ := q.surjective.comp (p.surjective.comp J.mkQ_surjective)
  have hs' : Function.Surjective φ' := q'.surjective.comp (p'.surjective.comp J'.mkQ_surjective)
  have hk : LinearMap.ker φ = J := by
    simp only [φ, LinearEquiv.ker_comp, Submodule.ker_mkQ]
  have hk' : LinearMap.ker φ' = J' := by
    simp only [φ', LinearEquiv.ker_comp, Submodule.ker_mkQ]
  obtain ⟨g, hgG, hgP⟩ := exists_equiv_of_surjective_prod φ φ' hs hs' e (by rw [hk, hk', hJ])
    (θ := T.thetaAct r) (θ' := T'.thetaAct r')
    (fun z => (congrArg q (hpθ z)).trans (hqθ _))
    (fun z => (congrArg q' (hpθ' z)).trans (hqθ' _)) (LinearMap.congr_fun hθ)
  refine ⟨Δa, Δj, Δb, g, fun l hl z => ?_, fun a j b => ?_, hshift⟩
  · exact hgG _ _ _ _ (fun z => (congrArg q (hpF l hl z)).trans (hqG l hl _))
      (fun z => (congrArg q' (hpF' l hl z)).trans (hqG' l hl _)) (LinearMap.congr_fun (hF l)) z
  · have h₁ : (T.homologyPiece (a - 2) (j + 1) b).map φ =
        ((rouquierEH k x.1 x.2.1).basepointPiece Finset.univ r (a - 2) (j + 1) b).map
          q.toLinearMap := by
      rw [Submodule.map_comp, Submodule.map_comp, hp]
    have h₂ : (T'.homologyPiece (a + Δa - 2) (j + Δj + 1) (b + Δb)).map φ' =
        ((rouquierEH k y.1 y.2.1).basepointPiece Finset.univ r' (a + Δa - 2) (j + Δj + 1)
          (b + Δb)).map q'.toLinearMap := by
      rw [Submodule.map_comp, Submodule.map_comp, hp']
    rw [hq, show a - 2 + 2 = a by ring, show j + 1 - 1 = j by ring] at h₁
    rw [hq', show a + Δa - 2 + 2 = a + Δa by ring, show j + Δj + 1 - 1 = j + Δj by ring] at h₂
    refine hgP _ _ _ _ _ _ h₁ h₂ ?_
    rw [hpiece, show a - 2 + Δa = a + Δa - 2 by ring, show j + 1 + Δj = j + Δj + 1 by ring]

end Soergel
