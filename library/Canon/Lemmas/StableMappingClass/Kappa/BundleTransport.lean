/-
Kappa classes of bundles over one base.
-/
import Canon.Lemmas.StableMappingClass.Kappa.CochainPower
import Canon.Lemmas.StableMappingClass.Kappa.FibreNaturality
import Canon.Lemmas.StableMappingClass.Kappa.Integral

/-!
# Bundles over one base

A homomorphism of bundles over the identity of the base carries a transfer to a transfer, so it
carries the classes of the bundle with the pulled back Euler class to those of the other.

## Main results

* `StableMappingClass.map_hom_comp`, `StableMappingClass.IsKappaIntegral.push`
-/

open groupCohomology CategoryTheory

noncomputable section

namespace StableMappingClass

/-- Pulling back along a composite. -/
theorem map_hom_comp {k G H K : Type} [CommRing k] [Group G] [Group H] [Group K] (f : G →* H)
    (f' : H →* K) {n : ℕ} (a : groupCohomology (Rep.trivial k K k) n) :
    groupCohomology.map f (𝟙 (Rep.trivial k G k)) n
        (groupCohomology.map f' (𝟙 (Rep.trivial k H k)) n a) =
      groupCohomology.map (f'.comp f) (𝟙 (Rep.trivial k G k)) n a := by
  induction a using groupCohomology_induction_on with
  | h z =>
    obtain ⟨z₁, h₁, h₁x⟩ := map_π f' z
    obtain ⟨z₂, h₂, h₂x⟩ := map_π f z₁
    obtain ⟨z₃, h₃, h₃x⟩ := map_π (f'.comp f) z
    refine ((congrArg _ h₁).trans h₂).trans (Eq.trans ?_ h₃.symm)
    refine congrArg _ ((ModuleCat.mono_iff_injective (iCocycles _ n)).1 inferInstance (funext ?_))
    intro x
    rw [h₂x, h₁x, h₃x]
    rfl

/-- **A map of bundles over the base keeps the kappa classes.** -/
theorem IsKappaIntegral.push {G B B' : Type} [Group G] [Group B] [Group B'] {p : B →* G}
    {p' : B' →* G} {ψ : B' →* B} (hψ : p.comp ψ = p')
    {ev : groupCohomology (Rep.trivial ℚ B ℚ) 2} {g i : ℕ}
    {κ : groupCohomology (Rep.trivial ℚ G ℚ) (2 * i)}
    (h : IsKappaIntegral p' (groupCohomology.map ψ (𝟙 (Rep.trivial ℚ B' ℚ)) 2 ev) g i κ) :
    IsKappaIntegral p ev g i κ := by
  obtain ⟨T, ⟨hz, f', hf', hv⟩, hint⟩ := h
  have hψ' : p.comp ψ = (MonoidHom.id G).comp p' := hψ
  let T₀ : ∀ n, (Fin n → G) → FibreChain ℚ G B (n + 2) := fun n g =>
    pushChain (MonoidHom.id G) ψ (n + 2) (T n g)
  have hT₀ : IsTransfer p T₀ :=
    ⟨fun g => by rw [fibreBoundary_pushChain hψ', hint.1.1, map_zero], fun n g => by
      rw [fibreBoundary_pushChain hψ', hint.1.2, map_add, map_sum, pushChain_translate]
      simp only [map_smul, MonoidHom.id_apply]
      rfl⟩
  have hval : IsFibreValue p ev (T₀ 0 ![]) (2 - 2 * (g : ℚ)) := by
    obtain ⟨fv, rfl⟩ : ∃ fv, π _ 2 fv = ev := by
      induction ev using groupCohomology_induction_on with
      | h f => exact ⟨f, rfl⟩
    obtain ⟨z, hz', hzx⟩ := map_π ψ fv
    refine ⟨hT₀.1 _, fv, rfl, ?_⟩
    refine Eq.trans ?_ (IsFibreValue.unique ⟨hz, z, hz'.symm, rfl⟩ ⟨hz, f', hf', hv⟩)
    rw [chainEval_pushChain]
    exact congrArg (fun F => chainEval F _) (funext fun x => (hzx x).symm)
  obtain ⟨b, hb⟩ := hT₀.exists_isTransferIntegral (n := 2 * i) (cupPow ev i)
  suffices hbk : b = κ by exact ⟨T₀, hval, hbk ▸ hb⟩
  obtain ⟨-, fp, w, hfp, rfl, hw⟩ := hb
  obtain ⟨fp', hfp', hfp'x⟩ := map_π ψ fp
  refine IsTransferIntegral.unique ⟨hint.1, fp', w, ?_, rfl, fun x => ?_⟩ hint
  · rw [← hfp', hfp]
    exact map_cupPow ψ ev i
  · rw [hw, chainEval_pushChain]
    exact congrArg (fun F => chainEval F _) (funext fun y => (hfp'x y).symm)

end StableMappingClass
