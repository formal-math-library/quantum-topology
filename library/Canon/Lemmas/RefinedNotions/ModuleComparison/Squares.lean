import Canon.Lemmas.RefinedNotions.ModuleComparison.Components

/-!
# Squares of coCartesian edges in a family

## Main results

* `RefinedNotions.exists_coCartesian_square`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions

variable {X M S T : SSet.{u}} [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}}

/-- **Squares of coCartesian edges**: an edge that moves in the base alone followed by one that
moves the positions alone is one that moves the positions followed by one that moves in the
base. -/
theorem exists_coCartesian_square (hp : IsCoCartesianFibration p) {f : S _⦋1⦌} {α : NFin.{u} _⦋1⦌}
    {e b : X _⦋1⦌} (he : IsCoCartesianEdge p e) (hb : IsCoCartesianEdge p b)
    (heb : X.δ 0 e = X.δ 1 b) (hpe : p.app _ e = (f, NFin.{u}.σ 0 (NFin.{u}.δ 1 α)))
    (hpb : p.app _ b = (S.σ 0 (S.δ 0 f), α)) :
    ∃ t t' : X _⦋2⦌, X.δ 2 t = e ∧ X.δ 0 t = b ∧ X.δ 1 t' = X.δ 1 t ∧
      IsCoCartesianEdge p (X.δ 2 t') ∧ p.app _ (X.δ 2 t') = (S.σ 0 (S.δ 1 f), α) ∧
        IsCoCartesianEdge p (X.δ 0 t') ∧
          p.app _ (X.δ 0 t') = (f, NFin.{u}.σ 0 (NFin.{u}.δ 0 α)) := by
  have := hp.1
  have := quasicategory_tensor_NFin S
  have hσ₀ {Z : SSet.{u}} (z : Z _⦋1⦌) : Z.δ 2 (Z.σ 0 z) = Z.σ 0 (Z.δ 1 z) :=
    δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) z
  have hσ₁ {Z : SSet.{u}} (z : Z _⦋1⦌) : Z.δ 0 (Z.σ 1 z) = Z.σ 0 (Z.δ 0 z) :=
    δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl z
  obtain ⟨t, ht₂, ht₀, htp⟩ := exists_triangle_over p e b heb (S.σ 1 f, NFin.{u}.σ 0 α)
    (.trans (congrArg₂ Prod.mk (δ_comp_σ_succ_apply 1 f) (hσ₀ α)) hpe.symm)
    (.trans (congrArg₂ Prod.mk (hσ₁ f) (δ_comp_σ_self_apply 0 α)) hpb.symm)
  have ht₁ : p.app _ (X.δ 1 t) = (f, α) := by
    rw [δ_naturality_apply, htp]
    exact congrArg₂ Prod.mk (δ_comp_σ_self_apply 1 f) (δ_comp_σ_succ_apply 0 α)
  obtain ⟨a, ha₁, hap, ha⟩ := hp.2 (X.δ 1 (X.δ 1 t)) (S.σ 0 (S.δ 1 f), α) (by
    rw [δ_naturality_apply, ht₁]
    exact congrArg₂ Prod.mk (δ_comp_σ_succ_apply 0 (S.δ 1 f)) rfl)
  obtain ⟨t', ht'₂, ht'₁, ht'p⟩ := ha.exists_two_simplex (X.δ 1 t) ha₁.symm
    (S.σ 0 f, NFin.{u}.σ 1 α)
    (.trans (congrArg₂ Prod.mk (hσ₀ f) (δ_comp_σ_succ_apply 1 α)) hap.symm)
    (.trans (congrArg₂ Prod.mk (δ_comp_σ_succ_apply 0 f) (δ_comp_σ_self_apply 1 α)) ht₁.symm)
  have h₁ : IsCoCartesianEdge p (X.δ 1 t) :=
    IsCoCartesianEdge.long_of_triangle hp.1 t (ht₂.symm ▸ he) (ht₀.symm ▸ hb)
  refine ⟨t, t', ht₂, ht₀, ht'₁, ht'₂.symm ▸ ha, ht'₂.symm ▸ hap,
    IsCoCartesianEdge.second_of_triangle hp.1 t' (ht'₂.symm ▸ ha) (ht'₁.symm ▸ h₁), ?_⟩
  rw [δ_naturality_apply, ht'p]
  exact congrArg₂ Prod.mk (δ_comp_σ_self_apply 0 f) (hσ₁ α)

variable [Quasicategory T] {r : M ⟶ T ⊗ NFin.{u}} {φ : S ⟶ T} {Ψ : X ⟶ M}

/-- A map of families keeps the coCartesian edges over `f` at several positions if it keeps those
at one position and the projections to the positions. -/
theorem isCoCartesianEdge_app_of_one (hp : IsCoCartesianFibration p) (hr : IsCoCartesianFamily r)
    (hΨ : Ψ ≫ r = p ≫ φ ▷ NFin.{u}) {f : S _⦋1⦌}
    (hi : ∀ (s : S _⦋0⦌) (n : ℕ) (i : Fin n) (e : X _⦋1⦌),
      p.app _ e = (S.σ 0 s, (NFin.rho n i).edge) → IsCoCartesianEdge p e →
        IsCoCartesianEdge r (Ψ.app _ e))
    (h₁ : ∀ e : X _⦋1⦌, p.app _ e = (f, NFin.{u}.σ 0 (NFin.pt 1)) → IsCoCartesianEdge p e →
      IsCoCartesianEdge r (Ψ.app _ e))
    {n : ℕ} {e : X _⦋1⦌} (he : p.app _ e = (f, NFin.{u}.σ 0 (NFin.pt n)))
    (hec : IsCoCartesianEdge p e) : IsCoCartesianEdge r (Ψ.app _ e) := by
  have := quasicategory_tensor_NFin T
  have hΨ' : ∀ {m} (x : X _⦋m⦌), r.app _ (Ψ.app _ x) = (φ.app _ (p.app _ x).1, (p.app _ x).2) :=
    fun x => congrArg (fun ψ => ψ.app _ x) hΨ
  have he₀ : p.app _ (X.δ 0 e) = (S.δ 0 f, NFin.pt n) := by
    rw [δ_naturality_apply, he]
    exact congrArg₂ Prod.mk rfl (δ_comp_σ_self_apply 0 (NFin.pt n))
  refine isCoCartesianEdge_of_components hr (s := φ.app _ (S.δ 0 f)) (n := n) (by
    rw [← δ_naturality_apply, hΨ', he₀]) fun i => ?_
  obtain ⟨b, hb₁, hbp, hb⟩ := hp.2 (X.δ 0 e) (S.σ 0 (S.δ 0 f), (NFin.rho n i).edge) (by
    rw [he₀]
    exact congrArg₂ Prod.mk (δ_comp_σ_succ_apply 0 (S.δ 0 f)) (NFin.rho n i).src_eq)
  obtain ⟨t, t', ht₂, ht₀, ht₁, ha, hap, hc, hcp⟩ := exists_coCartesian_square hp hec hb hb₁.symm
    (he.trans (congrArg (fun z => (f, NFin.{u}.σ 0 z)) (NFin.rho n i).src_eq.symm)) hbp
  refine ⟨Ψ.app _ t, ?_, ?_, ?_, ?_⟩
  · rw [← δ_naturality_apply, ht₂]
  · rw [← δ_naturality_apply, ht₀, hΨ', hbp, σ_naturality_apply]
  · rw [← δ_naturality_apply, ht₀]
    exact hi _ n i b hbp hb
  · rw [← δ_naturality_apply, ← ht₁, δ_naturality_apply]
    refine IsCoCartesianEdge.long_of_triangle hr.1.1 (Ψ.app _ t') ?_ ?_
    · rw [← δ_naturality_apply]
      exact hi _ n i _ hap ha
    · rw [← δ_naturality_apply]
      exact h₁ _ (hcp.trans (congrArg (fun z => (f, NFin.{u}.σ 0 z)) (NFin.rho n i).tgt_eq)) hc

/-- A map of families keeps the coCartesian edges that move the positions alone and start at the
target of a coCartesian edge over `f`, if it keeps those over `f` and those before it. -/
theorem isCoCartesianEdge_app_of_source (hp : IsCoCartesianFibration p)
    (hr : IsCoCartesianFibration r) {f : S _⦋1⦌}
    (hf : ∀ (n : ℕ) (e : X _⦋1⦌), p.app _ e = (f, NFin.{u}.σ 0 (NFin.pt n)) →
      IsCoCartesianEdge p e → IsCoCartesianEdge r (Ψ.app _ e))
    {α : NFin.{u} _⦋1⦌} (hα : ∀ e : X _⦋1⦌, p.app _ e = (S.σ 0 (S.δ 1 f), α) →
      IsCoCartesianEdge p e → IsCoCartesianEdge r (Ψ.app _ e))
    {e b : X _⦋1⦌} (he : IsCoCartesianEdge p e) (hb : IsCoCartesianEdge p b)
    (heb : X.δ 0 e = X.δ 1 b) (hpe : p.app _ e = (f, NFin.{u}.σ 0 (NFin.{u}.δ 1 α)))
    (hpb : p.app _ b = (S.σ 0 (S.δ 0 f), α)) : IsCoCartesianEdge r (Ψ.app _ b) := by
  have := quasicategory_tensor_NFin T
  have hn : ∀ z : NFin.{u} _⦋0⦌, ∃ n, z = NFin.pt n :=
    fun z => ⟨_, (nerveEquiv.symm_apply_apply z).symm⟩
  obtain ⟨m, hm⟩ := hn (NFin.{u}.δ 1 α)
  obtain ⟨n, hn⟩ := hn (NFin.{u}.δ 0 α)
  obtain ⟨t, t', ht₂, ht₀, ht₁, ha, hap, hc, hcp⟩ := exists_coCartesian_square hp he hb heb hpe hpb
  have h := IsCoCartesianEdge.second_of_triangle hr.1 (Ψ.app _ t)
    (by
      rw [← δ_naturality_apply, ht₂]
      exact hf m e (hm ▸ hpe) he)
    (by
      rw [← δ_naturality_apply, ← ht₁, δ_naturality_apply]
      refine IsCoCartesianEdge.long_of_triangle hr.1 (Ψ.app _ t') ?_ ?_
      · rw [← δ_naturality_apply]
        exact hα _ hap ha
      · rw [← δ_naturality_apply]
        exact hf n _ (hn ▸ hcp) hc)
  rwa [← δ_naturality_apply, ht₀] at h

end RefinedNotions
