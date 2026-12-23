import Canon.Lemmas.RefinedNotions.ModuleComparison.Restriction
import Canon.Lemmas.RefinedNotions.ModuleComparison.Underlying

/-!
# The modules and algebras given by the restriction of a family

Let the objects of a family be turned into modules in one member by restriction to this member.

## Main results

* `RefinedNotions.IsModuleComparison.exists_isCartesianEdge_forget`
* `RefinedNotions.IsModuleComparison.exists_algebraSection`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions.IsModuleComparison

variable {X S : SSet.{u}} {p : X ⟶ S ⊗ NFin.{u}} {s₀ : S _⦋0⦌}
  {R : X ⟶ (fibre (p ≫ fst S NFin.{u}) s₀ : SSet.{u})} {ρ : X ⊗ Δ[1] ⟶ X} {U : S ⊗ NFin.{u} ⟶ X}
  {Φ : S ⟶ (operadAlgebras (𝟙 NFin.{u}) (familyFibreProj p s₀) : SSet.{u})}
  {Ψ : X ⟶ commutativeModules (familyFibreProj p s₀)}
  {Γ : (matchedPairs (p ≫ snd _ _) semiInertArrows.source : SSet.{u}) ⊗ Δ[1] ⟶ X}

/-- The underlying object of the module of `x` is the restriction of `x`, position by position. -/
theorem exists_isCartesianEdge_forget [Quasicategory S]
    (h : IsModuleComparison p U (familyFibreProj p s₀) R Φ Ψ Γ) (hp : InnerFibration p)
    (hρ : IsFibreRestriction p s₀ R ρ) (x : X _⦋0⦌) :
    ∃ e : Edge ((commutativeModules.forget (familyFibreProj p s₀)).app _ (Ψ.app _ x)).1 x,
      SSet.IsCartesianEdge p e.edge ∧ (p.app _ e.edge).2 = NFin.{u}.σ 0 (p.app _ x).2 := by
  have := quasicategory_tensor_NFin S
  have := hp
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨c, hc⟩ : ∃ c, SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ atIdentity Γ) = c :=
    ⟨_, rfl⟩
  have hcp : p.app _ c = (S ⊗ NFin.{u}).σ 0 (p.app _ x) := hc ▸ h.app_atIdentity x
  have hc₁ : X.δ 1 c = x := hc ▸ (δ_one_component (atIdentity Γ) x).trans
    (congrArg (fun φ => φ.app _ x) h.ι₀_atIdentity)
  have hc₀ : X.δ 0 c = (ι₁ ≫ atIdentity Γ).app _ x := hc ▸ δ_zero_component (atIdentity Γ) x
  obtain ⟨I⟩ := (hc ▸ h.isCoCartesianEdge_atIdentity x).invStruct_of_degenerate hcp
  have hI : IsInvertibleEdge (Edge.mk' c) := ⟨_, _, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  obtain ⟨-, l, -, τ, -, hτ⟩ := exists_inverses_over p hI hcp
  have hlp : p.app _ l.edge = (S ⊗ NFin.{u}).σ 0 (p.app _ x) := by
    rw [← τ.d₂, δ_naturality_apply, hτ]
    exact (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
      (congrArg _ (δ_comp_σ_succ_apply 0 _))
  obtain ⟨r, hr⟩ : ∃ r, SSet.yonedaEquiv (lift (SSet.const (X.δ 0 c)) (𝟙 Δ[1]) ≫ ρ) = r := ⟨_, rfl⟩
  have hr₀ : X.δ 0 r = X.δ 0 c := hr ▸ (δ_zero_component ρ _).trans
    (congrArg (fun φ => φ.app _ (X.δ 0 c)) hρ.target)
  have hr₁ : X.δ 1 r = (R.app _ (X.δ 0 c)).1 := hr ▸ (δ_one_component ρ _).trans
    (congrArg (fun φ => φ.app _ (X.δ 0 c)) hρ.start)
  have hp₀ : p.app _ (X.δ 0 c) = p.app _ x := by
    rw [δ_naturality_apply, hcp]
    exact δ_comp_σ_self_apply 0 _
  obtain ⟨t, ht₂, ht₀, htp⟩ := exists_triangle_over p r l.edge (hr₀.trans l.src_eq.symm)
    ((S ⊗ NFin.{u}).σ 1 (p.app _ r)) (δ_comp_σ_succ_apply 1 _)
    ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans (by
      rw [← δ_naturality_apply, hr₀, hp₀, hlp]))
  refine ⟨Edge.mk (X.δ 1 t) ?_ ?_, IsCartesianEdge.long_of_triangle hp t (ht₀ ▸ ?_)
    (ht₂ ▸ hr ▸ hρ.isCartesianEdge _), ?_⟩
  · exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl t).symm.trans
      ((congrArg (X.δ 1) ht₂).trans (hr₁.trans ((congrArg (fun y => (R.app _ y).1) hc₀).trans
        (congrArg (fun φ => (φ.app _ x).1) h.ι₁_atIdentity_comp))))
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl t).trans
      ((congrArg (X.δ 0) ht₀).trans (l.tgt_eq.trans hc₁))
  · rw [← τ.d₂]
    exact IsCartesianEdge.first_of_triangle hp τ.simplex
      (τ.d₀ ▸ isCartesianEdge_of_isInvertibleEdge hp _ hI)
      (τ.d₁ ▸ isCartesianEdge_of_isInvertibleEdge hp _ (isInvertibleEdge_id _))
  · have ht : p.app _ (X.δ 1 t) = p.app _ r := by
      rw [δ_naturality_apply, htp]
      exact δ_comp_σ_self_apply 1 _
    rw [← hp₀, ← hρ.app_component_snd, hr]
    exact congrArg Prod.snd ht

/-- The algebra `Φ A` is the restriction of the unit algebra of the member at `A`. -/
theorem exists_algebraSection (h : IsModuleComparison p U (familyFibreProj p s₀) R Φ Ψ Γ)
    (hρ : IsFibreRestriction p s₀ R ρ) (hU : U ≫ p = 𝟙 _)
    (hUc : ∀ e, IsCoCartesianEdge p (U.app (op ⦋1⦌) e)) (A : S _⦋0⦌) :
    ∃ H : NFin.{u} ⊗ Δ[1] ⟶ X, H ≫ p ≫ snd _ _ = fst _ _ ∧
      ι₀ ≫ H = algebraSection (familyFibreProj p s₀) (Φ.app _ A) ≫ (fibre _ _).ι ∧
      ι₁ ≫ H ≫ p = lift (SSet.const A) (𝟙 _) ∧
      (∀ e, IsCoCartesianEdge p ((ι₁ ≫ H).app (op ⦋1⦌) e)) ∧
      ∀ n : NFin.{u} _⦋0⦌, SSet.IsCartesianEdge p
        (SSet.yonedaEquiv (lift (SSet.const n) (𝟙 Δ[1]) ≫ H)) := by
  let V : NFin.{u} ⟶ X := lift (SSet.const A) (𝟙 _) ≫ U
  refine ⟨V ▷ Δ[1] ≫ ρ, ?_, ?_, ?_, fun e => ?_, fun n => ?_⟩
  · rw [Category.assoc, hρ.comp_snd, whiskerRight_fst_assoc, Category.assoc, reassoc_of% hU,
      lift_snd, Category.comp_id]
  · have hV : V ≫ R = algebraSection (familyFibreProj p s₀) (Φ.app _ A) := by
      rw [Category.assoc, ← h.algebra, lift_whiskerRight_assoc, const_comp]
      rfl
    rw [ι₀_comp_assoc, hρ.start, reassoc_of% hV]
  · rw [Category.assoc, ι₁_comp_assoc, reassoc_of% hρ.target, Category.assoc, hU, Category.comp_id]
  · rw [ι₁_comp_assoc, hρ.target, Category.comp_id]
    exact hUc _
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hρ.isCartesianEdge _

end RefinedNotions.IsModuleComparison
