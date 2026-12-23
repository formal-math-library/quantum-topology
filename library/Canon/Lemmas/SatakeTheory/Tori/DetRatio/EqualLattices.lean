import Canon.Lemmas.LanglandsTheory.RelativeDet.EmptyProducts
import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.Line

/-!
# The relative determinant of two equal lattices

When every element of the two lattices is in an agreeing pair, all agreeing pairs form the one stage
of rank zero.  The scalar of the value there is the image under a change of rings for a pushed
element, the same for an extension, and the product for a composite.

## Main definitions

* `SatakeTheory.Tori.equalScalar`: the scalar of an element.

## Main results

* `SatakeTheory.Tori.bijective_equalScalar`
* `SatakeTheory.Tori.equalScalar_of_isPushedBy`
* `SatakeTheory.Tori.equalScalar_of_isExtensionOf`
* `SatakeTheory.Tori.equalScalar_of_isComposite`
-/

noncomputable section

universe u

open LanglandsStatement LanglandsStatement.RankedDet
open scoped ExteriorAlgebra

namespace SatakeTheory.Tori

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ : Type u} [AddCommGroup N₀]
  [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] {J : Ideal A} {Γ K : Submodule A (N₀ × N₁)}

/-- Every element of the two lattices is in an agreeing pair. -/
def IsFull (Γ : Submodule A (N₀ × N₁)) : Prop :=
  Γ.map (LinearMap.fst A N₀ N₁) = ⊤ ∧ Γ.map (LinearMap.snd A N₀ N₁) = ⊤

/-- Then all agreeing pairs form a stage of rank zero. -/
theorem IsFull.isStage (h : IsFull Γ) : IsStage R J Γ Γ 0 := by
  have (N : Type u) [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
      (U : Submodule A N) (hU : U = ⊤) : Module.Finite R (N ⧸ U) ∧ Module.Projective R (N ⧸ U) ∧
        ∀ p, Module.rankAtStalk (R := R) (N ⧸ U) p = 0 := by
    have : Subsingleton (N ⧸ U) := Submodule.Quotient.subsingleton_iff.2 hU
    exact ⟨inferInstance, inferInstance, fun p => by
      rw [Module.rankAtStalk_eq_zero_of_subsingleton]; rfl⟩
  exact ⟨le_rfl, this _ _ h.1, this _ _ h.2, 0, le_top.trans h.1.ge, le_top.trans h.2.ge⟩

variable (R J) in
/-- The stage of all agreeing pairs. -/
abbrev IsFull.stage (h : IsFull Γ) : Stage R J Γ :=
  ⟨(Γ, 0), h.isStage⟩

/-- A stage of rank zero is all agreeing pairs. -/
theorem eq_of_isStage_zero (hΓ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (hK : IsStage R J Γ K 0) : K = Γ := by
  obtain ⟨_, _, hrank⟩ := hK.2.1
  have htop : K.map (LinearMap.fst A N₀ N₁) = ⊤ := Submodule.Quotient.subsingleton_iff.1
    (Module.rankAtStalk_eq_zero_iff_subsingleton.1 (funext hrank))
  refine le_antisymm hK.1 fun p hp => ?_
  obtain ⟨q, hq, hqp⟩ := htop.ge (Submodule.mem_top (x := p.1))
  have := hΓ (p - q) (sub_mem hp (hK.1 hq)) (sub_eq_zero.2 hqp.symm)
  exact sub_eq_zero.1 this ▸ hq

/-- The scalar of the value at the stage of all agreeing pairs. -/
def equalScalar (h : IsFull Γ) : Family R J Γ →ₗ[R] R :=
  value _ _ ∘ₗ LinearMap.proj (h.stage R J)

/-- An element relates two empty products exactly when the second is its scalar times the first. -/
theorem relates_stage_iff (h : IsFull Γ) (ω : Family R J Γ) (a : ⋀[R]^0 N₀) (b : ⋀[R]^0 N₁) :
    Relates ω (h.stage R J) a b ↔
      exteriorPower.zeroEquiv R N₁ b = equalScalar h ω * exteriorPower.zeroEquiv R N₀ a :=
  apply_map_eq_iff _ _ _ a b

/-- The scalar is the one that relates the units. -/
theorem equalScalar_eq_iff (h : IsFull Γ) (ω : Family R J Γ) (r s : R) :
    Relates ω (h.stage R J) ((exteriorPower.zeroEquiv R N₀).symm r)
      ((exteriorPower.zeroEquiv R N₁).symm s) ↔ s = equalScalar h ω * r := by
  rw [relates_stage_iff, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The scalar is every element of the ring once, when stages are directed. -/
theorem bijective_equalScalar (h : IsFull Γ) (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0)
    (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hdir : ∀ s t : Stage R J Γ, ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1) :
    Function.Bijective fun ω : rankedDetLine R J Γ => equalScalar h ω.1 :=
  (((exteriorPower.zeroEquiv R (N₀ ⧸ Γ.map (LinearMap.fst A N₀ N₁))).arrowCongr
    (exteriorPower.zeroEquiv R (N₁ ⧸ Γ.map (LinearMap.snd A N₀ N₁)))).trans
      (LinearMap.ringLmapEquivSelf R R R)).bijective.comp
    (LanglandsSpectral.bijective_atStage hΓ₀ hΓ₁ hdir (h.stage R J))

/-- **Pushing applies the map of rings to the scalar.** -/
theorem equalScalar_of_isPushedBy {R' A' : Type u} [CommRing R'] [CommRing A'] [Algebra R' A']
    {N₀' N₁' : Type u} [AddCommGroup N₀'] [Module A' N₀'] [Module R' N₀'] [IsScalarTower R' A' N₀']
    [AddCommGroup N₁'] [Module A' N₁'] [Module R' N₁'] [IsScalarTower R' A' N₁'] {J' : Ideal A'}
    {Γ' : Submodule A' (N₀' × N₁')} (h : IsFull Γ) (h' : IsFull Γ')
    (hΓ' : ∀ p ∈ Γ', p.1 = 0 → p = 0) {σ : R →+* R'} {f₀ : N₀ →ₛₗ[σ] N₀'} {f₁ : N₁ →ₛₗ[σ] N₁'}
    {ω : Family R J Γ} {ω' : Family R' J' Γ'} (hω : IsPushedBy f₀ f₁ ω ω') :
    equalScalar h' ω' = σ (equalScalar h ω) := by
  obtain ⟨K', hK', -, hrel⟩ := hω (h.stage R J)
  obtain rfl : K' = Γ' := eq_of_isStage_zero hΓ' hK'
  dsimp only at hrel
  obtain ⟨x, y, hx, hy⟩ := exists_unit_pair (N₀ := N₀) (N₁ := N₁) (equalScalar h ω)
  exact eq_of_ratio (zeroEquiv_push_one f₀ hx) ((relates_stage_iff h' ω' _ _).1
    (hrel x y ((relates_stage_iff h ω x y).2 hy))) (zeroEquiv_push f₀ f₁ hy)

section Composite

variable {B : Type u} [CommRing B] [Algebra R B] {P₀ P₁ P₂ : Type u} [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] [AddCommGroup P₂] [Module B P₂] [Module R P₂] [IsScalarTower R B P₂]
  {JB : Ideal B}

/-- **Extending keeps the scalar.** -/
theorem equalScalar_of_isExtensionOf {ΓB : Submodule B (P₀ × P₁)} (h : IsFull ΓB) (h' : IsFull Γ)
    {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁} (hπ : ∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ Γ)
    {ω : Family R JB ΓB} {ω' : Family R J Γ} (hω : IsExtensionOf π₀ π₁ ω ω') :
    equalScalar h ω = equalScalar h' ω' := by
  obtain ⟨x, y, hx, hy⟩ := exists_unit_pair (N₀ := P₀) (N₁ := P₁) (equalScalar h' ω')
  have hrel : Relates ω' (h'.stage R J) (exteriorPower.map 0 π₀ x) (exteriorPower.map 0 π₁ y) :=
    (relates_stage_iff h' ω' _ _).2
      ((zeroEquiv_map π₁ y).trans (hy.trans (congrArg _ (zeroEquiv_map π₀ x).symm)))
  have e := (relates_stage_iff h ω _ _).1
    (hω (h'.stage R J) 0 ΓB h.isStage hπ Fin.elim0 (fun i => i.elim0) x y hrel)
  exact eq_of_ratio hx ((zeroEquiv_wedgeRight _ y).symm.trans
    (e.trans (congrArg _ (zeroEquiv_wedgeRight _ x)))) hy

/-- **Composing multiplies scalars.** -/
theorem equalScalar_of_isComposite {Γ₀₁ : Submodule B (P₀ × P₁)} {Γ₁₂ : Submodule B (P₁ × P₂)}
    {Γ₀₂ : Submodule B (P₀ × P₂)} (h₀₁ : IsFull Γ₀₁) (h₁₂ : IsFull Γ₁₂) (h₀₂ : IsFull Γ₀₂)
    {ω₀₁ : Family R JB Γ₀₁} {ω₁₂ : Family R JB Γ₁₂} {ω₀₂ : Family R JB Γ₀₂}
    (hω : IsComposite ω₀₁ ω₁₂ ω₀₂) :
    equalScalar h₀₂ ω₀₂ = equalScalar h₀₁ ω₀₁ * equalScalar h₁₂ ω₁₂ := by
  have e := (equalScalar_eq_iff h₀₂ ω₀₂ 1 _).1 (hω 0 Γ₀₁ Γ₁₂ Γ₀₂ h₀₁.isStage h₁₂.isStage
    h₀₂.isStage (h₀₁.1.trans h₀₂.1.symm) (h₀₁.2.trans h₁₂.1.symm) (h₁₂.2.trans h₀₂.2.symm) _ _ _
    ((equalScalar_eq_iff h₀₁ ω₀₁ 1 _).2 rfl) ((equalScalar_eq_iff h₁₂ ω₁₂ _ _).2 rfl))
  rw [mul_one, mul_one] at e
  exact e.symm.trans (mul_comm _ _)

end Composite

end SatakeTheory.Tori

end
