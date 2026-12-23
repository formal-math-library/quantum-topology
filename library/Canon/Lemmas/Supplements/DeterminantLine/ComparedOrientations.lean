/-
Signs of framings of three operators compare the orientations of their determinant lines.
-/
import Canon.Lemmas.Supplements.DeterminantLine.Transport

/-!
# Signs that compare orientations

In Floer theory framings of the operators of a trajectory, of its start and of its end have a sign,
which other framings change by their relative signs.  So an orientation of the determinant line of
the trajectory amounts to a bijection from the orientations of the determinant line of its start to
those of its end.

## Main result

* `Supplements.DeterminantLine.existsUnique_equiv_ray_of_relSign`
-/

open SingularInstanton Module Set

noncomputable section

namespace Supplements.DeterminantLine

/-- Signs that change with each of three orientations compare them. -/
theorem existsUnique_equiv_smul {R₁ R₂ R₃ F₁ F₂ F₃ : Type*} [MulAction ℤˣ R₁] [MulAction ℤˣ R₂]
    [MulAction ℤˣ R₃] (h₁ : ∀ x y : R₁, ∃! ε : ℤˣ, ε • x = y)
    (h₂ : ∀ x y : R₂, ∃! ε : ℤˣ, ε • x = y)
    (h₃ : ∀ x y : R₃, ∃! ε : ℤˣ, ε • x = y) {ρ₁ : F₁ → R₁} {ρ₂ : F₂ → R₂} {ρ₃ : F₃ → R₃}
    (hρ₁ : Function.Surjective ρ₁) (hρ₂ : Function.Surjective ρ₂) (b₀ : F₁) (f₀ : F₂) (g₀ : F₃)
    {s : F₁ → F₂ → F₃ → ℤˣ} (hs : ∀ b f g ε₁ ε₂ ε₃, ε₁ • ρ₁ b₀ = ρ₁ b → ε₂ • ρ₂ f₀ = ρ₂ f →
      ε₃ • ρ₃ g₀ = ρ₃ g → s b f g = ε₁ * ε₂ * ε₃ * s b₀ f₀ g₀) :
    ∃! φ : R₁ ≃ (R₂ ≃ R₃), ∀ b f g, φ (ρ₁ b) (ρ₂ f) = s b f g • ρ₃ g := by
  let E₁ : ℤˣ ≃ R₁ := .ofBijective _ ((Function.bijective_iff_existsUnique _).2 (h₁ (ρ₁ b₀)))
  let E₂ : ℤˣ ≃ R₂ := .ofBijective _ ((Function.bijective_iff_existsUnique _).2 (h₂ (ρ₂ f₀)))
  let E₃ : ℤˣ ≃ R₃ := .ofBijective _ ((Function.bijective_iff_existsUnique _).2 (h₃ (ρ₃ g₀)))
  have hm : Function.Bijective fun ε : ℤˣ => Equiv.mulLeft (ε * s b₀ f₀ g₀) := by
    generalize s b₀ f₀ g₀ = σ
    revert σ
    decide
  let φ : R₁ ≃ (R₂ ≃ R₃) :=
    E₁.symm.trans ((Equiv.ofBijective _ hm).trans (Equiv.equivCongr E₂ E₃))
  have hφ (b f g) : φ (ρ₁ b) (ρ₂ f) = s b f g • ρ₃ g := by
    have e₁ : E₁.symm (ρ₁ b) • ρ₁ b₀ = ρ₁ b := E₁.apply_symm_apply _
    have e₂ : E₂.symm (ρ₂ f) • ρ₂ f₀ = ρ₂ f := E₂.apply_symm_apply _
    have e₃ : E₃.symm (ρ₃ g) • ρ₃ g₀ = ρ₃ g := E₃.apply_symm_apply _
    rw [hs b f g _ _ _ e₁ e₂ e₃]
    nth_rewrite 2 [← e₃]
    have hc : ∀ a b c d : ℤˣ, a * b * c * d * c = a * d * b := by decide
    rw [smul_smul, hc]
    rfl
  refine ⟨φ, hφ, fun ψ hψ => Equiv.ext fun x => Equiv.ext fun y => ?_⟩
  obtain ⟨b, rfl⟩ := hρ₁ x
  obtain ⟨f, rfl⟩ := hρ₂ y
  exact (hψ b f g₀).trans (hφ b f g₀).symm

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- The two orientations of a determinant line are opposite. -/
theorem existsUnique_smul_eq {D : U → T} {hD : IsLinearMap ℝ fun u : U0 => D u} {f : Border U T}
    (hf : f.IsFraming D U0 T0 univ) (x y : Ray ℝ (Line hD T0)) : ∃! ε : ℤˣ, ε • x = y := by
  obtain ⟨e, he⟩ := exists_equiv_isInducedBy hD T0 (Q0 := univ) (fun _ _ => trivial) trivial hf
  obtain ⟨⟨f, hf⟩, h⟩ := Quot.exists_rep (e.symm x)
  obtain ⟨⟨g, hg⟩, h'⟩ := Quot.exists_rep (e.symm y)
  have hx := (he ⟨f, hf⟩ x).2 ((congrArg e h).trans (e.apply_symm_apply x))
  have hy := (he ⟨g, hg⟩ y).2 ((congrArg e h').trans (e.apply_symm_apply y))
  obtain ⟨ε, hε⟩ := isUnit_relSign hD hf hg
  have key (σ : ℤˣ) : σ • x = y ↔ σ = ε := by
    rw [← Units.val_inj, hε, @eq_comm ℤ, ← isInducedBy_smul_iff hf hg hx]
    exact ⟨fun h => h ▸ hy, fun h => IsInducedBy.unique hg h hy⟩
  exact ⟨ε, (key ε).2 rfl, fun σ => (key σ).1⟩

/-- **Signs of framings compare orientations of determinant lines.**  Let framings of the maps `D`,
`A` and `B` have one sign each, which other framings change by their relative signs.  Then an
orientation of the determinant line of `D` is a bijection `φ` from the orientations of that of `A`
to those of that of `B`, and framings have the sign `σ` if and only if `φ` takes the orientation of
`A` to `σ` times that of `B`. -/
theorem existsUnique_equiv_ray_of_relSign {D A B : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hA : IsLinearMap ℝ fun u : U0 => A u) (hB : IsLinearMap ℝ fun u : U0 => B u)
    (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) (h0 : (fun _ => 0) ∈ Q0)
    {P : Border U T → Border U T → Border U T → ℤ → Prop} {b₀ f₀ g₀ : Border U T}
    (hb₀ : b₀.IsFraming D U0 T0 Q0) (hf₀ : f₀.IsFraming A U0 T0 Q0)
    (hg₀ : g₀.IsFraming B U0 T0 Q0)
    (hP : ∀ {b f g}, b.IsFraming D U0 T0 Q0 → f.IsFraming A U0 T0 Q0 → g.IsFraming B U0 T0 Q0 →
      ∃ σ : ℤˣ, ∀ τ, P b f g τ ↔ τ = σ)
    (hs : ∀ {b f g σ τ}, b.IsFraming D U0 T0 Q0 → f.IsFraming A U0 T0 Q0 →
      g.IsFraming B U0 T0 Q0 → P b₀ f₀ g₀ σ → P b f g τ →
      τ * σ = relSign D U0 T0 Q0 b₀ b * relSign A U0 T0 Q0 f₀ f * relSign B U0 T0 Q0 g₀ g) :
    ∃! φ : Ray ℝ (Line hD T0) ≃ (Ray ℝ (Line hA T0) ≃ Ray ℝ (Line hB T0)),
      ∀ {b f g o o'}, b.IsFraming D U0 T0 Q0 → f.IsFraming A U0 T0 Q0 → g.IsFraming B U0 T0 Q0 →
        IsInducedBy b o → IsInducedBy f o' → ∀ σ : ℤˣ, P b f g σ ↔ IsInducedBy g (σ • φ o o') := by
  obtain ⟨e₁, h₁⟩ := exists_equiv_isInducedBy hD T0 hQ h0 hb₀
  obtain ⟨e₂, h₂⟩ := exists_equiv_isInducedBy hA T0 hQ h0 hf₀
  obtain ⟨e₃, h₃⟩ := exists_equiv_isInducedBy hB T0 hQ h0 hg₀
  choose s hs' using fun (b : {b : Border U T // b.IsFraming D U0 T0 Q0})
    (f : {f : Border U T // f.IsFraming A U0 T0 Q0})
    (g : {g : Border U T // g.IsFraming B U0 T0 Q0}) => hP b.2 f.2 g.2
  have hu {D : U → T} {b : Border U T} (hb : b.IsFraming D U0 T0 Q0) : b.IsFraming D U0 T0 univ :=
    ⟨hb.1, fun _ => trivial, hb.2.2⟩
  obtain ⟨φ, hφ, hφ'⟩ := existsUnique_equiv_smul (existsUnique_smul_eq (hD := hD) (hu hb₀))
    (existsUnique_smul_eq (hD := hA) (hu hf₀)) (existsUnique_smul_eq (hD := hB) (hu hg₀))
    (e₁.surjective.comp Quot.mk_surjective) (e₂.surjective.comp Quot.mk_surjective)
    (ρ₃ := fun g => e₃ (Quot.mk _ g)) ⟨b₀, hb₀⟩ ⟨f₀, hf₀⟩ ⟨g₀, hg₀⟩ (s := s)
    fun b f g ε₁ ε₂ ε₃ k₁ k₂ k₃ => by
      have h := hs b.2 f.2 g.2 ((hs' ⟨b₀, hb₀⟩ ⟨f₀, hf₀⟩ ⟨g₀, hg₀⟩ _).2 rfl) ((hs' b f g _).2 rfl)
      rw [(isInducedBy_smul_iff hb₀ b.2 ((h₁ ⟨b₀, hb₀⟩ _).2 rfl) ε₁).1 ((h₁ b _).2 k₁.symm),
        (isInducedBy_smul_iff hf₀ f.2 ((h₂ ⟨f₀, hf₀⟩ _).2 rfl) ε₂).1 ((h₂ f _).2 k₂.symm),
        (isInducedBy_smul_iff hg₀ g.2 ((h₃ ⟨g₀, hg₀⟩ _).2 rfl) ε₃).1 ((h₃ g _).2 k₃.symm),
        ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, Units.val_inj] at h
      rw [← h, mul_assoc, Int.units_mul_self, mul_one]
  refine ⟨φ, fun {b f g o o'} hb hf hg ho ho' σ => ?_, fun ψ hψ => hφ' ψ fun b f g => ?_⟩
  · rw [← (h₁ ⟨b, hb⟩ o).1 ho, ← (h₂ ⟨f, hf⟩ o').1 ho', hs' ⟨b, hb⟩ ⟨f, hf⟩ ⟨g, hg⟩ σ]
    have hc : ∀ σ τ : ℤˣ, (σ : ℤ) = τ ↔ 1 = ((σ * τ : ℤˣ) : ℤ) := by decide
    have h : φ (e₁ (Quot.mk _ ⟨b, hb⟩)) (e₂ (Quot.mk _ ⟨f, hf⟩)) = _ := hφ _ _ ⟨g, hg⟩
    rw [h, smul_smul, isInducedBy_smul_iff hg hg ((h₃ ⟨g, hg⟩ _).2 rfl),
      relSign_self hg U0.zero_mem T0.zero_mem hB.map_zero]
    exact hc σ _
  · have h := (hψ b.2 f.2 g.2 ((h₁ b _).2 rfl) ((h₂ f _).2 rfl) (s b f g)).1 ((hs' b f g _).2 rfl)
    rw [(h₃ g _).1 h, smul_smul, Int.units_mul_self, one_smul]
    rfl

end Supplements.DeterminantLine
