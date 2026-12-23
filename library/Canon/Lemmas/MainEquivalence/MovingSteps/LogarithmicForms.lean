import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.TransitionTransfer

/-!
# Logarithmic differentials on covers

The logarithmic differential of a unit need not be a sum of forms of two parts and an exact form.
Then the same holds for the nonzero powers of the unit, also on a cover on which no more forms are
exact.

## Main results

* `KaehlerDifferential.inv_smul_D_ne`
-/

noncomputable section

universe u

namespace KaehlerDifferential

variable {k A₁ A₂ B C : Type u} [Field k] [CommRing A₁] [CommRing A₂] [CommRing B] [CommRing C]
  [Algebra k A₁] [Algebra k A₂] [Algebra k B] [Algebra k C] [Algebra A₁ B] [Algebra A₂ B]
  [Algebra B C] [Algebra A₁ C] [Algebra A₂ C] [IsScalarTower k A₁ B] [IsScalarTower k A₂ B]
  [IsScalarTower k B C] [IsScalarTower k A₁ C] [IsScalarTower k A₂ C] [IsScalarTower A₁ B C]
  [IsScalarTower A₂ B C]

variable (k A₁ B C) in
/-- Pullbacks of forms compose. -/
theorem map_map (η : Ω[A₁⁄k]) :
    KaehlerDifferential.map k k B C (KaehlerDifferential.map k k A₁ B η) =
      KaehlerDifferential.map k k A₁ C η := by
  have h : η ∈ Submodule.span A₁ (Set.range (D k A₁)) := by
    rw [span_range_derivation]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, rfl⟩ := h
    rw [map_D, map_D, map_D, ← IsScalarTower.algebraMap_apply]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, LinearMap.map_smul_of_tower, hx, map_smul]

/-- Logarithmic differentials of powers. -/
theorem inv_smul_D_zpow (b : Bˣ) (n : ℤ) :
    (↑(b ^ n)⁻¹ : B) • D k B ↑(b ^ n) = n • ((↑b⁻¹ : B) • D k B b) := by
  let f : Additive Bˣ →+ Ω[B⁄k] := AddMonoidHom.mk' (fun g => (↑g.toMul⁻¹ : B) • D k B g.toMul)
    fun g h => LanglandsSpectral.CurveClasses.dlog_mul g.toMul h.toMul
  exact map_zsmul f n (Additive.ofMul b)

/-- **A logarithmic differential that is no sum** of forms of two parts and an exact one stays so on
a cover on which no more forms are exact, as do those of its powers. -/
theorem inv_smul_D_ne [CharZero k]
    (hC : ∀ (ω : Ω[B⁄k]) (q : C), KaehlerDifferential.map k k B C ω = D k C q → ∃ q, ω = D k B q)
    {b : Bˣ} (hb : ∀ (η₁ : Ω[A₁⁄k]) (η₂ : Ω[A₂⁄k]) (q : B), (↑b⁻¹ : B) • D k B b ≠
      KaehlerDifferential.map k k A₁ B η₁ + KaehlerDifferential.map k k A₂ B η₂ + D k B q)
    {n : ℤ} (hn : n ≠ 0) (η₁ : Ω[A₁⁄k]) (η₂ : Ω[A₂⁄k]) (q : C) :
    (↑(Units.map (algebraMap B C).toMonoidHom b ^ n)⁻¹ : C) •
        D k C ↑(Units.map (algebraMap B C).toMonoidHom b ^ n) ≠
      KaehlerDifferential.map k k A₁ C η₁ + KaehlerDifferential.map k k A₂ C η₂ + D k C q := by
  intro h
  have hn' : (n : k) ≠ 0 := Int.cast_ne_zero.2 hn
  have e : (↑(Units.map (algebraMap B C).toMonoidHom b)⁻¹ : C) •
      D k C ↑(Units.map (algebraMap B C).toMonoidHom b) =
        KaehlerDifferential.map k k B C ((↑b⁻¹ : B) • D k B b) := by
    rw [map_smul, map_D, ← algebraMap_smul C (↑b⁻¹ : B), ← map_inv]
    rfl
  rw [inv_smul_D_zpow, e, ← map_map k A₁ B C, ← map_map k A₂ B C, ← sub_eq_iff_eq_add', ← map_zsmul,
    ← map_add, ← map_sub] at h
  obtain ⟨q', hq⟩ := hC _ q h
  refine hb ((n : k)⁻¹ • η₁) ((n : k)⁻¹ • η₂) ((n : k)⁻¹ • q') ?_
  have h₁ : n • ((↑b⁻¹ : B) • D k B b) = KaehlerDifferential.map k k A₁ B η₁ +
    KaehlerDifferential.map k k A₂ B η₂ + D k B q' := by rw [← hq]; abel
  rw [← Int.cast_smul_eq_zsmul k, ← eq_inv_smul_iff₀ hn'] at h₁
  rw [h₁, smul_add, smul_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
    Derivation.map_smul]

end KaehlerDifferential

end
