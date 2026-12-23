/-
Matchings of ends by automorphisms of the torus are linear.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Data
import Canon.Lemmas.Topology.CircleEndomorphism

/-!
# Multiplicative changes of the coordinates of the tori

A change of coordinates of the torus which respects the product is given by an integral matrix
with an integral inverse.  In exponential coordinates it is linear, so matchings by such changes
are linear, whichever the orientation of the tori.

## Main results

* `SeibergWitten.TorsionSide.TorusDiffeomorph.exists_monomial`: the matrix.
* `SeibergWitten.TorsionSide.EndMatching.exists_isLinear_of_mul`: such matchings are linear.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.TorsionSide

/-- **An automorphism of the torus is monomial in both coordinates.** -/
theorem TorusDiffeomorph.exists_monomial (φ : TorusDiffeomorph)
    (h : ∀ x y, φ (x * y) = φ x * φ y) :
    ∃ a b c d : ℤ, ∀ x, φ x = (x.1 ^ a * x.2 ^ b, x.1 ^ c * x.2 ^ d) := by
  have key : ∀ π : Torus →* Circle, Continuous π →
      ∃ a b : ℤ, ∀ x, π (φ x) = x.1 ^ a * x.2 ^ b := fun π hπ => by
    have hc : ∀ γ : Circle →* Torus, Continuous γ →
        ∃ k : ℤ, ∀ z, π (φ (γ z)) = z ^ k := fun γ hγ =>
      Circle.exists_forall_eq_zpow (hπ.comp (φ.continuous.comp hγ))
        fun y z => by simp only [map_mul, h]
    obtain ⟨a, ha⟩ := hc (MonoidHom.inl Circle Circle) (continuous_id.prodMk continuous_const)
    obtain ⟨b, hb⟩ := hc (MonoidHom.inr Circle Circle) (continuous_const.prodMk continuous_id)
    refine ⟨a, b, fun x => ?_⟩
    rw [← ha, ← hb, ← map_mul, ← h]
    simp
  obtain ⟨a, b, hab⟩ := key (MonoidHom.fst Circle Circle) continuous_fst
  obtain ⟨c, d, hcd⟩ := key (MonoidHom.snd Circle Circle) continuous_snd
  exact ⟨a, b, c, d, fun x => Prod.ext (hab x) (hcd x)⟩

private theorem monomial_comp {a b c d a' b' c' d' : ℤ}
    (h : ∀ x : Torus, ((x.1 ^ a * x.2 ^ b) ^ a' * (x.1 ^ c * x.2 ^ d) ^ b',
      (x.1 ^ a * x.2 ^ b) ^ c' * (x.1 ^ c * x.2 ^ d) ^ d') = x) :
    a' * a + b' * c = 1 ∧ a' * b + b' * d = 0 ∧ c' * a + d' * c = 0 ∧ c' * b + d' * d = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Circle.zpow_left_injective (funext fun z => ?_)
  · simpa [← zpow_mul, ← zpow_add, mul_comm a', mul_comm b'] using congrArg Prod.fst (h (z, 1))
  · simpa [← zpow_mul, ← zpow_add, mul_comm a', mul_comm b'] using congrArg Prod.fst (h (1, z))
  · simpa [← zpow_mul, ← zpow_add, mul_comm c', mul_comm d'] using congrArg Prod.snd (h (z, 1))
  · simpa [← zpow_mul, ← zpow_add, mul_comm c', mul_comm d'] using congrArg Prod.snd (h (1, z))

/-- The linear map of an integral matrix with an inverse, which keeps the third coordinate. -/
private def matrixEquiv (a b c d a' b' c' d' : ℤ)
    (h : a' * a + b' * c = 1 ∧ a' * b + b' * d = 0 ∧ c' * a + d' * c = 0 ∧ c' * b + d' * d = 1)
    (h' : a * a' + b * c' = 1 ∧ a * b' + b * d' = 0 ∧ c * a' + d * c' = 0 ∧ c * b' + d * d' = 1) :
    (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => ![a * y 0 + b * y 1, c * y 0 + d * y 1, y 2]
      map_add' := fun y z => by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun r y => by ext j; fin_cases j <;> simp <;> ring
      invFun := fun y => ![a' * y 0 + b' * y 1, c' * y 0 + d' * y 1, y 2]
      left_inv := fun y => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := h
        replace h₁ : (a' : ℝ) * a + b' * c = 1 := by exact_mod_cast h₁
        replace h₂ : (a' : ℝ) * b + b' * d = 0 := by exact_mod_cast h₂
        replace h₃ : (c' : ℝ) * a + d' * c = 0 := by exact_mod_cast h₃
        replace h₄ : (c' : ℝ) * b + d' * d = 1 := by exact_mod_cast h₄
        ext j
        fin_cases j
        · simp; linear_combination y 0 * h₁ + y 1 * h₂
        · simp; linear_combination y 0 * h₃ + y 1 * h₄
        · simp
      right_inv := fun y => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := h'
        replace h₁ : (a : ℝ) * a' + b * c' = 1 := by exact_mod_cast h₁
        replace h₂ : (a : ℝ) * b' + b * d' = 0 := by exact_mod_cast h₂
        replace h₃ : (c : ℝ) * a' + d * c' = 0 := by exact_mod_cast h₃
        replace h₄ : (c : ℝ) * b' + d * d' = 1 := by exact_mod_cast h₄
        ext j
        fin_cases j
        · simp; linear_combination y 0 * h₁ + y 1 * h₂
        · simp; linear_combination y 0 * h₃ + y 1 * h₄
        · simp }

namespace EndMatching

/-- **Matchings by automorphisms of the tori are linear.** -/
theorem exists_isLinear_of_mul {E M : TorusManifold} (F : EndMatching E M)
    (hF : ∀ i x y, F.torusMap i (x * y) = F.torusMap i x * F.torusMap i y) :
    ∃ L, F.IsLinear L := by
  choose a b c d hφ using fun i => TorusDiffeomorph.exists_monomial _ (hF i)
  have hsymm : ∀ i x y,
      (F.torusMap i).symm (x * y) = (F.torusMap i).symm x * (F.torusMap i).symm y := fun i x y =>
    (F.torusMap i).injective (by simp [hF])
  choose a' b' c' d' hψ using fun i => TorusDiffeomorph.exists_monomial _ (hsymm i)
  have h : ∀ i, _ := fun i => monomial_comp fun x => by
    have := (F.torusMap i).symm_apply_apply x
    rw [hψ, hφ] at this
    exact this
  have h' : ∀ i, _ := fun i => monomial_comp fun x => by
    have := (F.torusMap i).apply_symm_apply x
    rw [hφ, hψ] at this
    exact this
  refine ⟨fun i => matrixEquiv _ _ _ _ _ _ _ _ (h i) (h' i), ⟨fun i y => rfl, fun i k =>
    ⟨(a i * k.1 + b i * k.2, c i * k.1 + d i * k.2), ?_⟩, fun i y => ?_⟩⟩
  · ext j
    fin_cases j <;> simp [matrixEquiv]
  · rw [hφ]
    simp only [torusCover, matrixEquiv, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.coe_mk, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    exact Prod.ext (congrArg Circle.exp (by show _ = _; simp; ring))
      (congrArg Circle.exp (by show _ = _; simp; ring))

end EndMatching

end SeibergWitten.TorsionSide

end
