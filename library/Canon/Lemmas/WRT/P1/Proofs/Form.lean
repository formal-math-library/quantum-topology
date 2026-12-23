/-
The sesquilinear form on the spaces of surfaces with p₁-structure.
-/
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.SplitWeight
import Canon.Lemmas.WRT.EmptyExtendedValue
import Canon.Lemmas.WRT.P1.Proofs.StateSpace

/-!
# The form on the state spaces of surfaces with `p₁`-structure

The vector space of a surface with `p₁`-structure has a sesquilinear form, whose values on the
vectors of 3-manifolds are those of the invariant on the closed manifolds `M₁ ∪ (-M₂)`.

## Main results

* `WRT.norm_kappa`: the number by whose powers the weights act has absolute value one.
* `WRT.exists_p1Form`: the form.
-/

open scoped Manifold ContDiff
open BordismB Manifold

noncomputable section

namespace WRT

/-- The double of a bordism has the weight zero. -/
theorem weight_double {E S : ExtendedSurface} {W : ExtendedBordismB E S} {X : ExtendedBordismB E E}
    {j₁ j₂} (h : W.IsGluing W.reverse X j₁ j₂) : X.weight = 0 := by
  obtain ⟨-, β, hβ, hw⟩ := h
  obtain ⟨β', hβ', hL⟩ := E.isLagrangian
  have := AlgebraicTopology.singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2)
    S.surface.carrier
  have h0 := FieldTheoryResults.RTDefect.maslovIndexB_self_outer hβ.isAlt
    (W.toBordismB.reverse.isLagrangianB_pullLagrangian hβ hβ' hL)
    (S.isLagrangian.of_isCupPairing hβ)
  exact hw.trans ((congrArg (W.weight + -W.weight - ·) h0).trans (by ring))

variable {p : ℕ} {A κ : ℂˣ} (hp : 3 ≤ p) (hA : orderOf A = 2 * p)

include hp hA

/-- The number by whose powers the weights act has absolute value one. -/
theorem norm_kappa : ‖kappa p A‖ = 1 := by
  have hA' := IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  let E : ExtendedSurface := P1Surface.empty.ext emptyLagr
  obtain ⟨B, hB⟩ := (exists_tqft_proved p hp A hA).2.2.2.2 E
  have h0 : IsEmpty (P1Cobordism.cylinder P1Surface.empty).bordism.carrier :=
    isEmpty_cylinder_empty 2
  let M (n : ℤ) : ExtendedBordismB E E :=
    (P1Cobordism.cylinder P1Surface.empty).ext emptyLagr emptyLagr n
  have key : ∀ n, B (StateSpace.mk p A (M n) ∅) (StateSpace.mk p A (M n) ∅) = 1 := by
    intro n
    obtain ⟨X, j₁, j₂, h⟩ := ExtendedBordismB.exists_extendedGluing (M n) (M n).reverse
    have : IsEmpty (M n).toBordismB.carrier := h0
    have : IsEmpty (M n).reverse.toBordismB.carrier := h0
    have := ExtendedBordismB.isEmpty_carrier_of_isGluing h
    refine hB E E (M n) ∅ (M n) ∅ X ∅ j₁ j₂ h (Subsingleton.elim _ _) 1
      ((isExtendedValue_iff_eq_kappa_zpow X ∅ 1).2 ?_)
    rw [weight_double h, zpow_zero]
  have h1 := key (0 + 1)
  rw [show StateSpace.mk p A (M (0 + 1)) ∅ = kappa p A ^ (1 : ℤ) • StateSpace.mk p A (M 0) ∅ from
    Checks.WRT.mk_weight_add hp hA' (M 0) ∅ 1, zpow_one, map_smulₛₗ, map_smul,
    LinearMap.smul_apply, key 0] at h1
  have h2 : ((‖kappa p A‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← h1, smul_eq_mul, smul_eq_mul, mul_one,
      mul_comm]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (Complex.ofReal_injective h2)

variable (hκ : (κ : ℂ) ^ 3 = kappa p A) {C : P1Scalars (kappa p A)}
  (hC : ∀ (X : P1Cobordism P1Surface.empty P1Surface.empty) (h : ℤ),
    X.defect = h → C.c X emptyLagr emptyLagr = (κ ^ (-h) : ℂˣ)) {S : P1Surface}

include hκ hC

/-- The absolute values of the scalars of two 3-manifolds with opposite boundaries. -/
theorem norm_c_mul_norm_c (M : P1Cobordism P1Surface.empty S) (N : P1Cobordism S P1Surface.empty)
    (Λ : S.manifold.Lagr) : ‖C.c M emptyLagr Λ‖ * ‖C.c N Λ emptyLagr‖ = 1 := by
  have h1 : ‖(κ : ℂ)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) three_ne_zero).1 <| by
    rw [← norm_pow, hκ, norm_kappa hp hA]
  obtain ⟨X, j₁, j₂, hX⟩ := P1CobordismClass.exists_isGluing M N
  obtain ⟨n, hn⟩ := hX.exists_glues emptyLagr Λ emptyLagr
  obtain ⟨h, hh⟩ := exists_int_defect_eq X
  have h2 := congrArg norm ((hC X h hh).symm.trans (C.gluing hn))
  rw [norm_mul, norm_mul, norm_zpow, norm_kappa hp hA, one_zpow, mul_one,
    Units.val_zpow_eq_zpow_val, norm_zpow, h1, one_zpow] at h2
  exact h2.symm

omit hp hA hκ in
/-- The scalar of a 3-manifold with the opposite orientation, from the double. -/
theorem c_reverse {M : P1Cobordism P1Surface.empty S} {γ h₁ h₂}
    {D : P1Cobordism P1Surface.empty P1Surface.empty} {i₁ i₂}
    (hD : M.IsGluing (⟨M.bordism.reverse, γ, h₁, h₂⟩ : P1Cobordism S P1Surface.empty) D i₁ i₂)
    {h : ℤ} (hh : D.defect = h) (Λ : S.manifold.Lagr) :
    C.c M emptyLagr Λ * (κ ^ h * C.c (⟨M.bordism.reverse, γ, h₁, h₂⟩ :
      P1Cobordism S P1Surface.empty) Λ emptyLagr) = 1 := by
  obtain ⟨n, hn⟩ := hD.exists_glues emptyLagr Λ emptyLagr
  have h0 : n = 0 := by
    obtain ⟨j₁, j₂, -, h⟩ := hn
    exact weight_double (W := M.ext emptyLagr Λ 0) (X := D.ext emptyLagr emptyLagr n) h
  have h1 := (hC D h hh).symm.trans (C.gluing hn)
  rw [h0, zpow_zero, mul_one, Units.val_zpow_eq_zpow_val] at h1
  rw [mul_left_comm, ← h1, ← zpow_add₀ κ.ne_zero, add_neg_cancel, zpow_zero]

/-- **The sesquilinear form** on the space of a surface with `p₁`-structure: for 3-manifolds `M₁`
and `M₂` with boundary `S` it is the value of the gluing of `M₁` and the manifold `M₂` with the
opposite orientation, times `κ ^ h`, for the Hirzebruch defect `h` of the double of `M₂`. -/
theorem exists_p1Form (S : P1Surface) :
    ∃ B : P1StateSpace p A κ S →ₗ[ℂ] P1StateSpace p A κ S →ₗ⋆[ℂ] ℂ,
      ∀ (M₁ : P1Cobordism P1Surface.empty S)
        (L₁ : Skein.FramedLink (𝓡∂ (2 + 1)) M₁.bordism.carrier)
        (M₂ : P1Cobordism P1Surface.empty S)
        (L₂ : Skein.FramedLink (𝓡∂ (2 + 1)) M₂.bordism.carrier) (γ h₁ h₂)
        (D : P1Cobordism P1Surface.empty P1Surface.empty) (i₁ i₂) (h : ℤ),
        M₂.IsGluing (⟨M₂.bordism.reverse, γ, h₁, h₂⟩ : P1Cobordism S P1Surface.empty) D i₁ i₂ →
        D.defect = h →
        ∀ (X : P1Cobordism P1Surface.empty P1Surface.empty)
          (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.bordism.carrier) (j₁ j₂) (z : ℂ),
          M₁.IsGluing (⟨M₂.bordism.reverse, γ, h₁, h₂⟩ : P1Cobordism S P1Surface.empty) X j₁ j₂ →
          (L : Set X.bordism.carrier) =
            j₁ '' (L₁ : Set M₁.bordism.carrier) ∪ j₂ '' (L₂ : Set M₂.bordism.carrier) →
          IsP1Value p A κ X L z →
          B (P1StateSpace.mk p A κ M₁ L₁) (P1StateSpace.mk p A κ M₂ L₂) = κ ^ h * z := by
  have hA' := IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  let Λ := P1Scalars.Marking.lagr S
  obtain ⟨B, hB⟩ := (exists_tqft_proved p hp A hA).2.2.2.2 (S.ext Λ)
  let e := P1StateSpace.equiv hp hA' hC Λ
  let N₀ := (nonempty_p1Cobordism_to_empty S).some
  let r : ℂ := (‖C.c N₀ Λ emptyLagr‖ ^ 2 : ℝ)
  refine ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun x y => r * B (e x) (e y))
    (fun x x' y => ?_) (fun a x y => ?_) (fun x y y' => ?_) (fun a x y => ?_), ?_⟩
  · simp only [map_add, LinearMap.add_apply, mul_add]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  · simp only [map_add, mul_add]
  · simp only [map_smul, map_smulₛₗ, smul_eq_mul]
    ring
  intro M₁ L₁ M₂ L₂ γ h₁ h₂ D i₁ i₂ h hD hh X L j₁ j₂ z hX hL hz
  let N : P1Cobordism S P1Surface.empty := ⟨M₂.bordism.reverse, γ, h₁, h₂⟩
  have h0 : IsP1GluedValue p A κ M₁ L₁ N L₂ z := ⟨X, L, j₁, j₂, hX, hL, hz⟩
  obtain ⟨g, ⟨Y, K, k₁, k₂, hY, hK, hg⟩, rfl⟩ := h0.exists_isGluedValue hp hA' hC Λ
  have h3 := hB _ _ (M₁.ext emptyLagr Λ 0) L₁ (M₂.ext emptyLagr Λ 0) L₂ Y K k₁ k₂ hY hK g hg
  have h4 := c_reverse hC hD hh Λ
  have h5 : r * (starRingEnd ℂ (C.c M₂ emptyLagr Λ) * C.c M₂ emptyLagr Λ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      ← mul_pow, mul_comm, norm_c_mul_norm_c hp hA hκ hC M₂ N₀ Λ, one_pow, Complex.ofReal_one]
  have h6 : B (e (P1StateSpace.mk p A κ M₁ L₁)) (e (P1StateSpace.mk p A κ M₂ L₂)) =
      C.c M₁ emptyLagr Λ * (starRingEnd ℂ (C.c M₂ emptyLagr Λ) * g) := by
    rw [P1StateSpace.equiv_mk, P1StateSpace.equiv_mk, weightedVector, weightedVector, map_smulₛₗ,
      map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    exact congrArg (fun z => C.c M₁ emptyLagr Λ * (starRingEnd ℂ (C.c M₂ emptyLagr Λ) * z)) h3
  refine (congrArg (r * ·) h6).trans ?_
  linear_combination C.c M₁ emptyLagr Λ * g * (κ ^ h * C.c N Λ emptyLagr * h5 -
    r * starRingEnd ℂ (C.c M₂ emptyLagr Λ) * h4)

end WRT

end
