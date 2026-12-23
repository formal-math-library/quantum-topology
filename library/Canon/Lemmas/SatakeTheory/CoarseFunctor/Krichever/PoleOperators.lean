import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.PoleFunctions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.PoleNilpotence

/-!
# Vector fields on operators with poles

Let two affine opens `W₀`, `W₁` of a smooth integral scheme meet in the locus where a function `s`
on `W₁` is invertible.  A vector field on `W₀` raises the order of the poles along the zeros of `s`
by a bounded number.  So it acts on the D-modules of operators with poles.

## Main results

* `SatakeTheory.CoarseFunctor.exists_fieldOperator`: the operators near the zeros, with their values
  at the powers of `s`.
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite ClassicalLanglands DerivedGeometry
  DerivedGeometry.SmoothCrystals

noncomputable section

namespace SatakeTheory.CoarseFunctor

theorem functionOperator_apply {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {W : X.left.Opens} (f g : Γ(X.left, W)) : (functionOperator W f).1 ⟨W, le_rfl⟩ g = f * g :=
  congrArg (· * g) (restrictSections_self X W f)

attribute [local instance] sectionsAlgebra

section Fields

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W₀ V : X.left.Opens}
  (h₀ : IsAffineOpen W₀) {θ : Derivation k Γ(X.left, W₀) Γ(X.left, W₀)} {P : OperatorsOn W₀}
  (hP : ∀ a, P.1 ⟨W₀, le_rfl⟩ a = θ a)

include h₀ hP in
/-- Vector fields obey the Leibniz rule. -/
theorem field_mul (r : Γ(X.left, W₀)) :
    P * functionOperator W₀ r = functionOperator W₀ r * P + functionOperator W₀ (θ r) := by
  refine (openOperatorsEquiv h₀).injective (Subtype.ext (LinearMap.ext fun s => ?_))
  change P.1 ⟨W₀, le_rfl⟩ ((functionOperator W₀ r).1 ⟨W₀, le_rfl⟩ s) =
    (functionOperator W₀ r).1 ⟨W₀, le_rfl⟩ (P.1 ⟨W₀, le_rfl⟩ s) +
      (functionOperator W₀ (θ r)).1 ⟨W₀, le_rfl⟩ s
  rw [functionOperator_apply, functionOperator_apply, functionOperator_apply, hP, hP, θ.leibniz,
    smul_eq_mul, smul_eq_mul, mul_comm s]

variable [AlgebraicGeometry.IsIntegral X.left] [Nonempty W₀] {K : Type*} [Field K] [Algebra k K]
  (E : X.left.functionField →+* K) (D : Derivation k K K)
  (hD : ∀ a, D (E (X.left.germToFunctionField W₀ a)) = E (X.left.germToFunctionField W₀ (θ a)))

include h₀ hP hD in
/-- **Vector fields on smaller opens** act as derivations of a field of expansions. -/
theorem germToFunctionField_field [Nonempty V] (hV : V ≤ W₀) (r : Γ(X.left, V)) :
    E (X.left.germToFunctionField V (P.1 ⟨V, hV⟩ r)) = D (E (X.left.germToFunctionField V r)) := by
  let _ := (X.left.germToFunctionField W₀).hom.toAlgebra
  have : IsFractionRing Γ(X.left, W₀) X.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen X.left _ h₀
  let g := E.comp (X.left.germToFunctionField V).hom
  let g₀ := E.comp (X.left.germToFunctionField W₀).hom
  have hg (a : Γ(X.left, W₀)) : g (restrictSections X hV a) = g₀ a :=
    congrArg E (germToFunctionField_restrictSections hV a)
  obtain ⟨p, q, hq, h⟩ := IsFractionRing.div_surjective Γ(X.left, W₀)
    (X.left.germToFunctionField V r)
  have hq' : X.left.germToFunctionField W₀ q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Γ(X.left, W₀) X.left.functionField)).2
      (nonZeroDivisors.ne_zero hq)
  have hq0 : g₀ q ≠ 0 := (map_ne_zero E).2 hq'
  have hqr : restrictSections X hV q * r = restrictSections X hV p := by
    refine X.left.germToFunctionField_injective V ?_
    rw [map_mul, germToFunctionField_restrictSections, germToFunctionField_restrictSections, ← h]
    exact mul_div_cancel₀ _ hq'
  have e₁ : P.1 ⟨V, hV⟩ (restrictSections X hV q * r) =
      restrictSections X hV q * P.1 ⟨V, hV⟩ r + restrictSections X hV (θ q) * r :=
    congrArg (fun Q : OperatorsOn W₀ => Q.1 ⟨V, hV⟩ r) (field_mul h₀ hP q)
  have e₂ : restrictSections X hV (θ p) = P.1 ⟨V, hV⟩ (restrictSections X hV p) := by
    rw [← hP]
    exact P.2.1 ⟨W₀, le_rfl⟩ ⟨V, hV⟩ hV p
  rw [hqr, ← e₂] at e₁
  have e₃ := congrArg g e₁
  have hD' (a) : D (g₀ a) = g₀ (θ a) := hD a
  rw [map_add, map_mul, map_mul, hg, hg, hg, ← hD', ← hD'] at e₃
  have e₄ := congrArg D (congrArg g hqr)
  rw [map_mul, hg, hg, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e₄
  refine mul_left_cancel₀ hq0 ?_
  change _ * g _ = _ * D (g r)
  linear_combination -e₃ - e₄

end Fields

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {W₀ W₁ : X.left.Opens}

attribute [local instance] leftFunctionsModule leftBasicOpenModule in
/-- **Operators off the zeros of a function have finite poles**, on the left. -/
theorem exists_resOperators_mul_eq (h₁ : IsAffineOpen W₁) {s : Γ(X.left, W₁)} {V : X.left.Opens}
    (hs : X.left.basicOpen s = V) (h : V ≤ W₁) (Q : OperatorsOn V) :
    ∃ (a : ℕ) (P : OperatorsOn W₁),
      resOperators h (functionOperator W₁ (s ^ a)) * Q = resOperators h P := by
  subst hs
  have := isLocalizedModule_restrictOperatorsLeft s h₁
  obtain ⟨⟨P, _, n, rfl⟩, hP⟩ := IsLocalizedModule.surj (Submonoid.powers s)
    (restrictOperatorsLeft s) Q
  exact ⟨n, P, (congrArg (· * Q) (restrictOperators_mulOn_res X h (s ^ n))).trans hP⟩

variable [AlgebraicGeometry.IsIntegral X.left] [Nonempty W₀] [Nonempty W₁]
  [Nonempty (W₀ ⊓ W₁ : X.left.Opens)] [X.left.IsSeparated] (h₀ : IsAffineOpen W₀)
  (h₁ : IsAffineOpen W₁) {s : Γ(X.left, W₁)} (hs : X.left.basicOpen s = W₀ ⊓ W₁)
  (θ : Derivation k Γ(X.left, W₀) Γ(X.left, W₀)) {K : Type*} [Field K] [Algebra k K]
  (E : X.left.functionField →+* K) (D : Derivation k K K)
  (hD : ∀ a, D (E (X.left.germToFunctionField W₀ a)) = E (X.left.germToFunctionField W₀ (θ a)))

include h₀ h₁ hD in
/-- **Vector fields have finite poles**, for all orders of the zeros at once. -/
theorem exists_fieldOperator : ∃ (P : OperatorsOn W₀) (d : ℕ) (g : Γ(X.left, W₁)),
    E (X.left.germToFunctionField W₁ g) * E (X.left.germToFunctionField W₁ s) =
      E (X.left.germToFunctionField W₁ s) ^ d * D (E (X.left.germToFunctionField W₁ s)) ∧
    ∀ n : ℤ, ∃ Q : OperatorsOn W₁, resOperators inf_le_left P * polePower hs.ge (-n) =
      polePower hs.ge (-(n + d)) * resOperators inf_le_right Q ∧
        ∀ b : ℕ, Q.1 ⟨W₁, le_rfl⟩ (s ^ b) = (b - n : ℤ) • (s ^ b * g) := by
  let V := W₀ ⊓ W₁
  let P : OperatorsOn W₀ := (openOperatorsEquiv h₀).symm
    ⟨θ, 1, Derivation.isDifferentialOperatorLE_one _⟩
  have hP (a) : P.1 ⟨W₀, le_rfl⟩ a = θ a := congr(($((openOperatorsEquiv h₀).apply_symm_apply
    ⟨θ, 1, Derivation.isDifferentialOperatorLE_one _⟩)).1 a)
  let i := E.comp (X.left.germToFunctionField V).hom
  let i₁ := E.comp (X.left.germToFunctionField W₁).hom
  let u := (isUnit_restrictSections hs.ge).unit
  obtain ⟨a, Q₁, hQ₁⟩ := exists_resOperators_mul_eq h₁ hs inf_le_right (resOperators inf_le_left P)
  obtain ⟨a', g, hg⟩ := exists_mul_restrictSections_pow_eq h₁ hs inf_le_right
    (P.1 ⟨V, inf_le_left⟩ u)
  have hi (r : Γ(X.left, W₁)) : i (restrictSections X inf_le_right r) = i₁ r :=
    congrArg E (germToFunctionField_restrictSections inf_le_right r)
  have hδi (r : Γ(X.left, V)) : i (P.1 ⟨V, inf_le_left⟩ r) = D (i r) :=
    germToFunctionField_field h₀ hP E D hD inf_le_left r
  have hui : i u = i₁ s := hi s
  have h0 : i₁ s ≠ 0 := hui ▸ (u.isUnit.map i).ne_zero
  have hz (m : ℤ) : i ↑(u ^ m) = i₁ s ^ m := by
    rw [← hui]
    exact (congrArg Units.val (map_zpow (Units.map i.toMonoidHom) u m)).trans
      (Units.val_zpow_eq_zpow_val _ m)
  have hgi : i₁ g = D (i₁ s) * i₁ s ^ a' := by
    rw [← hi, ← hg, map_mul, hδi, hui, hi, map_pow]
  let Q (n : ℤ) : OperatorsOn W₁ := functionOperator W₁ (s ^ (a' + 1)) * Q₁ -
    functionOperator W₁ (n • (s ^ a * g))
  have hQ (n : ℤ) (r : Γ(X.left, V)) : i ((Q n).1 ⟨V, inf_le_right⟩ r) =
      i₁ s ^ (a + a' + 1) * D (i r) - n * i₁ s ^ (a + a') * D (i₁ s) * i r := by
    have h : Q₁.1 ⟨V, inf_le_right⟩ r = restrictSections X (inf_le_right : V ≤ W₁) (s ^ a) *
        P.1 ⟨V, inf_le_left⟩ r :=
      (congrArg (fun Q : OperatorsOn V => Q.1 ⟨V, le_rfl⟩ r) hQ₁).symm
    change i (restrictSections X (inf_le_right : V ≤ W₁) (s ^ (a' + 1)) * Q₁.1 ⟨V, inf_le_right⟩ r -
      restrictSections X (inf_le_right : V ≤ W₁) (n • (s ^ a * g)) * r) = _
    rw [h, map_sub, map_mul, map_mul, map_mul, hi, hi, hi, hδi, map_zsmul, map_mul, map_pow,
      map_pow, hgi, zsmul_eq_mul]
    ring
  refine ⟨P, a + a' + 1, s ^ a * g, ?_, fun n => ⟨Q n, ?_, fun b => ?_⟩⟩
  · change i₁ (s ^ a * g) * i₁ s = i₁ s ^ _ * D (i₁ s)
    rw [map_mul, map_pow, hgi]
    ring
  · refine (openOperatorsEquiv (h₀.inf h₁)).injective (Subtype.ext (LinearMap.ext fun r => ?_))
    refine X.left.germToFunctionField_injective V (E.injective ?_)
    rw [polePower_eq, polePower_eq]
    change i (P.1 ⟨V, inf_le_left⟩ ((functionOperator V ↑(u ^ (-n))).1 ⟨V, le_rfl⟩ r)) =
      i ((functionOperator V ↑(u ^ (-(n + (a + a' + 1 : ℕ))))).1 ⟨V, le_rfl⟩
        ((Q n).1 ⟨V, inf_le_right⟩ r))
    have hm (m : ℤ) (r : Γ(X.left, V)) : i (↑(u ^ m) * r) = i₁ s ^ m * i r :=
      (map_mul i _ _).trans (congrArg (· * i r) (hz m))
    rw [functionOperator_apply, functionOperator_apply, hδi, hm, hm, hQ, Derivation.leibniz,
      Derivation.leibniz_zpow]
    have h1 : -(n + ((a + a' + 1 : ℕ) : ℤ)) = -n - (a + a' + 1 : ℕ) := by ring
    rw [h1]
    simp only [zpow_sub₀ h0, zpow_one, zpow_natCast, smul_eq_mul, zsmul_eq_mul, Int.cast_neg]
    field_simp
    ring
  · refine X.left.germToFunctionField_injective W₁ (E.injective ?_)
    change i₁ _ = i₁ _
    rw [← hi]
    have h : restrictSections X inf_le_right ((Q n).1 ⟨W₁, le_rfl⟩ (s ^ b)) =
        (Q n).1 ⟨V, inf_le_right⟩ (restrictSections X inf_le_right (s ^ b)) :=
      (Q n).2.1 ⟨W₁, le_rfl⟩ ⟨V, inf_le_right⟩ inf_le_right (s ^ b)
    rw [h, hQ, hi, map_pow, Derivation.leibniz_pow, map_zsmul, map_mul, map_mul, map_pow, map_pow,
      hgi]
    simp only [smul_eq_mul, zsmul_eq_mul, nsmul_eq_mul, Int.cast_sub, Int.cast_natCast]
    cases b with
    | zero => simp; ring
    | succ b => simp; ring

end SatakeTheory.CoarseFunctor

end
