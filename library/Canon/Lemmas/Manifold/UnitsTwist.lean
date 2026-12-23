import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.Lie.ClassicalTwist

/-!
# Classical twists on the Lie algebra of a group of units

The Lie algebra of the group of units `Rˣ` of a complete normed algebra `R` over `ℝ` is `R` with
the commutator as bracket, so that its Lie algebra structure is the one of the ring `R`.

* `LieRing.ext_of_bracket`: two Lie ring structures with the same addition and the same bracket
  are equal.
* `Units.lieRing_groupLieAlgebra`: the Lie ring structure of the Lie algebra of `Rˣ` is the
  commutator structure of `R`.
* `Units.isClassicalTwist_iff`, `Units.isClassicalYangBaxter_iff`: a pair of tensors is a
  classical twist datum on the Lie algebra of `Rˣ`, and a tensor solves the classical Yang–Baxter
  equation there, exactly when this holds for the commutator bracket of `R`.
* `Units.lie_eq_zero_of_mul_comm`, `Units.lie_self_eq_zero`: the brackets of the Lie algebra of
  `Rˣ` vanish when `R` is commutative, and those of the Lie algebra of `𝕜ˣ` for every complete
  nontrivially normed field `𝕜`.
* `Units.isClassicalTwist_self`: on the Lie algebra of `𝕜ˣ`, the zero tensor is a classical twist
  for `a (1 ⊗ 1)` when `a ≠ 0`.
* `Units.isClassicalTwist_prod`: on the Lie algebra of the torus `(ℝ × ℝ)ˣ`, with `e₁ = (1, 0)`
  and `e₂ = (0, 1)`, the tensor `e₁ ⊗ e₂ - e₂ ⊗ e₁` is a classical twist for
  `e₁ ⊗ e₁ + e₂ ⊗ e₂`.
-/

open scoped Manifold TensorProduct

noncomputable section

/-- Two Lie ring structures on `L` with the same additive group structure and the same bracket
are equal. -/
theorem LieRing.ext_of_bracket {L : Type*} (i₁ i₂ : LieRing L)
    (h₁ : i₁.toAddCommGroup = i₂.toAddCommGroup)
    (h₂ : ∀ x y : L, @Bracket.bracket L L i₁.toBracket x y =
      @Bracket.bracket L L i₂.toBracket x y) : i₁ = i₂ := by
  cases i₁ with
  | @mk g₁ b₁ _ _ _ _ =>
  cases i₂ with
  | @mk g₂ b₂ _ _ _ _ =>
  cases h₁
  have hb : b₁ = b₂ := by
    cases b₁
    cases b₂
    congr
    funext x y
    exact h₂ x y
  subst hb
  rfl

/-- Two Lie algebra structures over `ℝ` for the same Lie ring structure and the same scalar
multiplication are equal. -/
theorem LieAlgebra.heq_of_module {L : Type*} (i₁ i₂ : LieRing L) (a₁ : @LieAlgebra ℝ L _ i₁)
    (a₂ : @LieAlgebra ℝ L _ i₂) (h : i₁ = i₂) (hm : a₁.toModule ≍ a₂.toModule) : a₁ ≍ a₂ := by
  subst h
  cases a₁
  cases a₂
  cases hm
  rfl

/-- The predicate of classical twists depends on the Lie algebra structure only. -/
theorem LieAlgebra.isClassicalTwist_heq {L : Type*} (i₁ i₂ : LieRing L)
    (a₁ : @LieAlgebra ℝ L _ i₁) (a₂ : @LieAlgebra ℝ L _ i₂) (h₁ : i₁ = i₂) (h₂ : a₁ ≍ a₂) :
    @LieAlgebra.IsClassicalTwist ℝ L _ i₁ a₁ ≍ @LieAlgebra.IsClassicalTwist ℝ L _ i₂ a₂ := by
  subst h₁
  cases h₂
  rfl

/-- The classical Yang–Baxter equation depends on the Lie algebra structure only. -/
theorem LieAlgebra.isClassicalYangBaxter_heq {L : Type*} (i₁ i₂ : LieRing L)
    (a₁ : @LieAlgebra ℝ L _ i₁) (a₂ : @LieAlgebra ℝ L _ i₂) (h₁ : i₁ = i₂) (h₂ : a₁ ≍ a₂) :
    @LieAlgebra.IsClassicalYangBaxter ℝ L _ i₁ a₁ ≍
      @LieAlgebra.IsClassicalYangBaxter ℝ L _ i₂ a₂ := by
  subst h₁
  cases h₂
  rfl

namespace Units

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The Lie ring structure of the Lie algebra of `Rˣ` is the commutator structure of `R`. -/
theorem lieRing_groupLieAlgebra :
    (inferInstance : LieRing (GroupLieAlgebra 𝓘(ℝ, R) Rˣ)) =
      (LieRing.ofAssociativeRing : LieRing R) :=
  LieRing.ext_of_bracket _ _ rfl fun x y => Units.lie_eq_mul_sub_mul x y

/-- A pair of tensors is a classical twist datum on the Lie algebra of `Rˣ` exactly when it is
one for the commutator bracket of `R`. -/
theorem isClassicalTwist_iff (c t : R ⊗[ℝ] R) :
    LieAlgebra.IsClassicalTwist (L := GroupLieAlgebra 𝓘(ℝ, R) Rˣ) ℝ c t ↔
      @LieAlgebra.IsClassicalTwist ℝ R _ LieRing.ofAssociativeRing
        LieAlgebra.ofAssociativeAlgebra c t := by
  have h := LieAlgebra.isClassicalTwist_heq (L := R)
    (inferInstanceAs (LieRing (GroupLieAlgebra 𝓘(ℝ, R) Rˣ))) LieRing.ofAssociativeRing
    (inferInstanceAs (LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, R) Rˣ)))
    LieAlgebra.ofAssociativeAlgebra lieRing_groupLieAlgebra
    (LieAlgebra.heq_of_module (L := R) _ _ _ _ lieRing_groupLieAlgebra HEq.rfl)
  exact Iff.of_eq (congrFun (congrFun (eq_of_heq h) c) t)

/-- A tensor solves the classical Yang–Baxter equation on the Lie algebra of `Rˣ` exactly when
it does for the commutator bracket of `R`. -/
theorem isClassicalYangBaxter_iff (r : R ⊗[ℝ] R) :
    LieAlgebra.IsClassicalYangBaxter (L := GroupLieAlgebra 𝓘(ℝ, R) Rˣ) ℝ r ↔
      @LieAlgebra.IsClassicalYangBaxter ℝ R _ LieRing.ofAssociativeRing
        LieAlgebra.ofAssociativeAlgebra r := by
  have h := LieAlgebra.isClassicalYangBaxter_heq (L := R)
    (inferInstanceAs (LieRing (GroupLieAlgebra 𝓘(ℝ, R) Rˣ))) LieRing.ofAssociativeRing
    (inferInstanceAs (LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, R) Rˣ)))
    LieAlgebra.ofAssociativeAlgebra lieRing_groupLieAlgebra
    (LieAlgebra.heq_of_module (L := R) _ _ _ _ lieRing_groupLieAlgebra HEq.rfl)
  exact Iff.of_eq (congrFun (eq_of_heq h) r)

/-- The brackets of the Lie algebra of `Rˣ` vanish when `R` is commutative. -/
theorem lie_eq_zero_of_mul_comm (hR : ∀ a b : R, a * b = b * a)
    (v w : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) : ⁅v, w⁆ = 0 :=
  (Units.lie_eq_mul_sub_mul v w).trans (sub_eq_zero.2 (hR _ _))

/-- The brackets of the Lie algebra of `𝕜ˣ` vanish: the Lie algebra is one-dimensional. -/
theorem lie_self_eq_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (v w : GroupLieAlgebra 𝓘(𝕜, 𝕜) 𝕜ˣ) : ⁅v, w⁆ = 0 := by
  have hv : v = (@id 𝕜 v) • (@id (GroupLieAlgebra 𝓘(𝕜, 𝕜) 𝕜ˣ) (1 : 𝕜)) := (mul_one (@id 𝕜 v)).symm
  have hw : w = (@id 𝕜 w) • (@id (GroupLieAlgebra 𝓘(𝕜, 𝕜) 𝕜ˣ) (1 : 𝕜)) := (mul_one (@id 𝕜 w)).symm
  rw [hv, hw, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- On the Lie algebra of the multiplicative group `𝕜ˣ`, for `a ≠ 0` the element `a (1 ⊗ 1)` is
nondegenerate, invariant and symmetric, and the zero tensor is a classical twist for it. -/
theorem isClassicalTwist_self {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {a : 𝕜}
    (ha : a ≠ 0) :
    LieAlgebra.IsClassicalTwist (L := GroupLieAlgebra 𝓘(𝕜, 𝕜) 𝕜ˣ) 𝕜
      (a • ((1 : 𝕜) ⊗ₜ[𝕜] (1 : 𝕜))) 0 := by
  have hval : ∀ ξ : Module.Dual 𝕜 𝕜,
      TensorProduct.lid 𝕜 𝕜 (ξ.rTensor 𝕜 (a • ((1 : 𝕜) ⊗ₜ[𝕜] (1 : 𝕜)))) = a * ξ 1 := by
    intro ξ
    simp
  have hc : TensorProduct.comm 𝕜 𝕜 𝕜 (a • ((1 : 𝕜) ⊗ₜ[𝕜] (1 : 𝕜))) =
      a • ((1 : 𝕜) ⊗ₜ[𝕜] (1 : 𝕜)) := by
    simp
  have hb : Function.Bijective fun ξ : Module.Dual 𝕜 𝕜 =>
      TensorProduct.lid 𝕜 𝕜 (ξ.rTensor 𝕜 (a • ((1 : 𝕜) ⊗ₜ[𝕜] (1 : 𝕜)))) := by
    refine ⟨fun ξ η h => ?_, fun y => ?_⟩
    · have h1 : ξ 1 = η 1 := _root_.mul_left_cancel₀ ha (((hval ξ).symm.trans h).trans (hval η))
      refine LinearMap.ext fun x => ?_
      have hx : ∀ ζ : Module.Dual 𝕜 𝕜, ζ x = x * ζ 1 := fun ζ => by
        have := ζ.map_smul x 1
        rwa [_root_.smul_eq_mul, _root_.mul_one, _root_.smul_eq_mul] at this
      rw [hx ξ, hx η, h1]
    · refine ⟨(a⁻¹ * y) • LinearMap.id, (hval _).trans ?_⟩
      rw [LinearMap.smul_apply, LinearMap.id_apply, _root_.smul_eq_mul, _root_.mul_one,
        _root_.mul_inv_cancel_left₀ ha]
  exact LieAlgebra.isClassicalTwist_of_lie_eq_zero lie_self_eq_zero hc hb (Submodule.zero_mem _)

/-- On the Lie algebra of the split torus `(ℝ × ℝ)ˣ`, which is abelian, with `e₁ = (1, 0)` and
`e₂ = (0, 1)`: the element `e₁ ⊗ e₁ + e₂ ⊗ e₂` is nondegenerate, invariant and symmetric, and
`e₁ ⊗ e₂ - e₂ ⊗ e₁` is a classical twist for it. -/
theorem isClassicalTwist_prod :
    LieAlgebra.IsClassicalTwist (L := GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)ˣ) ℝ
      (((1 : ℝ), (0 : ℝ)) ⊗ₜ[ℝ] ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) ⊗ₜ[ℝ] ((0 : ℝ), (1 : ℝ)))
      (((1 : ℝ), (0 : ℝ)) ⊗ₜ[ℝ] ((0 : ℝ), (1 : ℝ)) -
        ((0 : ℝ), (1 : ℝ)) ⊗ₜ[ℝ] ((1 : ℝ), (0 : ℝ))) := by
  have hval : ∀ ξ : Module.Dual ℝ (ℝ × ℝ), TensorProduct.lid ℝ (ℝ × ℝ) (ξ.rTensor (ℝ × ℝ)
      (((1 : ℝ), (0 : ℝ)) ⊗ₜ[ℝ] ((1 : ℝ), (0 : ℝ)) +
        ((0 : ℝ), (1 : ℝ)) ⊗ₜ[ℝ] ((0 : ℝ), (1 : ℝ)))) = (ξ (1, 0), ξ (0, 1)) := by
    intro ξ
    simp
  have hc : TensorProduct.comm ℝ (ℝ × ℝ) (ℝ × ℝ)
      (((1 : ℝ), (0 : ℝ)) ⊗ₜ[ℝ] ((1 : ℝ), (0 : ℝ)) +
        ((0 : ℝ), (1 : ℝ)) ⊗ₜ[ℝ] ((0 : ℝ), (1 : ℝ))) =
      ((1 : ℝ), (0 : ℝ)) ⊗ₜ[ℝ] ((1 : ℝ), (0 : ℝ)) +
        ((0 : ℝ), (1 : ℝ)) ⊗ₜ[ℝ] ((0 : ℝ), (1 : ℝ)) := by
    simp
  have hb : Function.Bijective fun ξ : Module.Dual ℝ (ℝ × ℝ) =>
      TensorProduct.lid ℝ (ℝ × ℝ) (ξ.rTensor (ℝ × ℝ)
        (((1 : ℝ), (0 : ℝ)) ⊗ₜ[ℝ] ((1 : ℝ), (0 : ℝ)) +
          ((0 : ℝ), (1 : ℝ)) ⊗ₜ[ℝ] ((0 : ℝ), (1 : ℝ)))) := by
    refine ⟨fun ξ η h => ?_, fun y => ?_⟩
    · have h' := ((hval ξ).symm.trans h).trans (hval η)
      refine LinearMap.ext fun x => ?_
      have hx : ∀ ζ : Module.Dual ℝ (ℝ × ℝ), ζ x = x.1 * ζ (1, 0) + x.2 * ζ (0, 1) := fun ζ => by
        have e : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        conv_lhs => rw [e]
        rw [map_add, map_smul, map_smul, _root_.smul_eq_mul, _root_.smul_eq_mul]
      have h1 : ξ (1, 0) = η (1, 0) := congrArg Prod.fst h'
      have h2 : ξ (0, 1) = η (0, 1) := congrArg Prod.snd h'
      rw [hx ξ, hx η, h1, h2]
    · refine ⟨y.1 • LinearMap.fst ℝ ℝ ℝ + y.2 • LinearMap.snd ℝ ℝ ℝ, (hval _).trans ?_⟩
      ext <;> simp
  exact LieAlgebra.isClassicalTwist_of_lie_eq_zero (lie_eq_zero_of_mul_comm mul_comm) hc hb
    (Submodule.subset_span ⟨_, _, rfl⟩)

end Units
