import Canon.Lemmas.QuantumTorus.DilogTwist
import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.QuantumTorus.MutationFractionField
import Canon.Lemmas.QuantumTorus.Pentagon

/-!
# Relations between quantum mutations of skew fields of fractions of quantum tori

The coordinate change of Chekhov and Fock attached to a diagonal exchange is an algebra map
`Φ` from the skew field of fractions of one quantum torus to that of another, given on the
generators by

`Φ (e x) = F_(ω (M x) v) (e v) * e (M x)`,

where `v` is the exchanged direction, `M` is an additive map of the lattices (the monomial
part) and `F_s` is the finite dilogarithm ratio `Skein.dilogRatio`. This file names that property
of `Φ` and proves the relations between such maps that hold for formal reasons, independently of
how the maps are constructed:

* `IsMutation.ext`: a quantum mutation is determined by its direction and monomial part;
* `IsMutation.comp_isMonomial`, `IsMonomial.comp_isMutation`: naturality under monomial maps;
* `IsMutation.comp_eq_id`: the mutations in the two senses of one exchange are inverse;
* `IsMutation.comp_comm`: mutations in orthogonal directions commute;
* `IsMutation.pentagon`: five mutations alternately in two directions `a`, `b` with
  `ω a b = ± 1` compose to the exchange of `a` and `b`.

It also constructs such a map, `flipEquiv`, from an isometry of lattices and a direction.

## Main definitions

* `Skein.QuantumTorus.FractionField.IsMonomial N Ψ`: `Ψ (e x) = e (N x)`.
* `Skein.QuantumTorus.FractionField.IsMutation M v Φ`: the displayed formula.
* `Skein.QuantumTorus.FractionField.IsPentagonStep ω ω' M a b`: the lattice data of one of the
  five exchanges of the pentagon.
* `Skein.QuantumTorus.FractionField.monomialEquiv`: the isomorphism of skew fields of fractions
  induced by an isometry of lattices.
* `Skein.QuantumTorus.FractionField.flipEquiv`: the quantum mutation with a given direction
  and monomial part, as an isomorphism of skew fields of fractions.
-/

namespace Skein

namespace QuantumTorus

namespace FractionField

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ}

section Generators

variable {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The images of the generators of a quantum torus in its skew field of fractions form a
family twisted by the form of the quantum torus. -/
theorem isTwisted_toFractionField_e (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) :
    IsTwisted q ω (fun x => toFractionField (R := R) q ω (e q ω x)) :=
  ⟨by simp only [e_zero, map_one], fun x y => toFractionField_e_mul x y⟩

/-- The factors `1 + q ^ (2 a + 1) • e v` of the dilogarithm ratios at a generator `e v`,
`v ≠ 0`, do not vanish in the skew field of fractions. -/
theorem dilogFactor_toFractionField_e_ne_zero {v : Λ} (hv : v ≠ 0) (a : ℤ) :
    dilogFactor q (toFractionField (R := R) q ω (e q ω v)) a ≠ 0 := by
  have h : dilogFactor q (toFractionField (R := R) q ω (e q ω v)) a =
      toFractionField q ω (1 + ((q ^ (2 * a + 1) : Rˣ) : R) • e q ω v) := by
    rw [dilogFactor, map_add, map_one, map_smul]
  rw [h]
  exact toFractionField_ne_zero (one_add_smul_e_ne_zero _ hv)

end Generators

section Hom

variable {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}

/-- An algebra map between skew fields of fractions of quantum tori maps the dilogarithm ratios
`F_s(x)` to the ratios `F_s(f x)`. -/
theorem map_dilogRatio (f : FractionField R q ω' →ₐ[R] FractionField R q ω)
    (x : FractionField R q ω') (s : ℤ) : f (dilogRatio q x s) = dilogRatio q (f x) s :=
  DilogTwist.map_ratio (D := FractionField R q ω') (E := FractionField R q ω) f q x s

/-- Two algebra maps between skew fields of fractions of quantum tori that agree on the
generators are equal. -/
theorem algHom_ext_e' {φ ψ : FractionField R q ω' →ₐ[R] FractionField R q ω}
    (h : ∀ a : Λ', φ (toFractionField q ω' (e q ω' a)) = ψ (toFractionField q ω' (e q ω' a))) :
    φ = ψ :=
  algHom_ext_e (A := FractionField R q ω) h

end Hom

section Predicates

variable {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}
  {Λ'' : Type*} [AddCommGroup Λ''] [UniqueSums Λ''] {ω'' : Λ'' →+ Λ'' →+ ℤ}

/-- The algebra map `Ψ` between skew fields of fractions of quantum tori is *monomial* along the
lattice map `N`: it sends the generator `e x` to the generator `e (N x)`. -/
def IsMonomial (N : Λ' →+ Λ) (Ψ : FractionField R q ω' →ₐ[R] FractionField R q ω) : Prop :=
  ∀ x, Ψ (toFractionField q ω' (e q ω' x)) = toFractionField q ω (e q ω (N x))

/-- The algebra map `Φ` between skew fields of fractions of quantum tori is a *quantum mutation*
in the direction `v` with monomial part `M`: it sends the generator `e x` to
`F_(ω (M x) v) (e v) * e (M x)`, where `F_s` is the finite dilogarithm ratio. -/
def IsMutation (M : Λ' →+ Λ) (v : Λ) (Φ : FractionField R q ω' →ₐ[R] FractionField R q ω) :
    Prop :=
  ∀ x, Φ (toFractionField q ω' (e q ω' x)) =
    dilogRatio q (toFractionField q ω (e q ω v)) (ω (M x) v) *
      toFractionField q ω (e q ω (M x))

/-- A monomial map is determined by its lattice map. -/
theorem IsMonomial.ext {N : Λ' →+ Λ} {Ψ₁ Ψ₂ : FractionField R q ω' →ₐ[R] FractionField R q ω}
    (h₁ : IsMonomial N Ψ₁) (h₂ : IsMonomial N Ψ₂) : Ψ₁ = Ψ₂ :=
  algHom_ext_e' fun x => (h₁ x).trans (h₂ x).symm

/-- A quantum mutation is determined by its direction and its monomial part. -/
theorem IsMutation.ext {M : Λ' →+ Λ} {v : Λ}
    {Φ₁ Φ₂ : FractionField R q ω' →ₐ[R] FractionField R q ω}
    (h₁ : IsMutation M v Φ₁) (h₂ : IsMutation M v Φ₂) : Φ₁ = Φ₂ :=
  algHom_ext_e' fun x => (h₁ x).trans (h₂ x).symm

/-- The identity is monomial along the identity. -/
theorem isMonomial_id : IsMonomial (AddMonoidHom.id Λ) (AlgHom.id R (FractionField R q ω)) :=
  fun _ => rfl

/-- A composite of monomial maps is monomial along the composite of the lattice maps. -/
theorem IsMonomial.comp {N : Λ' →+ Λ} {N' : Λ'' →+ Λ'}
    {Ψ : FractionField R q ω' →ₐ[R] FractionField R q ω}
    {Ψ' : FractionField R q ω'' →ₐ[R] FractionField R q ω'}
    (h : IsMonomial N Ψ) (h' : IsMonomial N' Ψ') : IsMonomial (N.comp N') (Ψ.comp Ψ') := by
  intro x
  rw [AlgHom.comp_apply, h' x, h (N' x), AddMonoidHom.comp_apply]

/-- A quantum mutation preceded by a monomial map is a quantum mutation in the same
direction. -/
theorem IsMutation.comp_isMonomial {M : Λ' →+ Λ} {v : Λ} {N : Λ'' →+ Λ'}
    {Φ : FractionField R q ω' →ₐ[R] FractionField R q ω}
    {Ψ : FractionField R q ω'' →ₐ[R] FractionField R q ω'}
    (hΦ : IsMutation M v Φ) (hΨ : IsMonomial N Ψ) : IsMutation (M.comp N) v (Φ.comp Ψ) := by
  intro x
  rw [AlgHom.comp_apply, hΨ x, hΦ (N x), AddMonoidHom.comp_apply]

/-- A quantum mutation followed by a monomial map along an isometry `N` is a quantum mutation in
the direction `N v`. -/
theorem IsMonomial.comp_isMutation {M : Λ'' →+ Λ'} {v : Λ'} {N : Λ' →+ Λ}
    {Ψ : FractionField R q ω' →ₐ[R] FractionField R q ω}
    {Φ : FractionField R q ω'' →ₐ[R] FractionField R q ω'}
    (hΨ : IsMonomial N Ψ) (hN : ∀ x y, ω (N x) (N y) = ω' x y) (hΦ : IsMutation M v Φ) :
    IsMutation (N.comp M) (N v) (Ψ.comp Φ) := by
  intro x
  rw [AlgHom.comp_apply, hΦ x, map_mul, map_dilogRatio, hΨ v, hΨ (M x),
    AddMonoidHom.comp_apply, hN]

end Predicates

section Relations

variable {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}

/-- The product of the dilogarithm ratios of a generator and of its inverse at opposite indices
acts on the generators as the transvection `y ↦ y + ω y v • v`. -/
theorem dilogRatio_inv_mul_dilogRatio_mul (hω : ∀ x, ω x x = 0) (v y : Λ) :
    dilogRatio q (toFractionField (R := R) q ω (e q ω v))⁻¹ (-ω y v) *
        (dilogRatio q (toFractionField q ω (e q ω v)) (ω y v) *
          toFractionField q ω (e q ω y)) =
      toFractionField q ω (e q ω (y + ω y v • v)) := by
  have hX := isTwisted_toFractionField_e (R := R) q ω
  rcases eq_or_ne v 0 with rfl | hv
  · rw [map_zero, neg_zero, dilogRatio_zero, dilogRatio_zero, one_mul, one_mul, smul_zero,
      add_zero]
  · have hz : (toFractionField (R := R) q ω (e q ω v)) ^ (ω y v) =
        toFractionField q ω (e q ω (ω y v • v)) := hX.zpow hω v (ω y v)
    have hm : toFractionField (R := R) q ω (e q ω (ω y v • v)) * toFractionField q ω (e q ω y) =
        ((q ^ ω (ω y v • v) y : Rˣ) : R) • toFractionField q ω (e q ω (ω y v • v + y)) :=
      hX.mul _ _
    have he : ω (ω y v • v) y = -(ω y v * ω y v) := by
      rw [map_zsmul, AddMonoidHom.smul_apply, form_antisymm hω v y, smul_eq_mul, mul_neg]
    rw [← mul_assoc, DilogTwist.ratio_inv_neg_mul_ratio (hX.ne_zero v)
      (dilogFactor_toFractionField_e_ne_zero hv), hz, smul_mul_assoc, hm, he, smul_smul,
      ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul, add_comm]

/-- **Involutivity of quantum mutations.** Let `Φ` be a quantum mutation in the direction `v`
with monomial part `M`, an isometry that sends `v'` to `-v`, and let `Φ'` be a quantum mutation
in the opposite sense, in the direction `v'` with monomial part `M'`. If `M ∘ M'` is the
transvection `x ↦ x - ω x v • v`, then `Φ ∘ Φ'` is the identity. -/
theorem IsMutation.comp_eq_id {M : Λ' →+ Λ} {M' : Λ →+ Λ'} {v : Λ} {v' : Λ'}
    {Φ : FractionField R q ω' →ₐ[R] FractionField R q ω}
    {Φ' : FractionField R q ω →ₐ[R] FractionField R q ω'}
    (hΦ : IsMutation M v Φ) (hΦ' : IsMutation M' v' Φ')
    (hω : ∀ x, ω x x = 0) (hM : ∀ x y, ω (M x) (M y) = ω' x y)
    (hMv : M v' = -v) (hMM' : ∀ x, M (M' x) = x - ω x v • v) :
    Φ.comp Φ' = AlgHom.id R (FractionField R q ω) := by
  have hX := isTwisted_toFractionField_e (R := R) q ω
  refine algHom_ext_e' fun x => ?_
  have h1 : Φ (toFractionField q ω' (e q ω' v')) = (toFractionField q ω (e q ω v))⁻¹ := by
    rw [hΦ v', hMv, map_neg, AddMonoidHom.neg_apply, hω, neg_zero, dilogRatio_zero, one_mul]
    exact hX.map_neg hω v
  have h3 : ω (M (M' x)) v = ω x v := by
    rw [hMM', map_sub, AddMonoidHom.sub_apply, map_zsmul, AddMonoidHom.smul_apply, hω,
      smul_zero, sub_zero]
  have h2 : ω' (M' x) v' = -ω (M (M' x)) v := by
    rw [← hM, hMv, map_neg]
  rw [AlgHom.comp_apply, hΦ' x, map_mul, map_dilogRatio, h1, hΦ (M' x), h2,
    dilogRatio_inv_mul_dilogRatio_mul hω, h3, hMM', sub_add_cancel, AlgHom.id_apply]

/-- **Commutation of quantum mutations in orthogonal directions.** Let `Φ₁`, `Φ₂` be quantum
mutations into the same skew field in directions `v`, `w` with `ω v w = 0`, with isometric
monomial parts `M₁`, `M₂`, followed by quantum mutations `Φ₁₂` in the direction `w₁` with
`M₁ w₁ = w` and `Φ₂₁` in the direction `v₂` with `M₂ v₂ = v`. If the composites of the monomial
parts agree, then `Φ₁ ∘ Φ₁₂ = Φ₂ ∘ Φ₂₁`. -/
theorem IsMutation.comp_comm {Λ₁ : Type*} [AddCommGroup Λ₁] [UniqueSums Λ₁]
    {ω₁ : Λ₁ →+ Λ₁ →+ ℤ} {Λ₂ : Type*} [AddCommGroup Λ₂] [UniqueSums Λ₂] {ω₂ : Λ₂ →+ Λ₂ →+ ℤ}
    {M₁ : Λ₁ →+ Λ} {M₂ : Λ₂ →+ Λ} {M₁₂ : Λ' →+ Λ₁} {M₂₁ : Λ' →+ Λ₂} {v w : Λ} {w₁ : Λ₁}
    {v₂ : Λ₂}
    {Φ₁ : FractionField R q ω₁ →ₐ[R] FractionField R q ω}
    {Φ₂ : FractionField R q ω₂ →ₐ[R] FractionField R q ω}
    {Φ₁₂ : FractionField R q ω' →ₐ[R] FractionField R q ω₁}
    {Φ₂₁ : FractionField R q ω' →ₐ[R] FractionField R q ω₂}
    (hΦ₁ : IsMutation M₁ v Φ₁) (hΦ₂ : IsMutation M₂ w Φ₂)
    (hΦ₁₂ : IsMutation M₁₂ w₁ Φ₁₂) (hΦ₂₁ : IsMutation M₂₁ v₂ Φ₂₁)
    (hω : ∀ x, ω x x = 0) (hM₁ : ∀ x y, ω (M₁ x) (M₁ y) = ω₁ x y)
    (hM₂ : ∀ x y, ω (M₂ x) (M₂ y) = ω₂ x y) (hw : M₁ w₁ = w) (hv : M₂ v₂ = v)
    (hvw : ω v w = 0) (hMM : ∀ x, M₁ (M₁₂ x) = M₂ (M₂₁ x)) :
    Φ₁.comp Φ₁₂ = Φ₂.comp Φ₂₁ := by
  have hX := isTwisted_toFractionField_e (R := R) q ω
  have hwv : ω w v = 0 := by rw [form_antisymm hω w v, hvw, neg_zero]
  have hc : Commute (toFractionField (R := R) q ω (e q ω v)) (toFractionField q ω (e q ω w)) := by
    have h := hX.mul_comm' v w
    rw [hvw, hwv, sub_zero, zpow_zero, Units.val_one, one_smul] at h
    exact h
  refine algHom_ext_e' fun x => ?_
  have h1 : Φ₁ (toFractionField q ω₁ (e q ω₁ w₁)) = toFractionField q ω (e q ω w) := by
    rw [hΦ₁ w₁, hw, hwv, dilogRatio_zero, one_mul]
  have h2 : Φ₂ (toFractionField q ω₂ (e q ω₂ v₂)) = toFractionField q ω (e q ω v) := by
    rw [hΦ₂ v₂, hv, hvw, dilogRatio_zero, one_mul]
  have h3 : ω₁ (M₁₂ x) w₁ = ω (M₂ (M₂₁ x)) w := by rw [← hM₁, hw, hMM]
  have h4 : ω₂ (M₂₁ x) v₂ = ω (M₂ (M₂₁ x)) v := by rw [← hM₂, hv]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hΦ₁₂ x, hΦ₂₁ x, map_mul, map_mul, map_dilogRatio,
    map_dilogRatio, h1, h2, hΦ₁ (M₁₂ x), hΦ₂ (M₂₁ x), h3, h4, hMM, ← mul_assoc, ← mul_assoc,
    (DilogTwist.commute_ratio_ratio hc.symm _ _).eq]

/-- The dilogarithm ratio of a generator at a negative index, applied to a generator shifted
along the direction: if `ω v y = n ≥ 0`, then
`F_{-n}(e v) * e (y + n v) = ((1 + q (e v)⁻¹) ⋯ (1 + q^(2n-1) (e v)⁻¹))⁻¹ * e y`. -/
theorem dilogRatio_neg_mul_toFractionField_e (hω : ∀ x, ω x x = 0) (v y : Λ) (n : ℕ)
    (h : ω v y = n) :
    dilogRatio q (toFractionField (R := R) q ω (e q ω v)) (-(n : ℤ)) *
        toFractionField q ω (e q ω (y + n • v)) =
      (dilogPoly q (toFractionField (R := R) q ω (e q ω v))⁻¹ n)⁻¹ *
        toFractionField q ω (e q ω y) := by
  have hX := isTwisted_toFractionField_e (R := R) q ω
  rcases eq_or_ne v 0 with rfl | hv
  · have hn : n = 0 := by
      rw [map_zero, AddMonoidHom.zero_apply] at h
      exact_mod_cast h.symm
    subst hn
    rw [Nat.cast_zero, neg_zero, dilogRatio_zero, one_mul, zero_smul, add_zero, dilogPoly_zero,
      inv_one, one_mul]
  · have h1 : ω (y + n • v) v = -(n : ℤ) := by
      rw [map_add, AddMonoidHom.add_apply, map_nsmul, AddMonoidHom.nsmul_apply, hω, smul_zero,
        add_zero, form_antisymm hω y v, h]
    have h2 := dilogRatio_inv_mul_dilogRatio_mul (R := R) (q := q) hω v (y + n • v)
    rw [h1, neg_neg, dilogRatio_natCast] at h2
    have h3 : y + n • v + -(n : ℤ) • v = y := by
      rw [neg_smul, natCast_zsmul, add_neg_cancel_right]
    rw [h3] at h2
    have hne : dilogPoly q (toFractionField (R := R) q ω (e q ω v))⁻¹ n ≠ 0 :=
      dilogPoly_ne_zero (DilogTwist.factor_inv_ne_zero (hX.ne_zero v)
        (dilogFactor_toFractionField_e_ne_zero hv)) n
    rw [← h2, inv_mul_cancel_left₀ hne]

end Relations

section Pentagon

variable {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ]

/-- The lattice data of one step of the pentagon, in the direction `a` with second direction
`b`: the additive map `M` carries the form `ω'` to `ω`, reverses `a`, moves every vector by a
multiple of `a`, and sends `b` to `b + a` or to `b` according as `ω a b` is `1` or not. -/
def IsPentagonStep (ω ω' : Λ →+ Λ →+ ℤ) (M : Λ →+ Λ) (a b : Λ) : Prop :=
  (∀ x y, ω (M x) (M y) = ω' x y) ∧ M a = -a ∧
    (M b = b + if ω a b = 1 then a else 0) ∧ ∀ x, ∃ n : ℤ, M x = x + n • a

/-- **The pentagon relation for quantum mutations.** Five quantum mutations `Φ₀, …, Φ₄`,
alternately in the directions `a` and `b` with `ω₀ a b = ± 1`, whose monomial parts are steps
of the pentagon, compose to the monomial map along every isometry `P` from `ω₅` to `ω₀` that
exchanges `a` and `b` and moves every vector by a combination of `a` and `b`. -/
theorem IsMutation.pentagon {ω₀ ω₁ ω₂ ω₃ ω₄ ω₅ : Λ →+ Λ →+ ℤ} {M₀ M₁ M₂ M₃ M₄ P : Λ →+ Λ}
    {a b : Λ}
    {Φ₀ : FractionField R q ω₁ →ₐ[R] FractionField R q ω₀}
    {Φ₁ : FractionField R q ω₂ →ₐ[R] FractionField R q ω₁}
    {Φ₂ : FractionField R q ω₃ →ₐ[R] FractionField R q ω₂}
    {Φ₃ : FractionField R q ω₄ →ₐ[R] FractionField R q ω₃}
    {Φ₄ : FractionField R q ω₅ →ₐ[R] FractionField R q ω₄}
    (hΦ₀ : IsMutation M₀ a Φ₀) (hΦ₁ : IsMutation M₁ b Φ₁) (hΦ₂ : IsMutation M₂ a Φ₂)
    (hΦ₃ : IsMutation M₃ b Φ₃) (hΦ₄ : IsMutation M₄ a Φ₄)
    (hω : ∀ x, ω₀ x x = 0)
    (h₀ : IsPentagonStep ω₀ ω₁ M₀ a b) (h₁ : IsPentagonStep ω₁ ω₂ M₁ b a)
    (h₂ : IsPentagonStep ω₂ ω₃ M₂ a b) (h₃ : IsPentagonStep ω₃ ω₄ M₃ b a)
    (h₄ : IsPentagonStep ω₄ ω₅ M₄ a b)
    (hab : ω₀ a b = 1 ∨ ω₀ a b = -1)
    (hPa : P a = b) (hPb : P b = a) (hPx : ∀ x, ∃ m n : ℤ, P x = x + m • a + n • b)
    (hPiso : ∀ x y, ω₀ (P x) (P y) = ω₅ x y) :
    IsMonomial P (Φ₀.comp (Φ₁.comp (Φ₂.comp (Φ₃.comp Φ₄)))) := by
  intro x
  have hω₁ : ∀ x, ω₁ x x = 0 := fun x => by rw [← h₀.1, hω]
  have hω₂ : ∀ x, ω₂ x x = 0 := fun x => by rw [← h₁.1, hω₁]
  have hω₃ : ∀ x, ω₃ x x = 0 := fun x => by rw [← h₂.1, hω₂]
  have hω₄ : ∀ x, ω₄ x x = 0 := fun x => by rw [← h₃.1, hω₃]
  have hω₅ : ∀ x, ω₅ x x = 0 := fun x => by rw [← h₄.1, hω₄]
  have hE₀ := isTwisted_toFractionField_e (R := R) q ω₀
  have hE₁ := IsTwisted.map (D' := FractionField R q ω₀)
    (isTwisted_toFractionField_e (R := R) q ω₁) Φ₀
  have hE₂ := IsTwisted.map (D' := FractionField R q ω₀)
    (isTwisted_toFractionField_e (R := R) q ω₂) (Φ₀.comp Φ₁)
  have hE₃ := IsTwisted.map (D' := FractionField R q ω₀)
    (isTwisted_toFractionField_e (R := R) q ω₃) (Φ₀.comp (Φ₁.comp Φ₂))
  have hE₄ := IsTwisted.map (D' := FractionField R q ω₀)
    (isTwisted_toFractionField_e (R := R) q ω₄) (Φ₀.comp (Φ₁.comp (Φ₂.comp Φ₃)))
  have hE₅ := IsTwisted.map (D' := FractionField R q ω₀)
    (isTwisted_toFractionField_e (R := R) q ω₅) (Φ₀.comp (Φ₁.comp (Φ₂.comp (Φ₃.comp Φ₄))))
  refine pentagon_of_recursion (q := q) (D := FractionField R q ω₀)
    (fun k => match k with
      | 0 => ω₀ | 1 => ω₁ | 2 => ω₂ | 3 => ω₃ | 4 => ω₄ | _ => ω₅)
    (fun k => match k with
      | 0 => fun y => toFractionField q ω₀ (e q ω₀ y)
      | 1 => fun y => Φ₀ (toFractionField q ω₁ (e q ω₁ y))
      | 2 => fun y => (Φ₀.comp Φ₁) (toFractionField q ω₂ (e q ω₂ y))
      | 3 => fun y => (Φ₀.comp (Φ₁.comp Φ₂)) (toFractionField q ω₃ (e q ω₃ y))
      | 4 => fun y => (Φ₀.comp (Φ₁.comp (Φ₂.comp Φ₃))) (toFractionField q ω₄ (e q ω₄ y))
      | _ => fun y =>
        (Φ₀.comp (Φ₁.comp (Φ₂.comp (Φ₃.comp Φ₄)))) (toFractionField q ω₅ (e q ω₅ y)))
    (fun k => match k with
      | 0 => M₀ | 1 => M₁ | 2 => M₂ | 3 => M₃ | _ => M₄)
    (fun k => match k with
      | 0 => a | 1 => b | 2 => a | 3 => b | 4 => a | _ => b)
    (fun k => match k with
      | 0 => b | 1 => a | 2 => b | 3 => a | 4 => b | _ => a)
    P ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hab hPa hPb hPx hPiso x
  · intro k hk
    interval_cases k
    · exact hω
    · exact hω₁
    · exact hω₂
    · exact hω₃
    · exact hω₄
    · exact hω₅
  · intro k hk
    interval_cases k
    · exact hE₀
    · exact hE₁
    · exact hE₂
    · exact hE₃
    · exact hE₄
    · exact hE₅
  · intro k hk
    interval_cases k <;> rfl
  · intro k hk
    interval_cases k <;> rfl
  · intro k hk
    interval_cases k
    · exact h₀.1
    · exact h₁.1
    · exact h₂.1
    · exact h₃.1
    · exact h₄.1
  · intro k hk
    interval_cases k
    · exact h₀.2.1
    · exact h₁.2.1
    · exact h₂.2.1
    · exact h₃.2.1
    · exact h₄.2.1
  · intro k hk
    interval_cases k
    · exact h₀.2.2.1
    · exact h₁.2.2.1
    · exact h₂.2.2.1
    · exact h₃.2.2.1
    · exact h₄.2.2.1
  · intro k hk
    interval_cases k
    · exact h₀.2.2.2
    · exact h₁.2.2.2
    · exact h₂.2.2.2
    · exact h₃.2.2.2
    · exact h₄.2.2.2
  · intro k hk y
    interval_cases k
    · exact hΦ₀ y
    · show Φ₀ (Φ₁ (toFractionField q ω₂ (e q ω₂ y))) =
        dilogRatio q (Φ₀ (toFractionField q ω₁ (e q ω₁ b))) (ω₁ (M₁ y) b) *
          Φ₀ (toFractionField q ω₁ (e q ω₁ (M₁ y)))
      rw [hΦ₁ y, map_mul, map_dilogRatio]
    · show Φ₀ (Φ₁ (Φ₂ (toFractionField q ω₃ (e q ω₃ y)))) =
        dilogRatio q (Φ₀ (Φ₁ (toFractionField q ω₂ (e q ω₂ a)))) (ω₂ (M₂ y) a) *
          Φ₀ (Φ₁ (toFractionField q ω₂ (e q ω₂ (M₂ y))))
      rw [hΦ₂ y, map_mul, map_mul, map_dilogRatio, map_dilogRatio]
    · show Φ₀ (Φ₁ (Φ₂ (Φ₃ (toFractionField q ω₄ (e q ω₄ y))))) =
        dilogRatio q (Φ₀ (Φ₁ (Φ₂ (toFractionField q ω₃ (e q ω₃ b))))) (ω₃ (M₃ y) b) *
          Φ₀ (Φ₁ (Φ₂ (toFractionField q ω₃ (e q ω₃ (M₃ y)))))
      rw [hΦ₃ y, map_mul, map_mul, map_mul, map_dilogRatio, map_dilogRatio, map_dilogRatio]
    · show Φ₀ (Φ₁ (Φ₂ (Φ₃ (Φ₄ (toFractionField q ω₅ (e q ω₅ y)))))) =
        dilogRatio q (Φ₀ (Φ₁ (Φ₂ (Φ₃ (toFractionField q ω₄ (e q ω₄ a)))))) (ω₄ (M₄ y) a) *
          Φ₀ (Φ₁ (Φ₂ (Φ₃ (toFractionField q ω₄ (e q ω₄ (M₄ y))))))
      rw [hΦ₄ y, map_mul, map_mul, map_mul, map_mul, map_dilogRatio, map_dilogRatio,
        map_dilogRatio, map_dilogRatio]

end Pentagon

section Existence

variable {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}

omit [UniqueSums Λ] [UniqueSums Λ'] in
/-- An isometry of lattices, as an additive map, carries the first form to the second. -/
theorem isometry_toAddMonoidHom (N : Λ' ≃+ Λ) (hN : ∀ a b, ω (N a) (N b) = ω' a b)
    (a b : Λ') : ω (N.toAddMonoidHom a) (N.toAddMonoidHom b) = ω' a b :=
  hN a b

omit [UniqueSums Λ] [UniqueSums Λ'] in
/-- The inverse of an isometry of lattices is an isometry. -/
theorem isometry_symm_toAddMonoidHom (N : Λ' ≃+ Λ) (hN : ∀ a b, ω (N a) (N b) = ω' a b)
    (a b : Λ) : ω' (N.symm.toAddMonoidHom a) (N.symm.toAddMonoidHom b) = ω a b := by
  rw [AddEquiv.coe_toAddMonoidHom, ← hN, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- The isomorphism of quantum tori induced by an isometry `N` of the lattices: it sends the
generator `e x` to the generator `e (N x)`. -/
noncomputable def mapEquiv (N : Λ' ≃+ Λ) (hN : ∀ a b, ω (N a) (N b) = ω' a b) :
    QuantumTorus R q ω' ≃ₐ[R] QuantumTorus R q ω :=
  AlgEquiv.ofAlgHom (QuantumTorus.map N.toAddMonoidHom (isometry_toAddMonoidHom N hN))
    (QuantumTorus.map N.symm.toAddMonoidHom (isometry_symm_toAddMonoidHom N hN))
    (QuantumTorus.algHom_ext fun a => by
      rw [AlgHom.comp_apply, map_e, map_e, AlgHom.id_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply])
    (QuantumTorus.algHom_ext fun a => by
      rw [AlgHom.comp_apply, map_e, map_e, AlgHom.id_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply])

omit [IsDomain R] [UniqueSums Λ] [UniqueSums Λ'] in
/-- The isomorphism of quantum tori induced by `N` sends `e x` to `e (N x)`. -/
theorem mapEquiv_e (N : Λ' ≃+ Λ) (hN : ∀ a b, ω (N a) (N b) = ω' a b) (x : Λ') :
    mapEquiv (R := R) (q := q) N hN (e q ω' x) = e q ω (N x) :=
  map_e N.toAddMonoidHom (isometry_toAddMonoidHom N hN) x

/-- The isomorphism of skew fields of fractions of quantum tori induced by an isometry `N` of
the lattices: it sends the generator `e x` to the generator `e (N x)`. -/
noncomputable def monomialEquiv (N : Λ' ≃+ Λ) (hN : ∀ a b, ω (N a) (N b) = ω' a b) :
    FractionField R q ω' ≃ₐ[R] FractionField R q ω :=
  congr (mapEquiv N hN)

/-- The monomial isomorphism sends the generator `e x` to `e (N x)`. -/
theorem monomialEquiv_e (N : Λ' ≃+ Λ) (hN : ∀ a b, ω (N a) (N b) = ω' a b) (x : Λ') :
    monomialEquiv (R := R) (q := q) N hN (toFractionField q ω' (e q ω' x)) =
      toFractionField q ω (e q ω (N x)) := by
  unfold monomialEquiv
  rw [congr_toFractionField, mapEquiv_e]

omit [IsDomain R] [UniqueSums Λ] in
/-- For an alternating form, every `v` is a direction for the parameter of the quantum torus,
with exponents `ω · v`. -/
theorem isDirection_flip (hω : ∀ x, ω x x = 0) (v : Λ) :
    DilogTwist.IsDirection q q ω v (ω.flip v) := by
  refine ⟨by rw [AddMonoidHom.flip_apply, hω], fun k => ?_⟩
  rw [AddMonoidHom.flip_apply, form_antisymm hω v k, sub_neg_eq_add, two_mul]

/-- The *quantum mutation* in the direction `v` with monomial part the isometry `M`, as an
isomorphism of skew fields of fractions of quantum tori with alternating forms: the monomial
isomorphism of `M` followed by the dilogarithm twist in the direction `v` with exponents
`ω · v`. Here `ℓ` is any additive functional positive on `v`. -/
noncomputable def flipEquiv (hω : ∀ x, ω x x = 0) (M : Λ' ≃+ Λ)
    (hM : ∀ a b, ω (M a) (M b) = ω' a b) (v : Λ) (ℓ : Λ →+ ℤ) (hℓ : 0 < ℓ v) :
    FractionField R q ω' ≃ₐ[R] FractionField R q ω :=
  (monomialEquiv M hM).trans
    (QuantumTorus.mutationEquiv q v (ω.flip v) (isDirection_flip hω v) ℓ hℓ)

/-- The quantum mutation `flipEquiv` sends the generator `e x` to
`F_(ω (M x) v) (e v) * e (M x)`. -/
theorem flipEquiv_e (hω : ∀ x, ω x x = 0) (M : Λ' ≃+ Λ)
    (hM : ∀ a b, ω (M a) (M b) = ω' a b) (v : Λ) (ℓ : Λ →+ ℤ) (hℓ : 0 < ℓ v) (x : Λ') :
    flipEquiv (R := R) (q := q) hω M hM v ℓ hℓ (toFractionField q ω' (e q ω' x)) =
      dilogRatio q (toFractionField q ω (e q ω v)) (ω (M x) v) *
        toFractionField q ω (e q ω (M x)) := by
  unfold flipEquiv
  rw [AlgEquiv.trans_apply, monomialEquiv_e, mutationEquiv_e, AddMonoidHom.flip_apply]

end Existence

end FractionField

end QuantumTorus

end Skein
