import Canon.Lemmas.QuantumTorus.FlipRelations
import Canon.Lemmas.QuantumTorus.ScaledPentagon

/-!
# Relations between scaled quantum mutations

A quantum mutation in the sense of `Skein.QuantumTorus.FractionField.IsMutation` multiplies the
generators of a quantum torus with parameter `q` by dilogarithm ratios for the same parameter
`q`, the index of the ratio being the form against the direction.  Hiatt's coordinate change
for a diagonal exchange, between square root fraction algebras, is a mutation with two
parameters: the quantum torus, on the lattice of balanced weights, has the parameter `t`; the
dilogarithm ratios have the parameter `q = t ^ 4`; the direction `v` is twice the basis weight
of the diagonal; and the index of the ratio is a quarter of the form against `v`.

This file treats such mutations for any integer scale `c`.  An algebra map `Φ` between skew
fields of fractions of quantum tori with parameter `t` is a *scaled quantum mutation* in the
direction `v`, with shift `s`, scale `c`, dilogarithm parameter `q` and monomial part `M`, when
`ω x v = c * s x` for all `x` and

`Φ (e x) = F_(s (M x)) (e v) * e (M x)`,

where `F` is the dilogarithm ratio for the parameter `q`.  For `q = t ^ c` and `c ≠ 0` these
maps satisfy the relations of the quantum mutations, which are the case `c = 1`:

* `IsScaledMutation.ext`: a scaled mutation is determined by its direction, shift and monomial
  part;
* `IsScaledMutation.comp_isMonomial`, `IsMonomial.comp_isScaledMutation`: naturality under
  monomial maps;
* `IsScaledMutation.comp_eq_id`: the mutations in the two senses of one exchange are inverse;
* `IsScaledMutation.comp_comm`: mutations in orthogonal directions commute;
* `IsScaledMutation.pentagon`: five mutations, alternately in two directions on whose second
  one the shift of the first takes the value `± 1`, compose to the exchange of the two
  directions.

The lattices of the quantum tori are arbitrary and may differ from one map to the next; the six
lattices of the pentagon are taken in one universe.

## Main definitions

* `Skein.QuantumTorus.FractionField.IsScaledMutation c q M v s Φ`: the displayed property.
-/

universe v

namespace Skein

namespace QuantumTorus

namespace FractionField

variable {R : Type*} [CommRing R] [IsDomain R] {t q : Rˣ}

section Generators

variable {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The factors `1 + q ^ (2 a + 1) • e v` of the dilogarithm ratios for a parameter `q` at a
generator `e v`, `v ≠ 0`, of a quantum torus with any parameter `t` do not vanish in the skew
field of fractions. -/
theorem scaled_dilogFactor_toFractionField_e_ne_zero (q : Rˣ) {v : Λ} (hv : v ≠ 0) (a : ℤ) :
    dilogFactor q (toFractionField (R := R) t ω (e t ω v)) a ≠ 0 := by
  have h : dilogFactor q (toFractionField (R := R) t ω (e t ω v)) a =
      toFractionField t ω (1 + ((q ^ (2 * a + 1) : Rˣ) : R) • e t ω v) := by
    rw [dilogFactor, map_add, map_one, map_smul]
  rw [h]
  exact toFractionField_ne_zero (one_add_smul_e_ne_zero _ hv)

omit [IsDomain R] [UniqueSums Λ] in
/-- A shift of a direction for a non-zero scale vanishes on the direction, when the form is
alternating. -/
theorem shift_self_of_form_eq {c : ℤ} (hc : c ≠ 0) (hω : ∀ x, ω x x = 0) {v : Λ} {s : Λ →+ ℤ}
    (hs : ∀ x, ω x v = c * s x) : s v = 0 := by
  have h := hs v
  rw [hω] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hc

omit [IsDomain R] [UniqueSums Λ] in
/-- A direction `v` of an alternating form with `ω x v = c * s x` is a direction of mutation of
the quantum torus with parameter `t` for the dilogarithm parameter `q = t ^ c`. -/
theorem isDirection_of_form_eq {c : ℤ} (hc : c ≠ 0) (hq : q = t ^ c) (hω : ∀ x, ω x x = 0)
    {v : Λ} {s : Λ →+ ℤ} (hs : ∀ x, ω x v = c * s x) : DilogTwist.IsDirection t q ω v s := by
  refine ⟨shift_self_of_form_eq hc hω hs, fun k => ?_⟩
  rw [form_antisymm hω v k, hs, hq, ← zpow_mul]
  congr 1
  ring

/-- The product of the dilogarithm ratios of a generator and of its inverse at opposite indices
acts on the generators as the transvection `y ↦ y + s y • v`, for a direction `v` with shift
`s`, scale `c ≠ 0` and dilogarithm parameter `q = t ^ c`. -/
theorem scaled_dilogRatio_inv_mul_dilogRatio_mul {c : ℤ} (hc : c ≠ 0) (hq : q = t ^ c)
    (hω : ∀ x, ω x x = 0) {v : Λ} {s : Λ →+ ℤ} (hs : ∀ x, ω x v = c * s x) (y : Λ) :
    dilogRatio q (toFractionField (R := R) t ω (e t ω v))⁻¹ (-s y) *
        (dilogRatio q (toFractionField t ω (e t ω v)) (s y) * toFractionField t ω (e t ω y)) =
      toFractionField t ω (e t ω (y + s y • v)) := by
  have hX := isTwisted_toFractionField_e (R := R) t ω
  rcases eq_or_ne v 0 with rfl | hv
  · have h0 : s y = 0 := by
      have h := hs y
      rw [map_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hc
    rw [h0, neg_zero, dilogRatio_zero, dilogRatio_zero, one_mul, one_mul, smul_zero, add_zero]
  · have hz : (toFractionField (R := R) t ω (e t ω v)) ^ (s y) =
        toFractionField t ω (e t ω (s y • v)) := hX.zpow hω v (s y)
    have hm : toFractionField (R := R) t ω (e t ω (s y • v)) * toFractionField t ω (e t ω y) =
        ((t ^ ω (s y • v) y : Rˣ) : R) • toFractionField t ω (e t ω (s y • v + y)) :=
      hX.mul _ _
    have he : q ^ (s y * s y) * t ^ ω (s y • v) y = 1 := by
      rw [map_zsmul, AddMonoidHom.smul_apply, form_antisymm hω v y, hs, hq, ← zpow_mul,
        ← zpow_add, smul_eq_mul]
      have h0 : c * (s y * s y) + s y * -(c * s y) = 0 := by ring
      rw [h0, zpow_zero]
    rw [← mul_assoc, DilogTwist.ratio_inv_neg_mul_ratio (hX.ne_zero v)
      (scaled_dilogFactor_toFractionField_e_ne_zero q hv), hz, smul_mul_assoc, hm, smul_smul,
      ← Units.val_mul, he, Units.val_one, one_smul, add_comm]

end Generators

section Predicates

variable {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}
  {Λ'' : Type*} [AddCommGroup Λ''] [UniqueSums Λ''] {ω'' : Λ'' →+ Λ'' →+ ℤ}

/-- The algebra map `Φ` between skew fields of fractions of quantum tori with parameter `t` is a
*scaled quantum mutation* in the direction `v` with shift `s`, for the scale `c` and the
dilogarithm parameter `q`, with monomial part `M`: the form against the direction is `c` times
the shift, and `Φ` sends the generator `e x` to `F_(s (M x)) (e v) * e (M x)`, where `F` is the
finite dilogarithm ratio for the parameter `q`. -/
structure IsScaledMutation (c : ℤ) (q : Rˣ) (M : Λ' →+ Λ) (v : Λ) (s : Λ →+ ℤ)
    (Φ : FractionField R t ω' →ₐ[R] FractionField R t ω) : Prop where
  /-- The form against the direction is `c` times the shift. -/
  form_eq : ∀ x, ω x v = c * s x
  /-- The values on the generators. -/
  apply_e : ∀ x, Φ (toFractionField t ω' (e t ω' x)) =
    dilogRatio q (toFractionField t ω (e t ω v)) (s (M x)) * toFractionField t ω (e t ω (M x))

/-- A scaled quantum mutation is determined by its direction, its shift and its monomial
part. -/
theorem IsScaledMutation.ext {c : ℤ} {M : Λ' →+ Λ} {v : Λ} {s : Λ →+ ℤ}
    {Φ₁ Φ₂ : FractionField R t ω' →ₐ[R] FractionField R t ω}
    (h₁ : IsScaledMutation c q M v s Φ₁) (h₂ : IsScaledMutation c q M v s Φ₂) : Φ₁ = Φ₂ :=
  algHom_ext_e' fun x => (h₁.apply_e x).trans (h₂.apply_e x).symm

/-- A scaled quantum mutation preceded by a monomial map is a scaled quantum mutation in the
same direction. -/
theorem IsScaledMutation.comp_isMonomial {c : ℤ} {M : Λ' →+ Λ} {v : Λ} {s : Λ →+ ℤ}
    {N : Λ'' →+ Λ'} {Φ : FractionField R t ω' →ₐ[R] FractionField R t ω}
    {Ψ : FractionField R t ω'' →ₐ[R] FractionField R t ω'}
    (hΦ : IsScaledMutation c q M v s Φ) (hΨ : IsMonomial N Ψ) :
    IsScaledMutation c q (M.comp N) v s (Φ.comp Ψ) := by
  refine ⟨hΦ.form_eq, fun x => ?_⟩
  rw [AlgHom.comp_apply, hΨ x, hΦ.apply_e (N x), AddMonoidHom.comp_apply]

/-- A scaled quantum mutation followed by a monomial map along an isometry `N` is a scaled
quantum mutation in the direction `N v`, for every shift `s'` of that direction. -/
theorem IsMonomial.comp_isScaledMutation {c : ℤ} (hc : c ≠ 0) {M : Λ'' →+ Λ'} {v : Λ'}
    {s : Λ' →+ ℤ} {N : Λ' →+ Λ} {s' : Λ →+ ℤ}
    {Ψ : FractionField R t ω' →ₐ[R] FractionField R t ω}
    {Φ : FractionField R t ω'' →ₐ[R] FractionField R t ω'}
    (hΨ : IsMonomial N Ψ) (hN : ∀ x y, ω (N x) (N y) = ω' x y)
    (hΦ : IsScaledMutation c q M v s Φ) (hs' : ∀ x, ω x (N v) = c * s' x) :
    IsScaledMutation c q (N.comp M) (N v) s' (Ψ.comp Φ) := by
  refine ⟨hs', fun x => ?_⟩
  have h1 : s' (N (M x)) = s (M x) := by
    have h2 := hs' (N (M x))
    rw [hN, hΦ.form_eq] at h2
    exact (mul_left_cancel₀ hc h2).symm
  rw [AlgHom.comp_apply, hΦ.apply_e x, map_mul,
    DilogTwist.map_ratio (D := FractionField R t ω') (E := FractionField R t ω), hΨ v,
    hΨ (M x), AddMonoidHom.comp_apply, h1]

end Predicates

section Relations

variable {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}

/-- **Involutivity of scaled quantum mutations.** Let `Φ` be a scaled quantum mutation in the
direction `v` with shift `s` and monomial part `M`, an isometry that sends `v'` to `-v`, and let
`Φ'` be a scaled quantum mutation in the opposite sense, in the direction `v'` with monomial
part `M'`, for the same scale `c ≠ 0` and the same dilogarithm parameter `q = t ^ c`. If
`M ∘ M'` is the transvection `x ↦ x - s x • v`, then `Φ ∘ Φ'` is the identity. -/
theorem IsScaledMutation.comp_eq_id {c : ℤ} {M : Λ' →+ Λ} {M' : Λ →+ Λ'} {v : Λ} {v' : Λ'}
    {s : Λ →+ ℤ} {s' : Λ' →+ ℤ}
    {Φ : FractionField R t ω' →ₐ[R] FractionField R t ω}
    {Φ' : FractionField R t ω →ₐ[R] FractionField R t ω'}
    (hΦ : IsScaledMutation c q M v s Φ) (hΦ' : IsScaledMutation c q M' v' s' Φ')
    (hc : c ≠ 0) (hq : q = t ^ c)
    (hω : ∀ x, ω x x = 0) (hM : ∀ x y, ω (M x) (M y) = ω' x y)
    (hMv : M v' = -v) (hMM' : ∀ x, M (M' x) = x - s x • v) :
    Φ.comp Φ' = AlgHom.id R (FractionField R t ω) := by
  have hX := isTwisted_toFractionField_e (R := R) t ω
  have hsv : s v = 0 := shift_self_of_form_eq hc hω hΦ.form_eq
  refine algHom_ext_e' fun x => ?_
  have h1 : Φ (toFractionField t ω' (e t ω' v')) = (toFractionField t ω (e t ω v))⁻¹ := by
    rw [hΦ.apply_e v', hMv, map_neg, hsv, neg_zero, dilogRatio_zero, one_mul]
    exact hX.map_neg hω v
  have h3 : s (M (M' x)) = s x := by
    rw [hMM', map_sub, map_zsmul, hsv, smul_zero, sub_zero]
  have h2 : s' (M' x) = -s x := by
    have h4 := hΦ'.form_eq (M' x)
    rw [← hM, hMv, map_neg, hΦ.form_eq, h3, ← mul_neg] at h4
    exact (mul_left_cancel₀ hc h4.symm)
  have h5 := scaled_dilogRatio_inv_mul_dilogRatio_mul (R := R) hc hq hω hΦ.form_eq
    (x - s x • v)
  have h6 : s (x - s x • v) = s x := by
    rw [map_sub, map_zsmul, hsv, smul_zero, sub_zero]
  rw [h6, sub_add_cancel] at h5
  rw [AlgHom.comp_apply, hΦ'.apply_e x, map_mul,
    DilogTwist.map_ratio (D := FractionField R t ω') (E := FractionField R t ω), h1,
    hΦ.apply_e (M' x), h2, h3, hMM', h5, AlgHom.id_apply]

/-- **Commutation of scaled quantum mutations in orthogonal directions.** Let `Φ₁`, `Φ₂` be
scaled quantum mutations into the same skew field in directions `v`, `w` with `ω v w = 0`, with
isometric monomial parts `M₁`, `M₂`, followed by scaled quantum mutations `Φ₁₂` in the direction
`w₁` with `M₁ w₁ = w` and `Φ₂₁` in the direction `v₂` with `M₂ v₂ = v`, all for the same scale
`c ≠ 0`. If the composites of the monomial parts agree, then `Φ₁ ∘ Φ₁₂ = Φ₂ ∘ Φ₂₁`. -/
theorem IsScaledMutation.comp_comm {c : ℤ} {Λ₁ : Type*} [AddCommGroup Λ₁] [UniqueSums Λ₁]
    {ω₁ : Λ₁ →+ Λ₁ →+ ℤ} {Λ₂ : Type*} [AddCommGroup Λ₂] [UniqueSums Λ₂] {ω₂ : Λ₂ →+ Λ₂ →+ ℤ}
    {M₁ : Λ₁ →+ Λ} {M₂ : Λ₂ →+ Λ} {M₁₂ : Λ' →+ Λ₁} {M₂₁ : Λ' →+ Λ₂} {v w : Λ} {w₁ : Λ₁}
    {v₂ : Λ₂} {sv sw : Λ →+ ℤ} {s₁ : Λ₁ →+ ℤ} {s₂ : Λ₂ →+ ℤ}
    {Φ₁ : FractionField R t ω₁ →ₐ[R] FractionField R t ω}
    {Φ₂ : FractionField R t ω₂ →ₐ[R] FractionField R t ω}
    {Φ₁₂ : FractionField R t ω' →ₐ[R] FractionField R t ω₁}
    {Φ₂₁ : FractionField R t ω' →ₐ[R] FractionField R t ω₂}
    (hΦ₁ : IsScaledMutation c q M₁ v sv Φ₁) (hΦ₂ : IsScaledMutation c q M₂ w sw Φ₂)
    (hΦ₁₂ : IsScaledMutation c q M₁₂ w₁ s₁ Φ₁₂) (hΦ₂₁ : IsScaledMutation c q M₂₁ v₂ s₂ Φ₂₁)
    (hc : c ≠ 0) (hω : ∀ x, ω x x = 0) (hM₁ : ∀ x y, ω (M₁ x) (M₁ y) = ω₁ x y)
    (hM₂ : ∀ x y, ω (M₂ x) (M₂ y) = ω₂ x y) (hw : M₁ w₁ = w) (hv : M₂ v₂ = v)
    (hvw : ω v w = 0) (hMM : ∀ x, M₁ (M₁₂ x) = M₂ (M₂₁ x)) :
    Φ₁.comp Φ₁₂ = Φ₂.comp Φ₂₁ := by
  have hX := isTwisted_toFractionField_e (R := R) t ω
  have hwv : ω w v = 0 := by rw [form_antisymm hω w v, hvw, neg_zero]
  have hsvw : sv w = 0 := by
    have h := hΦ₁.form_eq w
    rw [hwv] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc
  have hswv : sw v = 0 := by
    have h := hΦ₂.form_eq v
    rw [hvw] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc
  have hcomm : Commute (toFractionField (R := R) t ω (e t ω v))
      (toFractionField t ω (e t ω w)) := by
    have h := hX.mul_comm' v w
    rw [hvw, hwv, sub_zero, zpow_zero, Units.val_one, one_smul] at h
    exact h
  refine algHom_ext_e' fun x => ?_
  have h1 : Φ₁ (toFractionField t ω₁ (e t ω₁ w₁)) = toFractionField t ω (e t ω w) := by
    rw [hΦ₁.apply_e w₁, hw, hsvw, dilogRatio_zero, one_mul]
  have h2 : Φ₂ (toFractionField t ω₂ (e t ω₂ v₂)) = toFractionField t ω (e t ω v) := by
    rw [hΦ₂.apply_e v₂, hv, hswv, dilogRatio_zero, one_mul]
  have h3 : s₁ (M₁₂ x) = sw (M₂ (M₂₁ x)) := by
    have h := hΦ₁₂.form_eq (M₁₂ x)
    rw [← hM₁, hw, hMM, hΦ₂.form_eq] at h
    exact (mul_left_cancel₀ hc h).symm
  have h4 : s₂ (M₂₁ x) = sv (M₂ (M₂₁ x)) := by
    have h := hΦ₂₁.form_eq (M₂₁ x)
    rw [← hM₂, hv, hΦ₁.form_eq] at h
    exact (mul_left_cancel₀ hc h).symm
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hΦ₁₂.apply_e x, hΦ₂₁.apply_e x, map_mul, map_mul,
    DilogTwist.map_ratio (D := FractionField R t ω₁) (E := FractionField R t ω),
    DilogTwist.map_ratio (D := FractionField R t ω₂) (E := FractionField R t ω), h1, h2,
    hΦ₁.apply_e (M₁₂ x), hΦ₂.apply_e (M₂₁ x), h3, h4, hMM, ← mul_assoc, ← mul_assoc,
    (DilogTwist.commute_ratio_ratio hcomm.symm _ _).eq]

end Relations

section Pentagon

variable {Λ₀ Λ₁ Λ₂ Λ₃ Λ₄ Λ₅ : Type v} [AddCommGroup Λ₀] [UniqueSums Λ₀] [AddCommGroup Λ₁]
  [UniqueSums Λ₁] [AddCommGroup Λ₂] [UniqueSums Λ₂] [AddCommGroup Λ₃] [UniqueSums Λ₃]
  [AddCommGroup Λ₄] [UniqueSums Λ₄] [AddCommGroup Λ₅] [UniqueSums Λ₅]

/-- **The pentagon relation for scaled quantum mutations.** Five scaled quantum mutations
`Φ₀, …, Φ₄` between the skew fields of fractions of six quantum tori, for the same scale
`c ≠ 0` and the dilogarithm parameter `q = t ^ c`, are given.  Each of the six lattices has two
distinguished vectors `a`, `b`; the direction of `Φ_j` is `a_j`, and its monomial part `M_j` is
an isometry that sends `b_(j+1)` to `-a_j`, and `a_(j+1)` to `b_j + a_j` or to `b_j` according
as the shift `α_j` of `Φ_j` takes the value `-1` on `b_j` or not.  The shift of `Φ₀` takes the
value `1` or `-1` on `b₀`.  Then the composite of the five mutations is the monomial map along
every isometry `P` from the last lattice to the first that sends `a₅` to `a₀` and `b₅` to `b₀`
and agrees with the composite of the five monomial parts on the vectors on which the last form
vanishes against `a₅` and `b₅`. -/
theorem IsScaledMutation.pentagon {c : ℤ} {ω₀ : Λ₀ →+ Λ₀ →+ ℤ} {ω₁ : Λ₁ →+ Λ₁ →+ ℤ}
    {ω₂ : Λ₂ →+ Λ₂ →+ ℤ} {ω₃ : Λ₃ →+ Λ₃ →+ ℤ} {ω₄ : Λ₄ →+ Λ₄ →+ ℤ} {ω₅ : Λ₅ →+ Λ₅ →+ ℤ}
    {M₀ : Λ₁ →+ Λ₀} {M₁ : Λ₂ →+ Λ₁} {M₂ : Λ₃ →+ Λ₂} {M₃ : Λ₄ →+ Λ₃} {M₄ : Λ₅ →+ Λ₄}
    {P : Λ₅ →+ Λ₀}
    {a₀ b₀ : Λ₀} {a₁ b₁ : Λ₁} {a₂ b₂ : Λ₂} {a₃ b₃ : Λ₃} {a₄ b₄ : Λ₄} {a₅ b₅ : Λ₅}
    {α₀ : Λ₀ →+ ℤ} {α₁ : Λ₁ →+ ℤ} {α₂ : Λ₂ →+ ℤ} {α₃ : Λ₃ →+ ℤ} {α₄ : Λ₄ →+ ℤ}
    {Φ₀ : FractionField R t ω₁ →ₐ[R] FractionField R t ω₀}
    {Φ₁ : FractionField R t ω₂ →ₐ[R] FractionField R t ω₁}
    {Φ₂ : FractionField R t ω₃ →ₐ[R] FractionField R t ω₂}
    {Φ₃ : FractionField R t ω₄ →ₐ[R] FractionField R t ω₃}
    {Φ₄ : FractionField R t ω₅ →ₐ[R] FractionField R t ω₄}
    (hΦ₀ : IsScaledMutation c q M₀ a₀ α₀ Φ₀) (hΦ₁ : IsScaledMutation c q M₁ a₁ α₁ Φ₁)
    (hΦ₂ : IsScaledMutation c q M₂ a₂ α₂ Φ₂) (hΦ₃ : IsScaledMutation c q M₃ a₃ α₃ Φ₃)
    (hΦ₄ : IsScaledMutation c q M₄ a₄ α₄ Φ₄)
    (hc : c ≠ 0) (hq : q = t ^ c) (hω : ∀ x, ω₀ x x = 0)
    (hM₀ : ∀ x y, ω₀ (M₀ x) (M₀ y) = ω₁ x y) (hM₁ : ∀ x y, ω₁ (M₁ x) (M₁ y) = ω₂ x y)
    (hM₂ : ∀ x y, ω₂ (M₂ x) (M₂ y) = ω₃ x y) (hM₃ : ∀ x y, ω₃ (M₃ x) (M₃ y) = ω₄ x y)
    (hM₄ : ∀ x y, ω₄ (M₄ x) (M₄ y) = ω₅ x y)
    (hb₀ : M₀ b₁ = -a₀) (hb₁ : M₁ b₂ = -a₁) (hb₂ : M₂ b₃ = -a₂) (hb₃ : M₃ b₄ = -a₃)
    (hb₄ : M₄ b₅ = -a₄)
    (ha₀ : M₀ a₁ = b₀ + if α₀ b₀ = -1 then a₀ else 0)
    (ha₁ : M₁ a₂ = b₁ + if α₁ b₁ = -1 then a₁ else 0)
    (ha₂ : M₂ a₃ = b₂ + if α₂ b₂ = -1 then a₂ else 0)
    (ha₃ : M₃ a₄ = b₃ + if α₃ b₃ = -1 then a₃ else 0)
    (ha₄ : M₄ a₅ = b₄ + if α₄ b₄ = -1 then a₄ else 0)
    (hab : α₀ b₀ = 1 ∨ α₀ b₀ = -1)
    (hPa : P a₅ = a₀) (hPb : P b₅ = b₀) (hPiso : ∀ x y, ω₀ (P x) (P y) = ω₅ x y)
    (hPM : ∀ y, ω₅ y a₅ = 0 → ω₅ y b₅ = 0 → M₀ (M₁ (M₂ (M₃ (M₄ y)))) = P y) :
    IsMonomial P (Φ₀.comp (Φ₁.comp (Φ₂.comp (Φ₃.comp Φ₄)))) := by
  intro x
  have hE₀ := isTwisted_toFractionField_e (R := R) t ω₀
  have hE₁ := IsTwisted.map (D' := FractionField R t ω₀)
    (isTwisted_toFractionField_e (R := R) t ω₁) Φ₀
  have hE₂ := IsTwisted.map (D' := FractionField R t ω₀)
    (isTwisted_toFractionField_e (R := R) t ω₂) (Φ₀.comp Φ₁)
  have hE₃ := IsTwisted.map (D' := FractionField R t ω₀)
    (isTwisted_toFractionField_e (R := R) t ω₃) (Φ₀.comp (Φ₁.comp Φ₂))
  have hE₄ := IsTwisted.map (D' := FractionField R t ω₀)
    (isTwisted_toFractionField_e (R := R) t ω₄) (Φ₀.comp (Φ₁.comp (Φ₂.comp Φ₃)))
  have hE₅ := IsTwisted.map (D' := FractionField R t ω₀)
    (isTwisted_toFractionField_e (R := R) t ω₅) (Φ₀.comp (Φ₁.comp (Φ₂.comp (Φ₃.comp Φ₄))))
  refine scaled_pentagon (D := FractionField R t ω₀) hc hq hω hE₀ hE₁ hE₂ hE₃ hE₄ hE₅
    ⟨hM₀, hΦ₀.form_eq, hb₀, ha₀, fun y => hΦ₀.apply_e y⟩
    ⟨hM₁, hΦ₁.form_eq, hb₁, ha₁, fun y => ?_⟩
    ⟨hM₂, hΦ₂.form_eq, hb₂, ha₂, fun y => ?_⟩
    ⟨hM₃, hΦ₃.form_eq, hb₃, ha₃, fun y => ?_⟩
    ⟨hM₄, hΦ₄.form_eq, hb₄, ha₄, fun y => ?_⟩ hab P hPa hPb hPiso hPM x
  · show Φ₀ (Φ₁ (toFractionField t ω₂ (e t ω₂ y))) =
      dilogRatio q (Φ₀ (toFractionField t ω₁ (e t ω₁ a₁))) (α₁ (M₁ y)) *
        Φ₀ (toFractionField t ω₁ (e t ω₁ (M₁ y)))
    rw [hΦ₁.apply_e y, map_mul,
      DilogTwist.map_ratio (D := FractionField R t ω₁) (E := FractionField R t ω₀)]
  · show Φ₀ (Φ₁ (Φ₂ (toFractionField t ω₃ (e t ω₃ y)))) =
      dilogRatio q (Φ₀ (Φ₁ (toFractionField t ω₂ (e t ω₂ a₂)))) (α₂ (M₂ y)) *
        Φ₀ (Φ₁ (toFractionField t ω₂ (e t ω₂ (M₂ y))))
    rw [hΦ₂.apply_e y, map_mul, map_mul,
      DilogTwist.map_ratio (D := FractionField R t ω₂) (E := FractionField R t ω₁),
      DilogTwist.map_ratio (D := FractionField R t ω₁) (E := FractionField R t ω₀)]
  · show Φ₀ (Φ₁ (Φ₂ (Φ₃ (toFractionField t ω₄ (e t ω₄ y))))) =
      dilogRatio q (Φ₀ (Φ₁ (Φ₂ (toFractionField t ω₃ (e t ω₃ a₃))))) (α₃ (M₃ y)) *
        Φ₀ (Φ₁ (Φ₂ (toFractionField t ω₃ (e t ω₃ (M₃ y)))))
    rw [hΦ₃.apply_e y, map_mul, map_mul, map_mul,
      DilogTwist.map_ratio (D := FractionField R t ω₃) (E := FractionField R t ω₂),
      DilogTwist.map_ratio (D := FractionField R t ω₂) (E := FractionField R t ω₁),
      DilogTwist.map_ratio (D := FractionField R t ω₁) (E := FractionField R t ω₀)]
  · show Φ₀ (Φ₁ (Φ₂ (Φ₃ (Φ₄ (toFractionField t ω₅ (e t ω₅ y)))))) =
      dilogRatio q (Φ₀ (Φ₁ (Φ₂ (Φ₃ (toFractionField t ω₄ (e t ω₄ a₄)))))) (α₄ (M₄ y)) *
        Φ₀ (Φ₁ (Φ₂ (Φ₃ (toFractionField t ω₄ (e t ω₄ (M₄ y))))))
    rw [hΦ₄.apply_e y, map_mul, map_mul, map_mul, map_mul,
      DilogTwist.map_ratio (D := FractionField R t ω₄) (E := FractionField R t ω₃),
      DilogTwist.map_ratio (D := FractionField R t ω₃) (E := FractionField R t ω₂),
      DilogTwist.map_ratio (D := FractionField R t ω₂) (E := FractionField R t ω₁),
      DilogTwist.map_ratio (D := FractionField R t ω₁) (E := FractionField R t ω₀)]

end Pentagon

end FractionField

end QuantumTorus

end Skein
