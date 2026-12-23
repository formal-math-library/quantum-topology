/-
Walls of the linkage relation: a weight linked to a weight on a wall lies on a wall, and the
alternating sum of characters over the Weyl group vanishes on the walls.
-/
import Canon.Lemmas.Tilting.Linkage.Separation
import Canon.Lemmas.RootSystem.AffineWeylNormalForm
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice

/-!
# Walls of the linkage relation

Let `C` be a Cartan datum and `ℓ` a natural number.  A weight `y`, shifted by `ρ`, lies on a
wall at `ℓ` when `ℓ ∣ ⟨y + ρ, β^∨⟩` for a root `β`.

* `QuantumGroup.CartanDatum.exists_mem_roots_toWeight_eq_apply_simpleRoot`: for `w` in the Weyl
  group, `w α_i` is the weight of a root `β` with `(β, β) = (α_i, α_i)` and
  `(β, w z) = (α_i, z)` for every weight `z`.
* `QuantumGroup.CartanDatum.IsLinkedAt.exists_dvd_corootPairing`: a weight linked at `ℓ` to a
  weight `x` with `ℓ ∣ ⟨x + ρ, α_i^∨⟩` lies on a wall, when `ℓ` is prime to the symmetrizer
  `d i`.
* `QuantumGroup.CartanDatum.exists_mem_weylGroup_forall_apply_eq`: the reflection in a root
  belongs to the Weyl group, has determinant `-1` and is an involution.
* `QuantumGroup.CartanDatum.finsum_weylGroup_det_mul_zpow_weight_twoRho_eq_zero`: for a datum of
  finite type, a unit `ζ` of a field and a weight `y` with `ord (ζ ^ 2) ∣ ⟨y, β^∨⟩` for a root
  `β`, the alternating sum `∑ w, det w * ζ ^ (2ρ, w y)` over the Weyl group is zero: the terms
  of `w` and of `w s_β` cancel.  With `y = x + ρ` this is the numerator of Weyl's formula for
  the quantum dimension of the Weyl module of highest weight `x`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-! ### Roots conjugate to a simple root -/

/-- For an element `w` of the Weyl group and an index `i`, the weight `w α_i` is the weight of
a root `β`; this root has the square length of `α_i`, and `(β, w z) = (α_i, z) = d i * z i`
for every weight `z`. -/
theorem exists_mem_roots_toWeight_eq_apply_simpleRoot {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) (i : I) :
    ∃ β ∈ C.roots, C.toWeight β = w (C.simpleRoot i) ∧ C.rootNorm β = 2 * C.d i ∧
      ∀ z : I → ℤ, C.form β (w z) = C.d i * z i := by
  refine C.weylGroup_induction (p := fun w => ∃ β ∈ C.roots,
    C.toWeight β = w (C.simpleRoot i) ∧ C.rootNorm β = 2 * C.d i ∧
      ∀ z : I → ℤ, C.form β (w z) = C.d i * z i) ?_ ?_ hw
  · exact ⟨Pi.single i 1, C.single_mem_roots i, C.toWeight_single i, C.rootNorm_single i,
      fun z => C.form_single_left i z⟩
  · rintro j w - ⟨β, hβ, hβw, hnorm, hform⟩
    refine ⟨C.rootReflection j β, C.rootReflection_mem_roots j hβ, ?_, ?_, fun z => ?_⟩
    · rw [toWeight_rootReflection, hβw, LinearEquiv.mul_apply, simpleReflectionEquiv_apply]
    · rw [rootNorm_rootReflection, hnorm]
    · rw [form_rootReflection, LinearEquiv.mul_apply, simpleReflectionEquiv_apply,
        C.simpleReflection_involutive j, hform]

/-- A weight `y` linked at `ℓ` to a weight `x` on the wall of a simple root,
`ℓ ∣ x i + 1 = ⟨x + ρ, α_i^∨⟩`, lies on a wall when `ℓ` is prime to the symmetrizer `d i`:
`ℓ ∣ ⟨y + ρ, β^∨⟩` for a root `β`, the root of weight `w α_i` if `y + ρ` is `w (x + ρ)` up to
the translations of the linkage. -/
theorem IsLinkedAt.exists_dvd_corootPairing {ℓ : ℕ} {x y : I → ℤ} (h : C.IsLinkedAt ℓ x y)
    {i : I} (hd : ℓ.Coprime (C.d i)) (hx : (ℓ : ℤ) ∣ x i + 1) :
    ∃ β ∈ C.roots, (ℓ : ℤ) ∣ C.corootPairing β (y + C.rho) := by
  obtain ⟨w, hw, c, hc, hy⟩ := h
  obtain ⟨β, hβ, -, hnorm, hform⟩ := C.exists_mem_roots_toWeight_eq_apply_simpleRoot hw i
  refine ⟨β, hβ, ?_⟩
  have h1 := C.corootPairing_mul_rootNorm hβ (y + C.rho)
  rw [hy, form_add_right, hform, hnorm] at h1
  have h2 : (ℓ : ℤ) ∣ C.form β (C.toWeight c) := by
    rw [form_toWeight_comm, form]
    refine Finset.dvd_sum fun j _ => ?_
    rw [← mul_assoc]
    exact Dvd.dvd.mul_right (hc j) _
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := h2
  have hxi : (x + C.rho) i = (ℓ : ℤ) * a := ha
  rw [hxi, hb] at h1
  rw [hy]
  refine (Nat.isCoprime_iff_coprime.2 hd).dvd_of_dvd_mul_right ⟨a * C.d i + b, ?_⟩
  exact mul_left_cancel₀ (two_ne_zero (α := ℤ)) (by linear_combination h1)

/-! ### The reflection in a root -/

omit [Fintype I] [DecidableEq I] in
/-- A simple reflection is an involution. -/
theorem simpleReflectionEquiv_mul_self (i : I) :
    C.simpleReflectionEquiv i * C.simpleReflectionEquiv i = 1 := by
  have h := mul_inv_cancel (C.simpleReflectionEquiv i)
  rwa [C.simpleReflectionEquiv_inv i] at h

/-- The reflection `x ↦ x - ⟨x, β^∨⟩ β` in a root `β` belongs to the Weyl group; it has
determinant `-1` and is an involution. -/
theorem exists_mem_weylGroup_forall_apply_eq {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ s ∈ C.weylGroup, LinearEquiv.det s = -1 ∧ s * s = 1 ∧
      ∀ x : I → ℤ, s x = x - C.corootPairing β x • C.toWeight β := by
  refine C.roots_induction (P := fun β => ∃ s ∈ C.weylGroup, LinearEquiv.det s = -1 ∧
    s * s = 1 ∧ ∀ x : I → ℤ, s x = x - C.corootPairing β x • C.toWeight β) (fun i => ?_)
    (fun i β _ => ?_) hβ
  · refine ⟨C.simpleReflectionEquiv i, C.simpleReflectionEquiv_mem i,
      C.det_simpleReflectionEquiv i, ?_, fun x => ?_⟩
    · exact C.simpleReflectionEquiv_mul_self i
    · rw [simpleReflectionEquiv_apply, corootPairing_single_left, toWeight_single,
        simpleReflection]
  · rintro ⟨s, hs, hdet, hsq, hs'⟩
    refine ⟨C.simpleReflectionEquiv i * s * C.simpleReflectionEquiv i,
      mul_mem (mul_mem (C.simpleReflectionEquiv_mem i) hs) (C.simpleReflectionEquiv_mem i),
      ?_, ?_, fun x => ?_⟩
    · rw [map_mul, map_mul, hdet, C.det_simpleReflectionEquiv i]
      rfl
    · have h1 := C.simpleReflectionEquiv_mul_self i
      calc C.simpleReflectionEquiv i * s * C.simpleReflectionEquiv i *
            (C.simpleReflectionEquiv i * s * C.simpleReflectionEquiv i)
          = C.simpleReflectionEquiv i * (s * (C.simpleReflectionEquiv i *
              C.simpleReflectionEquiv i) * s) * C.simpleReflectionEquiv i := by group
        _ = 1 := by rw [h1, mul_one, hsq, mul_one, h1]
    · rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hs', map_sub, map_smul,
        corootPairing_rootReflection_left, toWeight_rootReflection]
      simp only [simpleReflectionEquiv_apply]
      rw [C.simpleReflection_involutive i x]

/-! ### The alternating sum on a wall -/

section Sum

variable {k : Type*} [Field k] (ζ : kˣ)

omit [DecidableEq I] in
/-- The value of `C.weight x` on the sum `2ρ` of the positive roots, for the weight `x` of an
element `γ` of the root lattice of a datum of finite type, is even: it is `2 (γ, ρ)`. -/
theorem IsFiniteType.weight_toWeight_twoRho {C : CartanDatum I} (hC : C.IsFiniteType)
    (γ : I → ℤ) : C.weight (C.toWeight γ) C.twoRho = 2 * C.form γ C.rho := by
  have h1 : C.weight (C.toWeight γ) C.twoRho = C.form C.twoRho (C.toWeight γ) := by
    rw [CartanDatum.weight_apply, Finsupp.sum_fintype _ _ (fun i => by rw [zero_mul])]
    rfl
  rw [h1, form_toWeight_comm, hC.toWeight_twoRho,
    show (2 • C.rho : I → ℤ) = (2 : ℤ) • C.rho from (natCast_zsmul _ _).symm, form_smul_right]

/-- **The alternating sum over the Weyl group vanishes on the walls.**  For a Cartan datum of
finite type, a unit `ζ` of a field and a weight `y` such that the order of `ζ ^ 2` divides
`⟨y, β^∨⟩` for a root `β`, the alternating sum of the values `ζ ^ (2ρ, w y)` over the Weyl
group is zero: the reflection `s_β` changes `w y` by a multiple of `w β` whose pairing with
`2ρ` is a multiple of twice the order, so the terms of `w` and `w s_β` are opposite. -/
theorem finsum_weylGroup_det_mul_zpow_weight_twoRho_eq_zero (hC : C.IsFiniteType)
    {y β : I → ℤ} (hβ : β ∈ C.roots)
    (h : ((orderOf (ζ ^ 2) : ℕ) : ℤ) ∣ C.corootPairing β y) :
    ∑ᶠ w : C.weylGroup, (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : k) *
        ((ζ ^ C.weight ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) C.twoRho : kˣ) : k) = 0 := by
  classical
  have := hC.finite_weylGroup
  have := Fintype.ofFinite C.weylGroup
  obtain ⟨s, hs, hdet, hsq, hs'⟩ := C.exists_mem_weylGroup_forall_apply_eq hβ
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_involution (fun w _ => w * ⟨s, hs⟩) (fun w _ => ?_) (fun w _ _ hw => ?_)
    (fun w _ => Finset.mem_univ _) (fun w _ => ?_)
  · -- the terms of `w` and `w s_β` are opposite
    obtain ⟨γ, hγ⟩ := exists_toWeight_eq_apply w.2 β
    have hexp : C.weight ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (s y)) C.twoRho =
        C.weight ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) C.twoRho -
          2 * (C.corootPairing β y * C.form γ C.rho) := by
      rw [hs', map_sub, map_smul, ← hγ, ← toWeight_smul, weight_sub, AddMonoidHom.sub_apply,
        hC.weight_toWeight_twoRho, form_smul_left]
    have hone : (ζ ^ (2 * (C.corootPairing β y * C.form γ C.rho)) : kˣ) = 1 := by
      rw [zpow_mul, zpow_ofNat, zpow_mul, orderOf_dvd_iff_zpow_eq_one.1 h, one_zpow]
    have hterm : ((ζ ^ C.weight ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (s y)) C.twoRho : kˣ) : k) =
        ((ζ ^ C.weight ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) C.twoRho : kˣ) : k) := by
      rw [hexp, zpow_sub, hone, inv_one, mul_one]
    have hdet' : LinearEquiv.det ((w * ⟨s, hs⟩ : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) =
        -LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) := by
      rw [Subgroup.coe_mul, map_mul, hdet, mul_neg, mul_one]
    have happ : ((w * ⟨s, hs⟩ : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y =
        (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (s y) := rfl
    rw [hdet', happ, hterm, Units.val_neg, Int.cast_neg, neg_mul, add_neg_cancel]
  · -- `w s_β ≠ w`
    have h1 : (⟨s, hs⟩ : C.weylGroup) = 1 := mul_eq_left.1 hw
    have h2 : s = 1 := congrArg Subtype.val h1
    rw [h2, map_one] at hdet
    exact absurd hdet (by decide)
  · -- `w s_β s_β = w`
    rw [mul_assoc]
    have h1 : (⟨s, hs⟩ : C.weylGroup) * ⟨s, hs⟩ = 1 := Subtype.ext hsq
    rw [h1, mul_one]

end Sum

end CartanDatum

end QuantumGroup
