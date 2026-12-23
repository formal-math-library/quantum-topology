import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Inflation of two-cocycles along central extensions

Let `φ : G →* H` be a surjection whose kernel is central, and `μ` a normalised two-cocycle of
`G` with values in a divisible group, for the trivial action, that does not see the order of a
kernel element and any other. Then `μ` is cohomologous to the inflation of a cocycle of `H`:
in the extension of `G` by the values the preimage of the kernel is central, hence the extension
splits over the kernel.

## Main results

* `FarTopology.Fusion.exists_inflated_of_symmetric`: the statement.
* `FarTopology.Fusion.exists_inflated_of_symmetric_units`: for the units of an algebraically
  closed field.
-/

namespace FarTopology.Fusion

/-- The elements of the extension of `G` by `A` through a cochain `μ`. -/
@[ext]
structure CochainExtension {G A : Type*} (μ : G → G → A) where
  /-- The element of the quotient. -/
  point : G
  /-- The element of the kernel. -/
  value : A

namespace CochainExtension

variable {G A : Type*} [Group G] [CommGroup A]

/-- The equations of a normalised two-cocycle for the trivial action. -/
structure IsTwisting (μ : G → G → A) : Prop where
  cocycle : ∀ a b c, μ a b * μ (a * b) c = μ b c * μ a (b * c)
  one_left : ∀ a, μ 1 a = 1
  one_right : ∀ a, μ a 1 = 1

variable {μ : G → G → A}

/-- The group of the extension through a normalised two-cocycle. -/
@[implicit_reducible]
def group (hμ : IsTwisting μ) : Group (CochainExtension μ) where
  mul x y := ⟨x.point * y.point, x.value * y.value * μ x.point y.point⟩
  one := ⟨1, 1⟩
  inv x := ⟨x.point⁻¹, (x.value * μ x.point⁻¹ x.point)⁻¹⟩
  mul_assoc x y z := CochainExtension.ext (mul_assoc _ _ _) (by
    change x.value * y.value * μ x.point y.point * z.value * μ (x.point * y.point) z.point =
      x.value * (y.value * z.value * μ y.point z.point) * μ x.point (y.point * z.point)
    have h := hμ.cocycle x.point y.point z.point
    calc _ = x.value * y.value * z.value *
            (μ x.point y.point * μ (x.point * y.point) z.point) := by
          simp only [mul_comm, mul_left_comm]
      _ = x.value * y.value * z.value * (μ y.point z.point * μ x.point (y.point * z.point)) := by
          rw [h]
      _ = _ := by simp only [mul_comm, mul_left_comm])
  one_mul x := CochainExtension.ext (one_mul _) (by
    change 1 * x.value * μ 1 x.point = x.value
    rw [hμ.one_left, one_mul, mul_one])
  mul_one x := CochainExtension.ext (mul_one _) (by
    change x.value * 1 * μ x.point 1 = x.value
    rw [hμ.one_right, mul_one, mul_one])
  inv_mul_cancel x := CochainExtension.ext (inv_mul_cancel _) (by
    change (x.value * μ x.point⁻¹ x.point)⁻¹ * x.value * μ x.point⁻¹ x.point = 1
    rw [mul_assoc, inv_mul_cancel])

end CochainExtension

open CochainExtension

/-- A cochain whose inflation differs from a cocycle by a coboundary is a cocycle. -/
theorem cocycle_of_comp {G H A : Type*} [Group G] [Group H] [CommGroup A] {φ : G →* H}
    (hφ : Function.Surjective φ) {μ : G → G → A}
    (hμ : ∀ a b c, μ a b * μ (a * b) c = μ b c * μ a (b * c)) {β : H → H → A} {ν : G → A}
    (h : ∀ a b, μ a b * ν a * ν b = β (φ a) (φ b) * ν (a * b)) (p q s : H) :
    β p q * β (p * q) s = β q s * β p (q * s) := by
  obtain ⟨x, rfl⟩ := hφ p
  obtain ⟨y, rfl⟩ := hφ q
  obtain ⟨z, rfl⟩ := hφ s
  rw [← map_mul, ← map_mul]
  have e : ∀ x y, β (φ x) (φ y) = μ x y * (ν x * ν y / ν (x * y)) := fun x y => by
    rw [← mul_div_assoc, eq_div_iff_mul_eq', ← h, mul_assoc]
  calc β (φ x) (φ y) * β (φ (x * y)) (φ z)
      = μ x y * μ (x * y) z * ((ν x * ν y * ν z) / ν (x * y * z)) := by
        rw [e, e]
        simp only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
        rw [mul_inv_cancel_left]
    _ = μ y z * μ x (y * z) * ((ν x * ν y * ν z) / ν (x * (y * z))) := by
        rw [hμ, mul_assoc x]
    _ = β (φ y) (φ z) * β (φ x) (φ (y * z)) := by
        rw [e, e]
        simp only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
        rw [mul_inv_cancel_left]

/-- A cocycle that is symmetric between a central kernel and the group is cohomologous to an
inflated one, for divisible values. -/
theorem exists_inflated_of_symmetric {G H A : Type*} [Group G] [Group H] [CommGroup A]
    (hdiv : ∀ n : ℕ, n ≠ 0 → Function.Surjective fun a : A => a ^ n) (φ : G →* H)
    (hφ : Function.Surjective φ) (hc : φ.ker ≤ Subgroup.center G) {μ : G → G → A}
    (hμ : IsTwisting μ) (hsym : ∀ k ∈ φ.ker, ∀ x, μ k x = μ x k) :
    ∃ (β : H → H → A) (ν : G → A), IsTwisting β ∧ ν 1 = 1 ∧
      ∀ a b, μ a b * ν a * ν b = β (φ a) (φ b) * ν (a * b) := by
  classical
  let _ := CochainExtension.group hμ
  have hcomm : ∀ (x : CochainExtension μ), x.point ∈ φ.ker → ∀ y, x * y = y * x :=
    fun x hx y => CochainExtension.ext
      ((Subgroup.mem_center_iff.1 (hc hx) y.point).symm) (by
        change x.value * y.value * μ x.point y.point = y.value * x.value * μ y.point x.point
        rw [hsym _ hx, mul_comm x.value])
  let proj : CochainExtension μ →* G := { toFun := point, map_one' := rfl, map_mul' :=
      fun _ _ => rfl }
  let incl : A →* CochainExtension μ :=
    { toFun := fun a => ⟨1, a⟩
      map_one' := rfl
      map_mul' := fun a b => CochainExtension.ext (one_mul 1).symm (by
        change a * b = a * b * μ 1 1
        rw [hμ.one_left, mul_one]) }
  let P : Subgroup (CochainExtension μ) := φ.ker.comap proj
  let _ : CommGroup P :=
    { (inferInstance : Group P) with
      mul_comm := fun x y => Subtype.ext (hcomm _ x.2 _) }
  let j : A →* P := incl.codRestrict P fun a => φ.ker.one_mem
  have hj : Function.Injective (MonoidHom.toAdditive j) := fun a b h =>
    congrArg (fun z : P => z.1.value) h
  let _ : DivisibleBy (Additive A) ℕ := divisibleByOfSMulRightSurj (Additive A) ℕ fun {n} hn x =>
    ⟨Additive.ofMul (hdiv n hn x.toMul).choose,
      congrArg Additive.ofMul (hdiv n hn x.toMul).choose_spec⟩
  let _ : DivisibleBy (Additive A) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨r, hr⟩ := (Module.Baer.of_divisible (Additive A)).extension_property_addMonoidHom
    (MonoidHom.toAdditive j) hj (AddMonoidHom.id (Additive A))
  let R : P →* A := MonoidHom.toAdditive.symm r
  have hR : ∀ a, R (j a) = a := fun a =>
    congrArg Additive.toMul (DFunLike.congr_fun hr (Additive.ofMul a))
  -- the kernel of the retraction lies over the kernel of `φ`, one element over each
  let N : φ.ker → P := fun k => ⟨⟨k, 1⟩, k.2⟩
  let ν₀ : φ.ker → A := fun k => (R (N k))⁻¹
  have hN : ∀ x : P, R x = x.1.value * (ν₀ ⟨x.1.point, x.2⟩)⁻¹ := by
    intro x
    have h : x = j x.1.value * N ⟨x.1.point, x.2⟩ := Subtype.ext (CochainExtension.ext
      (one_mul _).symm (by
        change x.1.value = x.1.value * 1 * μ 1 x.1.point
        rw [hμ.one_left, mul_one, mul_one]))
    conv_lhs => rw [h, map_mul, hR]
    rw [inv_inv]
  have hN1 : ν₀ 1 = 1 := by
    have h : N 1 = 1 := rfl
    simp only [ν₀, h, map_one, inv_one]
  let t : H → G := fun h => if h = 1 then 1 else (hφ h).choose
  have ht : ∀ h, φ (t h) = h := by
    intro h
    by_cases hh : h = 1
    · simp [t, hh]
    · simp only [t, if_neg hh]
      exact (hφ h).choose_spec
  have ht1 : t 1 = 1 := if_pos rfl
  let c : G → φ.ker := fun g => ⟨(t (φ g))⁻¹ * g, by simp [MonoidHom.mem_ker, ht]⟩
  let ν : G → A := fun g => ν₀ (c g) * μ (t (φ g)) (c g)
  let L : G → CochainExtension μ := fun g => ⟨g, ν g⟩
  let K : φ.ker → CochainExtension μ := fun k => ⟨k, ν₀ k⟩
  let T : H → CochainExtension μ := fun h => ⟨t h, 1⟩
  have hL : ∀ g, L g = T (φ g) * K (c g) := fun g => CochainExtension.ext
    (mul_inv_cancel_left _ _).symm (by
      change ν g = 1 * ν₀ (c g) * μ (t (φ g)) (c g)
      rw [one_mul])
  have hK : ∀ k l, K k * K l = K (k * l) := by
    intro k l
    refine CochainExtension.ext rfl ?_
    have h := hN (⟨K k, k.2⟩ * ⟨K l, l.2⟩)
    rw [map_mul, hN, hN] at h
    simp only [K, mul_inv_cancel, one_mul] at h
    exact (eq_mul_inv_iff_mul_eq.1 h).symm.trans (one_mul _)
  let β : H → H → A := fun p q =>
    μ (t p) (t q) / (μ (t (p * q)) ((t (p * q))⁻¹ * (t p * t q)) *
      ν₀ ⟨(t (p * q))⁻¹ * (t p * t q), by simp [MonoidHom.mem_ker, ht]⟩)
  have hTT : ∀ p q, T p * T q =
      incl (β p q) * (T (p * q) * K (⟨(t (p * q))⁻¹ * (t p * t q),
        by simp [MonoidHom.mem_ker, ht]⟩ : φ.ker)) := by
    intro p q
    refine CochainExtension.ext (by
      change t p * t q = 1 * (t (p * q) * ((t (p * q))⁻¹ * (t p * t q)))
      rw [one_mul, mul_inv_cancel_left]) ?_
    change 1 * 1 * μ (t p) (t q) = β p q * (1 * ν₀ _ * μ (t (p * q)) _) * μ 1 _
    rw [hμ.one_left, mul_one, one_mul, one_mul, mul_one]
    simp only [β]
    rw [mul_comm (ν₀ _), div_mul_cancel]
  have hmain : ∀ a b, μ a b * ν a * ν b = β (φ a) (φ b) * ν (a * b) := by
    intro a b
    have h : L a * L b = incl (β (φ a) (φ b)) * L (a * b) := by
      have hca : ∀ y, K (c a) * y = y * K (c a) := hcomm _ (c a).2
      rw [hL a, hL b, hL (a * b), mul_assoc, ← mul_assoc (K (c a)), hca, mul_assoc (T (φ b)),
        ← mul_assoc, hTT, hK, mul_assoc, mul_assoc, hK]
      refine congrArg (incl _ * ·) (congrArg₂ (· * ·) (congrArg T (map_mul φ a b).symm)
        (congrArg K (Subtype.ext ?_)))
      have hb := Subgroup.mem_center_iff.1 (hc (c a).2) (t (φ b))
      simp only [c, Subgroup.coe_mul, map_mul] at hb ⊢
      calc _ = (t (φ a * φ b))⁻¹ * (t (φ a) *
              (t (φ b) * ((t (φ a))⁻¹ * a)) * ((t (φ b))⁻¹ * b)) := by group
        _ = _ := by rw [hb]; group
    have h' := congrArg value h
    change ν a * ν b * μ a b = β (φ a) (φ b) * ν (a * b) * μ 1 (a * b) at h'
    rw [hμ.one_left, mul_one] at h'
    rw [← h', mul_assoc, mul_comm (μ a b)]
  have hν1 : ν 1 = 1 := by
    have hc1 : c 1 = 1 := Subtype.ext (by simp [c, ht1])
    simp [ν, hc1, hN1, hμ.one_right]
  refine ⟨β, ν, ⟨fun p q s => ?_, fun q => ?_, fun p => ?_⟩, hν1, hmain⟩
  · exact cocycle_of_comp hφ hμ.cocycle hmain p q s
  · have h := hmain 1 (t q)
    rw [hμ.one_left, hν1, map_one, ht, one_mul, one_mul, one_mul] at h
    exact mul_eq_right.1 h.symm
  · have h := hmain (t p) 1
    rw [hμ.one_right, hν1, map_one, ht, mul_one, one_mul, mul_one] at h
    exact mul_eq_right.1 h.symm

/-- The inflation statement with values in the units of an algebraically closed field. -/
theorem exists_inflated_of_symmetric_units {G H k : Type*} [Group G] [Group H] [Field k]
    [IsAlgClosed k] (φ : G →* H) (hφ : Function.Surjective φ) (hc : φ.ker ≤ Subgroup.center G)
    {μ : G → G → kˣ} (hμ : IsTwisting μ) (hsym : ∀ x ∈ φ.ker, ∀ y, μ x y = μ y x) :
    ∃ (β : H → H → kˣ) (ν : G → kˣ), IsTwisting β ∧ ν 1 = 1 ∧
      ∀ a b, μ a b * ν a * ν b = β (φ a) (φ b) * ν (a * b) := by
  refine exists_inflated_of_symmetric (fun n hn a => ?_) φ hφ hc hμ hsym
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) (Nat.pos_of_ne_zero hn)
  exact ⟨Units.mk0 z fun h => a.ne_zero (hz.symm.trans (by rw [h, zero_pow hn])), Units.ext hz⟩

end FarTopology.Fusion
