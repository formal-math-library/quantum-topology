/-
Small vertices of Klein bottle kind and mirrored cusps: the isomorphisms of their edges that
extend.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.IndexTwoExtension
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Int.Order.Units

/-!
# Klein vertices and mirrored cusps

A Klein vertex is a group with a subgroup `E` of index two that is free abelian on `a` and
`t * t`, where `t` lies outside `E` and inverts `a`: the group of the twisted interval bundle over
the Klein bottle with its boundary.  Isomorphisms that keep `E` act on it, in this basis, exactly
by diagonal signs.

A mirrored cusp has its edge group `E` of index two, torsion free, and an involution `r` outside
`E` that centralises it.  Every isomorphism of the edge groups extends in exactly one way, so a
cusp puts no condition on a gluing.

## Main results

* `LowDimensionalTopology.Fibred.IsKleinVertex.exists_signs`, `.exists_equiv`.
* `LowDimensionalTopology.Fibred.IsMirroredCusp.exists_equiv`.

This file contains lemmas and auxiliary definitions only.
-/

namespace LowDimensionalTopology.Fibred

variable {G G' : Type*} [Group G] [Group G']

/-- A subgroup that is free abelian on an ordered pair. -/
structure IsLatticeBasis (E : Subgroup G) (x y : G) : Prop where
  /-- The two commute. -/
  commute : Commute x y
  /-- They generate. -/
  mem_iff : ∀ z, z ∈ E ↔ ∃ m n : ℤ, z = x ^ m * y ^ n
  /-- They are independent. -/
  eq_zero : ∀ m n : ℤ, x ^ m * y ^ n = 1 → m = 0 ∧ n = 0

namespace IsLatticeBasis

variable {E : Subgroup G} {E' : Subgroup G'} {x y : G} {x' y' : G'}

/-- Exponents in a basis add. -/
theorem pow_mul_pow (h : IsLatticeBasis E x y) (a b c d : ℤ) :
    x ^ a * y ^ b * (x ^ c * y ^ d) = x ^ (a + c) * y ^ (b + d) := by
  rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (y ^ b), (h.commute.zpow_zpow c b).symm.eq,
    mul_assoc, ← mul_assoc]

/-- Exponents in a basis are unique. -/
theorem exponents_eq (h : IsLatticeBasis E x y) {a b c d : ℤ}
    (he : x ^ a * y ^ b = x ^ c * y ^ d) : a = c ∧ b = d := by
  have h0 : x ^ (a - c) * y ^ (b - d) * (x ^ c * y ^ d) = x ^ c * y ^ d := by
    rw [h.pow_mul_pow, sub_add_cancel, sub_add_cancel, he]
  obtain ⟨h1, h2⟩ := h.eq_zero _ _ (mul_eq_right.1 h0)
  omega

/-- The basis with the signs changed. -/
theorem signs (h : IsLatticeBasis E x y) (s d : ℤˣ) :
    IsLatticeBasis E (x ^ (s : ℤ)) (y ^ (d : ℤ)) where
  commute := h.commute.zpow_zpow _ _
  mem_iff z := by
    rw [h.mem_iff]
    refine ⟨fun ⟨m, n, hz⟩ => ⟨s * m, d * n, ?_⟩, fun ⟨m, n, hz⟩ => ⟨s * m, d * n, ?_⟩⟩
    · rw [← zpow_mul, ← zpow_mul, ← mul_assoc, ← mul_assoc, Int.units_coe_mul_self,
        Int.units_coe_mul_self, one_mul, one_mul, hz]
    · rw [hz, ← zpow_mul, ← zpow_mul]
  eq_zero m n hmn := by
    rw [← zpow_mul, ← zpow_mul] at hmn
    obtain ⟨h1, h2⟩ := h.eq_zero _ _ hmn
    exact ⟨(mul_eq_zero.1 h1).resolve_left s.ne_zero, (mul_eq_zero.1 h2).resolve_left d.ne_zero⟩

/-- A lattice is commutative. -/
theorem commute_of_mem (h : IsLatticeBasis E x y) {a b : G} (ha : a ∈ E) (hb : b ∈ E) :
    Commute a b := by
  obtain ⟨m, n, rfl⟩ := (h.mem_iff a).1 ha
  obtain ⟨k, l, rfl⟩ := (h.mem_iff b).1 hb
  rw [commute_iff_eq, h.pow_mul_pow, h.pow_mul_pow, add_comm m k, add_comm n l]

/-- The first basis vector lies in the lattice. -/
theorem left_mem (h : IsLatticeBasis E x y) : x ∈ E := (h.mem_iff x).2 ⟨1, 0, by simp⟩

/-- The second basis vector lies in the lattice. -/
theorem right_mem (h : IsLatticeBasis E x y) : y ∈ E := (h.mem_iff y).2 ⟨0, 1, by simp⟩

/-- The isomorphism of two lattices that carries one basis to the other. -/
theorem exists_equiv (h : IsLatticeBasis E x y) (h' : IsLatticeBasis E' x' y') :
    ∃ f : E ≃* E', ∀ (m n : ℤ) (z : E), (z : G) = x ^ m * y ^ n →
      (f z : G') = x' ^ m * y' ^ n := by
  choose m n hz using fun z : E => (h.mem_iff z).1 z.2
  let f : E → E' := fun z => ⟨x' ^ m z * y' ^ n z, (h'.mem_iff _).2 ⟨_, _, rfl⟩⟩
  have hf : ∀ (a b : ℤ) (z : E), (z : G) = x ^ a * y ^ b → (f z : G') = x' ^ a * y' ^ b := by
    intro a b z e
    obtain ⟨rfl, rfl⟩ := h.exponents_eq (e.symm.trans (hz z))
    rfl
  have hmul : ∀ a b, f (a * b) = f a * f b := fun a b => Subtype.ext <| by
    rw [Subgroup.coe_mul, hf (m a + m b) (n a + n b) (a * b)
      (by rw [Subgroup.coe_mul, ← h.pow_mul_pow, ← hz, ← hz]), ← h'.pow_mul_pow]
  have hbij : Function.Bijective f := by
    refine ⟨fun a b e => ?_, fun z => ?_⟩
    · obtain ⟨e1, e2⟩ := h'.exponents_eq (congrArg Subtype.val e)
      exact Subtype.ext (by rw [hz a, hz b, e1, e2])
    · obtain ⟨a, b, e⟩ := (h'.mem_iff z).1 z.2
      exact ⟨⟨_, (h.mem_iff _).2 ⟨a, b, rfl⟩⟩, Subtype.ext ((hf a b _ rfl).trans e.symm)⟩
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' f hmul) hbij, hf⟩

end IsLatticeBasis

/-- A Klein vertex: an edge group of index two, a basis vector inverted by `t`, and `t`. -/
structure IsKleinVertex (E : Subgroup G) (a t : G) : Prop where
  /-- The edge group has index two. -/
  index_eq : E.index = 2
  /-- It is free on `a` and the square of `t`. -/
  basis : IsLatticeBasis E a (t * t)
  /-- The element lies outside. -/
  not_mem : t ∉ E
  /-- It inverts `a`. -/
  conj : t * a * t⁻¹ = a⁻¹

namespace IsKleinVertex

variable {E : Subgroup G} {E' : Subgroup G'} {a t : G} {a' t' : G'}

/-- The action of `t` on the edge group. -/
theorem conj_apply (h : IsKleinVertex E a t) (m n : ℤ) :
    t * (a ^ m * (t * t) ^ n) * t⁻¹ = a ^ (-m) * (t * t) ^ n := by
  have e1 : t * a ^ m * t⁻¹ = a ^ (-m) := by rw [← conj_zpow, h.conj, inv_zpow', ]
  have e2 : t * (t * t) ^ n * t⁻¹ = (t * t) ^ n := by
    rw [((Commute.refl t).mul_right (Commute.refl t)).zpow_right n |>.eq, mul_inv_cancel_right]
  calc t * (a ^ m * (t * t) ^ n) * t⁻¹ = t * a ^ m * t⁻¹ * (t * (t * t) ^ n * t⁻¹) := by group
    _ = _ := by rw [e1, e2]

/-- An isomorphism carrying edge group to edge group sends `a` to a power of `a'` and the square
of `t` to a power of the square of `t'`. -/
theorem exists_powers (h : IsKleinVertex E a t) (h' : IsKleinVertex E' a' t') (φ : G ≃* G')
    (hφ : ∀ z, z ∈ E ↔ φ z ∈ E') :
    ∃ s d : ℤ, φ a = a' ^ s ∧ φ (t * t) = (t' * t') ^ d := by
  have he : φ t * t'⁻¹ ∈ E' :=
    mul_inv_mem_of_index_two h'.index_eq h'.not_mem fun e => h.not_mem ((hφ t).2 e)
  obtain ⟨k, l, hkl⟩ := (h'.basis.mem_iff _).1 he
  obtain ⟨m, n, hmn⟩ := (h'.basis.mem_iff _).1 ((hφ a).1 h.basis.left_mem)
  have hact : ∀ z ∈ E', φ t * z * (φ t)⁻¹ = t' * z * t'⁻¹ := fun z hz => by
    have hc : Commute (φ t * t'⁻¹) (t' * z * t'⁻¹) :=
      h'.basis.commute_of_mem he (conj_mem_of_index_two h'.index_eq hz t')
    calc φ t * z * (φ t)⁻¹ = φ t * t'⁻¹ * (t' * z * t'⁻¹) * (φ t * t'⁻¹)⁻¹ := by group
      _ = _ := by rw [hc.eq, mul_inv_cancel_right]
  refine ⟨m, 2 * l + 1, ?_, ?_⟩
  · have e1 : a' ^ (-m) * (t' * t') ^ n = (φ a)⁻¹ := by
      rw [← h'.conj_apply, ← hmn, ← hact _ ((hφ a).1 h.basis.left_mem), ← map_inv, ← map_mul,
        ← map_mul, h.conj, map_inv]
    have e2 : a' ^ (m + -m) * (t' * t') ^ (n + n) = a' ^ (0 : ℤ) * (t' * t') ^ (0 : ℤ) := by
      rw [← h'.basis.pow_mul_pow, e1, ← hmn, mul_inv_cancel]
      simp
    obtain ⟨-, hn⟩ := h'.basis.exponents_eq e2
    rw [hmn, show n = 0 by omega, zpow_zero, mul_one]
  · have e : φ t = a' ^ k * (t' * t') ^ l * t' := by rw [← hkl, inv_mul_cancel_right]
    calc φ (t * t) = a' ^ k * (t' * t') ^ l * (t' * (a' ^ k * (t' * t') ^ l) * t'⁻¹) *
          (t' * t') := by rw [map_mul, e]; group
      _ = (t' * t') ^ (2 * l + 1) := by
        rw [h'.conj_apply, h'.basis.pow_mul_pow, add_neg_cancel, zpow_zero, one_mul, two_mul,
          zpow_add_one]

/-- **An isomorphism of Klein vertices acts on the edge by diagonal signs.** -/
theorem exists_signs (h : IsKleinVertex E a t) (h' : IsKleinVertex E' a' t') (φ : G ≃* G')
    (hφ : ∀ z, z ∈ E ↔ φ z ∈ E') :
    ∃ s d : ℤˣ, φ a = a' ^ (s : ℤ) ∧ φ (t * t) = (t' * t') ^ (d : ℤ) := by
  obtain ⟨s, d, hs, hd⟩ := h.exists_powers h' φ hφ
  obtain ⟨s', d', hs', hd'⟩ := h'.exists_powers h φ.symm fun z => by
    rw [hφ (φ.symm z), φ.apply_symm_apply]
  have key : a ^ (s' * s) * (t * t) ^ (d' * d) = a ^ (1 : ℤ) * (t * t) ^ (1 : ℤ) := by
    rw [zpow_one, zpow_one, zpow_mul, zpow_mul, ← hs', ← hd', ← map_zpow, ← map_zpow, ← hs, ← hd,
      φ.symm_apply_apply, φ.symm_apply_apply]
  obtain ⟨hu, hv⟩ := h.basis.exponents_eq key
  exact ⟨⟨s, s', by rwa [mul_comm], hu⟩, ⟨d, d', by rwa [mul_comm], hv⟩, hs, hd⟩

/-- **Every diagonal pair of signs is realised.** -/
theorem exists_equiv (h : IsKleinVertex E a t) (h' : IsKleinVertex E' a' t') (s d : ℤˣ) :
    ∃ φ : G ≃* G', (∀ z, z ∈ E ↔ φ z ∈ E') ∧ φ a = a' ^ (s : ℤ) ∧
      φ (t * t) = (t' * t') ^ (d : ℤ) := by
  obtain ⟨f, hf⟩ := h.basis.exists_equiv (h'.basis.signs s d)
  have hc : t' ^ (d : ℤ) ∉ E' := by
    rcases Int.units_eq_one_or d with rfl | rfl <;> simp [h'.not_mem]
  have hact : ∀ z ∈ E', t' ^ (d : ℤ) * z * (t' ^ (d : ℤ))⁻¹ = t' * z * t'⁻¹ := by
    rcases Int.units_eq_one_or d with rfl | rfl
    · simp
    · intro z hz
      have hc := h'.basis.commute_of_mem h'.basis.right_mem
        (conj_mem_of_index_two h'.index_eq hz t'⁻¹)
      calc _ = t'⁻¹ * z * t'⁻¹⁻¹ := by simp
        _ = t' * t' * (t'⁻¹ * z * t'⁻¹⁻¹) * (t' * t')⁻¹ := by rw [hc.eq, mul_inv_cancel_right]
        _ = _ := by group
  obtain ⟨φ, hφ, hφt⟩ := exists_mulEquiv_of_index_two h.index_eq h.not_mem h'.index_eq hc f
    (fun x y hxy => by
      obtain ⟨m, n, hx⟩ := (h.basis.mem_iff x).1 x.2
      rw [hx, h.conj_apply] at hxy
      rw [hact _ (f x).2, hf m n x hx, hf (-m) n y hxy.symm, ← zpow_mul, ← zpow_mul, ← zpow_mul,
        h'.conj_apply, mul_neg])
    (fun x hx => by
      rw [hf 0 1 x (by rw [← hx]; simp), zpow_zero, one_mul, zpow_one,
        (Commute.refl t').mul_zpow])
  have hφa : φ a = a' ^ (s : ℤ) := by
    have := hf 1 0 ⟨a, h.basis.left_mem⟩ (by simp)
    simpa [this] using hφ ⟨a, h.basis.left_mem⟩
  have hφu : φ (t * t) = (t' * t') ^ (d : ℤ) := by
    have := hf 0 1 ⟨t * t, h.basis.right_mem⟩ (by simp)
    simpa [this] using hφ ⟨t * t, h.basis.right_mem⟩
  refine ⟨φ, fun z => ⟨fun hz => hφ ⟨z, hz⟩ ▸ (f ⟨z, hz⟩).2, fun hz => ?_⟩, hφa, hφu⟩
  obtain ⟨w, hw⟩ := f.surjective ⟨φ z, hz⟩
  have : φ (w : G) = φ z := (hφ w).trans (congrArg Subtype.val hw)
  exact φ.injective this ▸ w.2

end IsKleinVertex

/-- A mirrored cusp: an edge group of index two without torsion and a central involution. -/
structure IsMirroredCusp (E : Subgroup G) (r : G) : Prop where
  /-- The edge group has index two. -/
  index_eq : E.index = 2
  /-- The reflection lies outside. -/
  not_mem : r ∉ E
  /-- It is an involution. -/
  sq_eq_one : r * r = 1
  /-- It centralises the edge group. -/
  commute : ∀ x ∈ E, Commute r x
  /-- The edge group has no involution. -/
  eq_one_of_sq : ∀ x ∈ E, x * x = 1 → x = 1

namespace IsMirroredCusp

variable {E : Subgroup G} {E' : Subgroup G'} {r : G} {r' : G'}

/-- The reflection is the only involution of a mirrored cusp. -/
theorem eq_of_sq (h : IsMirroredCusp E r) {x : G} (hx : x ∉ E) (hsq : x * x = 1) : x = r := by
  have hxr := mul_inv_mem_of_index_two h.index_eq h.not_mem hx
  have hc := h.commute _ hxr
  refine mul_inv_eq_one.1 (h.eq_one_of_sq _ hxr ?_)
  have e := hc.mul_mul_mul_comm (x * r⁻¹) r
  rw [inv_mul_cancel_right, hsq, h.sq_eq_one, mul_one] at e
  exact e.symm

/-- **Every isomorphism of the edge groups of two mirrored cusps extends.** -/
theorem exists_equiv (h : IsMirroredCusp E r) (h' : IsMirroredCusp E' r') (f : E ≃* E') :
    ∃ φ : G ≃* G', (∀ x : E, φ x = f x) ∧ φ r = r' :=
  exists_mulEquiv_of_index_two h.index_eq h.not_mem h'.index_eq h'.not_mem f
    (fun x y hxy => by
      rw [(h.commute x x.2).eq, mul_inv_cancel_right] at hxy
      rw [(h'.commute _ (f x).2).eq, mul_inv_cancel_right, Subtype.ext hxy])
    (fun x hx => by
      rw [h.sq_eq_one] at hx
      rw [h'.sq_eq_one, show x = 1 from Subtype.ext hx.symm, map_one, Subgroup.coe_one])

end IsMirroredCusp

end LowDimensionalTopology.Fibred
