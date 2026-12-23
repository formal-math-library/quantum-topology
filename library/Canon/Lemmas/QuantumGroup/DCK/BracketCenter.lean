/-
The Poisson algebra on the centre of the specialised De Concini–Kac form.
-/
import Canon.Lemmas.QuantumGroup.DCK.Bracket
import Canon.RingTheory.Poisson.DeformationQuantization

/-!
# The Poisson algebra on the centre

The divided commutator of lifts gives a bracket on the centre of `U_ζ`; it is alternating, obeys
the Jacobi identity and the Leibniz rule, and its graph is `IsBracket`.

## Main definitions

* `Uq.centreBracket a b`: the divided commutator of chosen lifts of `a` and `b`.
* `Uq.centrePoisson k C ζ`: the Poisson algebra on the centre of `U_ζ`.

## Main results

* `Uq.centreBracket_mk`: any lifts of central elements compute the bracket.
* `Uq.isBracket_iff_centrePoisson`: its graph is `IsBracket`.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

/-- The divided commutator is additive in its first argument. -/
theorem dckPoisson_add_left {x x' y : dckLocalForm k C ζ}
    (hy : dckLocalMk k C ζ y ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ)) :
    dckPoisson (x + x') y = dckPoisson x y + dckPoisson x' y := by
  have h := fun z => Subalgebra.mem_center_iff.1 hy (dckLocalMk k C ζ z)
  rw [dckPoisson_swap (h (x + x')).symm, dckPoisson_swap (h x).symm, dckPoisson_swap (h x').symm,
    ← dckAd_mk hy, ← dckAd_mk hy, ← dckAd_mk hy, map_add, map_add, neg_add]

/-- The divided commutator is homogeneous in its first argument. -/
theorem dckPoisson_smul_left {x y : dckLocalForm k C ζ} (c : k)
    (hy : dckLocalMk k C ζ y ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ)) :
    dckPoisson (c • x) y = c • dckPoisson x y := by
  have h := fun z => Subalgebra.mem_center_iff.1 hy (dckLocalMk k C ζ z)
  rw [dckPoisson_swap (h (c • x)).symm, dckPoisson_swap (h x).symm, ← dckAd_mk hy, ← dckAd_mk hy,
    map_smul, map_smul, smul_neg]

/-- The Leibniz rule in the first argument. -/
theorem dckPoisson_mul_left {x x' y : dckLocalForm k C ζ}
    (hy : dckLocalMk k C ζ y ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ)) :
    dckPoisson (x * x') y =
      dckPoisson x y * dckLocalMk k C ζ x' + dckLocalMk k C ζ x * dckPoisson x' y := by
  have h := fun z => Subalgebra.mem_center_iff.1 hy (dckLocalMk k C ζ z)
  rw [dckPoisson_swap (h (x * x')).symm, dckPoisson_swap (h x).symm, dckPoisson_swap (h x').symm,
    ← dckAd_mk hy, ← dckAd_mk hy, ← dckAd_mk hy, map_mul, dckAd_mul, neg_add, neg_mul, mul_neg]

/-- The divided commutator of chosen lifts. -/
def centreBracket (a b : deConciniKacSpecialization k C ζ) :
    deConciniKacSpecialization k C ζ :=
  dckPoisson (dckLocalMk_surjective a).choose (dckLocalMk_surjective b).choose

/-- **Any lifts of central elements compute the bracket.** -/
theorem centreBracket_mk {x y : dckLocalForm k C ζ}
    (hx : dckLocalMk k C ζ x ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (hy : dckLocalMk k C ζ y ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ)) :
    centreBracket (dckLocalMk k C ζ x) (dckLocalMk k C ζ y) = dckPoisson x y := by
  have h1 := (dckLocalMk_surjective (dckLocalMk k C ζ x)).choose_spec
  have h2 := (dckLocalMk_surjective (dckLocalMk k C ζ y)).choose_spec
  rw [centreBracket, dckPoisson_congr_left (by rw [h2]; exact hy) h1,
    dckPoisson_congr_right hx h2]

/-- The bracket of a central element is the derivation of any of its lifts. -/
theorem centreBracket_eq_dckAd {x : dckLocalForm k C ζ}
    (hx : dckLocalMk k C ζ x ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    {b : deConciniKacSpecialization k C ζ}
    (hb : b ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    centreBracket (dckLocalMk k C ζ x) b = dckAd x hx b := by
  obtain ⟨y, rfl⟩ := dckLocalMk_surjective b
  rw [centreBracket_mk hx hb, dckAd_mk]

variable {a a' b : deConciniKacSpecialization k C ζ}

/-- The bracket of central elements is central. -/
theorem centreBracket_mem_center
    (ha : a ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (hb : b ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    centreBracket a b ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ) := by
  obtain ⟨x, rfl⟩ := dckLocalMk_surjective a
  rw [centreBracket_eq_dckAd ha hb]
  exact dckAd_mem_center ha hb

/-- The bracket is antisymmetric on the centre. -/
theorem centreBracket_swap
    (ha : a ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (hb : b ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    centreBracket b a = -centreBracket a b := by
  obtain ⟨x, rfl⟩ := dckLocalMk_surjective a
  obtain ⟨y, rfl⟩ := dckLocalMk_surjective b
  rw [centreBracket_mk ha hb, centreBracket_mk hb ha,
    dckPoisson_swap (Subalgebra.mem_center_iff.1 hb _)]

/-- The bracket is additive in its first argument. -/
theorem centreBracket_add_left
    (ha : a ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (ha' : a' ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (hb : b ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    centreBracket (a + a') b = centreBracket a b + centreBracket a' b := by
  obtain ⟨x, rfl⟩ := dckLocalMk_surjective a
  obtain ⟨x', rfl⟩ := dckLocalMk_surjective a'
  obtain ⟨y, rfl⟩ := dckLocalMk_surjective b
  rw [← map_add, centreBracket_mk (by rw [map_add]; exact add_mem ha ha') hb,
    centreBracket_mk ha hb, centreBracket_mk ha' hb, dckPoisson_add_left hb]

/-- The bracket is homogeneous in its first argument. -/
theorem centreBracket_smul_left (c : k)
    (ha : a ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (hb : b ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    centreBracket (c • a) b = c • centreBracket a b := by
  obtain ⟨x, rfl⟩ := dckLocalMk_surjective a
  obtain ⟨y, rfl⟩ := dckLocalMk_surjective b
  rw [← map_smul, centreBracket_mk (by rw [map_smul]; exact Subalgebra.smul_mem _ ha c) hb,
    centreBracket_mk ha hb, dckPoisson_smul_left c hb]

/-- The Leibniz rule in the first argument. -/
theorem centreBracket_mul_left
    (ha : a ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (ha' : a' ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (hb : b ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    centreBracket (a * a') b = centreBracket a b * a' + a * centreBracket a' b := by
  obtain ⟨x, rfl⟩ := dckLocalMk_surjective a
  obtain ⟨x', rfl⟩ := dckLocalMk_surjective a'
  obtain ⟨y, rfl⟩ := dckLocalMk_surjective b
  rw [← map_mul, centreBracket_mk (by rw [map_mul]; exact mul_mem ha ha') hb,
    centreBracket_mk ha hb, centreBracket_mk ha' hb, dckPoisson_mul_left hb]

variable (k C ζ) in
/-- **The Poisson algebra on the centre of `U_ζ`.** -/
def centrePoisson :
    PoissonAlgebra k
      (Subalgebra.center k (deConciniKacSpecialization k C ζ)) where
  bracket := LinearMap.mk₂ k (fun a b => ⟨centreBracket a.1 b.1, centreBracket_mem_center a.2 b.2⟩)
    (fun a a' b => Subtype.ext (centreBracket_add_left a.2 a'.2 b.2))
    (fun c a b => Subtype.ext (centreBracket_smul_left c a.2 b.2))
    (fun a b b' => Subtype.ext (by
      show centreBracket a.1 (b.1 + b'.1) = centreBracket a.1 b.1 + centreBracket a.1 b'.1
      rw [centreBracket_swap (add_mem b.2 b'.2) a.2, centreBracket_add_left b.2 b'.2 a.2,
        centreBracket_swap b.2 a.2, centreBracket_swap b'.2 a.2, neg_add]))
    (fun c a b => Subtype.ext (by
      show centreBracket a.1 (c • b.1) = c • centreBracket a.1 b.1
      rw [centreBracket_swap (Subalgebra.smul_mem _ b.2 c) a.2,
        centreBracket_smul_left c b.2 a.2, centreBracket_swap b.2 a.2, smul_neg]))
  bracket_self a := Subtype.ext (by
    obtain ⟨x, hx⟩ := dckLocalMk_surjective (a : deConciniKacSpecialization k
      C ζ)
    show centreBracket a.1 a.1 = 0
    rw [← hx, centreBracket_mk (by rw [hx]; exact a.2) (by rw [hx]; exact a.2)]
    exact (dckPoisson_eq (z := 0) (by rw [sub_self, ZeroMemClass.coe_zero, smul_zero])).trans
      (map_zero _))
  jacobi a b c := Subtype.ext (by
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    obtain ⟨c, hc⟩ := c
    show centreBracket a (centreBracket b c) =
      centreBracket (centreBracket a b) c + centreBracket b (centreBracket a c)
    obtain ⟨x, rfl⟩ := dckLocalMk_surjective a
    obtain ⟨y, rfl⟩ := dckLocalMk_surjective b
    obtain ⟨z, hz⟩ := dckLocalMk_surjective
      (centreBracket (dckLocalMk k C ζ x) (dckLocalMk k C ζ y))
    have hzc : dckLocalMk k C ζ z ∈ Subalgebra.center k
        (deConciniKacSpecialization k C ζ) := by
      rw [hz]; exact centreBracket_mem_center ha hb
    rw [← hz, centreBracket_eq_dckAd hzc hc,
      dckAd_jacobi ha hb hzc (hz.trans (centreBracket_mk ha hb)) hc,
      centreBracket_eq_dckAd hb hc, centreBracket_eq_dckAd ha (dckAd_mem_center hb hc),
      centreBracket_eq_dckAd ha hc, centreBracket_eq_dckAd hb (dckAd_mem_center ha hc),
      sub_add_cancel])
  leibniz a b c := Subtype.ext (by
    obtain ⟨a, ha⟩ := a
    show centreBracket a (b.1 * c.1) =
      centreBracket a b.1 * c.1 + b.1 * centreBracket a c.1
    obtain ⟨x, rfl⟩ := dckLocalMk_surjective a
    rw [centreBracket_eq_dckAd ha (mul_mem b.2 c.2), dckAd_mul, centreBracket_eq_dckAd ha b.2,
      centreBracket_eq_dckAd ha c.2])

/-- The bracket of the Poisson algebra. -/
theorem coe_centrePoisson_bracket
    (a b : Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    ((centrePoisson k C ζ).bracket a b : deConciniKacSpecialization k C ζ) =
      centreBracket (a : deConciniKacSpecialization k C ζ) b :=
  rfl

/-- **The graph of the Poisson bracket is `IsBracket`.** -/
theorem isBracket_iff_centrePoisson
    (a b : Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (c : deConciniKacSpecialization k C ζ) :
    deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ
        (a : deConciniKacSpecialization k C ζ) (b : deConciniKacSpecialization k C ζ) c ↔
      c = (centrePoisson k C ζ).bracket a b := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨x, rfl⟩ := dckLocalMk_surjective a
  obtain ⟨y, rfl⟩ := dckLocalMk_surjective b
  rw [coe_centrePoisson_bracket]
  exact (isBracket_iff_dckPoisson hb ha).trans
    (by rw [centreBracket_mk ha hb]; exact eq_comm)

end Uq

end QuantumGroup
