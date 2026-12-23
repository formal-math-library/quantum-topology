import Canon.Lemmas.Subfactor.TwistedCentral
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.SimpleRing.Congr

/-!
# A crossed product by two elements inside its basic construction

Let `N` be a simple ring with trivial centraliser in `M = N + N u`, where the unit `u` normalises
`N` and does not lie in it: `M` is a crossed product of `N` by the group with two elements. Every
element of `M` is `a + b u` for unique `a` and `b` in `N`, and the flip `a + b u ↦ a - b u` is an
automorphism of `M` of order two that fixes `N`. The ring `M` is simple. When `2` is invertible,
the linear endomorphisms of `M` that commute with the right multiplications by `N` are the maps
`x ↦ p x + q φ(x)` with `p` and `q` in `M` and `φ` the flip: the algebra `B` of these
endomorphisms, which is the basic construction of `N` in `M`, is again a crossed product by the
group with two elements, now of the image of `M`, by the flip.

## Main results

* `Subfactor.IndexTwo.exists_basicConstruction`: the algebra `B` with its action on `M` and the
  map of `M` into it, for any subalgebra `N` of `M`.
* `Subfactor.IndexTwo.flip`, `Subfactor.IndexTwo.flip_mul`, `Subfactor.IndexTwo.flip_flip`: the
  flip and its properties.
* `Subfactor.IndexTwo.isSimpleRing`: the ring `M` is simple.
* `Subfactor.IndexTwo.exists_unit_basicConstruction`: the image of `M` in `B` is a simple ring
  with trivial centraliser, and `B` is the sum of this image and of its product with a unit that
  normalises the image and does not lie in it.
-/

namespace Subfactor

namespace IndexTwo

universe w u

variable {k : Type w} [Field k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-- The map `(a, b) ↦ a + b u` from `N × N` to `M`. -/
def sumMap (u : M) : (N × N) →ₗ[k] M :=
  (N.val.toLinearMap).coprod ((LinearMap.mulRight k u).comp N.val.toLinearMap)

theorem sumMap_apply (u : M) (p : N × N) : sumMap N u p = (p.1 : M) + (p.2 : M) * u := rfl

/-- The algebra of the linear endomorphisms of `M` that commute with the right multiplications
by the subalgebra `N`, with `M` mapped into it as the left multiplications. -/
theorem exists_basicConstruction :
    ∃ (B : Type u) (_ : Ring B) (_ : Algebra k B) (ρ : B →ₐ[k] Module.End k M) (L : M →ₐ[k] B),
      Function.Injective ρ ∧
      (∀ T : Module.End k M, T ∈ ρ.range ↔ ∀ m : M, ∀ n ∈ N, T (m * n) = T m * n) ∧
      ∀ m x, ρ (L m) x = m * x := by
  let S : Subalgebra k (Module.End k M) :=
    { carrier := {T | ∀ m : M, ∀ n ∈ N, T (m * n) = T m * n}
      mul_mem' := fun {S T} hS hT m n hn => by
        show S (T (m * n)) = S (T m) * n
        rw [hT m n hn, hS _ n hn]
      add_mem' := fun {S T} hS hT m n hn => by
        show S (m * n) + T (m * n) = (S m + T m) * n
        rw [hS m n hn, hT m n hn, add_mul]
      algebraMap_mem' := fun c m n hn => by
        show c • (m * n) = c • m * n
        rw [smul_mul_assoc] }
  refine ⟨S, inferInstance, inferInstance, S.val,
    (Algebra.lmul k M).codRestrict S (fun a m n _ => by
      show a * (m * n) = a * m * n
      rw [mul_assoc]), Subtype.coe_injective, fun T => ?_, fun m x => rfl⟩
  rw [Subalgebra.range_val]
  rfl

variable [IsSimpleRing N] (u : Mˣ) (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N)
  (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
  (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
  (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : k, m = c • (1 : M))

include hu' hdec hnot in
theorem sumMap_bijective : Function.Bijective (sumMap N (↑u : M)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    rw [sumMap_apply] at hp
    have hb := eq_zero_of_add_mul_unit N u hu' hnot p.1.2 p.2.2 hp
    rw [hb, zero_mul, add_zero] at hp
    exact Prod.ext (Subtype.ext hp) (Subtype.ext hb)
  · intro m
    obtain ⟨a, ha, b, hb, rfl⟩ := hdec m
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

/-- The flip of `M = N + N u`: the linear map `a + b u ↦ a - b u`. -/
noncomputable def flip : Module.End k M :=
  (LinearEquiv.ofBijective (sumMap N (↑u : M)) (sumMap_bijective N u hu' hdec hnot)).conj
    (LinearMap.prodMap LinearMap.id (-LinearMap.id))

theorem flip_apply {a b : M} (ha : a ∈ N) (hb : b ∈ N) :
    flip N u hu' hdec hnot (a + b * ↑u) = a - b * ↑u := by
  set e := LinearEquiv.ofBijective (sumMap N (↑u : M)) (sumMap_bijective N u hu' hdec hnot)
  have h : a + b * ↑u = e (⟨a, ha⟩, ⟨b, hb⟩) := rfl
  show e.conj (LinearMap.prodMap LinearMap.id (-LinearMap.id)) (a + b * ↑u) = _
  rw [h, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, e.symm_apply_apply]
  show (a : M) + ((-(⟨b, hb⟩ : N) : N) : M) * ↑u = _
  rw [Subalgebra.coe_neg, neg_mul, sub_eq_add_neg]

theorem flip_of_mem {a : M} (ha : a ∈ N) : flip N u hu' hdec hnot a = a := by
  have h := flip_apply N u hu' hdec hnot ha N.zero_mem
  rwa [zero_mul, add_zero, sub_zero] at h

theorem flip_one : flip N u hu' hdec hnot 1 = 1 := flip_of_mem N u hu' hdec hnot N.one_mem

theorem flip_unit : flip N u hu' hdec hnot (↑u : M) = -↑u := by
  have h := flip_apply N u hu' hdec hnot N.zero_mem N.one_mem
  rwa [one_mul, zero_add, zero_sub] at h

theorem flip_flip (m : M) : flip N u hu' hdec hnot (flip N u hu' hdec hnot m) = m := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hdec m
  rw [flip_apply N u hu' hdec hnot ha hb, sub_eq_add_neg, ← neg_mul,
    flip_apply N u hu' hdec hnot ha (N.neg_mem hb), neg_mul, sub_neg_eq_add]

include hu hcent in
theorem flip_mul (x y : M) : flip N u hu' hdec hnot (x * y) =
    flip N u hu' hdec hnot x * flip N u hu' hdec hnot y := by
  obtain ⟨hsq, -⟩ := sq_mem_of_normalizing_unit N u hu hu' hdec hnot hcent
  obtain ⟨a, ha, b, hb, rfl⟩ := hdec x
  obtain ⟨c, hc, d, hd, rfl⟩ := hdec y
  have e1 : (a + b * ↑u) * (c + d * ↑u) =
      (a * c + b * (↑u * d * ↑u⁻¹) * (↑u * ↑u)) + (a * d + b * (↑u * c * ↑u⁻¹)) * ↑u := by
    simp only [mul_add, add_mul, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
    abel
  have e2 : (a - b * ↑u) * (c - d * ↑u) =
      (a * c + b * (↑u * d * ↑u⁻¹) * (↑u * ↑u)) - (a * d + b * (↑u * c * ↑u⁻¹)) * ↑u := by
    simp only [add_mul, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul,
      mul_one]
    abel
  rw [flip_apply N u hu' hdec hnot ha hb, flip_apply N u hu' hdec hnot hc hd, e1, e2]
  exact flip_apply N u hu' hdec hnot
    (N.add_mem (N.mul_mem ha hc) (N.mul_mem (N.mul_mem hb (hu d hd)) hsq))
    (N.add_mem (N.mul_mem ha hd) (N.mul_mem hb (hu c hc)))

include hu hu' hdec hnot hcent in
/-- A simple ring `N` with trivial centraliser in `M = N + N u`, where the unit `u` normalises
`N` and does not lie in it: then `M` is a simple ring. -/
theorem isSimpleRing : IsSimpleRing M := by
  have : Nontrivial M := Subtype.coe_injective.nontrivial (α := N)
  obtain ⟨hsq, -⟩ := sq_mem_of_normalizing_unit N u hu hu' hdec hnot hcent
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  -- the ideal of the `c` in `N` with `c u` in `I`
  let K : TwoSidedIdeal N := TwoSidedIdeal.mk' {c : N | (c : M) * ↑u ∈ I}
    (by
      show ((0 : N) : M) * ↑u ∈ I
      rw [Subalgebra.coe_zero, zero_mul]
      exact I.zero_mem)
    (by
      intro x y hx hy
      show ((x + y : N) : M) * ↑u ∈ I
      rw [Subalgebra.coe_add, add_mul]
      exact I.add_mem hx hy)
    (by
      intro x hx
      show ((-x : N) : M) * ↑u ∈ I
      rw [Subalgebra.coe_neg, neg_mul]
      exact I.neg_mem hx)
    (by
      intro x y hy
      show ((x * y : N) : M) * ↑u ∈ I
      rw [Subalgebra.coe_mul, mul_assoc]
      exact I.mul_mem_left _ _ hy)
    (by
      intro x y hx
      show ((x * y : N) : M) * ↑u ∈ I
      have e : ((x * y : N) : M) * ↑u = (x : M) * ↑u * ((↑u⁻¹ : M) * y * ↑u) := by
        rw [Subalgebra.coe_mul]
        simp only [mul_assoc, Units.mul_inv_cancel_left]
      rw [e]
      exact I.mul_mem_right _ _ hx)
  have hK : ∀ c : N, c ∈ K ↔ (c : M) * ↑u ∈ I := fun c => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  -- the ideal of the `a` in `N` with `a + b u` in `I` for some `b` in `N`
  let J : TwoSidedIdeal N := TwoSidedIdeal.mk' {a : N | ∃ b : N, (a : M) + b * ↑u ∈ I}
    ⟨0, by
      rw [Subalgebra.coe_zero, zero_mul, add_zero]
      exact I.zero_mem⟩
    (by
      rintro x y ⟨b, hb⟩ ⟨b', hb'⟩
      refine ⟨b + b', ?_⟩
      have e : ((x + y : N) : M) + ((b + b' : N) : M) * ↑u =
          ((x : M) + b * ↑u) + ((y : M) + b' * ↑u) := by
        rw [Subalgebra.coe_add, Subalgebra.coe_add, add_mul]
        abel
      rw [e]
      exact I.add_mem hb hb')
    (by
      rintro x ⟨b, hb⟩
      refine ⟨-b, ?_⟩
      have e : ((-x : N) : M) + ((-b : N) : M) * ↑u = -((x : M) + b * ↑u) := by
        rw [Subalgebra.coe_neg, Subalgebra.coe_neg, neg_mul, neg_add]
      rw [e]
      exact I.neg_mem hb)
    (by
      rintro x y ⟨b, hb⟩
      refine ⟨x * b, ?_⟩
      have e : ((x * y : N) : M) + ((x * b : N) : M) * ↑u = (x : M) * ((y : M) + b * ↑u) := by
        rw [Subalgebra.coe_mul, Subalgebra.coe_mul, mul_add, mul_assoc]
      rw [e]
      exact I.mul_mem_left _ _ hb)
    (by
      rintro x y ⟨b, hb⟩
      refine ⟨b * ⟨_, hu y y.2⟩, ?_⟩
      have e : ((x * y : N) : M) + ((b * ⟨_, hu y y.2⟩ : N) : M) * ↑u =
          ((x : M) + b * ↑u) * y := by
        rw [Subalgebra.coe_mul, Subalgebra.coe_mul, add_mul]
        simp only [mul_assoc, Units.inv_mul, mul_one]
      rw [e]
      exact I.mul_mem_right _ _ hb)
  have hJ : ∀ a : N, a ∈ J ↔ ∃ b : N, (a : M) + b * ↑u ∈ I :=
    fun a => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  have htop : (↑u : M) ∈ I → I = ⊤ := fun h => by
    refine (TwoSidedIdeal.one_mem_iff I).1 ?_
    have := I.mul_mem_left (↑u⁻¹ : M) _ h
    rwa [Units.inv_mul] at this
  rcases eq_bot_or_eq_top K with hKb | hKt
  · rcases eq_bot_or_eq_top J with hJb | hJt
    · left
      refine le_antisymm (fun x hx => ?_) bot_le
      obtain ⟨a, ha, b, hb, rfl⟩ := hdec x
      have h1 : (⟨a, ha⟩ : N) ∈ J := (hJ _).2 ⟨⟨b, hb⟩, hx⟩
      rw [hJb] at h1
      have ha0 : a = 0 := congrArg Subtype.val ((TwoSidedIdeal.mem_bot N).1 h1)
      rw [ha0, zero_add] at hx
      have h2 : (⟨b, hb⟩ : N) ∈ K := (hK _).2 hx
      rw [hKb] at h2
      have hb0 : b = 0 := congrArg Subtype.val ((TwoSidedIdeal.mem_bot N).1 h2)
      rw [ha0, hb0, zero_mul, add_zero]
      exact (TwoSidedIdeal.mem_bot M).2 rfl
    · right
      have h1 : (1 : N) ∈ J := hJt ▸ trivial
      obtain ⟨b, hb⟩ := (hJ _).1 h1
      rw [Subalgebra.coe_one] at hb
      -- `b u` commutes with `N`
      have hcomm : ∀ n ∈ N, (b : M) * ↑u * n = n * ((b : M) * ↑u) := by
        intro n hn
        have h2 : (n * (1 + (b : M) * ↑u) - (1 + (b : M) * ↑u) * n) ∈ I :=
          I.sub_mem (I.mul_mem_left _ _ hb) (I.mul_mem_right _ _ hb)
        have e : n * (1 + (b : M) * ↑u) - (1 + (b : M) * ↑u) * n =
            (n * (b : M) - b * (↑u * n * ↑u⁻¹)) * ↑u := by
          simp only [mul_add, add_mul, sub_mul, mul_assoc, Units.inv_mul, mul_one, one_mul]
          abel
        rw [e] at h2
        have h3 : (⟨n, hn⟩ * b - b * ⟨_, hu n hn⟩ : N) ∈ K := (hK _).2 h2
        rw [hKb] at h3
        have h4 : n * (b : M) - b * (↑u * n * ↑u⁻¹) = 0 :=
          congrArg Subtype.val ((TwoSidedIdeal.mem_bot N).1 h3)
        have h5 : n * (b : M) = b * (↑u * n * ↑u⁻¹) := sub_eq_zero.1 h4
        rw [← mul_assoc, h5]
        simp only [mul_assoc, Units.inv_mul, mul_one]
      obtain ⟨c, hc⟩ := hcent _ hcomm
      by_cases hc1 : 1 + c = 0
      · exfalso
        have hc' : c = -1 := eq_neg_of_add_eq_zero_right hc1
        rw [hc', neg_smul, one_smul] at hc
        have h6 : (↑u⁻¹ : M) = -(b : M) := by
          have := congrArg (fun t => t * (↑u⁻¹ : M)) hc
          simp only [mul_assoc, Units.mul_inv, mul_one, neg_mul, one_mul] at this
          rw [this, neg_neg]
        have h7 : (↑u : M) = ↑u * ↑u * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
        have h8 : (↑u : M) ∈ N := by
          rw [h7, h6]
          exact N.mul_mem hsq (N.neg_mem b.2)
        exact hnot h8
      · refine (TwoSidedIdeal.one_mem_iff I).1 ?_
        rw [hc] at hb
        have h8 : (1 : M) + c • (1 : M) = (1 + c) • (1 : M) := by rw [add_smul, one_smul]
        rw [h8] at hb
        have h9 := I.mul_mem_left ((1 + c)⁻¹ • (1 : M)) _ hb
        rwa [smul_mul_smul_comm, inv_mul_cancel₀ hc1, one_smul, one_mul] at h9
  · right
    have h1 : (1 : N) ∈ K := hKt ▸ trivial
    have h2 := (hK _).1 h1
    rw [Subalgebra.coe_one, one_mul] at h2
    exact htop h2

include hu hcent in
theorem flip_mul_of_mem (m : M) {n : M} (hn : n ∈ N) :
    flip N u hu' hdec hnot (m * n) = flip N u hu' hdec hnot m * n := by
  rw [flip_mul N u hu hu' hdec hnot hcent, flip_of_mem N u hu' hdec hnot hn]

/-- A linear endomorphism `T` of `M = N + N u` that commutes with the right multiplications by
`N` is `x ↦ p x + q φ(x)`, where `φ` is the flip. -/
theorem apply_eq_of_forall_mul (h2 : (2 : k) ≠ 0) (T : Module.End k M)
    (hT : ∀ m : M, ∀ n ∈ N, T (m * n) = T m * n) (x : M) :
    T x = ((2⁻¹ : k) • (T 1 + T ↑u * ↑u⁻¹)) * x +
      ((2⁻¹ : k) • (T 1 - T ↑u * ↑u⁻¹)) * flip N u hu' hdec hnot x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hdec x
  rw [flip_apply N u hu' hdec hnot ha hb]
  have h1 : T a = T 1 * a := by rw [← hT 1 a ha, one_mul]
  have e : (↑u : M) * (↑u⁻¹ * b * ↑u) = b * ↑u := by
    simp only [mul_assoc, Units.mul_inv_cancel_left]
  have h3 : T (b * ↑u) = T ↑u * ↑u⁻¹ * (b * ↑u) := by
    calc T (b * ↑u) = T (↑u * (↑u⁻¹ * b * ↑u)) := by rw [e]
      _ = T ↑u * (↑u⁻¹ * b * ↑u) := hT _ _ (hu' b hb)
      _ = T ↑u * ↑u⁻¹ * (b * ↑u) := by simp only [mul_assoc]
  rw [map_add, h1, h3, smul_mul_assoc, smul_mul_assoc, ← smul_add]
  have e3 : (T 1 + T ↑u * ↑u⁻¹) * (a + b * ↑u) + (T 1 - T ↑u * ↑u⁻¹) * (a - b * ↑u) =
      (2 : k) • (T 1 * a + T ↑u * ↑u⁻¹ * (b * ↑u)) := by
    rw [two_smul]
    simp only [mul_add, add_mul, mul_sub, sub_mul]
    abel
  rw [e3, smul_smul, inv_mul_cancel₀ h2, one_smul]

include hu hu' hdec hnot hcent in
/-- A crossed product by the group with two elements inside its basic construction. Let `N` be a
simple ring with trivial centraliser in `M = N + N u`, where the unit `u` normalises `N` and
does not lie in it, and let `2` be invertible. Let the algebra `B` act faithfully on `M` as the
algebra of the linear endomorphisms of `M` that commute with the right multiplications by `N`,
and let `L` map `M` into `B` as the left multiplications. Then the image of `M` is a simple ring
with trivial centraliser in `B`, and `B` is the sum of the image of `M` and of its product with a
unit that normalises the image and does not lie in it: the flip `a + b u ↦ a - b u`. -/
theorem exists_unit_basicConstruction (h2 : (2 : k) ≠ 0) {B : Type*} [Ring B] [Algebra k B]
    (ρ : B →ₐ[k] Module.End k M) (hρ : Function.Injective ρ)
    (hB : ∀ T : Module.End k M, T ∈ ρ.range ↔ ∀ m : M, ∀ n ∈ N, T (m * n) = T m * n)
    (L : M →ₐ[k] B) (hL : ∀ m x, ρ (L m) x = m * x) :
    IsSimpleRing L.range ∧ ∃ v : Bˣ, (∀ x ∈ L.range, ↑v * x * ↑v⁻¹ ∈ L.range) ∧
      (∀ x ∈ L.range, ↑v⁻¹ * x * ↑v ∈ L.range) ∧
      (∀ T : B, ∃ a ∈ L.range, ∃ b ∈ L.range, T = a + b * ↑v) ∧ (↑v : B) ∉ L.range ∧
      ∀ T : B, (∀ x ∈ L.range, T * x = x * T) → ∃ c : k, T = c • (1 : B) := by
  have : Nontrivial M := Subtype.coe_injective.nontrivial (α := N)
  set φ := flip N u hu' hdec hnot with hφ
  obtain ⟨w, hw⟩ : ∃ w : B, ρ w = φ :=
    (hB φ).2 fun m n hn => flip_mul_of_mem N u hu hu' hdec hnot hcent m hn
  have hww : w * w = 1 := hρ (by
    rw [map_mul, map_one, hw]
    exact LinearMap.ext fun m => flip_flip N u hu' hdec hnot m)
  let v : Bˣ := ⟨w, w, hww, hww⟩
  have hLinj : Function.Injective L := fun m m' h => by
    have h1 := congrArg (fun T : B => ρ T 1) h
    simp only [hL, mul_one] at h1
    exact h1
  have hconj : ∀ m : M, w * L m * w = L (φ m) := fun m => hρ (by
    rw [map_mul, map_mul, hw]
    refine LinearMap.ext fun x => ?_
    show φ (ρ (L m) (φ x)) = ρ (L (φ m)) x
    rw [hL, hL, hφ, flip_mul N u hu hu' hdec hnot hcent, flip_flip])
  refine ⟨?_, v, ?_, ?_, ?_, ?_, ?_⟩
  · have hM : IsSimpleRing M := isSimpleRing N u hu hu' hdec hnot hcent
    exact IsSimpleRing.of_ringEquiv (AlgEquiv.ofInjective L hLinj).toRingEquiv hM
  · rintro _ ⟨m, rfl⟩
    exact ⟨φ m, (hconj m).symm⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨φ m, (hconj m).symm⟩
  · intro T
    refine ⟨L ((2⁻¹ : k) • (ρ T 1 + ρ T ↑u * ↑u⁻¹)), ⟨_, rfl⟩,
      L ((2⁻¹ : k) • (ρ T 1 - ρ T ↑u * ↑u⁻¹)), ⟨_, rfl⟩, hρ (LinearMap.ext fun x => ?_)⟩
    have h1 := apply_eq_of_forall_mul N u hu' hdec hnot h2 (ρ T) ((hB (ρ T)).1 ⟨T, rfl⟩) x
    rw [h1, map_add, map_mul]
    show _ = ρ (L _) x + ρ (L _) (ρ w x)
    rw [hL, hL, hw]
  · rintro ⟨m, hm⟩
    have h1 := congrArg (fun T : B => ρ T 1) hm
    have h3 := congrArg (fun T : B => ρ T ↑u) hm
    change ρ (L m) 1 = ρ w 1 at h1
    change ρ (L m) ↑u = ρ w ↑u at h3
    rw [hL, mul_one, hw, hφ, flip_one] at h1
    rw [hL, h1, one_mul, hw, hφ, flip_unit] at h3
    have h4 : (2 : k) • (↑u : M) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h3]
      exact neg_add_cancel _
    exact u.ne_zero ((smul_eq_zero.1 h4).resolve_left h2)
  · intro T hT
    have h1 : ∀ x, ρ T x = x * ρ T 1 := fun x => by
      have h := congrArg (fun S : B => ρ S 1) (hT (L x) ⟨x, rfl⟩)
      change ρ (T * L x) 1 = ρ (L x * T) 1 at h
      rw [map_mul, map_mul] at h
      change ρ T (ρ (L x) 1) = ρ (L x) (ρ T 1) at h
      rwa [hL, hL, mul_one] at h
    have hTB : ∀ m : M, ∀ n ∈ N, ρ T (m * n) = ρ T m * n := (hB (ρ T)).1 ⟨T, rfl⟩
    have h3 : ∀ n ∈ N, ρ T 1 * n = n * ρ T 1 := fun n hn => by
      rw [← hTB 1 n hn, one_mul, h1 n]
    obtain ⟨c, hc⟩ := hcent _ h3
    refine ⟨c, hρ (LinearMap.ext fun x => ?_)⟩
    rw [map_smul, map_one, h1 x, hc, mul_smul_comm, mul_one]
    rfl

end IndexTwo

end Subfactor
