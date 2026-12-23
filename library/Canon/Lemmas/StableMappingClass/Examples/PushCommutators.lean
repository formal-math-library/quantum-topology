/-
The power of the boundary twist in a product of commutators of lifted point pushes.
-/
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group

/-!
# Commutators of lifts of point pushes

Let `F` be free on `a₁, b₁, …, a_g, b_g` and `R` the product of the commutators `[aᵢ, bᵢ]`.  If
`Aᵢ`, `Bᵢ` are automorphisms of `F` that fix `R` and induce the conjugations by `aᵢ`, `bᵢ` on
`F / ⟨⟨R⟩⟩` and the product of the commutators `[Aᵢ, Bᵢ]` is the conjugation by `R ^ m`, then
`m = 2 - 2g`.  The power is seen in a nilpotent group of class three with coordinates in the
integers, where only the effect of the automorphisms up to the second step matters.

## Main results

* `StableMappingClass.PushCommutators.eq_two_sub_two_mul`: the power.
-/

open Surface (surfaceRelator)

noncomputable section

namespace StableMappingClass.PushCommutators

/-- Integer coordinates of a nilpotent group of class three. -/
@[ext]
structure Coord where
  /-- The first exponent. -/
  x : ℤ
  /-- The second exponent. -/
  y : ℤ
  /-- The product of the first and the second. -/
  r : ℤ
  /-- The product of the first, the second and the first. -/
  t : ℤ

namespace Coord

instance : Mul Coord :=
  ⟨fun u v => ⟨u.x + v.x, u.y + v.y, u.r + v.r + u.x * v.y,
    u.t + v.t + u.x * (v.x * v.y - v.r) + u.r * v.x⟩⟩

instance : One Coord := ⟨⟨0, 0, 0, 0⟩⟩

instance : Inv Coord := ⟨fun u => ⟨-u.x, -u.y, -u.r + u.x * u.y, -u.t⟩⟩

theorem mul_eq (u v : Coord) : u * v = ⟨u.x + v.x, u.y + v.y, u.r + v.r + u.x * v.y,
    u.t + v.t + u.x * (v.x * v.y - v.r) + u.r * v.x⟩ := rfl

theorem one_eq : (1 : Coord) = ⟨0, 0, 0, 0⟩ := rfl

theorem inv_eq (u : Coord) : u⁻¹ = ⟨-u.x, -u.y, -u.r + u.x * u.y, -u.t⟩ := rfl

instance : Group Coord :=
  Group.ofLeftAxioms (fun u v w => by ext <;> simp only [mul_eq] <;> ring)
    (fun u => by ext <;> simp only [mul_eq, one_eq] <;> ring)
    (fun u => by ext <;> simp only [mul_eq, one_eq, inv_eq] <;> ring)

end Coord

variable {g : ℕ}

/-- The free group of the handles. -/
abbrev Word (g : ℕ) : Type := FreeGroup (Fin g ⊕ Fin g)

variable (p q : Fin g ⊕ Fin g → ℤ)

/-- The coordinates of a word, for two values on each generator. -/
def coord : Word g →* Coord :=
  FreeGroup.lift fun v => ⟨p v, q v, 0, 0⟩

@[simp] theorem coord_of (v : Fin g ⊕ Fin g) : coord p q (FreeGroup.of v) = ⟨p v, q v, 0, 0⟩ :=
  FreeGroup.lift_apply_of

/-- The first exponent as a homomorphism. -/
def xHom : Word g →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd (coord p q w).x
  map_one' := by simp [Coord.one_eq]
  map_mul' u v := by simp [Coord.mul_eq]

/-- The second exponent as a homomorphism. -/
def yHom : Word g →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd (coord p q w).y
  map_one' := by simp [Coord.one_eq]
  map_mul' u v := by simp [Coord.mul_eq]

/-- A homomorphism to a commutative group is trivial on the relator. -/
theorem map_relator {C : Type*} [CommGroup C] (h : Word g →* C) : h (surfaceRelator g) = 1 := by
  rw [surfaceRelator, map_list_prod, List.map_ofFn]
  refine List.prod_eq_one fun c hc => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
  simp

theorem x_relator : (coord p q (surfaceRelator g)).x = 0 :=
  congrArg Multiplicative.toAdd (map_relator (xHom p q))

theorem y_relator : (coord p q (surfaceRelator g)).y = 0 :=
  congrArg Multiplicative.toAdd (map_relator (yHom p q))

/-- The product of a list of elements without exponents adds the third coordinate. -/
theorem r_prod (l : List Coord) (h : ∀ c ∈ l, c.x = 0 ∧ c.y = 0) :
    l.prod.r = (l.map Coord.r).sum ∧ l.prod.x = 0 ∧ l.prod.y = 0 := by
  induction l with
  | nil => simp [Coord.one_eq]
  | cons c l ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun d hd => h d (List.mem_cons_of_mem c hd)
    obtain ⟨hx, hy⟩ := h c List.mem_cons_self
    simp [Coord.mul_eq, hx, hy, h1, h2, h3]

/-- The third coordinate of the relator is the form on the two values. -/
theorem r_relator : (coord p q (surfaceRelator g)).r =
    ∑ i : Fin g, (p (.inl i) * q (.inr i) - p (.inr i) * q (.inl i)) := by
  rw [surfaceRelator, map_list_prod, List.map_ofFn, (r_prod _ ?_).1, List.map_ofFn, List.sum_ofFn]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Coord.mul_eq, Coord.inv_eq]
    ring
  · intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    simp [Coord.mul_eq, Coord.inv_eq]

/-- A word in the normal closure of the relator has no exponents and a multiple of the third
coordinate of the relator, the same multiple for all values. -/
theorem exists_multiple {n : Word g} (hn : n ∈ Subgroup.normalClosure {surfaceRelator g}) :
    ∃ k : ℤ, ∀ p q, (coord p q n).x = 0 ∧ (coord p q n).y = 0 ∧
      (coord p q n).r = k * (coord p q (surfaceRelator g)).r := by
  let K : Subgroup (Word g) :=
    { carrier := {n | ∃ k : ℤ, ∀ p q, (coord p q n).x = 0 ∧ (coord p q n).y = 0 ∧
        (coord p q n).r = k * (coord p q (surfaceRelator g)).r}
      one_mem' := ⟨0, fun p q => by simp [Coord.one_eq]⟩
      mul_mem' := fun {u v} ⟨k, hk⟩ ⟨l, hl⟩ => ⟨k + l, fun p q => by
        obtain ⟨h1, h2, h3⟩ := hk p q
        obtain ⟨h4, h5, h6⟩ := hl p q
        simp [Coord.mul_eq, h1, h2, h3, h4, h5, h6, add_mul]⟩
      inv_mem' := fun {u} ⟨k, hk⟩ => ⟨-k, fun p q => by
        obtain ⟨h1, h2, h3⟩ := hk p q
        simp [Coord.inv_eq, h1, h2, h3]⟩ }
  have : K.Normal := ⟨fun u ⟨k, hk⟩ c => ⟨k, fun p q => by
    obtain ⟨h1, h2, h3⟩ := hk p q
    simp only [map_mul, map_inv, Coord.mul_eq, Coord.inv_eq, h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> ring⟩⟩
  refine Subgroup.normalClosure_le_normal (N := K) ?_ hn
  rintro _ rfl
  exact ⟨1, fun p q => ⟨x_relator p q, y_relator p q, (one_mul _).symm⟩⟩

/-- An automorphism fixing the relator that is the conjugation by `a` modulo the relator. -/
structure IsShift (A : MulAut (Word g)) (a : Word g) : Prop where
  fix : A (surfaceRelator g) = surfaceRelator g
  mod : ∀ v, A v * (a * v * a⁻¹)⁻¹ ∈ Subgroup.normalClosure {surfaceRelator g}

variable (g) in
/-- The automorphisms that keep every homomorphism to the integers. -/
def keepHom : Subgroup (MulAut (Word g)) where
  carrier := {A | ∀ (h : Word g →* Multiplicative ℤ) (w : Word g), h (A w) = h w}
  one_mem' h w := rfl
  mul_mem' {A B} hA hB h w := by rw [MulAut.mul_apply, hA, hB]
  inv_mem' {A} hA h w := by
    conv_rhs => rw [← MulAut.apply_inv_self _ A w]
    rw [hA]

variable {p q} {A B : MulAut (Word g)} {a b : Word g}

theorem IsShift.mem_keepHom (h : IsShift A a) : A ∈ keepHom g := fun f w => by
  have hle : Subgroup.normalClosure {surfaceRelator g} ≤ f.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (map_relator f))
  have h1 := hle (h.mod w)
  rwa [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_inv, mul_right_comm,
    mul_inv_cancel, one_mul, mul_inv_eq_one] at h1

variable (A) (hA : A ∈ keepHom g)

variable (p q) in
/-- The change of the third coordinate. -/
def dr (w : Word g) : ℤ := (coord p q (A w)).r - (coord p q w).r

variable (p q) in
/-- The change of the fourth coordinate. -/
def dt (w : Word g) : ℤ := (coord p q (A w)).t - (coord p q w).t

include hA

theorem x_apply (w : Word g) : (coord p q (A w)).x = (coord p q w).x :=
  congrArg Multiplicative.toAdd (hA (xHom p q) w)

theorem y_apply (w : Word g) : (coord p q (A w)).y = (coord p q w).y :=
  congrArg Multiplicative.toAdd (hA (yHom p q) w)

theorem dr_mul (u v : Word g) : dr p q A (u * v) = dr p q A u + dr p q A v := by
  simp only [dr, map_mul, Coord.mul_eq, x_apply A hA, y_apply A hA]
  ring

theorem dr_inv (u : Word g) : dr p q A u⁻¹ = -dr p q A u := by
  simp only [dr, map_inv, Coord.inv_eq, x_apply A hA, y_apply A hA]
  ring

theorem dt_mul (u v : Word g) : dt p q A (u * v) = dt p q A u + dt p q A v +
    (dr p q A u * (coord p q v).x - (coord p q u).x * dr p q A v) := by
  simp only [dt, dr, map_mul, Coord.mul_eq, x_apply A hA, y_apply A hA]
  ring

omit hA in
theorem dt_inv (u : Word g) : dt p q A u⁻¹ = -dt p q A u := by
  simp only [dt, map_inv, Coord.inv_eq]
  ring

/-- The change of the fourth coordinate of a commutator. -/
theorem dt_commutator (u v : Word g) : dt p q A (u * v * u⁻¹ * v⁻¹) =
    2 * (dr p q A u * (coord p q v).x - (coord p q u).x * dr p q A v) := by
  simp only [dt_mul A hA, dt_inv A, dr_mul A hA, dr_inv A hA, map_mul, map_inv, Coord.mul_eq,
    Coord.inv_eq]
  ring

/-- The change of the fourth coordinate of a product of commutators adds up. -/
theorem dt_prod (l : List (Word g)) (hx : ∀ c ∈ l, (coord p q c).x = 0)
    (hr : ∀ c ∈ l, dr p q A c = 0) :
    dt p q A l.prod = (l.map (dt p q A)).sum ∧ dr p q A l.prod = 0 := by
  induction l with
  | nil => simp [dt, dr]
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := ih (fun d hd => hx d (List.mem_cons_of_mem c hd))
      fun d hd => hr d (List.mem_cons_of_mem c hd)
    simp [dt_mul A hA, dr_mul A hA, h1, h2, hx c List.mem_cons_self, hr c List.mem_cons_self]

/-- The fourth coordinate of the relator changes by twice the sum over the handles. -/
theorem dt_relator : dt p q A (surfaceRelator g) = 2 * ∑ i : Fin g,
    (dr p q A (FreeGroup.of (.inl i)) * p (.inr i) -
      p (.inl i) * dr p q A (FreeGroup.of (.inr i))) := by
  rw [surfaceRelator, (dt_prod A hA _ ?_ ?_).1, List.map_ofFn, List.sum_ofFn, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.comp_apply, dt_commutator A hA]
    simp
  · intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    simp [Coord.mul_eq, Coord.inv_eq]
  · intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    simp only [dr_mul A hA, dr_inv A hA]
    ring

/-- On the normal closure of the relator an automorphism fixing it changes neither coordinate. -/
theorem dr_dt_of_mem_normalClosure (hR : A (surfaceRelator g) = surfaceRelator g) {n : Word g}
    (hn : n ∈ Subgroup.normalClosure {surfaceRelator g}) :
    dr p q A n = 0 ∧ dt p q A n = 0 ∧ (coord p q n).x = 0 := by
  let K : Subgroup (Word g) :=
    { carrier := {n | dr p q A n = 0 ∧ dt p q A n = 0 ∧ (coord p q n).x = 0}
      one_mem' := by simp [dr, dt, Coord.one_eq]
      mul_mem' := fun {u v} ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩ => by
        simp [dr_mul A hA, dt_mul A hA, h1, h2, h3, h4, h5, h6, Coord.mul_eq]
      inv_mem' := fun {u} ⟨h1, h2, h3⟩ => by
        simp [dr_inv A hA, dt_inv A, h1, h2, h3, Coord.inv_eq] }
  have : K.Normal := ⟨fun u ⟨h1, h2, h3⟩ c => by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [dr_mul A hA, dt_mul A hA, dr_inv A hA, dt_inv A, h1, h2, h3, Coord.mul_eq,
        Coord.inv_eq]
    all_goals ring⟩
  refine Subgroup.normalClosure_le_normal (N := K) ?_ hn
  rintro _ rfl
  exact ⟨by simp [dr, hR], by simp [dt, hR], x_relator p q⟩

omit hA
variable {A}

/-- The change of the third coordinate under a shift: the value of the conjugation and a multiple
of the third coordinate of the relator, given on each generator by the generator paired with it. -/
theorem IsShift.dr_of (h : IsShift A a) (p q : Fin g ⊕ Fin g → ℤ) (i : Fin g) :
    dr p q A (FreeGroup.of (.inl i)) = (coord p q a).x * q (.inl i) - p (.inl i) * (coord p q a).y +
        (coord (Pi.single (.inr i) 1) 0 a).x * (coord p q (surfaceRelator g)).r ∧
      dr p q A (FreeGroup.of (.inr i)) =
        (coord p q a).x * q (.inr i) - p (.inr i) * (coord p q a).y -
        (coord (Pi.single (.inl i) 1) 0 a).x * (coord p q (surfaceRelator g)).r := by
  classical
  have key : ∀ v : Word g, ∃ k : ℤ, ∀ p q : Fin g ⊕ Fin g → ℤ, dr p q A v =
      (coord p q a).x * (coord p q v).y - (coord p q v).x * (coord p q a).y +
        k * (coord p q (surfaceRelator g)).r := fun v => by
    obtain ⟨k, hk⟩ := exists_multiple (h.mod v)
    refine ⟨k, fun p q => ?_⟩
    obtain ⟨-, -, h3⟩ := hk p q
    have hx := x_apply (p := p) (q := q) A h.mem_keepHom v
    have hy := y_apply (p := p) (q := q) A h.mem_keepHom v
    simp only [map_mul, map_inv, Coord.mul_eq, Coord.inv_eq, hx, hy] at h3
    rw [← h3, dr]
    ring
  have hxy : ∀ (p q q' : Fin g ⊕ Fin g → ℤ) (w : Word g),
      (coord p q w).x = (coord p q' w).x ∧ (coord q p w).y = (coord p q' w).x := fun p q q' w => by
    induction w using FreeGroup.induction_on <;> simp_all [Coord.one_eq, Coord.mul_eq, Coord.inv_eq]
  have hzero : ∀ p' q' : Fin g ⊕ Fin g → ℤ, ∑ j : Fin g,
      (dr p' q' A (FreeGroup.of (.inl j)) * p' (.inr j) -
        p' (.inl j) * dr p' q' A (FreeGroup.of (.inr j))) = 0 := fun p' q' => by
    have h2 := dt_relator (p := p') (q := q') A h.mem_keepHom
    rw [dt, h.fix, sub_self, eq_comm, mul_eq_zero] at h2
    exact h2.resolve_left two_ne_zero
  constructor
  · obtain ⟨k, hk⟩ := key (FreeGroup.of (.inl i))
    have h0 := hzero (Pi.single (.inr i) 1) (Pi.single (.inl i) 1)
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h0
    simp at h0
    rw [hk] at h0
    simp [r_relator, Pi.single_apply] at h0
    rw [hk, coord_of, ← (hxy (Pi.single (.inr i) 1) (Pi.single (.inl i) 1) 0 a).1]
    linear_combination (coord p q (surfaceRelator g)).r * -h0
  · obtain ⟨k, hk⟩ := key (FreeGroup.of (.inr i))
    have h0 := hzero (Pi.single (.inl i) 1) (Pi.single (.inr i) 1)
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h0
    simp at h0
    rw [hk] at h0
    simp [r_relator, Pi.single_apply] at h0
    rw [hk, coord_of, ← (hxy (Pi.single (.inl i) 1) (Pi.single (.inr i) 1) 0 a).1]
    linear_combination (coord p q (surfaceRelator g)).r * h0

/-- The change of the fourth coordinate under the composite with another shift. -/
theorem IsShift.dt_apply (hA : IsShift A a) (hB : IsShift B b) (w : Word g) :
    dt p q A (B w) = dt p q A w +
      2 * (dr p q A b * (coord p q w).x - (coord p q b).x * dr p q A w) := by
  have hk := hA.mem_keepHom
  obtain ⟨n, ⟨h1, h2, h3⟩, e⟩ : ∃ n, (dr p q A n = 0 ∧ dt p q A n = 0 ∧ (coord p q n).x = 0) ∧
      B w = n * (b * w * b⁻¹ * w⁻¹) * w :=
    ⟨_, dr_dt_of_mem_normalClosure A hk hA.fix (hB.mod w), by group⟩
  rw [e, dt_mul A hk, dt_mul A hk, dt_commutator A hk, dr_mul A hk, h1, h2]
  simp only [dr_mul A hk, dr_inv A hk, map_mul, map_inv, Coord.mul_eq, Coord.inv_eq, h1, h3]
  ring

/-- The commutator of two shifts changes the fourth coordinate by the defect of the pair. -/
theorem IsShift.dt_commutatorAut (hA : IsShift A a) (hB : IsShift B b) (w : Word g) :
    A * B * (B * A)⁻¹ ∈ keepHom g ∧ dr p q (A * B * (B * A)⁻¹) w = 0 ∧
      dt p q (A * B * (B * A)⁻¹) w =
        2 * (dr p q A b * (coord p q w).x - (coord p q b).x * dr p q A w) -
          2 * (dr p q B a * (coord p q w).x - (coord p q a).x * dr p q B w) := by
  have hk := hA.mem_keepHom
  have hl := hB.mem_keepHom
  have hP : A * B * (B * A)⁻¹ ∈ keepHom g :=
    mul_mem (mul_mem hk hl) (inv_mem (mul_mem hl hk))
  set P := A * B * (B * A)⁻¹ with hPdef
  have hPW : ∀ v, P ((B * A) v) = (A * B) v := fun v => by
    simp [hPdef, MulAut.mul_apply]
  have hdr : ∀ {C : MulAut (Word g)}, C ∈ keepHom g → ∀ (D : MulAut (Word g)), D ∈ keepHom g →
      ∀ v, dr p q C (D v) = dr p q C v := by
    intro C hC D hD v
    let f : Word g →* Multiplicative ℤ :=
      { toFun := fun u => Multiplicative.ofAdd (dr p q C u)
        map_one' := by simp [dr]
        map_mul' := fun u u' => by simp [dr_mul C hC] }
    exact congrArg Multiplicative.toAdd (hD f v)
  have hr0 : ∀ v, dr p q P v = 0 := fun v => by
    have h1 := hdr hP (B * A) (mul_mem hl hk) v
    have h2 := hdr hk B hl v
    have h3 := hdr hl A hk v
    have h4 := congrArg (fun u => (coord p q u).r) (hPW v)
    simp only [dr, MulAut.mul_apply] at h1 h2 h3 h4 ⊢
    linarith
  refine ⟨hP, hr0 w, ?_⟩
  let f : Word g →* Multiplicative ℤ :=
    { toFun := fun u => Multiplicative.ofAdd (dt p q P u)
      map_one' := by simp [dt]
      map_mul' := fun u u' => by simp [dt_mul P hP, hr0] }
  have h1 : dt p q P ((B * A) w) = dt p q P w :=
    congrArg Multiplicative.toAdd ((mul_mem hl hk) f w)
  have h2 := hA.dt_apply (p := p) (q := q) hB w
  have h3 := hB.dt_apply (p := p) (q := q) hA w
  have h4 := congrArg (fun u => (coord p q u).t) (hPW w)
  simp only [dt, MulAut.mul_apply] at h1 h2 h3 h4 ⊢
  linarith

/-- **The power of the twist.**  If the product of the commutators of shifts along the standard
generators is the conjugation by `R ^ m`, then `m = 2 - 2g`. -/
theorem eq_two_sub_two_mul (hg : 1 ≤ g) {A B : Fin g → MulAut (Word g)}
    (hA : ∀ i, IsShift (A i) (FreeGroup.of (.inl i)))
    (hB : ∀ i, IsShift (B i) (FreeGroup.of (.inr i))) {m : ℤ}
    (hm : Fin.partialProd (fun i => A i * B i * (B i * A i)⁻¹) (Fin.last g) =
      MulAut.conj (surfaceRelator g ^ m)) :
    m = 2 - 2 * (g : ℤ) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  let p : Fin (n + 1) ⊕ Fin (n + 1) → ℤ := Pi.single (.inl (Fin.last n)) 1
  let q : Fin (n + 1) ⊕ Fin (n + 1) → ℤ := Pi.single (.inr (Fin.last n)) 1
  let w : Word (n + 1) := FreeGroup.of (.inl (Fin.last n))
  let d : Fin (n + 1) → ℤ := fun i => if i = Fin.last n then 0 else -4
  have hR : (coord p q (surfaceRelator (n + 1))).r = 1 := by
    rw [r_relator, Finset.sum_eq_single (Fin.last n) (fun j _ hj => by simp [p, hj]) (by simp)]
    simp [p, q]
  have hd : ∀ i, dt p q (A i * B i * (B i * A i)⁻¹) w = d i := fun i => by
    rw [((hA i).dt_commutatorAut (hB i) w).2.2, ((hA i).dr_of p q i).2, ((hB i).dr_of p q i).1,
      ((hB i).dr_of p q (Fin.last n)).1, hR]
    by_cases hi : i = Fin.last n
    · subst hi
      simp [w, d, p, q]
    · simp [w, d, p, q, hi]
  have key : ∀ k, Fin.partialProd (fun i => A i * B i * (B i * A i)⁻¹) k ∈ keepHom (n + 1) ∧
      ∀ v, dr p q (Fin.partialProd (fun i => A i * B i * (B i * A i)⁻¹) k) v = 0 ∧
        dt p q (Fin.partialProd (fun i => A i * B i * (B i * A i)⁻¹) k) w =
          (Fin.partialProd (fun i => Multiplicative.ofAdd (d i)) k).toAdd := by
    intro k
    induction k using Fin.induction with
    | zero => exact ⟨by simp, fun v => by simp [dr, dt]⟩
    | succ i ih =>
      rw [Fin.partialProd_succ, Fin.partialProd_succ]
      obtain ⟨hQ, hQ'⟩ := ih
      set Q := Fin.partialProd (fun i => A i * B i * (B i * A i)⁻¹) i.castSucc
      set P := A i * B i * (B i * A i)⁻¹
      have hP : P ∈ keepHom (n + 1) := ((hA i).dt_commutatorAut (p := p) (q := q) (hB i) w).1
      refine ⟨mul_mem hQ hP, fun v => ?_⟩
      let f : Word (n + 1) →* Multiplicative ℤ :=
        { toFun := fun u => Multiplicative.ofAdd (dt p q Q u)
          map_one' := by simp [dt]
          map_mul' := fun u u' => by simp [dt_mul Q hQ, (hQ' u).1, (hQ' u').1] }
      have h1 : dt p q Q (P w) = dt p q Q w := congrArg Multiplicative.toAdd (hP f w)
      have h2 := (hQ' w).2
      have h3 : dt p q P w = d i := hd i
      have h4 := (hQ' (P v)).1
      have h5 : dr p q P v = 0 := ((hA i).dt_commutatorAut (hB i) v).2.1
      simp only [dr, dt, MulAut.mul_apply, toAdd_mul, toAdd_ofAdd] at h1 h2 h3 h4 h5 ⊢
      constructor <;> linarith
  have hs : (Fin.partialProd (fun i => Multiplicative.ofAdd (d i)) (Fin.last (n + 1))).toAdd =
      ∑ i, d i := by
    rw [Fin.partialProd, Fin.val_last, List.take_of_length_le (by simp), List.prod_ofFn, toAdd_prod]
    rfl
  have h1 := ((key (Fin.last (n + 1))).2 w).2
  rw [hm, hs, Fin.sum_univ_castSucc] at h1
  simp only [d, Fin.castSucc_ne_last, if_true, if_false, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h1
  obtain ⟨k, hk⟩ := exists_multiple
    (Subgroup.zpow_mem _
      (Subgroup.subset_normalClosure (Set.mem_singleton (surfaceRelator (n + 1)))) m)
  obtain ⟨hx, hy, -⟩ := hk p q
  have hrm : ∀ l : ℤ, (coord p q (surfaceRelator (n + 1) ^ l)).r = l := fun l => by
    induction l using Int.induction_on with
    | zero => simp [Coord.one_eq]
    | succ l ih =>
      simp only [zpow_add_one, map_mul, Coord.mul_eq, ih, hR, y_relator]
      ring
    | pred l ih =>
      simp only [zpow_sub_one, map_mul, map_inv, Coord.mul_eq, Coord.inv_eq, ih, hR, x_relator,
        y_relator]
      ring
  rw [dt, MulAut.conj_apply, map_mul, map_mul, map_inv, coord_of] at h1
  simp only [Coord.mul_eq, Coord.inv_eq, hx, hy, hrm] at h1
  simp [p, q] at h1
  push_cast
  linarith

end StableMappingClass.PushCommutators
