/-
Graded vector spaces in the matrix model: braidings given by signs, and super vector spaces,
the toric code and the three fermion category as pointed braided categories.
-/
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.SelfBraiding
import Canon.Lemmas.TensorCat.VecG.Adjoint
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Mathlib.Data.ZMod.Basic

/-!
# Abelian 3-cocycles from bicharacters and from forms with values in `ℤ/2`

A bicharacter `c` of an abelian group gives the abelian 3-cocycle `(1, c)`
(`groupCohomology.mulAbelianCocycles₃.ofBicharacter`). For a biadditive
form `B` on an additive abelian group `A` with values in `ℤ/2`, the signs `(-1)^(B a b)` form
a bicharacter of `Multiplicative A` with values in the units of any commutative ring; over
the complex numbers the resulting abelian 3-cocycle has values of absolute value one.

* `TensorCat.VecG.zsign k x`: the sign `(-1)^x` of `x : ZMod 2`, a unit of `k`.
* `TensorCat.VecG.signCocycle k B hl hr`: the abelian 3-cocycle `(1, (-1)^B)` on
  `Multiplicative A`.
-/

universe u v

namespace groupCohomology

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- The first component of the abelian 3-cocycle of a bicharacter is trivial. -/
theorem mulAbelianCocycles₃.ofBicharacter_assoc (c : G → G → A) (hl hr) (a b x : G) :
    (mulAbelianCocycles₃.ofBicharacter c hl hr).1.1 a b x = 1 := rfl

/-- The second component of the abelian 3-cocycle of a bicharacter is the bicharacter. -/
theorem mulAbelianCocycles₃.ofBicharacter_braid (c : G → G → A) (hl hr) (a b : G) :
    (mulAbelianCocycles₃.ofBicharacter c hl hr).1.2 a b = c a b := rfl

end groupCohomology

namespace TensorCat

namespace VecG

open groupCohomology

section Sign

variable (k : Type u) [CommRing k]

/-- The sign `(-1)^x` of an element `x` of `ℤ/2`, as a unit of `k`. -/
def zsign (x : ZMod 2) : kˣ := if x = 0 then 1 else -1

/-- The sign of `0` is `1`. -/
theorem zsign_zero : zsign k 0 = 1 := if_pos rfl

/-- The sign of `1` is `-1`. -/
theorem zsign_one : zsign k 1 = -1 := if_neg (by decide)

/-- The sign is multiplicative. -/
theorem zsign_add (x y : ZMod 2) : zsign k (x + y) = zsign k x * zsign k y := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
    simp [zsign_zero, zsign_one, show (1 : ZMod 2) + 1 = 0 from by decide]

/-- When `2 ≠ 0` in `k`, the sign of `x` is `1` only for `x = 0`. -/
theorem zsign_eq_one_iff (h2 : (2 : k) ≠ 0) {x : ZMod 2} : zsign k x = 1 ↔ x = 0 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h x with rfl | rfl
  · simp [zsign_zero]
  · simp only [zsign_one, one_ne_zero, iff_false]
    intro h1
    have h3 : (-1 : k) = 1 := by simpa using congrArg Units.val h1
    apply h2
    linear_combination -h3

variable {A : Type v} [AddCommGroup A]

/-- The abelian 3-cocycle on `Multiplicative A` of a biadditive form `B` with values in
`ℤ/2`: trivial first component and second component `(-1)^(B a b)`. -/
def signCocycle (B : A → A → ZMod 2) (hl : ∀ a b x, B (a + b) x = B a x + B b x)
    (hr : ∀ x a b, B x (a + b) = B x a + B x b) : mulAbelianCocycles₃ (Multiplicative A) kˣ :=
  mulAbelianCocycles₃.ofBicharacter (fun a b => zsign k (B a.toAdd b.toAdd))
    (fun a b x => by rw [toAdd_mul, hl, zsign_add])
    (fun x a b => by rw [toAdd_mul, hr, zsign_add])

variable {k}

/-- The first component of the abelian 3-cocycle of a sign form is trivial. -/
theorem signCocycle_assoc (B : A → A → ZMod 2) (hl hr) (a b c : Multiplicative A) :
    (signCocycle k B hl hr).1.1 a b c = 1 := rfl

/-- The second component of the abelian 3-cocycle of a sign form `B` is `(-1)^B`. -/
theorem signCocycle_braid (B : A → A → ZMod 2) (hl hr) (a b : Multiplicative A) :
    (signCocycle k B hl hr).1.2 a b = zsign k (B a.toAdd b.toAdd) := rfl

/-- The double braiding scalars of the abelian 3-cocycle of a sign form `B` are the signs of
the symmetrized form. -/
theorem signCocycle_pairing (B : A → A → ZMod 2) (hl hr) (a b : Multiplicative A) :
    (signCocycle k B hl hr).1.2 a b * (signCocycle k B hl hr).1.2 b a =
      zsign k (B a.toAdd b.toAdd + B b.toAdd a.toAdd) := by
  rw [zsign_add]
  rfl

end Sign

/-- The signs are complex numbers of absolute value one. -/
theorem norm_zsign (x : ZMod 2) : ‖(zsign ℂ x : ℂ)‖ = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h x with rfl | rfl <;> simp [zsign_zero, zsign_one]

/-- The abelian 3-cocycle of a sign form has complex values of absolute value one. -/
instance isUnitaryAbelianCocycle_signCocycle {A : Type v} [AddCommGroup A]
    (B : A → A → ZMod 2) (hl hr) : IsUnitaryAbelianCocycle (signCocycle ℂ B hl hr) where
  norm_assoc_eq_one _ _ _ := by
    rw [signCocycle_assoc, Units.val_one, norm_one]
  norm_braid_eq_one _ _ := norm_zsign _

end VecG

end TensorCat

/-!
## Pointed models of super vector spaces, the toric code and the three fermion category

Three braided categories of graded vector spaces with trivial associator and braiding given
by signs:

* `TensorCat.VecG.sVecCocycle k` on `ℤ/2`, braiding `(-1)^(a b)`: super vector spaces. Every
  object is transparent.
* `TensorCat.VecG.toricCocycle k` on `ℤ/2 × ℤ/2`, braiding `(-1)^(a b')`: the toric code.
  The lines `(1, 0)` and `(0, 1)` are bosons and `(1, 1)` is a fermion.
* `TensorCat.VecG.threeFermionCocycle k` on `ℤ/2 × ℤ/2`, braiding
  `(-1)^(a a' + b b' + a b')`: the three fermion category. The three non-trivial lines are
  fermions.

The last two have non-degenerate double braiding, and the same double braiding. Super
vector spaces embed in both along the diagonal (`TensorCat.VecG.sVecToToric`,
`TensorCat.VecG.sVecToThreeFermion`); in both cases the centralizer of the image is the
image. The toric code has a boson, a non-zero object with trivial self-braiding that is not
isomorphic to the unit object (`TensorCat.VecG.exists_boson_toric`), and the three fermion
category has none (`TensorCat.VecG.not_exists_boson_threeFermion`), so there is no braided
equivalence from the first to the second
(`TensorCat.VecG.not_braided_equivalence_toric_threeFermion`).

A fourth model, `TensorCat.VecG.sVecToricCocycle k` on `ℤ/2 × ℤ/2 × ℤ/2` with braiding
`(-1)^(a a' + b c')`, is the product of super vector spaces and the toric code. Its
transparent objects are those of the first factor
(`TensorCat.VecG.essImage_sVecToSVecToric`), and the line `(0, 1, 0)` is not transparent
(`TensorCat.VecG.not_mugerCenter_sVecToric_single`).

The rotation `(a, b) ↦ (b, a + b)` of `ℤ/2 × ℤ/2` preserves the braiding of the three fermion
category (`TensorCat.VecG.threeFermionRotation`); it moves the diagonal to the first factor.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

section Data

variable (k : Type u) [CommRing k]

/-- The abelian 3-cocycle of the model of super vector spaces: `ℤ/2` with trivial associator
and braiding `(-1)^(a b)`. -/
def sVecCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ :=
  signCocycle k (fun a b => a * b) (fun a b x => add_mul a b x) (fun x a b => mul_add x a b)

/-- The abelian 3-cocycle of the toric code: `ℤ/2 × ℤ/2` with trivial associator and
braiding `(-1)^(a b')` on the pair `(a, b)`, `(a', b')`. -/
def toricCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) kˣ :=
  signCocycle k (fun p q => p.1 * q.2) (fun a b x => add_mul a.1 b.1 x.2)
    (fun x a b => mul_add x.1 a.2 b.2)

/-- The abelian 3-cocycle of the three fermion category: `ℤ/2 × ℤ/2` with trivial associator
and braiding `(-1)^(a a' + b b' + a b')` on the pair `(a, b)`, `(a', b')`. -/
def threeFermionCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) kˣ :=
  signCocycle k (fun p q => p.1 * q.1 + p.2 * q.2 + p.1 * q.2)
    (fun a b x => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun x a b => by simp only [Prod.fst_add, Prod.snd_add]; ring)

/-- The diagonal embedding of the model of super vector spaces into the toric code. -/
def sVecToToric : AbelianCocycleHom (sVecCocycle k) (toricCocycle k) where
  toMonoidHom := AddMonoidHom.toMultiplicative
    ((AddMonoidHom.id (ZMod 2)).prod (AddMonoidHom.id (ZMod 2)))
  map_cocycle _ _ _ := rfl
  map_braid _ _ := rfl

/-- The diagonal embedding of the model of super vector spaces into the three fermion
category: on the diagonal the braiding is `(-1)^(a b + a b + a b) = (-1)^(a b)`. -/
def sVecToThreeFermion : AbelianCocycleHom (sVecCocycle k) (threeFermionCocycle k) where
  toMonoidHom := AddMonoidHom.toMultiplicative
    ((AddMonoidHom.id (ZMod 2)).prod (AddMonoidHom.id (ZMod 2)))
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    change zsign k (a.toAdd * b.toAdd + a.toAdd * b.toAdd + a.toAdd * b.toAdd) =
      zsign k (a.toAdd * b.toAdd)
    rw [CharTwo.add_self_eq_zero, zero_add]

variable {k}

/-- The braiding scalars of the model of super vector spaces. -/
theorem sVecCocycle_braid (a b : Multiplicative (ZMod 2)) :
    (sVecCocycle k).1.2 a b = zsign k (a.toAdd * b.toAdd) := rfl

/-- The braiding scalars of the toric code. -/
theorem toricCocycle_braid (p q : Multiplicative (ZMod 2 × ZMod 2)) :
    (toricCocycle k).1.2 p q = zsign k (p.toAdd.1 * q.toAdd.2) := rfl

/-- The braiding scalars of the toric code, by cases: `-1` when the first coordinate of the
first element and the second coordinate of the second are both `1`. -/
theorem toricCocycle_braid_eq_ite (p q : Multiplicative (ZMod 2 × ZMod 2)) :
    (toricCocycle k).1.2 p q = if p.toAdd.1 = 1 ∧ q.toAdd.2 = 1 then -1 else 1 := by
  rw [toricCocycle_braid]
  have h : ∀ x y : ZMod 2, x * y = 0 ↔ ¬ (x = 1 ∧ y = 1) := by decide
  by_cases h1 : p.toAdd.1 = 1 ∧ q.toAdd.2 = 1
  · rw [if_pos h1, h1.1, h1.2, mul_one, zsign_one]
  · rw [if_neg h1, (h _ _).2 h1, zsign_zero]

/-- The braiding scalars of the three fermion category. -/
theorem threeFermionCocycle_braid (p q : Multiplicative (ZMod 2 × ZMod 2)) :
    (threeFermionCocycle k).1.2 p q =
      zsign k (p.toAdd.1 * q.toAdd.1 + p.toAdd.2 * q.toAdd.2 + p.toAdd.1 * q.toAdd.2) := rfl

/-- The double braiding of the model of super vector spaces is trivial. -/
theorem sVecCocycle_pairing (a b : Multiplicative (ZMod 2)) :
    (sVecCocycle k).1.2 a b * (sVecCocycle k).1.2 b a = 1 := by
  rw [sVecCocycle, signCocycle_pairing, mul_comm b.toAdd, CharTwo.add_self_eq_zero, zsign_zero]

/-- The double braiding scalars of the toric code. -/
theorem toricCocycle_pairing (p q : Multiplicative (ZMod 2 × ZMod 2)) :
    (toricCocycle k).1.2 p q * (toricCocycle k).1.2 q p =
      zsign k (p.toAdd.1 * q.toAdd.2 + q.toAdd.1 * p.toAdd.2) := by
  rw [toricCocycle, signCocycle_pairing]

/-- The double braiding scalars of the three fermion category are those of the toric
code. -/
theorem threeFermionCocycle_pairing (p q : Multiplicative (ZMod 2 × ZMod 2)) :
    (threeFermionCocycle k).1.2 p q * (threeFermionCocycle k).1.2 q p =
      zsign k (p.toAdd.1 * q.toAdd.2 + q.toAdd.1 * p.toAdd.2) := by
  rw [threeFermionCocycle, signCocycle_pairing]
  congr 1
  have h1 := CharTwo.add_self_eq_zero (p.toAdd.1 * q.toAdd.1)
  have h2 := CharTwo.add_self_eq_zero (p.toAdd.2 * q.toAdd.2)
  linear_combination h1 + h2

/-- The double braiding of the toric code is non-degenerate when `2 ≠ 0`. -/
theorem toricCocycle_nondegenerate (h2 : (2 : k) ≠ 0) (g : Multiplicative (ZMod 2 × ZMod 2))
    (hg : ∀ h, (toricCocycle k).1.2 g h * (toricCocycle k).1.2 h g = 1) : g = 1 := by
  have h1 := hg (Multiplicative.ofAdd (0, 1))
  have h3 := hg (Multiplicative.ofAdd (1, 0))
  rw [toricCocycle_pairing, zsign_eq_one_iff k h2] at h1 h3
  simp only [toAdd_ofAdd, mul_one, zero_mul, add_zero, mul_zero, one_mul, zero_add] at h1 h3
  exact Multiplicative.toAdd.injective (Prod.ext h1 h3)

/-- The double braiding of the three fermion category is non-degenerate when `2 ≠ 0`. -/
theorem threeFermionCocycle_nondegenerate (h2 : (2 : k) ≠ 0)
    (g : Multiplicative (ZMod 2 × ZMod 2))
    (hg : ∀ h, (threeFermionCocycle k).1.2 g h * (threeFermionCocycle k).1.2 h g = 1) :
    g = 1 := by
  have h1 := hg (Multiplicative.ofAdd (0, 1))
  have h3 := hg (Multiplicative.ofAdd (1, 0))
  rw [threeFermionCocycle_pairing, zsign_eq_one_iff k h2] at h1 h3
  simp only [toAdd_ofAdd, mul_one, zero_mul, add_zero, mul_zero, one_mul, zero_add] at h1 h3
  exact Multiplicative.toAdd.injective (Prod.ext h1 h3)

/-- The self-braiding scalars of the toric code: `-1` on `(1, 1)` and `1` on the other
three elements. -/
theorem toricCocycle_braid_self (p : Multiplicative (ZMod 2 × ZMod 2)) :
    (toricCocycle k).1.2 p p = if p.toAdd = (1, 1) then -1 else 1 := by
  rw [toricCocycle_braid]
  have h : ∀ x : ZMod 2 × ZMod 2, x.1 * x.2 = if x = (1, 1) then 1 else 0 := by decide
  rw [h]
  by_cases h1 : p.toAdd = (1, 1)
  · rw [if_pos h1, if_pos h1, zsign_one]
  · rw [if_neg h1, if_neg h1, zsign_zero]

/-- The self-braiding scalars of the three fermion category: `-1` on the three non-trivial
elements. -/
theorem threeFermionCocycle_braid_self (p : Multiplicative (ZMod 2 × ZMod 2)) :
    (threeFermionCocycle k).1.2 p p = if p = 1 then 1 else -1 := by
  rw [threeFermionCocycle_braid]
  have h : ∀ x : ZMod 2 × ZMod 2,
      x.1 * x.1 + x.2 * x.2 + x.1 * x.2 = if x = 0 then 0 else 1 := by decide
  rw [h]
  by_cases h1 : p = 1
  · have h3 : p.toAdd = 0 := by rw [h1]; rfl
    rw [if_pos h1, if_pos h3, zsign_zero]
  · have h3 : p.toAdd ≠ 0 := fun h3 => h1 (Multiplicative.toAdd.injective h3)
    rw [if_neg h1, if_neg h3, zsign_one]

end Data

section Unitary

/-- The abelian 3-cocycle of super vector spaces has values of absolute value one. -/
instance isUnitaryAbelianCocycle_sVecCocycle : IsUnitaryAbelianCocycle (sVecCocycle ℂ) :=
  isUnitaryAbelianCocycle_signCocycle _ _ _

/-- The abelian 3-cocycle of the toric code has values of absolute value one. -/
instance isUnitaryAbelianCocycle_toricCocycle : IsUnitaryAbelianCocycle (toricCocycle ℂ) :=
  isUnitaryAbelianCocycle_signCocycle _ _ _

/-- The abelian 3-cocycle of the three fermion category has values of absolute value
one. -/
instance isUnitaryAbelianCocycle_threeFermionCocycle :
    IsUnitaryAbelianCocycle (threeFermionCocycle ℂ) :=
  isUnitaryAbelianCocycle_signCocycle _ _ _

end Unitary

section Transparent

variable (k : Type u) [CommRing k]

/-- Every object of the model of super vector spaces is transparent. -/
theorem mugerCenter_sVec :
    mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k))) = ⊤ := by
  ext X
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  exact (mugerCenter_iff X).2 fun _ _ => sVecCocycle_pairing _ _

/-- The model of super vector spaces does not have trivial Müger centre: the odd line is
transparent. -/
theorem not_hasTrivialMugerCenter_sVec [Nontrivial k] :
    ¬ HasTrivialMugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k))) := by
  rw [hasTrivialMugerCenter_iff]
  intro h
  have h1 := h (Multiplicative.ofAdd 1) (fun _ => sVecCocycle_pairing _ _)
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

end Transparent

section Embeddings

variable (k : Type u) [CommRing k]

/-- The diagonal embedding of super vector spaces into the toric code is full. -/
theorem pushforward_sVecToToric_full : (pushforward (sVecToToric k).toCocycleHom).Full :=
  pushforward_full _ (fun a b h => by
    have h' := congrArg (fun p : Multiplicative (ZMod 2 × ZMod 2) => p.toAdd.1) h
    exact Multiplicative.toAdd.injective h')

/-- The diagonal embedding of super vector spaces into the three fermion category is
full. -/
theorem pushforward_sVecToThreeFermion_full :
    (pushforward (sVecToThreeFermion k).toCocycleHom).Full :=
  pushforward_full _ (fun a b h => by
    have h' := congrArg (fun p : Multiplicative (ZMod 2 × ZMod 2) => p.toAdd.1) h
    exact Multiplicative.toAdd.injective h')

variable [Nontrivial k]

/-- In the toric code the centralizer of the image of super vector spaces is that image,
when `2 ≠ 0`. -/
theorem centralizer_map_mugerCenter_sVecToToric (h2 : (2 : k) ≠ 0) :
    centralizer ((mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)))).map
        (pushforward (sVecToToric k).toCocycleHom)) =
      (pushforward (sVecToToric k).toCocycleHom).essImage := by
  refine centralizer_map_mugerCenter_eq _ (fun g => ⟨fun hg => ?_, ?_⟩)
  · have h1 := hg (Multiplicative.ofAdd 1) (fun _ => sVecCocycle_pairing _ _)
    rw [toricCocycle_pairing, zsign_eq_one_iff k h2] at h1
    have h3 : g.toAdd.1 * 1 + 1 * g.toAdd.2 = 0 := h1
    rw [mul_one, one_mul, CharTwo.add_eq_zero] at h3
    exact ⟨Multiplicative.ofAdd g.toAdd.1, Multiplicative.toAdd.injective (Prod.ext rfl h3)⟩
  · rintro ⟨a, rfl⟩ h -
    rw [toricCocycle_pairing]
    change zsign k (a.toAdd * h.toAdd + h.toAdd * a.toAdd) = 1
    rw [mul_comm h.toAdd, CharTwo.add_self_eq_zero, zsign_zero]

/-- In the three fermion category the centralizer of the image of super vector spaces is
that image, when `2 ≠ 0`. -/
theorem centralizer_map_mugerCenter_sVecToThreeFermion (h2 : (2 : k) ≠ 0) :
    centralizer ((mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)))).map
        (pushforward (sVecToThreeFermion k).toCocycleHom)) =
      (pushforward (sVecToThreeFermion k).toCocycleHom).essImage := by
  refine centralizer_map_mugerCenter_eq _ (fun g => ⟨fun hg => ?_, ?_⟩)
  · have h1 := hg (Multiplicative.ofAdd 1) (fun _ => sVecCocycle_pairing _ _)
    rw [threeFermionCocycle_pairing, zsign_eq_one_iff k h2] at h1
    have h3 : g.toAdd.1 * 1 + 1 * g.toAdd.2 = 0 := h1
    rw [mul_one, one_mul, CharTwo.add_eq_zero] at h3
    exact ⟨Multiplicative.ofAdd g.toAdd.1, Multiplicative.toAdd.injective (Prod.ext rfl h3)⟩
  · rintro ⟨a, rfl⟩ h -
    rw [threeFermionCocycle_pairing]
    change zsign k (a.toAdd * h.toAdd + h.toAdd * a.toAdd) = 1
    rw [mul_comm h.toAdd, CharTwo.add_self_eq_zero, zsign_zero]

end Embeddings

section NonEquivalence

variable (k : Type u) [Field k]

/-- The toric code has a boson: the line `(1, 0)` is a non-zero object with trivial
self-braiding that is not isomorphic to the unit object. -/
theorem exists_boson_toric :
    ∃ X : VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k)),
      (β_ X X).hom = 𝟙 (X ⊗ X) ∧ ¬ Nonempty (X ≅ 𝟙_ _) ∧ 𝟙 X ≠ 0 := by
  refine ⟨single k _ (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)), ?_, ?_,
    id_single_ne_zero _⟩
  · rw [braiding_hom_eq, id_eq_mono]
    refine mono_congr (fun _ => rfl) (fun _ => ?_)
    change ((zsign k (1 * 0) : kˣ) : k) = 1
    rw [mul_zero, zsign_zero, Units.val_one]
  · intro h
    have h1 : Nonempty (single k (mulAbelianCocycles₃.toCocycle (toricCocycle k))
        (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) ≅ single k _ 1) := h
    exact absurd (congrArg Multiplicative.toAdd (single_iso_iff.1 h1)) (by decide)

/-- When `2 ≠ 0`, the three fermion category has no boson: an object with trivial
self-braiding has at most one basis vector, of degree `1`, so it is zero or isomorphic to
the unit object. -/
theorem not_exists_boson_threeFermion (h2 : (2 : k) ≠ 0) :
    ¬ ∃ X : VecG k (mulAbelianCocycles₃.toCocycle (threeFermionCocycle k)),
      (β_ X X).hom = 𝟙 (X ⊗ X) ∧ ¬ Nonempty (X ≅ 𝟙_ _) ∧ 𝟙 X ≠ 0 := by
  rintro ⟨X, hX, hunit, hne⟩
  have hsub := subsingleton_of_braiding_self_eq_id X hX
  have hdeg : ∀ i : X.ι, X.deg i = 1 := by
    intro i
    have h1 := braid_self_eq_one_of_braiding_self_eq_id X hX i
    rw [threeFermionCocycle_braid_self] at h1
    by_contra h3
    rw [if_neg h3] at h1
    have h4 : (-1 : k) = 1 := by simpa using congrArg Units.val h1
    apply h2
    linear_combination -h4
  by_cases hemp : Nonempty X.ι
  · obtain ⟨i⟩ := hemp
    have hu : Unique X.ι := uniqueOfSubsingleton i
    exact hunit ⟨monoIso (Equiv.equivPUnit X.ι) (fun j => (hdeg j).symm) (fun _ => 1)⟩
  · apply hne
    apply hom_ext
    intro i j
    exact absurd ⟨i⟩ hemp

/-- When `2 ≠ 0`, there is no braided equivalence from the toric code to the three fermion
category: it would carry a boson of the first to a boson of the second. -/
theorem not_braided_equivalence_toric_threeFermion (h2 : (2 : k) ≠ 0)
    (F : VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k)) ⥤
      VecG k (mulAbelianCocycles₃.toCocycle (threeFermionCocycle k)))
    [F.Braided] [F.IsEquivalence] : False := by
  obtain ⟨X, hX, hunit, hne⟩ := exists_boson_toric k
  refine not_exists_boson_threeFermion k h2
    ⟨F.obj X, braiding_self_eq_id_of_braided F X hX, ?_, ?_⟩
  · rintro ⟨e⟩
    exact hunit ⟨F.preimageIso (e ≪≫ Functor.Monoidal.εIso F)⟩
  · intro h0
    rw [← F.map_id] at h0
    exact hne (F.map_injective (h0.trans (F.map_zero _ _).symm))

end NonEquivalence

section SVecToric

variable (k : Type*) [CommRing k]

/-- The abelian 3-cocycle of the product of super vector spaces and the toric code:
`ℤ/2 × ℤ/2 × ℤ/2` with trivial associator and braiding `(-1)^(a a' + b c')` on the pair
`(a, b, c)`, `(a', b', c')`. -/
def sVecToricCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) kˣ :=
  signCocycle k (fun p q => p.1 * q.1 + p.2.1 * q.2.2)
    (fun a b x => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun x a b => by simp only [Prod.fst_add, Prod.snd_add]; ring)

/-- The embedding of the model of super vector spaces into its product with the toric code,
along the first factor. -/
def sVecToSVecToric : AbelianCocycleHom (sVecCocycle k) (sVecToricCocycle k) where
  toMonoidHom := AddMonoidHom.toMultiplicative (AddMonoidHom.inl (ZMod 2) (ZMod 2 × ZMod 2))
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    change zsign k (a.toAdd * b.toAdd + 0 * 0) = zsign k (a.toAdd * b.toAdd)
    rw [mul_zero, add_zero]

variable {k}

/-- The braiding scalars of the product of super vector spaces and the toric code. -/
theorem sVecToricCocycle_braid (p q : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) :
    (sVecToricCocycle k).1.2 p q =
      zsign k (p.toAdd.1 * q.toAdd.1 + p.toAdd.2.1 * q.toAdd.2.2) := rfl

/-- The double braiding scalars of the product of super vector spaces and the toric code:
those of the toric code on the last two coordinates. -/
theorem sVecToricCocycle_pairing (p q : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) :
    (sVecToricCocycle k).1.2 p q * (sVecToricCocycle k).1.2 q p =
      zsign k (p.toAdd.2.1 * q.toAdd.2.2 + q.toAdd.2.1 * p.toAdd.2.2) := by
  rw [sVecToricCocycle, signCocycle_pairing]
  congr 1
  have h1 := CharTwo.add_self_eq_zero (p.toAdd.1 * q.toAdd.1)
  linear_combination h1

variable (k)

/-- The embedding of super vector spaces into its product with the toric code is full. -/
theorem pushforward_sVecToSVecToric_full :
    (pushforward (sVecToSVecToric k).toCocycleHom).Full :=
  pushforward_full _ (fun a b h => by
    have h' := congrArg (fun p : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) => p.toAdd.1) h
    exact Multiplicative.toAdd.injective h')

/-- When `2 ≠ 0`, the transparent objects of the product of super vector spaces and the toric
code are the objects of the image of super vector spaces: those whose basis vectors have
degrees of the form `(a, 0, 0)`. -/
theorem essImage_sVecToSVecToric (h2 : (2 : k) ≠ 0) :
    (pushforward (sVecToSVecToric k).toCocycleHom).essImage =
      mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k))) := by
  have : Nontrivial k := ⟨⟨2, 0, h2⟩⟩
  ext X
  rw [essImage_pushforward_iff, mugerCenter_iff]
  refine forall_congr' fun i => ⟨?_, fun hg => ?_⟩
  · rintro ⟨a, ha⟩ g
    rw [← ha, sVecToricCocycle_pairing]
    change zsign k (0 * g.toAdd.2.2 + g.toAdd.2.1 * 0) = 1
    rw [zero_mul, mul_zero, add_zero, zsign_zero]
  · have h1 := hg (Multiplicative.ofAdd (0, 0, 1))
    have h3 := hg (Multiplicative.ofAdd (0, 1, 0))
    rw [sVecToricCocycle_pairing, zsign_eq_one_iff k h2] at h1 h3
    simp only [toAdd_ofAdd, mul_one, zero_mul, add_zero, mul_zero, one_mul, zero_add] at h1 h3
    exact ⟨Multiplicative.ofAdd (X.deg i).toAdd.1,
      Multiplicative.toAdd.injective (Prod.ext rfl (Prod.ext h1.symm h3.symm))⟩

/-- When `2 ≠ 0`, the line `(0, 1, 0)` of the product of super vector spaces and the toric
code is not transparent: its double braiding with the line `(0, 0, 1)` is `-1`. -/
theorem not_mugerCenter_sVecToric_single (h2 : (2 : k) ≠ 0) :
    ¬ mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k)))
      (single k _ (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2))) := by
  intro h
  have h1 := (mugerCenter_iff _).1 h PUnit.unit (Multiplicative.ofAdd (0, 0, 1))
  rw [sVecToricCocycle_pairing, zsign_eq_one_iff k h2] at h1
  have h3 : (1 : ZMod 2) * 1 + 0 * 0 = 0 := h1
  exact absurd h3 (by decide)

/-- The abelian 3-cocycle of the product of super vector spaces and the toric code has values
of absolute value one. -/
instance isUnitaryAbelianCocycle_sVecToricCocycle :
    IsUnitaryAbelianCocycle (sVecToricCocycle ℂ) :=
  isUnitaryAbelianCocycle_signCocycle _ _ _

end SVecToric

section Rotation

variable (k : Type*) [CommRing k]

/-- The rotation `(a, b) ↦ (b, a + b)` of `ℤ/2 × ℤ/2`, which permutes the three non-trivial
elements cyclically, preserves the braiding of the three fermion category. -/
def threeFermionRotation :
    AbelianCocycleHom (threeFermionCocycle k) (threeFermionCocycle k) where
  toMonoidHom := AddMonoidHom.toMultiplicative
    ((AddMonoidHom.snd (ZMod 2) (ZMod 2)).prod
      (AddMonoidHom.fst (ZMod 2) (ZMod 2) + AddMonoidHom.snd (ZMod 2) (ZMod 2)))
  map_cocycle _ _ _ := rfl
  map_braid p q := by
    change zsign k (p.toAdd.2 * q.toAdd.2 + (p.toAdd.1 + p.toAdd.2) * (q.toAdd.1 + q.toAdd.2) +
      p.toAdd.2 * (q.toAdd.1 + q.toAdd.2)) =
      zsign k (p.toAdd.1 * q.toAdd.1 + p.toAdd.2 * q.toAdd.2 + p.toAdd.1 * q.toAdd.2)
    congr 1
    have h1 := CharTwo.add_self_eq_zero (p.toAdd.2 * q.toAdd.1)
    have h2 := CharTwo.add_self_eq_zero (p.toAdd.2 * q.toAdd.2)
    linear_combination h1 + h2

/-- The rotation of the three fermion category sends `(a, b)` to `(b, a + b)`. -/
theorem threeFermionRotation_apply (p : Multiplicative (ZMod 2 × ZMod 2)) :
    (threeFermionRotation k).toMonoidHom p =
      Multiplicative.ofAdd (p.toAdd.2, p.toAdd.1 + p.toAdd.2) :=
  rfl

/-- The rotation of the three fermion category is a bijection. -/
theorem threeFermionRotation_bijective :
    Function.Bijective (threeFermionRotation k).toMonoidHom := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p q h => ?_, rfl⟩
  have h' := congrArg Multiplicative.toAdd h
  rw [threeFermionRotation_apply, threeFermionRotation_apply] at h'
  simp only [toAdd_ofAdd, Prod.mk.injEq] at h'
  apply Multiplicative.toAdd.injective
  refine Prod.ext ?_ h'.1
  have h2 := h'.2
  rw [h'.1] at h2
  exact add_right_cancel h2

end Rotation

end VecG

end TensorCat
