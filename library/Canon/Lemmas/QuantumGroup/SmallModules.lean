/-
Small explicit modules over the quantum group `U_q(𝔤)`.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.RootSystem.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Small modules over `U_q(𝔤)`

Explicit representations of `QuantumGroup.Uq k q R`, built with the universal property
`Uq.lift`, and the modules that they define.  They serve as examples.

* `QuantumGroup.RepModule ρ`: the module defined by a representation
  `ρ : A →ₐ[k] Module.End k V`.
* `QuantumGroup.Uq.ofCharacter`: the algebra map `U_q(𝔤) → k` that kills the `E i` and `F i` and
  sends `K μ` to `χ μ`, for a character `χ` of `Λ` with `χ (root i) = χ (-root i)`;
  `Uq.trivialHom` (all `K μ ↦ 1`) and `Uq.signHom s` (`K μ ↦ (-1) ^ s μ`) are special cases.
* `QuantumGroup.Uq.scalarRep V f`: the action on a vector space `V` through the scalars `f a`.
* `QuantumGroup.CartanDatum.rankOne d`: the Cartan datum with one index, Cartan matrix `(2)` and
  symmetrizer `d`; its quantum group is quantum `𝔰𝔩₂` at the parameter `q ^ d`.
* `QuantumGroup.CartanDatum.mem_weylGroup_iff_of_unique`: the Weyl group of a Cartan datum with
  one index consists of the identity and `x ↦ -x`.
* `QuantumGroup.unitThree`: the root of unity `3` of the field with `7` elements.
-/

namespace QuantumGroup

section RepModule

variable {k A V : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]

/-- The `k`-module `V`, regarded as a module over the algebra `A` through a representation
`ρ : A →ₐ[k] Module.End k V`: the element `a` acts as the endomorphism `ρ a`. -/
def RepModule (_ρ : A →ₐ[k] Module.End k V) : Type _ := V

namespace RepModule

variable (ρ : A →ₐ[k] Module.End k V)

/-- The addition of `V`. -/
instance : AddCommGroup (RepModule ρ) :=
  inferInstanceAs (AddCommGroup V)

/-- The scalar multiplication of `V`. -/
instance : Module k (RepModule ρ) :=
  inferInstanceAs (Module k V)

/-- The action of `A` through `ρ`. -/
instance : Module A (RepModule ρ) :=
  Module.compHom V (ρ : A →+* Module.End k V)

/-- The identity map from `V` to the module `RepModule ρ`. -/
def of : V ≃ₗ[k] RepModule ρ :=
  LinearEquiv.refl k V

/-- An element `a` of `A` acts on `RepModule ρ` as `ρ a`. -/
theorem smul_def (a : A) (v : RepModule ρ) : a • v = ρ a v :=
  rfl

/-- An element `a` of `A` acts on `RepModule ρ` as `ρ a`. -/
@[simp]
theorem smul_of (a : A) (v : V) : a • of ρ v = of ρ (ρ a v) :=
  rfl

/-- The action of `A` is compatible with the scalar multiplication. -/
instance : IsScalarTower k A (RepModule ρ) where
  smul_assoc c a v := by
    rw [smul_def, smul_def, map_smul]
    rfl

end RepModule

end RepModule

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k]

namespace Uq

section Character

variable (q : kˣ) (R : LatticeDatum C Λ)

/-- The quantum Serre element vanishes when its second argument is `0`. -/
theorem qSerre_zero_right {A : Type*} [Ring A] [Algebra k A] (v : kˣ) (n : ℕ) (x : A) :
    qSerre k v n x 0 = 0 := by
  simp [qSerre]

/-- The algebra map `U_q(𝔤) → k` attached to a character `χ` of the lattice `Λ` that takes the
same value on `root i` and on `-root i`: it kills every `E i` and `F i` and sends `K μ` to
`χ μ`. -/
noncomputable def ofCharacter (χ : Λ → k) (h0 : χ 0 = 1) (hadd : ∀ μ ν, χ μ * χ ν = χ (μ + ν))
    (hroot : ∀ i, χ (R.root i) = χ (-R.root i)) : Uq k q R →ₐ[k] k :=
  Uq.lift (fun _ => 0) (fun _ => 0) χ h0 hadd (by simp) (by simp) (by simp [hroot]) (by simp)
    (fun _ _ _ => qSerre_zero_right _ _ _) (fun _ _ _ => qSerre_zero_right _ _ _)

variable (χ : Λ → k) (h0 : χ 0 = 1) (hadd : ∀ μ ν, χ μ * χ ν = χ (μ + ν))
  (hroot : ∀ i, χ (R.root i) = χ (-R.root i))

/-- The character map kills `E i`. -/
@[simp]
theorem ofCharacter_E (i : I) : ofCharacter q R χ h0 hadd hroot (E k q R i) = 0 := by
  simp [ofCharacter]

/-- The character map kills `F i`. -/
@[simp]
theorem ofCharacter_F (i : I) : ofCharacter q R χ h0 hadd hroot (F k q R i) = 0 := by
  simp [ofCharacter]

/-- The character map sends `K μ` to `χ μ`. -/
@[simp]
theorem ofCharacter_K (μ : Λ) : ofCharacter q R χ h0 hadd hroot (K k q R μ) = χ μ := by
  simp [ofCharacter]

/-- The trivial character of `U_q(𝔤)`: it kills every `E i` and `F i` and sends every `K μ` to
`1`. -/
noncomputable def trivialHom : Uq k q R →ₐ[k] k :=
  ofCharacter q R (fun _ => 1) rfl (by simp) (by simp)

/-- The trivial character kills `E i`. -/
@[simp]
theorem trivialHom_E (i : I) : trivialHom q R (E k q R i) = 0 := by
  simp [trivialHom]

/-- The trivial character kills `F i`. -/
@[simp]
theorem trivialHom_F (i : I) : trivialHom q R (F k q R i) = 0 := by
  simp [trivialHom]

/-- The trivial character sends `K μ` to `1`. -/
@[simp]
theorem trivialHom_K (μ : Λ) : trivialHom q R (K k q R μ) = 1 := by
  simp [trivialHom]

/-- The sign character of `U_q(𝔤)` attached to an additive map `s : Λ → ℤ`: it kills every `E i`
and `F i` and sends `K μ` to `(-1) ^ s μ`. -/
noncomputable def signHom (s : Λ →+ ℤ) : Uq k q R →ₐ[k] k :=
  ofCharacter q R (fun μ => (((-1 : kˣ) ^ s μ : kˣ) : k)) (by simp)
    (fun μ ν => by rw [← Units.val_mul, ← zpow_add, map_add])
    (fun i => by rw [map_neg, zpow_neg, ← inv_zpow, inv_neg_one])

/-- The sign character kills `E i`. -/
@[simp]
theorem signHom_E (s : Λ →+ ℤ) (i : I) : signHom q R s (E k q R i) = 0 := by
  simp [signHom]

/-- The sign character kills `F i`. -/
@[simp]
theorem signHom_F (s : Λ →+ ℤ) (i : I) : signHom q R s (F k q R i) = 0 := by
  simp [signHom]

/-- The sign character sends `K μ` to `(-1) ^ s μ`. -/
@[simp]
theorem signHom_K (s : Λ →+ ℤ) (μ : Λ) :
    signHom q R s (K k q R μ) = (((-1 : kˣ) ^ s μ : kˣ) : k) := by
  simp [signHom]

end Character

section ScalarRep

variable {A : Type*} [Ring A] [Algebra k A] (V : Type*) [AddCommGroup V] [Module k V]

/-- The representation of an algebra `A` on a vector space `V` through an algebra map
`f : A → k`: the element `a` acts as multiplication by the scalar `f a`. -/
noncomputable def scalarRep (f : A →ₐ[k] k) : A →ₐ[k] Module.End k V :=
  (Algebra.ofId k (Module.End k V)).comp f

/-- In the representation through `f`, the element `a` acts as the scalar `f a`. -/
@[simp]
theorem scalarRep_apply (f : A →ₐ[k] k) (a : A) (v : V) : scalarRep V f a v = f a • v := by
  simp [scalarRep, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

end ScalarRep

end Uq

/-- The Cartan datum with a single index, Cartan matrix `(2)` and symmetrizer `d`.  Its quantum
group is quantum `𝔰𝔩₂` at the parameter `q ^ d`. -/
def CartanDatum.rankOne (d : ℕ) (hd : 0 < d) : CartanDatum Unit where
  cartan := fun _ _ => 2
  d := fun _ => d
  cartan_diag := fun _ => rfl
  cartan_nonpos := fun i j h => absurd (Subsingleton.elim i j) h
  d_pos := fun _ => hd
  symm := fun _ _ => rfl


/-- The pairing of the root lattice datum of the rank one Cartan datum: `(α | μ) = 2 d μ`. -/
theorem LatticeDatum.rootLattice_rankOne_pairing (d : ℕ) (hd : 0 < d) (μ : Unit →₀ ℤ) :
    (RootDatum.rootLattice (CartanDatum.rankOne d hd)).pairing () μ = 2 * (d : ℤ) * μ () := by
  simp [RootDatum.rootLattice, CartanDatum.rankOne, Finsupp.liftAddHom_apply,
    Finsupp.sum_fintype]
  ring

namespace CartanDatum

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I)

/-- In rank one the simple reflection is `x ↦ -x`. -/
theorem simpleReflection_of_unique (i : I) (x : I → ℤ) : C.simpleReflection i x = -x := by
  funext j
  rw [Unique.eq_default i, Unique.eq_default j]
  simp only [simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
    C.cartan_diag, smul_eq_mul]
  ring

/-- In rank one the Weyl group consists of the identity and `x ↦ -x`. -/
theorem mem_weylGroup_iff_of_unique (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) :
    w ∈ C.weylGroup ↔ w = 1 ∨ w = LinearEquiv.neg ℤ := by
  have hmul : (LinearEquiv.neg ℤ : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) * LinearEquiv.neg ℤ = 1 := by
    ext x
    simp
  constructor
  · intro hw
    refine Subgroup.closure_induction (p := fun w _ => w = 1 ∨ w = LinearEquiv.neg ℤ)
      ?_ (Or.inl rfl) ?_ ?_ hw
    · rintro s ⟨i, hs⟩
      right
      ext x : 1
      rw [hs x, simpleReflection_of_unique]
      rfl
    · rintro a b _ _ (rfl | rfl) (rfl | rfl)
      · left; rw [mul_one]
      · right; rw [one_mul]
      · right; rw [mul_one]
      · left; exact hmul
    · rintro a _ (rfl | rfl)
      · left; rw [inv_one]
      · right; exact inv_eq_of_mul_eq_one_left hmul
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.subset_closure
        ⟨default, fun x => (C.simpleReflection_of_unique default x).symm⟩

/-- In rank one `x ↦ -x` is not the identity of the weight lattice. -/
theorem neg_ne_one_of_unique :
    (LinearEquiv.neg ℤ : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) ≠ 1 := by
  intro h
  have h1 := congrArg (fun w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) => w (fun _ => 1) default) h
  simp at h1

/-- In rank one a sum over the Weyl group has two terms, at the identity and at `x ↦ -x`. -/
theorem finsum_weylGroup_of_unique {M : Type*} [AddCommMonoid M] (f : C.weylGroup → M) :
    ∑ᶠ w, f w = f 1 +
      f ⟨LinearEquiv.neg ℤ, (C.mem_weylGroup_iff_of_unique _).mpr (Or.inr rfl)⟩ := by
  classical
  have hne : (1 : C.weylGroup) ≠
      ⟨LinearEquiv.neg ℤ, (C.mem_weylGroup_iff_of_unique _).mpr (Or.inr rfl)⟩ :=
    fun h => neg_ne_one_of_unique (congrArg Subtype.val h).symm
  rw [finsum_eq_sum_of_support_subset (s := {1,
    ⟨LinearEquiv.neg ℤ, (C.mem_weylGroup_iff_of_unique _).mpr (Or.inr rfl)⟩}),
    Finset.sum_pair hne]
  intro w _
  rcases (C.mem_weylGroup_iff_of_unique _).mp w.2 with h | h
  · simp [← Subtype.coe_inj, h]
  · simp [← Subtype.coe_inj, h]

/-- In rank one `x ↦ -x` has determinant `-1` on the weight lattice. -/
theorem det_neg_of_unique :
    LinearEquiv.det (LinearEquiv.neg ℤ : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) = -1 := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  have h : ((LinearEquiv.neg ℤ : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : (I → ℤ) →ₗ[ℤ] (I → ℤ)) =
      (-1 : ℤ) • LinearMap.id := by
    ext x
    simp
  rw [h, LinearMap.det_smul, LinearMap.det_id, Module.finrank_pi]
  simp

end RankOne

end CartanDatum

section FiniteField

/-- The number `7` is prime, so that `ZMod 7` is a field. -/
theorem fact_prime_seven : Fact (Nat.Prime 7) :=
  ⟨by norm_num⟩

attribute [local instance] fact_prime_seven

/-- The unit `3` of the field with `7` elements.  It has order `6`: it is a root of unity with
`3 ^ 3 = -1`, while its square has order `3`. -/
def unitThree : (ZMod 7)ˣ :=
  Units.mk0 3 (by decide)

/-- In the field with `7` elements, `3 ^ 3 = -1`. -/
theorem unitThree_zpow_three : unitThree ^ (3 : ℤ) = -1 := by
  decide

/-- In the field with `7` elements, no power of `3 ^ 2` is `-1`. -/
theorem unitThree_sq_zpow_ne (m : ℤ) : (unitThree ^ (2 : ℤ)) ^ m ≠ -1 := by
  have hu : ∀ u : (ZMod 7)ˣ, u ^ 3 = 1 → u ≠ -1 := by decide
  apply hu
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  have : (unitThree ^ (2 : ℤ)) ^ ((3 : ℕ) : ℤ) = 1 := by decide
  rw [this, one_zpow]

end FiniteField

end QuantumGroup
