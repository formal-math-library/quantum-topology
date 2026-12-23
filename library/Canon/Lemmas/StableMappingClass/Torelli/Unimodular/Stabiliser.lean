/-
The stabiliser of a vector among the isometries of an alternating form.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Stabilisers of vectors

Let `ω(a, b) = 1`.  The isometries that fix `a` are the products of a Heisenberg map
`b ↦ b + k a + r`, `r` orthogonal to `a` and `b`, and an isometry that fixes `a` and `b`;
the latter are the isometries of the orthogonal complement of `a` and `b`.

## Main results

* `StableMappingClass.Unimodular.exists_heis_factor`: the factorisation.
* `StableMappingClass.Unimodular.pairStabiliserEquiv`: the factor fixing both vectors.
-/

noncomputable section

namespace StableMappingClass.Unimodular

variable {V : Type*} [AddCommGroup V] {ω : LinearMap.BilinForm ℤ V}

/-- The linear automorphisms preserving the form. -/
def isometries (ω : LinearMap.BilinForm ℤ V) : Subgroup (V ≃ₗ[ℤ] V) where
  carrier := {A | ∀ x y, ω (A x) (A y) = ω x y}
  one_mem' := fun _ _ => rfl
  mul_mem' {A B} hA hB x y := (hA (B x) (B y)).trans (hB x y)
  inv_mem' {A} hA x y := by
    have := hA (A.symm x) (A.symm y)
    simpa using this.symm

/-- The linear map `v ↦ v + ω(a, v) (k a + r) + ω(r, v) a`. -/
def heisLin (ω : LinearMap.BilinForm ℤ V) (a r : V) (k : ℤ) : V →ₗ[ℤ] V :=
  LinearMap.id + (ω a).smulRight (k • a + r) + (ω r).smulRight a

/-- The value of the Heisenberg map. -/
theorem heisLin_apply (a r : V) (k : ℤ) (v : V) :
    heisLin ω a r k v = v + ω a v • (k • a + r) + ω r v • a := rfl

/-- The law of the Heisenberg maps. -/
theorem heisLin_comp (h : IsLattice ω) {a r r' : V} (hr : ω a r = 0) (hr' : ω a r' = 0)
    (k k' : ℤ) : (heisLin ω a r k).comp (heisLin ω a r' k') =
      heisLin ω a (r + r') (k + k' + ω r r') := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, heisLin_apply, map_add, map_zsmul, LinearMap.add_apply,
    h.alt, hr', h.swap a r, hr]
  module

/-- The trivial Heisenberg map. -/
theorem heisLin_zero (a : V) : heisLin ω a 0 0 = LinearMap.id :=
  LinearMap.ext fun v => by simp [heisLin_apply]

/-- The Heisenberg automorphism fixing `a`. -/
def heis (h : IsLattice ω) (a r : V) (k : ℤ) (hr : ω a r = 0) : V ≃ₗ[ℤ] V :=
  LinearEquiv.ofLinearMap (heisLin ω a r k) (heisLin ω a (-r) (-k))
    (by rw [heisLin_comp h hr (by simp [hr])]; simp [h.alt, heisLin_zero])
    (by rw [heisLin_comp h (by simp [hr]) hr]; simp [h.alt, heisLin_zero])

section

variable (h : IsLattice ω) {a b r r' : V} {k k' : ℤ}

/-- The value of the Heisenberg automorphism. -/
theorem heis_apply (hr : ω a r = 0) (v : V) :
    heis h a r k hr v = v + ω a v • (k • a + r) + ω r v • a := rfl

/-- A Heisenberg automorphism is an isometry. -/
theorem heis_mem_isometries (hr : ω a r = 0) : heis h a r k hr ∈ isometries ω := fun x y => by
  simp only [heis_apply, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, h.alt, hr, h.swap a r, h.swap a x, h.swap r x, neg_zero]
  ring

/-- A Heisenberg automorphism fixes `a`. -/
theorem heis_apply_self (hr : ω a r = 0) : heis h a r k hr a = a := by
  simp [heis_apply, h.alt, h.swap a r, hr]

/-- The image of the partner of `a`. -/
theorem heis_apply_partner (hab : ω a b = 1) (hr : ω a r = 0) (hbr : ω b r = 0) :
    heis h a r k hr b = b + k • a + r := by
  rw [heis_apply, hab, h.swap b r, hbr]
  module

/-- An isometry fixing `a` is a Heisenberg map times one fixing `a` and `b`. -/
theorem exists_heis_factor (hab : ω a b = 1) {A : V ≃ₗ[ℤ] V} (hA : A ∈ isometries ω)
    (hAa : A a = a) :
    ∃ (r : V) (k : ℤ) (hr : ω a r = 0) (B : V ≃ₗ[ℤ] V), ω b r = 0 ∧ B ∈ isometries ω ∧
      B a = a ∧ B b = b ∧ A = heis h a r k hr * B := by
  set r := A b - b - ω (A b) b • a
  have haA : ω a (A b) = 1 := by rw [← hab, ← hA a b, hAa]
  have hr : ω a r = 0 := by simp [r, haA, hab, h.alt]
  have hbr : ω b r = 0 := by simp [r, h.alt, h.swap (A b) b, h.swap a b, hab]
  refine ⟨r, ω (A b) b, hr, (heis h a r (ω (A b) b) hr)⁻¹ * A, hbr,
    mul_mem (inv_mem (heis_mem_isometries h hr)) hA, ?_, ?_, (mul_inv_cancel_left _ A).symm⟩
  · show (heis h a r (ω (A b) b) hr).symm (A a) = a
    rw [hAa, LinearEquiv.symm_apply_eq, heis_apply_self]
  · show (heis h a r (ω (A b) b) hr).symm (A b) = b
    rw [LinearEquiv.symm_apply_eq, heis_apply_partner h hab hr hbr]
    simp only [r]
    abel

end

/-- The vectors orthogonal to `a` and to `b`. -/
def complement (ω : LinearMap.BilinForm ℤ V) (a b : V) : Submodule ℤ V :=
  LinearMap.ker (ω a) ⊓ LinearMap.ker (ω b)

/-- Membership in the complement. -/
theorem mem_complement {a b v : V} : v ∈ complement ω a b ↔ ω a v = 0 ∧ ω b v = 0 := Iff.rfl

/-- The isometries that fix `a` and `b`. -/
def pairStabiliser (ω : LinearMap.BilinForm ℤ V) (a b : V) : Subgroup (V ≃ₗ[ℤ] V) where
  carrier := {A | A ∈ isometries ω ∧ A a = a ∧ A b = b}
  one_mem' := ⟨one_mem _, rfl, rfl⟩
  mul_mem' {A _} hA hB := ⟨mul_mem hA.1 hB.1,
    (congrArg A hB.2.1).trans hA.2.1, (congrArg A hB.2.2).trans hA.2.2⟩
  inv_mem' {A} hA := ⟨inv_mem hA.1, A.symm_apply_eq.2 hA.2.1.symm, A.symm_apply_eq.2 hA.2.2.symm⟩

/-- The component in the complement. -/
def toComplement (h : IsLattice ω) {a b : V} (hab : ω a b = 1) : V →ₗ[ℤ] complement ω a b :=
  (LinearMap.id - (ω.flip b).smulRight a - (ω a).smulRight b).codRestrict _ fun v =>
    mem_complement.2 ⟨by simp [h.alt, hab], by simp [h.alt, h.swap a b, h.swap v b, hab]⟩

/-- The value of the component in the complement. -/
theorem coe_toComplement (h : IsLattice ω) {a b : V} (hab : ω a b = 1) (v : V) :
    (toComplement h hab v : V) = v - ω v b • a - ω a v • b := rfl

/-- The component of a vector of the complement is itself. -/
theorem toComplement_coe (h : IsLattice ω) {a b : V} (hab : ω a b = 1) (v : complement ω a b) :
    toComplement h hab v = v := by
  obtain ⟨h₁, h₂⟩ := mem_complement.1 v.2
  exact Subtype.ext (by simp [coe_toComplement, h₁, h.swap b v, h₂])

/-- The extension of an automorphism of the complement fixing `a` and `b`. -/
def extendLin (h : IsLattice ω) {a b : V} (hab : ω a b = 1)
    (C : complement ω a b →ₗ[ℤ] complement ω a b) : V →ₗ[ℤ] V :=
  (ω.flip b).smulRight a + (ω a).smulRight b +
    (complement ω a b).subtype ∘ₗ C ∘ₗ toComplement h hab

/-- The value of the extension. -/
theorem extendLin_apply (h : IsLattice ω) {a b : V} (hab : ω a b = 1)
    (C : complement ω a b →ₗ[ℤ] complement ω a b) (v : V) :
    extendLin h hab C v = ω v b • a + ω a v • b + (C (toComplement h hab v) : V) := rfl

/-- Extension is multiplicative. -/
theorem extendLin_comp (h : IsLattice ω) {a b : V} (hab : ω a b = 1)
    (C C' : complement ω a b →ₗ[ℤ] complement ω a b) :
    (extendLin h hab C).comp (extendLin h hab C') = extendLin h hab (C.comp C') := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨h₁, h₂⟩ := mem_complement.1 (C' (toComplement h hab v)).2
  have ha : toComplement h hab a = 0 := Subtype.ext (by simp [coe_toComplement, h.alt, hab])
  have hb : toComplement h hab b = 0 := Subtype.ext (by simp [coe_toComplement, h.alt, hab])
  simp [extendLin_apply, h.alt, hab, ha, hb, toComplement_coe, h₁, h.swap b, h₂]

/-- The extension of the identity. -/
theorem extendLin_id (h : IsLattice ω) {a b : V} (hab : ω a b = 1) :
    extendLin h hab LinearMap.id = LinearMap.id :=
  LinearMap.ext fun v => by simp [extendLin_apply, coe_toComplement]

/-- An isometry fixing `a` and `b` keeps their complement. -/
theorem apply_mem_complement {a b : V} {A : V ≃ₗ[ℤ] V} (hA : A ∈ pairStabiliser ω a b) {v : V}
    (hv : v ∈ complement ω a b) : A v ∈ complement ω a b :=
  mem_complement.2 ⟨by rw [← hA.2.1, hA.1, (mem_complement.1 hv).1],
    by rw [← hA.2.2, hA.1, (mem_complement.1 hv).2]⟩

/-- The isometries that fix a hyperbolic pair are those of its complement. -/
def pairStabiliserEquiv (h : IsLattice ω) {a b : V} (hab : ω a b = 1) :
    pairStabiliser ω a b ≃* isometries (ω.restrict (complement ω a b)) where
  toFun A := ⟨LinearEquiv.ofLinearMap
      ((A.1 : V →ₗ[ℤ] V).restrict fun _ hv => apply_mem_complement A.2 hv)
      ((A⁻¹.1 : V →ₗ[ℤ] V).restrict fun _ hv => apply_mem_complement A⁻¹.2 hv)
      (LinearMap.ext fun v => Subtype.ext (A.1.apply_symm_apply v.1))
      (LinearMap.ext fun v => Subtype.ext (A.1.symm_apply_apply v.1)),
    fun x y => A.2.1 x.1 y.1⟩
  invFun C := ⟨LinearEquiv.ofLinearMap (extendLin h hab C.1) (extendLin h hab C.1.symm)
      (by rw [extendLin_comp, ← extendLin_id h hab]; congr 1; ext v; simp)
      (by rw [extendLin_comp, ← extendLin_id h hab]; congr 1; ext v; simp), by
    refine ⟨fun x y => ?_, ?_, ?_⟩
    · have hC := C.2 (toComplement h hab x) (toComplement h hab y)
      obtain ⟨h₁, h₂⟩ := mem_complement.1 (C.1 (toComplement h hab x)).2
      obtain ⟨h₃, h₄⟩ := mem_complement.1 (C.1 (toComplement h hab y)).2
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
        coe_toComplement, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, h.alt, hab, h.swap a b, h.swap a x, h.swap b y] at hC
      show ω (extendLin h hab C.1 x) (extendLin h hab C.1 y) = ω x y
      simp only [extendLin_apply, LinearEquiv.coe_coe, map_add, map_zsmul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, h.alt, hab, h₃, h₄, h.swap a b,
        h.swap a (C.1 (toComplement h hab x) : V), h.swap b (C.1 (toComplement h hab x) : V),
        h.swap b y, h₁, h₂]
      linear_combination hC
    · show extendLin h hab C.1 a = a
      have ha : toComplement h hab a = 0 := Subtype.ext (by simp [coe_toComplement, h.alt, hab])
      simp [extendLin_apply, h.alt, hab, ha]
    · show extendLin h hab C.1 b = b
      have hb : toComplement h hab b = 0 := Subtype.ext (by simp [coe_toComplement, h.alt, hab])
      simp [extendLin_apply, h.alt, hab, hb]⟩
  left_inv A := Subtype.ext (LinearEquiv.ext fun v => by
    show ω v b • a + ω a v • b + A.1 (toComplement h hab v : V) = A.1 v
    rw [coe_toComplement, map_sub, map_sub, map_zsmul, map_zsmul, A.2.2.1, A.2.2.2]
    abel)
  right_inv C := Subtype.ext (LinearEquiv.ext fun v => Subtype.ext (by
    show extendLin h hab C.1 v.1 = (C.1 v : V)
    obtain ⟨h₁, h₂⟩ := mem_complement.1 v.2
    simp [extendLin_apply, toComplement_coe, h₁, h.swap b v.1, h₂]))
  map_mul' A A' := Subtype.ext (LinearEquiv.ext fun v => Subtype.ext rfl)

/-- The isometry fixing the pair that extends one of the complement. -/
theorem pairStabiliserEquiv_symm_apply (h : IsLattice ω) {a b : V} (hab : ω a b = 1)
    (C : isometries (ω.restrict (complement ω a b))) (v : V) :
    ((pairStabiliserEquiv h hab).symm C).1 v = extendLin h hab C.1 v := rfl

end StableMappingClass.Unimodular
