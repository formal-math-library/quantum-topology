/-
Marked cycles whose classes form a free module of rank one, and products of them.
-/
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Module

/-!
# Classes of marked cycles

In a complex with a submodule of marked chains let the classes of the marked cycles form a free
module of rank one.  A marked cycle is a free top when its class is a generator.  Products of such
complexes take free tops to multiples of free tops, and they take all free tops to free tops when
they do so for two of them.

## Main definitions

* `RefinedNotions.SignedNaturality.MarkedHomology d T`: the classes of the marked cycles.
* `RefinedNotions.SignedNaturality.IsFreeTop d T t`: the class of `t` generates them freely.
* `RefinedNotions.SignedNaturality.IsMarkedMap`, `RefinedNotions.SignedNaturality.IsMarkedProduct`: maps
  and products of classes.
* `RefinedNotions.SignedNaturality.IsPerfect`: products of free tops are free tops.

## Main results

* `RefinedNotions.SignedNaturality.IsMarkedProduct.isPerfect_of_isFreeTop`: one product decides.
* `RefinedNotions.SignedNaturality.IsMarkedProduct.isPerfect_of_bijective`: products with a cycle that
  are bijective when followed by a further map.
-/

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {R : Type*} [CommRing R]

section One

variable {C : Type*} [AddCommGroup C] [Module R C] (d : C →ₗ[R] C) (T : Submodule R C)

/-- The classes of the marked cycles. -/
abbrev MarkedHomology : Type _ :=
  ↥(T ⊓ LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (T ⊓ LinearMap.ker d)

/-- The class of the marked cycle `t` generates the classes of the marked cycles freely. -/
structure IsFreeTop (t : C) : Prop where
  /-- The chain is marked. -/
  mem : t ∈ T
  /-- It is a cycle. -/
  map_eq_zero : d t = 0
  /-- No multiple of it is a boundary. -/
  eq_zero_of_smul_mem_range : ∀ r : R, r • t ∈ LinearMap.range d → r = 0
  /-- Its multiples represent all classes. -/
  exists_sub_smul_mem_range : ∀ s ∈ T, d s = 0 → ∃ r : R, s - r • t ∈ LinearMap.range d

variable {d T}

/-- Two free tops differ by a unit and a boundary. -/
theorem IsFreeTop.exists_unit {s t : C} (hs : IsFreeTop d T s) (ht : IsFreeTop d T t) :
    ∃ u : Rˣ, s - u • t ∈ LinearMap.range d := by
  obtain ⟨r, hr⟩ := ht.exists_sub_smul_mem_range s hs.mem hs.map_eq_zero
  obtain ⟨q, hq⟩ := hs.exists_sub_smul_mem_range t ht.mem ht.map_eq_zero
  have h : (1 - q * r) • t ∈ LinearMap.range d := by
    have := add_mem hq (Submodule.smul_mem _ q hr)
    convert this using 1
    module
  have h1 : q * r = 1 := (sub_eq_zero.1 (ht.eq_zero_of_smul_mem_range _ h)).symm
  exact ⟨⟨r, q, by rw [mul_comm, h1], h1⟩, hr⟩

/-- **A marked cycle of which a free top is a multiple** is a free top, and the factor is a unit. -/
theorem IsFreeTop.of_sub_smul_mem_range {s t : C} (ht : IsFreeTop d T t) (hs : s ∈ T)
    (hs0 : d s = 0) {q : R} (h : t - q • s ∈ LinearMap.range d) : IsFreeTop d T s ∧ IsUnit q := by
  obtain ⟨r, hr⟩ := ht.exists_sub_smul_mem_range s hs hs0
  have h' : (1 - q * r) • t ∈ LinearMap.range d := by
    have := add_mem h (Submodule.smul_mem _ q hr)
    convert this using 1
    module
  have h1 : q * r = 1 := (sub_eq_zero.1 (ht.eq_zero_of_smul_mem_range _ h')).symm
  refine ⟨⟨hs, hs0, fun p hp => ?_, fun v hv hv0 => ?_⟩, .of_mul_eq_one r h1⟩
  · have h2 : (p * r) • t ∈ LinearMap.range d := by
      have := sub_mem hp (Submodule.smul_mem _ p hr)
      convert this using 1
      module
    have := ht.eq_zero_of_smul_mem_range _ h2
    calc p = p * r * q := by rw [mul_assoc, mul_comm r, h1, mul_one]
      _ = 0 := by rw [this, zero_mul]
  · obtain ⟨p, hp⟩ := ht.exists_sub_smul_mem_range v hv hv0
    refine ⟨p * q, ?_⟩
    have := add_mem hp (Submodule.smul_mem _ p h)
    convert this using 1
    module

end One

section Map

variable {C C' : Type*} [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']

/-- A map that takes marked cycles to marked cycles and boundaries among them to boundaries. -/
structure IsMarkedMap (d : C →ₗ[R] C) (T : Submodule R C) (d' : C' →ₗ[R] C') (T' : Submodule R C')
    (f : C →ₗ[R] C') : Prop where
  /-- Marked cycles become marked chains. -/
  mem {s : C} : s ∈ T → d s = 0 → f s ∈ T'
  /-- They become cycles. -/
  map_eq_zero {s : C} : s ∈ T → d s = 0 → d' (f s) = 0
  /-- Boundaries become boundaries. -/
  mem_range {s : C} : s ∈ T → d s = 0 → s ∈ LinearMap.range d → f s ∈ LinearMap.range d'

/-- The map of classes. -/
def IsMarkedMap.map {d : C →ₗ[R] C} {T : Submodule R C} {d' : C' →ₗ[R] C'} {T' : Submodule R C'}
    {f : C →ₗ[R] C'} (h : IsMarkedMap d T d' T' f) :
    MarkedHomology d T →ₗ[R] MarkedHomology d' T' :=
  Submodule.mapQ _ _ (f.restrict fun _ hs => ⟨h.mem hs.1 hs.2, h.map_eq_zero hs.1 hs.2⟩)
    fun s hs => h.mem_range s.2.1 s.2.2 hs

end Map

section Product

variable {C₁ C₂ C₃ : Type*} [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂]
  [AddCommGroup C₃] [Module R C₃]

/-- A product whose factors, when they are marked cycles, give maps of classes. -/
structure IsMarkedProduct (d₁ : C₁ →ₗ[R] C₁) (T₁ : Submodule R C₁) (d₂ : C₂ →ₗ[R] C₂)
    (T₂ : Submodule R C₂) (d₃ : C₃ →ₗ[R] C₃) (T₃ : Submodule R C₃) (m : C₁ →ₗ[R] C₂ →ₗ[R] C₃) :
    Prop where
  /-- Products with a first factor. -/
  left {s : C₁} : s ∈ T₁ → d₁ s = 0 → IsMarkedMap d₂ T₂ d₃ T₃ (m s)
  /-- Products with a second factor. -/
  right {t : C₂} : t ∈ T₂ → d₂ t = 0 → IsMarkedMap d₁ T₁ d₃ T₃ (m.flip t)

/-- The products of free tops are free tops. -/
def IsPerfect (d₁ : C₁ →ₗ[R] C₁) (T₁ : Submodule R C₁) (d₂ : C₂ →ₗ[R] C₂) (T₂ : Submodule R C₂)
    (d₃ : C₃ →ₗ[R] C₃) (T₃ : Submodule R C₃) (m : C₁ →ₗ[R] C₂ →ₗ[R] C₃) : Prop :=
  ∀ s t, IsFreeTop d₁ T₁ s → IsFreeTop d₂ T₂ t → IsFreeTop d₃ T₃ (m s t)

variable {d₁ : C₁ →ₗ[R] C₁} {T₁ : Submodule R C₁} {d₂ : C₂ →ₗ[R] C₂} {T₂ : Submodule R C₂}
  {d₃ : C₃ →ₗ[R] C₃} {T₃ : Submodule R C₃} {m : C₁ →ₗ[R] C₂ →ₗ[R] C₃}

/-- Products of marked cycles are marked cycles. -/
theorem IsMarkedProduct.mem_and_eq_zero (h : IsMarkedProduct d₁ T₁ d₂ T₂ d₃ T₃ m) {s : C₁} {t : C₂}
    (hs : s ∈ T₁) (hs0 : d₁ s = 0) (ht : t ∈ T₂) (ht0 : d₂ t = 0) :
    m s t ∈ T₃ ∧ d₃ (m s t) = 0 :=
  ⟨(h.left hs hs0).mem ht ht0, (h.left hs hs0).map_eq_zero ht ht0⟩

/-- **One product of free tops decides.** -/
theorem IsMarkedProduct.isPerfect_of_isFreeTop (h : IsMarkedProduct d₁ T₁ d₂ T₂ d₃ T₃ m) {s : C₁}
    {t : C₂} (hs : IsFreeTop d₁ T₁ s) (ht : IsFreeTop d₂ T₂ t) (hst : IsFreeTop d₃ T₃ (m s t)) :
    IsPerfect d₁ T₁ d₂ T₂ d₃ T₃ m := fun s' t' hs' ht' => by
  obtain ⟨u, hu⟩ := hs.exists_unit hs'
  obtain ⟨v, hv⟩ := ht.exists_unit ht'
  obtain ⟨hm, h0⟩ := h.mem_and_eq_zero hs'.mem hs'.map_eq_zero ht'.mem ht'.map_eq_zero
  have h₁ := (h.right ht.mem ht.map_eq_zero).mem_range (s := s - u • s')
    (sub_mem hs.mem (Submodule.smul_mem _ (u : R) hs'.mem))
    (by rw [map_sub, Units.smul_def, map_smul, hs.map_eq_zero, hs'.map_eq_zero]; simp) hu
  have h₂ := (h.left hs'.mem hs'.map_eq_zero).mem_range (s := t - v • t')
    (sub_mem ht.mem (Submodule.smul_mem _ (v : R) ht'.mem))
    (by rw [map_sub, Units.smul_def, map_smul, ht.map_eq_zero, ht'.map_eq_zero]; simp) hv
  refine (hst.of_sub_smul_mem_range hm h0 (q := u * v) ?_).1
  have := add_mem h₁ (Submodule.smul_mem _ (u : R) h₂)
  convert this using 1
  simp only [Units.smul_def, map_sub, map_smul, LinearMap.flip_apply]
  module

end Product

section Bijective

variable {C C₂ C' C'' : Type*} [AddCommGroup C] [Module R C] [AddCommGroup C₂] [Module R C₂]
  [AddCommGroup C'] [Module R C'] [AddCommGroup C''] [Module R C''] {d : C →ₗ[R] C}
  {T : Submodule R C} {d₂ : C₂ →ₗ[R] C₂} {T₂ : Submodule R C₂} {d' : C' →ₗ[R] C'}
  {T' : Submodule R C'} {d'' : C'' →ₗ[R] C''} {T'' : Submodule R C''}

/-- Bijective maps of complexes keep free tops. -/
theorem IsFreeTop.map {φ : C →ₗ[R] C''} {s : C} (hs : IsFreeTop d T s)
    (hφ : Function.Bijective φ) (hd : ∀ s, d'' (φ s) = φ (d s)) (hT : ∀ s, φ s ∈ T'' ↔ s ∈ T) :
    IsFreeTop d'' T'' (φ s) := by
  have hr : ∀ w, φ w ∈ LinearMap.range d'' ↔ w ∈ LinearMap.range d := fun w => by
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨c, rfl⟩ := hφ.2 b
      exact ⟨c, hφ.1 (by rw [← hd, hb])⟩
    · rintro ⟨b, rfl⟩
      exact ⟨φ b, hd b⟩
  refine ⟨(hT s).2 hs.mem, by rw [hd, hs.map_eq_zero, map_zero], fun r h => ?_, fun w hw hw0 => ?_⟩
  · rw [← map_smul, hr] at h
    exact hs.eq_zero_of_smul_mem_range r h
  · obtain ⟨v, rfl⟩ := hφ.2 w
    obtain ⟨r, h⟩ := hs.exists_sub_smul_mem_range v ((hT v).1 hw)
      (hφ.1 (by rw [← hd, hw0, map_zero]))
    refine ⟨r, ?_⟩
    rwa [← map_smul, ← map_sub, hr]

/-- **A product is perfect** when one marked cycle in the second factor followed by a further map is
bijective up to a unit and boundaries. -/
theorem IsMarkedProduct.isPerfect_of_bijective {m : C →ₗ[R] C₂ →ₗ[R] C'} {f' : C' →ₗ[R] C''}
    {φ : C →ₗ[R] C''} {θ : C₂} (hm : IsMarkedProduct d T d₂ T₂ d' T' m) (hθ : θ ∈ T₂)
    (hθ0 : d₂ θ = 0) (hf' : IsMarkedMap d' T' d'' T'' f') (hφ : Function.Bijective φ)
    (hd : ∀ s, d'' (φ s) = φ (d s)) (hT : ∀ s, φ s ∈ T'' ↔ s ∈ T) (u : Rˣ)
    (h : ∀ s, d s = 0 → f' (m s θ) - u • φ s ∈ LinearMap.range d'')
    (h' : ∃ t, IsFreeTop d' T' t) : IsPerfect d T d₂ T₂ d' T' m := fun s t hs ht => by
  obtain ⟨s', hs'⟩ := h'
  obtain ⟨a, a0⟩ := hm.mem_and_eq_zero hs.mem hs.map_eq_zero hθ hθ0
  obtain ⟨q, hq⟩ := hs'.exists_sub_smul_mem_range _ a a0
  have h₁ := hf'.mem_range (sub_mem a (Submodule.smul_mem _ q hs'.mem)) (by
    rw [map_sub, map_smul, a0, hs'.map_eq_zero, smul_zero, sub_zero]) hq
  obtain ⟨-, hq'⟩ := (hs.map hφ hd hT).of_sub_smul_mem_range (hf'.mem hs'.mem hs'.map_eq_zero)
    (hf'.map_eq_zero hs'.mem hs'.map_eq_zero) (q := ↑u⁻¹ * q) (by
      have := Submodule.smul_mem _ (↑u⁻¹ : R) (sub_mem h₁ (h s hs.map_eq_zero))
      convert this using 1
      rw [map_sub, map_smul, sub_sub_sub_cancel_left, smul_sub, Units.smul_def, smul_smul,
        smul_smul, u.inv_mul, one_smul])
  obtain ⟨v, rfl⟩ := isUnit_of_mul_isUnit_right hq'
  have h₂ : IsFreeTop d' T' (m s θ) := (hs'.of_sub_smul_mem_range a a0 (q := ↑v⁻¹) (by
    have := Submodule.smul_mem _ (-(↑v⁻¹ : R)) hq
    convert this using 1
    rw [smul_sub, smul_smul, neg_mul, v.inv_mul]
    module)).1
  obtain ⟨p, hp⟩ := ht.exists_sub_smul_mem_range θ hθ hθ0
  have h₃ := (hm.left hs.mem hs.map_eq_zero).mem_range
    (sub_mem hθ (Submodule.smul_mem _ p ht.mem)) (by
      rw [map_sub, map_smul, hθ0, ht.map_eq_zero, smul_zero, sub_zero]) hp
  rw [map_sub, map_smul] at h₃
  obtain ⟨b, b0⟩ := hm.mem_and_eq_zero hs.mem hs.map_eq_zero ht.mem ht.map_eq_zero
  exact (h₂.of_sub_smul_mem_range b b0 h₃).1

end Bijective

end RefinedNotions.SignedNaturality
