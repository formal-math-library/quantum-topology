import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Homomorphisms out of the skew field of fractions of an Ore domain

Let `T` be a ring without zero divisors whose non-zero elements form an Ore set, so that
Mathlib's `OreLocalization T⁰ T` is a division ring: the skew field of left fractions `s⁻¹ r`
of `T`. This file collects what is needed to define and compare homomorphisms out of it:

* `OreLocalization.oreDiv_eq_inv_mul`, `OreLocalization.exists_eq_inv_mul`,
  `OreLocalization.exists_eq_mul_inv`: its elements are left fractions, and right fractions as
  soon as `T` has common right multiples;
* `OreLocalization.inv_mul_eq_inv_mul_iff`, `OreLocalization.mul_inv_eq_mul_inv_iff`: when two
  fractions are equal;
* `OreLocalization.ringHom_ext`, `OreLocalization.algHom_ext`: a homomorphism out of it is
  determined by its values on `T`;
* `OreLocalization.liftInjective`: an injective algebra homomorphism from `T` to a division ring
  extends to it, and the extension is injective;
* `OreLocalization.mapInjective`, `OreLocalization.congrAlgEquiv`: injective homomorphisms and
  isomorphisms of Ore domains induce homomorphisms and isomorphisms of their skew fields of
  fractions;
* `OreLocalization.exists_algEquiv_of_oreSet`: the skew field of fractions does not depend on
  the Ore set structure used to build it.
-/

open scoped nonZeroDivisors

namespace OreLocalization

variable {T : Type*} [Ring T] [Nontrivial T] [NoZeroDivisors T] [OreSet T⁰]

omit [Nontrivial T] [NoZeroDivisors T] in
/-- A ring embeds in its localization at the non-zero-divisors. -/
theorem numeratorHom_injective :
    Function.Injective (numeratorHom : T → OreLocalization T⁰ T) :=
  numeratorHom_inj (S := T⁰) inf_le_left

/-- The image in the skew field of fractions of a non-zero element is non-zero. -/
theorem numeratorHom_ne_zero {s : T} (hs : s ≠ 0) :
    (numeratorHom s : OreLocalization T⁰ T) ≠ 0 :=
  (numerator_isUnit (⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩ : T⁰)).ne_zero

/-- The fraction `r /ₒ s` is the image of `r` multiplied on the left by the inverse of the image
of `s`. -/
theorem oreDiv_eq_inv_mul (r : T) (s : T⁰) :
    (r /ₒ s : OreLocalization T⁰ T) = (numeratorHom (s : T))⁻¹ * numeratorHom r := by
  have h : (numeratorHom (s : T) : OreLocalization T⁰ T) * (r /ₒ s) = numeratorHom r := by
    rw [numeratorHom_apply, numeratorHom_apply, OreLocalization.mul_cancel]
  rw [← h, inv_mul_cancel_left₀ (numeratorHom_ne_zero (nonZeroDivisors.coe_ne_zero s))]

/-- Every element of the skew field of fractions is a left fraction `s⁻¹ r` with `s ≠ 0`. -/
theorem exists_eq_inv_mul (x : OreLocalization T⁰ T) :
    ∃ r s : T, s ≠ 0 ∧ x = (numeratorHom s)⁻¹ * numeratorHom r := by
  induction x using OreLocalization.ind with | _ r s
  exact ⟨r, s, nonZeroDivisors.coe_ne_zero s, oreDiv_eq_inv_mul r s⟩

/-- If any two non-zero elements of `T` have a non-zero common right multiple, every element of
the skew field of fractions is also a right fraction `r s⁻¹` with `s ≠ 0`. -/
theorem exists_eq_mul_inv
    (h : ∀ a b : T, a ≠ 0 → b ≠ 0 → ∃ u v : T, u ≠ 0 ∧ v ≠ 0 ∧ a * u = b * v)
    (x : OreLocalization T⁰ T) :
    ∃ r s : T, s ≠ 0 ∧ x = numeratorHom r * (numeratorHom s)⁻¹ := by
  obtain ⟨r, s, hs, rfl⟩ := exists_eq_inv_mul x
  by_cases hr : r = 0
  · exact ⟨0, 1, one_ne_zero, by simp [hr]⟩
  obtain ⟨u, v, -, hv, huv⟩ := h s r hs hr
  refine ⟨u, v, hv, ?_⟩
  have hs' : (numeratorHom s : OreLocalization T⁰ T) ≠ 0 := numeratorHom_ne_zero hs
  have hv' : (numeratorHom v : OreLocalization T⁰ T) ≠ 0 := numeratorHom_ne_zero hv
  rw [inv_mul_eq_iff_eq_mul₀ hs', ← mul_assoc, eq_mul_inv_iff_mul_eq₀ hv', ← map_mul, ← map_mul,
    huv]

/-- Two left fractions `s₁⁻¹ r₁` and `s₂⁻¹ r₂` are equal exactly when `u r₁ = v r₂` for some
`u`, `v` with `u s₁ = v s₂ ≠ 0`: they agree after being brought to a common denominator. -/
theorem inv_mul_eq_inv_mul_iff {r₁ r₂ s₁ s₂ : T} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    ((numeratorHom s₁)⁻¹ * numeratorHom r₁ : OreLocalization T⁰ T) =
        (numeratorHom s₂)⁻¹ * numeratorHom r₂ ↔
      ∃ u v : T, u ≠ 0 ∧ v ≠ 0 ∧ u * s₁ = v * s₂ ∧ u * r₁ = v * r₂ := by
  have h₁ : (numeratorHom s₁ : OreLocalization T⁰ T) ≠ 0 := numeratorHom_ne_zero hs₁
  have h₂ : (numeratorHom s₂ : OreLocalization T⁰ T) ≠ 0 := numeratorHom_ne_zero hs₂
  constructor
  · intro h
    obtain ⟨v, u, huv⟩ := oreCondition s₂ (⟨s₁, mem_nonZeroDivisors_of_ne_zero hs₁⟩ : T⁰)
    have huv : (u : T) * s₂ = v * s₁ := huv
    have hu : (u : T) ≠ 0 := nonZeroDivisors.coe_ne_zero u
    have hv : v ≠ 0 := by
      rintro rfl
      rw [zero_mul] at huv
      exact mul_ne_zero hu hs₂ huv
    refine ⟨v, u, hv, hu, huv.symm, ?_⟩
    have hv' : (numeratorHom v : OreLocalization T⁰ T) ≠ 0 := numeratorHom_ne_zero hv
    have key : (numeratorHom (v * s₁) : OreLocalization T⁰ T) *
        ((numeratorHom s₁)⁻¹ * numeratorHom r₁) =
        numeratorHom ((u : T) * s₂) * ((numeratorHom s₂)⁻¹ * numeratorHom r₂) := by
      rw [h, huv]
    rw [map_mul, map_mul, mul_assoc, mul_assoc, mul_inv_cancel_left₀ h₁,
      mul_inv_cancel_left₀ h₂, ← map_mul, ← map_mul] at key
    exact numeratorHom_injective key
  · rintro ⟨u, v, hu, hv, hs, hr⟩
    have hu' : (numeratorHom u : OreLocalization T⁰ T) ≠ 0 := numeratorHom_ne_zero hu
    have hv' : (numeratorHom v : OreLocalization T⁰ T) ≠ 0 := numeratorHom_ne_zero hv
    have e₁ : ((numeratorHom s₁)⁻¹ * numeratorHom r₁ : OreLocalization T⁰ T) =
        (numeratorHom (u * s₁))⁻¹ * numeratorHom (u * r₁) := by
      rw [map_mul, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hu']
    have e₂ : ((numeratorHom s₂)⁻¹ * numeratorHom r₂ : OreLocalization T⁰ T) =
        (numeratorHom (v * s₂))⁻¹ * numeratorHom (v * r₂) := by
      rw [map_mul, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hv']
    rw [e₁, e₂, hs, hr]

/-- If any two non-zero elements of `T` have a non-zero common right multiple, two right
fractions `r₁ s₁⁻¹` and `r₂ s₂⁻¹` are equal exactly when `r₁ u = r₂ v` for some non-zero `u`,
`v` with `s₁ u = s₂ v`. -/
theorem mul_inv_eq_mul_inv_iff
    (h : ∀ a b : T, a ≠ 0 → b ≠ 0 → ∃ u v : T, u ≠ 0 ∧ v ≠ 0 ∧ a * u = b * v)
    {r₁ r₂ s₁ s₂ : T} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    (numeratorHom r₁ * (numeratorHom s₁)⁻¹ : OreLocalization T⁰ T) =
        numeratorHom r₂ * (numeratorHom s₂)⁻¹ ↔
      ∃ u v : T, u ≠ 0 ∧ v ≠ 0 ∧ r₁ * u = r₂ * v ∧ s₁ * u = s₂ * v := by
  have expand : ∀ r s u : T, s ≠ 0 → u ≠ 0 →
      (numeratorHom r * (numeratorHom s)⁻¹ : OreLocalization T⁰ T) =
        numeratorHom (r * u) * (numeratorHom (s * u))⁻¹ := by
    intro r s u hs hu
    rw [map_mul, map_mul, mul_inv_rev, mul_assoc,
      mul_inv_cancel_left₀ (numeratorHom_ne_zero hu)]
  constructor
  · intro heq
    obtain ⟨u, v, hu, hv, huv⟩ := h s₁ s₂ hs₁ hs₂
    refine ⟨u, v, hu, hv, ?_, huv⟩
    rw [expand r₁ s₁ u hs₁ hu, expand r₂ s₂ v hs₂ hv, huv] at heq
    exact numeratorHom_injective
      (mul_right_cancel₀ (inv_ne_zero (numeratorHom_ne_zero (mul_ne_zero hs₂ hv))) heq)
  · rintro ⟨u, v, hu, hv, hr, hs⟩
    rw [expand r₁ s₁ u hs₁ hu, expand r₂ s₂ v hs₂ hv, hr, hs]

omit [Nontrivial T] [NoZeroDivisors T] in
/-- A ring homomorphism out of the skew field of fractions is determined by its values on the
ring. -/
theorem ringHom_ext {A : Type*} [Semiring A] {φ ψ : OreLocalization T⁰ T →+* A}
    (h : ∀ t : T, φ (numeratorHom t) = ψ (numeratorHom t)) : φ = ψ := by
  ext x
  induction x using OreLocalization.ind with | _ r s
  have hx : (numeratorHom (s : T) : OreLocalization T⁰ T) * (r /ₒ s) = numeratorHom r := by
    rw [numeratorHom_apply, numeratorHom_apply, OreLocalization.mul_cancel]
  have hu : IsUnit (φ (numeratorHom (s : T))) := (numerator_isUnit s).map φ
  apply hu.mul_left_cancel
  calc φ (numeratorHom (s : T)) * φ (r /ₒ s) = φ (numeratorHom r) := by rw [← map_mul, hx]
    _ = ψ (numeratorHom r) := h r
    _ = ψ (numeratorHom (s : T)) * ψ (r /ₒ s) := by rw [← map_mul, hx]
    _ = φ (numeratorHom (s : T)) * ψ (r /ₒ s) := by rw [h]

section Algebra

variable {K : Type*} [CommRing K] [Algebra K T]

omit [Nontrivial T] [NoZeroDivisors T] in
/-- An algebra homomorphism out of the skew field of fractions is determined by its values on the
ring. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra K A] {φ ψ : OreLocalization T⁰ T →ₐ[K] A}
    (h : ∀ t : T, φ (numeratorHom t) = ψ (numeratorHom t)) : φ = ψ :=
  AlgHom.coe_ringHom_injective (ringHom_ext h)

variable {D : Type*} [DivisionRing D] [Algebra K D]

/-- An injective ring homomorphism from a ring without zero divisors to a division ring sends
the non-zero elements to units. -/
noncomputable def unitsOfInjective (f : T →+* D) (hf : Function.Injective f) : T⁰ →* Dˣ where
  toFun s := Units.mk0 (f (s : T)) ((map_ne_zero_iff f hf).2 (nonZeroDivisors.coe_ne_zero s))
  map_one' := Units.ext (by rw [Units.val_mk0, Submonoid.coe_one, map_one, Units.val_one])
  map_mul' a b := Units.ext (by
    rw [Units.val_mk0, Submonoid.coe_mul, map_mul, Units.val_mul, Units.val_mk0, Units.val_mk0])

/-- The extension of an injective algebra homomorphism from an Ore domain to a division ring to
the skew field of fractions: it sends the fraction `s⁻¹ r` to `(f s)⁻¹ * f r`. -/
noncomputable def liftInjective (f : T →ₐ[K] D) (hf : Function.Injective f) :
    OreLocalization T⁰ T →ₐ[K] D :=
  { universalHom (f : T →+* D) (unitsOfInjective (f : T →+* D) hf) (fun _ => rfl) with
    commutes' := fun c =>
      (universalHom_commutes (f : T →+* D) (unitsOfInjective (f : T →+* D) hf)
        (fun _ => rfl)).trans (f.commutes c) }

omit [NoZeroDivisors T] in
/-- The extension to the skew field of fractions restricts to the given homomorphism. -/
theorem liftInjective_numeratorHom (f : T →ₐ[K] D) (hf : Function.Injective f) (t : T) :
    liftInjective f hf (numeratorHom t) = f t :=
  universalHom_commutes (f : T →+* D) (unitsOfInjective (f : T →+* D) hf) (fun _ => rfl)

/-- The extension to the skew field of fractions is injective. -/
theorem liftInjective_injective (f : T →ₐ[K] D) (hf : Function.Injective f) :
    Function.Injective (liftInjective f hf) :=
  (liftInjective f hf).toRingHom.injective

omit [NoZeroDivisors T] in
/-- The extension is the only algebra homomorphism from the skew field of fractions that
restricts to the given one. -/
theorem eq_liftInjective (f : T →ₐ[K] D) (hf : Function.Injective f)
    (φ : OreLocalization T⁰ T →ₐ[K] D) (h : ∀ t : T, φ (numeratorHom t) = f t) :
    φ = liftInjective f hf :=
  algHom_ext fun t => by rw [h, liftInjective_numeratorHom]

/-- The extension is surjective as soon as every element of the target is a left fraction of
values of the given homomorphism. -/
theorem liftInjective_surjective (f : T →ₐ[K] D) (hf : Function.Injective f)
    (h : ∀ d : D, ∃ r s : T, s ≠ 0 ∧ d = (f s)⁻¹ * f r) :
    Function.Surjective (liftInjective f hf) := by
  intro d
  obtain ⟨r, s, hs, rfl⟩ := h d
  exact ⟨(numeratorHom s)⁻¹ * numeratorHom r, by
    rw [map_mul, map_inv₀, liftInjective_numeratorHom, liftInjective_numeratorHom]⟩

end Algebra

section Map

variable {K : Type*} [CommRing K] [Algebra K T]
variable {T' : Type*} [Ring T'] [Nontrivial T'] [NoZeroDivisors T'] [OreSet T'⁰] [Algebra K T']

/-- The inclusion of an Ore domain in its skew field of fractions, as an algebra homomorphism. -/
noncomputable def numeratorAlgHom (K : Type*) [CommRing K] (T : Type*) [Ring T] [Algebra K T]
    [OreSet T⁰] : T →ₐ[K] OreLocalization T⁰ T :=
  { (numeratorRingHom : T →+* OreLocalization T⁰ T) with
    commutes' := fun _ => rfl }

omit [Nontrivial T] [NoZeroDivisors T] in
/-- The inclusion of an Ore domain in its skew field of fractions is the numerator map. -/
@[simp]
theorem numeratorAlgHom_apply (t : T) : numeratorAlgHom K T t = numeratorHom t :=
  rfl

omit [Nontrivial T] [NoZeroDivisors T] in
/-- The inclusion of an Ore domain in its skew field of fractions is injective. -/
theorem numeratorAlgHom_injective : Function.Injective (numeratorAlgHom K T) :=
  numeratorHom_injective

/-- The homomorphism of skew fields of fractions induced by an injective homomorphism of Ore
domains. -/
noncomputable def mapInjective (f : T →ₐ[K] T') (hf : Function.Injective f) :
    OreLocalization T⁰ T →ₐ[K] OreLocalization T'⁰ T' :=
  liftInjective ((numeratorAlgHom K T').comp f)
    ((numeratorAlgHom_injective (K := K) (T := T')).comp hf)

omit [NoZeroDivisors T] in
/-- The induced homomorphism of skew fields of fractions extends the given one. -/
theorem mapInjective_numeratorHom (f : T →ₐ[K] T') (hf : Function.Injective f) (t : T) :
    mapInjective f hf (numeratorHom t) = numeratorHom (f t) :=
  liftInjective_numeratorHom ((numeratorAlgHom K T').comp f) _ t

/-- The isomorphism of skew fields of fractions induced by an isomorphism of Ore domains. -/
noncomputable def congrAlgEquiv (e : T ≃ₐ[K] T') :
    OreLocalization T⁰ T ≃ₐ[K] OreLocalization T'⁰ T' :=
  AlgEquiv.ofAlgHom
    (mapInjective (e : T →ₐ[K] T')
      (show Function.Injective (e : T →ₐ[K] T') from e.injective))
    (mapInjective (e.symm : T' →ₐ[K] T)
      (show Function.Injective (e.symm : T' →ₐ[K] T) from e.symm.injective))
    (algHom_ext fun t => by
      rw [AlgHom.comp_apply, mapInjective_numeratorHom, mapInjective_numeratorHom]
      simp)
    (algHom_ext fun t => by
      rw [AlgHom.comp_apply, mapInjective_numeratorHom, mapInjective_numeratorHom]
      simp)

/-- The induced isomorphism of skew fields of fractions extends the given one. -/
theorem congrAlgEquiv_numeratorHom (e : T ≃ₐ[K] T') (t : T) :
    congrAlgEquiv e (numeratorHom t) = numeratorHom (e t) :=
  mapInjective_numeratorHom (e : T →ₐ[K] T')
    (show Function.Injective (e : T →ₐ[K] T') from e.injective) t

end Map

section Choice

variable {T : Type*} [Ring T] [Nontrivial T] [NoZeroDivisors T] {K : Type*} [CommRing K]
  [Algebra K T]

/-- The skew field of fractions does not depend on the Ore set structure used to build it: the
localizations of `T` at its non-zero-divisors for two such structures are isomorphic, by an
isomorphism that respects the inclusions of `T`. -/
theorem exists_algEquiv_of_oreSet (inst₁ inst₂ : OreSet T⁰) :
    ∃ Φ : @OreLocalization T _ T⁰ inst₁ T _ ≃ₐ[K] @OreLocalization T _ T⁰ inst₂ T _,
      ∀ t : T, Φ (@numeratorHom T _ T⁰ inst₁ t) = @numeratorHom T _ T⁰ inst₂ t := by
  let f : @OreLocalization T _ T⁰ inst₁ T _ →ₐ[K] @OreLocalization T _ T⁰ inst₂ T _ :=
    @liftInjective T _ _ inst₁ K _ _ (@OreLocalization T _ T⁰ inst₂ T _) _ _
      (@numeratorAlgHom K _ T _ _ inst₂) (@numeratorAlgHom_injective T _ inst₂ K _ _)
  have hinj : Function.Injective f :=
    @liftInjective_injective T _ _ _ inst₁ K _ _ (@OreLocalization T _ T⁰ inst₂ T _) _ _
      (@numeratorAlgHom K _ T _ _ inst₂) (@numeratorAlgHom_injective T _ inst₂ K _ _)
  have hsurj : Function.Surjective f :=
    @liftInjective_surjective T _ _ _ inst₁ K _ _ (@OreLocalization T _ T⁰ inst₂ T _) _ _
      (@numeratorAlgHom K _ T _ _ inst₂) (@numeratorAlgHom_injective T _ inst₂ K _ _)
      (fun d => @exists_eq_inv_mul T _ _ _ inst₂ d)
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  refine ⟨AlgEquiv.ofBijective f hbij, fun t => ?_⟩
  exact @liftInjective_numeratorHom T _ _ inst₁ K _ _ (@OreLocalization T _ T⁰ inst₂ T _) _ _
    (@numeratorAlgHom K _ T _ _ inst₂) (@numeratorAlgHom_injective T _ inst₂ K _ _) t

end Choice

end OreLocalization
