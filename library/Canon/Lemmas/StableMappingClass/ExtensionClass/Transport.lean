/-
Classes of central extensions by the integers carried along isomorphisms.
-/
import Canon.Lemmas.StableMappingClass.Kappa.FibreNaturality
import Canon.StableMappingClass.ExtensionClass

/-!
# The class of an extension along isomorphisms

An isomorphism of extensions carries the class of one to the class of the other, and the inverse
generator of the kernel gives the opposite class.

## Main results

* `StableMappingClass.IsExtensionClass.map_mulEquiv`
* `StableMappingClass.IsExtensionClass.zpow_unit`
-/

universe u

open groupCohomology CategoryTheory

namespace StableMappingClass

variable {k B B' : Type u} [CommRing k] [Group B] [Group B'] {A A' : Type*} [Group A] [Group A']

/-- An isomorphism of extensions carries the class to the class. -/
theorem IsExtensionClass.map_mulEquiv {q : A →* B} {q' : A' →* B'} {t : A}
    {e : groupCohomology (Rep.trivial k B k) 2} (h : IsExtensionClass q t e) (a : A ≃* A')
    (b : B ≃* B') (hab : ∀ x, q' (a x) = b (q x)) :
    IsExtensionClass q' (a t)
      (groupCohomology.map b.symm.toMonoidHom (𝟙 (Rep.trivial k B' k)) 2 e) := by
  obtain ⟨hq, hc, ht, hk, s, c, z, hs, hfs, hz, rfl⟩ := h
  obtain ⟨z', hz', hz'x⟩ := map_π b.symm.toMonoidHom z
  refine ⟨fun y => ?_, ?_, fun hfin => ht ?_, ?_, fun y => a (s (b.symm y)),
    fun y y' => c (b.symm y) (b.symm y'), z', fun y => by rw [hab, hs, b.apply_symm_apply],
    fun y y' => ?_, fun x => ?_, hz'.symm⟩
  · obtain ⟨x, hx⟩ := hq (b.symm y)
    exact ⟨a x, by rw [hab, hx, b.apply_symm_apply]⟩
  · refine Subgroup.mem_center_iff.2 fun x => ?_
    rw [← a.apply_symm_apply x, ← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hc]
  · simpa using a.symm.toMonoidHom.isOfFinOrder hfin
  · ext x
    rw [MonoidHom.mem_ker, ← a.apply_symm_apply x, hab, map_eq_one_iff b b.injective,
      ← MonoidHom.mem_ker, hk, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
    exact exists_congr fun n => by rw [← map_zpow, a.injective.eq_iff]
  · rw [← map_mul, hfs, map_mul a, map_zpow, ← map_mul b.symm]
  · rw [hz'x, hz]
    rfl

omit [Group B'] in
/-- The inverse generator gives the opposite class. -/
theorem IsExtensionClass.inv {q : A →* B} {t : A} {e : groupCohomology (Rep.trivial k B k) 2}
    (h : IsExtensionClass q t e) : IsExtensionClass q t⁻¹ (-e) := by
  obtain ⟨hq, hc, ht, hk, s, c, z, hs, hfs, hz, rfl⟩ := h
  refine ⟨hq, inv_mem hc, fun hfin => ht (by simpa using hfin.inv), ?_, s, fun a b => -c a b, -z,
    hs, fun a b => ?_, fun x => ?_, map_neg _ _⟩
  · rw [hk, Subgroup.zpowers_inv]
  · rw [inv_zpow', neg_neg, hfs]
  · rw [map_neg, Pi.neg_apply, hz]
    push_cast
    rfl

omit [Group B'] in
/-- A unit power of the generator gives that multiple of the class. -/
theorem IsExtensionClass.zpow_unit {q : A →* B} {t : A}
    {e : groupCohomology (Rep.trivial k B k) 2} (h : IsExtensionClass q t e) (ε : ℤˣ) :
    IsExtensionClass q (t ^ (ε : ℤ)) (((ε : ℤ) : k) • e) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using h
  · simpa using h.inv

end StableMappingClass
