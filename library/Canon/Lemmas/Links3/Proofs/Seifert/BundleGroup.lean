import Canon.Lemmas.NormalSurfaces.SeifertClass.FillingGroup
import Canon.Published3.Seifert.BundleGroup

/-!
# The group of a circle bundle over a punctured surface

The proofs on fillings say by a universal property that a family of elements presents the group of a
circle bundle over a surface with boundary.  This is the official presentation.

## Main results

* `Published3.Links.BundleGroup.isTwistedFree_iff`
-/

open NormalSurfaces.SeifertClass

namespace Published3.Links.BundleGroup

/-- An element that keeps or inverts another one under conjugation does the same as its inverse. -/
theorem conj_eq_zpow_iff {G : Type*} [Group G] (y h : G) (s : ℤˣ) :
    y * h * y⁻¹ = h ^ (s : ℤ) ↔ y⁻¹ * h * y * h ^ (-(s : ℤ)) = 1 := by
  rw [zpow_neg, mul_inv_eq_one]
  have key (y : G) (e : y * h * y⁻¹ = h ^ (s : ℤ)) : y⁻¹ * h * y = h ^ (s : ℤ) := by
    have h1 : h = y * h ^ (s : ℤ) * y⁻¹ := by
      rw [← conj_zpow, e, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_inv_eq_iff_eq_mul.1 h1.symm]
  exact ⟨key y, fun e => by simpa using key y⁻¹ (by simpa using e)⟩

variable {E : Type*} [Group E] {ε : Bool} {g r : ℕ} {x : Option (Gen ε g r) → E}

/-- A map on the generators satisfies the relators if each generator keeps or inverts the fibre. -/
theorem lift_eq_one {G : Type*} [Group G] {f : Option (Gen ε g r) → G}
    (h : ∀ a, f (some a) * f none * (f (some a))⁻¹ = f none ^ (baseSign a : ℤ)) :
    ∀ w ∈ Seifert.bundleRelators (baseSign (ε := ε) (g := g) (r := r)), FreeGroup.lift f w = 1 := by
  rintro _ ⟨a, rfl⟩
  simpa using (conj_eq_zpow_iff _ _ _).1 (h a)

/-- **The presentation of the bundle group** by a universal property is the official one. -/
theorem isTwistedFree_iff :
    IsTwistedFree x ↔ Seifert.IsBundlePresentation baseSign (x none) fun a => x (some a) := by
  have hrel (a : Gen ε g r) : PresentedGroup.of (rels := Seifert.bundleRelators baseSign) (some a) *
      PresentedGroup.of none * (PresentedGroup.of (some a))⁻¹ =
        PresentedGroup.of none ^ (baseSign a : ℤ) := by
    refine (conj_eq_zpow_iff _ _ _).2 ?_
    have := PresentedGroup.one_of_mem (rels := Seifert.bundleRelators baseSign) ⟨a, rfl⟩
    simp only [map_mul, map_inv, map_zpow] at this
    exact this
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := h.exists_hom _ hrel
    let φ := PresentedGroup.toGroup (lift_eq_one h.conj)
    have h₁ : ψ.comp φ = MonoidHom.id _ := PresentedGroup.ext fun a => by simp [φ, hψ]
    have h₂ : φ.comp ψ = MonoidHom.id _ := MonoidHom.eq_of_eqOn_dense h.closure_eq (by
      rintro _ ⟨a, rfl⟩
      simp [φ, hψ])
    exact ⟨φ.toMulEquiv ψ h₁ h₂, PresentedGroup.toGroup.of (lift_eq_one h.conj),
      fun a => PresentedGroup.toGroup.of (lift_eq_one h.conj)⟩
  · rintro ⟨e, h0, h1⟩
    obtain rfl : (fun a => e (PresentedGroup.of a)) = x := funext fun a => by
      cases a with
      | none => exact h0
      | some a => exact h1 a
    refine ⟨?_, fun a => ?_, fun f hf => ⟨(PresentedGroup.toGroup (lift_eq_one hf)).comp
      (e.symm : E →* _), fun a => by simp⟩⟩
    · have h2 : Set.range (fun a => e (PresentedGroup.of a)) =
          e.toMonoidHom '' Set.range PresentedGroup.of := Set.range_comp e PresentedGroup.of
      rw [h2, ← MonoidHom.map_closure, PresentedGroup.closure_range_of,
        Subgroup.map_top_of_surjective _ e.surjective]
    · simpa using congrArg e (hrel a)

end Published3.Links.BundleGroup
