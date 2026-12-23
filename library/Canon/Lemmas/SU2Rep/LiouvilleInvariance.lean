/-
Automorphisms of a group keep the Liouville measure of its representation space; the centraliser
of an irreducible representation.
-/
import Canon.Lemmas.SU2Rep.Invariant
import Canon.Lemmas.SU2Rep.LiouvilleMeasure
import Canon.Lemmas.SU2Rep.RepSpaceTopology

/-!
# Automorphisms keep the Liouville measure

An automorphism of a group carries standard generators to standard generators, so by uniqueness
the Liouville measure is invariant under the homeomorphism of the representation space that it
induces.  A representation in `SU(2)` is irreducible exactly when only `1` and `-1` commute with
all its values.

## Main results

* `SU2Rep.exists_homeomorph_comp`: the homeomorphism induced by an automorphism.
* `SU2Rep.setOf_isRestriction_eq_image`: restriction along an automorphism is this map.
* `SU2Rep.measure_image_comp_liouvilleMeasure`: invariance.
* `SU2Rep.isIrreducible_iff_forall_conj`: the centraliser.
-/

open Matrix MeasureTheory
open scoped ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-- A representation is irreducible exactly when only `1` and `-1` fix it under conjugation. -/
theorem isIrreducible_iff_forall_conj (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducible ρ ↔ ∀ h : specialUnitaryGroup (Fin 2) ℂ, (∀ γ, h * ρ γ * h⁻¹ = ρ γ) →
      (h : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (h : Matrix (Fin 2) (Fin 2) ℂ) = -1 :=
  (forall_invariant_iff_exists_not_commute ρ).trans (forall_conj_eq_iff_exists_not_commute ρ).symm

attribute [local instance] homTopology

/-- An automorphism of the group induces a homeomorphism of the representation space. -/
theorem exists_homeomorph_comp (α : MulAut Γ) :
    ∃ Φ : RepSpace Γ ≃ₜ RepSpace Γ, ∀ ρ, Φ (RepSpace.mk ρ) =
      RepSpace.mk (ρ.comp (α : MulAut Γ).toMonoidHom) := by
  let f : MulAut Γ → RepSpace Γ → RepSpace Γ := fun β =>
    Quotient.map (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ρ.comp β.toMonoidHom)
      fun ρ σ ⟨k, hk⟩ => ⟨k, by rw [← hk]; rfl⟩
  have hf : ∀ β, Continuous (f β) := fun β => by
    refine continuous_coinduced_dom.2 (continuous_repSpaceMk.comp
      (continuous_iInf_rng.2 fun γ => continuous_induced_rng.2 ?_))
    exact continuous_hom_apply (β γ)
  have hinv : ∀ β x, f β⁻¹ (f β x) = x := fun β x => by
    induction x using Quotient.inductionOn with | _ ρ => ?_
    exact congrArg (Quotient.mk _) (MonoidHom.ext fun γ => congrArg ρ (β.apply_symm_apply γ))
  exact ⟨{ toFun := f α, invFun := f α⁻¹, left_inv := hinv α,
           right_inv := fun x => by simpa using hinv α⁻¹ x
           continuous_toFun := hf α, continuous_invFun := hf α⁻¹ }, fun ρ => rfl⟩

/-- The classes restricted along an automorphism form the image of the induced map. -/
theorem setOf_isRestriction_eq_image (β : MulAut Γ) {Φ : RepSpace Γ ≃ₜ RepSpace Γ}
    (hΦ : ∀ ρ, Φ (RepSpace.mk ρ) = RepSpace.mk (ρ.comp β.toMonoidHom)) (A : Set (RepSpace Γ)) :
    {z | ∃ w ∈ A, RepSpace.IsRestriction β.toMonoidHom w z} = Φ '' A := by
  ext z
  constructor
  · rintro ⟨w, hw, ρ, rfl, rfl⟩
    exact ⟨_, hw, hΦ ρ⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨ρ, rfl⟩ : ∃ ρ, RepSpace.mk ρ = w := Quotient.exists_rep w
    exact ⟨_, hw, ρ, rfl, (hΦ ρ).symm⟩

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)] {g : ℕ} {a b : Fin g → Γ}

/-- **Automorphisms keep the Liouville measure.** -/
theorem IsStandardGenerators.measure_image_comp_liouvilleMeasure
    (hab : IsStandardGenerators a b) (α : MulAut Γ) {Φ : RepSpace Γ ≃ₜ RepSpace Γ}
    (hΦ : ∀ ρ, Φ (RepSpace.mk ρ) = RepSpace.mk (ρ.comp α.toMonoidHom)) (A : Set (RepSpace Γ)) :
    liouvilleMeasure g Γ (Φ '' A) = liouvilleMeasure g Γ A := by
  set μ := liouvilleMeasure g Γ
  have hμ := hab.isLiouvilleMeasure_liouvilleMeasure
  have hirr : ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ,
      IsIrreducible (ρ.comp α.toMonoidHom) ↔ IsIrreducible ρ := fun ρ => by
    simp only [isIrreducible_iff_forall_conj]
    exact forall_congr' fun h => imp_congr_left ⟨fun e γ => by
      simpa using e (α.symm γ), fun e γ => e _⟩
  suffices hmap : IsLiouvilleMeasure g (μ.map Φ.symm) by
    conv_rhs => rw [show μ = μ.map Φ.symm from hmap.eq_liouvilleMeasure.symm,
      show (Φ.symm : RepSpace Γ → RepSpace Γ) = Φ.symm.toMeasurableEquiv from rfl,
      MeasurableEquiv.map_apply]
    rw [Homeomorph.image_eq_preimage_symm]
    rfl
  have happ : ∀ D, μ.map Φ.symm D = μ (Φ '' D) := fun D => by
    rw [show (Φ.symm : RepSpace Γ → RepSpace Γ) = Φ.symm.toMeasurableEquiv from rfl,
      MeasurableEquiv.map_apply, Homeomorph.image_eq_preimage_symm]
    rfl
  refine ⟨⟨a, b, hab⟩, ?_, fun a' b' hab' V ρ τ hV hρ hρirr hinj hτ W hWV hW => ?_⟩
  · rw [happ]
    refine measure_mono_null ?_ hμ.2.1
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ρ, rfl⟩ : ∃ ρ, RepSpace.mk ρ = z := Quotient.exists_rep z
    rintro ⟨σ, hσ, hσi⟩
    rw [hΦ] at hσ
    have hσ' : RepSpace.mk ((σ.comp (α⁻¹ : MulAut Γ).toMonoidHom)) = RepSpace.mk ρ := by
      obtain ⟨k, hk⟩ := Quotient.exact hσ
      refine Quotient.sound ⟨k, MonoidHom.ext fun γ => ?_⟩
      simpa [conj] using DFunLike.congr_fun hk (α.symm γ)
    refine hz ⟨_, hσ', (hirr _).1 ?_⟩
    convert hσi using 1
    exact MonoidHom.ext fun γ => congrArg σ (α.symm_apply_apply γ)
  · -- the family precomposed with `α`, and the generators carried back
    have hab'' := hab'.map_mulEquiv α.symm
    let τ' : (x : EuclideanSpace ℝ (Fin (6 * g - 6))) → Fin (6 * g - 6) →
        cocycles ((ρ x).comp α.toMonoidHom) := fun x i =>
      ⟨fun γ => (τ x i).1 (α γ), fun γ => (τ x i).2.1 _, fun γ δ => by
        simp only [map_mul, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        exact (τ x i).2.2 _ _⟩
    have hinj' : Set.InjOn (fun x => RepSpace.mk ((ρ x).comp α.toMonoidHom)) V := fun x hx y hy h =>
      hinj hx hy (Φ.injective (by rw [hΦ, hΦ]; exact h))
    have hset : Φ '' {c | ∃ x ∈ W, c = RepSpace.mk (ρ x)} =
        {c | ∃ x ∈ W, c = RepSpace.mk ((ρ x).comp α.toMonoidHom)} := by
      ext c
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, hΦ _⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, hΦ _⟩
    rw [happ, hset, hμ.2.2 _ _ hab'' V (fun x => (ρ x).comp α.toMonoidHom) τ' hV
      (fun γ p q => hρ (α γ) p q) (fun x hx => (hirr _).2 (hρirr x hx)) hinj'
      (fun x hx i => funext fun γ => congrFun (hτ x hx i) (α γ)) W hWV hW]
    refine lintegral_congr fun x => ?_
    simp only [liouvilleDensity, symplecticDensity]
    congr 6
    ext i j
    simp only [goldmanPairing]
    have h := goldmanForm_map α.symm.toMonoidHom a' b' ((ρ x).comp α.toMonoidHom)
      (fun γ => (τ x i).1 (α γ)) (fun γ => (τ x j).1 (α γ))
    simp only [MulEquiv.coe_toMonoidHom] at h
    refine h.trans ?_
    simp only [MulEquiv.apply_symm_apply]
    congr 1
    exact MonoidHom.ext fun γ => congrArg (ρ x) (α.apply_symm_apply γ)

end SU2Rep
