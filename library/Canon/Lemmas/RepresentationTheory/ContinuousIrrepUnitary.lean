/-
Unitary models of continuous irreducible representations of compact groups.
-/
import Canon.Lemmas.WittenVolume.Semisimple
import Canon.Lemmas.WittenVolume.WittenZetaSum

/-!
# Continuous irreducible representations of compact groups are unitary

Every continuous irreducible representation of a compact group is equivalent to one by unitary
matrices, so the classes are those of the irreducible unitary representations.  The standard
representation of `SU(2)` is an example of dimension two.

## Main results

* `ContinuousIrrep.exists_equiv_unitary`: the unitary model.
* `ContinuousIrrep.exists_standard_specialUnitary`: the standard representation of `SU(2)`.
-/

open Matrix

namespace ContinuousIrrep

/-- A continuous irreducible representation of a compact group is equivalent to one by unitary
matrices. -/
theorem exists_equiv_unitary {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] (σ : ContinuousIrrep K) :
    ∃ τ : ContinuousIrrep K, σ ≈ τ ∧
      ∀ k, LinearMap.toMatrix' (τ.rep k) ∈ unitaryGroup (Fin τ.n) ℂ := by
  have hc : Continuous (WittenVolume.irrepMatrix σ) :=
    (WittenVolume.matrixIrrep_irrepMatrix σ).continuous
  obtain ⟨S, T, hST, hTS, hu⟩ := WittenVolume.exists_conj_mem_unitaryGroup _ hc
  let e : (Fin σ.n → ℂ) ≃ₗ[ℂ] (Fin σ.n → ℂ) :=
    LinearEquiv.ofLinearMap (toLin' S) (toLin' T) (by rw [← toLin'_mul, hST, toLin'_one])
      (by rw [← toLin'_mul, hTS, toLin'_one])
  let ρ : Representation ℂ K (Fin σ.n → ℂ) :=
    (e.conjAlgEquiv ℂ).toAlgHom.toMonoidHom.comp σ.rep
  have hρ : ∀ k v, ρ k v = e (σ.rep k (e.symm v)) := fun _ _ => rfl
  let f : σ.rep.Equiv ρ := Representation.Equiv.mk e fun k =>
    LinearMap.ext fun v => by simp [hρ]
  refine ⟨⟨σ.n, ρ, fun v => ?_, ?_⟩, ⟨f⟩, fun k => ?_⟩
  · exact (LinearMap.continuous_of_finiteDimensional e.toLinearMap).comp
      (σ.continuous_apply (e.symm v))
  · let g : Subrepresentation σ.rep ≃o Subrepresentation ρ :=
      { toFun := fun U => ⟨U.toSubmodule.map e.toLinearMap, fun k w hw => by
          obtain ⟨u, hu, rfl⟩ := hw
          exact ⟨σ.rep k u, U.apply_mem_toSubmodule k hu, by simp [hρ]⟩⟩
        invFun := fun U => ⟨U.toSubmodule.map e.symm.toLinearMap, fun k w hw => by
          obtain ⟨u, hu, rfl⟩ := hw
          exact ⟨ρ k u, U.apply_mem_toSubmodule k hu, by simp [hρ]⟩⟩
        left_inv := fun U => Subrepresentation.toSubmodule_injective (by
          simp [← Submodule.map_comp])
        right_inv := fun U => Subrepresentation.toSubmodule_injective (by
          simp [← Submodule.map_comp])
        map_rel_iff' := Submodule.map_le_map_iff_of_injective e.injective _ _ }
    exact g.isSimpleOrder_iff.1 σ.isIrreducible
  · have h : LinearMap.toMatrix' (ρ k) = S * WittenVolume.irrepMatrix σ k * T := by
      refine toLin'.injective (LinearMap.ext fun v => ?_)
      simp only [toLin'_toMatrix', hρ, toLin'_apply, ← mulVec_mulVec,
        WittenVolume.irrepMatrix_mulVec]
      simp [e]
    rw [h]
    exact hu k

/-- The standard representation of `SU(2)` on `ℂ²` is continuous and irreducible, and it is not
equivalent to the trivial one. -/
theorem exists_standard_specialUnitary :
    ∃ σ : ContinuousIrrep (specialUnitaryGroup (Fin 2) ℂ),
      (∃ e : (Fin σ.n → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ), ∀ g v, e (σ.rep g v) = g.1 *ᵥ e v) ∧
      ∀ τ : ContinuousIrrep (specialUnitaryGroup (Fin 2) ℂ), τ.n = 1 → ¬σ ≈ τ := by
  let ρ : Representation ℂ (specialUnitaryGroup (Fin 2) ℂ) (Fin 2 → ℂ) :=
    toLinAlgEquiv'.toAlgHom.toMonoidHom.comp (specialUnitaryGroup (Fin 2) ℂ).subtype
  have hI : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mul_apply, Fin.sum_univ_two, star_eq_conjTranspose]
    · simp [det_fin_two]
  have hJ : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mul_apply, Fin.sum_univ_two, star_eq_conjTranspose]
    · simp [det_fin_two]
  have hirr : ρ.IsIrreducible :=
    { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ (Fin 2 → ℂ))
        (congrArg Subrepresentation.toSubmodule h)⟩
      eq_bot_or_eq_top := fun U => by
        by_cases h0 : U.toSubmodule = ⊥
        · exact Or.inl (Subrepresentation.toSubmodule_injective h0)
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
        have hi := U.apply_mem_toSubmodule ⟨_, hI⟩ hv
        have hj : ∀ {w}, w ∈ U.toSubmodule → (![w 1, -w 0] : Fin 2 → ℂ) ∈ U.toSubmodule :=
          fun {w} hw => by
            convert U.apply_mem_toSubmodule ⟨_, hJ⟩ hw using 1
            ext i
            fin_cases i <;> simp [ρ, vecHead, vecTail]
        have ha : (![v 0, 0] : Fin 2 → ℂ) ∈ U.toSubmodule := by
          convert U.toSubmodule.smul_mem (1 / 2 : ℂ)
            (U.toSubmodule.add_mem hv (U.toSubmodule.smul_mem (-Complex.I) hi)) using 1
          ext i
          fin_cases i <;> simp [ρ, vecHead, vecTail, ← mul_assoc]; ring
        have hb : (![0, v 1] : Fin 2 → ℂ) ∈ U.toSubmodule := by
          convert U.toSubmodule.sub_mem hv ha using 1
          ext i
          fin_cases i <;> simp
        obtain ⟨c, hc, hc0⟩ : ∃ c : ℂ, c ≠ 0 ∧ (![c, 0] : Fin 2 → ℂ) ∈ U.toSubmodule := by
          by_cases h1 : v 0 = 0
          · refine ⟨v 1, fun h2 => hv0 (funext fun i => by fin_cases i <;> simp [h1, h2]), ?_⟩
            simpa [h1] using hj hb
          · exact ⟨v 0, h1, ha⟩
        refine Or.inr
            (Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.2 fun w => ?_))
        convert U.toSubmodule.add_mem (U.toSubmodule.smul_mem (w 0 / c) hc0)
          (U.toSubmodule.smul_mem (-w 1 / c) (hj hc0)) using 1
        ext i
        fin_cases i <;> simp <;> field_simp }
  refine ⟨⟨2, ρ, fun v => ?_, hirr⟩, ⟨LinearEquiv.refl ℂ _, fun g v => rfl⟩, fun τ hτ => ?_⟩
  · exact (continuous_subtype_val.matrix_mulVec continuous_const).congr fun g => rfl
  · rintro ⟨e⟩
    have h := e.toLinearEquiv.finrank_eq
    simp [hτ] at h

end ContinuousIrrep
