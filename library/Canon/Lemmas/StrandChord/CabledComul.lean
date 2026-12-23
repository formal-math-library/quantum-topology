/-
Cabling respects the coproduct of chord diagrams on strands.
-/
import Canon.Lemmas.StrandChord.Comul
import Canon.Lemmas.StrandChord.Cabling

/-!
# Cabling respects the coproduct

A lifting of a diagram, split into two parts, is the same as a splitting of the diagram with a
lifting of each of the parts. Hence the cabling maps commute with the coproducts.

## Main result

* `StrandChord.ChordAlgebra.comul_pull`: cabling respects the coproduct.
-/

open scoped TensorProduct
open Finset

namespace StrandChord

open Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

namespace Diagram

/-- A sum over the liftings of a chord set and their parts is the sum over the parts of the chord
set and the liftings of the two parts. -/
theorem sum_rawLifts_powerset {M : Type*} [AddCommMonoid M] (f : κ → Option ι)
    (T : Finset (Sym2 (ι × ℕ))) (F : Finset (Sym2 (κ × ℕ)) → Finset (Sym2 (κ × ℕ)) → M) :
    ∑ S ∈ rawLifts f T, ∑ A ∈ S.powerset, F A (S \ A) =
      ∑ C ∈ T.powerset, ∑ S₁ ∈ rawLifts f C, ∑ S₂ ∈ rawLifts f (T \ C), F S₁ S₂ := by
  set π := Sym2.map (Prod.map f (id : ℕ → ℕ)) with hπ
  set σ := Sym2.map (Prod.map (some : ι → Option ι) (id : ℕ → ℕ)) with hσ
  have hstep : ∀ S ∈ rawLifts f T, ∑ A ∈ S.powerset, F A (S \ A)
      = ∑ C ∈ T.powerset, F (S.filter fun c => π c ∈ C.image σ)
          (S.filter fun c => π c ∈ (T \ C).image σ) := by
    intro S hS
    obtain ⟨-, himg⟩ := (mem_rawLifts f).mp hS
    refine Finset.sum_nbij' (fun A => T.filter fun d => σ d ∈ A.image π)
      (fun C => S.filter fun c => π c ∈ C.image σ) ?_ ?_ ?_ ?_ ?_
    · exact fun A _ => mem_powerset.mpr (filter_subset _ _)
    · exact fun C _ => mem_powerset.mpr (filter_subset _ _)
    · intro A hA
      ext c
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨hc, d, ⟨-, c', hc', hcd'⟩, hdc⟩
        exact rawLifts_injOn f hS hc (mem_powerset.mp hA hc') (hdc.symm.trans hcd'.symm) ▸ hc'
      · intro hc
        obtain ⟨d, hd, hdc⟩ := exists_of_mem_rawLifts f hS (mem_powerset.mp hA hc)
        exact ⟨mem_powerset.mp hA hc, d, ⟨hd, c, hc, hdc.symm⟩, hdc⟩
    · intro C hC
      ext d
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨-, c, ⟨-, d', hd', hd'c⟩, hcd⟩
        exact map_some_id_injective (hd'c.trans hcd) ▸ hd'
      · intro hd
        obtain ⟨c, hc, hcd⟩ := exists_over_of_mem f hS (mem_powerset.mp hC hd)
        exact ⟨mem_powerset.mp hC hd, c, ⟨hc, d, hd, hcd.symm⟩, hcd⟩
    · intro A hA
      have hA' := mem_powerset.mp hA
      congr 1
      · ext c
        simp only [mem_filter, mem_image]
        constructor
        · intro hc
          obtain ⟨d, hd, hdc⟩ := exists_of_mem_rawLifts f hS (hA' hc)
          exact ⟨hA' hc, d, ⟨hd, c, hc, hdc.symm⟩, hdc⟩
        · rintro ⟨hc, d, ⟨-, c', hc', hcd'⟩, hdc⟩
          exact rawLifts_injOn f hS hc (hA' hc') (hdc.symm.trans hcd'.symm) ▸ hc'
      · ext c
        simp only [mem_filter, mem_sdiff, mem_image]
        constructor
        · rintro ⟨hc, hcA⟩
          obtain ⟨d, hd, hdc⟩ := exists_of_mem_rawLifts f hS hc
          refine ⟨hc, d, ⟨hd, ?_⟩, hdc⟩
          rintro ⟨-, c', hc', hc'd⟩
          exact hcA (rawLifts_injOn f hS hc (hA' hc') (hdc.symm.trans hc'd.symm) ▸ hc')
        · rintro ⟨hc, d, ⟨hd, hnot⟩, hdc⟩
          exact ⟨hc, fun hcA => hnot ⟨hd, c, hcA, hdc.symm⟩⟩
  rw [sum_congr rfl hstep, sum_comm]
  refine sum_congr rfl fun C hC => ?_
  have hC' := mem_powerset.mp hC
  have hTC : T = C ∪ (T \ C) := (union_sdiff_of_subset hC').symm
  conv_lhs => rw [hTC]
  rw [sum_rawLifts_union f disjoint_sdiff]
  refine sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => ?_
  rw [union_sdiff_of_subset hC', filter_union_rawLifts f disjoint_sdiff h₁ h₂,
    union_comm S₁ S₂, filter_union_rawLifts f disjoint_sdiff.symm h₂ h₁]

end Diagram

namespace ChordAlgebra

variable (R : Type*) [CommRing R]

/-- The cabling of the class of a raw chord set is the sum of the classes of its liftings. -/
theorem pull_of_raw (f : κ → Option ι) {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) :
    pull R f (of R ι (ofRaw T)) = ∑ S ∈ rawLifts f T, of R κ (ofRaw S) := by
  rw [pull_of, sum_map_lifts, sum_rawLifts_chords_ofRaw f hT fun D => of R κ D]

/-- **Cabling respects the coproduct.** -/
theorem comul_pull (f : κ → Option ι) (x : ChordAlgebra R ι) :
    comul R κ (pull R f x)
      = TensorProduct.map (pull R f).toLinearMap (pull R f).toLinearMap (comul R ι x) := by
  have h : comul R κ ∘ₗ (pull R f).toLinearMap
      = TensorProduct.map (pull R f).toLinearMap (pull R f).toLinearMap ∘ₗ comul R ι := by
    refine LinearMap.ext_on_range (span_range_of R) fun D => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, comul_of,
      ← ofRaw_chords D, pull_of_raw R f D.isValid_chords, ofRaw_chords, map_sum, map_sum]
    rw [sum_congr rfl fun S hS => comul_of_ofRaw R (isValid_of_mem_rawLifts f D.isValid_chords hS),
      sum_rawLifts_powerset f D.chords fun A B => of R κ (ofRaw A) ⊗ₜ[R] of R κ (ofRaw B)]
    refine sum_congr rfl fun C hC => ?_
    have hv : ∀ E ⊆ D.chords, Raw.IsValid E := fun E hE =>
      ⟨fun c hc => D.isValid_chords.1 c (hE hc),
        fun c hc c' hc' => D.isValid_chords.2 c (hE hc) c' (hE hc')⟩
    rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      pull_of_raw R f (hv C (mem_powerset.mp hC)), pull_of_raw R f (hv _ sdiff_subset),
      TensorProduct.sum_tmul]
    exact sum_congr rfl fun S₁ _ => (TensorProduct.tmul_sum _ _ _).symm
  exact LinearMap.congr_fun h x

end ChordAlgebra

end StrandChord
