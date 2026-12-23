import Canon.Lemmas.StatementNotions.WebsterWilliamson.SpectralSequences
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Examples of spectral sequences

## Main results

* `Supplements.WebsterWilliamson.exists_page`: a spectral sequence with given terms.
* `Supplements.WebsterWilliamson.exists_page_one`: a spectral sequence with one differential.
* `Supplements.WebsterWilliamson.exists_forall_d_ne_zero`: a spectral sequence of abelian groups
  with a differential from the same term on every page.
-/

open CategoryTheory Limits ZeroObject

namespace Supplements.WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A]

/-- There is a spectral sequence with given terms, the same on all pages, and without
differentials. -/
theorem exists_page (M : ℤ × ℤ → A) : ∃ E : CohomologicalSpectralSequence A 1,
    ∀ (r : ℤ) (hr : 1 ≤ r) (i : ℤ × ℤ), (E.page r).X i = M i ∧ ∀ j, (E.page r).d i j = 0 :=
  ⟨{ page r _ := { X := M, d _ _ := 0 }
     iso _ _ _ _ _ := (ShortComplex.HomologyData.ofZeros _ rfl rfl).left.homologyIso },
    fun _ _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩

/-- The complex `V ⟶ V` with the identity is exact. -/
theorem isZero_homology_double (V : A) {ι : Type*} {c : ComplexShape ι} {i j : ι} (h : c.Rel i j)
    (hij : i ≠ j) (k : ι) : IsZero ((HomologicalComplex.double (𝟙 V) h).homology k) := by
  let K := HomologicalComplex.double (𝟙 V) h
  have hd : IsIso (K.d i j) := by
    rw [HomologicalComplex.double_d _ h hij]
    infer_instance
  refine (K.exactAt_iff_isZero_homology k).1 ?_
  obtain rfl | hi := eq_or_ne k i
  · rw [K.exactAt_iff' _ k j rfl (c.next_eq' h), ShortComplex.exact_iff_mono _
      (HomologicalComplex.double_d_eq_zero₁ _ h _ _ hij)]
    exact inferInstanceAs (Mono (K.d k j))
  obtain rfl | hj := eq_or_ne k j
  · rw [K.exactAt_iff' i k _ (c.prev_eq' h) rfl, ShortComplex.exact_iff_epi _
      (HomologicalComplex.double_d_eq_zero₀ _ h _ _ hi)]
    exact inferInstanceAs (Epi (K.d i k))
  · exact ShortComplex.exact_of_isZero_X₂ _ (HomologicalComplex.isZero_double_X (𝟙 V) h k hi hj)

/-- There is a spectral sequence with an isomorphism as the only differential on the first page, and
zero on the other pages. -/
theorem exists_page_one (V : A) : ∃ E : CohomologicalSpectralSequence A 1,
    Nonempty ((E.page 1).X 0 ≅ V) ∧ (∀ i, i.1 ≠ 0 ∧ i.1 ≠ 1 → IsZero ((E.page 1).X i)) ∧
      ∀ i, IsZero ((E.page 2).X i) := by
  classical
  have hr (r : ℤ) : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel 0 (r, 1 - r) := zero_add _
  have hr' (r : ℤ) : (0 : ℤ × ℤ) ≠ (r, 1 - r) := fun h ↦ by
    have h₁ : 0 = r := congrArg Prod.fst h
    have h₂ : 0 = 1 - r := congrArg Prod.snd h
    lia
  let Y (r : ℤ) : A := if r = 1 then V else 0
  let K (r : ℤ) := HomologicalComplex.double (𝟙 (Y r)) (hr r)
  have hK {r : ℤ} (h : r ≠ 1) (i) : IsZero ((K r).X i) := by
    have hY : IsZero (Y r) := by
      simp only [Y, if_neg h]
      exact isZero_zero A
    obtain rfl | hi := eq_or_ne i 0
    · exact hY.of_iso (HomologicalComplex.doubleXIso₀ _ _)
    obtain rfl | hj := eq_or_ne i (r, 1 - r)
    · exact hY.of_iso (HomologicalComplex.doubleXIso₁ _ _ (hr' r))
    · exact HomologicalComplex.isZero_double_X (𝟙 (Y r)) (hr r) i hi hj
  refine ⟨{
    page r _ := K r
    iso r r' i h _ := (isZero_homology_double _ (hr r) (hr' r) i).iso (hK (by lia) i) },
    ⟨HomologicalComplex.doubleXIso₀ (𝟙 (Y 1)) (hr 1) ≪≫ eqToIso (if_pos rfl)⟩, fun i hi ↦
      HomologicalComplex.isZero_double_X (𝟙 (Y 1)) (hr 1) i ?_ ?_, hK (by decide)⟩
  · rintro rfl
    exact hi.1 rfl
  · rintro rfl
    exact hi.2 rfl

/-- If the kernel and the cokernel of an endomorphism `g` of `V` are isomorphic to `V`, then there
is a spectral sequence with the differential `g` from the term at zero on every page. -/
theorem exists_page_of_endomorphism {V : A} {g : V ⟶ V} (h₁ : Nonempty (kernel g ≅ V))
    (h₂ : Nonempty (cokernel g ≅ V)) (hg : g ≠ 0) :
    ∃ E : CohomologicalSpectralSequence A 1, ∀ (r : ℤ) (hr : 1 ≤ r),
      (E.page r).d 0 (r, 1 - r) ≠ 0 ∧ ∀ i j, i ≠ 0 → (E.page r).d i j = 0 := by
  have hr (r : ℤ) : ((r, 1 - r) : ℤ × ℤ) ≠ 0 := fun h ↦ by
    have h₁ : r = 0 := congrArg Prod.fst h
    have h₂ : 1 - r = 0 := congrArg Prod.snd h
    lia
  let K (r : ℤ) : HomologicalComplex A (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) :=
    { X _ := V
      d i j := if i = 0 ∧ j = (r, 1 - r) then g else 0
      shape i j h := if_neg fun ⟨hi, hj⟩ ↦ h (by subst hi hj; exact zero_add _)
      d_comp_d' i j k _ _ := by
        split_ifs with h h'
        · exact absurd (h.2.symm.trans h'.1) (hr r)
        all_goals simp }
  have hK (r : ℤ) : (K r).d 0 (r, 1 - r) = g := if_pos ⟨rfl, rfl⟩
  have hK' (r : ℤ) {i j} (h : i ≠ 0) : (K r).d i j = 0 := if_neg fun h' ↦ h h'.1
  have e (r : ℤ) (i) : Nonempty ((K r).homology i ≅ V) := by
    obtain rfl | hi := eq_or_ne i 0
    · have h : ((K r).sc 0).f = 0 := if_neg fun h ↦ hr r h.2.symm
      have h' : ((K r).sc 0).g = g := if_pos ⟨rfl, ComplexShape.next_eq' _ (zero_add _)⟩
      exact h₁.map ((ShortComplex.LeftHomologyData.ofHasKernel _ h).homologyIso ≪≫
        kernelIsoOfEq h').trans
    · have h : ((K r).sc i).g = 0 := hK' r hi
      obtain rfl | hi := eq_or_ne i (r, 1 - r)
      · have h' : ((K r).sc (r, 1 - r)).f = g := if_pos ⟨ComplexShape.prev_eq' _ (zero_add _), rfl⟩
        exact h₂.map ((ShortComplex.LeftHomologyData.ofHasCokernel _ h).homologyIso ≪≫
          cokernelIsoOfEq h').trans
      · exact ⟨(ShortComplex.LeftHomologyData.ofZeros _ (if_neg fun h ↦ hi h.2) h).homologyIso⟩
  exact ⟨{ page r _ := K r, iso r _ i _ _ := (e r i).some }, fun r _ ↦
    ⟨by rwa [hK], fun i j h ↦ hK' r h⟩⟩

open Polynomial in
/-- There is a spectral sequence of abelian groups with a differential on every page that starts at
the same term, and without other differentials. -/
theorem exists_forall_d_ne_zero : ∃ E : CohomologicalSpectralSequence (ModuleCat.{0} ℤ) 1,
    ∀ (r : ℤ) (hr : 1 ≤ r),
      (E.page r).d 0 (r, 1 - r) ≠ 0 ∧ ∀ i j, i ≠ 0 → (E.page r).d i j = 0 := by
  let V : ModuleCat.{0} ℤ := .of ℤ ℤ[X]
  let s : V ⟶ V := ModuleCat.ofHom (LinearMap.mulLeft ℤ X)
  let g : V ⟶ V := ModuleCat.ofHom ((monomial 0).comp (lcoeff ℤ 0))
  let t : V ⟶ V := ModuleCat.ofHom divX_hom.toIntLinearMap
  have hs : s ≫ g = 0 := ModuleCat.hom_ext (LinearMap.ext fun p ↦
    (congrArg (monomial 0) (coeff_X_mul_zero p)).trans (map_zero _))
  have ht : g ≫ t = 0 := ModuleCat.hom_ext (LinearMap.ext fun p ↦ divX_C _)
  have : Mono s := (ModuleCat.mono_iff_injective _).2 (mul_right_injective₀ X_ne_zero)
  have : Epi t := (ModuleCat.epi_iff_surjective _).2 fun p ↦ ⟨X * p, by
    ext n
    exact (coeff_divX ..).trans (coeff_X_mul ..)⟩
  have h₁ : (ShortComplex.mk s g hs).Exact := (ShortComplex.moduleCat_exact_iff _).2 fun p hp ↦
    ⟨divX p, (add_zero _).symm.trans ((congrArg (_ + ·) hp.symm).trans (X_mul_divX_add p))⟩
  have h₂ : (ShortComplex.mk g t ht).Exact := (ShortComplex.moduleCat_exact_iff _).2 fun p hp ↦
    ⟨p, (divX_eq_zero_iff.1 hp).symm⟩
  refine exists_page_of_endomorphism (g := g)
    ⟨(kernelIsKernel g).conePointUniqueUpToIso h₁.fIsKernel⟩
    ⟨(cokernelIsCokernel g).coconePointUniqueUpToIso h₂.gIsCokernel⟩ fun h ↦ ?_
  exact one_ne_zero (α := ℤ) ((coeff_one_zero ..).symm.trans
    ((monomial_eq_zero_iff _ _).1 congr($(h).hom (1 : ℤ[X]))))

end Supplements.WebsterWilliamson
