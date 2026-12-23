/-
The space of chord diagrams on a support without lines is the space of chord diagrams on circles.
-/
import Canon.Models.ChordSupport.Basic
import Canon.Lemmas.ChordDiagram.Product

/-!
# Supports without lines

Closing all the lines of a support gives a linear map from the space of chord diagrams on the
support to the space of chord diagrams on circles (`ChordDiagram.SupportSpace.toCircles`). When
the support has no lines it is a linear equivalence (`ChordDiagram.SupportSpace.circlesEquiv`):
the space defined by generators and relations on the families of words is the library's
`ChordDiagram.Space`, the free module on the chord diagrams on circles modulo the four-term
relations.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ} (R : Type*) [CommRing R]

/-- The relations of the space of chord diagrams on a support with lines hold for the classes of
the families of words in the space of chord diagrams on circles. -/
theorem supportRelations_le_ker_lift_ofWords (L : Finset (Fin k)) :
    supportRelations R k L
      ≤ LinearMap.ker (Finsupp.lift (Space R k) R (Fin k → List ℕ) (Space.ofWords R)) := by
  refine Submodule.span_le.mpr ?_
  rintro x (((⟨w, hw, rfl⟩ | ⟨w, f, hf, rfl⟩) | ⟨w, c, n, -, rfl⟩) |
    ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, -, -, -, ha₁, ha₂, hne, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
    unfold Space.ofWords
    rw [dif_neg hw]
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
    rw [Space.ofWords_map R w f, sub_self]
    intro a ha b hb hab
    obtain ⟨c, hc⟩ := mem_flat.mp ha
    obtain ⟨c', hc'⟩ := mem_flat.mp hb
    exact hf c c' a b hc hc' hab
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
    rw [Space.ofWords_of_isRotated R (w := w), sub_self]
    intro c'
    by_cases hc : c' = c
    · subst hc
      rw [Function.update_self]
      exact ⟨n, rfl⟩
    · rw [Function.update_of_ne hc]
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hmiss : IsCodeMissing w b := IsCodeMissing.of_isCode_insertAt hi₁.le h₁
    simp only [map_sub, map_add, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
      one_smul]
    exact Space.fourTerm_relation R hmiss ha₁ ha₂ hne

/-- Closing all the lines of a support: the linear map from the space of chord diagrams on a
support with lines to the space of chord diagrams on circles that sends the class of a family of
words to its class. -/
def SupportSpace.toCircles (L : Finset (Fin k)) : SupportSpace R k L →ₗ[R] Space R k :=
  (supportRelations R k L).liftQ (Finsupp.lift (Space R k) R (Fin k → List ℕ) (Space.ofWords R))
    (supportRelations_le_ker_lift_ofWords R L)

/-- Closing all the lines sends the class of a family of words to its class on circles. -/
theorem SupportSpace.toCircles_of (L : Finset (Fin k)) (w : Fin k → List ℕ) :
    SupportSpace.toCircles R L (SupportSpace.of R L w) = Space.ofWords R w := by
  show Finsupp.lift (Space R k) R (Fin k → List ℕ) (Space.ofWords R) (single w 1) = _
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]

/-- Closing all the lines sends the class of a Gauss code to the class of its diagram on
circles. -/
theorem SupportSpace.toCircles_of_isCode (L : Finset (Fin k)) {w : Fin k → List ℕ}
    (h : IsCode w) :
    SupportSpace.toCircles R L (SupportSpace.of R L w) = Space.of R (OnCircles.mk w h) := by
  rw [SupportSpace.toCircles_of, Space.ofWords_of_isCode R h]

/-- Closing all the lines is surjective. -/
theorem SupportSpace.toCircles_surjective (L : Finset (Fin k)) :
    Function.Surjective (SupportSpace.toCircles R (k := k) L) := by
  intro y
  obtain ⟨x, rfl⟩ := Space.mkQ_surjective R y
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add a b ha hb =>
    obtain ⟨x₁, h₁⟩ := ha
    obtain ⟨x₂, h₂⟩ := hb
    exact ⟨x₁ + x₂, by rw [map_add, map_add, h₁, h₂]⟩
  | single D r =>
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    refine ⟨r • SupportSpace.of R L w, ?_⟩
    rw [map_smul, SupportSpace.toCircles_of_isCode R L hw, Space.of_eq_mkQ, ← map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]

/-- On a support without lines, the class of a family of words depends only on the chord diagram
on circles of which the family is a Gauss code. -/
theorem SupportSpace.lift_of_mk {w : Fin k → List ℕ} (hw : IsCode w) :
    (OnCircles.mk w hw).lift (SupportSpace.of R (∅ : Finset (Fin k))) = SupportSpace.of R ∅ w := by
  refine OnCircles.lift_mk _ (fun w r _ => ?_) (fun w g _ hg => ?_) hw
  · exact SupportSpace.of_eq_of_isRotated R ∅ (fun c => ⟨r c, rfl⟩)
      fun c hc => absurd hc (Finset.notMem_empty c)
  · exact SupportSpace.of_map R ∅ w g fun c c' a b ha hb =>
      hg a (mem_flat.mpr ⟨c, ha⟩) b (mem_flat.mpr ⟨c', hb⟩)

/-- The four-term relations among chord diagrams on circles hold in the space of chord diagrams
on the support without lines. -/
theorem fourTerm_le_ker_lift_of :
    fourTerm R k ≤ LinearMap.ker (Finsupp.lift (SupportSpace R k ∅) R (OnCircles k)
      fun D => D.lift (SupportSpace.of R (∅ : Finset (Fin k)))) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp ha₁).1
  have hmiss : IsCodeMissing w b := IsCodeMissing.of_isCode_insertAt hi₁.le h₁
  simp only [map_sub, map_add, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
  rw [SupportSpace.lift_of_mk R h₁, SupportSpace.lift_of_mk R h₂, SupportSpace.lift_of_mk R h₃,
    SupportSpace.lift_of_mk R h₄]
  exact SupportSpace.fourTerm_relation R ∅ hmiss ha₁ ha₂ hne

/-- The linear map from the space of chord diagrams on circles to the space of chord diagrams on
the support without lines that sends the class of a diagram to the class of its Gauss codes. -/
def SupportSpace.ofCircles (k : ℕ) : Space R k →ₗ[R] SupportSpace R k ∅ :=
  (fourTerm R k).liftQ (Finsupp.lift (SupportSpace R k ∅) R (OnCircles k)
    fun D => D.lift (SupportSpace.of R (∅ : Finset (Fin k)))) (fourTerm_le_ker_lift_of R)

/-- The class of the diagram of a Gauss code goes to the class of the Gauss code. -/
theorem SupportSpace.ofCircles_of_mk {w : Fin k → List ℕ} (hw : IsCode w) :
    SupportSpace.ofCircles R k (Space.of R (OnCircles.mk w hw)) = SupportSpace.of R ∅ w := by
  show Finsupp.lift (SupportSpace R k ∅) R (OnCircles k)
    (fun D => D.lift (SupportSpace.of R (∅ : Finset (Fin k)))) (single (OnCircles.mk w hw) 1) = _
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
  exact SupportSpace.lift_of_mk R hw

/-- The space of chord diagrams on a support of `k` components without lines is the space of
chord diagrams on `k` circles: the linear equivalence that sends the class of a Gauss code to the
class of its diagram. -/
def SupportSpace.circlesEquiv (k : ℕ) : SupportSpace R k ∅ ≃ₗ[R] Space R k :=
  LinearEquiv.ofLinearMap (SupportSpace.toCircles R ∅) (SupportSpace.ofCircles R k)
    (Space.hom_ext fun D => by
      obtain ⟨w, hw, rfl⟩ := D.exists_mk
      rw [LinearMap.comp_apply, SupportSpace.ofCircles_of_mk R hw,
        SupportSpace.toCircles_of_isCode R ∅ hw, LinearMap.id_apply])
    (SupportSpace.hom_ext R fun w => by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      by_cases hw : IsCode w
      · rw [SupportSpace.toCircles_of_isCode R ∅ hw, SupportSpace.ofCircles_of_mk R hw]
      · rw [SupportSpace.of_eq_zero R ∅ hw, map_zero, map_zero])

/-- The equivalence sends the class of a Gauss code to the class of its diagram on circles. -/
theorem SupportSpace.circlesEquiv_of {w : Fin k → List ℕ} (hw : IsCode w) :
    SupportSpace.circlesEquiv R k (SupportSpace.of R ∅ w) = Space.of R (OnCircles.mk w hw) :=
  SupportSpace.toCircles_of_isCode R ∅ hw

end ChordDiagram

end
