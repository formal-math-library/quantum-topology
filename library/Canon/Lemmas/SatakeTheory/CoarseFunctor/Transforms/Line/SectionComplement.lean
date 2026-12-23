import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.BaseChange

/-!
# The complement of a section of the projective line

In the projective line over a ring the complement of a section in one chart is a translate of the
other chart, hence an affine line.

## Main results

* `SatakeTheory.Transforms.range_chart_shearMap`
-/

noncomputable section

universe u

open CategoryTheory HomogeneousLocalization MvPolynomial HomogeneousIdeal AlgebraicGeometry
  AlgebraicGeometry.projectiveLine

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SatakeTheory.Transforms

/-- An ideal that contains `X - a` contains the kernel of evaluation at `a`. -/
theorem ker_eval_le {A : Type u} [CommRing A] {a : A} {I : Ideal (MvPolynomial (Fin 1) A)}
    (h : X 0 - C a ∈ I) : RingHom.ker (eval fun _ : Fin 1 => a) ≤ I := by
  have key : ∀ r, r - C (eval (fun _ : Fin 1 => a) r) ∈ I := fun r => by
    induction r using MvPolynomial.induction_on with
    | C a => simp
    | add r s hr hs => simpa [map_add, add_sub_add_comm] using add_mem hr hs
    | mul_X r j hr =>
      rw [Subsingleton.elim j 0, map_mul, eval_X, map_mul]
      convert add_mem (I.mul_mem_right (X 0) hr)
        (I.mul_mem_left (C (eval (fun _ : Fin 1 => a) r)) h) using 1
      ring
  intro r hr
  simpa [RingHom.mem_ker.1 hr] using key r

/-- The complement of a section in a chart is a translate of the other chart. -/
theorem range_chart_shearMap {A : Type u} [CommRing A] (a : A) (i : Fin 2) :
    Set.range (chart A (i + 1) ≫ shearMap a i) =
      (Set.range (Spec.map (CommRingCat.ofHom (eval fun _ : Fin 1 => a)) ≫ chart A i))ᶜ := by
  let L : MvPolynomial (Fin 2) A := X (i + 1) - C a * X i
  have hL : L ∈ grading 1 A 1 :=
    sub_mem (coordinate_mem 1 A _) (isHomogeneous_C_mul_X a i)
  have hσ : shear a i L = X (i + 1) := by
    simp [L, map_sub, map_mul, shear_X_succ, shear_C, shear_X_self]
  ext z
  -- the range is the open where `L` does not vanish
  have hz : z ∈ Set.range (chart A (i + 1) ≫ shearMap a i) ↔
      z ∈ Proj.basicOpen (grading 1 A) L := by
    obtain ⟨w, rfl⟩ := (shearMap a i).homeomorph.surjective z
    change _ ↔ w ∈ Proj.basicOpen (grading 1 A) (shear a i L)
    rw [hσ, ← opensRange_chart]
    refine ⟨fun ⟨v, hv⟩ => ⟨v, (shearMap a i).homeomorph.injective hv⟩, ?_⟩
    rintro ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  -- in the chart around the section it is where `X - a` does not vanish
  have hpre : ∀ v, chart A i v ∈ Proj.basicOpen (grading 1 A) L ↔
      X 0 - C a ∉ v.asIdeal := fun v => by
    change (Spec.map (chartEquiv A i).symm.toCommRingCatIso.hom ≫
      Proj.awayι (grading 1 A) (X i) (coordinate_mem 1 A i) one_pos) v ∈
        Proj.basicOpen (grading 1 A) L ↔ _
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage]
    rw [Proj.awayι_preimage_basicOpen (grading 1 A) (coordinate_mem 1 A i) one_pos hL one_pos]
    have e : Away.isLocalizationElem (coordinate_mem 1 A i) hL =
        chartEquiv A i (X 0 - C a) := by
      refine HomogeneousLocalization.val_injective _ ?_
      rw [map_sub]
      simp [chartEquiv, chartHom, L, Away.isLocalizationElem, val_coordinateFraction,
        Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul, sub_mul]
      exact congrArg (· * _) (Localization.mk_one_eq_algebraMap _).symm
    change (chartEquiv A i).symm (Away.isLocalizationElem (coordinate_mem 1 A i) hL) ∉ v.asIdeal ↔
      _
    rw [e, RingEquiv.symm_apply_apply]
  rw [hz]
  refine ⟨?_, fun hne => ?_⟩
  · rintro h ⟨w, rfl⟩
    rw [Scheme.Hom.comp_apply, hpre] at h
    refine h ?_
    change eval (fun _ : Fin 1 => a) (X 0 - C a) ∈ w.asIdeal
    simp
  · by_contra h
    have hzi : z ∈ (chart A i).opensRange := by
      obtain ⟨w, rfl⟩ := (shearMap a i).homeomorph.surjective z
      have h' : w ∉ Proj.basicOpen (grading 1 A) (X (i + 1)) := by
        rw [← hσ]
        exact h
      rw [opensRange_chart]
      change w ∈ Proj.basicOpen (grading 1 A) (shear a i (X i))
      rw [shear_X_self]
      obtain ⟨m, hm⟩ := TopologicalSpace.Opens.mem_iSup.1
        ((iSup_opensRange_chart A).ge (Set.mem_univ w))
      rw [opensRange_chart] at hm
      obtain rfl | rfl : m = i ∨ m = i + 1 := by fin_cases i <;> fin_cases m <;> simp
      · exact hm
      · exact absurd hm h'
    obtain ⟨v, rfl⟩ := hzi
    rw [hpre, not_not] at h
    have hs : Function.Surjective (eval fun _ : Fin 1 => a) := fun r => ⟨C r, eval_C r⟩
    obtain ⟨w, hw⟩ := (range_comap_of_surjective _ _ hs).ge (ker_eval_le h)
    exact hne ⟨w, congrArg (chart A i) hw⟩

end SatakeTheory.Transforms

end
