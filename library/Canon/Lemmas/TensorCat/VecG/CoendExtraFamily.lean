/-
Families into the coend with one more basis vector.
-/
import Canon.Lemmas.TensorCat.CoendRightDual
import Canon.Lemmas.TensorCat.VecG.CoendTranspose

/-!
# A universal family that is not dinatural

* `TensorCat.VecG.coendExtraLeg`: the legs of the coend, into the coend with one more basis
  vector `e`, plus `dim X` times the evaluation on `e`.
* `TensorCat.VecG.exists_not_dinatural_coendExtraLeg`: they are not dinatural.
* `TensorCat.VecG.universal_coendExtraLeg`: every dinatural family is `h ∘ i'` for exactly
  one morphism `h`.
-/

universe u

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ}

/-- The legs of the coend followed by the inclusion, plus `dim X` times the evaluation on the
extra basis vector. -/
def coendExtraLeg (X : VecG k ω) : (Xᘁ : VecG k ω) ⊗ X ⟶ coendExtra k ω :=
  rightCoendLeg coendι X ≫ coendExtraIncl +
    (Fintype.card X.ι : k) • (ε_ X (Xᘁ : VecG k ω) ≫ coendExtraJunk)

/-- The enlarged legs project to the legs of the coend. -/
theorem coendExtraLeg_comp_proj (X : VecG k ω) :
    coendExtraLeg X ≫ coendExtraProj = rightCoendLeg coendι X := by
  rw [coendExtraLeg, Preadditive.add_comp, Category.assoc, Linear.smul_comp, Category.assoc,
    coendExtraIncl_comp_proj, coendExtraJunk_comp_proj, CategoryTheory.Limits.comp_zero,
    smul_zero, add_zero, Category.comp_id]

/-- A composite out of the enlarged legs, in its two parts. -/
theorem coendExtraLeg_comp {Z : VecG k ω} (t : coendExtra k ω ⟶ Z) (X : VecG k ω) :
    coendExtraLeg X ≫ t = rightCoendLeg coendι X ≫ coendExtraIncl ≫ t +
      (Fintype.card X.ι : k) • (ε_ X (Xᘁ : VecG k ω) ≫ coendExtraJunk ≫ t) := by
  rw [coendExtraLeg, Preadditive.add_comp, Linear.smul_comp, Category.assoc, Category.assoc]

variable (k ω) in
/-- The morphism from a line of degree `1` to a plane of degree `1`. -/
private abbrev planeIncl :
    single k ω ((Obj.of k ω (Fin 2) fun _ => 1).deg (0 : Fin 2)) ⟶
      Obj.of k ω (Fin 2) fun _ => 1 :=
  basisIncl (Obj.of k ω (Fin 2) fun _ => 1) (0 : Fin 2)

omit [Fintype G] [DecidableEq G] in
/-- If `dim X` times the evaluation followed by `c` is dinatural, then `c = 0`. -/
theorem eq_zero_of_dinatural_card_evaluation {Z : VecG k ω} (c : 𝟙_ (VecG k ω) ⟶ Z)
    (hd : ∀ ⦃X Y : VecG k ω⦄ (f : X ⟶ Y),
      (fᘁ) ▷ X ≫ ((Fintype.card X.ι : k) • (ε_ X (Xᘁ : VecG k ω) ≫ c)) =
        (Yᘁ : VecG k ω) ◁ f ≫ ((Fintype.card Y.ι : k) • (ε_ Y (Yᘁ : VecG k ω) ≫ c))) :
    c = 0 := by
  have h := hd (planeIncl k ω)
  rw [Linear.comp_smul, Linear.comp_smul, ← Category.assoc,
    rightAdjointMate_comp_evaluation, Category.assoc] at h
  change ((Fintype.card PUnit : ℕ) : k) • _ = ((Fintype.card (Fin 2) : ℕ) : k) • _ at h
  rw [Fintype.card_punit, Fintype.card_fin, Nat.cast_one, one_smul, Nat.cast_ofNat,
    two_smul, left_eq_add] at h
  apply hom_ext
  rintro ⟨⟩ z
  have h1 := congrArg
    (fun φ => mat φ (((0 : Fin 2), PUnit.unit) : Fin 2 × PUnit) z) h
  rw [mat_zero_apply, mat_comp_apply] at h1
  change ∑ q : Fin 2 × Fin 2,
    mat ((Obj.of k ω (Fin 2) fun _ => 1)ᘁ ◁ planeIncl k ω) ((0 : Fin 2), PUnit.unit) q *
      mat (ev (Obj.of k ω (Fin 2) fun _ => 1) ≫ c) q z = 0 at h1
  rw [Finset.sum_eq_single ((0 : Fin 2), (0 : Fin 2))] at h1
  · rw [mat_whiskerLeft, if_pos rfl, mat_basisIncl, if_pos rfl, one_mul, mat_comp_apply] at h1
    change ∑ _u : PUnit, mat (ev (Obj.of k ω (Fin 2) fun _ => 1))
      ((0 : Fin 2), (0 : Fin 2)) PUnit.unit * mat c PUnit.unit z = 0 at h1
    rw [Fintype.sum_unique, mat_ev, if_pos rfl] at h1
    rw [mat_zero_apply]
    exact (Units.mul_right_eq_zero _).1 h1
  · rintro ⟨a, b⟩ _ hne
    rw [mat_whiskerLeft, mat_basisIncl]
    by_cases h2 : (0 : Fin 2) = a
    · by_cases h3 : b = (0 : Fin 2)
      · exact absurd (Prod.ext h2.symm h3) hne
      · simp [h3]
    · simp [h2]
  · intro hh
    exact absurd (Finset.mem_univ _) hh

/-- The legs `coendExtraLeg` are not dinatural. -/
theorem exists_not_dinatural_coendExtraLeg [Nontrivial k] :
    ∃ (X Y : VecG k ω) (f : X ⟶ Y),
      (fᘁ) ▷ X ≫ coendExtraLeg X ≠ (Yᘁ : VecG k ω) ◁ f ≫ coendExtraLeg Y := by
  by_contra hall
  push Not at hall
  have h : coendExtraJunk (k := k) (ω := ω) = 0 := by
    refine eq_zero_of_dinatural_card_evaluation _ fun X Y f => ?_
    have e := hall X Y f
    rw [coendExtraLeg, coendExtraLeg, Preadditive.comp_add, Preadditive.comp_add,
      reassoc_of% (isDualCoend_coendObj.rightCoendLeg_universal.1 f),
      add_right_inj] at e
    exact e
  have h1 := coendExtraJunk_comp_coord (k := k) (ω := ω)
  rw [h, CategoryTheory.Limits.zero_comp] at h1
  have h2 := congrArg (fun φ => mat φ PUnit.unit PUnit.unit) h1
  rw [mat_id_apply_self] at h2
  exact zero_ne_one h2

/-- Every dinatural family is `h ∘ i'` for exactly one morphism `h`. -/
theorem universal_coendExtraLeg {Z : VecG k ω}
    (g : ∀ X : VecG k ω, (Xᘁ : VecG k ω) ⊗ X ⟶ Z)
    (hg : ∀ ⦃X Y : VecG k ω⦄ (f : X ⟶ Y), (fᘁ) ▷ X ≫ g X = (Yᘁ : VecG k ω) ◁ f ≫ g Y) :
    ∃! h : coendExtra k ω ⟶ Z, ∀ X : VecG k ω, coendExtraLeg X ≫ h = g X := by
  obtain ⟨hdin, huniv⟩ := (isDualCoend_coendObj (k := k) (ω := ω)).rightCoendLeg_universal
  obtain ⟨h₀, hh₀, hu⟩ := huniv g hg
  refine ⟨coendExtraProj ≫ h₀, fun X => ?_, fun t ht => ?_⟩
  · rw [← Category.assoc, coendExtraLeg_comp_proj, hh₀]
  · have hjunk : coendExtraJunk ≫ t = 0 := by
      refine eq_zero_of_dinatural_card_evaluation _ fun X Y f => ?_
      have e := hg f
      rw [← ht X, ← ht Y, coendExtraLeg_comp, coendExtraLeg_comp, Preadditive.comp_add,
        Preadditive.comp_add, reassoc_of% (hdin f), add_right_inj] at e
      exact e
    have hincl : coendExtraIncl ≫ t = h₀ := by
      refine hu _ fun X => ?_
      rw [← ht X, coendExtraLeg_comp, hjunk, CategoryTheory.Limits.comp_zero, smul_zero,
        add_zero]
    rw [← hincl, ← Category.assoc]
    conv_lhs => rw [← Category.id_comp t, ← coendExtra_decomposition, Preadditive.add_comp,
      Category.assoc coendExtraCoord, hjunk, CategoryTheory.Limits.comp_zero, add_zero]

end VecG

end TensorCat
