import Canon.CategoryTheory.Monoidal.Rigid.Tensor.DistinguishedObject.ExistsUnique
import Canon.Lemmas.ModifiedTrace.ProjectiveTrace
import Canon.Lemmas.TensorCat.DualCoendMul
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.VecG.CoendHopf
import Canon.Lemmas.TensorCat.VecG.CoendModels
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.TensorCat.CoendHopfPairing.HopfCoend

/-!
# Integrals, cointegrals and traces of graded vector spaces

For a finite abelian group `G` and an abelian 3-cocycle with trivial associator the coend of graded
vector spaces is the group algebra.  Its integrals are the multiples of the sum of all `e_g`, and
its cointegrals are the multiples of the coefficient of `e_1`.

* `TensorCat.VecG.isHopfCoend_coendHopfObj`: the group algebra is the coend.
* `TensorCat.VecG.isTwoSidedIntegral_iff_mat`, `TensorCat.VecG.isTwoSidedCointegral_iff_mat`: the
  integrals and the cointegrals.
* `TensorCat.VecG.isRightTrace_of_eq_trace`: the multiples of the trace are modified traces.
* `TensorCat.VecG.exists_section_of_cover`: a form on the component of a cover of the unit.
-/

namespace TensorCat.VecG

open CategoryTheory MonoidalCategory groupCohomology
open mulAbelianCocycles₃ (toCocycle)

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ}

/-- The group algebra is the coend with its Hopf algebra structure. -/
theorem isHopfCoend_coendHopfObj (h1 : ∀ a b c, ζ.1.1 a b c = 1) :
    letI := coendHopfObj ζ h1 1
    IsHopfCoend (coendObj k (toCocycle ζ)) coendι :=
  letI := coendHopfObj ζ h1 1
  ⟨⟨isDualCoend_coendObj, coendι_comp_diagComul ζ h1⟩,
    ⟨isDualCoend_coendObj, coendι_comp_sumCounit ζ h1⟩,
    (isDualCoendMul_iff_LM _).2 (tensorHom_coendι_comp_shiftMul ζ h1)⟩

/-- The integrals of the group algebra are the multiples of the sum of all `e_g`. -/
theorem isTwoSidedIntegral_iff_mat (h1 : ∀ a b c, ζ.1.1 a b c = 1)
    (Λ : 𝟙_ _ ⟶ coendObj k (toCocycle ζ)) :
    IsTwoSidedIntegral (shiftMul ζ 1) (sumCounit ζ) Λ ↔
      ∀ g : G, mat Λ PUnit.unit g = mat Λ PUnit.unit (1 : G) := by
  have hm : ∀ a b x : G, mat (shiftMul ζ 1) (a, b) x = if a * b = x then (1 : k) else 0 :=
    fun a b x => by rw [shiftMul, mat_smap, inv_one, mul_one]
  have hl : ∀ h x : G, mat ((λ_ _).inv ≫ Λ ▷ _ ≫ shiftMul ζ 1) h x =
      mat Λ PUnit.unit (x * h⁻¹) := fun h x => by
    rw [leftUnitor_inv_eq, mat_mono_comp, mat_comp_apply]
    change _ * ∑ p : G × G, mat (Λ ▷ coendObj k (toCocycle ζ)) (PUnit.unit, h) p *
      mat (shiftMul ζ 1) p x = _
    rw [Finset.sum_eq_single (x * h⁻¹, h)]
    · rw [mat_whiskerRight, if_pos rfl, hm, inv_mul_cancel_right, if_pos rfl]
      simp [cocycle_eq_one ζ h1]
    · rintro ⟨a, b⟩ _ hab
      rw [mat_whiskerRight, hm]
      by_cases hb : h = b
      · subst hb
        have hx : ¬ a * h = x := fun e => hab (by rw [← e, mul_inv_cancel_right])
        rw [if_neg hx, mul_zero]
      · rw [if_neg hb, zero_mul]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  have hr : ∀ h x : G, mat ((ρ_ _).inv ≫ _ ◁ Λ ≫ shiftMul ζ 1) h x =
      mat Λ PUnit.unit (x * h⁻¹) := fun h x => by
    rw [rightUnitor_inv_eq, mat_mono_comp, mat_comp_apply]
    change _ * ∑ p : G × G, mat (coendObj k (toCocycle ζ) ◁ Λ) (h, PUnit.unit) p *
      mat (shiftMul ζ 1) p x = _
    rw [Finset.sum_eq_single (h, x * h⁻¹)]
    · rw [mat_whiskerLeft, if_pos rfl, hm, mul_comm h, inv_mul_cancel_right, if_pos rfl]
      simp [cocycle_eq_one ζ h1]
    · rintro ⟨a, b⟩ _ hab
      rw [mat_whiskerLeft, hm]
      by_cases hb : h = a
      · subst hb
        have hx : ¬ h * b = x := fun e => hab (by rw [← e, mul_comm h, mul_inv_cancel_right])
        rw [if_neg hx, mul_zero]
      · rw [if_neg hb, zero_mul]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  have hε : ∀ h x : G, mat (sumCounit ζ ≫ Λ) h x = mat Λ PUnit.unit x := fun h x => by
    rw [sumCounit, mat_smap_comp, one_mul]
  constructor
  · intro h g
    have e := congrArg (fun φ => mat φ g g) h.1
    simp only [hl, hε, mul_inv_cancel] at e
    exact e.symm
  · intro h
    constructor <;> apply hom_ext <;> intro g x
    · exact (hl g x).trans ((h _).trans ((h x).symm.trans (hε g x).symm))
    · exact (hr g x).trans ((h _).trans ((h x).symm.trans (hε g x).symm))

/-- A form on the group algebra is given by its values on the `e_g`. -/
theorem eq_smap_of_form (l : coendObj k (toCocycle ζ) ⟶ 𝟙_ _) :
    l = smap (fun _ => PUnit.unit) (fun g : G => mat l g PUnit.unit) fun _ _ => rfl := by
  apply hom_ext
  intro g u
  rw [mat_smap]
  exact (if_pos rfl).symm

/-- A form on the group algebra is a cointegral exactly when it vanishes on all `e_g` with
`g ≠ 1`. -/
theorem isTwoSidedCointegral_iff_mat (h1 : ∀ a b c, ζ.1.1 a b c = 1)
    (l : coendObj k (toCocycle ζ) ⟶ 𝟙_ _) :
    IsTwoSidedCointegral (diagComul ζ) (shiftOne ζ 1) l ↔
      ∀ g : G, g ≠ 1 → mat l g PUnit.unit = 0 := by
  obtain ⟨f, rfl⟩ : ∃ f : G → k, l = smap (fun _ => PUnit.unit) f fun _ _ => rfl :=
    ⟨_, eq_smap_of_form l⟩
  have hl : diagComul ζ ≫ smap (fun _ => PUnit.unit) f (fun _ _ => rfl) ▷ _ ≫ (λ_ _).hom =
      smap (Y := coendObj k (toCocycle ζ)) (fun g : G => g) f fun _ _ => rfl := by
    rw [diagComul, smap_whiskerRight, leftUnitor_hom_eq, mono_eq_smap, smap_comp, smap_comp]
    exact smap_congr (fun g => by simp [cocycle_eq_one ζ h1]) fun _ _ => rfl
  have hr : diagComul ζ ≫ _ ◁ smap (fun _ => PUnit.unit) f (fun _ _ => rfl) ≫ (ρ_ _).hom =
      smap (Y := coendObj k (toCocycle ζ)) (fun g : G => g) f fun _ _ => rfl := by
    rw [diagComul, whiskerLeft_smap, rightUnitor_hom_eq, mono_eq_smap, smap_comp, smap_comp]
    exact smap_congr (fun g => by simp [cocycle_eq_one ζ h1]) fun _ _ => rfl
  rw [IsTwoSidedCointegral, hl, hr, and_self, shiftOne, smap_comp]
  refine ⟨fun h g hg => ?_, fun h => smap_congr (fun g => (mul_one _).symm) fun g hg => ?_⟩
  · have e := congrArg (fun φ => mat φ g g) h
    simp only [mat_smap, if_neg (Ne.symm hg)] at e
    rw [mat_smap]
    exact e
  · by_contra hne
    have e := h g hne
    rw [mat_smap] at e
    exact hg ((if_pos rfl).symm.trans e)

variable (ζ) in
/-- The form on the group algebra with the value `x` at `e_1` and zero at the other `e_g`. -/
noncomputable def coeffForm (x : k) : coendObj k (toCocycle ζ) ⟶ 𝟙_ _ :=
  smap (fun _ => PUnit.unit) (fun g : G => if g = 1 then x else 0) fun _ _ => rfl

/-- The values of the form. -/
theorem mat_coeffForm (x : k) (g : G) : mat (coeffForm ζ x) g PUnit.unit = if g = 1 then x else 0 :=
  (mat_smap ..).trans (if_pos rfl)

/-- The form is a cointegral. -/
theorem isTwoSidedCointegral_coeffForm (h1 : ∀ a b c, ζ.1.1 a b c = 1) (x : k) :
    IsTwoSidedCointegral (diagComul ζ) (shiftOne ζ 1) (coeffForm ζ x) :=
  (isTwoSidedCointegral_iff_mat h1 _).2 fun g hg => (mat_coeffForm x g).trans (if_neg hg)

/-- The value of a form on an element of the group algebra. -/
theorem comp_form (Λ : 𝟙_ _ ⟶ coendObj k (toCocycle ζ)) (l : coendObj k (toCocycle ζ) ⟶ 𝟙_ _) :
    Λ ≫ l = (∑ g : G, mat Λ PUnit.unit g * mat l g PUnit.unit) • 𝟙 _ := by
  apply hom_ext
  intro u v
  rw [mat_comp_apply, mat_smul, Matrix.smul_apply, mat_id_apply]
  exact (mul_one _).symm.trans (congrArg (_ * ·) (if_pos rfl).symm)

/-- The value of the form on an element of the group algebra. -/
theorem comp_coeffForm (Λ : 𝟙_ _ ⟶ coendObj k (toCocycle ζ)) (x : k) :
    Λ ≫ coeffForm ζ x = (mat Λ PUnit.unit (1 : G) * x) • 𝟙 _ := by
  rw [comp_form, Finset.sum_eq_single 1]
  · rw [mat_coeffForm, if_pos rfl]
  · intro g _ hg
    rw [mat_coeffForm, if_neg hg, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype G] [DecidableEq G] in
variable (ζ) in
/-- The multiple `c` of the trace of matrices, on the projective objects. -/
noncomputable def scaledTrace (c : k) :
    ∀ P : (isProjective (VecG k (toCocycle ζ))).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k :=
  fun P =>
    { toFun := fun f => c * (mat f).trace
      map_add' := fun f g => by rw [mat_add, Matrix.trace_add, mul_add]
      map_smul' := fun a f => by
        rw [mat_smul, Matrix.trace_smul, smul_eq_mul, mul_left_comm]
        rfl }

omit [Fintype G] [DecidableEq G] in
/-- The multiples of the trace are modified traces on the projective objects. -/
theorem isRightTrace_of_eq_trace (c : k)
    {t : ∀ P : (isProjective (VecG k (toCocycle ζ))).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ∀ P (f : P.obj ⟶ P.obj), t P f = c * (mat f).trace) :
    ModifiedTrace.IsRightTrace (twist ζ) (isProjective _) t :=
  ⟨isRibbon_twist ζ, ModifiedTrace.isIdeal_isProjective,
    fun P Q f g => by rw [ht, ht, mat_comp, mat_comp, Matrix.trace_mul_comm],
    fun P W h f => by
      rw [ht, ht, ← mat_ribbonTrace_twist ζ f PUnit.unit PUnit.unit,
        ← mat_ribbonTrace_twist ζ _ PUnit.unit PUnit.unit,
        ribbonTrace_eq_ribbonTrace_rightPartialTrace (isRibbon_twist ζ).1]
      rfl⟩

omit [Fintype G] [DecidableEq G] in
/-- A projective cover of the unit is an isomorphism. -/
theorem exists_inverse_of_cover [Finite G] {P : VecG k (toCocycle ζ)} {p : P ⟶ 𝟙_ _}
    (hp : IsUniversalProjectiveCover p) : ∃ h : 𝟙_ _ ⟶ P, h ≫ p = 𝟙 _ ∧ p ≫ h = 𝟙 _ := by
  have := projective_of_isSemisimple_of_isLocallyFinite k (𝟙_ (VecG k (toCocycle ζ)))
  obtain ⟨h, _, hh⟩ := hp.exists_epi_fac (𝟙 _) inferInstance inferInstance
  exact ⟨h, hh, (cancel_epi h).1 (by rw [reassoc_of% hh, Category.comp_id])⟩

/-- On the component of the unit object a form is its value at `e_1` times the evaluation. -/
theorem coendι_unit_comp (h1 : ∀ a b c, ζ.1.1 a b c = 1)
    (l : coendObj k (toCocycle ζ) ⟶ 𝟙_ _) :
    coendι (𝟙_ _) ≫ l = mat l (1 : G) PUnit.unit • evL (𝟙_ _) := by
  classical
  apply hom_ext
  rintro ⟨a, b⟩ u
  rw [coendι_eq_smap, mat_smap_comp, mat_smul, Matrix.smul_apply]
  refine Eq.trans ?_ (congrArg (_ • ·) (mat_evL_of_trivial ζ h1 (𝟙_ _) a b u)).symm
  exact ((congrArg (· * _) (if_pos rfl)).trans (one_mul _)).trans
    ((mul_one _).symm.trans (congrArg (_ * ·) (if_pos rfl).symm))

/-- On the component of a projective cover `p : P ⟶ 𝟙` a form is the evaluation of an endomorphism
`η ∘ p`, whose trace is the value of the form at `e_1`. -/
theorem exists_section_of_cover (h1 : ∀ a b c, ζ.1.1 a b c = 1)
    (l : coendObj k (toCocycle ζ) ⟶ 𝟙_ _) {P : VecG k (toCocycle ζ)} {p : P ⟶ 𝟙_ _}
    (hp : IsUniversalProjectiveCover p) :
    ∃ η : 𝟙_ _ ⟶ P, coendι P ≫ l = (p ≫ η) ▷ (ᘁP : VecG k (toCocycle ζ)) ≫
        ε_ (ᘁP : VecG k (toCocycle ζ)) P ∧
      (mat (p ≫ η)).trace = mat l (1 : G) PUnit.unit := by
  obtain ⟨h, hh, hh'⟩ := exists_inverse_of_cover hp
  have : IsIso h := ⟨p, hh, hh'⟩
  refine ⟨mat l (1 : G) PUnit.unit • h, ?_, ?_⟩
  · have hd : h ▷ (ᘁP : VecG k (toCocycle ζ)) ≫ coendι P = _ ◁ (ᘁh) ≫ coendι (𝟙_ _) :=
      isDualCoend_coendObj.1 h
    rw [← cancel_epi (h ▷ (ᘁP : VecG k (toCocycle ζ))), reassoc_of% hd, coendι_unit_comp h1,
      Linear.comp_smul, Linear.comp_smul, hh', MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, id_whiskerRight, Category.id_comp]
    exact congrArg (_ • ·) (leftAdjointMate_comp_evaluation h)
  · rw [mat_comp, Matrix.trace_mul_comm, ← mat_comp, Linear.smul_comp, hh, mat_smul, mat_id,
      Matrix.trace_smul, Matrix.trace_one]
    exact (congrArg (_ * ·) Nat.cast_one).trans (mul_one _)

end TensorCat.VecG
