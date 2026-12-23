/-
The dimension given by a dagger.
-/
import Canon.Lemmas.FurtherNotions.TensorCat.CStarTensorOfFusion
import Canon.Lemmas.TensorCat.CStar.FPTrace
import Canon.Lemmas.TensorCat.CStar.PairingSum
import Canon.Lemmas.TensorCat.CStar.StandardPairing
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.Unitary
import Canon.Lemmas.TensorCat.UnitaryIso
import Canon.TensorCat.UnitaryDimension

/-!
# The dimension given by a dagger

* `TensorCat.isUnitaryDim_of_simple`: a normalised solution of the conjugate equations of a
  simple object with a simple conjugate gives its unitary dimension.
* `TensorCat.sum_comp_dagger_sum`: the squared norm of an orthogonal sum of solutions.
* `TensorCat.isUnitaryDim_iff`: in a C*-fusion category the unitary dimension is the
  Frobenius–Perron dimension.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- A normalised solution of the conjugate equations between simple objects is standard. -/
theorem isUnitaryDim_of_simple [IsCStarTensorCategory C] (hC : IsSimpleObject ℂ (𝟙_ C)) {X Y : C}
    (hX : IsSimpleObject ℂ X) (hY : IsSimpleObject ℂ Y) (P : ExactPairing X Y) {d : ℝ}
    (h1 : P.coevaluation' ≫ dagger P.coevaluation' = (d : ℂ) • 𝟙 (𝟙_ C))
    (h2 : dagger P.evaluation' ≫ P.evaluation' = (d : ℂ) • 𝟙 (𝟙_ C)) : IsUnitaryDim X d :=
  ⟨⟨inferInstance, hC⟩, Y, P, 1, fun _ => X, fun _ => Y, fun _ => 𝟙 X, fun _ => 𝟙 Y, fun _ => P,
    h1, h2, fun _ => ⟨hX, hY⟩, fun _ => by rw [dagger_id, Category.comp_id],
    fun i j h => absurd (Subsingleton.elim i j) h, by simp [dagger_id],
    fun _ => by rw [dagger_id, Category.comp_id], fun i j h => absurd (Subsingleton.elim i j) h,
    by simp [dagger_id], fun _ => h1.trans h2.symm, by simp⟩

variable [IsFusion ℂ C] [IsCStarFusion C]

/-- The squared norm of an orthogonal sum of morphisms out of the unit object is the sum of the
squared norms. -/
theorem sum_comp_dagger_sum {X Y : C} {ι : Type*} [Fintype ι] {S T : ι → C}
    (a : ∀ i, 𝟙_ C ⟶ S i ⊗ T i) (f : ∀ i, S i ⟶ X) (g : ∀ i, T i ⟶ Y) (c : ι → ℂ)
    (ha : ∀ i, a i ≫ dagger (a i) = c i • 𝟙 (𝟙_ C))
    (hf : ∀ i, f i ≫ dagger (f i) = 𝟙 (S i))
    (hf0 : ∀ i j, i ≠ j → f i ≫ dagger (f j) = 0)
    (hg : ∀ i, g i ≫ dagger (g i) = 𝟙 (T i)) :
    (∑ i, a i ≫ (f i ⊗ₘ g i)) ≫ dagger (∑ i, a i ≫ (f i ⊗ₘ g i)) =
      (∑ i, c i) • 𝟙 (𝟙_ C) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  rw [map_sum, Preadditive.sum_comp]
  simp only [Preadditive.comp_sum]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [dagger_comp, IsUnitaryFusion.dagger_tensorHom, Category.assoc,
      ← Category.assoc (f i ⊗ₘ g i), tensorHom_comp_tensorHom, hf, hg, id_tensorHom_id,
      Category.id_comp, ha]
  · intro j _ hj
    rw [dagger_comp, IsUnitaryFusion.dagger_tensorHom, Category.assoc,
      ← Category.assoc (f i ⊗ₘ g i), tensorHom_comp_tensorHom, hf0 i j hj.symm,
      MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.comp_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- A normalised solution of the conjugate equations of a simple object has the Frobenius–Perron
dimension as squared norm. -/
theorem eq_FPdim_of_normalized {S T : C} [Simple S] (P : ExactPairing S T) {c : ℂ}
    (h1 : P.coevaluation' ≫ dagger P.coevaluation' = c • 𝟙 (𝟙_ C))
    (h2 : dagger P.evaluation' ≫ P.evaluation' = c • 𝟙 (𝟙_ C)) : c = (FPdim S : ℂ) := by
  classical
  have := IsFusion.simple_unit ℂ C
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso S
  obtain ⟨u, hu⟩ := exists_unitary_iso_of_isCStarPositive (IsCStarFusion.cstarPositive (C := C)) e
  have hu' : dagger u.inv = u.hom := by rw [← hu, dagger_dagger]
  let P' : ExactPairing (SimpleClass.mk S).out T := letI := P; exactPairingCongrLeft u
  have g1 : P'.coevaluation' ≫ dagger P'.coevaluation' = c • 𝟙 (𝟙_ C) := by
    show (P.coevaluation' ≫ u.inv ▷ T) ≫ dagger (P.coevaluation' ≫ u.inv ▷ T) = _
    rw [dagger_comp, IsUnitaryFusion.dagger_whiskerRight, hu', Category.assoc,
      ← Category.assoc (u.inv ▷ T), inv_hom_whiskerRight, Category.id_comp, h1]
  have g2 : dagger P'.evaluation' ≫ P'.evaluation' = c • 𝟙 (𝟙_ C) := by
    show dagger (T ◁ u.hom ≫ P.evaluation') ≫ T ◁ u.hom ≫ P.evaluation' = _
    rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, hu, Category.assoc,
      ← Category.assoc (T ◁ u.inv), whiskerLeft_inv_hom, Category.id_comp, h2]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, c = (r : ℂ) := by
    refine ⟨c.re, (Complex.conj_eq_iff_re.1 ?_).symm⟩
    refine smul_id_injective ℂ (id_nonzero (𝟙_ C)) ?_
    show starRingEnd ℂ c • 𝟙 (𝟙_ C) = c • 𝟙 (𝟙_ C)
    calc starRingEnd ℂ c • 𝟙 (𝟙_ C) = dagger (c • 𝟙 (𝟙_ C)) := by rw [dagger_smul, dagger_id]
      _ = c • 𝟙 (𝟙_ C) := by rw [← h1, dagger_comp, dagger_dagger]
  subst hr
  have hfam : ∀ j : SimpleClass C, ∃ (Y : C) (p : ExactPairing j.out Y) (w : ℝ),
      p.coevaluation' ≫ dagger p.coevaluation' = (w : ℂ) • 𝟙 (𝟙_ C) ∧
      dagger p.evaluation' ≫ p.evaluation' = (w : ℂ) • 𝟙 (𝟙_ C) ∧
      (j = SimpleClass.mk S → w = r) := by
    intro j
    by_cases hj : j = SimpleClass.mk S
    · subst hj
      exact ⟨T, P', r, g1, g2, fun _ => rfl⟩
    · obtain ⟨i', q, w, -, hq1, hq2⟩ := exists_simpleClass_exactPairing_normalized j
      exact ⟨_, q, w, hq1, hq2, fun h => absurd h hj⟩
  choose Y p w hη hε hw using hfam
  rw [← hw _ rfl, ← FPdim_out_eq_of_exactPairing Y p w hη hε, FrobeniusPerron.FPdim_eq_of_iso e]

omit [IsCStarFusion C] in
/-- The Frobenius–Perron dimension is additive in an isometric decomposition. -/
theorem FPdim_eq_sum_of_isometries {X : C} {ι : Type*} [Fintype ι] {S : ι → C}
    (w : ∀ i, S i ⟶ X) (hw : ∀ i, w i ≫ dagger (w i) = 𝟙 (S i))
    (hsum : ∑ i, dagger (w i) ≫ w i = 𝟙 X) : (FPdim X : ℂ) = ∑ i, (FPdim (S i) : ℂ) := by
  rw [← fpTrace_id, ← hsum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fpTrace_comp_comm, hw, fpTrace_id]

/-- In a C*-fusion category the unitary dimension is the Frobenius–Perron dimension. -/
theorem isUnitaryDim_iff {X : C} {d : ℝ} : IsUnitaryDim X d ↔ d = FPdim X := by
  have := IsFusion.simple_unit ℂ C
  constructor
  · rintro ⟨-, Y, P, n, S, T, w, v, Q, -, hε, hsimple, hw, -, hws, hv, hv0, -, hQ, hP⟩
    have hval : ∀ i, dagger (Q i).evaluation' ≫ dagger (dagger (Q i).evaluation') =
        (FPdim (S i) : ℂ) • 𝟙 (𝟙_ C) := by
      intro i
      have := (isSimpleObject_iff_simple_of_isSemisimple ℂ (S i)).1 (hsimple i).1
      obtain ⟨c, hc⟩ : ∃ c : ℂ, (Q i).coevaluation' ≫ dagger (Q i).coevaluation' = c • 𝟙 (𝟙_ C) :=
        ⟨_, (endScalar_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C)) _).symm⟩
      rw [dagger_dagger, ← hQ i, hc, eq_FPdim_of_normalized (Q i) hc ((hQ i).symm.trans hc)]
    have h := sum_comp_dagger_sum (fun i => dagger (Q i).evaluation') v w _ hval hv hv0 hw
    rw [← hP, dagger_dagger, hε, ← FPdim_eq_sum_of_isometries w hw hws] at h
    exact Complex.ofReal_injective (smul_id_injective ℂ (id_nonzero (𝟙_ C)) h)
  · rintro rfl
    classical
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    choose dc Q c _ hη hε using exists_simpleClass_exactPairing_normalized (C := C)
    have hc : ∀ i, (c i : ℂ) = (FPdim i.out : ℂ) := fun i =>
      eq_FPdim_of_normalized (Q i) (hη i) (hε i)
    obtain ⟨d⟩ := nonempty_isometricDecomposition X
    obtain ⟨Y, u, hu1, hu0, hu⟩ := exists_isometries_of_simpleClass fun j : d.J => dc (d.cls j)
    let _ : ∀ j : d.J, ExactPairing (d.cls j).out (dc (d.cls j)).out := fun j => Q (d.cls j)
    let P : ExactPairing X Y := exactPairingOfSum (T := fun j : d.J => (d.cls j).out)
      (T' := fun j : d.J => (dc (d.cls j)).out) d.v (fun j => dagger (d.v j)) u
      (fun j => dagger (u j)) d.comp_dagger_self d.comp_dagger_of_ne d.sum_dagger_comp hu1 hu0 hu
    let e := (Fintype.equivFin d.J).symm
    have hdim : ∑ j, (c (d.cls j) : ℂ) = (FPdim X : ℂ) := by
      rw [FPdim_eq_sum_of_isometries d.v d.comp_dagger_self d.sum_dagger_comp]
      exact Finset.sum_congr rfl fun j _ => hc _
    have hev : dagger P.evaluation' =
        ∑ j, dagger (Q (d.cls j)).evaluation' ≫ (u j ⊗ₘ d.v j) := by
      show dagger (sumEvaluation (fun j => dagger (d.v j)) (fun j => dagger (u j))) = _
      rw [sumEvaluation, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dagger_comp, IsUnitaryFusion.dagger_tensorHom, dagger_dagger, dagger_dagger]
      rfl
    refine ⟨⟨FurtherNotions.isCStarTensorCategory_of_isCStarFusion C, IsFusion.unit_end⟩, Y, P,
      Fintype.card d.J, fun i => (d.cls (e i)).out,
      fun i => (dc (d.cls (e i))).out, fun i => d.v (e i), fun i => u (e i),
      fun i => Q (d.cls (e i)), ?_, ?_, fun i => ⟨bijective_algebraMap_end_of_simple' _,
        bijective_algebraMap_end_of_simple' _⟩,
      fun i => d.comp_dagger_self _, fun i j h => d.comp_dagger_of_ne _ _ (e.injective.ne h),
      (e.sum_comp fun j => dagger (d.v j) ≫ d.v j).trans d.sum_dagger_comp, fun i => hu1 _,
      fun i j h => hu0 _ _ (e.injective.ne h),
      (e.sum_comp fun j => dagger (u j) ≫ u j).trans hu,
      fun i => (hη _).trans (hε _).symm, hev.trans (e.sum_comp _).symm⟩
    · rw [← hdim]
      exact sum_comp_dagger_sum (fun j => (Q (d.cls j)).coevaluation') d.v u _
        (fun j => hη _) d.comp_dagger_self d.comp_dagger_of_ne hu1
    · rw [← hdim, ← dagger_dagger P.evaluation']
      rw [hev, dagger_dagger (∑ j, _)]
      exact sum_comp_dagger_sum (fun j => dagger (Q (d.cls j)).evaluation') u d.v _
        (fun j => by rw [dagger_dagger]; exact hε _) hu1 hu0 d.comp_dagger_self

end TensorCat
