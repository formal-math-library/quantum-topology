/-
The twists and the dimensions of the simple objects of the Verlinde category.
-/
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.AlcoveSines
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.VerlindeSL.ModularVer
import Canon.Lemmas.VerlindeSL.SkeinRelations

/-!
# The scalars of the simple objects of the Verlinde category

At `q = exp(π i / l)` and `c = exp(-π i / n l)` the twist on the object of a diagram `μ` is the
phase of its coordinates divided by that of the empty diagram, and its dimension is the product
of sines of `μ` divided by that of the empty diagram.

## Main results

* `QuantisationTheory.SkeinFunctor.twist_app_object`: the twist.
* `QuantisationTheory.SkeinFunctor.pairSines_mul_ribbonScalarDim_object`: the dimension.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl VerlindeSL Real
open FarTopology.ConformalBlocks

noncomputable section

namespace QuantisationTheory.SkeinFunctor

variable {q : ℂˣ} {n l : ℕ} {c : ℂ}
  {P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)}

/-- The coordinates of a diagram with `m` cells sum to `m` more than those of the empty one. -/
theorem sum_alcovePoint (hnl : n < l) (m : ℕ) (μ : Alc n l m) :
    ∑ i, alcovePoint n μ.1.1 i = m + ∑ i, Skein.rhoPoint n i := by
  induction m with
  | zero =>
    have h : ∀ i, μ.1.1.rowLen i = 0 := fun i => Nat.eq_zero_of_not_pos fun h => by
      have := YoungDiagram.mem_iff_lt_rowLen.2 h
      rw [YoungDiagram.eq_bot_of_card_eq_zero μ.1.2.1] at this
      exact YoungDiagram.notMem_bot _ this
    simp [alcovePoint, h]
  | succ m ih =>
    obtain ⟨ν, hν⟩ := Alc.exists_edge n l hnl m μ
    have hadd := YoungDiagram.isAddable_of_cells_eq_insert
      (YoungDiagram.newCell_notMem (Alc.covBy_of_edge hν))
      (YoungDiagram.cells_eq_insert_newCell _)
    rw [alcovePoint_of_cells_eq_insert hadd (YoungDiagram.cells_eq_insert_newCell _)
      (c := ⟨_, μ.fst_lt (YoungDiagram.newCell_mem (Alc.covBy_of_edge hν))⟩) rfl,
      Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase]
    have := (Finset.add_sum_erase Finset.univ
      (alcovePoint n ν.1.1) (Finset.mem_univ
        (⟨_, μ.fst_lt (YoungDiagram.newCell_mem (Alc.covBy_of_edge hν))⟩ : Fin n))).trans (ih ν)
    push_cast
    omega

/-- **The twist on the object of a diagram at `q = exp(π i / l)`, `c = exp(-π i / n l)`.** -/
theorem twist_app_object (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (hq : (q : ℂ) = Complex.exp (π * Complex.I / l))
    (hcx : c = Complex.exp (-(π * Complex.I) / (n * l))) (hc : c ^ n * (q : ℂ) = 1)
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    (m : ℕ) (μ : Alc n l m) :
    (Ver.twist hc).hom.app (P.T m μ) = (Skein.weightPhase l (alcovePoint n μ.1.1) /
      Skein.weightPhase l (Skein.rhoPoint n)) • 𝟙 (P.T m μ) := by
  let _ := Ver.braided hc
  have hT : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := (Ver q n).1)
  have := TensorCat.IsMultitensor.monoidalLinear (k := ℂ) (C := (Ver q n).1)
  have hθ := Ver.isTwist_twist hc
  induction m with
  | zero =>
    have h : alcovePoint n μ.1.1 = Skein.rhoPoint n := funext fun i => by
      have h0 : μ.1.1.rowLen i = 0 := Nat.eq_zero_of_not_pos fun h => by
        have := YoungDiagram.mem_iff_lt_rowLen.2 h
        rw [YoungDiagram.eq_bot_of_card_eq_zero μ.1.2.1] at this
        exact YoungDiagram.notMem_bot _ this
      simp [alcovePoint, h0]
    rw [h, div_self (by simp [Skein.weightPhase]), one_smul]
    obtain rfl := P.root_unique μ
    rw [← cancel_mono P.unitIso.hom]
    refine ((Ver.twist hc).hom.naturality P.unitIso.hom).symm.trans ?_
    rw [hθ.app_unit]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ m ih =>
    obtain ⟨ν, hν⟩ := Alc.exists_edge n l hnl m μ
    have hmono := Ver.doubleBraiding_comp_projR hn hl hnl hidem (c * (↑q⁻¹ : ℂ))
      (Ver.braiding_vectorObj hc (one_add_sq_ne_zero_of_orderOf hl (by omega))) hν
    have hprod : (Ver.twist hc).hom.app (P.T m ν ⊗ Ver.vectorObj q n) ≫ P.projR ν μ =
        P.projR ν μ ≫ (Ver.twist hc).hom.app (P.T (m + 1) μ) :=
      ((Ver.twist hc).hom.naturality (P.projR ν μ)).symm
    rw [hθ, ih ν, Ver.twist_app_vectorObj hc] at hprod
    have h2 := congrArg (fun z => P.inclR ν μ ≫ z) hprod
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.tensorHom_def, id_whiskerRight, whiskerLeft_id, Linear.smul_comp,
      Linear.comp_smul, Category.comp_id, Category.assoc, smul_smul] at h2
    rw [hmono, reassoc_of% P.inclR_projR ν μ hν] at h2
    simp only [Linear.comp_smul, smul_smul, P.inclR_projR ν μ hν] at h2
    rw [← h2]
    congr 1
    -- the step in the coordinates
    have hcov := Alc.covBy_of_edge hν
    have hadd := YoungDiagram.isAddable_of_cells_eq_insert
      (YoungDiagram.newCell_notMem hcov) (YoungDiagram.cells_eq_insert_newCell hcov)
    set r : Fin n := ⟨_, μ.fst_lt (YoungDiagram.newCell_mem hcov)⟩ with hr
    have hy := alcovePoint_of_cells_eq_insert hadd (YoungDiagram.cells_eq_insert_newCell hcov)
      (c := r) rfl
    set y := alcovePoint n ν.1.1 with hy0
    have hcont : (y r : ℂ) = (addedContent n ν μ : ℂ) + n - 1 := by
      have h : y r = addedContent n ν μ + n - 1 := by
        rw [addedContent_eq hν, hy0, alcovePoint, Skein.rhoPoint, hadd.snd_eq]
        simp only [hr]
        ring
      exact_mod_cast h
    have hsum : ∑ i, (y i : ℂ) = (m : ℂ) + (n : ℂ) * ((n : ℂ) - 1) / 2 := by
      have h : ∑ i, (y i : ℂ) = (m : ℂ) + ∑ i : Fin n, (((n : ℤ) - 1 - (i : ℕ) : ℤ) : ℂ) := by
        exact_mod_cast sum_alcovePoint hnl m ν
      rw [h]
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Skein.sum_id_fin]
      ring
    have hupd : ∀ g : ℤ → ℂ, ∑ i, g (Function.update y r (y r + 1) i) =
        ∑ i, g (y i) + (g (y r + 1) - g (y r)) := fun g => by
      simp only [Function.apply_update (fun _ => g), Finset.sum_update_of_mem (Finset.mem_univ r),
        Finset.sdiff_singleton_eq_erase]
      rw [← Finset.add_sum_erase Finset.univ (fun i => g (y i)) (Finset.mem_univ r)]
      ring
    rw [hy, hcx, Units.val_inv_eq_inv_val, hq, Skein.weightPhase, Skein.weightPhase,
      Skein.weightPhase, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_sub,
      ← Complex.exp_sub]
    simp only [← Complex.exp_add]
    congr 1
    rw [hupd fun a => (a : ℂ) ^ 2, hupd fun a => (a : ℂ)]
    push_cast
    rw [hcont, hsum]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    ring

/-- **The dimension of the object of a diagram at `q = exp(π i / l)`.** -/
theorem pairSines_mul_ribbonScalarDim_object {x : ℂˣ} (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l)
    (hnl : n < l) (hq : (q : ℂ) = Complex.exp (π * Complex.I / l))
    (hc : (x : ℂ) ^ n * (q : ℂ) = 1) [hR : RightRigidCategory (Ver q n).1]
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    {m : ℕ} (μ : Alc n l m) :
    letI := Ver.braided hc
    (Skein.pairSines l (Skein.rhoPoint n) : ℂ) *
        TensorCat.ribbonScalarDim ℂ (Ver.twist hc) (P.T m μ) =
      (Skein.pairSines l (alcovePoint n μ.1.1) : ℂ) := by
  classical
  let _ := Ver.braided hc
  have hT : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := (Ver q n).1)
  have := TensorCat.IsMultitensor.monoidalLinear (k := ℂ) (C := (Ver q n).1)
  have hθ := Ver.isTwist_twist hc
  have hu : Function.Bijective (algebraMap ℂ (End (𝟙_ (Ver q n).1))) := TensorCat.IsTensor.unit_end
  refine pairSines_mul_eq_of_sum_edge hn hnl
    (fun m μ => TensorCat.ribbonScalarDim ℂ (Ver.twist hc) (P.T m μ))
    (fun m μ => TensorCat.ribbonScalarDim_eq_of_iso ℂ _
      (Ver.nonempty_iso_addCol hn hl hnl hidem m μ).some) (fun m μ => ?_) (fun μ => ?_) μ
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hpow : ∀ j, 0 < j → j ≤ n' → (q ^ 2) ^ j ≠ 1 := fun j hj hjn h => by
      have := Nat.le_of_dvd hj (orderOf_dvd_of_pow_eq_one h)
      omega
    obtain ⟨hTR⟩ := nonempty_rigidCategory_tilting (q := q) (m := n') (by omega) hpow
    have hq2 : (q : ℂ) ^ 2 ≠ 1 := fun h => hpow 1 one_pos (by omega) (by
      rw [pow_one]; exact Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one]))
    have hX := Ver.ribbonDim_vectorObj hc hTR.toRightRigidCategory hR hq2
    set δ : ℂ := ((q : ℂ) ^ (n' + 1) - ((q : ℂ) ^ (n' + 1))⁻¹) / ((q : ℂ) - (↑q⁻¹ : ℂ))
    have htensor : TensorCat.endScalar ℂ
        (TensorCat.ribbonDim (Ver.twist hc) (P.T m μ ⊗ Ver.vectorObj q (n' + 1))) =
        δ * TensorCat.ribbonScalarDim ℂ (Ver.twist hc) (P.T m μ) := by
      rw [TensorCat.ribbonDim_tensor hθ, hX, TensorCat.ribbonScalarDim,
        ← TensorCat.endScalar_smul hu]
      exact congrArg (TensorCat.endScalar ℂ)
        ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg (δ • ·) (Category.comp_id _)))
    have hsum : TensorCat.endScalar ℂ
        (TensorCat.ribbonDim (Ver.twist hc) (P.T m μ ⊗ Ver.vectorObj q (n' + 1))) =
        ∑ ν, if Alc.edge (n' + 1) l m μ ν then
          TensorCat.ribbonScalarDim ℂ (Ver.twist hc) (P.T (m + 1) ν) else 0 := by
      rw [TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_sum_of_decomposition (Ver.twist hc)
        Finset.univ _ (P.projR μ) (P.inclR μ) (P.sum_projR_inclR μ),
        TensorCat.endScalar_sum hu]
      refine Finset.sum_congr rfl fun ν _ => ?_
      split_ifs with h
      · rw [Category.id_comp, P.inclR_projR μ ν h]
        rfl
      · rw [P.inclR_eq_zero μ ν h, Limits.zero_comp, TensorCat.ribbonTrace_zero,
          TensorCat.endScalar_zero]
    have hδ : (Real.sin (π / l) : ℂ) * δ = (Real.sin ((n' + 1 : ℕ) * (π / l)) : ℂ) := by
      have key : ∀ a : ℕ, (q : ℂ) ^ a - ((q : ℂ) ^ a)⁻¹ =
          2 * Complex.I * (Real.sin (a * (π / l)) : ℂ) := fun a => by
        rw [hq, ← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.ofReal_sin, Complex.sin]
        push_cast
        rw [show (a : ℂ) * (π * Complex.I / l) = (a : ℂ) * (π / l) * Complex.I by ring, neg_mul]
        linear_combination (Complex.exp ((a : ℂ) * (π / l) * Complex.I) -
          Complex.exp (-((a : ℂ) * (π / l) * Complex.I))) * Complex.I_mul_I
      have h1 := key 1
      rw [pow_one, Nat.cast_one, one_mul] at h1
      have hs : (Real.sin (π / l) : ℂ) ≠ 0 := by
        have hsl : (1 : ℝ) < l := by exact_mod_cast (by omega : 1 < l)
        exact Complex.ofReal_ne_zero.2
          (Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos hsl)).ne'
      simp only [δ]
      rw [key, Units.val_inv_eq_inv_val, h1,
        mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero), mul_div_cancel₀ _ hs]
    rw [← hsum, htensor, ← mul_assoc, hδ]
  · obtain rfl := P.root_unique μ
    rw [TensorCat.ribbonScalarDim_eq_of_iso ℂ _ P.unitIso]
    exact hθ.ribbonScalarDim_unit ℂ (TensorCat.id_ne_zero_of_bijective_algebraMap hu)

end QuantisationTheory.SkeinFunctor

end
