/-
Diffeomorphisms of a finite-dimensional real vector space with positive Jacobian determinant are
smoothly isotopic to the identity.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Canon.Lemmas.Analysis.Hadamard

/-!
# Smooth isotopies of orientation-preserving diffeomorphisms of a vector space

Let `f` be a smooth homeomorphism of a finite-dimensional real normed space `E`, for instance the
plane `ℂ`, with smooth inverse, whose Jacobian determinant is positive everywhere.  Then `f` is
joined to the identity by a family `F t`, `t ∈ ℝ`, of homeomorphisms of the same kind, with
`(t, x) ↦ F t x` smooth:

* a translation moves `f 0` to the origin;
* the radial family `x ↦ t⁻¹ • f (t • x)`, which by Hadamard's lemma extends smoothly across
  `t = 0`, joins `f` to its differential at the origin (`Surface.Plane.exists_radial_family`);
* a linear endomorphism of positive determinant is joined to the identity through such
  endomorphisms (`Surface.Plane.exists_linear_family`): its matrix is a product of transvections
  and of a diagonal matrix of positive determinant, each of which is joined to the identity
  matrix through matrices of positive determinant, a pair of negative diagonal entries being the
  square of a quarter turn, itself a product of three transvections
  (`Surface.Plane.induction_on_det_pos`, `Surface.Plane.exists_matrix_path`).

## Main results

* `Surface.Plane.exists_smooth_isotopy_refl`: the statement above.  For the plane it says that
  the mapping class group is trivial; in general, that the diffeomorphisms of `E` with positive
  Jacobian determinant are those that a smooth ambient isotopy reaches from the identity.
* `Surface.Plane.exists_smooth_isotopy_refl_of_map_zero`: the same for diffeomorphisms fixing
  the origin, through diffeomorphisms fixing the origin: the mapping class group of the plane
  with one marked point is trivial.
* `Surface.Plane.exists_matrix_path`: the real square matrices of positive determinant form a
  smoothly path-connected set.
-/

open scoped Topology ContDiff
open Filter Set Matrix

namespace Surface.Plane

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The square of the quarter turn in the plane of two coordinates, a product of three
transvections, is the diagonal matrix that changes the sign of these two coordinates. -/
theorem transvection_quarter_turn_sq {i j : ι} (hij : i ≠ j) :
    (transvection i j (-1 : ℝ) * transvection j i 1 * transvection i j (-1)) *
      (transvection i j (-1 : ℝ) * transvection j i 1 * transvection i j (-1)) =
      diagonal fun l => if l = i ∨ l = j then (-1 : ℝ) else 1 := by
  have hji : j ≠ i := hij.symm
  have e1 : single i j (-1 : ℝ) = -single i j 1 := by
    rw [← single_neg]
  have hW : transvection i j (-1 : ℝ) * transvection j i 1 * transvection i j (-1) =
      1 - single i i 1 - single j j 1 + single j i 1 - single i j 1 := by
    simp only [transvection, e1, add_mul, mul_add, one_mul, mul_one, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hji, neg_mul, mul_neg, neg_zero, add_zero]
    abel
  rw [hW]
  have h2 : (1 - single i i (1 : ℝ) - single j j 1 + single j i 1 - single i j 1) *
      (1 - single i i (1 : ℝ) - single j j 1 + single j i 1 - single i j 1) =
      1 - (2 : ℝ) • single i i (1 : ℝ) - (2 : ℝ) • single j j 1 := by
    simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hji, single_mul_single_of_ne _ _ _ _ hij,
      add_zero, sub_zero, two_smul]
    abel
  rw [h2]
  ext a b
  simp only [Matrix.sub_apply, one_apply, Matrix.smul_apply, single_apply, diagonal_apply,
    smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    by_cases hai : a = i
    · subst hai
      simp [hij, hji]
      ring
    · by_cases haj : a = j
      · subst haj
        simp [hij, hji]
        ring
      · simp [hai, haj, Ne.symm hai, Ne.symm haj]
  · have h1 : ¬ (i = a ∧ i = b) := fun h => hab (h.1.symm.trans h.2)
    have h2 : ¬ (j = a ∧ j = b) := fun h => hab (h.1.symm.trans h.2)
    simp [hab, h1, h2]

/-- Induction on real square matrices of positive determinant: a property that holds for the
transvections and for the diagonal matrices with positive entries, and for the product of two
matrices of positive determinant that have it, holds for every matrix of positive determinant.
(A pair of negative diagonal entries is the square of a quarter turn, a product of
transvections.) -/
theorem induction_on_det_pos {P : Matrix ι ι ℝ → Prop}
    (hmul : ∀ A B : Matrix ι ι ℝ, 0 < A.det → 0 < B.det → P A → P B → P (A * B))
    (htransvection : ∀ i j : ι, i ≠ j → ∀ c : ℝ, P (transvection i j c))
    (hdiagonal : ∀ D : ι → ℝ, (∀ i, 0 < D i) → P (diagonal D))
    {M : Matrix ι ι ℝ} (hM : 0 < M.det) : P M := by
  have hdt : ∀ i j : ι, i ≠ j → ∀ c : ℝ, 0 < (transvection i j c).det := fun i j hij c => by
    rw [det_transvection_of_ne _ _ hij]
    exact one_pos
  -- products of transvections
  have hprod : ∀ T : List (TransvectionStruct ι ℝ), P (T.map TransvectionStruct.toMatrix).prod := by
    intro T
    induction T with
    | nil =>
      have h := hdiagonal (fun _ => 1) fun _ => one_pos
      rwa [diagonal_one] at h
    | cons t T ih =>
      rw [List.map_cons, List.prod_cons]
      refine hmul _ _ (hdt _ _ t.hij t.c) ?_ (htransvection _ _ t.hij t.c) ih
      rw [TransvectionStruct.det_toMatrix_prod]
      exact one_pos
  -- the change of sign of two coordinates
  have hpair : ∀ i j : ι, i ≠ j →
      P (diagonal fun l => if l = i ∨ l = j then (-1 : ℝ) else 1) ∧
        (diagonal fun l => if l = i ∨ l = j then (-1 : ℝ) else 1).det = 1 := by
    intro i j hij
    rw [← transvection_quarter_turn_sq hij]
    have hW : P (transvection i j (-1 : ℝ) * transvection j i 1 * transvection i j (-1)) :=
      hmul _ _ (by rw [det_mul]; exact mul_pos (hdt _ _ hij _) (hdt _ _ hij.symm _))
        (hdt _ _ hij _)
        (hmul _ _ (hdt _ _ hij _) (hdt _ _ hij.symm _) (htransvection _ _ hij _)
          (htransvection _ _ hij.symm _)) (htransvection _ _ hij _)
    have hdW :
        (transvection i j (-1 : ℝ) * transvection j i 1 * transvection i j (-1)).det = 1 := by
      simp only [det_mul, det_transvection_of_ne _ _ hij, det_transvection_of_ne _ _ hij.symm,
        mul_one]
    refine ⟨hmul _ _ (by rw [hdW]; exact one_pos) (by rw [hdW]; exact one_pos) hW hW, ?_⟩
    rw [det_mul, hdW, mul_one]
  -- diagonal matrices of positive determinant, by induction on the number of negative entries
  have hdiag : ∀ k : ℕ, ∀ D : ι → ℝ, 0 < ∏ i, D i →
      (Finset.univ.filter fun i => D i < 0).card = k → P (diagonal D) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih => ?_
    intro D hD hk
    have hne : ∀ i, D i ≠ 0 := fun i => (Finset.prod_ne_zero_iff.1 hD.ne') i (Finset.mem_univ i)
    by_cases hneg : ∃ i, D i < 0
    · obtain ⟨i, hi⟩ := hneg
      obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ D j < 0 := by
        by_contra hcon
        push Not at hcon
        have h1 : 0 ≤ ∏ x ∈ Finset.univ.erase i, D x :=
          Finset.prod_nonneg fun x hx => hcon x (Finset.ne_of_mem_erase hx)
        have h2 : D i * ∏ x ∈ Finset.univ.erase i, D x = ∏ x, D x :=
          Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i)
        have h3 : D i * ∏ x ∈ Finset.univ.erase i, D x ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hi.le h1
        linarith
      have hij : i ≠ j := hji.symm
      set ν : ι → ℝ := fun l => if l = i ∨ l = j then (-1 : ℝ) else 1 with hν
      have hνν : ∀ l, ν l * ν l = 1 := by
        intro l
        simp only [hν]
        split_ifs <;> norm_num
      have hDeq : diagonal D = diagonal (fun l => D l * ν l) * diagonal ν := by
        rw [diagonal_mul_diagonal]
        congr 1
        funext l
        rw [mul_assoc, hνν, mul_one]
      have hprodν : ∏ l, D l * ν l = ∏ l, D l := by
        have h1 : (diagonal D).det = (diagonal fun l => D l * ν l).det * (diagonal ν).det := by
          rw [hDeq, det_mul]
        rw [(hpair i j hij).2, mul_one, det_diagonal, det_diagonal] at h1
        exact h1.symm
      have hsub : (Finset.univ.filter fun l => D l * ν l < 0) ⊂
          Finset.univ.filter fun l => D l < 0 := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨i, by simpa using hi, ?_⟩
          have : ν i = -1 := by simp [hν]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, this, not_lt]
          linarith
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
          by_cases hl' : l = i ∨ l = j
          · rcases hl' with rfl | rfl
            · exact hi
            · exact hj
          · have : ν l = 1 := by simp [hν, hl']
            rw [this, mul_one] at hl
            exact hl
      have h' := ih _ (by rw [← hk]; exact Finset.card_lt_card hsub) (fun l => D l * ν l)
        (by rw [hprodν]; exact hD) rfl
      rw [hDeq]
      refine hmul _ _ ?_ ?_ h' (hpair i j hij).1
      · rw [det_diagonal, hprodν]
        exact hD
      · rw [(hpair i j hij).2]
        exact one_pos
    · push Not at hneg
      exact hdiagonal D fun i => lt_of_le_of_ne (hneg i) (hne i).symm
  obtain ⟨T, T', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hdet : ∏ i, D i = ((T.map TransvectionStruct.toMatrix).prod * diagonal D *
      (T'.map TransvectionStruct.toMatrix).prod).det := by
    simp [det_mul, TransvectionStruct.det_toMatrix_prod]
  have hD : 0 < ∏ i, D i := by
    rw [hdet]
    exact hM
  refine hmul _ _ ?_ ?_ (hmul _ _ ?_ ?_ (hprod T) (hdiag _ D hD rfl)) (hprod T')
  · rw [det_mul, TransvectionStruct.det_toMatrix_prod, one_mul, det_diagonal]
    exact hD
  · rw [TransvectionStruct.det_toMatrix_prod]
    exact one_pos
  · rw [TransvectionStruct.det_toMatrix_prod]
    exact one_pos
  · rw [det_diagonal]
    exact hD

/-- A real square matrix of positive determinant is joined to the identity matrix by a smooth
path of matrices of positive determinant, parametrised by the real line: the group of such
matrices is connected. -/
theorem exists_matrix_path {M : Matrix ι ι ℝ} (hM : 0 < M.det) :
    ∃ G : ℝ → Matrix ι ι ℝ, (∀ i j, ContDiff ℝ ∞ fun u => G u i j) ∧ (∀ u, 0 < (G u).det) ∧
      G 0 = M ∧ G 1 = 1 := by
  refine induction_on_det_pos (P := fun M => ∃ G : ℝ → Matrix ι ι ℝ,
    (∀ i j, ContDiff ℝ ∞ fun u => G u i j) ∧ (∀ u, 0 < (G u).det) ∧ G 0 = M ∧ G 1 = 1)
    ?_ ?_ ?_ hM
  · rintro A B - - ⟨G, hG, hGd, rfl, hG1⟩ ⟨H, hH, hHd, rfl, hH1⟩
    refine ⟨fun u => G u * H u, fun i j => ?_, fun u => ?_, rfl, ?_⟩
    · simp only [Matrix.mul_apply]
      exact ContDiff.sum fun k _ => (hG i k).mul (hH k j)
    · rw [det_mul]
      exact mul_pos (hGd u) (hHd u)
    · simp only [hG1, hH1, mul_one]
  · intro i j hij c
    refine ⟨fun u => transvection i j ((1 - u) * c), fun k l => ?_, fun u => ?_, by simp,
      by simp⟩
    · simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      refine contDiff_const.add ?_
      split_ifs
      · exact (contDiff_const.sub contDiff_id).mul contDiff_const
      · exact contDiff_const
    · rw [det_transvection_of_ne _ _ hij]
      exact one_pos
  · intro D hD
    refine ⟨fun u => diagonal fun i => Real.exp ((1 - u) * Real.log (D i)), fun k l => ?_,
      fun u => ?_, ?_, ?_⟩
    · simp only [Matrix.diagonal_apply]
      split_ifs
      · exact Real.contDiff_exp.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)
      · exact contDiff_const
    · rw [det_diagonal]
      exact Finset.prod_pos fun i _ => Real.exp_pos _
    · simp only [sub_zero, one_mul, Real.exp_log (hD _)]
    · simp

end Matrix

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The composite of two diffeomorphisms with positive Jacobian determinants is one. -/
theorem contDiff_det_pos_trans {f g : E ≃ₜ E}
    (hf : ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      ∀ x, 0 < LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E))
    (hg : ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm ∧
      ∀ x, 0 < LinearMap.det (fderiv ℝ g x : E →ₗ[ℝ] E)) :
    ContDiff ℝ ∞ (f.trans g) ∧ ContDiff ℝ ∞ (f.trans g).symm ∧
      ∀ x, 0 < LinearMap.det (fderiv ℝ (f.trans g) x : E →ₗ[ℝ] E) := by
  refine ⟨hg.1.comp hf.1, hf.2.1.comp hg.2.1, fun x => ?_⟩
  have h : fderiv ℝ (f.trans g) x = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) :=
    fderiv_comp x ((hg.1.differentiable (by simp)) _) ((hf.1.differentiable (by simp)) _)
  rw [h, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos (hg.2.2 _) (hf.2.2 _)

/-- The inverse of a diffeomorphism with positive Jacobian determinant is one. -/
theorem contDiff_det_pos_symm {f : E ≃ₜ E}
    (hf : ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      ∀ x, 0 < LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E)) :
    ContDiff ℝ ∞ f.symm ∧ ContDiff ℝ ∞ f.symm.symm ∧
      ∀ x, 0 < LinearMap.det (fderiv ℝ f.symm x : E →ₗ[ℝ] E) := by
  refine ⟨hf.2.1, hf.1, fun x => ?_⟩
  have h : fderiv ℝ (f ∘ f.symm) x = (fderiv ℝ f (f.symm x)).comp (fderiv ℝ f.symm x) :=
    fderiv_comp x ((hf.1.differentiable (by simp)) _) ((hf.2.1.differentiable (by simp)) _)
  have hid : (f ∘ f.symm : E → E) = id := funext f.apply_symm_apply
  rw [hid, fderiv_id] at h
  have h2 : LinearMap.det ((fderiv ℝ f (f.symm x)) : E →ₗ[ℝ] E) *
      LinearMap.det ((fderiv ℝ f.symm x) : E →ₗ[ℝ] E) = 1 := by
    rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, ← h]
    simp
  have h3 : 0 < LinearMap.det ((fderiv ℝ f (f.symm x)) : E →ₗ[ℝ] E) *
      LinearMap.det ((fderiv ℝ f.symm x) : E →ₗ[ℝ] E) := by rw [h2]; exact one_pos
  exact (pos_iff_pos_of_mul_pos h3).1 (hf.2.2 _)

/-- A linear automorphism with positive determinant is a diffeomorphism with positive Jacobian
determinant. -/
theorem contDiff_det_pos_of_linear (L : E ≃L[ℝ] E)
    (hL : 0 < LinearMap.det ((L : E →L[ℝ] E) : E →ₗ[ℝ] E)) :
    ContDiff ℝ ∞ L.toHomeomorph ∧ ContDiff ℝ ∞ L.toHomeomorph.symm ∧
      ∀ x, 0 < LinearMap.det (fderiv ℝ L.toHomeomorph x : E →ₗ[ℝ] E) := by
  refine ⟨L.contDiff, L.symm.contDiff, fun x => ?_⟩
  have : fderiv ℝ (L.toHomeomorph : E → E) x = (L : E →L[ℝ] E) := L.fderiv
  rw [this]
  exact hL

/-- The radial family of a diffeomorphism `f` fixing the origin: a smooth family of
diffeomorphisms `R t`, `t ∈ ℝ`, with `R t x = t⁻¹ • f (t • x)` for `t ≠ 0`, which at time `0` is
the differential of `f` at the origin and at time `1` is `f`. -/
theorem exists_radial_family [FiniteDimensional ℝ E] {f : E ≃ₜ E}
    (hf : ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      ∀ x, 0 < LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E)) (h0 : f 0 = 0) :
    ∃ R : ℝ → E ≃ₜ E,
      (∀ t, (ContDiff ℝ ∞ (R t) ∧ ContDiff ℝ ∞ (R t).symm ∧
        ∀ x, 0 < LinearMap.det (fderiv ℝ (R t) x : E →ₗ[ℝ] E)) ∧ R t 0 = 0) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => R p.1 p.2) ∧ (∀ x, R 0 x = fderiv ℝ f 0 x) ∧ R 1 = f := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨hf1, hf2, hf3⟩ := hf
  have hfd : Differentiable ℝ f := hf1.differentiable (by simp)
  set L : E ≃L[ℝ] E := (fderiv ℝ f 0).toContinuousLinearEquivOfDetNeZero (hf3 0).ne' with hL
  have hLapp : ∀ x, L x = fderiv ℝ f 0 x := fun x => rfl
  have hLcoe : (L : E →L[ℝ] E) = fderiv ℝ f 0 :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  let R : ℝ → E ≃ₜ E := fun t => if h : t = 0 then L.toHomeomorph else
    ((Homeomorph.smulOfNeZero t h).trans f).trans (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero h))
  have hR0 : R 0 = L.toHomeomorph := by simp [R]
  have hRne : ∀ t (h : t ≠ 0), R t = ((Homeomorph.smulOfNeZero t h).trans f).trans
      (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero h)) := fun t h => by simp [R, h]
  have hRapp : ∀ t, t ≠ 0 → ∀ x, R t x = t⁻¹ • f (t • x) := by
    intro t h x
    rw [hRne t h]
    rfl
  refine ⟨R, fun t => ?_, ?_, fun x => ?_, ?_⟩
  · by_cases h : t = 0
    · subst h
      rw [hR0]
      refine ⟨contDiff_det_pos_of_linear L ?_, by simp⟩
      rw [hLcoe]
      exact hf3 0
    · rw [hRne t h]
      refine ⟨⟨?_, ?_, fun x => ?_⟩, ?_⟩
      · change ContDiff ℝ ∞ fun x => t⁻¹ • f (t • x)
        exact (hf1.comp (contDiff_const_smul t)).const_smul t⁻¹
      · change ContDiff ℝ ∞ fun x => t⁻¹ • f.symm ((t⁻¹)⁻¹ • x)
        exact (hf2.comp (contDiff_const_smul _)).const_smul t⁻¹
      · have h1 : HasFDerivAt (fun x => t⁻¹ • f (t • x))
            (t⁻¹ • (fderiv ℝ f (t • x)).comp (t • ContinuousLinearMap.id ℝ E)) x :=
          (((hfd (t • x)).hasFDerivAt).comp x
            ((hasFDerivAt_id x).const_smul t)).const_smul t⁻¹
        have h2 : t⁻¹ • (fderiv ℝ f (t • x)).comp (t • ContinuousLinearMap.id ℝ E) =
            fderiv ℝ f (t • x) := by
          ext v
          simp [smul_smul, inv_mul_cancel₀ h]
        rw [h2] at h1
        change 0 < LinearMap.det (fderiv ℝ (fun x => t⁻¹ • f (t • x)) x : E →ₗ[ℝ] E)
        rw [h1.fderiv]
        exact hf3 _
      · change t⁻¹ • f (t • (0 : E)) = 0
        simp [h0]
  · have heq : (fun p : ℝ × E => R p.1 p.2) =
        fun p : ℝ × E => Hadamard.meanFDeriv f (p.1 • p.2) p.2 := by
      funext p
      by_cases h : p.1 = 0
      · rw [h, hR0, zero_smul, Hadamard.meanFDeriv_zero]
        rfl
      · rw [hRapp _ h, Hadamard.meanFDeriv_smul_apply hf1 h0 h]
    rw [heq]
    exact Hadamard.contDiff_meanFDeriv_smul_apply hf1
  · rw [hR0]
    rfl
  · ext x
    rw [hRapp 1 one_ne_zero]
    simp

/-- A linear endomorphism of positive determinant of a finite-dimensional real normed space is
joined to the identity by a smooth family of endomorphisms of positive determinant, parametrised
by the real line. -/
theorem exists_linear_family [FiniteDimensional ℝ E] (L : E →L[ℝ] E)
    (hL : 0 < LinearMap.det (L : E →ₗ[ℝ] E)) :
    ∃ A : ℝ → E →L[ℝ] E, (∀ t, 0 < LinearMap.det (A t : E →ₗ[ℝ] E)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => A p.1 p.2) ∧ A 0 = L ∧ A 1 = ContinuousLinearMap.id ℝ E := by
  classical
  let b := Module.finBasis ℝ E
  have hM : 0 < (LinearMap.toMatrix b b (L : E →ₗ[ℝ] E)).det := by
    rw [LinearMap.det_toMatrix]
    exact hL
  obtain ⟨G, hG, hGd, hG0, hG1⟩ := exists_matrix_path hM
  refine ⟨fun t => LinearMap.toContinuousLinearMap (Matrix.toLin b b (G t)),
    fun t => ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin]
    exact hGd t
  · have hrepr : ∀ k, ContDiff ℝ ∞ fun p : ℝ × E => b.repr p.2 k := fun k =>
      (LinearMap.toContinuousLinearMap (b.coord k)).contDiff.comp contDiff_snd
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin_apply, Matrix.mulVec,
      dotProduct]
    exact ContDiff.sum fun j _ => (ContDiff.sum fun k _ =>
      ((hG j k).comp contDiff_fst).mul (hrepr k)).smul contDiff_const
  · apply ContinuousLinearMap.coe_injective
    rw [LinearMap.coe_toContinuousLinearMap, hG0, Matrix.toLin_toMatrix]
  · apply ContinuousLinearMap.coe_injective
    rw [LinearMap.coe_toContinuousLinearMap, hG1, Matrix.toLin_one]
    rfl

/-- A diffeomorphism of a finite-dimensional real normed space with positive Jacobian determinant
that fixes the origin is smoothly isotopic to the identity through such diffeomorphisms. -/
theorem exists_smooth_isotopy_refl_of_map_zero [FiniteDimensional ℝ E] (f : E ≃ₜ E)
    (h1 : ContDiff ℝ ∞ f) (h2 : ContDiff ℝ ∞ f.symm)
    (h3 : ∀ z, 0 < LinearMap.det (fderiv ℝ f z : E →ₗ[ℝ] E)) (h0 : f 0 = 0) :
    ∃ F : ℝ → E ≃ₜ E,
      (∀ t, ContDiff ℝ ∞ (F t) ∧ ContDiff ℝ ∞ (F t).symm ∧
        (∀ z, 0 < LinearMap.det (fderiv ℝ (F t) z : E →ₗ[ℝ] E)) ∧ F t 0 = 0) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => F p.1 p.2) ∧ F 0 = f ∧ F 1 = Homeomorph.refl E := by
  obtain ⟨R, hR, hRs, hR0, hR1⟩ := exists_radial_family ⟨h1, h2, h3⟩ h0
  obtain ⟨A, hA, hAs, hA0, hA1⟩ := exists_linear_family (fderiv ℝ f 0) (h3 0)
  set L : E ≃L[ℝ] E := (fderiv ℝ f 0).toContinuousLinearEquivOfDetNeZero (h3 0).ne' with hL
  have hLcoe : (L : E →L[ℝ] E) = fderiv ℝ f 0 :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  have hLapp : ∀ z, L z = fderiv ℝ f 0 z := fun z => rfl
  have hLpos : ContDiff ℝ ∞ L.toHomeomorph ∧ ContDiff ℝ ∞ L.toHomeomorph.symm ∧
      ∀ x, 0 < LinearMap.det (fderiv ℝ L.toHomeomorph x : E →ₗ[ℝ] E) :=
    contDiff_det_pos_of_linear L (by rw [hLcoe]; exact h3 0)
  let Ae : ℝ → E ≃L[ℝ] E := fun t => (A t).toContinuousLinearEquivOfDetNeZero (hA t).ne'
  have hAe : ∀ t z, Ae t z = A t z := fun t z => rfl
  have hAepos : ∀ t, ContDiff ℝ ∞ (Ae t).toHomeomorph ∧ ContDiff ℝ ∞ (Ae t).toHomeomorph.symm ∧
      ∀ x, 0 < LinearMap.det (fderiv ℝ (Ae t).toHomeomorph x : E →ₗ[ℝ] E) := by
    intro t
    refine contDiff_det_pos_of_linear (Ae t) ?_
    have : ((Ae t : E ≃L[ℝ] E) : E →L[ℝ] E) = A t :=
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
    rw [this]
    exact hA t
  refine ⟨fun t => ((R (1 - t)).trans L.toHomeomorph.symm).trans (Ae t).toHomeomorph,
    fun t => ?_, ?_, ?_, ?_⟩
  · obtain ⟨h4, h5, h6⟩ := contDiff_det_pos_trans
      (contDiff_det_pos_trans (hR (1 - t)).1 (contDiff_det_pos_symm hLpos)) (hAepos t)
    refine ⟨h4, h5, h6, ?_⟩
    change Ae t (L.symm (R (1 - t) 0)) = 0
    rw [(hR (1 - t)).2]
    simp
  · change ContDiff ℝ ∞ fun p : ℝ × E => A p.1 (L.symm (R (1 - p.1) p.2))
    have h4 : ContDiff ℝ ∞ fun p : ℝ × E => L.symm (R (1 - p.1) p.2) :=
      L.symm.contDiff.comp (hRs.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
    exact hAs.comp (contDiff_fst.prodMk h4)
  · ext z
    change Ae 0 (L.symm (R (1 - 0) z)) = f z
    rw [sub_zero, hR1, hAe, hA0, ← hLapp, L.apply_symm_apply]
  · ext z
    change Ae 1 (L.symm (R (1 - 1) z)) = z
    rw [sub_self, hR0, hAe, hA1, ← hLapp, L.symm_apply_apply]
    rfl

/-- A diffeomorphism of a finite-dimensional real normed space with positive Jacobian determinant
is smoothly isotopic to the identity through such diffeomorphisms. -/
theorem exists_smooth_isotopy_refl [FiniteDimensional ℝ E] (f : E ≃ₜ E) (h1 : ContDiff ℝ ∞ f)
    (h2 : ContDiff ℝ ∞ f.symm) (h3 : ∀ z, 0 < LinearMap.det (fderiv ℝ f z : E →ₗ[ℝ] E)) :
    ∃ F : ℝ → E ≃ₜ E,
      (∀ t, ContDiff ℝ ∞ (F t) ∧ ContDiff ℝ ∞ (F t).symm ∧
        ∀ z, 0 < LinearMap.det (fderiv ℝ (F t) z : E →ₗ[ℝ] E)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => F p.1 p.2) ∧ F 0 = f ∧ F 1 = Homeomorph.refl E := by
  have hstage : ∀ c : E, ContDiff ℝ ∞ (f.trans (Homeomorph.addRight c)) ∧
      ContDiff ℝ ∞ (f.trans (Homeomorph.addRight c)).symm ∧
      ∀ x, 0 < LinearMap.det (fderiv ℝ (f.trans (Homeomorph.addRight c)) x : E →ₗ[ℝ] E) := by
    intro c
    refine ⟨?_, ?_, fun x => ?_⟩
    · change ContDiff ℝ ∞ fun x => f x + c
      exact h1.add contDiff_const
    · change ContDiff ℝ ∞ fun x => f.symm (x + -c)
      exact h2.comp (contDiff_id.add contDiff_const)
    · change 0 < LinearMap.det (fderiv ℝ (fun x => f x + c) x : E →ₗ[ℝ] E)
      rw [fderiv_add_const]
      exact h3 x
  set f₁ : E ≃ₜ E := f.trans (Homeomorph.addRight (-f 0)) with hf₁
  have hf₁0 : f₁ 0 = 0 := by simp [hf₁]
  obtain ⟨G, hG, hGs, hG0, hG1⟩ := exists_smooth_isotopy_refl_of_map_zero f₁ (hstage _).1
    (hstage _).2.1 (hstage _).2.2 hf₁0
  refine ⟨fun t => ((f.trans (Homeomorph.addRight (-(t • f 0)))).trans f₁.symm).trans (G t),
    fun t => ?_, ?_, ?_, ?_⟩
  · exact contDiff_det_pos_trans
      (contDiff_det_pos_trans (hstage _) (contDiff_det_pos_symm (hstage _)))
      ⟨(hG t).1, (hG t).2.1, (hG t).2.2.1⟩
  · change ContDiff ℝ ∞ fun p : ℝ × E => G p.1 (f₁.symm (f p.2 + -(p.1 • f 0)))
    have h4 : ContDiff ℝ ∞ fun p : ℝ × E => f₁.symm (f p.2 + -(p.1 • f 0)) :=
      (hstage _).2.1.comp ((h1.comp contDiff_snd).add (contDiff_fst.smul contDiff_const).neg)
    exact hGs.comp (contDiff_fst.prodMk h4)
  · ext z
    change G 0 (f₁.symm (f z + -((0 : ℝ) • f 0))) = f z
    rw [hG0, zero_smul, neg_zero, add_zero, hf₁]
    simp
  · ext z
    change G 1 (f₁.symm (f z + -((1 : ℝ) • f 0))) = z
    rw [hG1, one_smul]
    change f₁.symm (f₁ z) = z
    exact f₁.symm_apply_apply z

end General

end Surface.Plane
