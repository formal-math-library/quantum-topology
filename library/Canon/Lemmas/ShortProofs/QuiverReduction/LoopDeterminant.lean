/-
The product of the determinants of the loops of a quiver.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.ChartStability
import Canon.QuantumGroup.QuantumQuiver.Reduction

/-!
# The determinants of the loops

Let `δ` be the function on `M_fr(Q, d)°` which is the product of the determinants of the matrices of
the loops.  It is invariant, and the chart from `O(M_fr(Q, d)°)` to `FramedCoordinateRing` is the
localisation at `δ`.

## Main results

* `ShortProofs.QuiverReduction.loopDeterminant_mem`: `δ` is invariant.
* `ShortProofs.QuiverReduction.exists_locusChart_eq`: every function is a fraction with a power of
  `δ` as its denominator.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

namespace ShortProofs.QuiverReduction

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ}

/-- At a loop the matrices `A`, `D` and the inverses of their determinants come from any ring where
the matrices `X`, `1 + X Y` of the chart are invertible. -/
theorem exists_map_eq_loop {B T : Type*} [CommRing B] [CommRing T] (ψ : T →+* B) {r c : Q.I₀}
    (h : r = c) {A : Matrix (Fin (d r)) (Fin (d c)) B} {D : Matrix (Fin (d c)) (Fin (d r)) B}
    (hA : IsUnit (A.submatrix id (Fin.cast (congrArg d h))).det)
    (hD : IsUnit (D.submatrix id (Fin.cast (congrArg d h.symm))).det)
    {X : Matrix (Fin (d r)) (Fin (d c)) T} {Y : Matrix (Fin (d c)) (Fin (d r)) T}
    (hX : X.map ψ = chartFst h D) (hY : Y.map ψ = chartSnd h A D)
    (uX : IsUnit (X.submatrix id (Fin.cast (congrArg d h))).det) (uXY : IsUnit (1 + X * Y).det) :
    ((∃ N : Matrix (Fin (d r)) (Fin (d c)) T, N.map ψ = A) ∧
      ∃ N : Matrix (Fin (d c)) (Fin (d r)) T, N.map ψ = D) ∧
      (∃ t, ψ t * (A.submatrix id (Fin.cast (congrArg d h))).det = 1) ∧
      ∃ t, ψ t * (D.submatrix id (Fin.cast (congrArg d h.symm))).det = 1 := by
  subst h
  simp only [Fin.cast_refl, Matrix.submatrix_id_id] at hA hD uX ⊢
  have hX' : X.map ψ = D⁻¹ := hX
  have hY' : Y.map ψ = D * (A⁻¹ - 1) := hY
  have e : (1 + X * Y).map ψ = A⁻¹ := by
    rw [map_one_add_mul, hX', hY', ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD, Matrix.one_mul,
      add_sub_cancel]
  refine ⟨⟨⟨(1 + X * Y)⁻¹, ?_⟩, ⟨X⁻¹, ?_⟩⟩, ⟨(1 + X * Y).det, ?_⟩, ⟨X.det, ?_⟩⟩
  · rw [map_nonsing_inv ψ uXY, e, Matrix.nonsing_inv_nonsing_inv _ hA]
  · rw [map_nonsing_inv ψ uX, hX', Matrix.nonsing_inv_nonsing_inv _ hD]
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, e, ← Matrix.det_mul, Matrix.nonsing_inv_mul _ hA,
      Matrix.det_one]
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, hX', ← Matrix.det_mul,
      Matrix.nonsing_inv_mul _ hD, Matrix.det_one]

variable [DecidableEq Q.I₀] [Fintype Q.I₁]

variable (Q d) in
/-- `δ`: the product of the determinants of the loops. -/
def loopDeterminant : FramedLocusRing ℂ Q d :=
  ∏ e, if h : Q.s e = Q.t e then
    Matrix.det (Matrix.of fun i j : Fin (d (Q.s e)) =>
      FramedLocusRing.gen ℂ Q d (.inl e) i (Fin.cast (m := d (Q.t e)) (congrArg d h) j)) else 1

/-- The twist fixes `δ`. -/
theorem locusTwist_loopDeterminant :
    locusTwist (loopDeterminant Q d) = loopDeterminant Q d := by
  unfold loopDeterminant
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs with h
  · rw [AlgHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    exact congrFun (congrFun (map_locusTwist_gen (Q := Q) (d := d) (.inl e)) i) _
  · exact map_one _

/-- The chart makes `δ` invertible. -/
theorem isUnit_locusChart_loopDeterminant :
    IsUnit (locusChart (loopDeterminant Q d)) := by
  unfold loopDeterminant
  rw [map_prod, IsUnit.prod_univ_iff]
  intro e
  split_ifs with h
  · exact isUnit_locusChart_det e h
  · rw [map_one]
    exact isUnit_one

/-- After multiplication with a power of `δ` every function comes from the locus. -/
theorem exists_locusChart_eq (z : FramedCoordinateRing ℂ Q d) :
    ∃ w n, locusChart (loopDeterminant Q d) ^ n * z = locusChart w := by
  let G := FramedCoordinateRing.gen ℂ Q d
  let T := Localization.Away (loopDeterminant Q d)
  let ι : FramedLocusRing ℂ Q d →+* T := algebraMap _ _
  let ψ : T →+* FramedCoordinateRing ℂ Q d :=
    IsLocalization.Away.lift (loopDeterminant Q d) (g := (locusChart (Q := Q) (d := d)).toRingHom)
      isUnit_locusChart_loopDeterminant
  have hψ : ∀ w, ψ (ι w) = locusChart w := fun w => IsLocalization.Away.lift_eq _ _ w
  have hG : ∀ x, ((FramedLocusRing.gen ℂ Q d x).map ι).map ψ = chartFamily G x := fun x =>
    (Matrix.ext fun i j => hψ _).trans (map_locusChart_gen x)
  have hgen : ∀ e, ((∃ N : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) T, N.map ψ = G (.inl e)) ∧
      ∃ N : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) T, N.map ψ = G (.inr e)) ∧
      (∃ t, ψ t * (sourceFactor (1 : ℂ) G e).det = 1) ∧
        ∃ t, ψ t * (targetFactor (1 : ℂ) G e).det = 1 := fun e => by
    let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ := FramedLocusRing.gen ℂ Q d (.inl e)
    let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ := FramedLocusRing.gen ℂ Q d (.inr e)
    have hu : IsUnit (1 + X * Y).det ∧ IsUnit (1 + Y * X).det := isUnit_det_locusFactor e
    by_cases h : Q.s e = Q.t e
    · obtain ⟨hA, hD⟩ := isUnit_det_factor_gen (Q := Q) (d := d) e
      rw [sourceFactor, dif_pos h] at hA ⊢
      rw [targetFactor, dif_pos h] at hD ⊢
      refine exists_map_eq_loop ψ h hA hD ((hG (.inl e)).trans (dif_pos h))
        ((hG (.inr e)).trans (dif_pos h)) ?_ ?_
      · let M : Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) (FramedLocusRing ℂ Q d) :=
          Matrix.of fun i j => FramedLocusRing.gen ℂ Q d (.inl e) i (Fin.cast (congrArg d h) j)
        have hM : M.det ∣ loopDeterminant Q d := by
          refine dvd_trans (dvd_of_eq ?_) (Finset.dvd_prod_of_mem _ (Finset.mem_univ e))
          rw [dif_pos h]
          rfl
        exact (RingHom.map_det ι M) ▸ isUnit_of_dvd_unit (map_dvd ι hM)
          (IsLocalization.Away.algebraMap_isUnit (loopDeterminant Q d))
      · exact map_det_one_add_mul ι X Y ▸ hu.1.map ι
    · have hX : (X.map ι).map ψ = G (.inl e) := (hG (.inl e)).trans (dif_neg h)
      have hY : (Y.map ι).map ψ = G (.inr e) := (hG (.inr e)).trans (dif_neg h)
      refine ⟨⟨⟨_, hX⟩, _, hY⟩, ⟨ι ↑hu.1.unit⁻¹, ?_⟩, ι ↑hu.2.unit⁻¹, ?_⟩
      · have e₁ : (sourceFactor (1 : ℂ) G e).det = ψ (ι (1 + X * Y).det) := by
          rw [map_det_one_add_mul, map_det_one_add_mul, hX, hY]
          simp only [sourceFactor, dif_neg h, one_smul]
        rw [e₁, ← map_mul, ← map_mul, hu.1.val_inv_mul, map_one, map_one]
      · have e₁ : (targetFactor (1 : ℂ) G e).det = ψ (ι (1 + Y * X).det) := by
          rw [map_det_one_add_mul, map_det_one_add_mul, hX, hY]
          simp only [targetFactor, dif_neg h, one_smul]
        rw [e₁, ← map_mul, ← map_mul, hu.2.val_inv_mul, map_one, map_one]
  choose t ht using fun e => (hgen e).2.1
  choose t' ht' using fun e => (hgen e).2.2
  have hN : ∀ x : Q.I₁ ⊕ Q.I₁, ∃ N : Matrix (Fin (d (Q.doubledSource x)))
      (Fin (d (Q.doubledTarget x))) T, N.map ψ = G x := fun x =>
    Sum.casesOn x (fun e => (hgen e).1.1) fun e => (hgen e).1.2
  choose N hN using hN
  have hp : ∀ p : MvPolynomial (Q.Entry d) ℂ, ∃ y, ψ y = familyEval G p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨ι (algebraMap ℂ _ a), (hψ _).trans ((locusChart.commutes a).trans
        (MvPolynomial.aeval_C _ a).symm)⟩
    | add p p' h h' =>
      obtain ⟨⟨y, hy⟩, y', hy'⟩ := And.intro h h'
      exact ⟨y + y', by rw [map_add, map_add, hy, hy']⟩
    | mul_X p x h =>
      obtain ⟨y, hy⟩ := h
      exact ⟨y * N x.1 x.2.1 x.2.2, by
        rw [map_mul, map_mul, hy, familyEval_X, ← hN]
        rfl⟩
  obtain ⟨n, a, hz⟩ : ∃ n a, z * familyEval G (framedDeterminant ℂ Q d) ^ n = familyEval G a := by
    have hf : familyEval G = (toFramed (Q := Q) (d := d) : _ →ₐ[ℂ] _) :=
      MvPolynomial.algHom_ext fun a => MvPolynomial.aeval_X _ a
    rw [hf]
    exact IsLocalization.Away.surj (framedDeterminant ℂ Q d)
      (S := Localization.Away (framedDeterminant ℂ Q d)) z
  obtain ⟨y, hy⟩ := hp a
  have hv : familyEval G (framedDeterminant ℂ Q d) * ψ (∏ e, t e * t' e) = 1 := by
    rw [familyEval_framedDeterminant, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun e _ => ?_
    rw [map_mul]
    linear_combination ψ (t' e) * (targetFactor (1 : ℂ) G e).det * ht e + ht' e
  have hz' : z = ψ (y * (∏ e, t e * t' e) ^ n) := by
    rw [map_mul, map_pow, hy, ← hz, mul_assoc, ← mul_pow, hv, one_pow, mul_one]
  obtain ⟨m, w, hw⟩ := IsLocalization.Away.surj (loopDeterminant Q d) (S := T)
    (y * (∏ e, t e * t' e) ^ n)
  refine ⟨w, m, ?_⟩
  rw [hz', mul_comm, ← hψ, ← hψ w]
  exact (congrArg _ (map_pow ψ _ m).symm).trans ((map_mul ψ _ _).symm.trans (congrArg ψ hw))

/-- The coordinates of the arrows between different vertices come from the locus. -/
theorem gen_mem_range_locusChart {x : Q.I₁ ⊕ Q.I₁} (h : Q.doubledSource x ≠ Q.doubledTarget x)
    (i : Fin (d (Q.doubledSource x))) (j : Fin (d (Q.doubledTarget x))) :
    FramedCoordinateRing.gen ℂ Q d x i j ∈ (locusChart (Q := Q) (d := d)).range := by
  refine ⟨FramedLocusRing.gen ℂ Q d x i j, ?_⟩
  refine (congrFun (congrFun (map_locusChart_gen x) i) j).trans ?_
  rcases x with e | e
  · exact congrFun (congrFun (dif_neg h) i) j
  · exact congrFun (congrFun (dif_neg fun h' => h h'.symm) i) j

section Action

/-- A derivation kills the determinant of a matrix that it changes by a commutator. -/
theorem derivation_det_eq_zero {B : Type} [CommRing B] [Algebra ℂ B] (D : Derivation ℂ B B)
    {n : Type*} [Fintype n] [DecidableEq n] {T M : Matrix n n B} (h : M.map D = T * M - M * T) :
    D M.det = 0 := by
  let ι := TrivSqZeroExt.inlAlgHom ℂ B B
  let S : Matrix n n (TrivSqZeroExt B B) := T.map TrivSqZeroExt.inr
  have hS : S * S = 0 := Matrix.ext fun i j => by simp [S, Matrix.mul_apply]
  have hVU : (1 - S) * (1 + S) = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hS, add_zero,
      add_sub_cancel_right]
  have hψ : M.map (QuiverFinite.firstOrder D) = (1 + S) * M.map ι * (1 - S) := by
    have e : ∀ i j, D (M i j) = _ := fun i j => congrFun (congrFun h i) j
    refine Matrix.ext fun i j => TrivSqZeroExt.ext ?_ ?_
    · simp [QuiverFinite.firstOrder, ι, S, Matrix.mul_apply, Matrix.one_apply,
        TrivSqZeroExt.fst_sum, apply_ite TrivSqZeroExt.fst]
    · simp [QuiverFinite.firstOrder, ι, S, e, Matrix.mul_apply, Matrix.one_apply,
        TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_sum, apply_ite TrivSqZeroExt.fst,
        apply_ite TrivSqZeroExt.snd, sub_eq_add_neg, Finset.sum_add_distrib]
      ring
  have hdet : QuiverFinite.firstOrder D M.det = ι M.det := by
    rw [AlgHom.map_det, AlgHom.map_det, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, hψ,
      QuiverFinite.det_conj_eq hVU]
  simpa [QuiverFinite.firstOrder, ι] using congrArg TrivSqZeroExt.snd hdet

omit [DecidableEq Q.I₀] [Fintype Q.I₁] in
/-- The same for a matrix between equal vertices. -/
theorem derivation_det_submatrix {B : Type} [CommRing B] [Algebra ℂ B] (D : Derivation ℂ B B)
    (T : ∀ r, Matrix (Fin (d r)) (Fin (d r)) B) {r c : Q.I₀} (h : r = c)
    {M : Matrix (Fin (d r)) (Fin (d c)) B} (hM : M.map D = T r * M - M * T c) :
    D (M.submatrix id (Fin.cast (congrArg d h))).det = 0 := by
  subst h
  exact derivation_det_eq_zero D hM

/-- The infinitesimal action kills `δ`. -/
theorem act_loopDeterminant (w : Q.I₀) (y : (gl (d w)).lieAlgebra ℂ) :
    ((FramedLocusRing.action Q d).atVertex w).act (envelopingAlgebra.ι _ ℂ y)
      (loopDeterminant Q d) = 0 := by
  refine (derivationAct_ι (A := Localization.Away (locusDeterminant ℂ Q d)) _
    (locusDerivation w) y (loopDeterminant Q d)).trans ?_
  let D := locusDerivation (Q := Q) (d := d) w y
  refine Finset.prod_induction _ (fun z : Localization.Away (locusDeterminant ℂ Q d) => D z = 0)
    (fun a b ha hb => ?_) D.map_one_eq_zero fun e _ => ?_
  · rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  · split_ifs with h
    · exact derivation_det_submatrix D (fun r =>
          (actingFamily w (lieVectorRep (d w) y) r).transpose.map (algebraMap ℂ _)) h
        (map_locusDerivation_gen w y (.inl e))
    · exact D.map_one_eq_zero

/-- **`δ` is invariant.** -/
theorem loopDeterminant_mem (I : Ideal (FramedLocusRing ℂ Q d)) (θ : Q.I₀ → ℤ) :
    loopDeterminant Q d ∈ (FramedLocusRing.action Q d).semiInvariants I θ 0 := by
  refine fun v => ⟨fun μ => ?_, fun p => ⟨?_, ?_⟩⟩
  · rw [act_loopDeterminant, Nat.cast_zero, zero_mul, zero_smul, sub_zero]
    exact I.zero_mem
  · rw [act_loopDeterminant]
    exact I.zero_mem
  · rw [act_loopDeterminant]
    exact I.zero_mem

end Action

end ShortProofs.QuiverReduction

end
