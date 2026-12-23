/-
The grading of D_q(Mat(Q, d))° by the scalars at the vertices as a homomorphism.
-/
import Canon.QuantumGroup.QuantumQuiver.Reduction
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentNormalise

/-!
# The grading homomorphism

Gauging the generators by one formal unit at every vertex defines a homomorphism to the group
algebra of the degrees which puts every part at its degree, and the parts span the whole algebra.

* `ShortProofs.QuiverReduction.IsGrading`: a homomorphism putting each part at its degree.
* `ShortProofs.QuiverReduction.exists_isGrading`: there is one.
* `ShortProofs.QuiverReduction.gen_mem_degreePart`, `iSup_degreePart`: the parts.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius

namespace ShortProofs.QuiverReduction

variable {k : Type*} [CommRing k] {q : kˣ} {Q : SourceTargetQuiver} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- A map is a grading if it puts every element of a part at the degree of the part. -/
def IsGrading (Φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k]
    AddMonoidAlgebra (DetLocalizedQuantumQuiverAlgebra q Q d) (Q.I₀ → ℤ)) : Prop :=
  ∀ (δ : Q.I₀ → ℤ) (z : DetLocalizedQuantumQuiverAlgebra q Q d),
    z ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q δ →
    Φ z = AddMonoidAlgebra.single δ z

/-- A generator lies in the part of the difference of its ends. -/
theorem gen_mem_degreePart (x : Q.I₁ ⊕ Q.I₁) (i) (j) :
    DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j ∈
      DetLocalizedQuantumQuiverAlgebra.degreePart Q d q
        (Pi.single (Q.doubledSource x) 1 - Pi.single (Q.doubledTarget x) 1) :=
  Submodule.subset_span ⟨[.inl ⟨x, (i, j)⟩],
    fun v => by simp [vertexDegree, Pi.single_apply, eq_comm (a := v)], (mul_one _).symm⟩

/-- The parts span the algebra: it is spanned by the words in its generators. -/
theorem iSup_degreePart :
    ⨆ δ, DetLocalizedQuantumQuiverAlgebra.degreePart Q d q δ = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective k _ z
  let P := ⨆ δ, DetLocalizedQuantumQuiverAlgebra.degreePart Q d q δ
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact P.smul_mem r (Submodule.mem_iSup_of_mem 0
      (Submodule.subset_span ⟨[], fun v => by simp, rfl⟩))
  | grade1 e =>
    exact Submodule.mem_iSup_of_mem (vertexDegree Q d e)
      (Submodule.subset_span ⟨[e], fun v => by simp, (mul_one _).symm⟩)
  | add a b ha hb => rw [map_add]; exact P.add_mem (ha trivial) (hb trivial)
  | mul a b ha hb =>
    have hmul : P * P ≤ P := by
      simp only [P, Submodule.iSup_mul, Submodule.mul_iSup]
      exact iSup_le fun δ => iSup_le fun δ' => le_iSup_of_le _ (Submodule.mul_le.2
        fun x hx y hy => mul_mem_degreePart rfl hx hy)
    rw [map_mul]
    exact hmul (Submodule.mul_mem_mul (ha trivial) (hb trivial))

/-- **The grading exists.** -/
theorem exists_isGrading :
    ∃ Φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k]
      AddMonoidAlgebra (DetLocalizedQuantumQuiverAlgebra q Q d) (Q.I₀ → ℤ), IsGrading Φ := by
  let A := DetLocalizedQuantumQuiverAlgebra q Q d
  let ι : A →ₐ[k] AddMonoidAlgebra A (Q.I₀ → ℤ) := AddMonoidAlgebra.singleZeroAlgHom
  let t : ℤ → ∀ w, Matrix (Fin (d w)) (Fin (d w)) (AddMonoidAlgebra A (Q.I₀ → ℤ)) := fun c w =>
    Matrix.diagonal fun _ => AddMonoidAlgebra.single (Pi.single w c) 1
  have hc : ∀ (δ : Q.I₀ → ℤ) (a : AddMonoidAlgebra A (Q.I₀ → ℤ)),
      Commute a (AddMonoidAlgebra.single δ (1 : A)) := fun δ a =>
    (AddMonoidAlgebra.single_commute (fun γ => AddCommute.all δ γ) (fun b => Commute.one_left b)
      a).symm
  have hinv : ∀ c w, t c w * t (-c) w = 1 := fun c w => by
    rw [← Matrix.diagonal_one]
    simp [t, ← Pi.single_add, AddMonoidAlgebra.one_def]
  have hT : IsExchangeFamily d q (t 1) (t (-1)) := by
    refine ⟨hinv 1, fun w => by simpa using hinv (-1) w, fun v w => ?_⟩
    have h₁ : legOne (t 1 v) (d w) = Matrix.diagonal fun _ =>
        AddMonoidAlgebra.single (Pi.single v (1 : ℤ)) 1 :=
      Matrix.ext fun ⟨a, b⟩ ⟨a', b'⟩ => by
        by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [legOne, t, ha, hb]
    have h₂ : legTwo (d v) (t 1 w) = Matrix.diagonal fun _ =>
        AddMonoidAlgebra.single (Pi.single w (1 : ℤ)) 1 :=
      Matrix.ext fun ⟨a, b⟩ ⟨a', b'⟩ => by
        by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [legTwo, t, ha, hb]
    ext x y
    simp only [h₁, h₂, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul_diagonal]
    rw [mul_assoc, (hc _ _).eq, mul_assoc, (hc _ _).eq, ← mul_assoc]
    simp [add_comm]
  set G := DetLocalizedQuantumQuiverAlgebra.gen q Q d
  have hlift := ((DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q)
    (d := d)).map ι).gauge hT fun x w i j a b => by
      rcases eq_or_ne a b with rfl | hab
      · simpa [t] using hc (Pi.single w 1) _
      · simp [t, Matrix.diagonal_apply_ne _ hab]
  set G' := gaugeFamily (t 1) (t (-1)) fun x => (G x).map ι
  have hent : ∀ x i j, G' x i j = AddMonoidAlgebra.single
      (Pi.single (Q.doubledSource x) (1 : ℤ) - Pi.single (Q.doubledTarget x) (1 : ℤ))
        (G x i j) := by
    intro x i j
    simp [G', ι, gaugeFamily, t, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.single_neg,
      AddMonoidAlgebra.singleZeroAlgHom, sub_eq_add_neg]
  have hflat : ∀ a, sourceFactor ((q : k) - ↑q⁻¹) G' a =
        (sourceFactor ((q : k) - ↑q⁻¹) G a).map ι ∧
      targetFactor ((q : k) - ↑q⁻¹) G' a = (targetFactor ((q : k) - ↑q⁻¹) G a).map ι := by
    intro a
    unfold sourceFactor targetFactor
    split_ifs with ha
    · have h0 : (Pi.single (Q.s a) 1 : Q.I₀ → ℤ) - Pi.single (Q.t a) 1 = 0 ∧
          (Pi.single (Q.t a) 1 : Q.I₀ → ℤ) - Pi.single (Q.s a) 1 = 0 := by simp [ha]
      exact ⟨Matrix.ext fun i j => (hent _ _ _).trans (congrArg₂ _ h0.1 rfl),
        Matrix.ext fun i j => (hent _ _ _).trans (congrArg₂ _ h0.2 rfl)⟩
    · constructor <;> refine Matrix.ext fun i j => ?_ <;>
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, map_smul] <;>
        congr 1
      on_goal 1 => simp [Matrix.one_apply, apply_ite ι]
      on_goal 2 => simp [Matrix.one_apply, apply_ite ι]
      all_goals
        congr 1
        refine Matrix.mul_apply.trans ((Finset.sum_congr rfl fun l _ => ?_).trans
          ((map_sum ι _ _).symm.trans (congrArg ι Matrix.mul_apply.symm)))
        refine (congrArg₂ (· * ·) (hent _ _ _) (hent _ _ _)).trans ?_
        rw [AddMonoidAlgebra.single_mul_single]
        refine (congrArg₂ AddMonoidAlgebra.single ?_ rfl).trans rfl
        simp [doubledSource, doubledTarget]
  have hu : ∀ y, IsUnit (factorQDet q G' y) := by
    have h := fun a => (isUnit_factors_iff hlift.toIsQuiverFamily a).1
      ⟨isUnit_iff_exists.2 ⟨_, hlift.source_mul a, hlift.mul_source a⟩,
        isUnit_iff_exists.2 ⟨_, hlift.target_mul a, hlift.mul_target a⟩⟩
    rintro (a | a)
    exacts [(h a).1, (h a).2]
  let Φ := DetLocalizedQuantumQuiverAlgebra.lift G' hlift.toIsQuiverFamily hu
  have hgen : ∀ e : Q.Entry d ⊕ (Q.I₁ ⊕ Q.I₁), Φ (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k e)) =
      AddMonoidAlgebra.single (vertexDegree Q d e) (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k e)) := by
    rintro (⟨x, i, j⟩ | y)
    · refine ((DetLocalizedQuantumQuiverAlgebra.lift_gen _ _ _ x i j).trans (hent x i j)).trans ?_
      congr 1
      funext v
      simp [vertexDegree, Pi.single_apply, eq_comm (a := v)]
    · have e : (fun x => (G x).map Φ) = G' := funext fun x =>
        Matrix.ext fun i j => DetLocalizedQuantumQuiverAlgebra.lift_gen _ _ _ x i j
      have hdet : Φ (factorQDet q G y) = ι (factorQDet q G y) := by
        rw [map_factorQDet, e]
        rcases y with a | a <;> simp only [factorQDet, Sum.elim_inl, Sum.elim_inr, (hflat a).1,
          (hflat a).2] <;> split_ifs <;>
          simp only [map_mul, map_reflectionQDet, ← Matrix.submatrix_map]
      obtain ⟨h₁, h₂⟩ := DetLocalizedQuantumQuiverAlgebra.factorQDet_mul_genInv
        (q := q) (Q := Q) (d := d) y
      refine (left_inv_eq_right_inv (a := Φ (factorQDet q G y))
        (b := ι (DetLocalizedQuantumQuiverAlgebra.genInv q Q d y)) ?_ ?_).symm
      · rw [hdet, ← map_mul, h₂, map_one]
      · exact (map_mul Φ _ _).symm.trans ((congrArg Φ h₁).trans (map_one Φ))
  refine ⟨Φ, fun δ z hz => ?_⟩
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, AddMonoidAlgebra.single_add]
  | smul c a _ ha => rw [map_smul, ha, AddMonoidAlgebra.smul_single]
  | mem z hz =>
    obtain ⟨l, hl, rfl⟩ := hz
    have hword : ∀ l : List (Q.Entry d ⊕ (Q.I₁ ⊕ Q.I₁)),
        Φ (l.map fun e => RingQuot.mkAlgHom k _ (FreeAlgebra.ι k e)).prod =
          AddMonoidAlgebra.single (l.map (vertexDegree Q d)).sum
            (l.map fun e => RingQuot.mkAlgHom k _ (FreeAlgebra.ι k e)).prod := by
      intro l
      induction l with
      | nil => exact (map_one Φ).trans AddMonoidAlgebra.one_def
      | cons e l ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        exact ((map_mul Φ _ _).trans (congrArg₂ (· * ·) (hgen e) ih)).trans
          (AddMonoidAlgebra.single_mul_single _ _ _ _)
    refine (hword l).trans (congrArg₂ _ (funext fun v => ?_) rfl)
    rw [← hl v]
    clear hl
    induction l with
    | nil => simp
    | cons e l ih => simpa using ih

end ShortProofs.QuiverReduction
