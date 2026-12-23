/-
Tests of the orientations of determinant lines.
-/
import Canon.InstantonFloer.Framing.Sanity
import Canon.Lemmas.Supplements.DeterminantLine.Orientations
import Canon.MonopoleFloer.Orientation.DeterminantLine

/-!
# Tests of the orientations of determinant lines

* A linear operator with a framing has two orientations, and they are the orientations of the line
  `det (ker D) ⊗ det (coker D)^*`.  Reversing an equation of a framing reverses the orientation.
* Every Fredholm operator of normed spaces has two orientations.  An operator whose kernel has
  infinite dimension has none.
* The zero map of the plane to the zero space has the orientations of the plane: the coordinates
  `(x, y)` and `(y, x)` give opposite ones, `(x, y)` and `(x, x + y)` the same one.
-/

noncomputable section

namespace Supplements.OperatorOrientation

open Module Set
open Supplements.DeterminantLine (Line kernel image IsSplit border)
open FurtherNotions.OrientationTransport (gen)
open SingularInstanton (Border relSign)
open SingularInstanton.FramingSanity (dualForms)

section Linear

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {U0 : Submodule ℝ U} (hD : IsLinearMap ℝ fun u : U0 => D u) {T0 : Submodule ℝ T}
  {Q0 : Set (U → ℝ)} (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) (h0 : (fun _ => 0) ∈ Q0) {f : Border U T}
  (hf : f.IsFraming D U0 T0 Q0)

include hD in
/-- **Two framings give the same orientation if and only if their relative sign is one.** -/
theorem ofFraming_eq_iff {g : Border U T} (hg : g.IsFraming D U0 T0 Q0) :
    ofFraming hf = ofFraming hg ↔ relSign D U0 T0 Q0 f g = 1 := by
  have e : Equivalence fun f g : {f : Border U T // f.IsFraming D U0 T0 Q0} =>
      relSign D U0 T0 Q0 f.1 g.1 = 1 :=
    ⟨fun f => SingularInstanton.relSign_self f.2 U0.zero_mem T0.zero_mem hD.map_zero,
      fun h => (SingularInstanton.relSign_comm hD).trans h,
      fun {f g k} h h' => by
        rw [← FloerAnalysis.Orientation.relSign_trans hD f.2 g.2 k.2, h, h', one_mul]⟩
  exact e.quot_mk_eq_iff _ _

include hD hQ in
/-- Reversing an equation of a framing reverses the orientation. -/
theorem ofFraming_negRow_ne (i : Fin f.n) : ofFraming (hf.negRow hQ i) ≠ ofFraming hf := by
  rw [Ne, ofFraming_eq_iff hD,
    SingularInstanton.relSign_negRow hf hQ U0.zero_mem T0.zero_mem hD.map_zero i]
  norm_num

include hQ h0 hf

include hD in
/-- **There are two orientations.** -/
theorem natCard_eq_two : Nat.card (OperatorOrientation D U0 T0 Q0) = 2 :=
  FloerAnalysis.Orientation.natCard_orientations hD hQ h0 hf

/-- **They are the orientations of the determinant line** `det (ker D) ⊗ det (coker D)^*`, its two
rays: the framing that splits off the kernel and the cokernel for bases `k` and `c` gives the ray of
`k₁ ∧ ⋯ ∧ kₚ ⊗ (c₁ ∧ ⋯ ∧ c_q)^*`. -/
theorem exists_equiv_ray : ∃ e : OperatorOrientation D U0 T0 Q0 ≃ Ray ℝ (Line hD T0),
    ∀ {p q : ℕ} (k : Basis (Fin p) ℝ (kernel hD)) (c : Basis (Fin q) ℝ (T0 ⧸ image hD T0))
      (ψ : Fin q → T0) (Q : U →ₗ[ℝ] Fin p → ℝ), IsSplit k c ψ Q →
      ∀ hg : (border ψ Q).IsFraming D U0 T0 Q0, ∃ hk : gen k c ≠ 0,
        e (ofFraming hg) = rayOfNeZero ℝ (gen k c) hk := by
  obtain ⟨e, he⟩ := DeterminantLine.exists_equiv_ray hD T0 hQ h0 hf
  refine ⟨e, fun {p q} k c ψ Q h hg => ?_⟩
  obtain ⟨h1, h2⟩ := he ⟨_, hg⟩ p q k c ψ Q h
  have h3 : ((relSign D U0 T0 univ (border ψ Q) (border ψ Q) : ℤ) : ℝ) • gen k c = gen k c := by
    rw [SingularInstanton.relSign_self (DeterminantLine.isFraming_split h) U0.zero_mem T0.zero_mem
      hD.map_zero, Int.cast_one, one_smul]
  exact ⟨h3 ▸ h1, h2.trans (by simp only [h3])⟩

end Linear

section Fredholm

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The negative of a continuous linear form is one. -/
private theorem neg_mem_dualForms (q : E → ℝ) (hq : q ∈ dualForms E) :
    (fun u => -q u) ∈ dualForms E := by
  obtain ⟨φ, rfl⟩ := hq
  exact ⟨-φ, rfl⟩

/-- **A Fredholm operator has two orientations.** -/
theorem natCard_of_isFredholm (D : E →L[ℝ] F) (hD : D.IsFredholm) :
    Nat.card (OperatorOrientation D univ univ (dualForms E)) = 2 := by
  obtain ⟨f, hf⟩ := SingularInstanton.FramingSanity.exists_isFraming_of_isFredholm D hD
  exact natCard_eq_two (U0 := ⊤) (T0 := ⊤) ⟨fun x y => map_add D _ _, fun c x => map_smul D _ _⟩
    neg_mem_dualForms ⟨0, rfl⟩ hf

/-- **An operator with a kernel of infinite dimension has no orientation.** -/
theorem isEmpty_of_infinite (D : E →L[ℝ] F) (hD : ¬ FiniteDimensional ℝ D.ker) :
    IsEmpty (OperatorOrientation D univ univ (dualForms E)) :=
  ⟨fun o => hD (SingularInstanton.FramingSanity.finiteDimensional_ker_of_isFraming
    (u := (D : E →ₗ[ℝ] F)) o.isFraming_framing).1⟩

end Fredholm

section Plane

/-- The plane with two linear equations, the rows of the matrix `A`, and no unknowns. -/
def planeBorder (A : Matrix (Fin 2) (Fin 2) ℝ) : Border (Fin 2 → ℝ) PUnit :=
  ⟨0, 2, Fin.elim0, A.mulVec, 0⟩

variable {A B : Matrix (Fin 2) (Fin 2) ℝ}

/-- The extended map is the map of the matrix. -/
theorem extend_planeBorder (u : Fin 2 → ℝ) (p : Fin 0 → ℝ) :
    Border.extend (fun _ => PUnit.unit) (planeBorder A).ψ (planeBorder A).Q (planeBorder A).M
      (u, p) = (PUnit.unit, A.mulVec u) :=
  Prod.ext rfl ((congrArg (A.mulVec u + ·) (Matrix.zero_mulVec p)).trans (add_zero _))

/-- It is a framing of the zero map if the matrix is invertible. -/
theorem isFraming_planeBorder (hA : A.det ≠ 0) :
    (planeBorder A).IsFraming (fun _ => PUnit.unit) univ univ univ := by
  have h : IsUnit A := A.isUnit_iff_isUnit_det.2 hA.isUnit
  refine ⟨fun j => j.elim0, fun _ => trivial, fun u _ v _ => A.mulVec_add u v,
    fun c u _ => A.mulVec_smul c u, fun f _ y => ?_⟩
  obtain ⟨u, hu⟩ := Matrix.mulVec_surjective_iff_isUnit.2 h y
  refine ⟨(u, Fin.elim0), ⟨trivial, (extend_planeBorder u _).trans (Prod.ext rfl hu)⟩, ?_⟩
  rintro ⟨v, p⟩ ⟨-, hv⟩
  refine Prod.ext (Matrix.mulVec_injective_iff_isUnit.2 h ?_) (funext fun j => j.elim0)
  exact (congrArg Prod.snd ((extend_planeBorder v p).symm.trans hv)).trans hu.symm

/-- The relative sign is the sign of the determinant of the change of coordinates. -/
theorem relSign_planeBorder (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    relSign (fun _ => PUnit.unit) univ univ univ (planeBorder A) (planeBorder B) =
      (SignType.sign (A * B⁻¹).det : ℤ) := by
  have hBB : B * B⁻¹ = 1 := B.mul_nonsing_inv hB.isUnit
  have h (k : Fin 2) : Border.solve (fun _ => PUnit.unit) univ (Fin.elim0 : Fin 0 → PUnit)
      B.mulVec 0 (PUnit.unit, Pi.single k 1) = (B⁻¹.mulVec (Pi.single k 1), Fin.elim0) :=
    Border.solve_eq ((isFraming_planeBorder hB).2.2.2.2 _ trivial _)
      ⟨trivial, (extend_planeBorder _ _).trans (Prod.ext rfl (by
        rw [Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec]))⟩
  have h2 : Border.compMatrix (fun _ => PUnit.unit) univ (Fin.elim0 : Fin 0 → PUnit) Fin.elim0
      A.mulVec B.mulVec 0 0 = Matrix.fromBlocks 1 0 0 (A * B⁻¹) := by
    ext (i | i) (j | j)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · have h3 : ∀ x : (Fin 2 → ℝ) × (Fin 0 → ℝ), x = (B⁻¹.mulVec (Pi.single j 1), Fin.elim0) →
          (1 : Matrix (Fin 0 ⊕ Fin 2) (Fin 0 ⊕ Fin 2) ℝ) (Sum.inr i) (Sum.inr j) +
            (A.mulVec x.1 - B.mulVec x.1 + ((0 : Matrix (Fin 2) (Fin 0) ℝ) - 0).mulVec x.2) i =
              (A * B⁻¹) i j := by
        rintro _ rfl
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBB]
        simp [Matrix.one_apply]
      exact h3 _ (h j)
  have h4 := congrArg Matrix.det h2
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at h4
  rw [← h4]
  exact FloerAnalysis.Orientation.relSign_eq_sign_compMatrix
    (U0 := (⊤ : Submodule ℝ (Fin 2 → ℝ))) (T0 := (⊤ : Submodule ℝ PUnit))
    (D := fun _ => PUnit.unit) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (isFraming_planeBorder hA) (isFraming_planeBorder hB)

/-- **Two pairs of coordinates of the plane give the same orientation exactly if the change between
them has positive determinant.** -/
theorem ofFraming_planeBorder_eq_iff (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    ofFraming (isFraming_planeBorder hA) = ofFraming (isFraming_planeBorder hB) ↔
      0 < A.det * B.det := by
  have h : A.det * B.det = (A * B⁻¹).det * B.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    field_simp
  rw [h, mul_pos_iff_of_pos_right (by positivity), ← sign_eq_one_iff]
  refine (ofFraming_eq_iff (U0 := ⊤) (T0 := ⊤) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _ _).trans ?_
  refine (Eq.congr_left (relSign_planeBorder hA hB)).trans ?_
  rcases SignType.sign (A * B⁻¹).det with _ | _ | _ <;> decide

/-- The coordinates `(x, y)` and `(y, x)` give opposite orientations. -/
example : ofFraming (isFraming_planeBorder (A := 1) (by simp)) ≠
    ofFraming (isFraming_planeBorder (A := !![0, 1; 1, 0]) (by simp)) :=
  (ofFraming_planeBorder_eq_iff (by simp) (by simp)).not.2 (by norm_num)

/-- The coordinates `(x, y)` and `(x, x + y)` give the same orientation. -/
example : ofFraming (isFraming_planeBorder (A := 1) (by simp)) =
    ofFraming (isFraming_planeBorder (A := !![1, 0; 1, 1]) (by simp)) :=
  (ofFraming_planeBorder_eq_iff (by simp) (by simp)).2 (by norm_num)

end Plane

end Supplements.OperatorOrientation

end
