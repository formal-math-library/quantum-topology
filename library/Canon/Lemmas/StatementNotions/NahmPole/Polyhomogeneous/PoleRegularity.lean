/-
Conormal regularity of solutions of finite weighted norm at a simple pole.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Composition
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.Iteration
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.Pointwise

/-!
# Conormal regularity at a pole

The derivatives along the boundary of a solution of finite weighted norm are bounded by powers of
`y` below the weight; the equation gives the normal derivatives, and the prolonged systems those
of all orders.  So the solution is conormal of every order below the weight.

## Main results

* `KapustinWitten.isConormal_of_regularPole`: conormality of the solution.
-/

open MeasureTheory Filter Topology Set NahmPole
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten

universe u

/-- The derivative along a boundary coordinate is the conormal one. -/
theorem conormalDeriv_castSucc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : Fin 3)
    (f : Coord → E) (z : Coord) :
    conormalDeriv [j.castSucc] f z = fderiv ℝ f z (Pi.single j.castSucc 1) := by
  simp [conormalDeriv, show (j.castSucc : Fin 4) ≠ 3 from (Fin.castSucc_lt_last j).ne]

/-- Iterated derivatives along the boundary are conormal derivatives. -/
theorem tangentialDeriv_eq_conormalDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : List (Fin 3)) (f : Coord → E) :
    tangentialDeriv (fun j : Fin 3 => (Pi.single j.castSucc 1 : Coord)) l f =
      conormalDeriv (l.map Fin.castSucc) f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    funext z
    simp [tangentialDeriv, conormalDeriv, ih,
      show (j.castSucc : Fin 4) ≠ 3 from (Fin.castSucc_lt_last j).ne]

/-- A bounded linear image with values in operators.  This is `KapustinWitten.IsConormal.clm` with
the target in a form that unifies with spaces of operators. -/
theorem IsConormal.clm_op {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : ℝ} {W : Set Coord} {f : Coord → E} (hW : IsOpen W) (hf : IsConormal a W f)
    (L : E →L[ℝ] F →L[ℝ] H) : IsConormal a W fun z => L (f z) :=
  hf.clm hW L

variable {G : Fin 3 → Fin 3 → Coord → ℝ} {m c ε lam σ : ℝ} {W : Set Coord}

/-- **Conormal regularity at a pole.** -/
theorem isConormalUpTo_of_regularPole (hlam : |lam| < m) (hσ : σ < lam) :
    ∀ (n : ℕ) {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
      {A : F →L[ℝ] F} {a : Fin 3 → Coord → F →L[ℝ] F} {R : Coord → F →L[ℝ] F} {U : Coord → F},
      RegularPole (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) (Pi.single 3 1)
        (fun j : Fin 3 => Pi.single j.castSucc 1) A a G m c ε W R →
      IsPoleSolution volume (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
        (Pi.single 3 1) (fun j : Fin 3 => Pi.single j.castSucc 1) A a lam W R U →
      (∀ j, IsConormal 0 W (a j)) → IsConormal 0 W (fun z => z 3 • R z) →
      IsConormalUpTo n σ W U := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ A a R U h hu _ _
    refine ⟨fun z hz => hu.smooth z hz.1 hz.2, fun l hl K hK hKW => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    have hti : IsTangentiallyIntegrable volume
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) (Pi.single 3 1)
        (fun j : Fin 3 => Pi.single j.castSucc 1) lam W U :=
      ⟨hu.smooth, fun l K hK hKW => (h.integrableOn_weight_tangentialDeriv hlam hu l hK hKW).add
        (h.integrableOn_weight_normal_tangentialDeriv hlam hu l hK hKW)⟩
    obtain ⟨C, hC⟩ := hti.exists_norm_le (k := (3 : Fin 4)) (σ := Fin.castSucc)
      (l := [0, 1, 2]) (by decide) (by decide) (fun j => (Fin.castSucc_lt_last j).ne) h.isOpen hσ
      hK hKW
    exact ⟨C, fun z hz => hC z hz.1 hz.2⟩
  | succ n ih =>
    intro F _ _ _ A a R U h hu ha hR
    have hW := h.isOpen
    have hy := isConormal_height hW
    have hUn : IsConormalUpTo n σ W U := ih h hu ha hR
    have htan : ∀ j : Fin 3, IsConormalUpTo n σ W (conormalDeriv [j.castSucc] U) := fun j => by
      have ha' : ∀ i, IsConormal 0 W fun z =>
          componentwise (κ := Option (Fin 3)) (F := F) (a i z) :=
        fun i => (ha i).clm_op hW _
      have hR' : IsConormal 0 W fun z =>
          z 3 • prolongRemainder (fun j : Fin 3 => (Pi.single j.castSucc 1 : Coord)) a R z := by
        refine (((hR.clm_op hW (componentwise (κ := Option (Fin 3)) (F := F))).add hW
          (IsConormal.sum hW Finset.univ fun k _ =>
            ((hR.deriv k.castSucc).clm_op hW
              (componentSlot (κ := Option (Fin 3)) (F := F) (some k) none)).add hW
              (IsConormal.sum hW Finset.univ
                (h := fun i z => componentSlot (κ := Option (Fin 3)) (F := F) (some k) (some i)
                  (z 3 • conormalDeriv [k.castSucc] (a i) z)) fun i _ =>
                (((hy.smul hW ((ha i).deriv k.castSucc)).mono
                  (show (0 : ℝ) ≤ 1 + 0 by norm_num)).clm_op hW
                  (componentSlot (κ := Option (Fin 3)) (F := F) (some k) (some i))))))).congr hW
          fun z hz => ?_
        have hd : ∀ k : Fin 3, conormalDeriv [k.castSucc] (fun w => w 3 • R w) z =
            z 3 • fderiv ℝ R z (Pi.single k.castSucc 1) := fun k => by
          rw [conormalDeriv_castSucc,
            fderiv_fun_smul (hasFDerivAt_apply (3 : Fin 4) z).differentiableAt
            ((h.remainder.1 z hz.1 hz.2).differentiableAt (by simp))]
          simp [(hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (3 : Fin 4) z).fderiv,
            show (3 : Fin 4) ≠ k.castSucc from (Fin.castSucc_lt_last k).ne']
        simp only [prolongRemainder, smul_add, Finset.smul_sum, map_smul, hd,
          conormalDeriv_castSucc]
      refine ((ih h.prolong (h.isPoleSolution_prolongField hlam hu) ha' hR').clm hW
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Option (Fin 3) => F) (some j))).congr hW fun z _ => ?_
      simp [prolongField_apply, conormalDeriv_castSucc]
    refine isConormalUpTo_succ.2 ⟨hUn.of_le (Nat.zero_le _), fun μ => ?_⟩
    induction μ using Fin.lastCases with
    | cast j => exact htan j
    | last =>
      have h1 := ((hUn.clm hW A).add hW (IsConormalUpTo.sum hW Finset.univ fun j _ =>
        (IsConormalUpTo.bilinear hW (ContinuousLinearMap.id ℝ (F →L[ℝ] F)) (ha j n)
          ((hy n).smul hW (htan j))).mono (show σ ≤ 0 + (1 + σ) by linarith))).add hW
        ((IsConormalUpTo.bilinear hW (ContinuousLinearMap.id ℝ (F →L[ℝ] F)) (hR n) hUn).mono
          (zero_add σ).ge)
      refine (h1.clm hW (-ContinuousLinearMap.id ℝ F)).congr hW fun z hz => ?_
      have hne : z 3 ≠ 0 := (show 0 < z 3 from hz.2).ne'
      have he := congrArg (fun p => z 3 • p) (hu.eq_zero z hz.1 hz.2)
      simp only [poleSystem, smul_add, smul_zero, smul_smul, ContinuousLinearMap.proj_apply,
        mul_inv_cancel₀ hne, one_smul, Finset.smul_sum] at he
      simp only [neg_apply, ContinuousLinearMap.id_apply, conormalDeriv, if_pos,
        show (Fin.last 3 : Fin 4) = 3 from rfl, smul_apply,
        show ∀ j : Fin 3, (j.castSucc : Fin 4) ≠ 3 from fun j => (Fin.castSucc_lt_last j).ne,
        if_false, one_smul, map_smul]
      exact (eq_neg_of_add_eq_zero_left ((by simpa only [add_assoc] using he))).symm

/-- **Conormal regularity at a pole.**  A solution of weight `lam` of a regular system with
conormal symbols and `y R` is conormal of every order below `lam`. -/
theorem isConormal_of_regularPole {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {A : F →L[ℝ] F} {a : Fin 3 → Coord → F →L[ℝ] F} {R : Coord → F →L[ℝ] F}
    {U : Coord → F}
    (h : RegularPole (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) (Pi.single 3 1)
      (fun j : Fin 3 => Pi.single j.castSucc 1) A a G m c ε W R)
    (hu : IsPoleSolution volume (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
      (Pi.single 3 1) (fun j : Fin 3 => Pi.single j.castSucc 1) A a lam W R U)
    (hlam : |lam| < m) (hσ : σ < lam) (ha : ∀ j, IsConormal 0 W (a j))
    (hR : IsConormal 0 W fun z => z 3 • R z) : IsConormal σ W U :=
  fun n => isConormalUpTo_of_regularPole hlam hσ n h hu ha hR

end KapustinWitten
