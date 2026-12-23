/-
An invariant function of two points of a matrix group that generate the matrices.
-/
import Canon.Lemmas.StatementNotions.SurfaceRelations.NonZeroDivisor

/-!
# Pairs of points that generate the matrices of a group

Let the trace form be nondegenerate on an algebra of matrices that contains a matrix group, and let
two points of the group generate this algebra.  The determinant of the traces of products of words
in two points is a function on the pairs of points.  It is invariant under conjugation, and where it
does not vanish the points generate the algebra, too.

## Main definitions

* `StatementNotions.CentreHigher.wordMatrix`: the matrix of a word in two points.
* `StatementNotions.CentreHigher.wordFunction`: the determinant.

## Main results

* `StatementNotions.CentreHigher.exists_handleFunction`: a function of one handle of a surface.
-/

open AffineGroup ChainFactorization.ClassicalCharacterVariety Module TensorProduct
open Algebra.TensorProduct StatementNotions.SurfaceRelations

noncomputable section

namespace StatementNotions.CentreHigher

variable {N r : ℕ} {H : Type} [CommRing H] [HopfAlgebra ℂ H] {c : Fin N → Fin N → H}
  (hc : FDComod.IsComatrix (k := ℂ) c)

section

variable {B B' : Type*} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B']

/-- The matrix of a word in two points. -/
def wordMatrix (x : Fin 2 → Points ℂ H B) : FreeMonoid (Fin 2) →* GL (Fin N) B :=
  FreeMonoid.lift fun i => pointMatrix hc B (x i)

/-- The determinant of the traces of products of words. -/
def wordFunction (w : Fin r → FreeMonoid (Fin 2)) (x : Fin 2 → Points ℂ H B) : B :=
  (Matrix.of fun i j => (wordMatrix hc x (w i * w j)).1.trace).det

theorem map_wordFunction (φ : B →ₐ[ℂ] B') (w : Fin r → FreeMonoid (Fin 2))
    (x : Fin 2 → Points ℂ H B) :
    φ (wordFunction hc w x) = wordFunction hc w fun i => Points.map φ (x i) := by
  have h (v : FreeMonoid (Fin 2)) : wordMatrix hc (fun i => Points.map φ (x i)) v =
      Matrix.GeneralLinearGroup.map φ.toRingHom (wordMatrix hc x v) :=
    DFunLike.congr_fun (FreeMonoid.hom_eq (g := (Matrix.GeneralLinearGroup.map φ.toRingHom).comp
      (wordMatrix hc x)) fun i => by
        simp only [wordMatrix, FreeMonoid.lift_eval_of, MonoidHom.comp_apply]
        rfl) v
  rw [wordFunction, wordFunction, AlgHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  rw [Matrix.of_apply, h]
  exact AddMonoidHom.map_trace φ.toRingHom.toAddMonoidHom (wordMatrix hc x (w i * w j)).1

theorem wordFunction_conj (w : Fin r → FreeMonoid (Fin 2)) (x : Fin 2 → Points ℂ H B)
    (y : Points ℂ H B) :
    wordFunction hc w (fun i => MulAut.conj y (x i)) = wordFunction hc w x := by
  have h (v : FreeMonoid (Fin 2)) : wordMatrix hc (fun i => MulAut.conj y (x i)) v =
      MulAut.conj (pointMatrix hc B y) (wordMatrix hc x v) :=
    DFunLike.congr_fun (FreeMonoid.hom_eq (g := (MulAut.conj (pointMatrix hc B y)).toMonoidHom.comp
      (wordMatrix hc x)) fun i => by simp [wordMatrix]) v
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  rw [Matrix.of_apply, Matrix.of_apply, h]
  exact Matrix.trace_units_conj _ _

end

/-- A function of one handle as a function of its two points. -/
theorem handleFunction_wordFunction {g : ℕ} (n : Fin g) (w : Fin r → FreeMonoid (Fin 2)) :
    handleFunction n (wordFunction hc w
      ![Points.of includeLeft, Points.of includeRight]) =
      wordFunction hc w ![universalPoint H g (.inl n), universalPoint H g (.inr n)] := by
  rw [map_wordFunction]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i
  · exact Points.ext fun a => DFunLike.congr_fun (productMap_left _ _) a
  · exact Points.ext fun a => DFunLike.congr_fun (productMap_right _ _) a

/-- The words in two points span the algebra that the points generate. -/
theorem span_range_wordMatrix (x : Fin 2 → Points ℂ H ℂ) :
    Submodule.span ℂ (Set.range fun v => (wordMatrix hc x v).1) = Subalgebra.toSubmodule
      (Algebra.adjoin ℂ (Set.range fun i => (pointMatrix hc ℂ (x i)).1)) := by
  have h : (Units.coeHom _).comp (wordMatrix hc x) =
      FreeMonoid.lift fun i => (pointMatrix hc ℂ (x i)).1 :=
    FreeMonoid.hom_eq fun i => by simp [wordMatrix]
  rw [Algebra.adjoin_eq_span, ← FreeMonoid.mrange_lift, ← h]
  rfl

/-- Where the function does not vanish the words are independent. -/
theorem linearIndependent_wordMatrix {w : Fin r → FreeMonoid (Fin 2)} {x : Fin 2 → Points ℂ H ℂ}
    (h : wordFunction hc w x ≠ 0) : LinearIndependent ℂ fun i => (wordMatrix hc x (w i)).1 := by
  refine Fintype.linearIndependent_iff.2 fun v hv => ?_
  by_contra! h0
  obtain ⟨i, hi⟩ := h0
  refine h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, fun h => hi (congrFun h i), funext fun i => ?_⟩)
  have := congrArg (fun a => ((wordMatrix hc x (w i)).1 * a).trace) hv
  simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.trace_sum, mul_comm] using this

/-- **An invariant function of one handle** that does not vanish at two points which generate the
matrices of the group.  Where it does not vanish the points of the handle generate them, too. -/
theorem exists_handleFunction {R : Subalgebra ℂ (Matrix (Fin N) (Fin N) ℂ)}
    (hR : ∀ x : Points ℂ H ℂ, (pointMatrix hc ℂ x).1 ∈ R)
    (htr : ∀ u ∈ R, (∀ b ∈ R, (b * u).trace = 0) → u = 0) {x : Fin 2 → Points ℂ H ℂ}
    (hx : R ≤ Algebra.adjoin ℂ (Set.range fun i => (pointMatrix hc ℂ (x i)).1)) {g : ℕ}
    (n : Fin g) : ∃ F : H ⊗[ℂ] H, F ≠ 0 ∧
      RepRing.mk H g (handleFunction n F) ∈ CoordinateRing H g ∧
      ∀ ρ : Representation H g, ρ.eval (RepRing.mk H g (handleFunction n F)) ≠ 0 →
        R ≤ Algebra.adjoin ℂ (Set.range fun i => (pointMatrix hc ℂ (ρ.1 i)).1) := by
  obtain ⟨f, hf, hfR, hfi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ
    (Set.range fun v => (wordMatrix hc x v).1)
  choose w hw using hf
  have hle (y : Fin 2 → Points ℂ H ℂ) :
      Submodule.span ℂ (Set.range fun v => (wordMatrix hc y v).1) ≤ Subalgebra.toSubmodule R := by
    rw [span_range_wordMatrix]
    exact Algebra.adjoin_le (Set.range_subset_iff.2 fun i => hR _)
  have hxR := (hle x).antisymm ((span_range_wordMatrix hc x).symm ▸ hx)
  have h0 : wordFunction hc w x ≠ 0 := fun h => by
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    refine hv (funext (Fintype.linearIndependent_iff.1 hfi v (htr _ (hxR.le (hfR.le (sum_mem
      fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))) fun b hb => ?_)))
    have hb' := hfR.ge (hxR.ge hb)
    clear hb
    induction hb' using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      have := congrFun hv0 i
      simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.trace_sum, hw, mul_comm] using this
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul, Matrix.trace_add, ha, hb, add_zero]
    | smul t b _ hb => rw [smul_mul_assoc, Matrix.trace_smul, hb, smul_zero]
  refine ⟨wordFunction hc w ![Points.of includeLeft,
    Points.of includeRight], fun h => h0 ?_, ?_, fun ρ hρ => ?_⟩
  · have h1 := congrArg (productMap (x 0).hom (x 1).hom) h
    rw [map_wordFunction, map_zero] at h1
    rw [← h1]
    refine congrArg _ (funext fun i => Points.ext fun a => ?_)
    fin_cases i
    · exact (DFunLike.congr_fun (productMap_left _ _) a).symm
    · exact (DFunLike.congr_fun (productMap_right _ _) a).symm
  · rw [handleFunction_wordFunction, map_wordFunction]
    change conjAction H g _ = includeLeft _
    rw [map_wordFunction, map_wordFunction]
    refine Eq.trans (congrArg _ (funext fun i => ?_)) (wordFunction_conj hc w _ (conjugator H g))
    fin_cases i
    · exact map_framedLift_universalPoint (conjugatePoint H g) (.inl n)
    · exact map_framedLift_universalPoint (conjugatePoint H g) (.inr n)
  · have hy : (fun i => Points.map ρ.eval (Points.map (RepRing.mk H g)
        (![universalPoint H g (.inl n), universalPoint H g (.inr n)] i))) =
          ![ρ.1 (.inl n), ρ.1 (.inr n)] := funext fun i => by
      fin_cases i
      · exact map_framedLift_universalPoint ρ.1 (.inl n)
      · exact map_framedLift_universalPoint ρ.1 (.inr n)
    rw [handleFunction_wordFunction, map_wordFunction, map_wordFunction, hy] at hρ
    have h1 := linearIndependent_wordMatrix hc hρ
    generalize hσ : ![ρ.1 (.inl n), ρ.1 (.inr n)] = σ at h1
    have h2 := Submodule.span_mono (R := ℂ)
      (Set.range_comp_subset_range w fun v => (wordMatrix hc σ v).1)
    have h3 := Submodule.eq_of_le_of_finrank_eq (h2.trans (hle σ)) ((finrank_span_eq_card h1).trans
      ((Fintype.card_fin _).trans (congrArg (fun S : Submodule ℂ _ => finrank ℂ S) hxR)))
    refine fun a ha => Algebra.adjoin_le (Set.range_subset_iff.2 fun i => ?_)
      ((span_range_wordMatrix hc σ).le (h2 (h3.ge ha)))
    rw [← hσ]
    fin_cases i
    exacts [Algebra.subset_adjoin ⟨.inl n, rfl⟩, Algebra.subset_adjoin ⟨.inr n, rfl⟩]

end StatementNotions.CentreHigher
