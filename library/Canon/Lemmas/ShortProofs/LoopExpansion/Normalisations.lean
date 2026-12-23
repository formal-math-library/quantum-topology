/-
The loop parts of the logarithm of the integral in the two normalisations.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.ConnectedSum
import Canon.Lemmas.SkeinStructure.LoopExpansion.InverseWheeling
import Canon.Lemmas.SkeinStructure.LoopExpansion.LogLoops
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullMove.GroupLike
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullMove.Wheeling

/-!
# Inverse wheeling and the normalisations, loop degree by loop degree

The inverse of the Wheeling map changes no part with at most one loop of the logarithm of a series
whose diagrams have at most as many legs as trivalent vertices, and the logarithm of the wheels
element has one loop only.  Hence the two normalisations of `log Z` differ in the part with one
loop alone.

## Main results

* `Kontsevich.LoopExpansion.finalFramedIntegral_mul_inverse_apply_one_eq_zero`: the normalised
  integral has no term of degree one.
* `ShortProofs.LoopExpansion.loopPart_log_wheelsElement`: the loop parts of `log Ω`.
* `ShortProofs.LoopExpansion.loopPart_one_openLogIntegral`: the part with one loop of `log Z`
  needs no Wheeling.
-/

noncomputable section

namespace Kontsevich.LoopExpansion

open scoped Manifold

/-- The normalised integral has no term of degree one. -/
theorem finalFramedIntegral_mul_inverse_apply_one_eq_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ((finalFramedIntegral K 0 * Ring.inverse (finalFramedIntegral hump 0)) 1 :
      ChordDiagram.Space ℂ 1) = 0 := by
  have hu := ChordDiagram.Space.Completed.isUnit_of_apply_zero _
    (finalFramedIntegral_apply_zero hump 0)
  have h1 := congrArg (fun x : ChordDiagram.Space.Completed ℂ 1 =>
    (x 1 : ChordDiagram.Space ℂ 1)) (Ring.mul_inverse_cancel _ hu)
  simp only [ChordDiagram.Space.Completed.mul_apply_one, finalFramedIntegral_apply_zero,
    finalFramedIntegral_apply_one, Pi.zero_apply, Int.cast_zero, zero_div, zero_smul, zero_mul,
    one_mul, add_zero, ChordDiagram.Space.Completed.one_apply, one_ne_zero, if_false] at h1
  rw [ChordDiagram.Space.Completed.mul_apply_one, finalFramedIntegral_apply_one, h1]
  simp

end Kontsevich.LoopExpansion

namespace ShortProofs.LoopExpansion

open Jacobi Jacobi.TangleSpace SkeinStructure.LoopExpansion
open scoped Manifold

variable {k : Type*} [Field k] [CharZero k]

/-- Gluing a diagram with `e` vertices and `e` legs raises the Euler degree by `2 e`. -/
theorem diffOp_mem_eulerFiltration_add {e p : ℕ} {c : OpenSpace k}
    (hc : c ∈ OpenSpace.balancedPart k e) {x : OpenSpace k}
    (hx : x ∈ eulerFiltration k (fun _ : Unit => SiteKind.asterisk) p) :
    diffOp k () (Or.inl rfl) c x ∈
      eulerFiltration k (fun _ : Unit => SiteKind.asterisk) (p + 2 * e) := by
  have h1 : eulerFiltration k (fun _ : Unit => SiteKind.asterisk) p ≤
      (eulerFiltration k (fun _ : Unit => SiteKind.asterisk) (p + 2 * e)).comap
        (diffOp k () (Or.inl rfl) c) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine OpenSpace.balancedPart_le_comap
      ((diffOp k () (Or.inl rfl)).flip (of k (fun _ : Unit => SiteKind.asterisk) D))
      (eulerFiltration k (fun _ : Unit => SiteKind.asterisk) (p + 2 * e)) e
      (fun C hV hL => ?_) hc
    classical
    rw [LinearMap.flip_apply, diffOp_of_of, TangleDiagram.diffOp]
    refine Submodule.sum_mem _ fun φ _ => ?_
    split_ifs with hφ
    · refine of_mem_eulerFiltration ?_
      have hv := TangleDiagram.card_V_glueInto C D φ hφ.2
      have hl := TangleDiagram.card_L_glueInto C D φ hφ.2
      omega
    · exact Submodule.zero_mem _
  exact h1 hx

/-- Diagrams with more trivalent vertices than legs have at least two loops. -/
theorem loopComponent_eq_zero_of_pos {R : Type*} [CommRing R] {n p : ℕ} (hn : n ≤ 1) (hp : 0 < p)
    {x : OpenSpace R} (hx : x ∈ eulerFiltration R (fun _ : Unit => SiteKind.asterisk) p) :
    loopComponent R n x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [loopComponent_of, if_neg]
    rintro ⟨-, h⟩
    omega
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

/-- **Inverse wheeling and low loop degrees.** On a term whose diagrams have at most as many legs
as trivalent vertices the inverse of the Wheeling map changes no part with at most one loop. -/
theorem loopComponent_component_wheelingEquiv_symm {n d : ℕ} (hn : n ≤ 1)
    {y : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hy : GradedCompletion.component _ d y ∈
      eulerFiltration k (fun _ : Unit => SiteKind.asterisk) 0) :
    loopComponent k n (GradedCompletion.component _ d ((wheelingEquiv k).symm y)) =
      loopComponent k n (GradedCompletion.component _ d y) := by
  have hw : ∀ x, GradedCompletion.component _ d (wheelingEquiv k x) =
      wheelingMap k () (Or.inl rfl) (GradedCompletion.component _ d x) := fun x =>
    GradedCompletion.component_mapL (wheelingMap k () (Or.inl rfl))
      (fun _ _ hx => Jacobi.wheelingMap_mem_degreePart k () (Or.inl rfl) hx) d x
  obtain ⟨Ω', hb, N, he⟩ := exists_component_wheelingEquiv_symm_eq d y
  set z := GradedCompletion.component _ d ((wheelingEquiv k).symm y) with hz
  have hz0 : z ∈ eulerFiltration k (fun _ : Unit => SiteKind.asterisk) 0 := by
    rw [he, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun e _ =>
      diffOp_mem_eulerFiltration (hb e) hy
  obtain ⟨P, hΩ, hP0, hPb, -⟩ := exists_wheelsElement_eq_exp k
  obtain ⟨M, hM⟩ := exists_mem_legsLE k (fun _ : Unit => SiteKind.asterisk) () z
  have hyz : GradedCompletion.component _ d y = wheelingMap k () (Or.inl rfl) z := by
    rw [hz, ← hw, LinearEquiv.apply_symm_apply]
  rw [hyz, wheelingMap_eq_diffOpUpTo k () (Or.inl rfl) hM, diffOpUpTo_apply, LinearMap.sum_apply, Finset.sum_range_succ', component_zero_wheelsElement, map_add, map_sum,
    Finset.sum_eq_zero fun j _ => ?_, zero_add, diffOp_one_eq_id, LinearMap.id_apply]
  have hbal : GradedCompletion.component _ (j + 1) (wheelsElement k) ∈
      OpenSpace.balancedPart k (j + 1) := by
    rw [hΩ]
    exact GradedCompletion.component_exp_mem P hPb (j + 1)
  exact loopComponent_eq_zero_of_pos hn one_pos
    (eulerFiltration_anti (show 1 ≤ 0 + 2 * (j + 1) by omega)
      (diffOp_mem_eulerFiltration_add hbal hz0))

/-- The inverse of the Wheeling map keeps the constant term `1`. -/
theorem component_zero_wheelingEquiv_symm
    {y : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hy : GradedCompletion.component _ 0 y = 1) :
    GradedCompletion.component _ 0 ((wheelingEquiv k).symm y) = 1 := by
  have hw : ∀ x, GradedCompletion.component _ 0 (wheelingEquiv k x) =
      wheelingMap k () (Or.inl rfl) (GradedCompletion.component _ 0 x) := fun x =>
    GradedCompletion.component_mapL (wheelingMap k () (Or.inl rfl))
      (fun _ _ hx => Jacobi.wheelingMap_mem_degreePart k () (Or.inl rfl) hx) 0 x
  refine (wheelingMap_bijective (k := k) (κ := fun _ : Unit => SiteKind.asterisk) ()
    (Or.inl rfl)).1 ?_
  rw [← hw, LinearEquiv.apply_symm_apply, hy, wheelingMap_one]

/-- **The loop parts of the logarithm of the wheels element**: it has one loop only. -/
theorem loopPart_log_wheelsElement (n : ℕ) :
    loopPart k n (GradedCompletion.log (wheelsElement k)) =
      if n = 1 then GradedCompletion.log (wheelsElement k) else 0 := by
  refine GradedCompletion.ext fun d => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [component_loopPart, GradedCompletion.component_zero_log, map_zero]
    split_ifs
    exacts [(GradedCompletion.component_zero_log _).symm, (map_zero _).symm]
  rw [component_loopPart_log n (component_zero_wheelsElement k) hd,
    loopComponent_component_wheelsElement k n hd]
  split_ifs
  · set P : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
      ⟨PowerSeries.mk fun m => algebraMap ℚ k (modifiedBernoulli m) • wheel k m, fun m => by
        rw [PowerSeries.coeff_mk]
        exact Submodule.smul_mem _ _ (wheel_mem_degreePart k m)⟩ with hP
    have hcomp : ∀ m, GradedCompletion.component _ m P =
        algebraMap ℚ k (modifiedBernoulli m) • wheel k m := fun m =>
      PowerSeries.coeff_mk m fun m => algebraMap ℚ k (modifiedBernoulli m) • wheel k m
    have h0 : GradedCompletion.component _ 0 P = 0 := by
      rw [hcomp, modifiedBernoulli_zero, map_zero, zero_smul]
    rw [show wheelsElement k = GradedCompletion.exp P from rfl, GradedCompletion.log_exp h0, hcomp]
  · rw [map_zero]

open Kontsevich in
/-- Every term of the normalised integral of a Morse knot has at most as many legs as trivalent
vertices. -/
theorem component_normalizedOpenIntegral_mem_eulerFiltration
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse)
    (d : ℕ) :
    GradedCompletion.component _ d (normalizedOpenIntegral K) ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.asterisk) 0 := by
  obtain ⟨h0, hG⟩ := isComulSquare_finalFramedIntegral_mul_inverse hK
  have h1 := Kontsevich.LoopExpansion.finalFramedIntegral_mul_inverse_apply_one_eq_zero K
  obtain ⟨x, hx, hxy⟩ := mem_map_symmetrizationAt_eulerFiltration
    (ofChordSpace_mem_eulerFiltration_zero h0 hG h1 d)
  rw [SkeinStructure.normalizedOpenIntegral_eq K hK]
  refine Eq.subst (motive := fun y => y ∈ eulerFiltration ℂ (fun _ : Unit => SiteKind.asterisk) 0)
    ?_ hx
  exact (symmetrizationAt_bijective_of_circle (k := ℂ) (s := ())
    (κ := fun _ : Unit => SiteKind.asterisk) (κ' := fun _ : Unit => SiteKind.circle)
    ⟨Or.inl rfl, rfl⟩ (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)).1
    (hxy.trans (Kontsevich.symmetrizationAt_component_symmetrizationInverse _ d).symm)

open Kontsevich in
/-- **The part with one loop of `log Z` needs no Wheeling**: it is that of the logarithm of the
normalised integral, which the Alexander polynomial gives. -/
theorem loopPart_one_openLogIntegral
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsMorse) :
    loopPart ℂ 1 (openLogIntegral K) =
      loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K)) := by
  obtain ⟨h0, -⟩ := isComulSquare_finalFramedIntegral_mul_inverse hK
  have hN : GradedCompletion.component _ 0 (normalizedOpenIntegral K) = 1 := by
    rw [SkeinStructure.normalizedOpenIntegral_eq K hK]
    exact component_zero_symmetrizationInverse h0
  have hW := component_zero_wheelingEquiv_symm hN
  refine GradedCompletion.ext fun d => ?_
  rw [SkeinStructure.openLogIntegral_eq]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [component_loopPart, GradedCompletion.component_zero_log, map_zero]
  rw [component_loopPart_log 1 hW hd, component_loopPart_log 1 hN hd,
    loopComponent_component_wheelingEquiv_symm le_rfl
      (component_normalizedOpenIntegral_mem_eulerFiltration hK d)]

end ShortProofs.LoopExpansion

end
