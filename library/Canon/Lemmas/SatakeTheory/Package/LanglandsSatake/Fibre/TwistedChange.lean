import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyTorsorSlices

/-!
# Twisted graphs of loops with one class

If polynomial loops `y = y' η₀` differ by an arc, then `η₀` is a polynomial arc, and its translate
to a point `s` carries the twisted graphs of `y` at `s` to those of `y'`: with `B = B' C` the
relation of `B` is that of `B'` after multiplication by `C` on the first window, which is the jet
at `s` of the translated arc.

## Main results

* `LanglandsSatake.scaledFrame_mul_scaledFrame`: products of scaled frames.
* `LanglandsSatake.exists_twistedGraph_eq`: the change of loop.
-/

noncomputable section

universe u

open LanglandsStatement Polynomial Matrix

open AlgebraicGeometry (LoopGroup ArcGroup)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

/-- Scaled frames multiply as their frames, the scales adding. -/
theorem scaledFrame_mul_scaledFrame {k : Type*} [Field k] {n : ℕ} (N M : ℕ)
    (B C : Matrix (Fin n) (Fin n) k[X]) :
    scaledFrame N B * scaledFrame M C = scaledFrame (N + M) (B * C) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, scaledFrame, Matrix.map_apply, map_sum, ← scaledSeries_mul]
  rw [Nat.cast_add, neg_add]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- An arc whose values are polynomials has scaled frames of those polynomials. -/
theorem scaledFrame_zero_eq_matrix {η : ArcGroup k H k} (j : Fin ρ.count)
    {C : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k[X]}
    (hC : ∀ a b, η.val.ofConv (ρ.coeff j a b) = (C a b : PowerSeries k)) :
    scaledFrame 0 C = ρ.matrix (ArcGroup.toLoopGroup k H k η) j := by
  refine Matrix.ext fun a b => ?_
  rw [scaledFrame, Matrix.map_apply, scaledSeries_apply, Nat.cast_zero, neg_zero,
    HahnSeries.single_zero_one, one_mul, ← hC]
  rfl

/-- **A polynomial loop differing by an arc has, at each point, the twisted graphs of the other
with the arc changed.** -/
theorem exists_twistedGraph_eq {y y' : LoopGroup k H k} {η₀ : ArcGroup k H k}
    (hy : y ∈ polynomialLoops k H) (hy' : y' ∈ polynomialLoops k H)
    (e : y = y' * ArcGroup.toLoopGroup k H k η₀) (a N : ℕ) (s : k) (η : ArcGroup k H k) :
    ∃ η₁ : ArcGroup k H k, ∀ (j : Fin ρ.count)
      (B B' : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k[X]),
      scaledFrame N B = ρ.matrix y j → scaledFrame N B' = ρ.matrix y' j →
        twistedGraph ρ a (N + a) N j s B η = twistedGraph ρ a (N + a) N j s B' η₁ := by
  have hη₀ : ArcGroup.toLoopGroup k H k η₀ ∈ polynomialLoops k H := by
    rw [show ArcGroup.toLoopGroup k H k η₀ = y'⁻¹ * y by rw [e, inv_mul_cancel_left]]
    exact mul_mem (inv_mem hy') hy
  obtain ⟨η', hη'⟩ := exists_arc_taylor hη₀ s
  choose P hP hP' using hη'
  refine ⟨η' * η, fun j B B' hB hB' => ?_⟩
  set C : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k[X] := Matrix.of fun c d => P (ρ.coeff j c d)
  set C' : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k[X] :=
    Matrix.of fun c d => P (HopfAlgebra.antipode k (ρ.coeff j c d))
  have hC : scaledFrame 0 C = ρ.matrix (ArcGroup.toLoopGroup k H k η₀) j :=
    scaledFrame_zero_eq_matrix ρ j fun c d => hP _
  have hC' : scaledFrame 0 C' = ρ.matrix (ArcGroup.toLoopGroup k H k η₀)⁻¹ j := by
    refine Matrix.ext fun c d => ?_
    rw [matrix_inv_apply, scaledFrame, Matrix.map_apply, scaledSeries_apply, Nat.cast_zero,
      neg_zero, HahnSeries.single_zero_one, one_mul]
    exact (congrArg (HahnSeries.ofPowerSeries ℤ k) (hP _)).symm
  have hone : C * C' = 1 := by
    refine scaledFrame_injective (N := 0) ?_
    have h : scaledFrame 0 (C * C') = scaledFrame 0 C * scaledFrame 0 C' :=
      (scaledFrame_mul_scaledFrame 0 0 C C').symm
    rw [h, hC, hC', (matrix_mul_inv ρ _ j).1]
    refine Matrix.ext fun c d => ?_
    rcases eq_or_ne c d with rfl | hcd <;>
      simp [scaledFrame, scaledSeries_apply, *]
  have hBB : B = B' * C := by
    refine scaledFrame_injective (N := N) ?_
    have h : scaledFrame N B' * scaledFrame 0 C = scaledFrame N (B' * C) :=
      scaledFrame_mul_scaledFrame N 0 B' C
    rw [← h, hB, hB', hC, e, MatrixRealisation.matrix_mul]
  have hjet : translatedJet ρ a j s ((ρ.jetMatrix j a).map (ArcGroup.jetPoint η' (2 * a))) =
      (windowMatrix ((X - Polynomial.C s) ^ (2 * a)) (2 * a) (2 * a) C).submatrix
        Equiv.ulift Equiv.ulift := by
    rw [map_jetMatrix_jetPoint ρ η' (C := C.map (taylor s)) fun c d i _ => by
        rw [hP']
        simp [C, Polynomial.coeff_coe],
      translatedJet_windowMatrix]
    refine congrArg (fun M => (windowMatrix _ _ _ M).submatrix Equiv.ulift Equiv.ulift) ?_
    ext1 c d
    simp [taylor_taylor]
  have hF : ((X - Polynomial.C s) ^ (2 * a)).Monic := (monic_X_sub_C s).pow _
  have hK : (X ^ (2 * N) : k[X]).Monic := monic_X_pow _
  ext x
  rw [mem_twistedGraph_iff, mem_twistedGraph_iff, hBB,
    mem_frameGraph_mul_iff hF (by rw [(monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C, mul_one])
      hK (by rw [hK.natDegree_mul hF, natDegree_X_pow, (monic_X_sub_C s).natDegree_pow,
        natDegree_X_sub_C, mul_one, ← mul_add]) B' (C := C) (C' := C')
      fun c d => by simp [hone],
    Sum.elim_comp_inl, Sum.elim_comp_inr, ← map_jetMatrix_jetPoint_mul, ← translatedJet_mul,
        ← Matrix.vecMul_vecMul,
    hjet]
  set W := windowMatrix ((X - Polynomial.C s) ^ (2 * a)) (2 * a) (2 * a) C
  set v := x ∘ Sum.inl ᵥ* translatedJet ρ a j s ((ρ.jetMatrix j a).map (η.jetPoint (2 * a)))
  have h : (fun q => v ⟨q⟩) ᵥ* W =
      fun q => (v ᵥ* W.submatrix Equiv.ulift Equiv.ulift) ⟨q⟩ := funext fun q => by
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv Equiv.ulift _ _ fun p => rfl).symm
  rw [h]

end SatakePackage.LanglandsSatake

end
