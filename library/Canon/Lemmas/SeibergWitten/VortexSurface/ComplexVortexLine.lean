/-
The signs of complex linear equations with complex unknowns at vortices.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FieldParts
import Canon.Lemmas.SeibergWitten.VortexSurface.QuaternionLimits

/-!
# Complex linear equations with complex unknowns at vortices

Further unknowns and equations for the linearised monopole equations are given by one-forms at the
vortices.  If each of these one-forms is followed by its product with the complex structure, and if
the terms of order zero are complex linear, the whole operator is complex linear.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.complexSigns_vortexLine_double`: it has the sign one.
-/

open FarFloer.Taubes MeasureTheory SeibergWitten SeibergWitten.LargeField
open SeibergWitten.VortexSurface
open scoped BoundedContinuousFunction Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

open PropertyP

private theorem pairI_part {k : ℕ} (x : Fin (k * 2) → ℝ) (a : Fin k) :
    pairI (k * 2) x (part a 0) = -x (part a 1) ∧ pairI (k * 2) x (part a 1) = x (part a 0) := by
  have h : 2 * (a : ℕ) + 1 < k * 2 := by have := a.2; omega
  have h' : 2 * (a : ℕ) < k * 2 := by omega
  have hs (g : ℕ →ᵇ ℝ) (i : Fin (k * 2)) : ((Tail.cons (k * 2)).symm g).1 i = g (i : ℕ) := rfl
  have hc (i : ℕ) (hi : i < k * 2) : (Tail.cons (k * 2) (x, 0) : ℕ →ᵇ ℝ) i = x ⟨i, hi⟩ := by
    have h1 := hs (Tail.cons (k * 2) (x, 0)) ⟨i, hi⟩
    rw [ContinuousLinearEquiv.symm_apply_apply] at h1
    exact h1.symm
  have h0 : part a 0 = ⟨2 * a, h'⟩ := Fin.ext (zero_add _)
  have h1 : part a 1 = ⟨2 * a + 1, h⟩ := Fin.ext (add_comm _ _)
  rw [h0, h1]
  constructor <;> simp [pairI, Tail.I, hs, hc, h, h']

/-- Complex linear operators with complex unknowns and equations have the sign one. -/
private theorem complexSigns_borderedBy_eq_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {J : E →L[ℝ] E} {J' : F →L[ℝ] F} (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    {T : E →L[ℝ] F} (hT : T ∘L J = J' ∘L T) {k l : ℕ} {ψ : Fin (k * 2) → F}
    (hψ : ∀ a, ψ (part a 1) = J' (ψ (part a 0))) {w : Fin (l * 2) → E →L[ℝ] ℝ}
    (hw : ∀ a x, w (part a 0) (J x) = -w (part a 1) x ∧ w (part a 1) (J x) = w (part a 0) x)
    (hi : (borderedBy T ψ w 0).IsInvertible) : complexSigns J J' (borderedBy T ψ w 0) = 1 := by
  refine complexOrientation_sign_eq_one hJ hJ' (D := fun _ : Unit => T) (fun _ => ?_)
    (even_two.mul_left k) (even_two.mul_left l) hi
    (ContinuousLinearMap.ext fun z => Prod.ext ?_ (funext fun i => ?_)) ()
  · rw [IsAlmostComplex, hT, sub_self]
    exact zero_mem _
  · show T (J z.1) + ∑ i, pairI (k * 2) z.2 i • ψ i = J' (T z.1 + ∑ i, z.2 i • ψ i)
    have h1 (x : F) : J' (J' x) = -x := DFunLike.congr_fun hJ' x
    rw [map_add, map_sum, sum_part, sum_part]
    refine congrArg₂ (· + ·) (DFunLike.congr_fun hT z.1) (Finset.sum_congr rfl fun a _ => ?_)
    rw [(pairI_part _ _).1, (pairI_part _ _).2, map_smul, map_smul, hψ, h1]
    module
  · show ((fun j => w j (J z.1)) + (0 : Matrix (Fin (l * 2)) _ ℝ).mulVec (pairI (k * 2) z.2)) i =
      pairI (l * 2) ((fun j => w j z.1) + (0 : Matrix (Fin (l * 2)) _ ℝ).mulVec z.2) i
    rw [Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, add_zero, ← part_divNat_modNat i]
    obtain hi | hi := Fin.exists_fin_two.1 ⟨i.modNat, rfl⟩ <;> rw [hi]
    · exact (hw _ _).1.trans (pairI_part (fun j => w j z.1) _).1.symm
    · exact (hw _ _).2.trans (pairI_part (fun j => w j z.1) _).2.symm

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
    WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
  (hG : IsComplexField D.pairs slicePairSymbol (structureOf G))

/-- The complex structure keeps lengths. -/
private theorem norm_fieldLpI (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    ‖fieldLpI hG f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
  filter_upwards [coeFn_fieldLpI hG f] with p hp
  rw [hp]
  exact (slicePair.symm.norm_map _).trans ((hG.norm_apply _ _).trans (slicePair.norm_map _))

private theorem inner_fieldLpI (f g : Lp PairSpace 2 D.metric.cylinder.volume) :
    ⟪fieldLpI hG f, fieldLpI hG g⟫ = ⟪f, g⟫ :=
  (⟨(fieldLpI hG).toLinearMap, norm_fieldLpI hG⟩ : Lp PairSpace 2 D.metric.cylinder.volume →ₗᵢ[ℝ]
    Lp PairSpace 2 D.metric.cylinder.volume).inner_map_map f g

variable {v : D.Slice → Fin 3 → ℝ} (hv : D.IsTurnStructure G v) {r a : ℝ} {φ : ℝ → D.Slice → ℍ[ℝ]}

include hv

/-- The complex structure multiplies the fields of further unknowns. -/
private theorem fieldLpI_quaternionLp (hφ : Continuous fun p : ℝ × D.Slice => ‖φ p.1 p.2‖)
    {h : ℝ → D.Slice → ℍ[ℝ]} (hh : IsCompactPath h) :
    fieldLpI hG (D.quaternionLp (borderField r φ h)) =
      D.quaternionLp (borderField r φ fun t y => h t y * imQ (-v y)) := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  have hv1 := (hv.contMDiff_and_dotProduct_self hG).1.continuous
  have hh' : IsCompactPath fun t y => h t y * imQ (-v y) :=
    hh.of_eq_zero (hh.1.mul (continuous_imQ.comp (hv1.comp continuous_snd).neg))
      fun t y h0 => by rw [h0, zero_mul]
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldLpI hG (D.quaternionLp (borderField r φ h)),
    coeFn_quaternionLp hU (hh.borderField hφ r),
    coeFn_quaternionLp hU (hh'.borderField hφ r)] with p h1 h2 h3
  have h4 := hv (borderField r φ h) p
  rw [quaternionPath_eq hU, quaternionPath_eq hU] at h4
  rw [h1, h2, h3]
  refine (congrArg slicePair.symm h4).trans ((slicePair.symm_apply_apply _).trans
    (congrArg (U p) ?_))
  have h5 : imQ (-v p.2) = -imQ (v p.2) := imQCLM.map_neg _
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    simp [VortexSurface.turnPair, borderField, h5]

/-- **Complex linear equations** with complex unknowns and equations at vortices have the complex
sign one. -/
theorem complexSigns_vortexLine_double {b : ℝ →ᵇ D.ZeroTerm}
    (hb : ∀ t, hG.IsLinearTerm D.isParallelSymbol_slicePairSymbol (b t))
    (hφ : Continuous fun p : ℝ × D.Slice => ‖φ p.1 p.2‖) {c : FunctionBorder D.Slice}
    (hc : c.IsCompact) (hi : (D.vortexLine r a b φ (c.double (-v)) 0).IsInvertible) :
    complexSigns (fieldJetsI hG) (fieldLpI hG) (D.vortexLine r a b φ (c.double (-v)) 0) = 1 := by
  have hu (i : Fin c.m) : (c.double (-v)).unknown (part i 0) = c.unknown i ∧
      (c.double (-v)).unknown (part i 1) = fun t y => c.unknown i t y * imQ (-v y) := by
    simp [FunctionBorder.double, divNat_part, modNat_part]
  have he (j : Fin c.n) : (c.double (-v)).equation (part j 0) = c.equation j ∧
      (c.double (-v)).equation (part j 1) = fun t y => c.equation j t y * imQ (-v y) := by
    simp [FunctionBorder.double, divNat_part, modNat_part]
  refine complexSigns_borderedBy_eq_one (fieldJetsI_comp_fieldJetsI hG) (fieldLpI_comp_fieldLpI hG)
    (line_comp_fieldJetsI hG hb) (fun i => ?_) (fun j x => ?_) hi
  · rw [(hu i).1, (hu i).2, map_smul, fieldLpI_quaternionLp hG hv hφ (hc.1 i)]
  · have h1 : a • D.quaternionLp (borderField r φ ((c.double (-v)).equation (part j 1))) =
        fieldLpI hG
          (a • D.quaternionLp (borderField r φ ((c.double (-v)).equation (part j 0)))) := by
      rw [(he j).1, (he j).2, map_smul, fieldLpI_quaternionLp hG hv hφ (hc.2 j)]
    have h2 (f g : Lp PairSpace 2 D.metric.cylinder.volume) : ⟪f, fieldLpI hG g⟫ =
        -⟪fieldLpI hG f, g⟫ := by
      have h2 : fieldLpI hG (fieldLpI hG g) = -g := DFunLike.congr_fun (fieldLpI_comp_fieldLpI hG) g
      rw [← inner_fieldLpI hG, h2, inner_neg_right]
    have h3 := jetValue_fieldJetsI hG x
    exact ⟨(congrArg (⟪_, ·⟫) h3).trans ((h2 _ _).trans (congrArg (-⟪·, _⟫) h1.symm)),
      (congrArg₂ (⟪·, ·⟫) h1 h3).trans (inner_fieldLpI hG _ _)⟩

end FurtherProofs.MonopoleKnot.SliceDatum
