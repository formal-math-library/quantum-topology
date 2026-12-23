/-
Official lines: data for stopped fields and rigid solutions, read backwards.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Opposite
import Canon.Lemmas.MonopoleFloer.Stable.LinesBetween
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingData
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantStart
import Canon.Lemmas.SeibergWitten.VortexSurface.PathColumns
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedLine
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidFlow
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# Official lines

Monopole Floer theory of a three-manifold with a contact form counts solutions for the opposite
orientation. If the time runs backwards and the frame is the opposite one, a stopped field gives
data for the monopole equations on a moving cylinder, and its rigid solutions are those of the data.

## Main results

* `SeibergWitten.HeegaardPlug.IsMovingField.exists_dataPath_reverse`: the data.
* `SeibergWitten.HeegaardPlug.exists_isRigidLine`: the solutions.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **Data for a stopped field in the opposite frame**, read backwards. -/
theorem IsMovingField.exists_dataPath_reverse {o : Manifold.Orientation (𝓡 3) M}
    {F : ℝ → ExactField o} {A : Set M} {G G' : ExactField o} (hF : IsMovingField F A G G')
    {n : M → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ y, n y ≠ 0) (r : ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ (P : DataPath M) (L : TimeLine (-(R + 2)) (R + 2)),
      (∀ t, P.frame t = fun k y => -G.frame k y) ∧ P.direction = n ∧
        (∀ t, P.form t = r • stoppedField F G G' R (-t)) ∧ ∀ t, P.form (L.toFun t) = P.form t := by
  obtain ⟨P, h1, h2, h3⟩ := hF.exists_dataPath hn hn0 r R
  have hc : ContDiff ℝ ∞ fun t => Real.smoothTransition (t - (R + 1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  let L : TimeLine (-(R + 2)) (R + 2) :=
    { toFun := fun t => t + Real.smoothTransition (t - (R + 1)) * (R + 2 - t) -
        Real.smoothTransition (-t - (R + 1)) * (R + 2 + t)
      contDiff := (contDiff_id.add (hc.mul (contDiff_const.sub contDiff_id))).sub
        ((hc.comp contDiff_neg).mul (contDiff_const.add contDiff_id))
      bound := R + 2
      one_le_bound := by linarith
      eq_left := fun t ht => by
        rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith)]
        ring
      eq_right := fun t ht => by
        rw [Real.smoothTransition.zero_of_nonpos (x := -t - (R + 1)) (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith)]
        ring }
  have h4 {t : ℝ} (ht : R + 1 ≤ t) : R + 1 ≤ L.toFun t ∧ R + 1 ≤ -L.toFun (-t) := by
    have h5 : Real.smoothTransition (-t - (R + 1)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have h6 : R + 1 ≤ t + Real.smoothTransition (t - (R + 1)) * (R + 2 - t) := by
      rcases le_total t (R + 2) with h | h
      · exact ht.trans (le_add_of_nonneg_right
          (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 h)))
      · rw [Real.smoothTransition.one_of_one_le (by linarith)]
        linarith
    simp only [L, neg_neg, h5]
    constructor <;> linarith
  refine ⟨(P.comp contDiff_neg).opposite, L, fun t => congrArg (fun f k y => -f k y) (h1 (-t)), h2,
    fun t => h3 (-t), fun t => ?_⟩
  show P.form (-L.toFun t) = P.form (-t)
  rw [h3, h3]
  rcases le_total t (-(R + 1)) with ht | ht
  · have ht' : R + 1 ≤ -t := le_neg_of_le_neg ht
    have h5 := (h4 ht').2
    rw [neg_neg] at h5
    rw [(stoppedField_of_le hR h5).2, (stoppedField_of_le hR ht').2]
  rcases le_total (R + 1) t with ht' | ht'
  · rw [(stoppedField_of_le hR (h4 ht').1).1, (stoppedField_of_le hR ht').1]
  · have h5 : L.toFun t = t := by
      simp only [L]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    rw [h5]

-- In the conclusion the left end is gauge transformed. Transforming the line and its right end
-- instead would be the same up to gauge.
/-- **Official lines**: solutions for moving one-forms, read backwards in the opposite frame, are
solutions for data with this frame. If they are isolated for given values of some clocks, and the
linearised equations have as many columns as there are clocks, they are rigid. -/
theorem exists_isRigidLine {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
    {w : ℝ → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice} (hxy : HasMonopoleEnds he u w x y)
    (hz : IsMovingLine he u w x y z) {m : ℕ} {b : Fin m → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hbc : ∀ i, HasCompactSupport (b i)) {η : Fin m → D.Slice → Fin 3 → ℝ}
    (hη : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i))
    (hW : IsRigidWith he u (fun i => clockField he (b i) (η i)) z)
    (hC : HasColumns he u m (fun t q => imQ ((z t).1 q)) fun t => (z t).2)
    (ht : ∀ t, IsTame D.isLocalFrameOn D.field fun _ => (w (-t), 0)) {S : ℝ} (hS : -(1 / 2) ≤ S)
    (hw : ∀ t, S ≤ t → w (-t) = w (-S) ∧ w t = w S) :
    ∃ g ∈ gaugeGroup D.Slice, D.IsRigidLine (fun t => w (-t)) S (fun i t => b i (-t)) η
      (oppositeField (gaugeField he u g y)) (oppositeField x) (reverseField z) := by
  -- the solution and the ends, read backwards
  obtain ⟨-, -, -, g, hg, h1⟩ := id hz
  obtain ⟨h0, S', w₀, w₁, h2, h3, h4⟩ := hxy.reverse (he' := D.isLocalFrameOn) ho
  have h5 : w (- -S) = w₀ := by
    rw [neg_neg, ← (hw _ (le_max_left S S')).2, ← h2 _ (neg_le_neg (le_max_right S S'))]
    exact congrArg w (neg_neg _).symm
  have h6 : w (-S) = w₁ := by
    rw [← (hw _ (le_max_left S S')).1, ← h3 _ (le_max_right S S')]
  have h7 := tendsToField_reverseField ho tendsto_neg_atBot_atTop h1
  have h8 := tendsToField_reverseField ho tendsto_neg_atTop_atBot hz.tendsto_atBot
  have h9 : IsMovingLine D.isLocalFrameOn D.field (fun t => w (-t))
      (oppositeField (gaugeField he u g y)) (oppositeField x) (reverseField z) := by
    have h9 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : ℝ × D.Slice => (-p.1, p.2) :=
      (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact ⟨⟨(hz.smooth.1.comp h9).neg, hz.smooth.2.comp h9⟩,
      fun t => timeDeriv_reverseField (areOpposite_form ho (w (-t))) (hz.flow (-t)), h7, _,
      const_mem_gaugeGroup norm_one,
      (gaugeField_one (he := D.isLocalFrameOn) (u := D.field) _).symm ▸ h8⟩
  have h10 : (D.perturb (ht (-S))).IsNondegenerate (oppositeField (gaugeField he u g y)) := by
    have h := h4 _ (.inl rfl)
    simp only [← h5] at h
    exact ho.gaugeField he D.isLocalFrameOn g y ▸
      SliceDatum.IsNondegenerate.gaugeField (D := D.perturb (ht (-S))) h.2 hg
  have h11 : (D.perturb (ht S)).IsNondegenerate (oppositeField x) := by
    have h := h4 _ (.inr rfl)
    simp only [← h6] at h
    exact h.2
  have hbc' (i : Fin m) : HasCompactSupport fun t => b i (-t) :=
    (hbc i).comp_homeomorph (Homeomorph.neg ℝ)
  -- the clocks, read backwards
  have h12 : IsRigidWith D.isLocalFrameOn D.field
      (fun i => clockField D.isLocalFrameOn (fun t => b i (-t)) (η i)) (reverseField z) := by
    have h (i : Fin m) : clockField D.isLocalFrameOn (fun t => b i (-t)) (η i) =
        reversePair (clockField he (b i) (η i)) := by
      funext t p
      have h2 (j k l : Fin 3) := ho.structureFunction he D.isLocalFrameOn j k l p
      open SeibergWitten.LargeField in
      have h3 : (fun k => frameCurl D.isLocalFrameOn (fun j q => η i q j) k p) =
          -fun k => frameCurl he (fun j q => η i q j) k p := by
        funext k
        simp [frameCurl, ho.frameDeriv, h2]
        ring
      refine (WithLp.ofLp_injective 2) (Prod.ext ?_ rfl)
      exact (congrArg (fun v => (2 * b i (-t)) • imQ v) h3).trans
        ((congrArg (fun v => (2 * b i (-t)) • v) (imQ_neg _)).trans (smul_neg _ _))
    simp only [h]
    exact hW.reverse ho
  have h13 := hC.reverse (he' := D.isLocalFrameOn) ho
  have h14 (i : Fin m) :
      IsTestField univ (clockField D.isLocalFrameOn (fun t => b i (-t)) (η i)) :=
    isTestField_clockField ((hb i).comp contDiff_neg) (hbc' i) (hη i)
  exact ⟨g, hg, {
    neg_half_le := hS
    contMDiff_form := h0
    isTame := ht
    eq_left := fun h => by
      rw [neg_neg]
      exact (hw _ (le_neg_of_le_neg h)).2
    eq_right := fun h => (hw _ h).1
    isNondegenerate_left := h10
    isNondegenerate_right := h11
    contDiff_weight := fun i => (hb i).comp contDiff_neg
    hasCompactSupport_weight := hbc'
    contMDiff_test := hη
    isMovingLine := h9
    tendsto_atTop := h8
    flow_eq := SliceDatum.flow_eq_of_isRigidWith (D := D.perturb (ht 0))
      (c := ((w (-0), 0) : MonopoleFloer.Field D.Slice)) rfl (ht (-S)) (ht S) h10 h11 h9.smooth
      h7 h8 h14 h12 h13
    isRigidWith := h12 }⟩

end SeibergWitten.HeegaardPlug
