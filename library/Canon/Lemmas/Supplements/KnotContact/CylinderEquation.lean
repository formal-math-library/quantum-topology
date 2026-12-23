/-
The linearised equation on the cylinder over a Reeb chord.
-/
import Canon.Lemmas.KnotContact.HalfPlane.TwoEnds
import Canon.Lemmas.KnotContact.LongAxisCapping

/-!
# The linearised equation on the cylinder over a chord

For `flowStructure` the linearised equation along the cylinder over a chord is the plain one on the
half plane without the origin.  It can be solved in each coordinate whose boundary values turn by an
angle `π a` with `0 ≤ a < 1`: dividing by `z ^ a` makes the boundary values real, and the equation
with two ends is solved in a part for each end.

## Main results

* `KnotContact.LongAxisCapping.exists_coordinate_solution`: one coordinate.
* `KnotContact.LongAxisCapping.coneCondition_scale`: the boundary condition on a ray of covectors.
* `Supplements.CylinderEquation.exists_solution`: the three coordinates.
-/

noncomputable section

open Set Filter KnotContact
open scoped RealInnerProductSpace ContDiff Topology ComplexConjugate
open Complex (I)

namespace KnotContact.LongAxisCapping

/-! ### One coordinate -/

theorem contDiffAt_halfLog {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    ContDiffAt ℝ ∞ halfLog z :=
  (((analyticAt_clog (mem_slitPlane hz h0)).contDiffAt.comp z
    (contDiffAt_const.mul contDiffAt_id)).add contDiffAt_const).restrict_scalars ℝ

/-- The equation with values on the lines of `c z ^ a` has a solution that dies at the origin and
tends to a multiple of `c` at infinity, which is zero unless `a = 0`. -/
theorem exists_coordinate_solution {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) {c : ℂ} (hc : c ≠ 0)
    {φ : ℂ → ℂ} (hφ : ContDiffOn ℝ ∞ φ (upperHalf \ {0}))
    (hi : IsExpBelow 0 fun w => conj (Complex.exp w) * φ (Complex.exp w))
    (ho : IsExpBelow 0 fun w =>
      conj (Complex.exp (endFlip w)) * φ (Complex.exp (endFlip w))) :
    ∃ (u : ℂ → ℂ) (ρ : ℝ), ContDiffOn ℝ ∞ u (upperHalf \ {0}) ∧ (a ≠ 0 → ρ = 0) ∧
      (∀ s : ℝ, s ≠ 0 → ∃ r : ℝ, u s = r * (c * Complex.exp (a * halfLog s))) ∧
      (∀ z ∈ upperHalf, z ≠ 0 →
        fderivWithin ℝ u upperHalf z 1 + I * fderivWithin ℝ u upperHalf z I = φ z) ∧
      IsExpBelow 0 (fun w => u (Complex.exp (endFlip w))) ∧
      IsExpBelow 0 fun w => u (Complex.exp w) - (ρ : ℂ) * c := by
  set P : ℂ → ℂ := fun z => Complex.exp (a * halfLog z) with hP
  have hPs : ∀ {z : ℂ}, z ∈ upperHalf → z ≠ 0 → ContDiffAt ℝ ∞ P z := fun hz h0 =>
    (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp _
      (contDiffAt_const.mul (contDiffAt_halfLog hz h0))
  have hP0 : ∀ z, P z ≠ 0 := fun z => Complex.exp_ne_zero _
  have hPexp : ∀ {w : ℂ}, w ∈ endStrip → P (Complex.exp w) = Complex.exp (a * w) := fun hw => by
    simp only [P, halfLog_exp hw.1 hw.2]
  have hPflip : ∀ {w : ℂ}, w ∈ endStrip → P (Complex.exp (endFlip w)) =
      Complex.exp (a * ((Real.pi : ℂ) * I)) * Complex.exp (((-a : ℝ) : ℂ) * w) := fun hw => by
    rw [hPexp (endFlip_mem hw), ← Complex.exp_add, endFlip]
    push_cast
    ring_nf
  set g : ℂ → ℂ := fun z => φ z * (c * P z)⁻¹ with hg
  have hgs : ContDiffOn ℝ ∞ g (upperHalf \ {0}) := fun z hz => (hφ z hz).mul
    (((contDiffAt_const.mul (hPs hz.1 hz.2)).inv (mul_ne_zero hc (hP0 z))).contDiffWithinAt)
  have hgi : IsExpBelow (-1 - a) fun w => g (Complex.exp w) := by
    have h1 : ∀ n, IsExpBound n (-1) fun w : ℂ =>
        conj (Complex.exp (((-1 : ℝ) : ℂ) * w)) := fun n => by
      simpa using (isExpBound_exp (-1) n).clm_comp Complex.conjCLE.toContinuousLinearMap
    have := ((hi.mul h1).mul fun n => isExpBound_exp (-a) n).clm_comp
      (ContinuousLinearMap.mul ℝ ℂ c⁻¹)
    refine (this.mono (by linarith)).congr fun w hw => ?_
    simp only [g, hPexp hw, ContinuousLinearMap.mul_apply', Complex.ofReal_neg, Complex.ofReal_one,
      neg_mul, Complex.exp_neg, map_inv₀]
    have : conj (Complex.exp w) ≠ 0 := by simp [Complex.exp_ne_zero]
    have := Complex.exp_ne_zero ((a : ℂ) * w)
    field_simp
  have hgo : IsExpBelow (a - 1) fun w =>
      g (Complex.exp (endFlip w)) * conj (Complex.exp (((-1 : ℝ) : ℂ) * w)) ^ 2 := by
    have h1 : ∀ n, IsExpBound n (-1) fun w : ℂ =>
        conj (Complex.exp (((-1 : ℝ) : ℂ) * w)) := fun n => by
      simpa using (isExpBound_exp (-1) n).clm_comp Complex.conjCLE.toContinuousLinearMap
    have := ((ho.mul h1).mul fun n => isExpBound_exp a n).clm_comp (ContinuousLinearMap.mul ℝ ℂ
      (-(c * Complex.exp (a * ((Real.pi : ℂ) * I)))⁻¹))
    refine (this.mono (by linarith)).congr fun w hw => ?_
    simp only [g, hPflip hw, ContinuousLinearMap.mul_apply']
    simp only [exp_endFlip, Complex.ofReal_neg,
      Complex.ofReal_one, neg_mul, one_mul, Complex.exp_neg, map_inv₀, map_neg]
    have : conj (Complex.exp w) ≠ 0 := by simp [Complex.exp_ne_zero]
    have := Complex.exp_ne_zero ((a : ℂ) * w)
    have := Complex.exp_ne_zero ((a : ℂ) * ((Real.pi : ℂ) * I))
    field_simp
  obtain ⟨A, B, hA, hB, hre, hAb, hBb, heq⟩ : ∃ A B : ℂ → ℂ,
      ContDiffOn ℝ ∞ A upperHalf ∧ ContDiffOn ℝ ∞ B upperHalf ∧
      (∀ s : ℝ, (A s).im = 0 ∧ (B s).im = 0) ∧
      IsExpBelow (-a) (fun w => A (Complex.exp w)) ∧ IsExpBelow a (fun w => B (Complex.exp w)) ∧
      ∀ k l : ℂ, ∀ z ∈ upperHalf, z ≠ 0 →
        fderivWithin ℝ (fun v => A v - k + (B (-v⁻¹) - l)) upperHalf z 1 +
          I * fderivWithin ℝ (fun v => A v - k + (B (-v⁻¹) - l)) upperHalf z I = g z := by
    rcases ha.eq_or_lt with rfl | hpos
    · simpa using exists_two_ends_solution 0 0 le_rfl one_lt_two le_rfl one_lt_two hgs
        (by simpa using hgi) (by simpa using hgo)
    · obtain ⟨A, B, hA, hB, hre, hAb, hBb, heq⟩ := exists_two_ends_solution 0 1
        (β₁ := 1 + a) (β₀ := 2 - a) (by linarith) (by linarith) (by linarith) (by linarith) hgs
        (hgi.mono (by simp; linarith)) (hgo.mono (by simp; linarith))
      exact ⟨A, B, hA, hB, hre, hAb.mono (by simp), hBb.mono (by simp; linarith), heq⟩
  -- the constant that makes the solution die at the origin, and its value at infinity
  have h0U : (0 : ℂ) ∈ upperHalf := by simp [upperHalf]
  obtain ⟨hA0, hB0⟩ : (A 0).im = 0 ∧ (B 0).im = 0 := by simpa using hre 0
  set k : ℝ := if a = 0 then (A 0).re else (B 0).re with hk
  set ρ : ℝ := (B 0).re - k with hρdef
  have hρ : a ≠ 0 → ρ = 0 := fun h => by simp [ρ, k, h]
  set u : ℂ → ℂ := fun z => c * P z * (A z - (k : ℂ) + (B (-z⁻¹) - 0)) with hu
  have hBinv : ∀ {z : ℂ}, z ∈ upperHalf → z ≠ 0 →
      ContDiffWithinAt ℝ ∞ (fun v => B (-v⁻¹)) upperHalf z := fun hz h0 =>
    ContDiffWithinAt.comp (g := B) (f := fun v => -v⁻¹) _ (hB _ (mapsTo_negInv_upperHalf hz))
      ((contDiffAt_id.inv h0).neg.contDiffWithinAt) mapsTo_negInv_upperHalf
  have hbr : ∀ {z : ℂ}, z ∈ upperHalf → z ≠ 0 →
      ContDiffWithinAt ℝ ∞ (fun v => A v - (k : ℂ) + (B (-v⁻¹) - 0)) upperHalf z := fun hz h0 =>
    ((hA _ hz).sub contDiffWithinAt_const).add ((hBinv hz h0).sub contDiffWithinAt_const)
  refine ⟨u, ρ, fun z hz => ?_, hρ, fun s hs => ?_, fun z hz h0 => ?_, ?_, ?_⟩
  · exact ((contDiffWithinAt_const.mul (hPs hz.1 hz.2).contDiffWithinAt).mul
      (hbr hz.1 hz.2)).mono sdiff_subset
  · refine ⟨(A s).re - k + (B ((-s⁻¹ : ℝ) : ℂ)).re, ?_⟩
    have e1 : A s = ((A s).re : ℂ) := Complex.ext (by simp) (by simp [(hre s).1])
    have e2 : B (-(s : ℂ)⁻¹) = ((B ((-s⁻¹ : ℝ) : ℂ)).re : ℂ) := by
      rw [show -(s : ℂ)⁻¹ = ((-s⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ext (by simp) (by simpa using (hre (-s⁻¹)).2)
    simp only [u, P]
    rw [e1, e2]
    push_cast [Complex.ofReal_re]
    ring
  · have hud := uniqueDiffOn_upperHalf z hz
    have dP : HasFDerivWithinAt (fun v => c * P v)
        (c • (P z • ((a : ℂ) • (ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ)))
        upperHalf z :=
      ((((hasDerivAt_halfLog hz h0).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt.const_mul
        (a : ℂ)).cexp).const_mul c
    have db := ((hbr hz h0).differentiableWithinAt (by simp)).hasFDerivWithinAt
    rw [(dP.fun_mul db).fderivWithin hud]
    have e := heq k 0 z hz h0
    have eg : c * P z * g z = φ z := by
      have := hP0 z
      simp only [g]
      field_simp
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply]
    linear_combination (c * P z) * e + eg +
      ((A z - (k : ℂ) + (B (-z⁻¹) - 0)) * c * P z * a * z⁻¹) * Complex.I_mul_I
  · -- at the origin
    have h1 : IsExpBelow 0 fun w => c * (Complex.exp (a * ((Real.pi : ℂ) * I)) *
        (Complex.exp (((-a : ℝ) : ℂ) * w) * (A (Complex.exp (endFlip w)) - A 0))) := by
      refine isExpBelow_of_bound (γ' := -a + -1) (fun n => ?_) (by linarith)
      exact (((isExpBound_exp (-a) n).mul (isExpBound_comp_endFlip_of_zero
        (hA.sub contDiffOn_const) (by simp) n)).const_mul _).const_mul c
    have h2 : IsExpBelow 0 fun w => c * (Complex.exp (a * ((Real.pi : ℂ) * I)) *
        (B (Complex.exp w) * Complex.exp (((-a : ℝ) : ℂ) * w))) := by
      have := ((hBb.mul fun n => isExpBound_exp (-a) n).clm_comp (ContinuousLinearMap.mul ℝ ℂ
        (Complex.exp (a * ((Real.pi : ℂ) * I))))).clm_comp (ContinuousLinearMap.mul ℝ ℂ c)
      exact this.mono (by linarith)
    have h3 : IsExpBelow 0 fun w => c * (Complex.exp (a * ((Real.pi : ℂ) * I)) *
        (Complex.exp (((-a : ℝ) : ℂ) * w) * ((A 0).re - k : ℝ))) := by
      by_cases h : a = 0
      · refine isExpBelow_of_bound (γ' := -1) (fun n => ?_) neg_one_lt_zero
        exact ((isExpBound_exp (-1) n).const_mul 0).congr fun w _ => by simp [k, h]
      · refine isExpBelow_of_bound (γ' := -a + 0) (fun n => ?_)
          (by linarith [ha.lt_of_ne (Ne.symm h)])
        exact (((isExpBound_exp (-a) n).mul (isExpBound_const n _)).const_mul _).const_mul c
    refine ((h1.add h2).add h3).congr fun w hw => ?_
    have e : -(Complex.exp (endFlip w))⁻¹ = Complex.exp w := by
      rw [exp_endFlip, inv_neg, inv_inv, neg_neg]
    have eA : (A 0 : ℂ) = ((A 0).re : ℂ) := Complex.ext (by simp) (by simp [hA0])
    simp only [u, hPflip hw, e, Pi.add_apply, sub_zero]
    push_cast
    rw [← eA]
    ring
  · -- at infinity
    have h1 : IsExpBelow 0 fun w => c * (A (Complex.exp w) * Complex.exp ((a : ℂ) * w)) := by
      have := (hAb.mul fun n => isExpBound_exp a n).clm_comp (ContinuousLinearMap.mul ℝ ℂ c)
      exact this.mono (by linarith)
    have h2 : IsExpBelow 0 fun w =>
        c * (Complex.exp ((a : ℂ) * w) * (B (Complex.exp (endFlip w)) - B 0)) := by
      refine isExpBelow_of_bound (γ' := a + -1) (fun n => ?_) (by linarith)
      exact ((isExpBound_exp a n).mul (isExpBound_comp_endFlip_of_zero
        (hB.sub contDiffOn_const) (by simp) n)).const_mul c
    refine (h1.add h2).congr fun w hw => ?_
    have eB : (B 0 : ℂ) = ((B 0).re : ℂ) := Complex.ext (by simp) (by simp [hB0])
    simp only [u, hPexp hw, exp_endFlip, Pi.add_apply, sub_zero]
    by_cases h : a = 0
    · simp [ρ, h]
      rw [← eB]
      ring
    · simp [ρ, k, h]
      rw [← eB]
      ring

/-- The boundary condition does not see the length of the covector. -/
theorem coneCondition_scale {K : SpaceKnot} {x : Phase} (hK : x ∈ conormalCone K) {e : ℝ}
    (he : 0 < e) :
    coneCondition K flowStructure (x.1, e • x.2) = coneCondition K flowStructure x := by
  obtain ⟨hx, s, hs, hxs⟩ := id hK
  have hK' : (x.1, e • x.2) ∈ conormalCone K :=
    ⟨smul_ne_zero he.ne' hx, s, hs, by rw [real_inner_smul_left, hxs, mul_zero]⟩
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [coneCondition, ContinuousLinearMap.comp_apply]
  obtain ⟨ζ, hζ⟩ := (bijective_complexFrame_flowStructure hx).2 (coneFrame K x v)
  rw [inverse_complexFrame_flowStructure hx hζ]
  refine inverse_complexFrame_flowStructure (smul_ne_zero he.ne' hx) ?_
  have hn := norm_ne_zero_iff.2 hx
  have h1 := congrArg Prod.fst hζ
  have h2 := congrArg Prod.snd hζ
  refine Prod.ext ?_ ?_
  · refine Eq.trans (Eq.trans ?_ h1) ?_
    · simp only [complexFrame_flowStructure, flowStructure_horizontal, norm_smul,
        Real.norm_of_nonneg he.le, real_inner_smul_left, smul_smul]
      match_scalars <;> field_simp
    · simp [FurtherNotions.ConormalCone.coneFrame_eq hK, FurtherNotions.ConormalCone.coneFrame_eq hK',
        Fin.sum_univ_three]
  · refine Eq.trans (Eq.trans (b := e • (complexFrame flowStructure x ζ).2) ?_
      (congrArg (e • ·) h2)) ?_
    · simp only [complexFrame_flowStructure, flowStructure_horizontal, norm_smul,
        Real.norm_of_nonneg he.le, smul_neg, smul_smul]
    · simp [FurtherNotions.ConormalCone.coneFrame_eq hK, FurtherNotions.ConormalCone.coneFrame_eq hK',
        Fin.sum_univ_three, map_smul, smul_smul, real_inner_smul_left, smul_add,
        cross, crossProduct]
      ext i
      fin_cases i <;> simp <;> ring

end KnotContact.LongAxisCapping

namespace Supplements.CylinderEquation

open KnotContact.LongAxisCapping

variable {K : SpaceKnot} {c : ReebChord K} {k : ℕ} {x : Fin k → ℝ}

/-- The half plane without punctures that are all at the origin. -/
theorem puncturedHalf_eq (i₀ : Fin k) (hx : ∀ i, x i = 0) : puncturedHalf x = upperHalf \ {0} := by
  ext z
  exact ⟨fun h => ⟨h.1, by simpa [hx] using h.2 i₀⟩,
    fun h => ⟨h.1, fun i => by simpa [hx] using h.2⟩⟩

/-- On the cylinder over a chord the operator is the plain one. -/
theorem dbarOperator_apply (i₀ : Fin k) (hx : ∀ i, x i = 0) {ξ : ℂ → Vec} {z : ℂ}
    (hz : z ∈ upperHalf) (h0 : z ≠ 0) (hξ : DifferentiableWithinAt ℝ ξ upperHalf z) (i : Fin 3) :
    dbarOperator x (linearPotential flowStructure (stripMap c 0) upperHalf) ξ z i =
      fderivWithin ℝ (fun v => ξ v i) upperHalf z 1 +
        I * fderivWithin ℝ (fun v => ξ v i) upperHalf z I := by
  have e : fderivWithin ℝ (fun v => ξ v i) upperHalf z =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i).comp
        (fderivWithin ℝ ξ upperHalf z) :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt
      (x := ξ z)).comp_hasFDerivWithinAt z hξ.hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_upperHalf z hz)
  rw [dbarOperator, if_pos (by rw [puncturedHalf_eq i₀ hx]; exact ⟨hz, h0⟩), e,
    linearPotential_flowStructure_stripMap c hz h0]
  simp

/-- **The equation on the cylinder over a chord.**  If the boundary values of the coordinates turn
by the angles `π a i` with `0 ≤ a i < 1`, the equation has solutions that die at the origin and tend
at infinity to a vector on the lines of the coordinates that do not turn. -/
theorem exists_solution (c : ReebChord K) (i₀ : Fin k) (hx : ∀ i, x i = 0) {a : Fin 3 → ℝ}
    (ha : ∀ i, 0 ≤ a i ∧ a i < 1) {l : Vec} (hl : ∀ i, l i ≠ 0) {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
    (hF : ∀ s : ℝ, s ≠ 0 → ∀ t : Fin 3 → ℝ,
      (fun i => (t i : ℂ) * (l i * Complex.exp (a i * halfLog s))) ∈ range (F s))
    {f : ℂ → Vec} (hf : f ∈ discTargets x) :
    ∃ ρ : Fin 3 → ℝ, (∀ i, a i ≠ 0 → ρ i = 0) ∧ ∃ ξ ∈ discSections x F fun i => ρ i * l i,
      dbarOperator x (linearPotential flowStructure (stripMap c 0) upperHalf) ξ = f := by
  classical
  have hdom := puncturedHalf_eq i₀ hx
  obtain ⟨hz, hs, ho, hi⟩ := hf
  rw [hdom] at hz hs
  have hexpmem : ∀ w ∈ endStrip, Complex.exp w ∈ upperHalf \ {0} := fun w hw =>
    ⟨mapsTo_exp_upperHalf hw, Complex.exp_ne_zero w⟩
  have hsm : ContDiffOn ℝ ∞ (fun w => conj (Complex.exp w) • f (Complex.exp w)) endStrip :=
    (Complex.conjCLE.contDiff.comp_contDiffOn (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn).smul
      (hs.comp (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn hexpmem)
  have hi' := isExpBelow_zero_iff.2 ⟨hsm, hi⟩
  have ho0 : IsExpDecaying (-1) fun w => conj (Complex.exp w) • f (Complex.exp w) := by
    simpa [hx] using ho i₀
  have ho' := ho0.comp_endFlip hsm
  let pr := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i
  choose u ρ hu hρ hb heq hout hin using fun i => exists_coordinate_solution (ha i).1 (ha i).2
    (hl i) (contDiffOn_pi.1 hs i) (by simpa [pr] using hi'.clm_comp (pr i))
    (by simpa [pr] using ho'.clm_comp (pr i))
  set ξ : ℂ → Vec := fun z => if z ∈ upperHalf \ {0} then fun i => u i z else 0 with hξ
  have hξe : ∀ i, EqOn (fun v => ξ v i) (u i) (upperHalf \ {0}) := fun i v hv => by
    simp only [ξ, if_pos hv]
  have hξs : ContDiffOn ℝ ∞ ξ (upperHalf \ {0}) := contDiffOn_pi.2 fun i => (hu i).congr (hξe i)
  refine ⟨ρ, hρ, ξ, ⟨fun z h => ?_, hdom ▸ hξs, fun s h => ?_, fun i => ?_, 1, ?_⟩, ?_⟩
  · rw [hdom] at h
    simp only [ξ, if_neg h]
  · have hs0 : s ≠ 0 := fun e => h i₀ (by rw [hx, e])
    choose t ht using fun i => hb i s hs0
    have e : ξ s = fun i => (t i : ℂ) * (l i * Complex.exp (a i * halfLog s)) := funext fun i =>
      (hξe i ⟨by simp [upperHalf], by simpa using hs0⟩).trans (ht i)
    rw [e]
    exact hF s hs0 t
  · refine isExpDecaying_neg_one_of_flip (isExpBelow_pi fun j => (hout j).congr fun w hw => ?_)
    simp only [hx, Complex.ofReal_zero, zero_add]
    exact hξe j (hexpmem _ (endFlip_mem hw))
  · refine (isExpBelow_zero_iff.1 (isExpBelow_pi fun j => (hin j).congr fun w hw => ?_)).2
    have := hξe j (hexpmem w hw)
    simpa [Pi.sub_apply] using this
  · funext z i
    by_cases h : z ∈ upperHalf \ {0}
    · have hn : upperHalf \ {0} ∈ 𝓝[upperHalf] z :=
        inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds h.2)
      rw [dbarOperator_apply i₀ hx h.1 h.2
        (((hξs z h).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin hn),
        (Filter.eventuallyEq_of_mem hn (hξe i)).fderivWithin_eq (hξe i h)]
      exact heq i z h.1 h.2
    · rw [dbarOperator, if_neg (by rwa [hdom]), hz z h]

end Supplements.CylinderEquation

end
