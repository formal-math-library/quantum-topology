import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Turn
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Moving points that miss a link or an isotopy in the sphere

The stages of an isotopy sweep out too small a set to meet every small push of the pole, and the
cones over a link are too small to fill four-space. So every isotopy between links off the pole
has a moving point that misses it, and every point off a link is joined to the pole off it.

## Main results

* `SphereIsotopy.exists_isIsotopic_avoidsPole`, `SphereIsotopy.exists_isPolePath`;
* `SphereLink.exists_connector`.
-/

noncomputable section

open scoped ContDiff
open Function Set Module
open Real (smoothTransition)

namespace Canon

open SphereTurn

namespace SphereTurn

/-- The unit vector over a point near the pole, in the chart of the tangent space there. -/
def nearPole (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  (√(1 + ‖z‖ ^ 2))⁻¹ • !₂[z 0, z 1, z 2, 1]

theorem norm_nearPole (z : EuclideanSpace ℝ (Fin 3)) : ‖nearPole z‖ = 1 := by
  have h : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have e : ‖!₂[z 0, z 1, z 2, (1 : ℝ)]‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
    rw [sq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
    ring
  rw [nearPole, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
    ← Real.sqrt_sq (norm_nonneg !₂[z 0, z 1, z 2, (1 : ℝ)]), e, inv_mul_cancel₀ h.ne']

theorem nearPole_zero : nearPole 0 = pole := by
  ext i
  fin_cases i <;> simp [nearPole, pole]

theorem contDiff_nearPole : ContDiff ℝ ∞ nearPole := by
  have h : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => (√(1 + ‖z‖ ^ 2))⁻¹ :=
    (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => by positivity)).inv
      fun z => (Real.sqrt_pos.2 (by positivity)).ne'
  refine h.smul (contDiff_euclidean.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem apply_div_eq_of_nearPole_eq {z : EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 4)}
    (h : nearPole z = x) : 0 < x 3 ∧ !₂[x 0 / x 3, x 1 / x 3, x 2 / x 3] = z := by
  subst h
  have hc : 0 < (√(1 + ‖z‖ ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  refine ⟨by simpa [nearPole] using hc, ?_⟩
  ext i
  fin_cases i <;> simp [nearPole] <;> field_simp

/-- The size of the push at each time. -/
def bump (s : ℝ) : ℝ := smoothTransition s * smoothTransition (1 - s)

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  smoothTransition.contDiff.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem bump_of_nonpos {s : ℝ} (h : s ≤ 0) : bump s = 0 := by
  simp [bump, smoothTransition.zero_of_nonpos h]

theorem bump_of_one_le {s : ℝ} (h : 1 ≤ s) : bump s = 0 := by
  simp [bump, smoothTransition.zero_of_nonpos (show 1 - s ≤ 0 by linarith)]

theorem bump_pos {s : ℝ} (h₀ : 0 < s) (h₁ : s < 1) : 0 < bump s :=
  mul_pos (smoothTransition.pos_of_pos h₀) (smoothTransition.pos_of_pos (by linarith))

/-- The pole pushed by `v` during an isotopy. -/
def pushed (v : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  nearPole (bump s • v)

theorem contDiff_pushed : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) × ℝ => pushed z.1 z.2 :=
  contDiff_nearPole.comp ((contDiff_bump.comp contDiff_snd).smul contDiff_fst)

theorem isRestingPath_pushed (v : EuclideanSpace ℝ (Fin 3)) :
    SphereIsotopy.IsRestingPath (pushed v) :=
  ⟨contDiff_nearPole.comp (contDiff_bump.smul contDiff_const), fun _ => norm_nearPole _,
    fun s hs => by simp [pushed, bump_of_nonpos hs, nearPole_zero],
    fun s hs => by simp [pushed, bump_of_one_le hs, nearPole_zero]⟩

end SphereTurn

namespace SphereIsotopy

variable {L₀ L₁ : SphereLink}

/-- Some push of the pole misses every stage. -/
theorem exists_pushed_ne (f : SphereIsotopy L₀ L₁) (h₀ : L₀.AvoidsPole) (h₁ : L₁.AvoidsPole) :
    ∃ v, ∀ i s t, f.curve i s t ≠ pushed v s := by
  let G : Fin L₀.numComponents → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i z =>
    let x := f.curve i z.1 z.2
    (bump z.1)⁻¹ • !₂[x 0 / x 3, x 1 / x 3, x 2 / x 3]
  let S : Fin L₀.numComponents → Set (ℝ × ℝ) := fun i =>
    {z | z.1 ∈ Ioo 0 1 ∧ 0 < f.curve i z.1 z.2 3}
  have hco : ∀ i j, ContDiff ℝ ∞ fun z : ℝ × ℝ => f.curve i z.1 z.2 j := fun i j =>
    contDiff_euclidean.1 (f.smooth i) j
  have hS : ∀ i, IsOpen (S i) := fun i =>
    (isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt continuous_const (hco i 3).continuous)
  have hd : ∀ i, ∀ z ∈ S i, ContDiffAt ℝ 1 (G i) z := fun i z hz => by
    have hne : ContDiffAt ℝ ∞ (G i) z := by
      refine ((contDiff_bump.comp contDiff_fst).contDiffAt.inv (bump_pos hz.1.1 hz.1.2).ne').smul
        (contDiffAt_euclidean.2 fun j => ?_)
      have h3 : f.curve i z.1 z.2 3 ≠ 0 := (ne_of_lt hz.2).symm
      fin_cases j <;> simp <;> exact (hco i _).contDiffAt.div (hco i 3).contDiffAt h3
    exact hne.of_le (by norm_num)
  have hdim : ∀ i, dimH (G i '' S i) ≤ 2 := fun i => by
    refine (dimH_image_le_of_locally_lipschitzOn fun z hz => ?_).trans ?_
    · obtain ⟨C, u, hu, hlip⟩ := (hd i z hz).exists_lipschitzOnWith
      exact ⟨C, u, nhdsWithin_le_nhds hu, hlip⟩
    · refine (dimH_mono (subset_univ _)).trans (le_of_eq ?_)
      rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, finrank_self]
      norm_num
  obtain ⟨v, hv⟩ := (dense_compl_of_dimH_lt_finrank (s := ⋃ i, G i '' S i) (by
    rw [dimH_iUnion, finrank_euclideanSpace_fin]
    exact (iSup_le hdim).trans_lt (by norm_num))).nonempty
  refine ⟨v, fun i s t h => ?_⟩
  by_cases hs : s ≤ 0
  · rw [f.start_eq i s hs] at h
    exact h₀ i t (h.trans (by simp [pushed, bump_of_nonpos hs, nearPole_zero]))
  by_cases hs' : 1 ≤ s
  · rw [f.final_eq i s t hs'] at h
    exact h₁ _ _ (h.trans (by simp [pushed, bump_of_one_le hs', nearPole_zero]))
  rw [not_le] at hs hs'
  obtain ⟨h3, he⟩ := apply_div_eq_of_nearPole_eq h.symm
  refine hv (mem_iUnion.2 ⟨i, (s, t), ⟨⟨hs, hs'⟩, h3⟩, ?_⟩)
  show (bump s)⁻¹ • _ = v
  rw [he, smul_smul, inv_mul_cancel₀ (bump_pos hs hs').ne', one_smul]

/-- Every isotopy between links off the pole has a moving point that misses it. -/
theorem exists_isPolePath (f : SphereIsotopy L₀ L₁) (h₀ : L₀.AvoidsPole) (h₁ : L₁.AvoidsPole) :
    ∃ p, f.IsPolePath p :=
  (f.exists_pushed_ne h₀ h₁).elim fun v hv => ⟨_, isRestingPath_pushed v, hv⟩

/-- Every isotopy between links off the pole is isotopic to one that misses the pole. -/
theorem exists_isIsotopic_avoidsPole (f : SphereIsotopy L₀ L₁) (h₀ : L₀.AvoidsPole)
    (h₁ : L₁.AvoidsPole) : ∃ g : SphereIsotopy L₀ L₁, g.AvoidsPole ∧ f.IsIsotopic g := by
  classical
  obtain ⟨v, hv⟩ := f.exists_pushed_ne h₀ h₁
  have hp := isRestingPath_pushed v
  refine ⟨f.turn hp, f.avoidsPole_turn ⟨hp, hv⟩, fun u =>
    if u ≤ 0 then f else f.turn (isRestingPath_pushed (smoothTransition u • v)), if_pos le_rfl,
    by simp [smoothTransition.one], fun u => by dsimp only; split_ifs <;> rfl, fun i => ?_⟩
  refine Eq.subst (motive := fun F => ContDiff ℝ ∞ F) ?_ (contDiff_turnPoint.comp
    ((contDiff_pushed.comp (((smoothTransition.contDiff.comp contDiff_fst).smul
      (contDiff_const (c := v))).prodMk
        (contDiff_fst.comp contDiff_snd))).prodMk ((f.smooth i).comp contDiff_snd)))
  funext z
  dsimp only [Function.comp_apply, Function.uncurry]
  split_ifs with hz
  · simp [smoothTransition.zero_of_nonpos hz, pushed, nearPole_zero, turnPoint_pole_left]
  · rfl

end SphereIsotopy

namespace SphereLink

/-- A point of the sphere off a link is joined to the pole off it, resting at both ends. -/
theorem exists_connector {L : SphereLink} (hL : L.AvoidsPole) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ = 1) (hxL : ∀ i t, L.curve i t ≠ x) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ γ ∧ (∀ r, ‖γ r‖ = 1) ∧
      (∀ r, r ≤ 0 → γ r = x) ∧ (∀ r, 1 ≤ r → γ r = pole) ∧ ∀ r i t, L.curve i t ≠ γ r := by
  let A : Option (Fin L.numComponents × Bool) → ℝ × ℝ × ℝ →
      EuclideanSpace ℝ (Fin 4) := fun o z =>
    o.elim (z.2.1 • x + z.2.2 • pole) fun q =>
      z.2.1 • L.curve q.1 z.1 + z.2.2 • if q.2 then pole else x
  have hA : ∀ o, dimH (range (A o)) ≤ 3 := fun o => by
    have hc : ContDiff ℝ 1 (A o) := by
      rcases o with _ | q
      · exact ((contDiff_fst.comp contDiff_snd).smul contDiff_const).add
          ((contDiff_snd.comp contDiff_snd).smul contDiff_const)
      · exact ((contDiff_fst.comp contDiff_snd).smul
          (((L.smooth q.1).of_le (by norm_num)).comp contDiff_fst)).add
          ((contDiff_snd.comp contDiff_snd).smul contDiff_const)
    refine hc.dimH_range_le.trans (le_of_eq ?_)
    simp [Module.finrank_prod]
  obtain ⟨w, hw⟩ := (dense_compl_of_dimH_lt_finrank (s := ⋃ o, range (A o)) (by
    rw [dimH_iUnion, finrank_euclideanSpace_fin]
    exact (iSup_le hA).trans_lt (by norm_num))).nonempty
  have hw' : ∀ o z, A o z ≠ w := fun o z h => hw (mem_iUnion.2 ⟨o, z, h⟩)
  let a : ℝ → ℝ := fun r => smoothTransition (2 * r)
  let b : ℝ → ℝ := fun r => smoothTransition (2 * r - 1)
  let V : ℝ → EuclideanSpace ℝ (Fin 4) := fun r =>
    (1 - b r) • ((1 - a r) • x + a r • w) + b r • pole
  have hcases : ∀ r, (b r = 0) ∨ a r = 1 := fun r => (le_total (2 * r) 1).imp
    (fun h => smoothTransition.zero_of_nonpos (by linarith)) smoothTransition.one_of_one_le
  -- a combination of `w` with an end is not on a ray to the link, nor zero
  have hseg : ∀ (e : Bool) (c : ℝ), let P := (1 - c) • (if e then pole else x) + c • w
      P ≠ 0 ∧ ∀ i t (k : ℝ), 0 < k → L.curve i t ≠ k • P := fun e c => by
    intro P
    rcases eq_or_ne c 0 with rfl | hc
    · have hP : P = if e then pole else x := by simp [P]
      have hn : ‖P‖ = 1 := by rw [hP]; split_ifs; exacts [norm_pole, hx]
      refine ⟨fun h => by simp [h] at hn, fun i t k hk h => ?_⟩
      have := congrArg norm h
      rw [L.norm_curve, norm_smul, hn, mul_one, Real.norm_of_nonneg hk.le] at this
      rw [← this, one_smul, hP] at h
      cases e
      exacts [hxL i t h, hL i t h]
    · have hwP : w = c⁻¹ • P - (c⁻¹ * (1 - c)) • (if e then pole else x) := by
        simp [P, smul_add, smul_smul, inv_mul_cancel₀ hc]
      refine ⟨fun h => ?_, fun i t k hk h => ?_⟩
      · refine hw' none (0, if e then 0 else -(c⁻¹ * (1 - c)), if e then -(c⁻¹ * (1 - c)) else 0) ?_
        rw [hwP, h]
        cases e <;> simp [A]
      · refine hw' (some (i, e)) (t, c⁻¹ * k⁻¹, -(c⁻¹ * (1 - c))) ?_
        show (c⁻¹ * k⁻¹) • L.curve i t + _ • _ = w
        rw [hwP, h, smul_smul, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one, neg_smul]
        exact (sub_eq_add_neg _ _).symm
  have hV : ∀ r, V r ≠ 0 ∧ ∀ i t (k : ℝ), 0 < k → L.curve i t ≠ k • V r := fun r => by
    rcases hcases r with hb | ha
    · simpa [V, hb] using hseg false (a r)
    · have := hseg true (1 - b r)
      simpa [V, ha, add_comm] using this
  have hVd : ContDiff ℝ ∞ V := by
    have ha : ContDiff ℝ ∞ a := smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    have hb : ContDiff ℝ ∞ b :=
      smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact ((contDiff_const.sub hb).smul
      (((contDiff_const.sub ha).smul contDiff_const).add (ha.smul contDiff_const))).add
        (hb.smul contDiff_const)
  refine ⟨fun r => ‖V r‖⁻¹ • V r, ((hVd.norm ℝ fun r => (hV r).1).inv
    fun r => norm_ne_zero_iff.2 (hV r).1).smul hVd, fun r => norm_smul_inv_norm (hV r).1,
    fun r hr => ?_, fun r hr => ?_,
    fun r i t => (hV r).2 i t _ (inv_pos.2 (norm_pos_iff.2 (hV r).1))⟩
  · simp [V, a, b, smoothTransition.zero_of_nonpos (show 2 * r ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 2 * r - 1 ≤ 0 by linarith), hx]
  · have h1 : V r = pole := by
      simp [V, b, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * r - 1 by linarith)]
    simp only [h1, norm_pole, inv_one, one_smul]

end SphereLink

end Canon

end
