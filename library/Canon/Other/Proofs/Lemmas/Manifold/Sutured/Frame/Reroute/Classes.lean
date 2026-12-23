import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ZeroDiscs
import Canon.Other.Proofs.Lemmas.Manifold.UnitMapExtension

/-!
# Classes of discs across a wall

The class of a disc that reaches no core is that of a map that is the map of the frame near it.
It has a lift off any wall that with parts of the disc cuts off a region on one of its sides. So a
map with a lift off the disc and some others has one off the wall and the others.

## Main results

* `Canon.Sutured.Frame.exists_germSheet`
* `Canon.Sutured.hasLiftOn_sheetClass_of_side`
* `Canon.Sutured.Frame.hasLiftOn_across`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff Real

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N}

/-- The class of a unit map has a lift where the sheet is the common edge of a set and one of the
two signs of the imaginary part, and the set is locally constant off the sheet. -/
theorem hasLiftOn_sheetClass_of_side {φ : N → ℂ} (hφ : Continuous φ)
    (hn : ∀ x ∈ P.side, ‖φ x‖ = 1) {s : ℝ} (hs : s = 1 ∨ s = -1) {A Y : Set N}
    (hA : A ⊆ P.side)
    (hoff : ∀ z ∈ A, φ z ≠ 1 → ∀ᶠ y in 𝓝 z, y ∈ P.side → (y ∈ Y ↔ z ∈ Y))
    (hon : ∀ z ∈ A, φ z = 1 → ∀ᶠ y in 𝓝 z, y ∈ P.side → (y ∈ Y ↔ 0 ≤ s * (φ y).im)) :
    HasLiftOn (sheetClass φ) A := by
  classical
  let β : N → ℝ := fun y => if φ y = 1 then (1 + s) * π
    else Complex.arg (-φ y) + π + if y ∈ Y then 2 * π * s else 0
  have hone : ∀ y ∈ P.side, 0 ≤ (φ y).re → (φ y).im = 0 → φ y = 1 := fun y hy hre him => by
    have h1 : (φ y).re * (φ y).re + (φ y).im * (φ y).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn y hy, one_pow]
    refine Complex.ext ?_ (by simpa using him)
    rw [Complex.one_re]
    rw [him] at h1
    nlinarith
  refine ⟨β, fun z hz => ?_, fun y hy => ?_⟩
  · by_cases h1 : φ z = 1
    · have hre : ∀ᶠ y in 𝓝 z, 0 < (φ y).re :=
        continuousAt_const.eventually_lt (Complex.continuous_re.comp hφ).continuousAt
          (by simp [h1])
      refine (((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (.inl
        (by simp [h1] : 0 < (φ z).re)))).comp (f := φ) hφ.continuousAt).add
          (continuousAt_const (y := (1 + s) * π))).continuousWithinAt.congr_of_eventuallyEq
            ?_ (by simp [β, h1])
      filter_upwards [nhdsWithin_le_nhds hre, nhdsWithin_le_nhds (hon z hz h1),
        self_mem_nhdsWithin] with y hy hY hyA
      show β y = Complex.arg (φ y) + (1 + s) * π
      by_cases h2 : φ y = 1
      · simp [β, h2]
      rcases lt_trichotomy (φ y).im 0 with him | him | him
      · rw [show β y = _ from if_neg h2, Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
        rcases hs with rfl | rfl
        · rw [if_neg fun h => (not_le.2 him) (by simpa using (hY (hA hyA)).1 h)]; ring
        · rw [if_pos ((hY (hA hyA)).2 (by linarith))]; ring
      · exact absurd (hone y (hA hyA) hy.le him) h2
      · rw [show β y = _ from if_neg h2, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
        rcases hs with rfl | rfl
        · rw [if_pos ((hY (hA hyA)).2 (by linarith))]; ring
        · rw [if_neg fun h => (not_le.2 him) (by simpa using (hY (hA hyA)).1 h)]; ring
    · have hsl : -φ z ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_contra! hc
        exact h1 (hone z (hA hz) (by simpa using hc.1) (by simpa using hc.2))
      refine ((((Complex.continuousAt_arg hsl).comp (f := fun y => -φ y)
        hφ.neg.continuousAt).add (continuousAt_const (y := π))).add
          (continuousAt_const (y := if z ∈ Y then 2 * π * s else (0 : ℝ)))
            ).continuousWithinAt.congr_of_eventuallyEq ?_ (if_neg h1)
      filter_upwards [nhdsWithin_le_nhds (hoff z hz h1), self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hφ.continuousAt.eventually_ne h1)] with y hY hyA hy1
      show β y = Complex.arg (-φ y) + π + if z ∈ Y then 2 * π * s else 0
      rw [show β y = _ from if_neg hy1]
      simp only [hY (hA hyA)]
  · have hn' := hn y (hA hy)
    by_cases h1 : φ y = 1
    · rw [show β y = _ from if_pos h1, sheetClass, h1]
      rcases hs with rfl | rfl <;> simp [← two_mul]
    · rw [show β y = _ from if_neg h1, Circle.exp_add]
      have hbase : Circle.exp (Complex.arg (-φ y) + π) = sheetClass φ y := by
        have e := Complex.norm_mul_exp_arg_mul_I (-φ y)
        rw [norm_neg, hn', Complex.ofReal_one, one_mul] at e
        rw [Circle.ext_iff, coe_sheetClass hn', Circle.coe_exp, Complex.ofReal_add, add_mul,
          Complex.exp_add, e, Complex.exp_pi_mul_I]
        ring
      rw [hbase, show Circle.exp (if y ∈ Y then 2 * π * s else 0) = 1 from ?_, mul_one]
      split_ifs
      · rcases hs with rfl | rfl <;> simp
      · exact Circle.exp_zero

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- A lift off a disc and others gives one off the others wherever the class of the disc has
one. -/
theorem Frame.hasLiftOn_across (F : Frame O P) {𝔅 : Set (Set N)} (h𝔅 : 𝔅 ⊆ F.freeDiscs)
    {D : Set N}
    (hD : D ∈ F.freeDiscs) (hD𝔅 : D ∉ 𝔅) {Q : Piece N} {φ : N → ℂ} (hh : Q.height = P.height)
    (hφ : Q.IsSheet φ) (hsheet : Q.sheet φ = D) {g : N → Circle} (hg : ContinuousOn g P.side)
    (hl : HasLiftOn g (P.side \ (⋃₀ 𝔅 ∪ D))) {A : Set N} (hA : HasLiftOn (sheetClass φ) A) :
    HasLiftOn g ((P.side \ ⋃₀ 𝔅) ∩ A) := by
  obtain ⟨k, hk⟩ := F.exists_hasLiftOn_mul_zpow h𝔅 hD hD𝔅 hh hφ hsheet hg hl
  refine ((hk.mono inter_subset_left).mul ((hA.mono inter_subset_right).zpow (-k))).congr
    fun x _ => ?_
  show g x * sheetClass φ x ^ k * sheetClass φ x ^ (-k) = g x
  rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]

variable [SigmaCompactSpace N]

/-- A disc that reaches no core is the sheet of a map that is the map of the frame near it. -/
theorem Frame.exists_germSheet (F : Frame O P) {D : Set N} (hD : D ∈ F.freeDiscs) :
    ∃ (Q : Piece N) (φ : N → ℂ), Q.height = P.height ∧ Q.IsSheet φ ∧ Q.sheet φ = D ∧
      (∀ z ∈ P.side, φ z = 1 ↔ z ∈ D) ∧ ∀ z ∈ D, φ =ᶠ[𝓝 z] F.disc := by
  classical
  have hDd := F.subset_discSet hD.1
  set W : Set N := (⋂ i, {x | F.core i x < 0}) ∩ (discSet P F.core F.disc \ D)ᶜ
  have hW : IsOpen W := (isOpen_iInter_of_finite fun i =>
    isOpen_lt (F.continuous_core i) continuous_const).inter
      (F.isClosed_discSet_diff hD.1).isOpen_compl
  have hoff : ∀ x ∈ P.side ∩ W, x ∈ offCores P F.core := fun x hx =>
    ⟨hx.1, fun i => (mem_iInter.1 hx.2.1 i).le⟩
  have hDW : D ⊆ W := fun x hx => ⟨mem_iInter.2 fun i => lt_of_le_of_ne ((hDd hx).1.2 i)
    fun h0 => hD.2 ⟨hD.1, i, x, hx, h0⟩, fun h => h.2 hx⟩
  have hS : {x | x ∈ P.side ∩ W ∧ F.disc x = 1} = D := by
    ext x
    exact ⟨fun hx => by_contra fun hn => hx.1.2.2 ⟨⟨hoff x hx.1, hx.2⟩, hn⟩,
      fun hx => ⟨⟨(hDd hx).1.1, hDW hx⟩, (hDd hx).2⟩⟩
  obtain ⟨φ, hφs, hφn, hφ1, hφe⟩ := exists_unitMap_of_local hW P.isCompact_side
    F.contMDiff.contMDiffOn (fun x hx => F.norm_eq_one x (hoff x hx))
    (by rw [hS]; exact F.isCompact_of_mem_discs hD.1)
  have hone : ∀ z ∈ P.side, φ z = 1 ↔ z ∈ D := fun z hz => (hφ1 z hz).trans
    ⟨fun h => hS.subset ⟨⟨hz, h.1⟩, h.2⟩, fun h => ⟨hDW h, (hDd h).2⟩⟩
  have hgerm : ∀ z ∈ D, φ =ᶠ[𝓝 z] F.disc := fun z hz =>
    hφe z ⟨(hDd hz).1.1, hDW hz⟩ (hDd hz).2
  let Q : Piece N := { P with
    filled := ∅
    filled_subset := empty_subset _
    filled_components := fun x hx => absurd hx (notMem_empty x) }
  refine ⟨Q, φ, rfl, ⟨hφs, hφn, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx hs h1 => ?_,
    fun x hx => absurd hx (notMem_empty x)⟩, ?_, hone, hgerm⟩
  · have hxD := (hone x hx).1 h1
    rw [Filter.EventuallyEq.mfderiv_eq ((hgerm x hxD).mono fun y hy => congrArg Complex.im hy)]
    exact F.regular x (hDd hxD)
  · have hxD := (hone x hx.ge).1 h1
    rw [Filter.EventuallyEq.mfderiv_eq (f := fun y => (P.height y, (F.disc y).im))
      ((hgerm x hxD).mono fun y hy => congrArg (fun w => (P.height y, Complex.im w)) hy)]
    exact F.transverse_edge x (hDd hxD) hx
  · have hxD := (hone x hx.ge).1 h1
    rw [Filter.EventuallyEq.mfderiv_eq (f := fun y => (P.height y, P.sign y, (F.disc y).im))
      ((hgerm x hxD).mono fun y hy =>
        congrArg (fun w => (P.height y, P.sign y, Complex.im w)) hy)]
    exact F.transverse_sutures x (hDd hxD) hx hs
  · ext x
    exact ⟨fun hx => (hone x hx.1).1 hx.2, fun hx => ⟨(hDd hx).1.1,
      (hone x (hDd hx).1.1).2 hx⟩⟩

end Canon.Sutured

end
