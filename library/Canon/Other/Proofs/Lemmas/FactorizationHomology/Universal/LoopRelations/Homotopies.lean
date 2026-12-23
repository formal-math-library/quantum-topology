import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity.Slides
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.LoopRelations.Paths

/-!
# Relations between loops round a puncture

With two discs west of a puncture, one inside the other, the inner loop is the outer loop conjugated
by clockwise exchanges; and the loop of a disc holding two halves is their clockwise full turn
followed by the inner loop of the one and the outer loop of the other.

## Main results

* `Canon.DiscEmbeddings.homotopic_exchange_outerLoop`
* `Canon.DiscEmbeddings.homotopic_turn_loops`
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace Canon

namespace PairPlace

/-- The angle from the second centre to the first. -/
def winding (v : PairPlace) : ℝ := v.1.1.angle - v.1.2.angle

theorem winding_combination (a b : ℝ) (v w : PairPlace) :
    (a • v + b • w).winding = a * v.winding + b * w.winding := by
  simp [winding, DiscPlace.angle]
  ring

theorem winding_segment_mem {v w : PairPlace} (hv : v.winding ∈ Icc 0 (2 * π))
    (hw : w.winding ∈ Icc 0 (2 * π)) (t : I) :
    (Path.segment v w t).winding ∈ Icc 0 (2 * π) := by
  rw [segment_eq, winding_combination]
  have := convex_Icc (0 : ℝ) (2 * π) hv hw (by linarith [t.2.2] : (0 : ℝ) ≤ 1 - t) t.2.1
    (sub_add_cancel _ _)
  simpa using this

theorem winding_trans_mem {a b c : PairPlace} {v : Path a b} {w : Path b c}
    (hv : ∀ t, (v t).winding ∈ Icc 0 (2 * π)) (hw : ∀ t, (w t).winding ∈ Icc 0 (2 * π)) (t : I) :
    ((v.trans w) t).winding ∈ Icc 0 (2 * π) := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hv _, hw _]

theorem winding_turned_mem {χ : ℝ} (hχ : χ ∈ Icc 0 π) : (turned (0, χ)).winding ∈ Icc 0 π := by
  have hs := Real.sin_nonneg_of_mem_Icc hχ
  have h₁ := (turnedCentre χ).arg_mem_Ioc
  have h₂ : |(turnedCentre χ).arg| ≤ π / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.2 (by
      simp [turnedCentre]; linarith [Real.neg_one_le_cos χ])
  have h₃ : |(turnedCentre (χ + π)).arg| ≤ π / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.2 (by
      simp [turnedCentre_add_pi]; linarith [Real.cos_le_one χ])
  have h₄ : 0 ≤ (turnedCentre χ).arg := Complex.arg_nonneg_iff.2 (by simp [turnedCentre]; linarith)
  have h₅ : (turnedCentre (χ + π)).arg ≤ 0 := by
    rcases hs.eq_or_lt with h | h
    · refine le_of_eq (Complex.arg_eq_zero_iff.2 ⟨?_, ?_⟩)
      · simp [turnedCentre_add_pi]; linarith [Real.cos_le_one χ]
      · simp [turnedCentre_add_pi, ← h]
    · exact (Complex.arg_neg_iff.2 (by simp [turnedCentre_add_pi]; linarith)).le
  simp only [turned_apply, winding, turnedDisc, DiscPlace.angle, sub_zero, zero_add]
  rw [abs_le] at h₂ h₃
  constructor <;> linarith

/-- The angle of the first disc raised by a full turn. -/
def turnFirst : C(PairPlace, PairPlace) :=
  ⟨fun v => (((v.1.1.1, v.1.1.2.1 + 2 * π, v.1.1.2.2), v.1.2), v.2), by fun_prop⟩

theorem IsPlaced.turnFirst {v : PairPlace} (h : v.IsPlaced) : (turnFirst v).IsPlaced :=
  h

/-- The parameters of the exchange, outer loop and exchange that end where the inner loop does. -/
def exchangeLoop : Path (swap (stackAt 0 0)) (swap (stackAt 0 (2 * π))) :=
  (((Path.segment (halvesAt 0 0) (pushedHalvesAt 0 0)).trans
      (Path.segment (pushedHalvesAt 0 0) (stackAt 0 0))).map swap.continuous).symm.trans <|
  ((((Path.segment ((0 : ℝ), (0 : ℝ)) (0, π)).map turned.continuous).symm.cast
      (show swap (halvesAt 0 0) = turned (0, π) by
        rw [show (π : ℝ) = 0 + π from (zero_add π).symm, turned_add_pi, turned_zero])
      turned_zero.symm)).trans <|
  ((Path.segment (halvesAt 0 0) (pushedHalvesAt 0 0)).trans
      (Path.segment (pushedHalvesAt 0 0) (stackAt 0 0))).trans <|
  (Path.segment (stackAt 0 0) (stackAt (2 * π) 0)).trans <|
  ((Path.segment (halvesAt (2 * π) 0) (pushedHalvesAt (2 * π) 0)).trans
      (Path.segment (pushedHalvesAt (2 * π) 0) (stackAt (2 * π) 0))).symm.trans <|
  ((((Path.segment ((0 : ℝ), (0 : ℝ)) (0, π)).map turned.continuous).symm.map
      (turnFirst.comp swap).continuous).cast
      (show halvesAt (2 * π) 0 = turnFirst (swap (turned (0, π))) by
        rw [show (π : ℝ) = 0 + π from (zero_add π).symm, turned_add_pi, turned_zero]
        simp [turnFirst, halvesAt, swap_apply])
      (show swap (halvesAt 0 (2 * π)) = turnFirst (swap (turned (0, 0))) by
        rw [turned_zero]
        simp [turnFirst, halvesAt, swap_apply])).trans <|
  ((Path.segment (halvesAt 0 (2 * π)) (pushedHalvesAt 0 (2 * π))).trans
      (Path.segment (pushedHalvesAt 0 (2 * π)) (stackAt 0 (2 * π)))).map swap.continuous

theorem winding_exchangeLoop (t : I) : (exchangeLoop t).winding ∈ Icc 0 (2 * π) := by
  have hπ := Real.pi_pos
  have hs : ∀ {v w : PairPlace}, v.winding ∈ Icc (-(2 * π)) 0 → w.winding ∈ Icc (-(2 * π)) 0 →
      ∀ s : I, (swap (Path.segment v w s)).winding ∈ Icc 0 (2 * π) := fun {v w} hv hw s => by
    have h : ∀ u : PairPlace, (swap u).winding = -u.winding := fun u => by
      simp [winding, swap_apply, DiscPlace.angle]
    have := convex_Icc (-(2 * π)) 0 hv hw (by linarith [s.2.2] : (0 : ℝ) ≤ 1 - s) s.2.1
      (sub_add_cancel _ _)
    simp only [smul_eq_mul] at this
    rw [h, segment_eq, winding_combination]
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hχ : ∀ s : I, (Path.segment ((0 : ℝ), (0 : ℝ)) (0, π) s).1 = 0 ∧
      (Path.segment ((0 : ℝ), (0 : ℝ)) (0, π) s).2 ∈ Icc 0 π := fun s => by
    simp [Path.segment, AffineMap.lineMap_apply_module, mul_le_of_le_one_left hπ.le s.2.2,
      mul_nonneg s.2.1 hπ.le]
  have ht : ∀ s : I, (turned (Path.segment ((0 : ℝ), (0 : ℝ)) (0, π) s)).winding ∈ Icc 0 π :=
    fun s => by
      obtain ⟨h1, h2⟩ := hχ s
      rw [show Path.segment ((0 : ℝ), (0 : ℝ)) (0, π) s =
        (0, (Path.segment ((0 : ℝ), (0 : ℝ)) (0, π) s).2) from Prod.ext h1 rfl]
      exact winding_turned_mem h2
  refine winding_trans_mem (fun s => ?_) (winding_trans_mem (fun s => ?_)
    (winding_trans_mem (fun s => ?_) (winding_trans_mem (fun s => ?_)
      (winding_trans_mem (fun s => ?_) (winding_trans_mem (fun s => ?_) (fun s => ?_)))))) t
  · simp only [Path.symm_apply, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs
    all_goals refine hs ?_ ?_ _
    all_goals simp [winding, halvesAt, pushedHalvesAt, stackAt, DiscPlace.angle, hπ.le]
  · simp only [Path.cast_coe, Path.symm_apply, Path.map_coe, Function.comp_apply]
    exact ⟨(ht _).1, (ht _).2.trans (by linarith)⟩
  · simp only [Path.trans_apply]
    split_ifs
    all_goals refine winding_segment_mem ?_ ?_ _
    all_goals simp [winding, halvesAt, pushedHalvesAt, stackAt, DiscPlace.angle, hπ.le]
  · refine winding_segment_mem ?_ ?_ s <;>
      simp [winding, stackAt, DiscPlace.angle, hπ.le]
  · simp only [Path.symm_apply, Function.comp_apply, Path.trans_apply]
    split_ifs
    all_goals refine winding_segment_mem ?_ ?_ _
    all_goals simp [winding, halvesAt, pushedHalvesAt, stackAt, DiscPlace.angle, hπ.le]
  · simp only [Path.cast_coe, Path.symm_apply, Path.map_coe, ContinuousMap.comp_apply,
      Function.comp_apply]
    have h : ∀ u : PairPlace, (turnFirst (swap u)).winding = 2 * π - u.winding := fun u => by
      simp [winding, turnFirst, swap_apply, DiscPlace.angle]
      ring
    rw [h]
    exact ⟨by linarith [(ht (σ s)).2], by linarith [(ht (σ s)).1]⟩
  · simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs
    all_goals refine hs ?_ ?_ _
    all_goals simp [winding, halvesAt, pushedHalvesAt, stackAt, DiscPlace.angle, hπ.le]

/-- The parameters are admissible and the two centres differ. -/
abbrev Separated : Type := {v : PairPlace // v.IsPlaced ∧ v.Apart}

/-- Two halves of a disc, as separated parameters. -/
def turnedSeparated : C(ℝ × ℝ, Separated) :=
  ⟨fun p => ⟨turned p, isPlaced_turned p, apart_turned p⟩, turned.continuous.subtype_mk _⟩

/-- The first disc stays outside the second, which is not pushed. -/
def Outer (v : PairPlace) : Prop :=
  v.IsPlaced ∧ v.1.2.time = 0 ∧ v.1.2.dist < v.1.1.dist + 3 / 16 * v.1.1.time

theorem Outer.apart {v : PairPlace} (h : v.Outer) : v.Apart := by
  obtain ⟨⟨h₁, h₂, -⟩, h0, hlt⟩ := h
  refine DiscPlace.pushedCentre_ne_of_dist h₁ h₂ (ne_of_gt ?_)
  rw [h0, pushRadius_zero]
  refine hlt.trans_le ?_
  rw [pushRadius_of_le (by linarith [h₁.1, h₁.2.2.1])]
  nlinarith [h₁.2.2.2.1, h₁.1, h₁.2.2.1]

theorem Outer.combination {v w : PairPlace} (hv : v.Outer) (hw : w.Outer) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : (a • v + b • w).Outer := by
  refine ⟨convex_setOf_isPlaced hv.1 hw.1 ha hb hab, ?_, ?_⟩
  · have hv' := hv.2.1
    have hw' := hw.2.1
    simp only [DiscPlace.time] at hv' hw'
    simp [DiscPlace.time, hv', hw']
  · have hv' := hv.2.2
    have hw' := hw.2.2
    simp only [DiscPlace.dist, DiscPlace.time, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hv' hw' ⊢
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab
      subst hab
      simpa using hw'
    · nlinarith [mul_lt_mul_of_pos_left hv' ha', mul_le_mul_of_nonneg_left hw'.le hb]

theorem Outer.segment {v w : PairPlace} (hv : v.Outer) (hw : w.Outer) (t : I) :
    (Path.segment v w t).Outer := by
  rw [segment_eq]
  exact hv.combination hw (by linarith [t.2.2]) t.2.1 (sub_add_cancel _ _)

theorem outer_halvesAt (θ θ' : ℝ) : (halvesAt θ θ').Outer := by
  refine ⟨isPlaced_halvesAt θ θ', rfl, ?_⟩
  norm_num [halvesAt]

theorem outer_pushedHalvesAt (θ θ' : ℝ) : (pushedHalvesAt θ θ').Outer := by
  refine ⟨isPlaced_pushedHalvesAt θ θ', rfl, ?_⟩
  norm_num [pushedHalvesAt]

theorem outer_stackAt (θ θ' : ℝ) : (stackAt θ θ').Outer := by
  refine ⟨isPlaced_stackAt θ θ', rfl, ?_⟩
  norm_num [stackAt]

/-- The parameters of the inner loop of the second disc and the outer loop of the first, between the
motions of the halves. -/
def twoLoops : Path (halvesAt 0 0) (halvesAt (2 * π) (2 * π)) :=
  ((Path.segment (halvesAt 0 0) (pushedHalvesAt 0 0)).trans
      (Path.segment (pushedHalvesAt 0 0) (stackAt 0 0))).trans <|
  (Path.segment (stackAt 0 0) (stackAt 0 (2 * π))).trans <|
  (Path.segment (stackAt 0 (2 * π)) (stackAt (2 * π) (2 * π))).trans <|
  ((Path.segment (halvesAt (2 * π) (2 * π)) (pushedHalvesAt (2 * π) (2 * π))).trans
      (Path.segment (pushedHalvesAt (2 * π) (2 * π)) (stackAt (2 * π) (2 * π)))).symm

theorem outer_twoLoops (t : I) : (twoLoops t).Outer := by
  simp only [twoLoops, Path.trans_apply, Path.symm_apply, Function.comp_apply]
  split_ifs <;>
    refine Outer.segment ?_ ?_ _ <;>
    first
    | exact outer_halvesAt _ _
    | exact outer_pushedHalvesAt _ _
    | exact outer_stackAt _ _

/-- The angles of the pair and of the line through its halves along a turn and a loop. -/
def turnThenLoop : Path ((0 : ℝ), (0 : ℝ)) (2 * π, 0) :=
  (Path.segment ((0 : ℝ), (0 : ℝ)) (0, -π)).trans
    ((Path.segment ((0 : ℝ), -π) (0, -(2 * π))).trans
      (Path.segment ((0 : ℝ), -(2 * π)) (2 * π, 0)))

theorem turned_diag_start : turned (0, -(2 * π)) = halvesAt 0 0 :=
  turned_eq_halvesAt (by
    rw [show ((-(2 * π) - 0 : ℝ) : ℂ) * Complex.I = -(2 * π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one])

theorem turned_diag_end : turned (2 * π, 0) = halvesAt (2 * π) (2 * π) :=
  turned_eq_halvesAt (by
    rw [show ((0 - 2 * π : ℝ) : ℂ) * Complex.I = -(2 * π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one])

/-- The two loops, as separated parameters. -/
def twoLoopsSeparated :
    Path (turnedSeparated (0, -(2 * π))) (turnedSeparated (2 * π, 0)) where
  toFun t := ⟨twoLoops t, (outer_twoLoops t).1, (outer_twoLoops t).apart⟩
  continuous_toFun := twoLoops.continuous.subtype_mk _
  source' := Subtype.ext (twoLoops.source.trans turned_diag_start.symm)
  target' := Subtype.ext (twoLoops.target.trans turned_diag_end.symm)

theorem homotopic_twoLoops :
    Path.Homotopic ((Path.segment ((0 : ℝ), -(2 * π)) (2 * π, 0)).map turnedSeparated.continuous)
      twoLoopsSeparated := by
  have h : ∀ t : I, (turned (Path.segment ((0 : ℝ), -(2 * π)) (2 * π, 0) t)).Outer := fun t => by
    rw [show Path.segment ((0 : ℝ), -(2 * π)) (2 * π, 0) t =
      ((2 * π * t : ℝ), (2 * π * t - 2 * π : ℝ)) by
        ext <;> simp [Path.segment, AffineMap.lineMap_apply_module] <;> ring,
      turned_eq_halvesAt (by
        rw [show ((2 * π * t - 2 * π - 2 * π * t : ℝ) : ℂ) * Complex.I = -(2 * π * Complex.I) by
            push_cast; ring,
          Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one])]
    exact outer_halvesAt _ _
  let V : I × I → PairPlace := fun s =>
    (1 - (s.1 : ℝ)) • turned (Path.segment ((0 : ℝ), -(2 * π)) (2 * π, 0) s.2) +
      (s.1 : ℝ) • twoLoops s.2
  have hV : ∀ s, (V s).Outer := fun s =>
    (h s.2).combination (outer_twoLoops s.2) (by linarith [s.1.2.2]) s.1.2.1 (sub_add_cancel _ _)
  refine ⟨{ toFun := fun s => ⟨V s, (hV s).1, (hV s).apart⟩
            continuous_toFun := Continuous.subtype_mk (by fun_prop) _
            map_zero_left := fun t => Subtype.ext (by simp [V]; rfl)
            map_one_left := fun t => Subtype.ext (by simp [V, twoLoopsSeparated])
            prop' := ?_ }⟩
  rintro u t (rfl | rfl) <;> refine Subtype.ext ?_
  · simp [V, turnedSeparated, turned_diag_start, ← add_smul]
  · simp [V, turnedSeparated, turned_diag_end, ← add_smul]

/-- In separated parameters the loop of the pair is a clockwise turn followed by the two loops. -/
theorem homotopic_pairLoop :
    Path.Homotopic ((Path.segment ((0 : ℝ), (0 : ℝ)) (2 * π, 0)).map turnedSeparated.continuous)
      (((Path.segment ((0 : ℝ), (0 : ℝ)) (0, -π)).map turnedSeparated.continuous).trans
        (((Path.segment ((0 : ℝ), -π) (0, -(2 * π))).map turnedSeparated.continuous).trans
          twoLoopsSeparated)) := by
  refine Path.Homotopic.trans ?_ ((Path.Homotopic.refl _).hcomp
    ((Path.Homotopic.refl _).hcomp homotopic_twoLoops))
  rw [← Path.map_trans, ← Path.map_trans]
  exact (SimplyConnectedSpace.paths_homotopic (Path.segment ((0 : ℝ), (0 : ℝ)) (2 * π, 0))
    turnThenLoop).map turnedSeparated

end PairPlace

namespace DiscEmbeddings

open PairPlace

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1} {r : ℕ}
  {e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r}
  {x y : DiscEmbeddings
    (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) (r + 2)}

theorem placedPoint_turn {P : DiscPlace} (h : P.IsPlaced) (n : ℤ)
    (h' : DiscPlace.IsPlaced (P.1, P.2.1 + n * (2 * π), P.2.2)) (z : PlaneDisc) :
    d.placedPoint (⟨_, h'⟩, z) = d.placedPoint (⟨P, h⟩, z) := by
  refine congrArg d.puncturePush (Prod.ext rfl (Subtype.ext (congrArg
    (fun w => d.coord.symm (w + (P.size : ℂ) * z)) ?_)))
  simp [DiscPlace.centre, DiscPlace.dist, DiscPlace.angle, add_mul, Complex.exp_add, mul_assoc]
  left
  simpa [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I n

theorem Places.turnFirst {p : Path x y} {v : I → PairPlace} (h : d.Places e v p) :
    d.Places e (PairPlace.turnFirst ∘ v) p := by
  refine ⟨fun t => (h.1 t).turnFirst, fun t z => Eq.trans ?_ (h.2 t z)⟩
  obtain ⟨i, z⟩ := z
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
  · rw [placedMap_zero, placedMap_zero]
    have := placedPoint_turn (d := d) (h.1 t).1 1 (by simpa [DiscPlace.IsPlaced] using (h.1 t).1) z
    exact (congrArg (fun P => d.placedPoint (P, z))
      (Subtype.ext (by simp [first, PairPlace.turnFirst]))).trans this
  · rfl
  · rfl

theorem Places.of_eq {v w : I → PairPlace} {p : Path x y} (h : d.Places e v p)
    (hvw : ∀ t, v t = w t) : d.Places e w p := by
  obtain rfl := funext hvw
  exact h

variable (d e)

/-- The motion of the halves, with the discs exchanged. -/
def swappedMotion :
    Path ((DiscConfiguration.relabel (swapFirst r)).precomp
        ((DiscConfiguration.pair r).precomp (d.punctureInterval.join r e)))
      (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e)) :=
  ((d.punctureInterval.motionAt e).map
    (DiscConfiguration.relabel (swapFirst r)).precomp.continuous).cast rfl
      (d.relabel_swapFirst_relabel_swapFirst _).symm

/-- The anticlockwise half turn of the two halves beside the pushed family. -/
def halfTurnAt :
    Path ((DiscConfiguration.pair r).precomp (d.punctureInterval.join r e))
      ((DiscConfiguration.relabel (swapFirst r)).precomp
        ((DiscConfiguration.pair r).precomp (d.punctureInterval.join r e))) :=
  (DiscMotion.halfTurn r).path _ (DiscMotion.halfTurn_zero _) (DiscMotion.halfTurn_one _)

/-- The half turn, with the discs exchanged. -/
def swappedHalfTurn :
    Path ((DiscConfiguration.relabel (swapFirst r)).precomp
        ((DiscConfiguration.pair r).precomp (d.punctureInterval.join r e)))
      ((DiscConfiguration.pair r).precomp (d.punctureInterval.join r e)) :=
  ((d.halfTurnAt e).map (DiscConfiguration.relabel (swapFirst r)).precomp.continuous).cast rfl
    (d.relabel_swapFirst_relabel_swapFirst _).symm

/-- The inner loop, with the discs exchanged. -/
abbrev swappedInnerLoop :
    Path ((DiscConfiguration.relabel (swapFirst r)).precomp
        (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e)))
      ((DiscConfiguration.relabel (swapFirst r)).precomp
        (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e))) :=
  (d.punctureLoop (d.punctureInterval.join r e)).map
    (DiscConfiguration.relabel (swapFirst r)).precomp.continuous

/-- The outer loop, with the discs exchanged. -/
abbrev swappedOuterLoop :
    Path ((DiscConfiguration.relabel (swapFirst r)).precomp
        (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e)))
      ((DiscConfiguration.relabel (swapFirst r)).precomp
        (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e))) :=
  ((d.punctureLoop e).map (d.punctureInterval.join (r + 1)).continuous).map
    (DiscConfiguration.relabel (swapFirst r)).precomp.continuous

theorem places_swappedMotion {θ θ' : ℝ} (hθ : Complex.exp ((θ : ℂ) * Complex.I) = 1)
    (hθ' : Complex.exp ((θ' : ℂ) * Complex.I) = 1) :
    d.Places e (((Path.segment (halvesAt θ θ') (pushedHalvesAt θ θ')).trans
        (Path.segment (pushedHalvesAt θ θ') (stackAt θ θ'))).map PairPlace.swap.continuous)
      (d.swappedMotion e) :=
  ((d.places_motionAt e hθ hθ').swap.congr fun _ => rfl).of_eq fun _ => rfl

theorem places_halfTurnAt :
    d.Places e ((Path.segment ((0 : ℝ), (0 : ℝ)) (0, π)).map turned.continuous) (d.halfTurnAt e) :=
  (d.places_halfTurn e (DiscMotion.halfTurn_zero _) (DiscMotion.halfTurn_one _)).of_eq fun t =>
    congrArg turned (Prod.ext (by simp [Path.segment, AffineMap.lineMap_apply_module])
      (by simp [Path.segment, AffineMap.lineMap_apply_module, mul_comm]))

theorem places_swappedOuterLoop {θ θ' : ℝ} (hθ : Complex.exp ((θ : ℂ) * Complex.I) = 1)
    (hθ' : Complex.exp ((θ' : ℂ) * Complex.I) = 1) :
    d.Places e (Path.segment (stackAt θ θ') (stackAt (θ + 2 * π) θ')) (d.swappedOuterLoop e) :=
  (d.places_outerLoop e hθ hθ').swap.of_eq fun _ => rfl

theorem places_swappedInnerLoop {θ θ' : ℝ} (hθ : Complex.exp ((θ : ℂ) * Complex.I) = 1)
    (hθ' : Complex.exp ((θ' : ℂ) * Complex.I) = 1) :
    d.Places e (Path.segment (stackAt θ θ') (stackAt θ (θ' + 2 * π))) (d.swappedInnerLoop e) :=
  (d.places_innerLoop e hθ hθ').swap.of_eq fun _ => rfl

theorem places_exchangeLoop :
    d.Places e exchangeLoop
      ((d.swappedMotion e).symm.trans <| (d.halfTurnAt e).symm.trans <|
        (d.punctureInterval.motionAt e).trans <| (d.swappedOuterLoop e).trans <|
          (d.punctureInterval.motionAt e).symm.trans <| (d.swappedHalfTurn e).symm.trans
            (d.swappedMotion e)) := by
  have h0 : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
  have h2 : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  have h₄ : d.Places e (Path.segment (stackAt 0 0) (stackAt (2 * π) 0)) (d.swappedOuterLoop e) :=
    (d.places_swappedOuterLoop e h0 h0).of_eq fun t => by rw [segment_eq, segment_eq, zero_add]
  refine Places.trans ?_ (Places.trans ?_ (Places.trans ?_ (Places.trans h₄
    (Places.trans ?_ (Places.trans ?_ ?_)))))
  · exact (d.places_swappedMotion e h0 h0).symm
  · exact (d.places_halfTurnAt e).symm.of_eq fun _ => rfl
  · exact d.places_motionAt e h0 h0
  · exact (d.places_motionAt e h2 h0).symm
  · exact (((d.places_halfTurnAt e).swap.congr (q := d.swappedHalfTurn e) fun _ => rfl).symm
      |>.turnFirst).of_eq fun _ => rfl
  · exact d.places_swappedMotion e h0 h2

/-- The inner loop round the puncture is a clockwise exchange, the outer loop and a clockwise
exchange. -/
theorem homotopic_exchange_outerLoop :
    (d.punctureLoop (d.punctureInterval.join r e)).Homotopic
      ((d.swappedMotion e).symm.trans <| (d.halfTurnAt e).symm.trans <|
        (d.punctureInterval.motionAt e).trans <| (d.swappedOuterLoop e).trans <|
          (d.punctureInterval.motionAt e).symm.trans <| (d.swappedHalfTurn e).symm.trans
            (d.swappedMotion e)) := by
  have h0 : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
  have h2 : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hq := d.places_exchangeLoop e
  have hp : d.Places e
      ((Path.segment (stackAt 0 0) (stackAt 0 (2 * π))).map PairPlace.swap.continuous)
      (d.punctureLoop (d.punctureInterval.join r e)) :=
    (d.places_innerLoop e h0 h0).of_eq fun t => by simp
  refine hp.homotopic_segment hq fun u t hu _ ht ht' => ?_
  set v := (Path.segment (stackAt 0 0) (stackAt 0 (2 * π))).map PairPlace.swap.continuous
  have hV := convex_setOf_isPlaced (hp.1 t) (hq.1 t) (by linarith [u.2.2] : (0 : ℝ) ≤ 1 - u)
    u.2.1 (sub_add_cancel _ _)
  have hv : (v t).winding = 2 * π * t := by
    show (PairPlace.swap (Path.segment (stackAt 0 0) (stackAt 0 (2 * π)) t)).winding = _
    rw [segment_eq]
    simp [winding, swap_apply, stackAt, DiscPlace.angle]
    ring
  have hw := winding_exchangeLoop t
  have hu1 : (u : ℝ) < 1 := by assumption
  have hu0 : (0 : ℝ) < u := hu
  have ht0 : (0 : ℝ) < t := ht
  have ht1 : (t : ℝ) < 1 := ht'
  have hdiff : 0 < (1 - (u : ℝ)) * (v t).winding + u * (exchangeLoop t).winding ∧
      (1 - (u : ℝ)) * (v t).winding + u * (exchangeLoop t).winding < 2 * π := by
    rw [hv]
    constructor
    · nlinarith [mul_nonneg hu0.le hw.1, mul_pos (mul_pos (sub_pos.2 hu1) Real.two_pi_pos) ht0]
    · nlinarith [mul_le_mul_of_nonneg_left hw.2 hu0.le,
        mul_pos (mul_pos (sub_pos.2 hu1) Real.two_pi_pos) (sub_pos.2 ht1)]
  rw [← winding_combination, winding] at hdiff
  exact DiscPlace.pushedCentre_ne_of_angle hV.1 hV.2.1 (sub_ne_zero.1 hdiff.1.ne')
    (abs_lt.2 ⟨by linarith [hdiff.1, Real.pi_pos], hdiff.2⟩)

/-- The loop of a disc holding two halves is their clockwise full turn, then the inner loop of the
second and the outer loop of the first. -/
theorem homotopic_turn_loops :
    ((d.punctureLoop e).map (DiscConfiguration.pair r).precomp.continuous).Homotopic
      ((d.swappedHalfTurn e).symm.trans <| (d.halfTurnAt e).symm.trans <|
        (d.punctureInterval.motionAt e).trans <| (d.swappedInnerLoop e).trans <|
          (d.swappedOuterLoop e).trans (d.punctureInterval.motionAt e).symm) := by
  have h0 : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
  have h2 : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hsw : ∀ χ : ℝ, PairPlace.swap (turned (0, χ)) = turned (0, χ - π) := fun χ => by
    conv_lhs => rw [show χ = χ - π + π by ring, turned_add_pi]
    simp [swap_apply]
  have h₂ : d.Places e (Path.segment (stackAt 0 0) (stackAt 0 (2 * π)))
      (d.swappedInnerLoop e) :=
    (d.places_swappedInnerLoop e h0 h0).of_eq fun t => by rw [segment_eq, segment_eq, zero_add]
  have h₃ : d.Places e (Path.segment (stackAt 0 (2 * π)) (stackAt (2 * π) (2 * π)))
      (d.swappedOuterLoop e) :=
    (d.places_swappedOuterLoop e h0 h2).of_eq fun t => by rw [segment_eq, segment_eq, zero_add]
  have hloops : d.Places e twoLoops
      ((d.punctureInterval.motionAt e).trans <| (d.swappedInnerLoop e).trans <|
        (d.swappedOuterLoop e).trans (d.punctureInterval.motionAt e).symm) :=
    (d.places_motionAt e h0 h0).trans <| h₂.trans <| h₃.trans <|
      (d.places_motionAt e h2 h2).symm.of_eq fun _ => rfl
  have hT₁ : d.Places e ((Path.segment ((0 : ℝ), (0 : ℝ)) (0, -π)).map turned.continuous)
      (d.swappedHalfTurn e).symm :=
    ((d.places_halfTurnAt e).swap.congr (q := d.swappedHalfTurn e) fun _ => rfl).symm.of_eq
      fun t => by
        simp only [Function.comp_apply, Path.map_coe]
        rw [show Path.segment ((0 : ℝ), (0 : ℝ)) (0, π) (σ t) = (0, π - π * t) by
            (ext <;> simp [Path.segment, AffineMap.lineMap_apply_module]); ring,
          show Path.segment ((0 : ℝ), (0 : ℝ)) (0, -π) t = (0, -(π * t)) by
            (ext <;> simp [Path.segment, AffineMap.lineMap_apply_module]); ring,
          hsw, show π - π * (t : ℝ) - π = -(π * t) by ring]
  have hT₂ : d.Places e ((Path.segment ((0 : ℝ), -π) (0, -(2 * π))).map turned.continuous)
      (d.halfTurnAt e).symm :=
    (d.places_halfTurnAt e).symm.of_eq fun t => by
      simp only [Function.comp_apply, Path.map_coe]
      rw [show Path.segment ((0 : ℝ), (0 : ℝ)) (0, π) (σ t) = (0, -π - π * t + π + π) by
          (ext <;> simp [Path.segment, AffineMap.lineMap_apply_module]); ring,
        show Path.segment ((0 : ℝ), -π) (0, -(2 * π)) t = (0, -π - π * t) by
          (ext <;> simp [Path.segment, AffineMap.lineMap_apply_module]); ring,
        turned_add_pi, turned_add_pi]
      rfl
  let α := (Path.segment ((0 : ℝ), (0 : ℝ)) (2 * π, 0)).map turnedSeparated.continuous
  let β := ((Path.segment ((0 : ℝ), (0 : ℝ)) (0, -π)).map turnedSeparated.continuous).trans
    (((Path.segment ((0 : ℝ), -π) (0, -(2 * π))).map turnedSeparated.continuous).trans
      twoLoopsSeparated)
  obtain ⟨F⟩ := homotopic_pairLoop
  have hp : d.Places e (fun t => (α t).1)
      ((d.punctureLoop e).map (DiscConfiguration.pair r).precomp.continuous) :=
    (d.places_pairLoop e).of_eq fun t => congrArg turned
      (Prod.ext (by simp [Path.segment, AffineMap.lineMap_apply_module, mul_comm])
        (by simp [Path.segment, AffineMap.lineMap_apply_module]))
  let ν : C(Separated, PairPlace) := ⟨Subtype.val, continuous_subtype_val⟩
  have hq : d.Places e (β.map ν.continuous)
      ((d.swappedHalfTurn e).symm.trans <| (d.halfTurnAt e).symm.trans <|
        (d.punctureInterval.motionAt e).trans <| (d.swappedInnerLoop e).trans <|
          (d.swappedOuterLoop e).trans (d.punctureInterval.motionAt e).symm) := by
    rw [Path.map_trans, Path.map_trans]
    exact Places.trans (hT₁.of_eq fun _ => rfl)
      (Places.trans (hT₂.of_eq fun _ => rfl) (hloops.of_eq fun _ => rfl))
  exact d.homotopic_of_places e hp hq
    ⟨fun s => (F s).1, continuous_subtype_val.comp F.continuous⟩ (fun s => (F s).2.1)
    (fun s _ _ _ _ => (F s).2.2) (fun t => congrArg Subtype.val (F.apply_zero t))
    (fun t => congrArg Subtype.val (F.apply_one t))
    (fun u => congrArg Subtype.val ((F.source u).trans α.source.symm))
    (fun u => congrArg Subtype.val ((F.target u).trans α.target.symm))

end DiscEmbeddings

end Canon

end
