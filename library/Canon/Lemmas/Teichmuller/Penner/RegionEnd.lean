/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.RegionChart
import Mathlib.Analysis.Complex.CoveringMap

/-!
# The end of a component over the puncture at zero

The points of a component over the punctured unit disc about `0` form copies of its universal
cover, the half-plane of negative real parts under the exponential.  Going once around is a deck
element, which moves every point: a circle about `0` does not lift to a loop, as this loop would
bound a disc in the component.

## Main definitions and statements

* `Teichmuller.IsEndMap`: the copies of the half-plane.
* `Teichmuller.IsPieceChart.exists_endMap`, `Teichmuller.IsEndMap.range_eq`: they exist and are
  the components.
* `Teichmuller.IsEndMap.smul_ne`: the deck element moves every point.
-/

open UpperHalfPlane Topology Filter Set Surface.PointPush
open scoped MatrixGroups unitInterval

noncomputable section

namespace Teichmuller

/-- The half-plane of negative real parts. -/
abbrev leftHalfPlane : Type := {w : ℂ // w.re < 0}

/-- The half-plane of negative real parts is contractible. -/
instance : ContractibleSpace leftHalfPlane :=
  (convex_halfSpace_re_lt 0).contractibleSpace ⟨-1, by simp⟩

/-- The half-plane of negative real parts is locally path connected. -/
instance : LocallyPathConnectedSpace leftHalfPlane :=
  (isOpen_lt Complex.continuous_re continuous_const).locallyPathConnectedSpace

/-- The exponential of a negative real part is in the punctured unit disc. -/
theorem norm_exp_lt_one (w : leftHalfPlane) : ‖Complex.exp w.1‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  exact w.2

/-- The punctured unit disc avoids `0` and `1`. -/
theorem mem_twicePuncturedPlane_of_norm {v : ℂ} (h0 : v ≠ 0) (h1 : ‖v‖ < 1) :
    v ∈ twicePuncturedPlane :=
  mem_twicePuncturedPlane.2 ⟨h0, fun h => by simp [h] at h1⟩

/-- A point moved along one turn. -/
def turn (w : leftHalfPlane) (s : ℝ) : leftHalfPlane :=
  ⟨w.1 + (2 * Real.pi * s : ℝ) * Complex.I, by simpa using w.2⟩

/-- The turned point is continuous in both variables. -/
theorem continuous_turn : Continuous fun x : leftHalfPlane × ℝ => turn x.1 x.2 :=
  Continuous.subtype_mk (by fun_prop) _

/-- No turn. -/
theorem turn_zero (w : leftHalfPlane) : turn w 0 = w := Subtype.ext (by simp [turn])

/-- Turns add up. -/
theorem turn_add (w : leftHalfPlane) (s t : ℝ) : turn (turn w s) t = turn w (s + t) :=
  Subtype.ext (by simp [turn]; ring)

/-- Whole turns do not change the exponential. -/
theorem exp_turn_intCast (w : leftHalfPlane) (n : ℤ) :
    Complex.exp (turn w n).1 = Complex.exp w.1 := by
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
  simp [turn]
  ring

/-- Points of the half-plane with one exponential are whole turns apart. -/
theorem exists_turn_eq {w w' : leftHalfPlane} (h : Complex.exp w.1 = Complex.exp w'.1) :
    ∃ n : ℤ, turn w' n = w := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, Subtype.ext ?_⟩
  rw [hn]
  simp [turn]
  ring

/-- The map `E` puts the universal cover of the punctured unit disc into `R`, above the chart,
and `γ` is the deck element of one turn. -/
structure IsEndMap (Δ : Subgroup SL(2, ℝ)) (R : Set ℍ) (q : ℍ → ℂ) (E : C(leftHalfPlane, ℍ))
    (γ : SL(2, ℝ)) : Prop where
  /-- The values are in the component. -/
  mem : ∀ w, E w ∈ R
  /-- The chart is the exponential. -/
  apply_eq : ∀ w, q (E w) = Complex.exp w.1
  /-- The element is a deck element. -/
  mem_group : γ ∈ Δ
  /-- One turn. -/
  turn_eq : ∀ w, E (turn w 1) = γ • E w

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {R : Set ℍ}
  {q : ℍ → ℂ} {E E' : C(leftHalfPlane, ℍ)} {γ γ' : SL(2, ℝ)}

/-- Through every point over the punctured unit disc there is an end map. -/
theorem IsPieceChart.exists_endMap (hq : IsPieceChart Δ R q) {y : ℍ} (hy : y ∈ R)
    (h : ‖q y‖ < 1) :
    ∃ (E : C(leftHalfPlane, ℍ)) (γ : SL(2, ℝ)), IsEndMap Δ R q E γ ∧
      ∃ w, E w = y := by
  have h0 : q y ≠ 0 := (mem_twicePuncturedPlane.1 (hq.mem y hy)).1
  let w₀ : leftHalfPlane := ⟨Complex.log (q y), by
    rw [Complex.log_re]
    exact Real.log_neg (norm_pos_iff.2 h0) h⟩
  obtain ⟨E, hE0, hE⟩ := hq.exists_lift leftHalfPlane ⟨fun w => Complex.exp w.1, by fun_prop⟩
    (fun w => mem_twicePuncturedPlane_of_norm (Complex.exp_ne_zero _) (norm_exp_lt_one w)) w₀ y hy
    (Complex.exp_log h0).symm
  have hturn : q (E w₀) = q (E (turn w₀ 1)) := by
    rw [(hE _).2, (hE _).2]
    exact ((exp_turn_intCast w₀ 1).symm.trans (by rw [Int.cast_one]; rfl))
  obtain ⟨γ, hγ, hγE⟩ := (hq.apply_eq_iff _ (hE w₀).1 _ (hE _).1).1 hturn
  refine ⟨E, γ, ⟨fun w => (hE w).1, fun w => (hE w).2, hγ, fun w => ?_⟩, w₀, hE0⟩
  refine (hq.smul_eq_of_lift E ⟨fun w => E (turn w 1),
    E.continuous.comp (continuous_turn.comp (Continuous.prodMk_left 1))⟩ (fun w => (hE w).1)
    (fun w => (hE _).1) (fun w => ?_) hγ hγE w).symm
  rw [(hE _).2]
  refine Eq.trans ?_ (hE _).2.symm
  have := exp_turn_intCast w 1
  rw [Int.cast_one] at this
  exact this.symm

/-- The values are over the punctured unit disc. -/
theorem IsEndMap.norm_lt_one (hE : IsEndMap Δ R q E γ) (w : leftHalfPlane) : ‖q (E w)‖ < 1 := by
  rw [hE.apply_eq]
  exact norm_exp_lt_one w

/-- Several turns. -/
theorem IsEndMap.turn_intCast (hE : IsEndMap Δ R q E γ) (w : leftHalfPlane) (n : ℤ) :
    E (turn w n) = γ ^ n • E w := by
  induction n using Int.induction_on with
  | zero => simp [turn_zero]
  | succ k ih =>
    rw [zpow_add_one, (Commute.self_zpow γ _).symm.eq, mul_smul, ← ih, ← hE.turn_eq, turn_add]
    push_cast
    ring_nf
  | pred k ih =>
    rw [zpow_sub_one, (Commute.self_zpow γ _).symm.inv_right.eq, mul_smul, ← ih,
      eq_inv_smul_iff, ← hE.turn_eq, turn_add]
    push_cast
    ring_nf

/-- Two points of one end map with one chart value differ by a power of the turn. -/
theorem IsEndMap.exists_zpow (hE : IsEndMap Δ R q E γ) {w w' : leftHalfPlane}
    (h : q (E w) = q (E w')) : ∃ n : ℤ, E w' = γ ^ n • E w := by
  rw [hE.apply_eq, hE.apply_eq] at h
  obtain ⟨n, hn⟩ := exists_turn_eq h.symm
  exact ⟨n, by rw [← hE.turn_intCast, hn]⟩

/-- A preconnected set over the punctured disc that meets an end map lies in it. -/
theorem IsEndMap.subset_range (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q) (hR : IsOpen R)
    {A : Set ℍ} (hA : IsPreconnected A) (hAR : A ⊆ R) (hAq : ∀ z ∈ A, ‖q z‖ < 1)
    (hne : (A ∩ range E).Nonempty) : A ⊆ range E := by
  set O := R ∩ q ⁻¹' Metric.ball 0 1
  have hO : IsOpen O := hq.continuousOn.isOpen_inter_preimage hR Metric.isOpen_ball
  obtain ⟨a, ha, w₀, rfl⟩ := hne
  intro z hz
  have hsub : A ⊆ connectedComponentIn O (E w₀) := hA.subset_connectedComponentIn ha fun u hu =>
    ⟨hAR hu, mem_ball_zero_iff.2 (hAq u hu)⟩
  have hpc : IsPathConnected (connectedComponentIn O (E w₀)) :=
    hO.connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2
        ⟨hE.mem w₀, mem_ball_zero_iff.2 (hE.norm_lt_one w₀)⟩)
  obtain ⟨α, hα⟩ := hpc.joinedIn _ (hsub ha) z (hsub hz)
  have hαO : ∀ t, α t ∈ O := fun t => connectedComponentIn_subset _ _ (hα t)
  let f : C(I, {v : ℂ // v ≠ 0}) :=
    ⟨fun t => ⟨q (α t), (mem_twicePuncturedPlane.1 (hq.mem _ (hαO t).1)).1⟩,
      (hq.continuousOn.comp_continuous α.continuous fun t => (hαO t).1).subtype_mk _⟩
  have hf0 : f 0 = ⟨_, Complex.exp_ne_zero w₀.1⟩ := Subtype.ext (by
    show q (α 0) = _
    rw [α.source, hE.apply_eq])
  set ℓ := Complex.isCoveringMap_exp.liftPath f w₀.1 hf0
  have hℓ : ∀ t, Complex.exp (ℓ t) = q (α t) := fun t =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts f w₀.1 hf0) t)
  have hre : ∀ t, (ℓ t).re < 0 := fun t => by
    have h := mem_ball_zero_iff.1 (hαO t).2
    rwa [← hℓ, Complex.norm_exp, Real.exp_lt_one_iff] at h
  have heq := hq.eq_of_lift I ⟨fun t => E ⟨ℓ t, hre t⟩, by fun_prop⟩ α.toContinuousMap
    (fun t => hE.mem _) (fun t => (hαO t).1) (fun t => (hE.apply_eq _).trans (hℓ t)) 0 (by
      show E ⟨ℓ 0, hre 0⟩ = α 0
      rw [α.source]
      exact congrArg E (Subtype.ext (Complex.isCoveringMap_exp.liftPath_zero f w₀.1 hf0)))
  exact ⟨⟨ℓ 1, hre 1⟩, (DFunLike.congr_fun heq 1).trans α.target⟩

/-- **The components.** Two end maps that meet have one image. -/
theorem IsEndMap.range_eq (hE : IsEndMap Δ R q E γ) (hE' : IsEndMap Δ R q E' γ')
    (hq : IsPieceChart Δ R q) (hR : IsOpen R) (hne : (range E ∩ range E').Nonempty) :
    range E = range E' := by
  have key : ∀ {F F' : C(leftHalfPlane, ℍ)} {δ δ' : SL(2, ℝ)}, IsEndMap Δ R q F δ →
      IsEndMap Δ R q F' δ' → (range F ∩ range F').Nonempty → range F ⊆ range F' :=
    fun {F F' δ δ'} hF hF' h => hF'.subset_range hq hR (isPreconnected_range F.continuous)
      (range_subset_iff.2 hF.mem) (by rintro _ ⟨w, rfl⟩; exact hF.norm_lt_one w) h
  exact (key hE hE' hne).antisymm (key hE' hE (by rwa [inter_comm]))

/-- The turn moves the circle `‖q‖ = 1 / 2` along a line. -/
def halfCircle (E : C(leftHalfPlane, ℍ)) (s : ℝ) : ℍ :=
  E (turn ⟨((-Real.log 2 : ℝ) : ℂ), by
    rw [Complex.ofReal_re]; linarith [Real.log_pos one_lt_two]⟩ s)

/-- The half circle is continuous. -/
theorem continuous_halfCircle (E : C(leftHalfPlane, ℍ)) : Continuous (halfCircle E) :=
  E.continuous.comp (continuous_turn.comp (Continuous.prodMk_right _))

/-- The chart on the half circle. -/
theorem IsEndMap.apply_halfCircle (hE : IsEndMap Δ R q E γ) (s : ℝ) :
    q (halfCircle E s) = (1 / 2 : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
  rw [halfCircle, hE.apply_eq, turn, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg,
    Real.exp_log two_pos]
  norm_num

/-- Equal values on the half circle lie whole turns apart. -/
theorem IsEndMap.exists_int_of_halfCircle (hE : IsEndMap Δ R q E γ) {s t : ℝ}
    (h : halfCircle E s = halfCircle E t) : ∃ n : ℤ, t = s + n := by
  have h' := congrArg q h
  simp only [halfCircle, hE.apply_eq] at h'
  obtain ⟨n, hn⟩ := exists_turn_eq h'.symm
  refine ⟨n, ?_⟩
  have := congrArg (fun w : leftHalfPlane => w.1.im) hn
  simp [turn] at this
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [mul_add]; linarith)

variable {κ : Type*} [Finite κ] [T2Space S] {c : κ → C(Circle, S)}

/-- **The turn moves every point.** -/
theorem IsEndMap.smul_ne (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q)
    (hp : IsUniformization Δ p) (hc : IsPantsSystem c) (hR : IsOpen R)
    (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
    (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) (z : ℍ) : γ • z ≠ z := by
  intro hz
  have hid := hp.smul_eq_of_fix hE.mem_group hz
  set m := halfCircle E
  have hper : Function.Periodic m 1 := fun s => by
    show E (turn _ (s + 1)) = E (turn _ s)
    rw [← turn_add, hE.turn_eq, hid]
  -- the closed circle as a Jordan curve
  set g : Circle → ℂ := fun u => (hper.lift ((AddCircle.homeomorphCircle (T := (1 : ℝ))
    one_ne_zero).symm u) : ℂ)
  have hlift : Continuous hper.lift := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact continuous_halfCircle E
  have hg : Continuous g := UpperHalfPlane.continuous_coe.comp
    (hlift.comp (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.continuous)
  have hgi : Function.Injective g := fun u v huv => by
    refine (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.injective ?_
    replace huv := UpperHalfPlane.ext huv
    revert huv
    generalize (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm u = a
    generalize (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm v = b
    induction a using QuotientAddGroup.induction_on with | _ a =>
    induction b using QuotientAddGroup.induction_on with | _ b =>
    intro hab
    obtain ⟨k, rfl⟩ := hE.exists_int_of_halfCircle hab
    simp
  set J := range g
  have hJm : J = UpperHalfPlane.coe '' range m := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective
        ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm u)
      exact ⟨_, mem_range_self s, by simp only [g, ← hs]; rfl⟩
    · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (s : AddCircle (1 : ℝ)), by
        simp only [g, Homeomorph.symm_apply_apply]; rfl⟩
  have hJ : Jordan.IsJordanCurve J := ⟨g, hg, hgi, rfl⟩
  have himJ : ∀ v ∈ J, 0 < v.im := by
    rw [hJm]
    rintro _ ⟨u, -, rfl⟩
    exact u.im_pos
  have hcellU : Jordan.cell J ⊆ range UpperHalfPlane.coe := fun v hv =>
    ⟨⟨v, cell_subset_upperHalfPlane hJ.isCompact himJ v hv⟩, rfl⟩
  have hJR : J ⊆ UpperHalfPlane.coe '' R := by
    rw [hJm]
    exact image_mono (range_subset_iff.2 fun s => hE.mem _)
  obtain ⟨f, hf, hfs, hfr'⟩ := Jordan.exists_isEmbedding_closedBall hg hgi
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hQ : IsCompact (UpperHalfPlane.coe ⁻¹' Jordan.cell J) := by
    rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff, image_preimage_eq_inter_range,
      inter_eq_left.2 hcellU, ← hfr']
    exact isCompact_range hf.continuous
  -- no lift gets into the disc
  have hin : UpperHalfPlane.coe ⁻¹' Jordan.inside J ⊆ R := by
    have hmemU : Jordan.inside J ⊆ range UpperHalfPlane.coe := fun v hv => hcellU (Or.inl hv)
    refine mem_of_isPreconnected hR hfr ?_ (fun u hu hpu => ?_) ?_
    · rw [← UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image,
        image_preimage_eq_inter_range, inter_eq_left.2 hmemU]
      exact hJ.isConnected_inside.isPreconnected
    · obtain ⟨i, l, hl, hul⟩ := exists_lift_of_mem hp hpu
      have hsub : UpperHalfPlane.coe '' range l ⊆ Jordan.inside J := by
        refine Jordan.subset_inside_of_isPreconnected ((isPreconnected_range l.continuous).image _
          UpperHalfPlane.continuous_coe.continuousOn) ?_ (mem_image_of_mem _ hul) hu
        refine (disjoint_left.2 ?_)
        rintro _ ⟨v, hv, rfl⟩ hvJ
        obtain ⟨v', hv', e⟩ := hJR hvJ
        rw [UpperHalfPlane.ext e] at hv'
        exact disjoint_left.1 (disjoint_range_of_free hfree hl) hv' hv
      obtain ⟨N, hN, hNl⟩ := exists_deck_lift hp hl
      exact deck_smul_ne hp hc hl hN hNl (l 0) (hp.smul_eq_of_mem_compact hN hQ (z := l 0)
        (fun n => Or.inl (hsub ⟨l (0 + n), mem_range_self _, congrArg _ (hNl n 0)⟩)) _)
    · obtain ⟨v, hv⟩ : (UpperHalfPlane.coe '' R ∩ Jordan.inside J).Nonempty := by
        have hv0 : g 1 ∈ closure (Jordan.inside J) := frontier_subset_closure (by
          rw [hJ.frontier_inside]; exact mem_range_self 1)
        exact mem_closure_iff.1 hv0 _ (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap R hR)
          (hJR (mem_range_self 1))
      obtain ⟨⟨u, hu, rfl⟩, hu'⟩ := hv
      exact ⟨u, hu, hu'⟩
  have hball : ∀ a : Metric.closedBall (0 : ℂ) 1, ∃ u ∈ R, (u : ℂ) = f a := fun a => by
    rcases (hfr' ▸ mem_range_self a : f a ∈ Jordan.cell J) with h | h
    · obtain ⟨u, hu⟩ := hcellU (Or.inl h)
      exact ⟨u, hin (by rwa [mem_preimage, hu]), hu⟩
    · exact hJR h
  choose v hvR hv using hball
  have hvc : Continuous v := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    exact hf.continuous.congr fun a => (hv a).symm
  let π : C(Metric.closedBall (0 : ℂ) 1, ↥twicePuncturedPlane) :=
    ⟨fun a => ⟨q (v a), hq.mem _ (hvR a)⟩,
      (hq.continuousOn.comp_continuous hvc hvR).subtype_mk _⟩
  let h := hf.toHomeomorph
  have hmem : ∀ t : I, (m t : ℂ) ∈ range f := fun t => by
    rw [hfr']
    refine Or.inr ?_
    show _ ∈ J
    rw [hJm]
    exact mem_image_of_mem _ (mem_range_self (t : ℝ))
  let a : C(I, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun t => h.symm ⟨(m t : ℂ), hmem t⟩, h.symm.continuous.comp
      ((UpperHalfPlane.continuous_coe.comp
        ((continuous_halfCircle E).comp continuous_subtype_val)).subtype_mk _)⟩
  have hav : ∀ t, v (a t) = m t := fun t => UpperHalfPlane.ext (by
    rw [hv]
    exact congrArg Subtype.val (h.apply_symm_apply _))
  have h10 : a 1 = a 0 := hf.injective (by
    rw [← hv, ← hv, hav, hav]
    exact congrArg UpperHalfPlane.coe (by simpa using hper 0))
  let l : Path (a 0) (a 0) := ⟨a, rfl, h10⟩
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hloop : ∀ t : I, π (a t) = pantsLoopZero t := fun t => Subtype.ext <| by
    show q (v (a t)) = (1 / 2 : ℂ) * (Circle.loop 0 1 t : ℂ)
    rw [hav, hE.apply_halfCircle]
    simp [Circle.loop, Circle.coe_exp]
    ring_nf
  have hnull : pantsLoopZero.Homotopic (Path.refl pantsBase) :=
    Path.Homotopic.of_forall_eq (fun t => (hloop t).symm)
      (fun t => by
        show pantsBase = π (a 0)
        rw [hloop 0]
        simp)
      ((SimplyConnectedSpace.paths_homotopic l (Path.refl _)).map π)
  obtain ⟨φ, hφ, -⟩ := exists_monoidHom_pantsLoop (Multiplicative.ofAdd (1 : ℤ)) 1
  have h1 : Multiplicative.ofAdd (1 : ℤ) = 1 := by
    rw [← hφ, Path.Homotopic.Quotient.eq.2 hnull]
    exact map_one φ
  exact one_ne_zero (ofAdd_eq_one.1 h1)

end Teichmuller
