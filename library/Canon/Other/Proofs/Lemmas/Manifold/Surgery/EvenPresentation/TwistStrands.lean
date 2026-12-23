import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.TwistWindowLinking
import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.MoveFramed
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.CircleTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.TwistStep

/-!
# A circle round strands of a component

A component of a framed link that is a closed braid is moved until its first `m = 1, 3, 5`
strands pass straight through the unit disc, all other components keeping off the wall of the
cylinder over it. Inserting the framed boundary circle links it `m` times and gives its braid
their full twist.

## Main results

* `Canon.SpatialFramedLink.exists_isCircleTwistVia_closedLink`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

private abbrev V := EuclideanSpace ℝ (Fin 3)

namespace BraidWord

open StrandSystem

variable {n m : ℕ} (w : BraidWord n)

/-- A compact set off a circle in coordinates leaves a thin cylinder round the circle free. -/
private lemma exists_twistWindow (hm : 1 ≤ m) {ι : Type*} [Finite ι] (c : ι → ℝ → V)
    (hc : ∀ k, ContDiff ℝ ∞ (c k)) (hp : ∀ k, Periodic (c k) 1) :
    ∃ W : TwistWindow m, ∀ x : V, x ∈ twistWall → ∀ k t, c k t ≠ W.chart w x := by
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_eqOn_id
    (w.isPositiveEmbedding_windowChart (m := m) one_pos 0 one_pos)
    (isCompact_closedBall (0 : V) (m + 4))
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set y : ι → ℝ → V := fun k t => ψ.toFun 1 (c k t)
  set F : ι → ℝ → ℝ × ℝ := fun k t => (y k t 2, y k t 0 ^ 2 + y k t 1 ^ 2)
  have hy : ∀ k, ContDiff ℝ ∞ (y k) := fun k => (ψ.smooth_at 1).comp (hc k)
  have hyp : ∀ k, Periodic (y k) 1 := fun k t => congrArg (ψ.toFun 1) (hp k t)
  have hF : ∀ k, ContDiff ℝ ∞ (F k) := fun k => by
    have h : ∀ i, ContDiff ℝ ∞ fun t => y k t i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hy k)
    exact (h 2).prodMk (((h 0).pow 2).add ((h 1).pow 2))
  have hFc : ∀ k, IsCompact (range (F k)) := fun k =>
    (show Periodic (F k) 1 from fun t => by simp only [F, hyp k t]).compact_of_continuous
      one_ne_zero (hF k).continuous
  set U : Set (ℝ × ℝ) :=
    Ioo (-(1 / 2)) (1 / 2) ×ˢ Ioo ((((m : ℝ) - 1) / 2) ^ 2) ((((m : ℝ) + 1) / 2) ^ 2)
  have hUne : U.Nonempty :=
    Nonempty.prod (nonempty_Ioo.2 (by norm_num)) (nonempty_Ioo.2 (by nlinarith))
  obtain ⟨⟨h, ρ⟩, hU, hfree⟩ := (dense_iInter_of_isOpen (fun k => (hFc k).isClosed.isOpen_compl)
    fun k => ((hF k).of_le (by simp)).dense_compl_range_of_finrank_lt_finrank
      (by simp)).exists_mem_open (isOpen_Ioo.prod isOpen_Ioo) hUne
  obtain ⟨⟨hh₁, hh₂⟩, hρ₁, hρ₂⟩ := (hfree : (h, ρ) ∈ U)
  have hrad : 0 ≤ ρ := (sq_nonneg _).trans hρ₁.le
  obtain ⟨d, hd, hdT⟩ := (isCompact_iUnion fun k => (hyp k).compact_of_continuous one_ne_zero
    (hy k).continuous).exists_forall_le' (a := (0 : ℝ))
      (f := fun p : V => |p 2 - h| + |p 0 ^ 2 + p 1 ^ 2 - ρ|) (by fun_prop) fun p hp => by
      refine lt_of_le_of_ne (by positivity) fun h0 => ?_
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).1 h0.symm
      obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hp
      exact mem_iInter.1 hU k ⟨t, Prod.ext (sub_eq_zero.1 (abs_eq_zero.1 h1))
        (sub_eq_zero.1 (abs_eq_zero.1 h2))⟩
  refine ⟨⟨Real.sqrt ρ, h, min (1 / 4) (d / 2),
    Real.sqrt_pos.2 ((sq_nonneg _).trans_lt hρ₁), ?_, ?_,
    abs_le.2 ⟨hh₁.le, hh₂.le⟩, lt_min (by norm_num) (half_pos hd), min_le_left _ _⟩,
    fun x hx k t e => ?_⟩
  · exact (Real.lt_sqrt (by linarith)).2 hρ₁
  · exact (Real.sqrt_lt hrad (by linarith)).2 hρ₂
  obtain ⟨h1, h2⟩ := hx
  set δ := min (1 / 4 : ℝ) (d / 2)
  rw [TwistWindow.chart, windowChart_eq_comp] at e
  set z : V := !₂[Real.sqrt ρ * x 0, Real.sqrt ρ * x 1, h + δ * x 2] with hz
  have hδ₀ : 0 < δ := lt_min (by norm_num) (half_pos hd)
  have hz2 : |z 2 - h| ≤ δ := by
    have h3 : z 2 - h = δ * x 2 := by simp [hz]
    rw [h3, abs_mul, abs_of_pos hδ₀]
    exact mul_le_of_le_one_right hδ₀.le h2
  have hz01 : z 0 ^ 2 + z 1 ^ 2 = ρ := by
    have h0 : z 0 = Real.sqrt ρ * x 0 := by simp [hz]
    have h3 : z 1 = Real.sqrt ρ * x 1 := by simp [hz]
    rw [h0, h3]
    linear_combination (Real.sqrt ρ) ^ 2 * h1 + Real.sq_sqrt hrad
  have hzn : ‖z‖ ≤ (m : ℝ) + 4 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hz01]
    nlinarith [abs_le.1 hz2, min_le_left (1 / 4 : ℝ) (d / 2)]
  have hyz : y k t = z := by
    show ψ.toFun 1 (c k t) = z
    rw [e, hψ z (mem_closedBall_zero_iff.2 hzn)]
  have := hdT _ (mem_iUnion.2 ⟨k, t, hyz⟩)
  rw [hz01, sub_self, abs_zero, add_zero] at this
  linarith [min_le_right (1 / 4 : ℝ) (d / 2)]

end BraidWord

namespace SpatialFramedLink

open StrandSystem BraidGroup BraidWord

/-- A component that is a closed braid can be moved so that inserting a circle framed `ε` round
`m = 1, 3, 5` of its strands gives the braid `ε` full twists on them. -/
theorem exists_isCircleTwistVia_closedLink (L : SpatialFramedLink) (i : Fin L.numComponents)
    {n m : ℕ} (w : BraidWord n) (hK : (L.toLink.componentKnot i).1.IsIsotopic w.closedLink)
    (hm : m = 1 ∨ m = 3 ∨ m = 5) (hmn : m ≤ n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (B A : SpatialFramedLink) (f : Fin L.numComponents ≃ Fin B.numComponents)
      (e : Option (Fin B.numComponents) ≃ Fin A.numComponents) (v : BraidWord n),
      L.IsIsotopicVia B f ∧ A.IsCircleTwistVia B e ε ∧
      |A.linkingMatrix (e none) (e (some (f i)))| = m ∧
      (A.toLink.componentKnot (e (some (f i)))).1.IsIsotopic v.closedLink ∧
      ofWord v = ofWord w *
        inclusion hmn ((List.ofFn fun j : Fin (m - 1) => σ j).prod ^ m) ^ ε := by
  -- the component is carried onto the closed word followed by rest
  obtain ⟨e₀, ψ₀, g₀, h₀⟩ := hK.trans (w.isIsotopic_closedLink_close
    (T := (track w).appendAt (Track.turning m 1 zero_le_two (φ := fun _ => 0) contDiff_const
      (fun _ _ => rfl) fun _ _ q => turned_zero m q) w.length le_rfl)
    (show 1 * (track w).perm = _ from one_mul _)
    (fun p t => by simp [Track.appendAt, Track.turning, turned_zero])
    (L := w.length + 2) le_rfl (by simp [track]) (by positivity))
  let P := w.restClosure m
  let i₀ : Fin (L.toLink.componentKnot i).1.numComponents := (0 : Fin 1)
  let c : P.Component := P.componentEquiv.symm (e₀ i₀)
  let g := g₀ i₀
  have hK₀ : ∀ t, ψ₀.toFun 1 (L.curve i t) = P.sweptCurve c (g.toFun t) := fun t => h₀ i₀ t
  have hcyc : ∀ p q, P.perm.SameCycle p q := fun p q => by
    have : Subsingleton (Fin (L.toLink.componentKnot i).1.numComponents) :=
      inferInstanceAs (Subsingleton (Fin 1))
    exact Quotient.exact ((P.componentEquiv.trans e₀.symm).injective
      (Subsingleton.elim ((P.componentEquiv.trans e₀.symm) ⟦p⟧)
        ((P.componentEquiv.trans e₀.symm) ⟦q⟧)))
  -- a thin cylinder avoided by the other components
  obtain ⟨W, hW⟩ := w.exists_twistWindow (m := m) (by omega)
    (fun (k : {k : Fin L.numComponents // k ≠ i}) t => ψ₀.toFun 1 (L.curve k t))
    (fun k => (ψ₀.smooth_at 1).comp (L.smooth k))
    fun k t => congrArg (ψ₀.toFun 1) (L.periodic k t)
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_eqOn_id (W.isPositiveEmbedding_chart w)
    (isCompact_closedBall (0 : V) 3)
  have hid : ∀ x : V, x 0 ^ 2 + x 1 ^ 2 ≤ 4 → |x 2| ≤ 2 → ψ.toFun 1 (W.chart w x) = x := by
    refine fun x h1 h2 => hψ x (mem_closedBall_zero_iff.2 ?_)
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [abs_le.1 h2]
  set B := L.move (ψ₀.trans ψ)
  have hBi : ∀ t, B.curve i t = ψ.toFun 1 (P.sweptCurve c (g.toFun t)) := fun t =>
    congrArg (ψ.toFun 1) (hK₀ t)
  have hw : ∀ k t, B.curve k t ∉ twistWall := by
    intro k t hx
    have hxid := hid _ (by linarith [hx.1]) (hx.2.trans one_le_two)
    by_cases hk : k = i
    · subst hk
      rw [hBi] at hx hxid
      have e := ψ.injective_at 1 hxid
      refine W.sq_add_sq_ne_one w 0 (hx.2.trans one_le_two) (p := c.out)
        (θ := (P.turnCount c : ℝ) * g.toFun t) ?_ hx.1
      rw [e]
      show sweep _ _ = sweep _ _
      congr 1
      simp only [TwistWindow.closure, P, restClosure]
      congr 1
      congr 1
      funext s
      simp [TwistWindow.angle]
    · exact hW _ hx ⟨k, hk⟩ t (ψ.injective_at 1 hxid).symm
  obtain ⟨A, -, e, hcirc, hframe, hsome⟩ := B.exists_circle_added hε hw
  have hfr := framingNumber_eq_of_circleField hε hcirc hframe
  have hAB : A.IsCircleTwistVia B e ε :=
    ⟨(congrArg range (funext hcirc)).trans SurgeryExamples.range_horizontalCircle, hfr,
      fun k t => ⟨by rw [(hsome k t).1, fullTwist_mem_twistWall_iff]; exact hw k t,
        by rw [(hsome k t).1, fullTwist_fullTwist, neg_add_cancel, fullTwist_zero],
        by rw [(hsome k t).1, (hsome k t).2, fderiv_fullTwist_neg_apply ε (hw k t)]⟩⟩
  -- the twisted component
  set Q := W.closure w ε
  have htwist : ∀ t, A.curve (e (some i)) t = ψ.toFun 1 (Q.sweptCurve c (g.toFun t)) := fun t => by
    rw [(hsome i t).1, hBi]
    exact W.fullTwist_straightened w (ψ.injective_at 1) hid ε _ _
  obtain ⟨v, hv, hviso⟩ := w.exists_isIsotopic_close_turning hm hmn (decide (ε = 1)) (E := 2)
    (F := Track.turning m 1 zero_le_two (W.contDiff_angle ε)
      (fun _ ht => W.angle_eq_zero ε (ht.trans (by norm_num)))
      fun _ ht q => W.turned_angle_of_two_le ε ht q)
    (a := w.length) (M := w.length + 2) le_rfl le_rfl rfl le_rfl (by positivity)
    (g := fun t => Real.smoothTransition
      ((8 * (t - 1) - W.height + W.thickness) / (2 * W.thickness)))
    (by fun_prop)
    (fun t ht => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith [W.thickness_le, (abs_le.1 W.abs_height_le).1]) (by linarith [W.thickness_pos])))
    (fun t ht => Real.smoothTransition.one_of_one_le ((one_le_div
      (by linarith [W.thickness_pos])).2
        (by linarith [W.thickness_le, (abs_le.1 W.abs_height_le).2])))
    (fun p t => by
      show turned m _ p = turned m _ p
      rcases hε with rfl | rfl <;> simp [TwistWindow.angle, mul_comm, mul_left_comm])
  refine ⟨B, A, Equiv.refl _, e, v, ⟨ψ₀.trans ψ, fun _ => .id, fun _ _ => rfl,
    fun k => (B.isFraming k).homotopic_refl⟩, hAB, ?_, ?_, ?_⟩
  · -- the linking number
    show |A.linkingMatrix (e none) (e (some i))| = _
    have hne : e none ≠ e (some i) := e.injective.ne (by simp)
    rw [show A.linkingMatrix (e none) (e (some i)) = A.toLink.linkingNumber hne from dif_neg hne,
      Link.linkingNumber, ← loopLinking_eq_linkingNumber, funext hcirc, funext htwist]
    set C := Q.sweptCurve c
    set O := fun s => W.chart w (HopfPair.horizontalCircle s)
    have hO : Continuous O :=
      ((W.isPositiveEmbedding_chart w).2.1.continuous).comp
        HopfPair.contDiff_horizontalCircle.continuous
    have hC : Continuous C := (Q.contDiff_sweptCurve c).continuous
    have hne' : ∀ s t, O s ≠ C t := fun s t he => by
      have h2 : |HopfPair.horizontalCircle s 2| ≤ 2 := by simp [HopfPair.horizontalCircle]
      exact W.sq_add_sq_ne_one w ε h2 he.symm (by simp [HopfPair.horizontalCircle])
    have hpO : Periodic O 1 := HopfPair.periodic_horizontalCircle.comp _
    have hgp : ∀ u, Periodic (fun t => C ((1 - u) * g.toFun t + u * t)) 1 := fun u t => by
      simp only [g.map_add_one]
      rw [show (1 - u) * (g.toFun t + 1) + u * (t + 1) = (1 - u) * g.toFun t + u * t + 1 by ring]
      exact Q.sweptCurve_periodic c _
    have h1 := loopLinking_eq_of_homotopy (Γ := fun u s => ψ.toFun u (O s))
      (Δ := fun u t => ψ.toFun u (C (g.toFun t)))
      (ψ.smooth.continuous.comp (continuous_fst.prodMk (hO.comp continuous_snd)))
      (ψ.smooth.continuous.comp
        (continuous_fst.prodMk ((hC.comp g.smooth.continuous).comp continuous_snd)))
      (fun u => hpO.comp _)
      (fun u t => by simpa using congrArg (ψ.toFun u) (hgp 0 t))
      fun u _ s t he => hne' _ _ (ψ.injective_at u he)
    have h2 := loopLinking_eq_of_homotopy (Γ := fun _ => O)
      (Δ := fun u t => C ((1 - u) * g.toFun t + u * t)) (hO.comp continuous_snd)
      (hC.comp (((continuous_const.sub continuous_fst).mul
        (g.smooth.continuous.comp continuous_snd)).add (continuous_fst.mul continuous_snd)))
      (fun _ => hpO) hgp fun u _ s t => hne' _ _
    have h3 : (fun s => ψ.toFun 1 (O s)) = HopfPair.horizontalCircle := funext fun s =>
      hid _ (by simp [HopfPair.horizontalCircle]) (by simp [HopfPair.horizontalCircle])
    simp only [h3, ψ.map_zero] at h1
    simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at h2
    rw [← h1, h2, W.loopLinking_chart_circle w ε c hmn hcyc, Nat.abs_cast]
  · -- the braid of the twisted component
    refine Link.IsIsotopic.trans ?_ hviso.symm
    exact ⟨e₀, ψ.symm, g₀, fun j t => by
      obtain rfl : j = i₀ := Subsingleton.elim (α := Fin 1) _ _
      show ψ.invFun 1 (A.curve (e (some i)) t) = Q.sweptCurve c (g.toFun t)
      rw [htwist, ψ.left_inv]⟩
  · rw [hv]
    rcases hε with rfl | rfl <;> simp

end SpatialFramedLink

end Canon
