import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerDarts
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.PolygonCriterion

/-!
# The map of a fingered system

Where a finger runs from the edge of a dart `t` to the edge of a dart `a` of one unmarked
polygon, the map of the fingered system is that of `SquareMap.finger`: the old darts keep their
marking, the strips and the tip are unmarked, and the two edges are cut in three.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.FingerChart.FingerFrame.nonempty_iso`;
* `Canon.Floer.Heegaard.CurveSystem.FingerChart.FingerFrame.hasPolygonRegions`.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.FingerChart

open Nice
open Examples (E2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {c : H.FingerChart o}

/-! ### Base points and the tip -/

/-- A region of the fingered system which meets the tip lies in it. -/
theorem IsFingered.regionSet_subset_tip (hf : c.IsFingered H') (ho : IsOpen H.complement)
    (ho' : IsOpen H'.complement) {z : S} {R' : H'.Region} (hz : z ∈ H'.regionSet R')
    (hzt : z ∈ c.tip) : H'.regionSet R' ⊆ c.tip := by
  obtain ⟨E, -, hEt, -, -⟩ := hf.exists_regionsHomeomorph ho ho'
  have htip : IsOpen c.tip := c.isOpenEmbedding_symm.isOpenMap _
    ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 1)
        (continuous_fingerProfile.comp (PiLp.continuous_apply 2 _ 0))))
  rw [regionSet_eq_connectedComponentIn hz]
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union htip
    (hEt ▸ E.open_target) disjoint_sdiff_right (fun y hy => ?_)
    ⟨z, mem_connectedComponentIn (regionSet_subset_complement R' hz), hzt⟩
  exact (em (y ∈ c.tip)).imp id fun h => ⟨connectedComponentIn_subset _ _ hy, h⟩

/-- The other end of an edge is on the edge. -/
theorem _root_.Canon.Floer.Heegaard.CurveSystem.CurveFrame.OnEdge.edgeStep {F : H.CurveFrame o}
    {b : Bool} {i : Fin m} {u : ℝ} {v : Bool} {d : H.Dart} (h : F.OnEdge b i u v d) :
    F.OnEdge b i u v (F.edgeStep b d) := by
  obtain ⟨hu, t, σ, hlt, hfree, hd⟩ := id h
  obtain ⟨x, hx, hxlt, hxfree⟩ := F.exists_next ⟨t, hd.mem_times⟩ u σ
  obtain ⟨s, hs⟩ := F.exists_sign b i hx
  have hon : F.OnEdge b i u v (⟨_, hx⟩, quad b (s == !σ) (s == v)) := by
    refine ⟨hu, x, !σ, ?_, fun y h1 h2 => ?_, hs (!σ) v⟩
    · rw [CurveFrame.sgn_not]; linarith
    · rw [CurveFrame.sgn_not] at h1 h2
      exact hxfree y (by linarith) (by linarith)
  rcases h.eq_or_eq_edgeStep hon with he | he
  · exact absurd (hd.rep_eq (he ▸ hs (!σ) v)).2.1 (by cases σ <;> simp)
  · exact he ▸ hon

variable {F : H.CurveFrame o} {i j : Fin m} {u₁ u₂ : ℝ} {v v' : Bool}
  (FF : c.FingerFrame F H' i j u₁ u₂ v v')

/-- An old dart sees the base points which it saw, if the strip has none. -/
theorem FingerFrame.base_mem_regionSet_iff (hf : c.IsFingered H')
    (hw : ∀ l, H.base l ∈ H.complement) (hR : ∀ l, H.base l ∉ H.regionSet c.stripRegion)
    (d : H.Dart) (l : Fin k) :
    H'.base l ∈ H'.regionSet (dartRegion FF.frame.isTransverse (FF.old d)) ↔
      H.base l ∈ H.regionSet (dartRegion F.isTransverse d) := by
  set R := dartRegion F.isTransverse d
  set R' := dartRegion FF.frame.isTransverse (FF.old d)
  have ho : IsOpen H.complement := F.isOpen_complement
  have ho' : IsOpen H'.complement := FF.frame.isOpen_complement
  obtain ⟨E, hEs, hEt, hEid, -⟩ := hf.exists_regionsHomeomorph ho ho'
  rw [show H'.base = H.base from hf.base_eq]
  set b := H.base l
  have hbW : b ∉ c.chart.source := c.base_notMem l
  have hbs : b ∈ E.source := by
    rw [hEs]
    exact ⟨hw l, fun h => hbW (c.cut_subset_source h)⟩
  have hb : E b = b := (hEid b hbW).self_of_nhds hbs
  have hp : (d.1 : S) ∉ c.chart.source := fun h => by
    linarith [(c.alpha_iff _ h).1 d.1.2.1, (c.beta_iff _ h).1 d.1.2.2]
  have hcut : ∀ᶠ y in 𝓝 (d.1 : S), y ∉ c.cut := by
    set K : Set E2 := {w | w 0 = 0 ∧ w 1 ∈ Icc (0 : ℝ) 1}
    have hK : IsCompact K := by
      refine isCompact_of_isClosed_isBounded
        ((isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).inter
          (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1)))
        ((isBounded_closedBall (x := (0 : E2)) (r := 4)).subset fun w hw => ?_)
      obtain ⟨h0, h1, h2⟩ := hw
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_le_left (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs, h0, abs_zero]
      rw [abs_of_nonneg h1]
      nlinarith
    filter_upwards [((hK.image c.continuous_symm).isClosed.isOpen_compl.mem_nhds fun h => hp (by
      obtain ⟨w, -, he⟩ := h
      exact he ▸ c.symm_mem_source w))] with y hy hyc
    obtain ⟨w, hw, rfl⟩ := hyc
    exact hy ⟨w, ⟨hw.1, Ioo_subset_Icc_self hw.2⟩, rfl⟩
  obtain ⟨z, ⟨hzR, hzR'⟩, hzid, hzc⟩ :=
    ((FF.frequently_region d).and_eventually ((hEid _ hp).and hcut)).exists
  have hzs : z ∈ E.source := hEs ▸ ⟨regionSet_subset_complement R hzR, hzc⟩
  have hzE : E z = z := hzid hzs
  constructor
  · intro hb'
    by_cases ht : ∃ y ∈ H'.regionSet R', y ∈ c.tip
    · obtain ⟨y, hy, hyt⟩ := ht
      exact absurd (c.tip_subset_source (hf.regionSet_subset_tip ho ho' hy hyt hb')) hbW
    push Not at ht
    have hsub : H'.regionSet R' ⊆ E.target :=
      hEt.symm ▸ fun y hy => ⟨regionSet_subset_complement R' hy, ht y hy⟩
    have hcon : IsPreconnected (E.symm '' H'.regionSet R') := by
      refine IsPreconnected.image ?_ _ (E.symm.continuousOn.mono hsub)
      rw [regionSet_eq_connectedComponentIn hzR']
      exact isPreconnected_connectedComponentIn
    refine subset_regionSet_of_isPreconnected hcon ?_ ⟨z, hzR', ?_⟩ hzR ⟨b, hb', ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      have := E.map_target (hsub hy)
      rw [hEs] at this
      exact this.1
    · conv_lhs => rw [← hzE]
      exact E.left_inv hzs
    · conv_lhs => rw [← hb]
      exact E.left_inv hbs
  · intro hbR
    have hne : R ≠ c.stripRegion := fun h => hR l (h ▸ hbR)
    have hsub : H.regionSet R ⊆ E.source := fun y hy => hEs.symm ▸
      ⟨regionSet_subset_complement R hy,
        fun hyc => hne (eq_of_mem_regionSet hy (c.cut_subset_stripRegion hyc))⟩
    have hcon : IsPreconnected (E '' H.regionSet R) := by
      refine IsPreconnected.image ?_ _ (E.continuousOn.mono hsub)
      rw [regionSet_eq_connectedComponentIn hzR]
      exact isPreconnected_connectedComponentIn
    refine subset_regionSet_of_isPreconnected hcon ?_ ⟨z, hzR, hzE⟩ hzR' ⟨b, hbR, hb⟩
    rintro _ ⟨y, hy, rfl⟩
    have := E.map_source (hsub hy)
    rw [hEt] at this
    exact this.1

namespace FingerFrame

/-- The tip has no base point. -/
theorem base_notMem_regionSet_tip (hf : c.IsFingered H') (r : Bool) (l : Fin k) :
    H'.base l ∉ H'.regionSet (dartRegion FF.frame.isTransverse (FF.new (r, true, true))) := by
  obtain ⟨z, hzt, hz⟩ := FF.exists_mem_tip r
  intro hl
  rw [show H'.base = H.base from hf.base_eq] at hl
  exact c.base_notMem l (c.tip_subset_source
    (hf.regionSet_subset_tip F.isOpen_complement FF.frame.isOpen_complement hz hzt hl))

/-! ### The involutions on the new darts -/

omit [T2Space S] in
theorem flipDart_true_new (r f l : Bool) :
    H'.flipDart true (FF.new (r, f, l)) = FF.new (r, !f, l) := by
  refine (FF.dartAt_alpha r f l).flip_side.eq ?_
  rw [show (!(f == !v')) = ((!f) == !v') by cases f <;> cases v' <;> rfl]
  exact FF.dartAt_alpha r (!f) l

omit [T2Space S] in
theorem flipDart_false_new (r f l : Bool) :
    H'.flipDart false (FF.new (r, f, l)) = FF.new (r, f, !l) := by
  refine (FF.dartAt_beta r f l).flip_side.eq ?_
  rw [show (!(l == !v)) = ((!l) == !v) by cases l <;> cases v <;> rfl]
  exact FF.dartAt_beta r f (!l)

theorem edgeStep_true_new (r f : Bool) :
    FF.frame.edgeStep true (FF.new (r, f, true)) = FF.new (!r, f, true) := by
  refine FF.insertion_alpha.edgeStep_inner (r := r) ?_ (FF.dartAt_alpha r f true) ?_
  · have := FF.ordered_alpha
    cases r <;> cases v' <;> simp at this ⊢ <;> linarith
  · rw [show (!((r == true) == v')) = (((!r) == true) == v') by cases r <;> cases v' <;> rfl]
    exact FF.dartAt_alpha (!r) f true

theorem edgeStep_false_new (r l : Bool) :
    FF.frame.edgeStep false (FF.new (r, true, l)) = FF.new (!r, true, l) := by
  refine FF.insertion_beta.edgeStep_inner (r := r) ?_ (FF.dartAt_beta r true l) ?_
  · have := FF.ordered_beta
    cases r <;> cases v <;> simp at this ⊢ <;> linarith
  · rw [show (!((r == true) == !v)) = (((!r) == true) == !v) by cases r <;> cases v <;> rfl]
    exact FF.dartAt_beta (!r) true l

/-- An old end of the cut alpha edge goes to the nearer crossing. -/
theorem edgeStep_true_old {d : H.Dart} {f : Bool} (h : F.OnEdge true j u₂ (f == !v') d) :
    FF.frame.edgeStep true (FF.old d) =
      FF.new (xor f (decide (d.2.val % 2 = 0)), f, false) := by
  obtain ⟨-, t, σ, hlt, hfree, hd⟩ := h
  have hr : xor f (decide (d.2.val % 2 = 0)) = (σ == v') := by
    rw [hd.parity]
    cases f <;> cases σ <;> cases v' <;> rfl
  rw [hr]
  refine FF.insertion_alpha.edgeStep_outer hlt hfree hd (r := σ == v') ?_ ?_
  · have := FF.ordered_alpha
    cases σ <;> cases v' <;> simp at this ⊢ <;> linarith
  · rw [show (!σ) = (((σ == v') == false) == v') by cases σ <;> cases v' <;> rfl]
    exact FF.dartAt_alpha (σ == v') f false

/-- An old end of the cut beta edge goes to the nearer crossing. -/
theorem edgeStep_false_old {d : H.Dart} {l : Bool} (h : F.OnEdge false i u₁ (l == !v) d) :
    FF.frame.edgeStep false (FF.old d) =
      FF.new (xor l (decide (d.2.val % 2 = 0)), false, l) := by
  obtain ⟨-, t, σ, hlt, hfree, hd⟩ := h
  have hr : xor l (decide (d.2.val % 2 = 0)) = !(σ == v) := by
    rw [hd.parity]
    cases l <;> cases σ <;> cases v <;> rfl
  rw [hr]
  refine FF.insertion_beta.edgeStep_outer hlt hfree hd (r := !(σ == v)) ?_ ?_
  · have := FF.ordered_beta
    cases σ <;> cases v <;> simp at this ⊢ <;> linarith
  · rw [show (!σ) = (((!(σ == v)) == false) == !v) by cases σ <;> cases v <;> rfl]
    exact FF.dartAt_beta (!(σ == v)) false l

/-! ### The isomorphism -/

/-- The darts of the finger of the map as darts of the fingered system; the ends of the pushed
edge are told apart by the parity `ε` of the dart pushed. -/
def dartMap (ε : Bool) : H.Dart ⊕ Fin 1 × Bool × Bool × Bool → H'.Dart
  | .inl d => FF.old d
  | .inr (_, e, f, l) => FF.new (ε == !e, f, l)

omit [T2Space S] in
theorem bijective_dartMap (ε : Bool) : Bijective (FF.dartMap ε) := by
  let g : Fin 1 × Bool × Bool × Bool ≃ Bool × Bool × Bool :=
    { toFun := fun p => (ε == !p.2.1, p.2.2.1, p.2.2.2)
      invFun := fun p => (0, ε == !p.1, p.2.1, p.2.2)
      left_inv := fun ⟨q, e, f, l⟩ => by
        refine Prod.ext (Fin.ext (by omega)) ?_
        cases ε <;> cases e <;> rfl
      right_inv := fun ⟨r, f, l⟩ => by cases ε <;> cases r <;> rfl }
  have : FF.dartMap ε = Sum.elim FF.old FF.new ∘ (Equiv.refl _).sumCongr g := by
    funext x
    rcases x with x | ⟨q, e, f, l⟩ <;> rfl
  rw [this]
  exact FF.bijective.comp (Equiv.bijective _)

variable {t a : H.Dart}

omit [T2Space S] in
theorem parity_alphaEnd {M : SquareMap} {t a : M.Dart} (h : M.CanFinger t a) (e f : Bool) :
    M.parity (SquareMap.alphaEnd (fun _ : Fin 1 => a) (0, e, f)) =
      xor (xor (!M.parity t) e) f := by
  cases e <;> cases f <;> simp [SquareMap.alphaEnd, h.parity_eq]

omit [T2Space S] in
theorem parity_betaEnd {M : SquareMap} (t : M.Dart) (e l : Bool) :
    M.parity (SquareMap.betaEnd t (e, l)) = xor (xor (!M.parity t) e) l := by
  cases e <;> cases l <;> simp [SquareMap.betaEnd]

/-- The map of the fingered system is the finger of the map. -/
theorem nonempty_iso (hf : c.IsFingered H') (hw : ∀ l, H.base l ∈ H.complement)
    (h : F.toSquareMap.CanFinger t a) (ht : F.OnEdge false i u₁ v t)
    (ha : F.OnEdge true j u₂ v' a) (hR : ∀ l, H.base l ∉ H.regionSet c.stripRegion) :
    Nonempty ((F.toSquareMap.finger t a h).Iso FF.frame.toSquareMap) := by
  set M := F.toSquareMap with hM
  set N := FF.frame.toSquareMap with hN
  set ε := M.parity t with hε
  set αe : Bool → Bool → H.Dart := fun e f =>
    SquareMap.alphaEnd (M := M) (fun _ : Fin 1 => a) (0, e, f) with hαe
  set βe : Bool → Bool → H.Dart := fun e l => SquareMap.betaEnd (M := M) t (e, l) with hβe
  have hpar : ∀ d : H.Dart, decide (d.2.val % 2 = 0) = !M.parity d := fun d => by
    show _ = !decide (d.2.val % 2 = 1)
    rcases Nat.mod_two_eq_zero_or_one d.2.val with hd | hd <;> simp [hd]
  -- the four darts at either edge
  have hA : ∀ e f, F.OnEdge true j u₂ (f == !v') (αe e f) := by
    intro e f
    have e1 : (false == !v') = v' := by cases v' <;> rfl
    have e2 : (true == !v') = !v' := by cases v' <;> rfl
    cases e <;> cases f
    exacts [e1.symm ▸ ha, e2.symm ▸ ha.flip_side, e1.symm ▸ ha.edgeStep,
      e2.symm ▸ ha.edgeStep.flip_side]
  have hB : ∀ e l, F.OnEdge false i u₁ (l == !v) (βe e l) := by
    intro e l
    have e1 : (false == !v) = v := by cases v <;> rfl
    have e2 : (true == !v) = !v := by cases v <;> rfl
    cases e <;> cases l
    exacts [e1.symm ▸ ht.edgeStep, e2.symm ▸ ht.edgeStep.flip_side, e1.symm ▸ ht,
      e2.symm ▸ ht.flip_side]
  have hA' : ∀ e f, FF.frame.edgeStep true (FF.old (αe e f)) = FF.new (ε == !e, f, false) := by
    intro e f
    rw [FF.edgeStep_true_old (hA e f), hpar, show M.parity (αe e f) = _ from
      parity_alphaEnd (M := M) h e f]
    congr 1
    simp only [hε]
    cases e <;> cases f <;> cases M.parity t <;> rfl
  have hB' : ∀ e l, FF.frame.edgeStep false (FF.old (βe e l)) = FF.new (ε == !e, false, l) := by
    intro e l
    rw [FF.edgeStep_false_old (hB e l), hpar, show M.parity (βe e l) = _ from
      parity_betaEnd (M := M) t e l]
    congr 1
    simp only [hε]
    cases e <;> cases l <;> cases M.parity t <;> rfl
  have hnotA : ∀ d : H.Dart, (∀ e f, αe e f ≠ d) → ∀ w, ¬F.OnEdge true j u₂ w d := by
    intro d hd w hon
    obtain ⟨f, rfl⟩ : ∃ f : Bool, (f == !v') = w :=
      ⟨w == !v', by cases w <;> cases v' <;> rfl⟩
    rcases (hA false f).eq_or_eq_edgeStep hon with hd' | hd'
    · exact hd false f hd'.symm
    · refine hd true f (Eq.trans ?_ hd'.symm)
      cases f
      exacts [rfl, (CurveFrame.edgeStep_flipDart true a).symm]
  have hnotB : ∀ d : H.Dart, (∀ e l, βe e l ≠ d) → ∀ w, ¬F.OnEdge false i u₁ w d := by
    intro d hd w hon
    obtain ⟨l, rfl⟩ : ∃ l : Bool, (l == !v) = w :=
      ⟨w == !v, by cases w <;> cases v <;> rfl⟩
    rcases (hB true l).eq_or_eq_edgeStep hon with hd' | hd'
    · exact hd true l hd'.symm
    · refine hd false l (Eq.trans ?_ hd'.symm)
      cases l
      exacts [rfl, (CurveFrame.edgeStep_flipDart false t).symm]
  have hflip : ∀ e, (ε == !(!e)) = (!(ε == !e)) := fun e => by cases ε <;> cases e <;> rfl
  refine ⟨⟨Equiv.ofBijective _ (FF.bijective_dartMap ε), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    show FF.dartMap ε (SquareMap.pushSA (M := M) t (fun _ : Fin 1 => a) x) =
      FF.frame.edgeStep true (FF.dartMap ε x)
    rcases x with x | ⟨q, e, f, _ | _⟩
    · by_cases hx : ∃ p, SquareMap.alphaEnd (M := M) (fun _ : Fin 1 => a) p = x
      · obtain ⟨⟨q, e, f⟩, rfl⟩ := hx
        obtain rfl : q = 0 := Fin.ext (by omega)
        simp only [SquareMap.pushSA, h.canPush.alphaEnd_injective.extend_apply]
        exact (hA' e f).symm
      · simp only [SquareMap.pushSA, extend_apply' _ _ _ hx]
        exact (FF.insertion_alpha.edgeStep_of_not_onEdge
          (hnotA x fun e f he => hx ⟨_, he⟩)).symm
    · obtain rfl : q = 0 := Fin.ext (by omega)
      show FF.old (αe e f) = FF.frame.edgeStep true (FF.new (ε == !e, f, false))
      rw [← hA' e f, FF.frame.involutive_edgeStep true]
    · show FF.new (ε == !(!e), f, true) = FF.frame.edgeStep true (FF.new (ε == !e, f, true))
      rw [FF.edgeStep_true_new, hflip e]
  · intro x
    show FF.dartMap ε (SquareMap.pushSB (M := M) t (fun _ : Fin 1 => a) x) =
      FF.frame.edgeStep false (FF.dartMap ε x)
    rcases x with x | ⟨q, e, _ | _, l⟩
    · by_cases hx : ∃ p, SquareMap.betaEnd (M := M) t p = x
      · obtain ⟨⟨e, l⟩, rfl⟩ := hx
        simp only [SquareMap.pushSB, (SquareMap.betaEnd_injective (M := M) t).extend_apply]
        exact (hB' e l).symm
      · simp only [SquareMap.pushSB, extend_apply' _ _ _ hx]
        exact (FF.insertion_beta.edgeStep_of_not_onEdge
          (hnotB x fun e f he => hx ⟨_, he⟩)).symm
    · obtain rfl : q = 0 := Fin.ext (by omega)
      show FF.old (βe e l) = FF.frame.edgeStep false (FF.new (ε == !e, false, l))
      rw [← hB' e l, FF.frame.involutive_edgeStep false]
    · obtain rfl : q = 0 := Fin.ext (by omega)
      show FF.new (ε == !(!e), true, l) = FF.frame.edgeStep false (FF.new (ε == !e, true, l))
      rw [FF.edgeStep_false_new, hflip e]
  · rintro (x | ⟨q, e, f, l⟩)
    exacts [FF.old_flipDart true x, (FF.flipDart_true_new _ f l).symm]
  · rintro (x | ⟨q, e, f, l⟩)
    exacts [FF.old_flipDart false x, (FF.flipDart_false_new _ f l).symm]
  · have hmk : ∀ d, N.marked (FF.old d) ↔ M.marked d := fun d =>
      exists_congr (FF.base_mem_regionSet_iff hf hw hR d)
    intro x
    show N.marked (FF.dartMap ε x) ↔ SquareMap.pushMarked (M := M) t (fun _ : Fin 1 => a) x
    rcases x with x | ⟨q, e, _ | _, _ | _⟩
    · exact hmk x
    all_goals obtain rfl : q = 0 := Fin.ext (by omega)
    · refine (Iff.of_eq (congrArg N.marked (hA' e false).symm)).trans
        ((N.marked_sA _).trans ((hmk _).trans (iff_of_false ?_ id)))
      cases e
      exacts [h.canPush.not_marked_near 0,
        fun hm => h.canPush.not_marked_near 0 ((M.marked_sA a).1 hm)]
    · refine (Iff.of_eq (congrArg N.marked (hB' e true).symm)).trans
        ((N.marked_sB _).trans ((hmk _).trans (Iff.trans ?_ (and_iff_right rfl).symm)))
      cases e
      exacts [(iff_of_eq (congrArg M.marked (M.sB_fB t).symm)).trans (M.marked_sB _), Iff.rfl]
    · refine (Iff.of_eq (congrArg N.marked (hA' e true).symm)).trans
        ((N.marked_sA _).trans ((hmk _).trans ?_))
      cases e
      exacts [Iff.rfl, (iff_of_eq (congrArg M.marked (M.sA_fA a).symm)).trans (M.marked_sA _)]
    · exact iff_of_false (fun ⟨l, hl⟩ => FF.base_notMem_regionSet_tip hf _ l hl) id

include FF in
/-- With discs and crossed circles the fingered system has polygons. -/
theorem hasPolygonRegions [CompactSpace S] (hf : c.IsFingered H') (hpoly : H.HasPolygonRegions o)
    (hne : ∀ a i, (F.times a i).Nonempty) : H'.HasPolygonRegions o :=
  CurveSystem.CurveFrame.hasPolygonRegions_of_isDisc FF.frame
    (hf.nonempty_homeomorph_ball_regionSet F.isOpen_complement FF.frame.isOpen_complement
      hpoly.isDisc)
    fun b l => (hne b l).mono fun x hx => by
      cases b
      exacts [(FF.insertion_beta.mem_times_iff l x).2 (Or.inl hx),
        (FF.insertion_alpha.mem_times_iff l x).2 (Or.inl hx)]

end FingerFrame

end Canon.Floer.Heegaard.CurveSystem.FingerChart

end
