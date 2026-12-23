/-
The singular set of a bifold with an orthogonal almost complex structure is a smooth surface.
-/
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.InstantonFloer.Webs.Cobordism.Conical
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Square
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Stabiliser
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Roots

/-!
# Singular surfaces of almost complex bifolds

A 4-dimensional bifold may have seams and tetrahedral points, where the local groups have order four
and eight.  An almost complex structure commutes with the local groups, so their common eigenspaces
are complex, and this leaves groups of order two only.  Where two axes vanish and the bifold is in
normal coordinates, the singular set is a smooth surface.

## Main results

* `Supplements.Excision.card_axes_le_two`: with a complex structure at most two axes vanish.
* `Supplements.Excision.isClosed_singularSet`: the singular set of a bifold is closed.
* `Supplements.Excision.eventually_mem_iff`: where two axes vanish and the bifold is in normal
  coordinates, its singular set is a submanifold of codimension two.
* `Supplements.Excision.exists_sliceChart`: the singular set of an almost complex bifold in normal
  coordinates is a smooth surface, given by `x₂ = x₃ = 0` in charts of the manifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function InstantonWeb FarTopology.Excision FurtherProofs.ConicalBifolds

noncomputable section

namespace Supplements.Excision

section Axes

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A}

/-- **No seams.** In a bifold with an orthogonal almost complex structure at most two of the axes of
a chart vanish at a point, so that the local group has at most two elements. -/
theorem card_axes_le_two (J : ComplexField g) {i : A.Index} {x : Coord 4} (hx : x ∈ A.domain i) :
    {k ∈ A.axes i | x k = 0}.card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h
  simp only [Finset.mem_filter] at ha hb hc
  -- the entries that a sign change of two of the axes kills
  have key {k l m : Fin 4} (hk : k ∈ A.axes i ∧ x k = 0) (hl : l ∈ A.axes i ∧ x l = 0)
      (hkl : k ≠ l) (hmk : m ≠ k) (hml : m ≠ l) : J.toFun i x k m = 0 := by
    set s : Fin 4 → ℤˣ := Pi.mulSingle k (-1) * Pi.mulSingle l (-1) with hs
    have h1 : s ∈ signGroup (A.axes i) := by
      refine ⟨fun j hj => ?_, by simp [hs, Finset.prod_mul_distrib]⟩
      have hjk : j ≠ k := fun e => hj (e ▸ hk.1)
      have hjl : j ≠ l := fun e => hj (e ▸ hl.1)
      simp [hs, hjk, hjl]
    have h2 : signAct s x = x := by
      ext j
      by_cases hjk : j = k
      · simp [signAct, hjk, hk.2]
      · by_cases hjl : j = l
        · simp [signAct, hjl, hl.2]
        · simp [signAct, hs, hjk, hjl]
    have h3 := J.comm_lift i i _ _ (GaugeAnalysis.isLift_signAct i h1) x hx
    rw [h2, GaugeAnalysis.jacobian_signAct] at h3
    have h4 := congrFun (congrFun h3 k) m
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h4
    have h5 : s k = -1 := by simp [hs, hkl]
    have h6 : s m = 1 := by simp [hs, hmk, hml]
    rw [h5, h6] at h4
    push_cast at h4
    linarith
  have h1 (m : Fin 4) (hm : m ≠ a) : J.toFun i x a m = 0 := by
    by_cases hmb : m = b
    · exact key ha hc hac hm (hmb ▸ hbc)
    · exact key ha hb hab hm hmb
  have h2 := congrFun (congrFun (J.square i x hx) a) a
  rw [Matrix.mul_apply, Finset.sum_eq_single a (fun m _ hm => by rw [h1 m hm, zero_mul])
    fun h => absurd (Finset.mem_univ a) h, Matrix.neg_apply, Matrix.one_apply_eq] at h2
  nlinarith [mul_self_nonneg (J.toFun i x a a)]

end Axes

section Square

variable {n : ℕ} {J : Finset (Fin n)} {q : Coord n → Coord n}

/-- The second derivative at zero of a smooth curve which is on one side `a + t² c`. -/
private theorem iteratedDeriv_two_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E} (hh : ContDiff ℝ 2 h) {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (h0 : 0 ∈ s) {a c : E}
    (he : ∀ t ∈ s, h t = a + t ^ 2 • c) : iteratedDeriv 2 h 0 = (2 : ℝ) • c := by
  have h1 : ContDiff ℝ 2 fun t : ℝ => a + t ^ 2 • c := by fun_prop
  rw [← iteratedDerivWithin_eq_iteratedDeriv hs hh.contDiffAt h0, iteratedDerivWithin_congr he h0,
    iteratedDerivWithin_eq_iteratedDeriv hs h1.contDiffAt h0, iteratedDeriv_succ, iteratedDeriv_one]
  have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => a + t ^ 2 • c) ((2 * t) • c) t := by
    simpa using ((hasDerivAt_pow 2 t).smul_const c).const_add a
  rw [funext fun t => (h2 t).deriv]
  exact (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const c).deriv.trans (by simp)

/-- A smooth square across some axes takes equal values at opposite points. -/
theorem square_stretch_neg_one (hq : IsSquareAcross J q) (hs : ContDiff ℝ ∞ q) (v : Coord n) :
    q (stretch J (-1) v) = q v := by
  set a := along J v with ha
  have h1 (w : Coord n) (hw : along J w = a) (t : ℝ) (ht : 0 ≤ t) :
      q (a + t • (w - a)) = a + t ^ 2 • (q w - a) := by
    rw [← hw, ← stretch_eq, hq.2.1 t ht, stretch_eq, along_square hq]
  have h2 : stretch J (-1) v = a + (-1 : ℝ) • (v - a) := stretch_eq _ _ _
  have h3 : along J (stretch J (-1) v) = a := by
    rw [h2, map_add, map_smul, map_sub, ha, along_along, sub_self, smul_zero, add_zero]
  -- along the line through the two points the square has one second derivative
  have h4 : ContDiff ℝ 2 fun t : ℝ => q (a + t • (v - a)) :=
    (hs.of_le (by norm_cast)).comp (by fun_prop)
  have h5 := iteratedDeriv_two_eq h4 (uniqueDiffOn_Ici 0) self_mem_Ici fun t ht => h1 v rfl t ht
  have h6 := iteratedDeriv_two_eq h4 (uniqueDiffOn_Iic 0) self_mem_Iic
    (a := a) (c := q (stretch J (-1) v) - a) fun t ht => by
      have e := h1 _ h3 (-t) (neg_nonneg.2 ht)
      rw [neg_pow_two] at e
      rw [← e, h2, add_sub_cancel_left, smul_smul, neg_mul_neg, mul_one]
  have h7 := smul_right_injective _ (two_ne_zero (α := ℝ)) (h6.symm.trans h5)
  exact sub_left_injective h7

/-- The projection along the singular axes keeps the points on which these coordinates vanish. -/
theorem along_eq_self_iff_forall {v : Coord n} : along J v = v ↔ ∀ k ∈ J, v k = 0 := by
  refine ⟨fun h k hk => ?_, fun h => ?_⟩
  · simpa [along_apply, stretch, hk, eq_comm] using congrArg (fun w : Coord n => w k) h
  · ext k
    by_cases hk : k ∈ J
    · simp [along_apply, stretch, hk, h k hk]
    · simp [along_apply, stretch, hk]

/-- Only the points on which the singular coordinates vanish are opposite to themselves. -/
theorem stretch_eq_self_iff {v : Coord n} : stretch J (-1) v = v ↔ along J v = v := by
  constructor <;>
  · intro h
    ext k
    have hk := congrArg (fun w : Coord n => w k) h
    by_cases hkJ : k ∈ J
    · simp only [along_apply, stretch, hkJ, if_true] at hk ⊢
      linarith
    · simp [along_apply, stretch, hkJ]

/-- A square takes the points on the singular axes, and no others, to such points. -/
theorem along_eq_self_iff (hq : IsSquareAcross J q) (v : Coord n) :
    along J (q v) = q v ↔ along J v = v := by
  have h1 := hq.2.2.1 v
  rw [← along_apply] at h1
  rw [along_square hq, eq_comm, ← sub_eq_zero, ← norm_eq_zero, h1, pow_eq_zero_iff two_ne_zero,
    norm_eq_zero, sub_eq_zero, eq_comm]

end Square

section Slice

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- The singular set of a bifold is closed. -/
theorem isClosed_singularSet (A : BifoldAtlas n I M S) : IsClosed S := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  have h1 : IsFree (A.axes i) x := not_not.1 (mt (A.chart_mem_iff i x hx).2 hp)
  refine BifoldAtlas.nhds_le_map hx (mem_map.2 ?_)
  filter_upwards [eventually_isFree_iff (A.axes i) x, (A.isOpen_domain i).mem_nhds hx] with y h2 h3
  refine fun h4 => (A.chart_mem_iff i y h3).1 h4 (h2.2 ?_)
  rw [GaugeAnalysis.WebAtlas.isFree_iff] at h1 ⊢
  exact fun k hk l hl _ _ => h1 k (Finset.mem_filter.1 hk).1 l (Finset.mem_filter.1 hl).1
    (Finset.mem_filter.1 hk).2 (Finset.mem_filter.1 hl).2

/-- **Slice coordinates.** Where two axes of a chart vanish and the bifold is in normal coordinates,
the singular set is in smooth coordinates of the manifold the set where two coordinates vanish. -/
theorem eventually_mem_iff {i : A.Index} {φ q : Coord n → Coord n} {ψ : Coord n → M}
    (h0 : φ 0 ∈ A.domain i) (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ φ 0)
    (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ ψ 0)
    (hq : IsSquareAcross {k ∈ A.axes i | φ 0 k = 0} q)
    (e : ∀ᶠ v in 𝓝 0, A.chart i (φ v) = ψ (q v))
    (hJ : {k ∈ A.axes i | φ 0 k = 0}.card = 2) :
    ∀ᶠ u in 𝓝 0, ψ u ∈ S ↔ along {k ∈ A.axes i | φ 0 k = 0} u = u := by
  set J : Finset (Fin n) := {k ∈ A.axes i | φ 0 k = 0}
  have hqs : ContDiff ℝ ∞ q := hq.2.2.2.1 hJ
  have hrefl := square_stretch_neg_one hq hqs
  obtain ⟨U, hU, hUi⟩ := hψ.exists_injOn
  obtain ⟨V, hV, hVi⟩ := hφ.exists_injOn
  obtain ⟨O, hO, hOs⟩ := exists_forall_signAct_iff (A.axes i) (φ 0)
  have hφc := hφ.contMDiffAt.continuousAt
  have hq0 := tendsto_square hq
  have hst : Continuous (stretch J (-1)) := by
    rw [funext (stretch_eq J (-1))]
    fun_prop
  have hst0 : Tendsto (stretch J (-1)) (𝓝 0) (𝓝 0) := by
    have := hst.tendsto 0
    rwa [stretch_eq, map_zero, sub_zero, smul_zero, add_zero] at this
  -- what holds near the origin
  have near : ∀ᶠ v in 𝓝 (0 : Coord n), v ∈ V ∧ φ v ∈ A.domain i ∧ q v ∈ U ∧
      A.chart i (φ v) = ψ (q v) := by
    filter_upwards [hV, hφc.eventually_mem ((A.isOpen_domain i).mem_nhds h0), hq0 hU, e]
      with v h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  -- opposite points have equal images
  have opp {v : Coord n} (h : A.chart i (φ v) = ψ (q v))
      (h' : A.chart i (φ (stretch J (-1) v)) = ψ (q (stretch J (-1) v))) :
      A.chart i (φ v) = A.chart i (φ (stretch J (-1) v)) := by
    rw [h, h', hrefl]
  have key : ∀ᶠ v in 𝓝 (0 : Coord n), A.chart i (φ v) ∈ S ↔ along J v = v := by
    filter_upwards [near.eventually_nhds, hst0.eventually near, hφc.eventually_mem hO,
      (hφc.tendsto.comp hst0).eventually_mem hO,
      hφc.eventually (eventually_isFree_iff (A.axes i) (φ 0)),
      FurtherProofs.Orbifold.eventually_contMDiffAt_of_isLocalDiffeomorphAt hφ]
      with v h1 h2 h3 h4 h5 h6
    obtain ⟨h7, h8, h9, h10⟩ := h1.self_of_nhds
    rw [A.chart_mem_iff i _ h8]
    constructor
    · intro h
      rw [h5, GaugeAnalysis.WebAtlas.isFree_iff] at h
      push Not at h
      obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ := h
      have hJab : J = {a, b} := (Finset.eq_of_subset_of_card_le (by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨ha, hb⟩) (by rw [hJ, Finset.card_pair hab])).symm
      obtain ⟨s, hs, h11⟩ := (hOs _ h3 _ h4).1
        ((A.chart_eq_iff i _ h8 _ h2.2.1).1 (opp h10 h2.2.2.2))
      have h12 : signAct s (φ v) = φ v := by
        ext k
        by_cases hk : k ∈ J
        · have h13 : φ v k = 0 := by
            rw [hJab, Finset.mem_insert, Finset.mem_singleton] at hk
            obtain rfl | rfl := hk <;> assumption
          simp [signAct, h13]
        · simp [signAct, hs.1 k hk]
      exact stretch_eq_self_iff.1 (hVi h2.1 h7 (h11.trans h12))
    · intro h hf
      obtain ⟨N, hN, hNi⟩ := GaugeAnalysis.Marking.exists_injOn_chart (A := A) (i := i) ⟨h8, hf⟩
      obtain ⟨a, ha⟩ : J.Nonempty := Finset.card_pos.1 (hJ ▸ two_pos)
      -- a line across the singular axes
      let c : ℝ → Coord n := fun t => v + t • EuclideanSpace.single a 1
      have hc : Continuous c := by fun_prop
      have hc0 : Tendsto c (𝓝 0) (𝓝 v) := hc.tendsto' 0 v (by simp [c])
      have hcs (t : ℝ) : stretch J (-1) (c t) = c (-t) := by
        have h11 : along J (EuclideanSpace.single a 1) = 0 :=
          along_eq_zero_iff.2 fun k hk => by
            have : k ≠ a := fun e => hk (e ▸ ha)
            simp [this]
        rw [stretch_eq]
        simp only [c, map_add, map_smul, h, h11, smul_zero, add_zero, add_sub_cancel_left]
        rw [neg_one_smul, neg_smul]
      have h11 : ∀ᶠ t in 𝓝 (0 : ℝ), (c t ∈ V ∧ φ (c t) ∈ A.domain i ∧ q (c t) ∈ U ∧
          A.chart i (φ (c t)) = ψ (q (c t))) ∧ φ (c t) ∈ N :=
        hc0.eventually (h1.and (h6.continuousAt.eventually_mem hN))
      have h12 := (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h11
      obtain ⟨t, ⟨⟨h13, h14⟩, ⟨h15, h16⟩⟩, ht⟩ :=
        (((h11.and h12).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
      rw [← hcs] at h15 h16
      have h17 := hVi h13.1 h15.1 (hNi ⟨h14, h13.2.1⟩ ⟨h16, h15.2.1⟩ (opp h13.2.2.2 h15.2.2.2))
      rw [hcs] at h17
      have h18 := congrArg (fun w : Coord n => w a) h17
      simp only [c, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
        smul_eq_mul, mul_one, add_right_inj] at h18
      exact ht (self_eq_neg.1 h18)
  have h1 : ∀ᶠ m in 𝓝 (ψ 0), ∃ u ∈ U, ψ u = m ∧ (m ∈ S ↔ along J u = u) := by
    have h2 : ψ 0 = A.chart i (φ 0) := by rw [e.self_of_nhds, square_zero hq]
    rw [h2]
    refine BifoldAtlas.nhds_le_map h0 ?_
    rw [← hφ.map_nhds_eq', Filter.map_map, mem_map]
    filter_upwards [near, key] with v h3 h4
    exact ⟨q v, h3.2.2.1, h3.2.2.2.symm, h4.trans (along_eq_self_iff hq v).symm⟩
  filter_upwards [hψ.contMDiffAt.continuousAt.eventually h1, hU] with u ⟨u', hu', h2, h3⟩ hu
  rwa [hUi hu' hu h2] at h3

end Slice

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A}

private theorem exists_perm : ∀ a b : Fin 4, a ≠ b →
    ∃ σ : Equiv.Perm (Fin 4), σ 2 = a ∧ σ 3 = b := by
  decide

/-- **The singular set is a smooth surface**: a 4-dimensional bifold with an orthogonal almost
complex structure, in normal coordinates at the singular point `p`, has near `p` the singular set
`x₂ = x₃ = 0` in a chart of the manifold. -/
theorem exists_sliceChart (J : ComplexField g) {p : W} (hp : p ∈ S₄) (hA : A.IsConicalAt p) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ W, p ∈ c.source ∧
      ∀ m ∈ c.source, m ∈ S₄ ↔ c m 2 = 0 ∧ c m 3 = 0 := by
  obtain ⟨i, φ, ψ, q, h0, rfl, hφ, hψ, hq, e⟩ := hA
  have h1 : ¬ IsFree (A.axes i) (φ 0) := (A.chart_mem_iff i _ h0).1 hp
  rw [GaugeAnalysis.WebAtlas.isFree_iff] at h1
  push Not at h1
  obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ := h1
  have hJ : {k ∈ A.axes i | φ 0 k = 0} = {a, b} := (Finset.eq_of_subset_of_card_le (by
    simp [Finset.insert_subset_iff, ha, hb, ha0, hb0])
    (by rw [Finset.card_pair hab]; exact card_axes_le_two J h0)).symm
  have h2 := eventually_mem_iff h0 hφ hψ hq e (by rw [hJ, Finset.card_pair hab])
  rw [hJ] at h2
  have h3 : A.chart i (φ 0) = ψ 0 := by rw [e.self_of_nhds, square_zero hq]
  obtain ⟨Ψ, h4, hΨ⟩ := hψ
  obtain ⟨N, hN, hNo, h0N⟩ := eventually_nhds_iff.1 h2
  obtain ⟨σ, hσa, hσb⟩ := exists_perm a b hab
  let P : Coord 4 ≃ₗᵢ[ℝ] Coord 4 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm
  have hP (v : Coord 4) (k : Fin 4) : P v k = v (σ k) := by
    simp [P, LinearIsometryEquiv.piLpCongrLeft_apply]
  let c : OpenPartialHomeomorph W (Coord 4) :=
    (Ψ.toOpenPartialHomeomorph.restrOpen N hNo).symm.transHomeomorph P.toHomeomorph
  have hsource {m : W} (hm : m ∈ c.source) : m ∈ Ψ.target ∧ Ψ.symm m ∈ N := by
    simpa [c] using hm
  refine ⟨c, c.mem_maximalAtlas_of_contMDiffOn ?_ ?_, ?_, fun m hm => ?_⟩
  · exact P.contDiff.contMDiff.comp_contMDiffOn
      (Ψ.contMDiffOn_invFun.mono fun m hm => (hsource hm).1)
  · refine Ψ.contMDiffOn_toFun.comp P.symm.contDiff.contMDiff.contMDiffOn fun v hv => ?_
    have h5 : P.symm v ∈ Ψ.source ∧ P.symm v ∈ N := by simpa [c] using hv
    exact h5.1
  · have h5 : Ψ.symm (ψ 0) = 0 := by
      rw [hΨ h4]
      exact Ψ.left_inv h4
    have h6 : ψ 0 ∈ Ψ.target := by
      rw [hΨ h4]
      exact Ψ.map_source h4
    rw [h3]
    simpa [c, h6] using (congrArg (· ∈ N) h5).mpr h0N
  · have h5 : ψ (Ψ.symm m) = m :=
      (hΨ (Ψ.map_target (hsource hm).1)).trans (Ψ.right_inv (hsource hm).1)
    have h6 (k : Fin 4) : c m k = Ψ.symm m (σ k) := hP _ k
    rw [← h5, hN _ (hsource hm).2, along_eq_self_iff_forall, h5, h6, h6, hσa, hσb]
    simp

end Supplements.Excision
