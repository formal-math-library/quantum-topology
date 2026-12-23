/-
Local groups of bifolds: the fibres of a chart near a point, and normal coordinates in every chart.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldPositive
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.WebFoams.Atlas.Chart

/-!
# The local group of a bifold at a point

Near a point the fibres of a chart are the orbits of the stabiliser, which consists of the even sign
changes of those axes of the chart that vanish at the point.  The number of these axes is the same
in all charts, and a bifold that is in normal coordinates at a singular point is so in every chart.

## Main results

* `WebFoams.exists_signGroup_pair`: the sign change of two axes.
* `WebFoams.eventually_exists_signAct`: the fibres of a chart near a point.
* `WebFoams.sameChart_chart`: two charts agree up to coordinates.
* `WebFoams.card_vanishing_eq`: the number of axes that meet at a point.
* `WebFoams.exists_isNormalAt`: normal coordinates in every chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {i j : A.Index} {x y : Coord n}

/-- A sign change of axes that fixes a point changes only those of them that vanish there. -/
private theorem mem_signGroup_of_fixed {T : Finset (Fin n)} {s : Fin n → ℤˣ} (hs : s ∈ signGroup T)
    (h : signAct s x = x) : s ∈ signGroup ({k ∈ T | x k = 0} : Finset (Fin n)) := by
  refine ⟨fun k hk => ?_, hs.2⟩
  by_cases hT : k ∈ T
  · have hxk : x k ≠ 0 := fun h0 => hk (Finset.mem_filter.2 ⟨hT, h0⟩)
    have h1 : ((s k : ℤ) : ℝ) * x k = x k := congrArg (fun z : Coord n => z k) h
    exact Units.ext (Int.cast_injective (α := ℝ) (by
      simpa using mul_right_cancel₀ hxk (h1.trans (one_mul _).symm)))
  · exact hs.1 k hT

/-- A sign change of axes that vanish at a point fixes it. -/
private theorem signAct_eq_self {T : Finset (Fin n)} {s : Fin n → ℤˣ} (hs : s ∈ signGroup T)
    (h : ∀ k ∈ T, x k = 0) : signAct s x = x := PiLp.ext fun k => by
  by_cases hk : k ∈ T
  · simp [signAct, h k hk]
  · simp [signAct, hs.1 k hk]

/-- Near a point the fibres of a chart are the orbits of the stabiliser. -/
theorem eventually_exists_signAct (hx : x ∈ A.domain i) :
    ∀ᶠ p : Coord n × Coord n in 𝓝 (x, x), A.chart i p.1 = A.chart i p.2 →
      ∃ s ∈ signGroup ({k ∈ A.axes i | x k = 0} : Finset (Fin n)), p.2 = signAct s p.1 := by
  have hd := (A.isOpen_domain i).mem_nhds hx
  have hne : ∀ᶠ p : Coord n × Coord n in 𝓝 (x, x), ∀ s : Fin n → ℤˣ, signAct s x ≠ x →
      p.2 ≠ signAct s p.1 := by
    refine eventually_all.2 fun s => ?_
    by_cases hs : signAct s x = x
    · exact .of_forall fun p h => absurd hs h
    · have hc := GaugeAnalysis.continuous_signAct s
      filter_upwards [(isOpen_ne_fun continuous_snd (hc.comp continuous_fst)).mem_nhds
        (show (x, x).2 ≠ signAct s (x, x).1 from fun h => hs h.symm)] with p hp _ using hp
  filter_upwards [hne, prod_mem_nhds hd hd] with p hp hpd h
  obtain ⟨s, hs, e⟩ := (A.chart_eq_iff i _ hpd.1 _ hpd.2).1 h
  exact ⟨s, mem_signGroup_of_fixed hs (by_contra fun h' => hp s h' e), e⟩

/-- Two charts of a bifold agree up to coordinates at points over one point. -/
theorem sameChart_chart (hx : x ∈ A.domain i) (hy : y ∈ A.domain j)
    (h : A.chart i x = A.chart j y) : SameChart (A.chart i) (A.chart j) x y := by
  obtain ⟨U, ψ, hU, hxU, hUd, rfl, hm, hψ, hc⟩ := A.exists_lift i j x hx y hy h
  have hs {z : Coord n} (hz : z ∈ U) : ContDiffAt ℝ ∞ ψ z := hψ.contDiffAt (hU.mem_nhds hz)
  refine ⟨ψ, Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (eventually_of_mem (hU.mem_nhds hxU) fun _ => hs)
    ((hs hxU).differentiableAt (by simp)).hasFDerivAt ?_, rfl,
    eventually_of_mem (hU.mem_nhds hxU) hc⟩
  exact ((fderiv ℝ ψ x).toContinuousLinearEquivOfDetNeZero
    (GaugeAnalysis.det_fderiv_lift_ne_zero ⟨hU, hUd, hm, hψ, hc⟩ hxU)).bijective

/-- The sign change of two axes. -/
theorem exists_signGroup_pair {T : Finset (Fin n)} {k l : Fin n} (hk : k ∈ T) (hl : l ∈ T)
    (hkl : k ≠ l) : ∃ s ∈ signGroup T, s k = -1 ∧ s l = -1 ∧ ∀ m, m ≠ k → m ≠ l → s m = 1 := by
  have h (m : Fin n) (hmk : m ≠ k) (hml : m ≠ l) :
      (Pi.mulSingle k (-1) * Pi.mulSingle l (-1) : Fin n → ℤˣ) m = 1 := by
    rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hmk, Pi.mulSingle_eq_of_ne hml, one_mul]
  refine ⟨Pi.mulSingle k (-1) * Pi.mulSingle l (-1), ⟨fun m hm => h m (by rintro rfl; exact hm hk)
    (by rintro rfl; exact hm hl), ?_⟩, ?_, ?_, h⟩
  · simp [Finset.prod_mul_distrib]
  · rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hkl, mul_one]
  · rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hkl.symm, one_mul]

/-- A change of charts carries the points with the same stabiliser to such points. -/
private theorem eventually_vanishing (hx : x ∈ A.domain i) (hy : y ∈ A.domain j)
    (h2 : 2 ≤ ({k ∈ A.axes i | x k = 0} : Finset (Fin n)).card) {φ : Coord n → Coord n}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ φ y) (hφy : φ y = x)
    (h : ∀ᶠ r in 𝓝 y, A.chart i (φ r) = A.chart j r) :
    ∀ᶠ r in 𝓝 y, (∀ k ∈ A.axes j, y k = 0 → r k = 0) → ∀ k ∈ A.axes i, x k = 0 → φ r k = 0 := by
  have key (s : Fin n → ℤˣ) (hs : s ∈ signGroup ({k ∈ A.axes i | x k = 0} : Finset (Fin n))) :
      ∀ᶠ r in 𝓝 y, (∀ k ∈ A.axes j, y k = 0 → r k = 0) → signAct s (φ r) = φ r := by
    have hsx : signAct s x = x := signAct_eq_self hs fun k hk => (Finset.mem_filter.1 hk).2
    have hsi : s ∈ signGroup (A.axes i) :=
      ⟨fun k hk => hs.1 k fun h => hk (Finset.mem_filter.1 h).1, hs.2⟩
    have hcφ : Tendsto φ (𝓝 y) (𝓝 x) := hφy ▸ hφ.contMDiffAt.continuousAt
    have hcs : Tendsto (fun r => signAct s (φ r)) (𝓝 y) (𝓝 (φ y)) := by
      have h1 := (GaugeAnalysis.continuous_signAct s).tendsto x
      rw [hsx] at h1
      exact hφy ▸ h1.comp hcφ
    have hy' : hφ.localInverse (φ y) = y := hφ.localInverse_left_inv hφ.localInverse_mem_target
    have hcσ : Tendsto (fun r => hφ.localInverse (signAct s (φ r))) (𝓝 y) (𝓝 y) := by
      have h1 := hφ.localInverse_contMDiffAt.continuousAt.tendsto
      rw [hy'] at h1
      exact h1.comp hcs
    filter_upwards [(tendsto_id.prodMk_nhds hcσ).eventually (eventually_exists_signAct hy), h,
      hcσ.eventually h, hcs.eventually hφ.localInverse_eventuallyEq_right,
      hcφ.eventually ((A.isOpen_domain i).mem_nhds hx)] with r h1 h2 h3 h4 h5 h0
    have h6 : A.chart i (φ r) = A.chart i (signAct s (φ r)) :=
      (A.chart_eq_iff i _ h5 _ (A.stable_domain i s hsi h5)).2 ⟨s, hsi, rfl⟩
    have h4' : φ (hφ.localInverse (signAct s (φ r))) = signAct s (φ r) := h4
    obtain ⟨s', hs', e⟩ := h1 (by
      show A.chart j r = A.chart j (hφ.localInverse (signAct s (φ r)))
      rw [← h2, ← h3, h4', h6])
    rw [← h4', show hφ.localInverse (signAct s (φ r)) = _ from e]
    exact congrArg φ (signAct_eq_self hs' fun k hk =>
      h0 k (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hk).2)
  have hk (k : Fin n) : ∀ᶠ r in 𝓝 y, (∀ k ∈ A.axes j, y k = 0 → r k = 0) → k ∈ A.axes i →
      x k = 0 → φ r k = 0 := by
    by_cases hk : k ∈ A.axes i ∧ x k = 0
    · obtain ⟨l, hl, hlk⟩ := Finset.exists_mem_ne h2 k
      obtain ⟨s, hs, hsk, -⟩ := exists_signGroup_pair (Finset.mem_filter.2 hk) hl hlk.symm
      filter_upwards [key s hs] with r hr h0 _ _
      have h1 : ((s k : ℤ) : ℝ) * φ r k = φ r k := congrArg (fun z : Coord n => z k) (hr h0)
      rw [hsk] at h1
      push_cast at h1
      linarith
    · exact .of_forall fun r _ h1 h2 => absurd ⟨h1, h2⟩ hk
  filter_upwards [eventually_all.2 hk] with r hr h0 k h1 h2 using hr k h0 h1 h2

/-- A change of charts does not lower the number of axes that meet at a singular point. -/
private theorem card_vanishing_le (hx : x ∈ A.domain i) (hy : y ∈ A.domain j)
    (h : A.chart i x = A.chart j y) (h2 : 2 ≤ ({k ∈ A.axes i | x k = 0} : Finset (Fin n)).card) :
    ({k ∈ A.axes i | x k = 0} : Finset (Fin n)).card ≤
      ({k ∈ A.axes j | y k = 0} : Finset (Fin n)).card := by
  obtain ⟨φ, hφ, hφy, he⟩ := sameChart_chart hy hx h.symm
  have hv := eventually_vanishing hx hy h2 hφ hφy he
  have hd : HasFDerivAt φ (fderiv ℝ φ y) y :=
    (hφ.contMDiffAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ φ y) := by
    have e := hφ.mfderivToContinuousLinearEquiv_coe (by simp)
    rw [mfderiv_eq_fderiv] at e
    exact e ▸ (hφ.mfderivToContinuousLinearEquiv (by simp)).injective
  -- tangent vectors of the first stratum are carried to those of the second
  have ht (w : Coord n) (hw : ∀ k ∈ A.axes j, y k = 0 → w k = 0) (k : Fin n) (hk : k ∈ A.axes i)
      (hxk : x k = 0) : fderiv ℝ φ y w k = 0 := by
    have hl : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
    have h1 : HasDerivAt (fun t : ℝ => φ (y + t • w)) (fderiv ℝ φ y w) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hd) hl
    have h2 : HasDerivAt (fun t : ℝ => φ (y + t • w) k) (fderiv ℝ φ y w k) 0 :=
      (EuclideanSpace.proj k : Coord n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h3 : Tendsto (fun t : ℝ => y + t • w) (𝓝 0) (𝓝 y) := by
      simpa using hl.continuousAt.tendsto
    refine h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [h3.eventually hv] with t ht
    exact ht (fun k h h' => by simp [h', hw k h h']) k hk hxk
  let T : ({k // k ∉ ({k ∈ A.axes j | y k = 0} : Finset (Fin n))} → ℝ) →ₗ[ℝ]
      ({k // k ∉ ({k ∈ A.axes i | x k = 0} : Finset (Fin n))} → ℝ) :=
    LinearMap.funLeft ℝ ℝ Subtype.val ∘ₗ (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap ∘ₗ
      (fderiv ℝ φ y).toLinearMap ∘ₗ (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
        Function.ExtendByZero.linearMap ℝ Subtype.val
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun u hu => ?_
    set w : Coord n := (EuclideanSpace.equiv (Fin n) ℝ).symm
      (Function.ExtendByZero.linearMap ℝ Subtype.val u) with hw
    have hwv (k : Fin n) : w k = Function.extend Subtype.val u 0 k := rfl
    have h0 : w = 0 := by
      refine (injective_iff_map_eq_zero _).1 hinj _ (PiLp.ext fun k => ?_)
      by_cases hk : k ∈ A.axes i ∧ x k = 0
      · refine ht w (fun l h1 h2 => ?_) k hk.1 hk.2
        rw [hwv, Function.extend_apply' _ _ _ fun ⟨m, hm⟩ => m.2 (hm ▸ by simp [h1, h2])]
        rfl
      · exact congrFun hu ⟨k, by simpa using hk⟩
    funext k
    rw [← Subtype.val_injective.extend_apply u 0 k, ← hwv, h0]
    rfl
  have h3 := LinearMap.finrank_le_finrank_of_injective hT
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_compl] at h3
  have h4 := Finset.card_le_univ ({k ∈ A.axes i | x k = 0} : Finset (Fin n))
  simp only [Fintype.card_coe] at h3
  omega

/-- The number of axes that meet at a singular point is the same in all charts. -/
theorem card_vanishing_eq (hx : x ∈ A.domain i) (hy : y ∈ A.domain j)
    (h : A.chart i x = A.chart j y) (h2 : 2 ≤ ({k ∈ A.axes i | x k = 0} : Finset (Fin n)).card) :
    ({k ∈ A.axes j | y k = 0} : Finset (Fin n)).card =
      ({k ∈ A.axes i | x k = 0} : Finset (Fin n)).card :=
  have h1 := card_vanishing_le hx hy h h2
  (card_vanishing_le hy hx h.symm (h2.trans h1)).antisymm h1

/-- **Normal coordinates in every chart.**  A bifold that is in normal coordinates at a singular
point is so in each chart about the point, across as many axes as meet there. -/
theorem exists_isNormalAt (hx : x ∈ A.domain i)
    (h2 : 2 ≤ ({k ∈ A.axes i | x k = 0} : Finset (Fin n)).card)
    (h : A.IsConicalAt (A.chart i x)) : ∃ J : Finset (Fin n),
      J.card = ({k ∈ A.axes i | x k = 0} : Finset (Fin n)).card ∧ IsNormalAt I J (A.chart i) x := by
  obtain ⟨j, φ, ψ, q, h0, hp, hφ, hψ, hq, he⟩ := h
  exact ⟨_, card_vanishing_eq hx h0 hp.symm h2,
    (sameChart_chart h0 hx hp).isNormalAt ⟨φ, ψ, q, hφ, rfl, hψ, hq, he⟩⟩

end WebFoams
