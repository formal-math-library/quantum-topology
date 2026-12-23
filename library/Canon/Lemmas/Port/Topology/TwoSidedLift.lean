import Canon.Lemmas.Port.Topology.UniversalCover
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.TietzeExtension

/-!
# Two-sided sets in simply connected coverings

Let `C` be a compact set with an open product neighbourhood in a space `X`, and `p : E → X` a
covering with simply connected total space. Every wall, that is every component of `p ⁻¹' C`,
has a side function on `E`, a lift of a map to the circle, so it separates `E` into two sides.
Hence a closed chain of pieces has two consecutive junctions on one wall. If every wall is an
absolute retract then paths in one half of `X` that are homotopic in `X` are homotopic in that
half.

## Main results

* `Port.TwoSidedLift.exists_sideFun`
* `Port.TwoSidedLift.exists_return`
* `Port.TwoSidedLift.homotopic_of_homotopic`
* `Port.TwoSidedLift.exists_wallChart`: the walls over an incompressible annulus are strips.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Port.TwoSidedLift

universe v

variable {X : Type*} {E : Type v} {C : Set X} {c : C × Ioo (-1 : ℝ) 1 → X} {p : E → X}

/-- The height of a point in a product neighbourhood, and `1` off it. -/
def height (c : C × Ioo (-1 : ℝ) 1 → X) (z : X) : ℝ :=
  open scoped Classical in
  if h : z ∈ range c then ((h.choose).2 : ℝ) else 1

/-- The height of `c q` is the second coordinate of `q`. -/
theorem height_apply (hc : Function.Injective c) (q : C × Ioo (-1 : ℝ) 1) :
    height c (c q) = q.2 := by
  rw [height, dif_pos (mem_range_self q)]
  congr
  exact hc (mem_range_self q).choose_spec

/-- The middle level lies in the product neighbourhood. -/
theorem subset_range (hc0 : ∀ x : C, c (x, ⟨0, by simp⟩) = x) : C ⊆ range c :=
  fun x hx => ⟨_, hc0 ⟨x, hx⟩⟩

variable [TopologicalSpace X] [TopologicalSpace E]

/-- The height is continuous on the product neighbourhood. -/
theorem continuousAt_height (hc : IsOpenEmbedding c) {z : X} (hz : z ∈ range c) :
    ContinuousAt (height c) z := by
  obtain ⟨q, rfl⟩ := hz
  rw [hc.continuousAt_iff.symm]
  exact (continuous_subtype_val.comp continuous_snd).continuousAt.congr
    (Eventually.of_forall fun q' => (height_apply hc.injective q').symm)

/-- A point of the neighbourhood is in the middle level exactly at height `0`. -/
theorem height_eq_zero_iff (hc : IsOpenEmbedding c) (hc0 : ∀ x : C, c (x, ⟨0, by simp⟩) = x)
    {z : X} (hz : z ∈ range c) : height c z = 0 ↔ z ∈ C := by
  obtain ⟨q, rfl⟩ := hz
  rw [height_apply hc.injective]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [show q = (q.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext h), hc0]
    exact q.1.2
  · have := congrArg (fun q' : C × Ioo (-1 : ℝ) 1 => (q'.2 : ℝ))
      (hc.injective (hc0 ⟨c q, h⟩))
    simpa using this.symm

/-- A continuous function without zeros on a preconnected set has one sign there. -/
theorem pos_iff_of_isPreconnected {f : E → ℝ} (hf : Continuous f) {P : Set E}
    (hP : IsPreconnected P) (h0 : ∀ z ∈ P, f z ≠ 0) {a b : E} (ha : a ∈ P) (hb : b ∈ P) :
    0 < f a ↔ 0 < f b := by
  have key : ∀ a ∈ P, ∀ b ∈ P, 0 < f a → 0 < f b := by
    intro a ha b hb h
    by_contra hn
    obtain ⟨z, hz, hz'⟩ := hP.intermediate_value hb ha hf.continuousOn
      ⟨not_lt.1 hn, h.le⟩
    exact h0 z hz hz'
  exact ⟨key a ha b hb, key b hb a ha⟩

variable [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  (hC : IsCompact C) (hc : IsOpenEmbedding c) (hc0 : ∀ x : C, c (x, ⟨0, by simp⟩) = x)
  (hp : IsCoveringMap p)

include hC hc hc0 hp in
/-- Every wall has a side function: it vanishes exactly on the wall and near the wall has the
sign of the height. -/
theorem exists_sideFun {x : E} (hx : p x ∈ C) :
    ∃ f : C(E, ℝ), (∀ y, f y = 0 ↔ y ∈ connectedComponentIn (p ⁻¹' C) x) ∧
      ∀ y ∈ connectedComponentIn (p ⁻¹' C) x,
        ∀ᶠ z in 𝓝 y, SignType.sign (f z) = SignType.sign (height c (p z)) := by
  classical
  let φ : X → ℝ := fun z => Real.pi * max (-1) (min 1 (2 * height c z))
  set N := range c
  have hNo : IsOpen N := hc.isOpen_range
  set K := c '' (univ ×ˢ ((↑) ⁻¹' Icc (-(1 / 2) : ℝ) (1 / 2) : Set (Ioo (-1 : ℝ) 1)))
  have hK : IsClosed K := by
    have : CompactSpace C := isCompact_iff_compactSpace.1 hC
    refine ((isCompact_univ.prod ?_).image hc.continuous).isClosed
    rw [IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 (fun (t : ℝ) ht => show t ∈ Ioo (-1 : ℝ) 1 from
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    exact isCompact_Icc
  have hφK : ∀ z ∈ N, z ∉ K → Circle.exp (φ z + Real.pi) = 1 := by
    rintro _ ⟨q, rfl⟩ hq
    have hq2 : ¬ ((q.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) := fun h =>
      hq ⟨q, ⟨mem_univ _, h⟩, rfl⟩
    simp only [φ, height_apply hc.injective]
    rw [mem_Icc, not_and_or, not_le, not_le] at hq2
    rcases hq2 with h | h
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      simp
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), mul_one, ← two_mul]
      exact Circle.exp_two_pi
  have hKN : K ⊆ N := image_subset_range _ _
  have hφc : ∀ z ∈ N, ContinuousAt φ z := fun z hz =>
    continuousAt_const.mul (continuousAt_const.max (continuousAt_const.min
      (continuousAt_const.mul (continuousAt_height hc hz))))
  have hCN : p x ∈ N := subset_range hc0 hx
  set W := connectedComponentIn (p ⁻¹' N) x
  have hWo : IsOpen W := (hNo.preimage hp.continuous).connectedComponentIn
  let θ : E → Circle := fun z => if z ∈ W then Circle.exp (φ (p z) + Real.pi) else 1
  have hθ : Continuous θ := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hzW : z ∈ W
    · refine (Circle.exp.continuous.continuousAt.comp
        (f := fun y => φ (p y) + Real.pi)
        (((hφc (p z) (connectedComponentIn_subset _ _ hzW :)).comp hp.continuous.continuousAt).add
          continuousAt_const)).congr ?_
      filter_upwards [hWo.mem_nhds hzW] with z' hz'
      simp [θ, hz']
    · refine (continuousAt_const (y := (1 : Circle))).congr ?_
      by_cases hzN : p z ∈ N
      · have hne : connectedComponentIn (p ⁻¹' N) z ∈ 𝓝 z :=
          (hNo.preimage hp.continuous).connectedComponentIn.mem_nhds
            (mem_connectedComponentIn hzN)
        filter_upwards [hne] with z' hz'
        have : z' ∉ W := fun h => hzW (by
          rw [show W = connectedComponentIn (p ⁻¹' N) z from
            (connectedComponentIn_eq h).trans (connectedComponentIn_eq hz').symm]
          exact mem_connectedComponentIn hzN)
        simp [θ, this]
      · filter_upwards [(hK.preimage hp.continuous).isOpen_compl.mem_nhds
          (fun h => hzN (hKN h))] with z' hz'
        simp only [θ]
        split_ifs with h
        · exact (hφK _ (connectedComponentIn_subset _ _ h :) hz').symm
        · rfl
  have hxW : x ∈ W := mem_connectedComponentIn hCN
  have hφx : φ (p x) = 0 := by simp [φ, (height_eq_zero_iff hc hc0 hCN).2 hx]
  obtain ⟨H, ⟨hH0, hH⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨θ, hθ⟩ : C(E, Circle)) x Real.pi (by simp [θ, hxW, hφx])
  have hHθ : ∀ z, Circle.exp (H z) = θ z := fun z => congrFun hH z
  have hwall : connectedComponentIn (p ⁻¹' C) x ⊆ W :=
    connectedComponentIn_mono x (preimage_mono (subset_range hc0))
  -- on the wall the lift is constant
  have hH2 : ∀ z ∈ connectedComponentIn (p ⁻¹' C) x, H z = Real.pi := by
    intro z hz
    refine (isPreconnected_connectedComponentIn (F := p ⁻¹' C) (x := x)).constant_of_mapsTo
      (T := Circle.exp ⁻¹' {Circle.exp Real.pi})
      ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 Circle.isCoveringMap_exp.isLocalHomeomorph
        |>.mono (subset_univ _)).isDiscrete_of_image
        (((subsingleton_singleton (a := Circle.exp Real.pi)).anti
          (image_preimage_subset _ _)).isDiscrete))
      H.continuous.continuousOn (fun y hy => ?_) hz (mem_connectedComponentIn hx) |>.trans hH0
    have hy' : p y ∈ C := connectedComponentIn_subset (p ⁻¹' C) x hy
    simp [hHθ, θ, hwall hy, φ, (height_eq_zero_iff hc hc0 (subset_range hc0 hy')).2 hy']
  -- a point of `W` over `C` lies on the wall
  have hWC : ∀ y ∈ W, p y ∈ C → y ∈ connectedComponentIn (p ⁻¹' C) x := by
    intro y hy hyC
    obtain ⟨γ, hγ⟩ : JoinedIn (p ⁻¹' N) x y :=
      ((hWo.isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.2 hCN)).joinedIn x hxW y hy).mono
        (connectedComponentIn_subset _ _)
    let q : I → C × Ioo (-1 : ℝ) 1 := fun t => (hγ t : p (γ t) ∈ N).choose
    have hq : ∀ t, c (q t) = p (γ t) := fun t => (hγ t : p (γ t) ∈ N).choose_spec
    have hqc : Continuous q := hc.isInducing.continuous_iff.2 (by
      simpa [Function.comp_def, hq] using hp.continuous.comp γ.continuous)
    let G : C(I × I, X) :=
      ⟨fun z => c ((q z.2).1, ⟨(1 - (z.1 : ℝ)) * (q z.2).2, by
          obtain ⟨h1, h2⟩ := (q z.2).2.2
          obtain ⟨t1, t2⟩ := z.1.2
          constructor <;> nlinarith⟩), hc.continuous.comp (by fun_prop)⟩
    have hG0 : ∀ t, G (0, t) = p (γ t) := fun t => by
      show c _ = _
      rw [← hq t]
      congr 1
      exact Prod.ext rfl (Subtype.ext (by simp))
    let L := hp.liftHomotopy G γ hG0
    have hL : ∀ z, p (L z) = G z := congrFun (hp.liftHomotopy_lifts G γ hG0)
    have hend : ∀ (t : I) (e : E), p e ∈ C → γ t = e → L (1, t) = e := by
      intro t e he hte
      have hu : ((q t).2 : ℝ) = 0 := by
        have h0 : height c (p (γ t)) = 0 :=
          (height_eq_zero_iff hc hc0 (hγ t)).2 (hte ▸ he)
        rwa [← hq t, height_apply hc.injective] at h0
      have hconst : ∀ s, G (s, t) = p e := fun s => by
        show c _ = _
        rw [← hte, ← hq t]
        congr 1
        exact Prod.ext rfl (Subtype.ext (by simp [hu]))
      have := hp.const_of_comp (g := fun s => L (s, t)) (L.continuous.comp (by fun_prop))
        (fun s s' => by simp [hL, hconst]) 1 0
      exact this.trans ((hp.liftHomotopy_zero G γ hG0 t).trans hte)
    refine (isPreconnected_range (L.continuous.comp (Continuous.prodMk_right 1))
      ).subset_connectedComponentIn ⟨0, hend 0 x hx γ.source⟩ ?_ ⟨1, hend 1 y hyC γ.target⟩
    rintro _ ⟨t, rfl⟩
    show p (L (1, t)) ∈ C
    rw [hL]
    show c _ ∈ C
    have : ((q t).1, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)) =
        ((q t).1, ⟨(1 - ((1 : I) : ℝ)) * (q t).2, by simp⟩) :=
      Prod.ext rfl (Subtype.ext (by simp))
    rw [← this, hc0]
    exact (q t).1.2
  refine ⟨⟨fun z => H z - Real.pi, H.continuous.sub continuous_const⟩, fun y => ?_,
    fun y hy => ?_⟩
  · refine ⟨fun hy => ?_, fun hy => by simp [hH2 y hy]⟩
    have hθy : θ y = Circle.exp Real.pi := by
      rw [← hHθ, sub_eq_zero.1 (show H y - Real.pi = 0 from hy)]
    have hW : y ∈ W := by
      by_contra h
      simp only [θ, h, if_false] at hθy
      have := Complex.exp_pi_mul_I
      rw [← Circle.coe_exp, ← hθy] at this
      norm_num at this
    refine hWC y hW ?_
    simp only [θ, hW, if_true] at hθy
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hθy
    have hb : |φ (p y)| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      refine mul_le_of_le_one_right Real.pi_pos.le (abs_le.2 ⟨le_max_left _ _, ?_⟩)
      exact max_le (by norm_num) (min_le_left _ _)
    have hm0 : m = 0 := by
      have h2 : |(m : ℝ)| < 1 := by
        by_contra h
        have : Real.pi * 2 ≤ |(m : ℝ) * (2 * Real.pi)| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          nlinarith [Real.pi_pos, not_lt.1 h]
        rw [show (m : ℝ) * (2 * Real.pi) = φ (p y) by linarith] at this
        linarith [Real.pi_pos]
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    have hφy : φ (p y) = 0 := by simp [hm0] at hm; linarith
    rw [← height_eq_zero_iff hc hc0 (connectedComponentIn_subset _ _ hW :)]
    simp only [φ, mul_eq_zero, Real.pi_ne_zero, false_or] at hφy
    rcases le_total (min 1 (2 * height c (p y))) (-1) with h | h
    · rw [max_eq_left h] at hφy; norm_num at hφy
    · rw [max_eq_right h] at hφy
      rcases le_total 1 (2 * height c (p y)) with h' | h'
      · rw [min_eq_left h'] at hφy; norm_num at hφy
      · rw [min_eq_right h'] at hφy; linarith
  · have hyC : p y ∈ C := connectedComponentIn_subset (p ⁻¹' C) x hy
    have hyN := subset_range hc0 hyC
    have hφy : φ (p y) = 0 := by simp [φ, (height_eq_zero_iff hc hc0 hyN).2 hyC]
    have hlim : Tendsto (fun z => H z - Real.pi - φ (p z)) (𝓝 y) (𝓝 0) := by
      have : ContinuousAt (fun z => H z - Real.pi - φ (p z)) y :=
        ((H.continuous.continuousAt (x := y)).sub continuousAt_const).sub
          (ContinuousAt.comp (g := φ) (hφc _ hyN) hp.continuous.continuousAt)
      simpa [ContinuousAt, hH2 y hy, hφy] using this
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 Real.two_pi_pos),
      hWo.mem_nhds (hwall hy)] with z hz hzW
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (show Circle.exp (H z) = Circle.exp (φ (p z) + Real.pi) by simp [hHθ, θ, hzW])
    have hm0 : m = 0 := by
      have h2 : |(m : ℝ)| < 1 := by
        have hz' : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
          rw [show (m : ℝ) * (2 * Real.pi) = H z - Real.pi - φ (p z) by linarith]
          simpa [Real.dist_eq] using hz
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at hz'
        by_contra h
        nlinarith [Real.pi_pos, not_lt.1 h]
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    show SignType.sign (H z - Real.pi) = _
    rw [show H z - Real.pi = φ (p z) by simp [hm0] at hm; linarith]
    rcases lt_trichotomy (height c (p z)) 0 with h | h | h
    · rw [sign_neg h, sign_neg]
      exact mul_neg_of_pos_of_neg Real.pi_pos (max_lt (by norm_num)
        ((min_le_right _ _).trans_lt (by linarith)))
    · simp [φ, h]
    · rw [sign_pos h, sign_pos]
      exact mul_pos Real.pi_pos (lt_max_of_lt_right (lt_min one_pos (by linarith)))

variable (c p) in
/-- The side functions: for each wall a function as in `exists_sideFun`. -/
def IsSide (x : E) (f : C(E, ℝ)) : Prop :=
  (∀ y, f y = 0 ↔ y ∈ connectedComponentIn (p ⁻¹' C) x) ∧
    ∀ y ∈ connectedComponentIn (p ⁻¹' C) x,
      ∀ᶠ z in 𝓝 y, SignType.sign (f z) = SignType.sign (height c (p z))

omit [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
include hc hc0 hp in
/-- A preconnected set on one side of the collar that meets a wall is on that side of it. -/
theorem IsSide.nonneg {x : E} {f : C(E, ℝ)} (hf : IsSide c p x f) {ε : ℝ} {P : Set E}
    (hP : IsPreconnected P) (hs : ∀ z ∈ P, p z ∈ range c → 0 ≤ ε * height c (p z)) {y : E}
    (hyP : y ∈ P) (hy : y ∈ connectedComponentIn (p ⁻¹' C) x) {z : E} (hz : z ∈ P) :
    0 ≤ ε * f z := by
  have hcl : IsClosed {z | 0 ≤ ε * f z} := isClosed_le continuous_const (by fun_prop)
  by_contra hzn
  let O := interior ({z | 0 ≤ ε * f z} ∪ Pᶜ)
  have hin : ∀ w ∈ P, 0 ≤ ε * f w → w ∈ O := by
    intro w hw hwf
    rw [mem_interior_iff_mem_nhds]
    rcases eq_or_ne (f w) 0 with h0 | h0
    · have hwN : p w ∈ range c :=
        subset_range hc0 (connectedComponentIn_subset (p ⁻¹' C) x ((hf.1 w).1 h0))
      filter_upwards [hf.2 w ((hf.1 w).1 h0),
        hp.continuous.continuousAt.preimage_mem_nhds (hc.isOpen_range.mem_nhds hwN)]
        with v hv hvN
      by_cases hvP : v ∈ P
      · left
        have hh := hs v hvP hvN
        rcases lt_trichotomy (f v) 0 with hneg | heq | hpos
        · rw [sign_neg hneg] at hv
          have := sign_eq_neg_one_iff.1 hv.symm
          exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hneg.le
        · simp [heq]
        · rw [sign_pos hpos] at hv
          have := sign_eq_one_iff.1 hv.symm
          exact mul_nonneg (by nlinarith) hpos.le
      · exact Or.inr hvP
    · rcases hwf.eq_or_lt with he | hlt
      · have hs0 : ε = 0 := by
          rcases mul_eq_zero.1 he.symm with h | h
          · exact h
          · exact absurd h h0
        exact univ_mem' fun v => Or.inl (by simp [hs0])
      · exact mem_of_superset ((isOpen_lt continuous_const (by fun_prop :
          Continuous fun v => ε * f v)).mem_nhds hlt) fun v hv => Or.inl
            (le_of_lt (show 0 < ε * f v from hv) :)
  obtain ⟨w, hwP, hwO, hwn⟩ := hP O {z | 0 ≤ ε * f z}ᶜ isOpen_interior hcl.isOpen_compl
    (fun w hw => (em _).imp (hin w hw) id) ⟨y, hyP, hin y hyP (by simp [(hf.1 y).2 hy])⟩
    ⟨z, hz, hzn⟩
  exact (interior_subset hwO).elim hwn (fun h => h hwP)

end Port.TwoSidedLift

end
