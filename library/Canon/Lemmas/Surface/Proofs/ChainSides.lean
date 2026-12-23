import Canon.Surface.Wajnryb.Proofs.ChainsArc
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The sides of the curves of a chain

Let the curves of a chain on an oriented surface have plumbed strips. The parameters along the
curves may be changed away from the crossings. A component of the complement of a curve of the chain
and a further closed set contains a side of that curve, and from there it follows the two
neighbours of the curve, the next one forwards and the previous one backwards.

## Main results

* `Surface.exists_periodic_quarters`: two points of a circle are brought to its quarters.
* `Surface.ChainPlumbing.exists_reparam`: new parameters.
* `Surface.ChainPlumbing.exists_side`: a component contains a side.
* `Surface.ChainPlumbing.strip_succ_mem`, `Surface.ChainPlumbing.strip_pred_mem`: it follows the
  neighbours.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Surface

/-- A point of the circle of length one is moved over less than `r` by an increasing map that moves
only points nearer than `r` to it. -/
theorem exists_periodic_move {u v r : ℝ} (h : |v - u| < r) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ StrictMono ψ ∧ (∀ x, ψ (x + 1) = ψ x + 1) ∧ ψ u = v ∧
      ∀ (k : ℤ) x, u + k + r ≤ x → x ≤ u + k + 1 - r → ψ x = x := by
  have hr : 0 < r := (abs_nonneg _).trans_lt h
  let d : ℝ → ℝ := fun x => ‖((x - u : ℝ) : UnitAddCircle)‖
  have hd : ∀ x y, |d x - d y| ≤ |x - y| := fun x y => by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq, sub_sub_sub_cancel_right]
    simpa using round_le (x - y) 0
  refine ⟨fun x => x + (v - u) * max (1 - d x / r) 0, ?_, fun x y hxy => ?_, fun x => ?_, ?_,
    fun k x hx hx' => ?_⟩
  · have : Continuous d := continuous_norm.comp
      ((AddCircle.continuous_mk' 1).comp (continuous_id.sub continuous_const))
    fun_prop
  · have h1 : |max (1 - d y / r) 0 - max (1 - d x / r) 0| ≤ (y - x) / r := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [show 1 - d y / r - (1 - d x / r) = (d x - d y) / r by ring, abs_div, abs_of_pos hr,
        ← abs_of_pos (sub_pos.2 hxy), abs_sub_comm y x]
      exact div_le_div_of_nonneg_right (hd x y) hr.le
    have h2 : |(v - u) * (max (1 - d y / r) 0 - max (1 - d x / r) 0)| < y - x := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ hr, mul_comm]
      exact mul_lt_mul_of_pos_left h (sub_pos.2 hxy)
    have h3 := (abs_lt.1 h2).1
    simp only
    linarith
  · have h1 : d (x + 1) = d x := by
      simp only [d]
      rw [show x + 1 - u = x - u + 1 by ring, AddCircle.coe_add_period]
    simp only [h1]
    ring
  · simp [d]
  · have h1 : r ≤ d x := by
      simp only [d, UnitAddCircle.norm_eq]
      rcases le_or_gt (round (x - u)) k with h2 | h2
      · have h3 : ((round (x - u) : ℤ) : ℝ) ≤ k := by exact_mod_cast h2
        exact le_abs.2 (Or.inl (by linarith))
      · have h3 : (k : ℝ) + 1 ≤ (round (x - u) : ℤ) := by exact_mod_cast h2
        exact le_abs.2 (Or.inr (by linarith))
    have h2 : max (1 - d x / r) 0 = 0 := max_eq_right (by
      rw [sub_nonpos, one_le_div hr]
      exact h1)
    simp [h2]

/-- Two points of the circle of length one are brought to the first and the third quarter by an
increasing map that rests near zero, and near the half when this lies between them. -/
theorem exists_periodic_quarters {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ StrictMono ψ ∧ (∀ x, ψ (x + 1) = ψ x + 1) ∧ ψ (1 / 4) = s ∧
      ψ (3 / 4) = t ∧ ∃ δ > 0, (∀ x, |x| < δ → ψ x = x) ∧
        (s < 1 / 2 → 1 / 2 < t → ∀ x, |x - 1 / 2| < δ → ψ x = x) := by
  wlog hst' : s < 1 / 2 ∧ 1 / 2 < t generalizing s t
  · obtain ⟨r, hr, hr'⟩ := exists_between
      (show |(s + t) / 2 - 1 / 2| < 1 / 2 from abs_lt.2 ⟨by linarith, by linarith⟩)
    obtain ⟨φ, hφ, hm, hp, hu, hφr⟩ := exists_periodic_move hr
    have h0 : ∀ x, |x| < 1 / 2 - r → φ x = x := fun x hx => hφr (-1) x
      (by push_cast; linarith [(abs_lt.1 hx).1]) (by push_cast; linarith [(abs_lt.1 hx).2])
    have h00 : φ 0 = 0 := h0 0 (by simpa using hr')
    have h01 : φ 1 = 1 := by simpa [h00] using hp 0
    obtain ⟨s', ⟨h1, h2⟩, hs'⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      hφ.continuousOn (show s ∈ Ioo (φ 0) (φ (1 / 2)) by
        rw [h00, hu]
        exact ⟨hs, by linarith⟩)
    obtain ⟨t', ⟨h3, h4⟩, ht'⟩ := intermediate_value_Ioo (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      hφ.continuousOn (show t ∈ Ioo (φ (1 / 2)) (φ 1) by
        rw [h01, hu]
        exact ⟨by linarith, ht⟩)
    obtain ⟨ψ, hψ, hψm, hψp, hψs, hψt, δ, hδ, hψ0, -⟩ := this h1 (h2.trans h3) h4 ⟨h2, h3⟩
    refine ⟨φ ∘ ψ, hφ.comp hψ, hm.comp hψm, fun x => ?_, ?_, ?_, min δ (1 / 2 - r),
      lt_min hδ (by linarith), fun x hx => ?_, fun h5 h6 => absurd ⟨h5, h6⟩ hst'⟩
    · rw [Function.comp_apply, hψp, hp, Function.comp_apply]
    · rw [Function.comp_apply, hψs, hs']
    · rw [Function.comp_apply, hψt, ht']
    · rw [Function.comp_apply, hψ0 x (lt_min_iff.1 hx).1, h0 x (lt_min_iff.1 hx).2]
  obtain ⟨h1, h2⟩ := hst'
  obtain ⟨r, hr, hr'⟩ := exists_between (show max |s - 1 / 4| |t - 3 / 4| < 1 / 4 from
    max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩))
  obtain ⟨φ, hφ, hm, hp, hu, hφr⟩ := exists_periodic_move ((le_max_left _ _).trans_lt hr)
  obtain ⟨ψ, hψ, hψm, hψp, hψu, hψr⟩ := exists_periodic_move ((le_max_right _ _).trans_lt hr)
  refine ⟨φ ∘ ψ, hφ.comp hψ, hm.comp hψm, fun x => ?_, ?_, ?_, 1 / 4 - r, by linarith,
    fun x hx => ?_, fun _ _ x hx => ?_⟩
  · rw [Function.comp_apply, hψp, hp, Function.comp_apply]
  · rw [Function.comp_apply, hψr (-1) (1 / 4) (by push_cast; linarith) (by push_cast; linarith), hu]
  · rw [Function.comp_apply, hψu, hφr 0 t (by push_cast; linarith) (by push_cast; linarith)]
  · have h3 := abs_lt.1 hx
    rw [Function.comp_apply, hψr (-1) x (by push_cast; linarith) (by push_cast; linarith),
      hφr (-1) x (by push_cast; linarith) (by push_cast; linarith)]
  · have h3 := abs_lt.1 hx
    rw [Function.comp_apply, hψr (-1) x (by push_cast; linarith) (by push_cast; linarith),
      hφr 0 x (by push_cast; linarith) (by push_cast; linarith)]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {c : ℕ → Set S} {n : ℕ}

namespace ChainPlumbing

variable (P : ChainPlumbing o c n)

/-- **New parameters along the strips.** -/
theorem exists_reparam {ψ : ℕ → ℝ → ℝ}
    (hψ : ∀ i, Continuous (ψ i)) (hm : ∀ i, StrictMono (ψ i))
    (hp : ∀ i x, ψ i (x + 1) = ψ i x + 1) {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ i x, |x| < δ → ψ i x = x)
    (h1 : ∀ i, i + 1 ≤ n → ∀ x, |x - 1 / 2| < δ → ψ i x = x) :
    ∃ P' : ChainPlumbing o c n, ∀ i (x : ℝ), P'.strip i x = P.strip i (ψ i x) := by
  have hint : ∀ i x (k : ℤ), ψ i (x + k) = ψ i x + k := fun i x k => by
    have h2 : Function.Periodic (fun x => ψ i x - x) 1 := fun x => by
      show ψ i (x + 1) - (x + 1) = _
      rw [hp]
      ring
    have h3 := h2.int_mul k x
    simp only [mul_one] at h3
    linarith
  have hsurj : ∀ i, Function.Surjective (ψ i) := fun i y => by
    have h2 : ∀ k : ℤ, ψ i k = k := fun k => by
      simpa [h0 i 0 (by simpa)] using hint i 0 k
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show ((⌊y⌋ : ℤ) : ℝ) ≤ (⌊y⌋ + 1 : ℤ) by
      push_cast; linarith) (hψ i).continuousOn
      (show y ∈ Icc (ψ i (⌊y⌋ : ℤ)) (ψ i (⌊y⌋ + 1 : ℤ)) by
        rw [h2, h2]
        push_cast
        exact ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩)
    exact ⟨x, hx⟩
  let Ψ : ℕ → ℂ → ℂ := fun i z => ⟨ψ i z.re, z.im⟩
  have hΨ : ∀ i, Continuous (Ψ i) := fun i =>
    Complex.equivRealProdCLM.symm.continuous.comp
      (((hψ i).comp Complex.continuous_re).prodMk Complex.continuous_im)
  have hΨk : ∀ i z (k : ℤ), Ψ i (z + k) = Ψ i z + k := fun i z k =>
    Complex.ext (by simp [Ψ, hint]) (by simp [Ψ])
  have hΨinj : ∀ i, Function.Injective (Ψ i) := fun i z w h => by
    obtain ⟨h2, h3⟩ := Complex.ext_iff.1 h
    exact Complex.ext ((hm i).injective h2) h3
  have hΨ0 : ∀ i z, |z.re| < δ → Ψ i z = z := fun i z hz => Complex.ext (h0 i _ hz) rfl
  have hΨ1 : ∀ i, i + 1 ≤ n → ∀ z : ℂ, |z.im| < δ → Ψ i (1 / 2 + Complex.I * z) =
      1 / 2 + Complex.I * z := fun i hi z hz => by
    refine Complex.ext (h1 i hi _ ?_) rfl
    simpa using hz
  have hw : ∀ {x : ℝ}, |x| < min P.width δ → |x| < P.width ∧ |x| < δ := fun h => lt_min_iff.1 h
  refine ⟨{
    strip := fun i z => P.strip i (Ψ i z)
    width := min P.width δ
    width_pos := lt_min P.width_pos hδ
    width_le := (min_le_left _ _).trans P.width_le
    continuous := fun i => (P.continuous i).comp (hΨ i)
    periodic := fun i z k => by rw [hΨk, P.periodic]
    injective_mod := fun i z w hz hw h => by
      obtain ⟨k, hk⟩ := P.injective_mod i (Ψ i z) (Ψ i w) hz hw h
      exact ⟨k, hΨinj i (by rw [hk, hΨk])⟩
    range_core := fun i h2 h3 => by
      rw [← P.range_core i h2 h3]
      exact (hsurj i).range_comp fun x : ℝ => P.strip i x
    cross := fun i h2 h3 z hz hz' => by
      rw [hΨ0 _ _ (hw hz).2, hΨ1 i h3 z (hw hz').2, P.cross i h2 h3 z (hw hz).1 (hw hz').1]
    overlap := fun i j h2 h3 h4 p q hp hq h => by
      obtain ⟨rfl, z, a, b, h5, h6, h7, h8⟩ :=
        P.overlap i j h2 h3 h4 (Ψ i p) (Ψ j q) (hw hp).1 (hw hq).1 h
      have h9 : |z.re| < min P.width δ := by
        have := congrArg Complex.im h7
        simp [Ψ] at this
        rwa [← this]
      have h10 : |z.im| < min P.width δ := by
        have := congrArg Complex.im h8
        simp [Ψ] at this
        rwa [← this]
      refine ⟨rfl, z, a, b, h9, h10, hΨinj i ?_, hΨinj (i + 1) ?_⟩
      · rw [h7, hΨk, hΨ1 i h4 z (hw h10).2]
      · rw [h8, hΨk, hΨ0 _ _ (hw h9).2]
    planeSign_eq_one := fun i h2 h3 z hz => by
      have h4 : IsPreconnected {z : ℂ | |z.im| < 1} := by
        simp only [abs_lt]
        exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
      refine (planeSign_eq_of_isPreconnected (o := o) (G := fun z => P.strip i (Ψ i z)) h4
        ((P.continuous i).comp (hΨ i)) (fun w hw => ?_) hz
        (show (0 : ℂ) ∈ {z : ℂ | |z.im| < 1} by simp)).trans ?_
      · obtain ⟨U, hU, hwU, hUi⟩ := P.exists_injOn i (z := Ψ i w) hw
        exact ⟨Ψ i ⁻¹' U, hU.preimage (hΨ i), hwU, fun x hx y hy h => hΨinj i (hUi hx hy h)⟩
      rw [← P.planeSign_eq_one i h2 h3 0 (by simp)]
      refine planeSign_congr ?_
      filter_upwards [(Complex.continuous_re.abs.tendsto 0).eventually_lt_const (by simpa)]
        with z hz
      exact congrArg _ (hΨ0 i z hz) }, fun i x => rfl⟩

/-- A point of the open strip of height one lies on the curve only at height zero. -/
theorem strip_mem_iff {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) {z : ℂ} (hz : |z.im| ≤ 1) :
    P.strip i z ∈ c i ↔ z.im = 0 := by
  rw [← P.range_core i hi hin]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, rfl⟩ := P.injective_mod i x z (by simp) hz hx
    simp
  · intro h
    exact ⟨z.re, congrArg _ (Complex.ext rfl (by simp [h]))⟩

/-- A component of what is left of a connected open set by a curve of the chain contains the points
on one side of that curve. -/
theorem exists_side [T2Space S] (hX : Canon.HasPlaneCharts S) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    {M : Set S} (hM : IsClosed M) (hMc : IsPreconnected Mᶜ) (hd : Disjoint (c i) M) {x : S}
    (hx : x ∉ M ∪ c i) :
    (∃ ε > 0, ∀ z : ℂ, 0 < z.im → z.im < ε →
      P.strip i z ∈ connectedComponentIn (M ∪ c i)ᶜ x) ∨
    ∃ ε > 0, ∀ z : ℂ, 0 < z.im → z.im < ε →
      P.flip.strip i z ∈ connectedComponentIn (M ∪ c i)ᶜ x := by
  have hlc := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  set K := M ∪ c i
  have hcc : IsCompact (c i) := by
    have hper : Function.Periodic (fun x : ℝ => P.strip i x) 1 := fun x => by
      simpa using P.periodic i x 1
    rw [← P.range_core i hi hin, ← hper.image_Icc one_pos 0]
    exact isCompact_Icc.image ((P.continuous i).comp Complex.continuous_ofReal)
  have hK : IsClosed K := hM.union hcc.isClosed
  set C := connectedComponentIn Kᶜ x
  have hCK : ∀ y ∈ C, y ∉ K := connectedComponentIn_subset _ _
  have hC : IsOpen C := hK.isOpen_compl.connectedComponentIn
  -- a thin band about the curve
  obtain ⟨ε, hε, hε1, hband⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ z : ℂ, |z.im| < ε → P.strip i z ∉ M := by
    obtain ⟨δ, hδ, hsub⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
      Complex.continuous_ofReal).exists_thickening_subset_open
      (hM.isOpen_compl.preimage (P.continuous i)) (by
        rintro _ ⟨t, -, rfl⟩
        exact disjoint_left.1 hd (P.range_core i hi hin ▸ mem_range_self t))
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun z hz => ?_⟩
    have h1 : z + (-⌊z.re⌋ : ℤ) ∈ Metric.thickening δ (Complex.ofReal '' Icc (0 : ℝ) 1) := by
      refine Metric.mem_thickening_iff.2 ⟨(Int.fract z.re : ℝ), mem_image_of_mem _
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      rw [dist_eq_norm, show z + (-⌊z.re⌋ : ℤ) - (Int.fract z.re : ℝ) = (z.im : ℂ) * Complex.I from
        Complex.ext (by simp [← sub_eq_add_neg]) (by simp)]
      simpa using (lt_min_iff.1 hz).1
    rw [← P.periodic i z (-⌊z.re⌋)]
    exact hsub h1
  have hoff : ∀ z : ℂ, |z.im| < ε → z.im ≠ 0 → P.strip i z ∈ Kᶜ := fun z hz hz' h =>
    h.elim (hband z hz) fun h => hz' ((P.strip_mem_iff hi hin (hz.le.trans hε1)).1 h)
  -- one of the halves meets the component
  by_cases hne : ∃ z : ℂ, |z.im| < ε ∧ P.strip i z ∈ C
  · obtain ⟨w, hw, hwC⟩ := hne
    have hw0 : w.im ≠ 0 := fun h =>
      hCK _ hwC (Or.inr ((P.strip_mem_iff hi hin (hw.le.trans hε1)).2 h))
    have key : ∀ T : Set ℂ, Convex ℝ T → w ∈ T → (∀ z ∈ T, |z.im| < ε ∧ z.im ≠ 0) →
        ∀ z ∈ T, P.strip i z ∈ C := fun T hT hwT hTε z hz => by
      rw [show C = connectedComponentIn Kᶜ (P.strip i w) from connectedComponentIn_eq hwC]
      exact (hT.isPreconnected.image _ (P.continuous i).continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ hwT) (by
          rintro _ ⟨y, hy, rfl⟩
          exact hoff y (hTε y hy).1 (hTε y hy).2) (mem_image_of_mem _ hz)
    rcases hw0.lt_or_gt with h | h
    · refine Or.inr ⟨ε, hε, fun z hz hz' => key {z | z.im < 0 ∧ -ε < z.im}
        ((convex_halfSpace_im_lt _).inter (convex_halfSpace_im_gt _)) ⟨h, (abs_lt.1 hw).1⟩
        (fun y hy => ⟨abs_lt.2 ⟨hy.2, hy.1.trans hε⟩, hy.1.ne⟩) (-z) ⟨by simpa, by simpa⟩⟩
    · exact Or.inl ⟨ε, hε, fun z hz hz' => key {z | 0 < z.im ∧ z.im < ε}
        ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)) ⟨h, (abs_lt.1 hw).2⟩
        (fun y hy => ⟨abs_lt.2 ⟨by linarith [hy.1], hy.2⟩, hy.1.ne'⟩) z ⟨hz, hz'⟩⟩
  · exfalso
    push Not at hne
    have h1 : Mᶜ ⊆ C := by
      refine hMc.subset_of_closure_inter_subset hC
        ⟨x, fun h => hx (Or.inl h), mem_connectedComponentIn hx⟩ ?_
      rintro y ⟨hy, hyM⟩
      by_cases hyc : y ∈ c i
      · exfalso
        rw [← P.range_core i hi hin] at hyc
        obtain ⟨t, rfl⟩ := hyc
        obtain ⟨_, ⟨z, hz, rfl⟩, hzC⟩ := mem_closure_iff.1 hy _ (P.isOpen_image hX i
          (W := {z | |z.im| < ε}) (isOpen_lt (by fun_prop) continuous_const)
          fun z hz => lt_of_lt_of_le hz hε1) ⟨t, by simpa using hε, rfl⟩
        exact hne z hz hzC
      · have h2 : y ∈ Kᶜ := fun h => h.elim hyM hyc
        obtain ⟨z, hz, hzC⟩ := mem_closure_iff.1 hy _ hK.isOpen_compl.connectedComponentIn
          (mem_connectedComponentIn h2)
        rw [show C = connectedComponentIn Kᶜ z from connectedComponentIn_eq hzC,
          ← connectedComponentIn_eq hz]
        exact mem_connectedComponentIn h2
    have h2 : P.strip i (0 : ℝ) ∈ c i := P.range_core i hi hin ▸ mem_range_self 0
    exact hCK _ (h1 (disjoint_left.1 hd h2)) (Or.inr h2)

/-- The next strip meets the curve of a strip at the integers. -/
theorem strip_succ_mem_iff {i : ℕ} (hi : 1 ≤ i) (hin : i + 1 ≤ n) {u : ℝ} :
    P.strip (i + 1) u ∈ c i ↔ ∃ k : ℤ, u = k := by
  rw [← P.range_core i hi (by omega)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨-, z, a, b, -, -, h1, h2⟩ := P.overlap i (i + 1) hi (by omega) hin v u
      (by simpa using P.width_pos) (by simpa using P.width_pos) hv
    have h3 := congrArg Complex.im h1
    have h4 := congrArg Complex.re h2
    simp at h3 h4
    exact ⟨b, by rw [h4, ← h3, zero_add]⟩
  · rintro ⟨k, rfl⟩
    refine ⟨1 / 2, ?_⟩
    have h1 := P.cross i hi hin 0 (by simpa using P.width_pos) (by simpa using P.width_pos)
    have h2 := P.periodic (i + 1) 0 k
    simp only [zero_add, mul_zero, add_zero] at h1 h2
    simp [h1, h2]

/-- A strip meets the next curve at the half integers. -/
theorem strip_mem_succ_iff {i : ℕ} (hi : 1 ≤ i) (hin : i + 1 ≤ n) {u : ℝ} :
    P.strip i u ∈ c (i + 1) ↔ ∃ k : ℤ, u = 1 / 2 + k := by
  rw [← P.range_core (i + 1) (by omega) hin]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨-, z, a, b, -, -, h1, h2⟩ := P.overlap i (i + 1) hi (by omega) hin u v
      (by simpa using P.width_pos) (by simpa using P.width_pos) hv.symm
    have h3 := congrArg Complex.re h1
    have h4 := congrArg Complex.im h2
    simp at h3 h4
    exact ⟨a, by rw [h3, ← h4]; norm_num⟩
  · rintro ⟨k, rfl⟩
    refine ⟨0, ?_⟩
    have h1 := P.cross i hi hin 0 (by simpa using P.width_pos) (by simpa using P.width_pos)
    have h2 := P.periodic i (1 / 2) k
    simp only [mul_zero, add_zero] at h1
    show P.strip (i + 1) ((0 : ℝ) : ℂ) = _
    push_cast
    rw [h1, h2]

/-- The points of a strip on a set that meets its curve in one point. -/
theorem strip_mem_iff_of_inter {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) {A : Set S} {s u : ℝ}
    (hA : A ∩ c i = {P.strip i s}) : P.strip i u ∈ A ↔ ∃ k : ℤ, u = s + k := by
  constructor
  · intro h
    have h1 : P.strip i u ∈ A ∩ c i := ⟨h, P.range_core i hi hin ▸ mem_range_self u⟩
    rw [hA] at h1
    obtain ⟨k, hk⟩ := P.injective_mod i s u (by simp) (by simp) h1.symm
    exact ⟨k, by exact_mod_cast hk⟩
  · rintro ⟨k, rfl⟩
    have h1 := P.periodic i s k
    push_cast
    rw [h1]
    exact (hA.symm ▸ mem_singleton _ : P.strip i s ∈ A ∩ c i).1

/-- A component that contains the upper side of a curve contains the next curve from their crossing
on, up to where it leaves the open set. -/
theorem strip_succ_mem {i : ℕ} (hi : 1 ≤ i) (hin : i + 1 ≤ n) {U : Set S} {x : S}
    (hC : ∃ ε > 0, ∀ z : ℂ, 0 < z.im → z.im < ε → P.strip i z ∈ connectedComponentIn U x)
    {v : ℝ} (hv : ∀ u ∈ Ioo 0 v, P.strip (i + 1) u ∈ U) :
    ∀ u ∈ Ioo 0 v, P.strip (i + 1) u ∈ connectedComponentIn U x := by
  obtain ⟨ε, hε, hC⟩ := hC
  intro u hu
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min (lt_min hε P.width_pos) (hu.1.trans hu.2))
  rw [lt_min_iff, lt_min_iff] at hs'
  have h1 : P.strip (i + 1) s ∈ connectedComponentIn U x := by
    rw [P.cross i hi hin s (by simpa [abs_of_pos hs] using hs'.1.2) (by simpa using P.width_pos)]
    exact hC _ (by simpa) (by simpa using hs'.1.1)
  rw [connectedComponentIn_eq h1]
  have h2 : IsPreconnected ((fun u : ℝ => P.strip (i + 1) u) '' Ioo 0 v) :=
    isPreconnected_Ioo.image _ ((P.continuous _).comp Complex.continuous_ofReal).continuousOn
  exact h2.subset_connectedComponentIn ⟨s, ⟨hs, hs'.2⟩, rfl⟩ (by
    rintro _ ⟨w, hw, rfl⟩
    exact hv w hw) ⟨u, hu, rfl⟩

/-- A component that contains the upper side of a curve contains the previous curve up to their
crossing, from where it entered the open set. -/
theorem strip_pred_mem {i : ℕ} (hi : 1 ≤ i) (hin : i + 1 ≤ n) {U : Set S} {x : S}
    (hC : ∃ ε > 0, ∀ z : ℂ, 0 < z.im → z.im < ε → P.strip (i + 1) z ∈ connectedComponentIn U x)
    {v : ℝ} (hv : ∀ u ∈ Ioo v (1 / 2), P.strip i u ∈ U) :
    ∀ u ∈ Ioo v (1 / 2), P.strip i u ∈ connectedComponentIn U x := by
  obtain ⟨ε, hε, hC⟩ := hC
  intro u hu
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min (lt_min hε P.width_pos)
    (sub_pos.2 (hu.1.trans hu.2)))
  rw [lt_min_iff, lt_min_iff] at hs'
  have h1 : P.strip i (1 / 2 - s : ℝ) ∈ connectedComponentIn U x := by
    have h2 := hC (Complex.I * s) (by simpa) (by simpa using hs'.1.1)
    rw [P.cross i hi hin _ (by simpa using P.width_pos)
      (by simpa [abs_of_pos hs] using hs'.1.2), ← mul_assoc, Complex.I_mul_I] at h2
    convert h2 using 2
    push_cast
    ring
  rw [connectedComponentIn_eq h1]
  have h2 : IsPreconnected ((fun u : ℝ => P.strip i u) '' Ioo v (1 / 2)) :=
    isPreconnected_Ioo.image _ ((P.continuous _).comp Complex.continuous_ofReal).continuousOn
  exact h2.subset_connectedComponentIn ⟨1 / 2 - s, ⟨by linarith, by linarith⟩, rfl⟩ (by
    rintro _ ⟨w, hw, rfl⟩
    exact hv w hw) ⟨u, hu, rfl⟩

end ChainPlumbing

end Surface
