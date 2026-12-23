import Canon.Lemmas.Port.Topology.DegreeObstruction
import Canon.Lemmas.Port.Topology.LoopWinding
import Canon.Lemmas.Port.Topology.Plane.LogBranch
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.UrysohnsLemma
/-!
# Separation of the plane by compact sets

Eilenberg's criterion: two points are in one component of the complement of a compact set `K`
exactly when the quotient of their distance functions `z - a` and `z - b` has a continuous logarithm
on `K`. We deduce both theorems of Janiszewski: two compact sets with connected intersection,
neither of which separates two points, do not separate them together, and two compact sets sharing
two connected subsets through separated parts of their intersection disconnect the plane.
-/

noncomputable section

open Complex Set Filter Metric Bornology
open scoped Topology Real

namespace Port

variable {K U : Set ℂ} {a b z : ℂ}

/-- The inverse of a point of positive real part lies in the slit plane. -/
lemma inv_mem_slitPlane_of_re_pos (h : 0 < z.re) : z⁻¹ ∈ slitPlane :=
  Or.inl (by
    rw [inv_re]
    exact div_pos h (normSq_pos.2 fun h0 ↦ by simp [h0] at h))

/-- A component of an open set is relatively closed in it. -/
lemma closure_connectedComponentIn_inter_subset (hU : IsOpen U) (z : ℂ) :
    closure (connectedComponentIn U z) ∩ U ⊆ connectedComponentIn U z := fun x ⟨hx, hxU⟩ ↦ by
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx _ hU.connectedComponentIn
    (mem_connectedComponentIn hxU)
  rw [connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hxU

/-- The frontier of a component of an open set lies outside the set. -/
lemma frontier_connectedComponentIn_subset_compl (hU : IsOpen U) (z : ℂ) :
    frontier (connectedComponentIn U z) ⊆ Uᶜ := fun x hx hxU ↦ by
  rw [hU.connectedComponentIn.frontier_eq] at hx
  exact hx.2 (closure_connectedComponentIn_inter_subset hU z ⟨hx.1, hxU⟩)

/-- The complement of a closed disc is preconnected. -/
lemma isPreconnected_compl_closedBall (c : ℂ) (R : ℝ) : IsPreconnected (closedBall c R)ᶜ := by
  rcases lt_or_ge R 0 with hR | hR
  · simpa [closedBall_eq_empty.2 hR] using isPreconnected_univ
  have h : (closedBall c R)ᶜ =
      (fun p : ℝ × ℂ ↦ c + p.1 • p.2) '' (Ioi R ×ˢ sphere (0 : ℂ) 1) := by
    ext x
    constructor
    · intro hx
      have hd : R < ‖x - c‖ := by simpa [dist_eq_norm] using hx
      have hpos : 0 < ‖x - c‖ := hR.trans_lt hd
      refine ⟨(‖x - c‖, ‖x - c‖⁻¹ • (x - c)), ⟨hd, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      · simp only [smul_inv_smul₀ hpos.ne', add_sub_cancel]
    · rintro ⟨⟨r, v⟩, ⟨hr : R < r, hv⟩, rfl⟩
      simpa [dist_eq_norm, mem_sphere_zero_iff_norm.1 hv, abs_of_pos (hR.trans_lt hr)] using hr
  rw [h]
  refine (isPreconnected_Ioi.prod ?_).image _ (by fun_prop)
  exact isPreconnected_sphere (by simp [rank_real_complex]) 0 1

/-- An unbounded component of the complement contains the outside of a large disc. -/
lemma compl_closedBall_subset_of_not_isBounded {R : ℝ} (hK : K ⊆ closedBall 0 R)
    (h : ¬ IsBounded (connectedComponentIn Kᶜ z)) :
    (closedBall 0 R)ᶜ ⊆ connectedComponentIn Kᶜ z := by
  obtain ⟨x, hx, hxR⟩ := not_subset.1 fun hs ↦ h (isBounded_closedBall.subset hs)
  rw [connectedComponentIn_eq hx]
  exact (isPreconnected_compl_closedBall 0 R).subset_connectedComponentIn hxR
    (compl_subset_compl.2 hK)

/-- A bounded set has at most one unbounded complementary component. -/
lemma connectedComponentIn_eq_of_not_isBounded (hK : IsBounded K)
    (ha : ¬ IsBounded (connectedComponentIn Kᶜ a))
    (hb : ¬ IsBounded (connectedComponentIn Kᶜ b)) :
    connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  obtain ⟨x, hx⟩ : ((closedBall 0 R : Set ℂ)ᶜ).Nonempty := by
    rw [nonempty_compl]
    exact fun h ↦ NormedSpace.unbounded_univ ℝ ℂ (h ▸ isBounded_closedBall)
  rw [connectedComponentIn_eq (compl_closedBall_subset_of_not_isBounded hR ha hx),
    connectedComponentIn_eq (compl_closedBall_subset_of_not_isBounded hR hb hx)]

/-- **Eilenberg's criterion**, first half: a logarithm of `(z - a) / (z - b)` on `K` puts `a` and
`b` in one component of the complement of `K`. -/
theorem connectedComponentIn_eq_of_hasLogOn (hK : IsCompact K) (ha : a ∈ Kᶜ) (hb : b ∈ Kᶜ)
    (h : HasLogOn (fun z ↦ (z - a) / (z - b)) K) :
    connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b := by
  by_contra hne
  wlog hbd : IsBounded (connectedComponentIn Kᶜ a) generalizing a b
  · refine this hb ha ?_ (Ne.symm hne) (by_contra fun h' ↦
      hne (connectedComponentIn_eq_of_not_isBounded hK.isBounded hbd h'))
    obtain ⟨θ, hθ, e⟩ := h
    exact ⟨fun x ↦ -θ x, hθ.neg, fun x hx ↦ by rw [Complex.exp_neg, e x hx, inv_div]⟩
  classical
  obtain ⟨θ, hθ, e⟩ := h
  obtain ⟨Θ, hΘ⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    ⟨fun x : K ↦ θ x, continuousOn_iff_continuous_domRestrict.1 hθ⟩
  set W := connectedComponentIn Kᶜ a with hW
  have hWo : IsOpen W := hK.isClosed.isOpen_compl.connectedComponentIn
  have hfr : frontier (closure W) ⊆ K := frontier_closure_subset.trans <| by
    simpa using frontier_connectedComponentIn_subset_compl hK.isClosed.isOpen_compl a
  have haW : a ∈ W := mem_connectedComponentIn ha
  have hbW : b ∉ closure W := fun h' ↦ hne (connectedComponentIn_eq
    (closure_connectedComponentIn_inter_subset hK.isClosed.isOpen_compl a ⟨h', hb⟩))
  let G : ℂ → ℂ := (closure W).piecewise (fun z ↦ exp (Θ z) * (z - b)) fun z ↦ z - a
  have hG : Continuous G := by
    refine Continuous.piecewise (fun x hx ↦ ?_) (by fun_prop) (by fun_prop)
    have hxK := hfr hx
    have hxb : x - b ≠ 0 := sub_ne_zero.2 fun h' ↦ hb (h' ▸ hxK)
    have : Θ x = θ x := DFunLike.congr_fun hΘ ⟨x, hxK⟩
    rw [this, e x hxK, div_mul_cancel₀ _ hxb]
  have hG0 : ∀ x, G x ≠ 0 := fun x ↦ by
    by_cases hx : x ∈ closure W
    · simp only [G, piecewise_eq_of_mem _ _ _ hx]
      exact mul_ne_zero (exp_ne_zero _) (sub_ne_zero.2 fun h' ↦ hbW (h' ▸ hx))
    · simp only [G, piecewise_eq_of_notMem _ _ _ hx]
      exact sub_ne_zero.2 fun h' ↦ hx (h' ▸ subset_closure haW)
  obtain ⟨x, hx⟩ := exists_eq_zero_of_eventually_eq_id (G := fun x ↦ G (x + a))
    (hG.comp (by fun_prop)) (by
      have hc : IsCompact ((fun x ↦ x - a) '' closure W) :=
        hbd.isCompact_closure.image (by fun_prop)
      filter_upwards [hc.compl_mem_cocompact] with x hx
      have hx' : x + a ∉ closure W := fun h' ↦ hx ⟨x + a, h', by simp⟩
      simp [G, piecewise_eq_of_notMem _ _ _ hx'])
  exact hG0 _ hx

/-- **Eilenberg's criterion**, second half. -/
theorem hasLogOn_div_of_mem_connectedComponentIn (hK : IsClosed K)
    (hab : a ∈ connectedComponentIn Kᶜ b) : HasLogOn (fun z ↦ (z - a) / (z - b)) K := by
  have hb : b ∈ Kᶜ := connectedComponentIn_nonempty_iff.1 ⟨a, hab⟩
  obtain ⟨γ, hγ⟩ := ((hK.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected).1
    (isConnected_connectedComponentIn_iff.2 hb)).joinedIn _ (mem_connectedComponentIn hb) _ hab
  have hγK : ∀ t, ∀ x ∈ K, x - γ.extend t ≠ 0 := fun t x hx ↦ sub_ne_zero.2 fun h ↦ by
    obtain ⟨s, hs⟩ : γ.extend t ∈ range γ := γ.extend_range ▸ mem_range_self t
    exact connectedComponentIn_subset _ _ (hγ s) (hs.trans h.symm ▸ hx)
  have hne : ∀ x ∈ K, x - b ≠ 0 := fun x hx ↦ by simpa using hγK 0 x hx
  have := hasLogOn_of_homotopy (S := K) (fun p : ℝ × ℂ ↦ (p.2 - γ.extend p.1) / (p.2 - b))
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ hne _ hp.2)
    (fun t _ x hx ↦ div_ne_zero (hγK t x hx) (hne x hx))
    ⟨fun _ ↦ 0, continuousOn_const, fun x hx ↦ by simp [div_self (hne x hx)]⟩
  simpa using this

/-- **Janiszewski's first theorem**: compact sets with connected intersection, neither of which
separates two points, do not separate them together. -/
theorem mem_connectedComponentIn_compl_union {K L : Set ℂ} (hK : IsCompact K) (hL : IsCompact L)
    (hI : IsPreconnected (K ∩ L)) (ha : a ∈ connectedComponentIn Kᶜ b)
    (ha' : a ∈ connectedComponentIn Lᶜ b) : a ∈ connectedComponentIn (K ∪ L)ᶜ b := by
  have hb : b ∈ (K ∪ L)ᶜ := by
    rw [compl_union]
    exact ⟨connectedComponentIn_nonempty_iff.1 ⟨a, ha⟩,
      connectedComponentIn_nonempty_iff.1 ⟨a, ha'⟩⟩
  have ha'' : a ∈ (K ∪ L)ᶜ := by
    rw [compl_union]
    exact ⟨connectedComponentIn_subset _ _ ha, connectedComponentIn_subset _ _ ha'⟩
  rw [← connectedComponentIn_eq_of_hasLogOn (hK.union hL) ha'' hb
    ((hasLogOn_div_of_mem_connectedComponentIn hK.isClosed ha).union_of_isClosed
      (hasLogOn_div_of_mem_connectedComponentIn hL.isClosed ha') hK.isClosed hL.isClosed hI)]
  exact mem_connectedComponentIn ha''

/-- For separated compact sets through `p` and `m`, `(z - p) / (z - m)` has no continuous logarithm
on their complement. -/
lemma not_hasLogOn_div_compl {P M : Set ℂ} (hP : IsCompact P) (hM : IsCompact M)
    (hd : Disjoint P M) {p m : ℂ} (hp : p ∈ P) (hm : m ∈ M) :
    ¬ HasLogOn (fun z ↦ (z - p) / (z - m)) (P ∪ M)ᶜ := by
  classical
  rintro ⟨θ, hθ, e⟩
  obtain ⟨R, hR⟩ := (hP.union hM).isBounded.subset_ball 0
  obtain ⟨χ, hχP, hχt, -, -⟩ := exists_continuous_one_zero_of_isCompact hP
    (hM.isClosed.union (isOpen_ball : IsOpen (ball (0 : ℂ) R)).isClosed_compl)
    (disjoint_union_right.2 ⟨hd, disjoint_compl_right_iff_subset.2
      (subset_union_left.trans hR)⟩)
  let ψ : ℂ → ℝ := fun z ↦ max 0 (min 1 (3 * χ z - 1))
  have hψ1 : ∀ z, 2 / 3 < χ z → ψ z = 1 := fun z hz ↦ by
    simp only [ψ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hψ0 : ∀ z, χ z < 1 / 3 → ψ z = 0 := fun z hz ↦ by
    simp only [ψ]; rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
  have hχP' : ∀ z ∈ P, 2 / 3 < χ z := fun z hz ↦ by rw [hχP hz]; norm_num
  have hχM : ∀ z ∈ M, χ z < 1 / 3 := fun z hz ↦ by rw [hχt (Or.inl hz)]; norm_num
  have hpm : p ≠ m := fun h ↦ disjoint_left.1 hd hp (h ▸ hm)
  let H : ℂ → ℂ := fun z ↦ if ψ z = 1 then 1 else
    if z ∈ M then (z - m) / (z - p) else exp (ψ z * θ z) * ((z - m) / (z - p))
  have hH1 : ∀ z, 2 / 3 < χ z → H z = 1 := fun z hz ↦ if_pos (hψ1 z hz)
  have hH0 : ∀ z, χ z < 1 / 3 → H z = (z - m) / (z - p) := fun z hz ↦ by
    simp [H, hψ0 z hz]
  have hHmid : ∀ z ∈ (P ∪ M)ᶜ, H z = exp (ψ z * θ z) * ((z - m) / (z - p)) := fun z hz ↦ by
    simp only [H, if_neg (fun h ↦ hz (Or.inr h))]
    split_ifs with h
    · have hzp : z - p ≠ 0 := sub_ne_zero.2 fun h' ↦ hz (Or.inl (h' ▸ hp))
      have hzm : z - m ≠ 0 := sub_ne_zero.2 fun h' ↦ hz (Or.inr (h' ▸ hm))
      rw [h, ofReal_one, one_mul, e z hz]
      field_simp
    · rfl
  have hHne : ∀ z, z ≠ m → H z ≠ 0 := fun z hz ↦ by
    simp only [H]
    split_ifs with h h' <;>
      first
        | exact one_ne_zero
        | exact div_ne_zero (sub_ne_zero.2 hz) (sub_ne_zero.2 fun hzp ↦
            h (hψ1 z (hχP' z (hzp ▸ hp))))
        | exact mul_ne_zero (exp_ne_zero _) (div_ne_zero (sub_ne_zero.2 hz) (sub_ne_zero.2
            fun hzp ↦ h (hψ1 z (hχP' z (hzp ▸ hp)))))
  have hH : Continuous H := continuous_iff_continuousAt.2 fun z ↦ by
    by_cases h1 : 2 / 3 < χ z
    · exact continuousAt_const.congr
        ((χ.continuous.continuousAt.eventually_const_lt h1).mono fun w hw ↦ (hH1 w hw).symm)
    by_cases h0 : χ z < 1 / 3
    · have hzp : z - p ≠ 0 := sub_ne_zero.2 fun h ↦ h1 (hχP' z (h ▸ hp))
      have hc : ContinuousAt (fun w ↦ (w - m) / (w - p)) z :=
        ContinuousAt.div (by fun_prop) (by fun_prop) hzp
      exact hc.congr
        ((χ.continuous.continuousAt.eventually_lt_const h0).mono fun w hw ↦ (hH0 w hw).symm)
    have hz : z ∈ (P ∪ M)ᶜ := by
      rintro (h | h)
      exacts [h1 (hχP' z h), h0 (hχM z h)]
    have hzp : z - p ≠ 0 := sub_ne_zero.2 fun h ↦ h1 (hχP' z (h ▸ hp))
    have hopen : IsOpen (P ∪ M)ᶜ := (hP.union hM).isClosed.isOpen_compl
    refine ContinuousAt.congr ?_ 
      (eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦ (hHmid w hw).symm)
    have : ContinuousAt θ z := hθ.continuousAt (hopen.mem_nhds hz)
    exact ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) hzp)
  -- small circles about `m` wind once, large ones not at all
  have hd' : 0 < ‖m - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hpm.symm)
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.1
    (χ.continuous.continuousAt.eventually_lt_const (hχM m hm))
  set r₀ := min (ε / 2) (‖m - p‖ / 2) with hr₀
  set R₁ := max (R + ‖m‖) (‖p - m‖ + 1) with hR₁
  have hr₀pos : 0 < r₀ := lt_min (by linarith) (by linarith)
  have hR₁pos : 0 < R₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let e₁ : ℝ → ℂ := fun t ↦ exp (0 + t * ((1 : ℤ) * (2 * π * I)))
  have he₁ : ∀ t, ‖e₁ t‖ = 1 := fun t ↦ by simp [e₁, norm_exp]
  have he₁p : Function.Periodic e₁ 1 := fun t ↦ by
    simp only [e₁, ofReal_add, ofReal_one, Int.cast_one, one_mul, zero_add, add_mul, exp_add,
      exp_two_pi_mul_I, mul_one]
  let r : ℝ → ℝ := fun s ↦ (1 - max 0 (min 1 s)) * r₀ + max 0 (min 1 s) * R₁
  have hr : ∀ s, 0 < r s := fun s ↦ by
    rcases eq_or_lt_of_le (le_max_left 0 (min 1 s)) with h | h
    · simp [r, ← h, hr₀pos]
    · have : 0 ≤ 1 - max 0 (min 1 s) := by
        linarith [max_le zero_le_one (min_le_left 1 s)]
      have : 0 ≤ (1 - max 0 (min 1 s)) * r₀ := by positivity
      simp only [r]; linarith [mul_pos h hR₁pos]
  let F : ℝ → ℝ → ℂ := fun s t ↦ H (m + r s * e₁ t)
  have hFne : ∀ s t, F s t ≠ 0 := fun s t ↦ hHne _ fun h ↦ by
    have := he₁ t
    simp [(hr s).ne'] at h
    simp [h] at this
  have h0 : HasLogShift (F 0) 1 := by
    have hu : ∀ t, ‖r₀ * e₁ t / (m - p)‖ < 1 := fun t ↦ by
      rw [norm_div, norm_mul, he₁, norm_real, Real.norm_of_nonneg hr₀pos.le, mul_one,
        div_lt_one hd']
      linarith [min_le_right (ε / 2) (‖m - p‖ / 2)]
    have hs : ∀ t, (1 + r₀ * e₁ t / (m - p))⁻¹ ∈ slitPlane := fun t ↦ by
      refine inv_mem_slitPlane_of_re_pos ?_
      have := abs_re_le_norm (r₀ * e₁ t / (m - p))
      simp only [add_re, one_re]
      linarith [abs_le.1 this, hu t]
    have hshift := ((hasLogShift_exp 0 1).mul_slitPlane
      ((by fun_prop : Continuous fun t ↦ 1 + r₀ * e₁ t / (m - p)).inv₀ fun t h ↦
        slitPlane_ne_zero (hs t) (by simp [h]))
      (fun t ↦ by simp [he₁p t]) hs).const_mul
      (div_ne_zero (ofReal_ne_zero.2 hr₀pos.ne') (sub_ne_zero.2 hpm.symm) : (r₀ : ℂ) / (m - p) ≠ 0)
    convert hshift using 2 with t
    have hball : dist (m + r₀ * e₁ t) m < ε := by
      simp [dist_eq_norm, he₁, abs_of_pos hr₀pos]
      linarith [min_le_left (ε / 2) (‖m - p‖ / 2)]
    have hmp := sub_ne_zero.2 hpm.symm
    have hne : 1 + r₀ * e₁ t / (m - p) ≠ 0 := fun h ↦ slitPlane_ne_zero (hs t) (by rw [h, inv_zero])
    simp only [F, r, min_eq_right (zero_le_one (α := ℝ)), max_self, sub_zero, one_mul, zero_mul,
      add_zero, hH0 _ (hεball hball), Pi.inv_apply]
    have hden : m - p + r₀ * e₁ t ≠ 0 := fun h ↦ hne (by rw [one_add_div hmp, h, zero_div])
    rw [one_add_div hmp, inv_div, add_sub_cancel_left,
      show m + r₀ * e₁ t - p = m - p + r₀ * e₁ t by ring]
    simp only [e₁]
    field_simp
  have h1 : HasLogShift (F 1) 0 := by
    refine hasLogShift_of_mem_slitPlane (hH.comp (by fun_prop)) (fun t ↦ by simp [F, he₁p t])
      fun t ↦ ?_
    have hout : m + R₁ * e₁ t ∈ (ball (0 : ℂ) R)ᶜ := by
      have := norm_sub_norm_le (R₁ * e₁ t) (-m)
      simp [he₁, abs_of_pos hR₁pos, sub_neg_eq_add] at this ⊢
      rw [add_comm]
      linarith [le_max_left (R + ‖m‖) (‖p - m‖ + 1)]
    have hzp : (R₁ : ℂ) * e₁ t ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.2 hR₁pos.ne') (exp_ne_zero _)
    have hu : ‖(p - m) / (R₁ * e₁ t)‖ < 1 := by
      rw [norm_div, norm_mul, he₁, norm_real, Real.norm_of_nonneg hR₁pos.le, mul_one,
        div_lt_one hR₁pos]
      linarith [le_max_right (R + ‖m‖) (‖p - m‖ + 1)]
    simp only [F, r, min_self, max_eq_right (zero_le_one (α := ℝ)), sub_self, zero_mul, one_mul,
      zero_add, hH0 _ (by rw [hχt (Or.inr hout)]; norm_num)]
    have : (m + R₁ * e₁ t - m) / (m + R₁ * e₁ t - p) = (1 - (p - m) / (R₁ * e₁ t))⁻¹ := by
      rw [one_sub_div hzp, inv_div, add_sub_cancel_left]
      congr 1
      ring
    rw [this]
    refine inv_mem_slitPlane_of_re_pos ?_
    simp only [sub_re, one_re]
    linarith [abs_le.1 (abs_re_le_norm ((p - m) / (R₁ * e₁ t)))]
  have := (hasLogShift_of_homotopy (F := F) (hH.comp (by fun_prop))
    (fun s t ↦ by simp [F, he₁p t]) hFne h0 1).unique h1
  norm_num at this

/-- **Janiszewski's second theorem**: if two compact sets contain connected sets joining two
separated parts of their intersection, their union disconnects the plane. -/
theorem not_isPreconnected_compl_union {A B P M : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (hP : IsClosed P) (hM : IsClosed M) (hI : A ∩ B = P ∪ M) (hd : Disjoint P M) {p m : ℂ}
    (hp : p ∈ P) (hm : m ∈ M) {S T : Set ℂ} (hS : IsPreconnected S) (hSA : S ⊆ A) (hpS : p ∈ S)
    (hmS : m ∈ S) (hT : IsPreconnected T) (hTB : T ⊆ B) (hpT : p ∈ T) (hmT : m ∈ T) :
    ¬ IsPreconnected (A ∪ B)ᶜ := fun hc ↦ by
  have key : ∀ {A S : Set ℂ}, IsCompact A → IsPreconnected S → S ⊆ A → p ∈ S → m ∈ S →
      HasLogOn (fun z ↦ (z - p) / (z - m)) Aᶜ := fun hA hS hSA hp hm ↦
    hasLogOn_of_forall_isCompact hA.isClosed.isOpen_compl fun L hL hLA ↦
      hasLogOn_div_of_mem_connectedComponentIn hL.isClosed
        (hS.subset_connectedComponentIn hm (hSA.trans (subset_compl_comm.1 hLA)) hp)
  have hPc : IsCompact P := hA.of_isClosed_subset hP fun x hx ↦
    (hI.ge (Or.inl hx) : x ∈ A ∩ B).1
  have hMc : IsCompact M := hA.of_isClosed_subset hM fun x hx ↦
    (hI.ge (Or.inr hx) : x ∈ A ∩ B).1
  refine not_hasLogOn_div_compl hPc hMc hd hp hm ?_
  rw [← hI, compl_inter]
  exact (key hA hS hSA hpS hmS).union_of_isOpen (key hB hT hTB hpT hmT)
    hA.isClosed.isOpen_compl hB.isClosed.isOpen_compl (by rwa [← compl_union])

end Port

end
