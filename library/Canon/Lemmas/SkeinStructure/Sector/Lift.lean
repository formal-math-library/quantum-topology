/-
The lift to the angular cover of a map of space that fixes an axis.
-/
import Canon.Lemmas.SkeinStructure.Sector.Radial
import Canon.Lemmas.SkeinStructure.Sector.SheetLift
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Lifting a map round an axis

An open partial homeomorphism `G` of `ℂ × ℝ` that fixes the axis pointwise lifts to the triples
`(log r, θ, y)`; the full turn goes to plus or minus a full turn, and composing with a reflection
makes the sign plus.  When `G` moves the half plane `θ = 0` off itself the lift can be chosen to
put this sheet between two neighbouring sheets, and in a slow radial coordinate it moves `v` and
`y` arbitrarily little near the axis.

## Main result

* `SkeinStructure.exists_sheetLift`: the `SheetLift` of such a map.
-/

noncomputable section

open Set Metric
open scoped Real

namespace SkeinStructure

/-- The point `k` full turns above the origin in the space of triples. -/
private def turns (k : ℤ) : ℝ × ℝ × ℝ := (0, (k : ℝ) * (2 * π), 0)

/-- The covering map in the logarithmic radial coordinate. -/
private abbrev logProj : ℝ × ℝ × ℝ → ℂ × ℝ := sheetProj (Homeomorph.refl ℝ)

/-- One turn is `2π` in the middle coordinate. -/
private theorem turns_one : turns 1 = (0, 2 * π, 0) := by simp [turns]

/-- Turns add. -/
private theorem turns_add (j k : ℤ) : turns (j + k) = turns j + turns k := by
  simp [turns, add_mul]

/-- No turn is the zero translation. -/
private theorem turns_zero : turns 0 = 0 := by simp [turns]

/-- Different numbers of turns give different translations. -/
private theorem turns_injective : Function.Injective turns := fun j k h => by
  simpa [turns, Real.pi_ne_zero] using h

/-- A strip is invariant under turns. -/
private theorem add_turns_mem {a η : ℝ} {x : ℝ × ℝ × ℝ} (hx : x ∈ sheetStrip a η) (k : ℤ) :
    x + turns k ∈ sheetStrip a η := by
  simpa [sheetStrip, turns] using hx

/-- A strip is a product of intervals. -/
private theorem sheetStrip_eq_prod (a η : ℝ) :
    sheetStrip a η = Iio a ×ˢ (univ ×ˢ Ioo (-η) η) := by
  ext x
  simp [sheetStrip, abs_lt]

/-- A strip is preconnected. -/
private theorem isPreconnected_sheetStrip (a η : ℝ) : IsPreconnected (sheetStrip a η) := by
  rw [sheetStrip_eq_prod]
  exact isPreconnected_Iio.prod (isPreconnected_univ.prod isPreconnected_Ioo)

/-- A strip is simply connected. -/
private theorem isSimplyConnected_sheetStrip (a : ℝ) {η : ℝ} (hη : 0 < η) :
    IsSimplyConnected (sheetStrip a η) := by
  rw [sheetStrip_eq_prod]
  have := ((convex_Iio (𝕜 := ℝ) a).prod (convex_univ.prod (convex_Ioo (-η) η))).contractibleSpace
    (⟨(a - 1, 0, 0), by simp, mem_univ _, by simp [hη]⟩ :
      (Iio a ×ˢ ((univ : Set ℝ) ×ˢ Ioo (-η) η)).Nonempty)
  exact SimplyConnectedSpace.ofContractible _

/-- The covering map sends the first coordinate to the logarithm of the norm. -/
private theorem norm_logProj (x : ℝ × ℝ × ℝ) : ‖(logProj x).1‖ = Real.exp x.1 := by
  simp [sheetProj, Complex.norm_exp]

/-- The covering map misses the axis. -/
private theorem logProj_ne_zero (x : ℝ × ℝ × ℝ) : (logProj x).1 ≠ 0 :=
  Complex.exp_ne_zero _

/-- The covering map is continuous. -/
private theorem continuous_logProj : Continuous logProj := by
  show Continuous fun x : ℝ × ℝ × ℝ =>
    (Complex.exp ((x.1 : ℂ) + (x.2.1 : ℂ) * Complex.I), x.2.2)
  fun_prop

/-- The covering map is invariant under turns. -/
private theorem logProj_add_turns (x : ℝ × ℝ × ℝ) (k : ℤ) :
    logProj (x + turns k) = logProj x := by
  refine Prod.ext ?_ (by simp [logProj, sheetProj, turns])
  simp only [logProj, sheetProj, Homeomorph.refl_symm, Homeomorph.refl_apply, id]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by simp [turns]; ring⟩

/-- The strip of a radius maps into the balls at least as large. -/
private theorem logProj_mem_ball {δ r : ℝ} {x : ℝ × ℝ × ℝ} (hr : r ≤ δ)
    (hx : x ∈ sheetStrip (Real.log r) r) (hr₀ : 0 < r) : logProj x ∈ ball (0 : ℂ × ℝ) δ := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, norm_logProj]
  exact ⟨((Real.lt_log_iff_exp_lt hr₀).1 hx.1).trans_le hr, hx.2.trans_le hr⟩

/-- A point mapped into a ball lies in the strip of its radius. -/
private theorem mem_sheetStrip_of_logProj {r : ℝ} {x : ℝ × ℝ × ℝ} (hr : 0 < r)
    (hx : logProj x ∈ ball (0 : ℂ × ℝ) r) : x ∈ sheetStrip (Real.log r) r := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, norm_logProj] at hx
  exact ⟨(Real.lt_log_iff_exp_lt hr).2 hx.1, hx.2⟩

/-- Two continuous lifts of one map differ by a whole number of turns. -/
private theorem exists_eq_add_turns {S : Set (ℝ × ℝ × ℝ)} (hS : IsPreconnected S)
    {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (h : ∀ x ∈ S, logProj (f x) = logProj (g x)) :
    ∃ k : ℤ, ∀ x ∈ S, f x = g x + turns k := by
  have hpt : ∀ x ∈ S, ∃ k : ℤ, f x = g x + turns k := fun x hx => by
    have h₁ := congrArg Prod.fst (h x hx)
    have h₂ := congrArg Prod.snd (h x hx)
    simp only [logProj, sheetProj, Homeomorph.refl_symm, Homeomorph.refl_apply, id] at h₁ h₂
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h₁
    refine ⟨k, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simpa [turns] using congrArg Complex.re hk
    · simpa [turns] using congrArg Complex.im hk
    · simpa [turns] using h₂
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  obtain ⟨k₀, hk₀⟩ := hpt x₀ hx₀
  refine ⟨k₀, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := hpt x hx
  suffices k = k₀ by rwa [this] at hk
  let φ : ℝ × ℝ × ℝ → ℝ := fun y => ((f y).2.1 - (g y).2.1) / (2 * π)
  have hφc : ContinuousOn φ S := by fun_prop
  have hφ : ∀ y (j : ℤ), f y = g y + turns j → φ y = j := fun y j hj => by
    simp [φ, hj, turns, Real.pi_ne_zero]
  by_contra hne
  wlog hlt : k < k₀ generalizing x x₀ k k₀ with H
  · exact H x hx k hk x₀ hx₀ k₀ hk₀ (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hmem : (k : ℝ) + 1 / 2 ∈ Icc (φ x) (φ x₀) := by
    rw [hφ x k hk, hφ x₀ k₀ hk₀]
    have : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast hlt
    constructor <;> linarith
  obtain ⟨y, hy, hyv⟩ := hS.intermediate_value hx hx₀ hφc hmem
  obtain ⟨j, hj⟩ := hpt y hy
  rw [hφ y j hj] at hyv
  have h₁ : (2 * j : ℤ) = 2 * k + 1 := by
    exact_mod_cast show (2 * j : ℝ) = 2 * k + 1 by linarith
  omega

/-- A map that avoids the axis has a lift, which commutes with turns up to a degree. -/
private theorem exists_lift {f : ℂ × ℝ → ℂ × ℝ} {a η : ℝ} (hη : 0 < η)
    (hc : ContinuousOn (fun x => f (logProj x)) (sheetStrip a η))
    (hne : ∀ x ∈ sheetStrip a η, (f (logProj x)).1 ≠ 0) :
    ∃ (m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (d : ℤ), ContinuousOn m (sheetStrip a η) ∧
      (∀ x ∈ sheetStrip a η, logProj (m x) = f (logProj x)) ∧
      ∀ x ∈ sheetStrip a η, ∀ k, m (x + turns k) = m x + turns (d * k) := by
  obtain ⟨l, hlc, hl⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (isSimplyConnected_sheetStrip a hη)
    (isOpen_sheetStrip a η) (g := fun x => (f (logProj x)).1) hc.fst
    (by rintro ⟨x, hx, hx0⟩; exact hne x hx hx0)
  let m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => ((l x).re, (l x).im, (f (logProj x)).2)
  have hm : ContinuousOn m (sheetStrip a η) :=
    (Complex.continuous_re.comp_continuousOn hlc).prodMk
      ((Complex.continuous_im.comp_continuousOn hlc).prodMk hc.snd)
  have hproj : ∀ x ∈ sheetStrip a η, logProj (m x) = f (logProj x) := fun x hx => by
    refine Prod.ext ?_ rfl
    simpa [m, logProj, sheetProj, Complex.re_add_im] using hl hx
  obtain ⟨d, hd⟩ := exists_eq_add_turns (isPreconnected_sheetStrip a η)
    (f := fun x => m (x + turns 1))
    (hm.comp (continuous_id.add continuous_const).continuousOn fun x hx => add_turns_mem hx 1) hm
    fun x hx => by rw [hproj _ (add_turns_mem hx 1), logProj_add_turns, hproj _ hx]
  refine ⟨m, d, hm, hproj, fun x hx k => ?_⟩
  induction k using Int.induction_on with
  | zero => simp [turns_zero]
  | succ i ih =>
    rw [turns_add, ← add_assoc, hd _ (add_turns_mem hx i), ih, add_assoc, ← turns_add, mul_add,
      mul_one]
  | pred i ih =>
    have h := hd _ (add_turns_mem hx (-(i : ℤ) - 1))
    simp only [add_assoc, ← turns_add, sub_add_cancel] at h
    rw [ih, eq_comm, ← eq_sub_iff_add_eq] at h
    rw [h, mul_sub, mul_one, sub_eq_iff_eq_add, add_assoc, ← turns_add, sub_add_cancel]

/-- The property of a pair of maps of triples of lifting a partial homeomorphism and its
inverse over a strip. -/
private structure IsLiftPair (G : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ)) (a η : ℝ) (d : ℤ)
    (m n : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  map : ContinuousOn m (sheetStrip a η)
  inv : ContinuousOn n (sheetStrip a η)
  mapProj : ∀ x ∈ sheetStrip a η, logProj x ∈ G.source ∧ G (logProj x) = logProj (m x)
  invProj : ∀ x ∈ sheetStrip a η, logProj x ∈ G.target ∧ G.symm (logProj x) = logProj (n x)
  invMap : ∀ x ∈ sheetStrip a η, m x ∈ sheetStrip a η → n (m x) = x
  mapInv : ∀ x ∈ sheetStrip a η, n x ∈ sheetStrip a η → m (n x) = x
  mapTurn : ∀ x ∈ sheetStrip a η, ∀ k, m (x + turns k) = m x + turns (d * k)
  invTurn : ∀ x ∈ sheetStrip a η, ∀ k, n (x + turns k) = n x + turns (d * k)

variable {G : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ)}

/-- Round a fixed axis through the origin there is a ball in the source and in the target. -/
private theorem exists_ball_subset (h0 : (0 : ℂ × ℝ) ∈ G.source)
    (hG : ∀ y : ℝ, (0, y) ∈ G.source → G (0, y) = (0, y)) :
    G 0 = 0 ∧ G.symm 0 = 0 ∧ ∃ δ > 0, ball (0 : ℂ × ℝ) δ ⊆ G.source ∩ G.target := by
  have h : G 0 = 0 := hG 0 h0
  have h' : (0 : ℂ × ℝ) ∈ G.target := by simpa [h] using G.map_source h0
  refine ⟨h, ?_, Metric.isOpen_iff.1 (G.open_source.inter G.open_target) 0 ⟨h0, h'⟩⟩
  conv_lhs => rw [← h]
  exact G.left_inv h0

/-- A map and its inverse carry small balls round a common fixed origin into a given one. -/
private theorem exists_ball_maps (h0 : (0 : ℂ × ℝ) ∈ G.source)
    (hG : ∀ y : ℝ, (0, y) ∈ G.source → G (0, y) = (0, y)) {r : ℝ} (hr : 0 < r) :
    ∃ r' > 0, r' ≤ r ∧ ∀ p ∈ ball (0 : ℂ × ℝ) r',
      G p ∈ ball (0 : ℂ × ℝ) r ∧ G.symm p ∈ ball (0 : ℂ × ℝ) r := by
  obtain ⟨h, h', -⟩ := exists_ball_subset h0 hG
  have ht : (0 : ℂ × ℝ) ∈ G.target := by simpa [h] using G.map_source h0
  obtain ⟨s, hs, hs'⟩ := Metric.continuousAt_iff.1 (G.continuousAt h0) r hr
  obtain ⟨u, hu, hu'⟩ := Metric.continuousAt_iff.1 (G.continuousAt_symm ht) r hr
  rw [h] at hs'
  rw [h'] at hu'
  refine ⟨min r (min s u), lt_min hr (lt_min hs hu), min_le_left _ _, fun p hp => ?_⟩
  exact ⟨hs' (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))),
    hu' (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _)))⟩

/-- Lifts of `G` and of its inverse, over some strip, with a common degree of square one. -/
private theorem exists_isLiftPair (h0 : (0 : ℂ × ℝ) ∈ G.source)
    (hG : ∀ y : ℝ, (0, y) ∈ G.source → G (0, y) = (0, y)) :
    ∃ (a η : ℝ) (d : ℤ) (m n : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      0 < η ∧ (d = 1 ∨ d = -1) ∧ IsLiftPair G a η d m n := by
  obtain ⟨-, -, δ, hδ, hsub⟩ := exists_ball_subset h0 hG
  obtain ⟨r₂, hr₂, hr₂δ, h₂⟩ := exists_ball_maps h0 hG hδ
  obtain ⟨r₃, hr₃, hr₃₂, h₃⟩ := exists_ball_maps h0 hG hr₂
  obtain ⟨r₄, hr₄, hr₄₃, h₄⟩ := exists_ball_maps h0 hG hr₃
  have haxis : ∀ y : ℝ, ((0 : ℂ), y) ∈ ball (0 : ℂ × ℝ) δ →
      G (0, y) = (0, y) ∧ G.symm (0, y) = (0, y) := fun y hy => by
    have h := hG y (hsub hy).1
    refine ⟨h, ?_⟩
    conv_lhs => rw [← h]
    exact G.left_inv (hsub hy).1
  have hsmall : ∀ p ∈ ball (0 : ℂ × ℝ) r₂, p.1 ≠ 0 → (G p).1 ≠ 0 ∧ (G.symm p).1 ≠ 0 := by
    intro p hp hp0
    have hps := hsub (ball_subset_ball hr₂δ hp)
    refine ⟨fun h => hp0 ?_, fun h => hp0 ?_⟩
    · have he : G p = (0, (G p).2) := Prod.ext h rfl
      have hy := haxis _ (he ▸ (h₂ p hp).1)
      rw [← G.left_inv hps.1, he, hy.2]
    · have he : G.symm p = (0, (G.symm p).2) := Prod.ext h rfl
      have hy := haxis _ (he ▸ (h₂ p hp).2)
      rw [← G.right_inv hps.2, he, hy.1]
  have hball : ∀ x ∈ sheetStrip (Real.log r₂) r₂, logProj x ∈ ball (0 : ℂ × ℝ) r₂ :=
    fun x hx => logProj_mem_ball le_rfl hx hr₂
  obtain ⟨m, d, hmc, hm, hmt⟩ := exists_lift (f := G) (a := Real.log r₂) hr₂
    (G.continuousOn.comp continuous_logProj.continuousOn
      fun x hx => (hsub (ball_subset_ball hr₂δ (hball x hx))).1)
    fun x hx => (hsmall _ (hball x hx) (logProj_ne_zero x)).1
  obtain ⟨n, d', hnc, hn, hnt⟩ := exists_lift (f := G.symm) (a := Real.log r₂) hr₂
    (G.symm.continuousOn.comp continuous_logProj.continuousOn
      fun x hx => (hsub (ball_subset_ball hr₂δ (hball x hx))).2)
    fun x hx => (hsmall _ (hball x hx) (logProj_ne_zero x)).2
  have hlog : Real.log r₃ ≤ Real.log r₂ := Real.log_le_log hr₃ hr₃₂
  have hS : sheetStrip (Real.log r₃) r₃ ⊆ sheetStrip (Real.log r₂) r₂ :=
    fun x hx => ⟨hx.1.trans_le hlog, hx.2.trans_le hr₃₂⟩
  have hm₃ : MapsTo m (sheetStrip (Real.log r₃) r₃) (sheetStrip (Real.log r₂) r₂) := fun x hx =>
    mem_sheetStrip_of_logProj hr₂ (hm x (hS hx) ▸ (h₃ _ (logProj_mem_ball le_rfl hx hr₃)).1)
  have hn₃ : MapsTo n (sheetStrip (Real.log r₃) r₃) (sheetStrip (Real.log r₂) r₂) := fun x hx =>
    mem_sheetStrip_of_logProj hr₂ (hn x (hS hx) ▸ (h₃ _ (logProj_mem_ball le_rfl hx hr₃)).2)
  obtain ⟨k, hk⟩ := exists_eq_add_turns (isPreconnected_sheetStrip (Real.log r₃) r₃)
    (f := fun x => n (m x)) (g := id) (hnc.comp (hmc.mono hS) hm₃) continuousOn_id fun x hx => by
      rw [hn _ (hm₃ hx), hm x (hS hx), G.left_inv
        (hsub (ball_subset_ball hr₂δ (hball x (hS hx)))).1, id]
  let n₁ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => n x + turns (-k)
  have hn₁c : ContinuousOn n₁ (sheetStrip (Real.log r₂) r₂) := hnc.add continuousOn_const
  have hn₁ : ∀ x ∈ sheetStrip (Real.log r₂) r₂, logProj (n₁ x) = G.symm (logProj x) :=
    fun x hx => by
      rw [← hn x hx, logProj_add_turns]
  have hnm : ∀ x ∈ sheetStrip (Real.log r₃) r₃, n₁ (m x) = x := fun x hx => by
    simp only [n₁, hk x hx, id, add_assoc, ← turns_add, add_neg_cancel, turns_zero, add_zero]
  have hn₁₃ : MapsTo n₁ (sheetStrip (Real.log r₃) r₃) (sheetStrip (Real.log r₂) r₂) :=
    fun x hx => add_turns_mem (hn₃ hx) _
  obtain ⟨k', hk'⟩ := exists_eq_add_turns (isPreconnected_sheetStrip (Real.log r₃) r₃)
    (f := fun x => m (n₁ x)) (g := id) (hmc.comp (hn₁c.mono hS) hn₁₃) continuousOn_id fun x hx => by
      rw [hm _ (hn₁₃ hx), hn₁ x (hS hx), G.right_inv
        (hsub (ball_subset_ball hr₂δ (hball x (hS hx)))).2, id]
  let x₀ : ℝ × ℝ × ℝ := (Real.log r₄ - 1, 0, 0)
  have hx₀' : x₀ ∈ sheetStrip (Real.log r₄) r₄ := ⟨by simp [x₀], by simpa [x₀] using hr₄⟩
  have hx₀ : x₀ ∈ sheetStrip (Real.log r₃) r₃ :=
    ⟨hx₀'.1.trans_le (Real.log_le_log hr₄ hr₄₃), hx₀'.2.trans_le hr₄₃⟩
  have hz₀ : m x₀ ∈ sheetStrip (Real.log r₃) r₃ :=
    mem_sheetStrip_of_logProj hr₃ (hm x₀ (hS hx₀) ▸ (h₄ _ (logProj_mem_ball le_rfl hx₀' hr₄)).1)
  have hk0 : k' = 0 := by
    have h := hk' _ hz₀
    simp only [hnm x₀ hx₀, id, left_eq_add] at h
    exact turns_injective (h.trans turns_zero.symm)
  have hmn : ∀ x ∈ sheetStrip (Real.log r₃) r₃, m (n₁ x) = x := fun x hx => by
    simpa [hk0, turns_zero] using hk' x hx
  have hn₁t : ∀ x ∈ sheetStrip (Real.log r₂) r₂, ∀ i, n₁ (x + turns i) = n₁ x + turns (d' * i) :=
    fun x hx i => by simp only [n₁, hnt x hx i]; abel
  have hdd : d * d' = 1 := by
    have h := hnm _ (add_turns_mem hx₀ 1)
    rw [hmt x₀ (hS hx₀), hn₁t _ (hS hz₀), hnm x₀ hx₀, add_right_inj] at h
    have := turns_injective h
    rw [mul_one, mul_comm] at this
    exact this
  have hd' : d' = d := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdd with rfl | rfl <;> linarith
  refine ⟨Real.log r₃, r₃, d, m, n₁, hr₃, Int.eq_one_or_neg_one_of_mul_eq_one hdd,
    hmc.mono hS, hn₁c.mono hS,
    fun x hx => ⟨(hsub (ball_subset_ball hr₂δ (hball x (hS hx)))).1, (hm x (hS hx)).symm⟩,
    fun x hx => ⟨(hsub (ball_subset_ball hr₂δ (hball x (hS hx)))).2, (hn₁ x (hS hx)).symm⟩,
    fun x hx _ => hnm x hx, fun x hx _ => hmn x hx, fun x hx i => hmt x (hS hx) i,
    fun x hx i => by rw [hn₁t x (hS hx) i, hd']⟩

/-- Near a fixed axis a map moves the points very little, uniformly along a segment of it. -/
private theorem exists_forall_dist_axis_lt {f : ℂ × ℝ → ℂ × ℝ} {δ η ε : ℝ}
    (hf : ContinuousOn f (ball 0 δ))
    (hfix : ∀ y : ℝ, ((0 : ℂ), y) ∈ ball (0 : ℂ × ℝ) δ → f (0, y) = (0, y))
    (hη : η < δ) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ p : ℂ × ℝ, ‖p.1‖ < ρ → |p.2| ≤ η → dist (f p) (0, p.2) < ε := by
  have hcont : ContinuousOn (fun p : ℂ × ℝ => dist (f p) (0, p.2)) (ball 0 δ) := by fun_prop
  have hopen := hcont.isOpen_inter_preimage isOpen_ball (isOpen_Iio (a := ε))
  have hK : IsCompact (({0} : Set ℂ) ×ˢ Icc (-η) η) := isCompact_singleton.prod isCompact_Icc
  obtain ⟨ρ, hρ, hρs⟩ := hK.exists_thickening_subset_open hopen (by
    rintro ⟨w, y⟩ ⟨hw, hy⟩
    obtain rfl : w = 0 := hw
    have hmem : ((0 : ℂ), y) ∈ ball (0 : ℂ × ℝ) δ := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, norm_zero, Real.norm_eq_abs]
      exact ⟨(abs_nonneg y).trans_lt ((abs_le.2 hy).trans_lt hη), (abs_le.2 hy).trans_lt hη⟩
    exact ⟨hmem, by simpa [hfix y hmem] using hε⟩)
  refine ⟨ρ, hρ, fun p hp hp' => (hρs (mem_thickening_iff.2 ⟨(0, p.2), ?_, ?_⟩)).2⟩
  · exact ⟨rfl, abs_le.1 hp'⟩
  · rw [dist_eq_norm, Prod.norm_def]
    simpa [hρ] using hp

/-- Lifts of degree one of a map that moves the half plane `θ = 0` off itself give a
`SheetLift`. -/
private theorem exists_sheetLift_of_isLiftPair (h0 : (0 : ℂ × ℝ) ∈ G.source)
    (hG : ∀ y : ℝ, (0, y) ∈ G.source → G (0, y) = (0, y))
    (hd : ∀ᶠ p in nhds (0 : ℂ × ℝ), p.1.im = 0 → 0 < p.1.re →
      ¬((G p).1.im = 0 ∧ 0 ≤ (G p).1.re))
    {a η : ℝ} (hη : 0 < η) {m n : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : IsLiftPair G a η 1 m n) :
    ∃ V : ℝ ≃ₜ ℝ, StrictMono V ∧ ∃ L : SheetLift, ∀ x ∈ sheetStrip L.level L.width,
      (sheetProj V x ∈ G.source ∧ G (sheetProj V x) = sheetProj V (L.map x)) ∧
      (sheetProj V x ∈ G.target ∧ G.symm (sheetProj V x) = sheetProj V (L.inv x)) := by
  obtain ⟨-, -, δ₀, hδ₀, hsub⟩ := exists_ball_subset h0 hG
  obtain ⟨δ₁, hδ₁, hδ₁d⟩ := Metric.eventually_nhds_iff.1 hd
  set r : ℝ := min (min δ₀ δ₁) (min η (Real.exp a)) / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrδ₀ : r < δ₀ := by
    have := min_le_left (min δ₀ δ₁) (min η (Real.exp a))
    have := min_le_left δ₀ δ₁
    rw [hr_def]; linarith
  have hrδ₁ : r < δ₁ := by
    have := min_le_left (min δ₀ δ₁) (min η (Real.exp a))
    have := min_le_right δ₀ δ₁
    rw [hr_def]; linarith
  have hrη : r ≤ η := by
    have := min_le_right (min δ₀ δ₁) (min η (Real.exp a))
    have := min_le_left η (Real.exp a)
    rw [hr_def]; linarith
  have hra : Real.log r ≤ a := by
    have := min_le_right (min δ₀ δ₁) (min η (Real.exp a))
    have := min_le_right η (Real.exp a)
    rw [Real.log_le_iff_le_exp hr, hr_def]; linarith [Real.exp_pos a]
  obtain ⟨r₁, hr₁, hr₁r, h₁⟩ := exists_ball_maps h0 hG hr
  obtain ⟨r₂, hr₂, hr₂₁, h₂⟩ := exists_ball_maps h0 hG hr₁
  set S := sheetStrip a η
  set S₀ := sheetStrip (Real.log r) r
  set S₁ := sheetStrip (Real.log r₁) r₁
  set S₂ := sheetStrip (Real.log r₂) r₂
  have hS₀ : S₀ ⊆ S := fun x hx => ⟨hx.1.trans_le hra, hx.2.trans_le hrη⟩
  have hS₁ : S₁ ⊆ S₀ := fun x hx =>
    ⟨hx.1.trans_le (Real.log_le_log hr₁ hr₁r), hx.2.trans_le hr₁r⟩
  have hS₂ : S₂ ⊆ S₁ := fun x hx =>
    ⟨hx.1.trans_le (Real.log_le_log hr₂ hr₂₁), hx.2.trans_le hr₂₁⟩
  have hm₁ : MapsTo m S₁ S₀ := fun x hx => mem_sheetStrip_of_logProj hr
    ((h.mapProj x (hS₀ (hS₁ hx))).2 ▸ (h₁ _ (logProj_mem_ball le_rfl hx hr₁)).1)
  have hn₁ : MapsTo n S₁ S₀ := fun x hx => mem_sheetStrip_of_logProj hr
    ((h.invProj x (hS₀ (hS₁ hx))).2 ▸ (h₁ _ (logProj_mem_ball le_rfl hx hr₁)).2)
  have hm₂ : MapsTo m S₂ S₁ := fun x hx => mem_sheetStrip_of_logProj hr₁
    ((h.mapProj x (hS₀ (hS₁ (hS₂ hx)))).2 ▸ (h₂ _ (logProj_mem_ball le_rfl hx hr₂)).1)
  have hn₂ : MapsTo n S₂ S₁ := fun x hx => mem_sheetStrip_of_logProj hr₁
    ((h.invProj x (hS₀ (hS₁ (hS₂ hx)))).2 ▸ (h₂ _ (logProj_mem_ball le_rfl hx hr₂)).2)
  -- the sheet `θ = 0` and its images avoid the whole turns
  have hray : ∀ x : ℝ × ℝ × ℝ, ∀ j : ℤ, x.2.1 = j * (2 * π) →
      (logProj x).1.im = 0 ∧ 0 < (logProj x).1.re := fun x j hx => by
    have : (logProj x).1 = (Real.exp x.1 : ℂ) := by
      simp only [logProj, sheetProj, Homeomorph.refl_symm, Homeomorph.refl_apply, id, hx]
      rw [Complex.ofReal_exp, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨j, by push_cast; ring⟩
    rw [this, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨rfl, Real.exp_pos _⟩
  have hclose : ∀ x ∈ S₀, dist (logProj x) 0 < δ₁ := fun x hx =>
    lt_of_lt_of_le (logProj_mem_ball le_rfl hx hr) hrδ₁.le
  have havm : ∀ x ∈ S₁, x.2.1 = 0 → ∀ j : ℤ, (m x).2.1 ≠ j * (2 * π) := fun x hx hx0 j hj => by
    have hp := hray x 0 (by simp [hx0])
    have hq := hray (m x) j hj
    refine hδ₁d (hclose x (hS₁ hx)) hp.1 hp.2 ?_
    rw [(h.mapProj x (hS₀ (hS₁ hx))).2]
    exact ⟨hq.1, hq.2.le⟩
  have havn : ∀ x ∈ S₁, x.2.1 = 0 → ∀ j : ℤ, (n x).2.1 ≠ j * (2 * π) := fun x hx hx0 j hj => by
    have hp := hray (n x) j hj
    have hq := hray x 0 (by simp [hx0])
    refine hδ₁d (hclose _ (hn₁ hx)) hp.1 hp.2 ?_
    rw [← (h.invProj x (hS₀ (hS₁ hx))).2, G.right_inv (h.invProj x (hS₀ (hS₁ hx))).1]
    exact ⟨hq.1, hq.2.le⟩
  let x₀ : ℝ × ℝ × ℝ := (Real.log r₁ - 1, 0, 0)
  have hx₀ : x₀ ∈ S₁ := ⟨by simp [x₀], by simpa [x₀] using hr₁⟩
  set k : ℤ := ⌊(m x₀).2.1 / (2 * π)⌋ + 1 with hk_def
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hsheet : ∀ x ∈ S₁, x.2.1 = 0 →
      (m x).2.1 ∈ Ioo ((k - 1 : ℤ) * (2 * π)) (k * (2 * π)) := fun x hx hx0 => by
    let T : Set (ℝ × ℝ × ℝ) := Iio (Real.log r₁) ×ˢ (({0} : Set ℝ) ×ˢ Ioo (-r₁) r₁)
    have hT : T ⊆ S₁ := fun y hy => ⟨hy.1, abs_lt.2 hy.2.2⟩
    have hTc : IsPreconnected T :=
      isPreconnected_Iio.prod (isPreconnected_singleton.prod isPreconnected_Ioo)
    have hxT : x ∈ T := ⟨hx.1, hx0, abs_lt.1 hx.2⟩
    have hx₀T : x₀ ∈ T := ⟨hx₀.1, rfl, abs_lt.1 hx₀.2⟩
    have hc : ContinuousOn (fun y => (m y).2.1) T :=
      (h.map.mono fun y hy => hS₀ (hS₁ (hT hy))).snd.fst
    have hlo : ((k - 1 : ℤ) : ℝ) * (2 * π) ≤ (m x₀).2.1 := by
      rw [← le_div_iff₀ hpi, hk_def, add_sub_cancel_right]
      exact Int.floor_le _
    have hhi : (m x₀).2.1 < (k : ℝ) * (2 * π) := by
      rw [← div_lt_iff₀ hpi, hk_def]
      push_cast
      exact Int.lt_floor_add_one _
    refine ⟨lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (Ne.symm (havm x hx hx0 _)),
      lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (havm x hx hx0 _)⟩
    · obtain ⟨y, hy, hyv⟩ := hTc.intermediate_value hxT hx₀T hc ⟨hlt.le, hlo⟩
      exact havm y (hT hy) hy.2.1 _ hyv
    · obtain ⟨y, hy, hyv⟩ := hTc.intermediate_value hx₀T hxT hc ⟨hhi.le, hlt.le⟩
      exact havm y (hT hy) hy.2.1 _ hyv
  let m' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => m x + turns (-k)
  let n' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => n (x + turns k)
  have hm'₂ : MapsTo m' S₂ S₁ := fun x hx => add_turns_mem (hm₂ hx) _
  have hn'₂ : MapsTo n' S₂ S₁ := fun x hx => hn₂ (add_turns_mem hx _)
  have hm'n' : ∀ x ∈ S, n' x ∈ S → m' (n' x) = x := fun x hx hx' => by
    simp only [m', n', h.mapInv _ (add_turns_mem hx k) hx', add_assoc, ← turns_add,
      add_neg_cancel, turns_zero, add_zero]
  have hn'm' : ∀ x ∈ S, m' x ∈ S → n' (m' x) = x := fun x hx hx' => by
    have hmx : m x ∈ S := by
      simpa only [m', add_assoc, ← turns_add, neg_add_cancel, turns_zero, add_zero]
        using add_turns_mem hx' k
    simp only [m', n', add_assoc, ← turns_add, neg_add_cancel, turns_zero, add_zero]
    exact h.invMap x hx hmx
  have hmap0 : ∀ x ∈ S₁, x.2.1 = 0 → (m' x).2.1 ∈ Ioo (-(2 * π)) 0 := fun x hx hx0 => by
    have h' := hsheet x hx hx0
    simp only [m', turns, mem_Ioo, Prod.snd_add, Prod.fst_add] at h' ⊢
    push_cast at h' ⊢
    constructor <;> linarith [h'.1, h'.2]
  have hinv0 : ∀ x ∈ S₂, x.2.1 = 0 → (n' x).2.1 ∈ Ioo 0 (2 * π) := fun x hx hx0 => by
    have hne : ∀ z ∈ S₁, ∀ i : ℤ, z.2.1 = i * (2 * π) → ∀ j : ℤ, (n' z).2.1 ≠ j * (2 * π) := by
      intro z hz i hi j hj
      have hz' : z + turns (-i) ∈ S₁ := add_turns_mem hz _
      have ht := h.invTurn (z + turns (-i)) (hS₀ (hS₁ hz')) (i + k)
      simp only [one_mul, add_assoc, ← turns_add, neg_add_cancel_left] at ht
      refine havn (z + turns (-i)) hz' ?_ (j - i - k) ?_
      · simp [turns, hi]
      · simp only [n', ht] at hj
        simp [turns] at hj ⊢
        linarith
    set T := (n' x).2.1 with hT_def
    set j : ℤ := ⌊T / (2 * π)⌋ with hj_def
    have hjlo : (j : ℝ) * (2 * π) ≤ T := (le_div_iff₀ hpi).1 (Int.floor_le _)
    have hjhi : T < ((j : ℝ) + 1) * (2 * π) := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one _)
    have hjlo' : (j : ℝ) * (2 * π) < T :=
      lt_of_le_of_ne hjlo (Ne.symm (hne x (hS₂ hx) 0 (by simp [hx0]) j))
    have hback : (n' (x + turns (-1))).2.1 = T - 2 * π := by
      have ht := h.invTurn (x + turns k) (hS₀ (hS₁ (hS₂ (add_turns_mem hx k)))) (-1)
      simp only [n', hT_def, add_right_comm x (turns (-1)), ht]
      simp [turns, sub_eq_add_neg]
    let γ : ℝ → ℝ × ℝ × ℝ := fun s => (x.1, s, x.2.2)
    have hγ : ∀ s, γ s ∈ S₂ := fun s => hx
    have hγ0 : γ 0 = x := Prod.ext rfl (Prod.ext hx0.symm rfl)
    have hγ1 : γ (-(2 * π)) = x + turns (-1) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [γ, turns, hx0]
    have hc : ContinuousOn (fun s => (n' (γ s)).2.1) (Icc (-(2 * π)) 0) :=
      (h.inv.comp (Continuous.continuousOn (by fun_prop : Continuous fun s => γ s + turns k))
        fun s _ => hS₀ (hS₁ (hS₂ (add_turns_mem (hγ s) k)))).snd.fst
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc (by linarith : -(2 * π) ≤ (0 : ℝ)) hc
      (show (j : ℝ) * (2 * π) ∈ Icc _ _ from ⟨by rw [hγ1, hback]; linarith,
        by rw [hγ0]; exact hjlo⟩)
    have hs₀ : s ≠ 0 := fun hs0 => by
      subst hs0
      simp only [hγ0] at hsv
      linarith
    have hs₁ : s ≠ -(2 * π) := fun hs1 => by
      subst hs1
      simp only [hγ1, hback] at hsv
      linarith
    set w := n' (γ s)
    have hw : w ∈ S₁ := hn'₂ (hγ s)
    have hmw : m' w = γ s := hm'n' _ (hS₀ (hS₁ (hS₂ (hγ s)))) (hS₀ (hS₁ hw))
    have hw₀ : w + turns (-j) ∈ S₁ := add_turns_mem hw _
    have h' := hmap0 _ hw₀ (by
      show w.2.1 + ((-j : ℤ) : ℝ) * (2 * π) = 0
      have hwj : w.2.1 = (j : ℝ) * (2 * π) := hsv
      push_cast
      linarith)
    have ht := h.mapTurn w (hS₀ (hS₁ hw)) (-j)
    simp only [m', ht, one_mul] at h' hmw
    have hs' : (m w).2.1 + ((-k : ℤ) : ℝ) * (2 * π) = s := by
      simpa [turns, γ] using congrArg (fun y : ℝ × ℝ × ℝ => y.2.1) hmw
    simp only [turns, mem_Ioo, Prod.snd_add, Prod.fst_add] at h'
    push_cast at h' hs'
    have hlt : -(2 * π) < s := lt_of_le_of_ne hs.1 (Ne.symm hs₁)
    have hgt : s < 0 := lt_of_le_of_ne hs.2 hs₀
    have hj0 : j = 0 := by
      have h1 : (-1 : ℝ) < j := by nlinarith [h'.1, h'.2]
      have h2 : (j : ℝ) < 1 := by nlinarith [h'.1, h'.2]
      have : (-1 : ℤ) < j := by exact_mod_cast h1
      have : j < (1 : ℤ) := by exact_mod_cast h2
      omega
    rw [hj0, Int.cast_zero] at hjlo' hjhi
    exact ⟨by linarith, by linarith⟩
  -- the estimates near the axis
  have hnear : ∀ ε > 0, ∃ M : ℝ, ∀ x ∈ S₁, x.1 ≤ M →
      (m x).1 < ε ∧ Real.exp (m x).1 < ε ∧ |(m x).2.2 - x.2.2| < ε ∧
      (n x).1 < ε ∧ Real.exp (n x).1 < ε ∧ |(n x).2.2 - x.2.2| < ε := by
    intro ε hε
    have hfix : ∀ y : ℝ, ((0 : ℂ), y) ∈ ball (0 : ℂ × ℝ) δ₀ → G.symm (0, y) = (0, y) :=
      fun y hy => by
        conv_lhs => rw [← hG y (hsub hy).1]
        exact G.left_inv (hsub hy).1
    obtain ⟨ρ, hρ, hρm⟩ := exists_forall_dist_axis_lt
      (G.continuousOn.mono fun p hp => (hsub hp).1) (fun y hy => hG y (hsub hy).1)
      (hr₁r.trans_lt hrδ₀) (lt_min hε (Real.exp_pos ε))
    obtain ⟨ρ', hρ', hρn⟩ := exists_forall_dist_axis_lt
      (G.symm.continuousOn.mono fun p hp => (hsub hp).2) hfix
      (hr₁r.trans_lt hrδ₀) (lt_min hε (Real.exp_pos ε))
    refine ⟨Real.log (min ρ ρ') - 1, fun x hx hxM => ?_⟩
    have hxn : ‖(logProj x).1‖ < min ρ ρ' := by
      rw [norm_logProj, ← Real.lt_log_iff_exp_lt (lt_min hρ hρ')]
      linarith
    have h₁' := hρm (logProj x) (hxn.trans_le (min_le_left _ _)) hx.2.le
    have h₂' := hρn (logProj x) (hxn.trans_le (min_le_right _ _)) hx.2.le
    rw [(h.mapProj x (hS₀ (hS₁ hx))).2, dist_eq_norm, Prod.norm_def, max_lt_iff] at h₁'
    rw [(h.invProj x (hS₀ (hS₁ hx))).2, dist_eq_norm, Prod.norm_def, max_lt_iff] at h₂'
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, norm_logProj, lt_min_iff,
      Real.exp_lt_exp] at h₁' h₂'
    exact ⟨h₁'.1.2, h₁'.1.1, h₁'.2.1, h₂'.1.2, h₂'.1.1, h₂'.2.1⟩
  let R : ℝ → ℝ → Prop := fun u u' =>
    ∃ x ∈ S₂, x.1 = u ∧ ((m x).1 = u' ∨ (n x).1 = u')
  have hR₁ : ∀ M, ∃ M', ∀ u u', R u u' → u ≤ M' → u' ≤ M := fun M => by
    obtain ⟨M', hM'⟩ := hnear (Real.exp M) (Real.exp_pos M)
    refine ⟨M', fun u u' ⟨x, hx, hxu, hxu'⟩ hu => ?_⟩
    have hx' := hM' x (hS₂ hx) (hxu ▸ hu)
    rcases hxu' with rfl | rfl
    · exact (Real.exp_lt_exp.1 hx'.2.1).le
    · exact (Real.exp_lt_exp.1 hx'.2.2.2.2.1).le
  have hR₂ : ∀ M, ∃ M', ∀ u u', R u u' → u' ≤ M' → u ≤ M := fun M => by
    obtain ⟨M', hM'⟩ := hnear (Real.exp M) (Real.exp_pos M)
    refine ⟨M', fun u u' ⟨x, hx, hxu, hxu'⟩ hu => ?_⟩
    have hxS : x ∈ S := hS₀ (hS₁ (hS₂ hx))
    rcases hxu' with rfl | rfl
    · have hx' := hM' (m x) (hm₂ hx) hu
      rw [h.invMap x hxS (hS₀ (hS₁ (hm₂ hx))), hxu] at hx'
      exact (Real.exp_lt_exp.1 hx'.2.2.2.2.1).le
    · have hx' := hM' (n x) (hn₂ hx) hu
      rw [h.mapInv x hxS (hS₀ (hS₁ (hn₂ hx))), hxu] at hx'
      exact (Real.exp_lt_exp.1 hx'.2.1).le
  obtain ⟨V, hV, hVR⟩ := exists_slow_homeomorph R hR₁ hR₂
  let P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (V.symm x.1, x.2.1, x.2.2)
  let Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (V x.1, x.2.1, x.2.2)
  have hQP : ∀ x, Q (P x) = x := fun x => by simp [P, Q]
  have hPQ : ∀ x, P (Q x) = x := fun x => by simp [P, Q]
  have hP : MapsTo P (sheetStrip (V (Real.log r₂)) r₂) S₂ := fun x hx =>
    ⟨hV.lt_iff_lt.1 (by simpa [P] using hx.1), hx.2⟩
  have hPadd : ∀ x i, P (x + turns i) = P x + turns i := fun x i => by simp [P, turns]
  have hQadd : ∀ x i, Q (x + turns i) = Q x + turns i := fun x i => by simp [Q, turns]
  have hproj : ∀ x, sheetProj V x = logProj (P x) := fun x => by simp [sheetProj, P]
  have hPc : Continuous P := by fun_prop
  have hQc : Continuous Q := by fun_prop
  have hS₂S : ∀ {x}, x ∈ S₂ → x ∈ S := fun hx => hS₀ (hS₁ (hS₂ hx))
  refine ⟨V, hV,
    { map := fun x => Q (m' (P x))
      inv := fun x => Q (n' (P x))
      level := V (Real.log r₂)
      width := r₂
      width_pos := hr₂
      continuousOn_map := hQc.comp_continuousOn
        ((h.map.add continuousOn_const).comp hPc.continuousOn fun x hx => hS₂S (hP hx))
      continuousOn_inv := hQc.comp_continuousOn
        (h.inv.comp (hPc.add continuous_const).continuousOn fun x hx =>
          add_turns_mem (hS₂S (hP hx)) k)
      inv_map := fun x hx hx' => ?_
      map_inv := fun x hx hx' => ?_
      map_turn := fun x hx => ?_
      inv_turn := fun x hx => ?_
      map_zero := fun x hx hx0 => hmap0 _ (hS₂ (hP hx)) hx0
      inv_zero := fun x hx hx0 => hinv0 _ (hP hx) hx0
      map_near := fun ε hε => ?_
      inv_near := fun ε hε => ?_ }, fun x hx => ⟨?_, ?_⟩⟩
  · have hx₂ := hP hx'
    rw [hPQ] at hx₂ ⊢
    rw [hn'm' _ (hS₂S (hP hx)) (hS₂S hx₂), hQP]
  · have hx₂ := hP hx'
    rw [hPQ] at hx₂ ⊢
    rw [hm'n' _ (hS₂S (hP hx)) (hS₂S hx₂), hQP]
  · rw [← turns_one]
    simp only [m', hPadd, h.mapTurn _ (hS₂S (hP hx)), one_mul, ← hQadd, add_right_comm]
  · rw [← turns_one]
    simp only [n', hPadd, add_right_comm (P x) (turns 1),
      h.invTurn _ (hS₂S (add_turns_mem (hP hx) k)), one_mul, ← hQadd]
  · obtain ⟨M₁, hM₁⟩ := hVR ε hε
    obtain ⟨M₂, hM₂⟩ := hnear ε hε
    refine ⟨V (min M₁ M₂), fun x hx hxM => ?_⟩
    have hu : V.symm x.1 < min M₁ M₂ := hV.lt_iff_lt.1 (by simpa using hxM)
    have hy := (hM₂ (P x) (hS₂ (hP hx)) (hu.le.trans (min_le_right _ _))).2.2.1
    have hv := hM₁ _ _ ⟨P x, hP hx, rfl, Or.inl rfl⟩ (hu.trans_le (min_le_left _ _))
    exact ⟨by simpa [m', P, Q, turns] using hv, by simpa [m', P, Q, turns] using hy⟩
  · obtain ⟨M₁, hM₁⟩ := hVR ε hε
    obtain ⟨M₂, hM₂⟩ := hnear ε hε
    refine ⟨V (min M₁ M₂), fun x hx hxM => ?_⟩
    have hu : V.symm x.1 < min M₁ M₂ := hV.lt_iff_lt.1 (by simpa using hxM)
    have hx' : P x + turns k ∈ S₂ := add_turns_mem (hP hx) k
    have hy := (hM₂ _ (hS₂ hx')
      (by simpa [P, turns] using hu.le.trans (min_le_right _ _))).2.2.2.2.2
    have hv := hM₁ _ _ ⟨_, hx', rfl, Or.inr rfl⟩
      (by simpa [P, turns] using hu.trans_le (min_le_left _ _))
    exact ⟨by simpa [n', P, Q, turns] using hv, by simpa [n', P, Q, turns] using hy⟩
  · rw [hproj, hproj, hPQ]
    obtain ⟨h₁', h₂'⟩ := h.mapProj _ (hS₂S (hP hx))
    exact ⟨h₁', h₂'.trans (by simp only [m', logProj_add_turns])⟩
  · rw [hproj, hproj, hPQ]
    obtain ⟨h₁', h₂'⟩ := h.invProj _ (hS₂S (add_turns_mem (hP hx) k))
    rw [logProj_add_turns] at h₁' h₂'
    exact ⟨h₁', h₂'⟩

/-- An open partial homeomorphism of `ℂ × ℝ` that fixes the axis pointwise and moves the half
plane `θ = 0` off itself near the origin lifts, possibly after a reflection in a plane through
that half plane, to a `SheetLift` in some radial coordinate. -/
theorem exists_sheetLift (G : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ))
    (h0 : (0 : ℂ × ℝ) ∈ G.source) (hG : ∀ y : ℝ, (0, y) ∈ G.source → G (0, y) = (0, y))
    (hd : ∀ᶠ p in nhds (0 : ℂ × ℝ), p.1.im = 0 → 0 < p.1.re →
      ¬((G p).1.im = 0 ∧ 0 ≤ (G p).1.re)) :
    ∃ G' : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ),
      (G' = G ∨ G' = G.transHomeomorph
        (Complex.conjCLE.toHomeomorph.prodCongr (Homeomorph.refl ℝ))) ∧
      ∃ V : ℝ ≃ₜ ℝ, StrictMono V ∧ ∃ L : SheetLift, ∀ x ∈ sheetStrip L.level L.width,
        (sheetProj V x ∈ G'.source ∧ G' (sheetProj V x) = sheetProj V (L.map x)) ∧
        (sheetProj V x ∈ G'.target ∧ G'.symm (sheetProj V x) = sheetProj V (L.inv x)) := by
  obtain ⟨a, η, d, m, n, hη, hd1, h⟩ := exists_isLiftPair h0 hG
  rcases hd1 with rfl | rfl
  · exact ⟨G, Or.inl rfl, exists_sheetLift_of_isLiftPair h0 hG hd hη h⟩
  set C := Complex.conjCLE.toHomeomorph.prodCongr (Homeomorph.refl ℝ)
  let N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (x.1, -x.2.1, x.2.2)
  have hN : ∀ x, C (logProj x) = logProj (N x) := fun x => by
    refine Prod.ext ?_ rfl
    simp [C, N, sheetProj, ← Complex.exp_conj]
  have hNs : ∀ x, C.symm (logProj x) = logProj (N x) := fun x => by
    rw [Homeomorph.symm_apply_eq, hN]
    simp [N]
  have hNadd : ∀ x i, N (x + turns i) = N x + turns (-i) := fun x i => by
    simp [N, turns, add_comm]
  have hNN : ∀ x, N (N x) = x := fun x => by simp [N]
  have hNmem : ∀ {x}, x ∈ sheetStrip a η → N x ∈ sheetStrip a η := fun hx => hx
  have hNc : Continuous N := by fun_prop
  refine ⟨G.transHomeomorph C, Or.inr rfl, exists_sheetLift_of_isLiftPair h0 ?_ ?_ hη
    (m := fun x => N (m x)) (n := fun x => n (N x)) ⟨hNc.comp_continuousOn h.map,
      h.inv.comp hNc.continuousOn fun x hx => hNmem hx, fun x hx => ?_, fun x hx => ?_,
      fun x hx hx' => ?_, fun x hx hx' => ?_, fun x hx i => ?_, fun x hx i => ?_⟩⟩
  · intro y hy
    show C (G (0, y)) = (0, y)
    rw [hG y hy]
    simp [C]
  · filter_upwards [hd] with p hp h₁ h₂ h₃
    exact hp h₁ h₂ (by simpa [C] using h₃)
  · exact ⟨(h.mapProj x hx).1, by
      show C (G (logProj x)) = _
      rw [(h.mapProj x hx).2, hN]⟩
  · show C.symm (logProj x) ∈ G.target ∧ G.symm (C.symm (logProj x)) = _
    rw [hNs]
    exact h.invProj _ (hNmem hx)
  · simp only [hNN]
    exact h.invMap x hx (hNN (m x) ▸ hNmem hx')
  · simp only [h.mapInv (N x) (hNmem hx) hx', hNN]
  · simp [h.mapTurn x hx, hNadd]
  · simp [h.invTurn _ (hNmem hx), hNadd]

end SkeinStructure
