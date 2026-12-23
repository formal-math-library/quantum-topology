/-
The basepoints of the pushed frames and the jump between neighbours.
-/
import Canon.Lemmas.FloerAnalysis.HS.CrossingPaths
import Canon.Lemmas.FloerAnalysis.SURG.TriangleNear
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Frame

/-!
# From one basepoint of the annulus to another

The curve `t ↦ (w (2 + t), r / 2 + T t)` of the annulus runs through the basepoints.  It misses
the pushed lower circles, being the push of a segment of the square without lower circles, and
the cores and the meridian; so the basepoints lie in one region of that pair.  It crosses a flat
graph over the longitude once upwards between neighbouring basepoints.  So a periodic domain of
the pushed triple grows from one basepoint to the next by its coefficient at that graph, and
differs between the `i`-th and the `j`-th by `j - i` times it: the structure of a class of
triangles moves by as many cocores (Ozsváth and Szabó, Lemma 2.19).

## Main definitions

* `FloerAnalysis.Winding.pushPath`: the curve through the basepoints.
* `FloerAnalysis.Winding.IsFlatGraph`: a flat graph over the longitude.

## Main results

* `FloerAnalysis.Winding.IsPush.mem_connectedComponentIn`: one region of the incoming pair.
* `FloerAnalysis.Winding.IsPush.mem_connectedComponentIn_square`: one region before the push.
* `FloerAnalysis.Winding.IsPush.domain_sub_eq`: periodic domains at the basepoints.
* `FloerAnalysis.Winding.isFlatGraph_zero`, `IsPush.exists_isFlatGraph_middle`: the longitude and
  the middle curve of small width are flat.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.Winding

open Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : TriangleFrame S t} {a : ℕ} {w : ℝ}

/-- The curve through the basepoints. -/
def pushPath (F : TriangleFrame S t) (w : ℝ) (a : ℕ) (s : ℝ) : S :=
  F.torus (w * (2 + s), F.radius / 2 + pushTurns a s)

/-- The height `h` over the longitude is smooth, changes by whole numbers over a period, and over
the annulus it is near zero and of slope at most one. -/
structure IsFlatGraph (F : TriangleFrame S t) (w : ℝ) (h : ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ h
  /-- It changes by whole numbers over a period. -/
  period : ∀ u : ℝ, ∃ m : ℤ, h (u + 1) = h u + m
  /-- It stays in the cross. -/
  mem_cross : ∀ u : ℝ, (u, h u) ∈ cross F.radius
  /-- It is near zero over the annulus. -/
  small : ∀ u ∈ Icc (3 / 2 * w) (2 * w), |h u| ≤ F.radius / 8 ∧ |deriv h u| ≤ 1

omit [RiemannSurface S] in
/-- Translates of a graph that changes by whole numbers over a period differ by whole numbers. -/
theorem IsFlatGraph.exists_eq_add_intCast {h : ℝ → ℝ} (hh : IsFlatGraph F w h) (m : ℤ) (u : ℝ) :
    ∃ k : ℤ, h (u + m) = h u + k := by
  induction m using Int.induction_on with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨j, hj⟩ := hh.period (u + n)
    exact ⟨k + j, by push_cast at hk ⊢; rw [← add_assoc, hj, hk]; ring⟩
  | pred n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨j, hj⟩ := hh.period (u + (-n - 1 : ℤ))
    refine ⟨k - j, ?_⟩
    push_cast at hk hj ⊢
    rw [show u + (-(n : ℝ) - 1) + 1 = u + -n by ring, hk] at hj
    linarith

/-- The levels increase. -/
theorem pushLevel_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ a) (ha : 0 < a) :
    pushLevel a i ≤ pushLevel a j := by
  obtain ⟨hi₁, hi₂⟩ := pushLevel_spec (hij.trans hj) ha
  obtain ⟨hj₁, hj₂⟩ := pushLevel_spec hj ha
  rw [pushTurns_of_nonpos a hi₁.2] at hi₂
  rw [pushTurns_of_nonpos a hj₁.2] at hj₂
  by_contra hlt
  rw [not_le] at hlt
  have := mul_lt_mul_of_pos_left (Real.strictMonoOn_smoothStep hj₁ hi₁ hlt)
    (show (0 : ℝ) < a by exact_mod_cast ha)
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith

/-- On the climbing half the profile is monotone. -/
theorem monotoneOn_pushTurns (a : ℕ) : MonotoneOn (pushTurns a) (Icc (-(1 / 2)) 0) := by
  intro x hx y hy hxy
  rw [pushTurns_of_nonpos a hx.2, pushTurns_of_nonpos a hy.2]
  exact mul_le_mul_of_nonneg_left (Real.monotone_smoothStep (by norm_num) hxy) (Nat.cast_nonneg a)

omit [RiemannSurface S] in
/-- The curve passes through the basepoints. -/
theorem pushPath_level (F : TriangleFrame S t) (w : ℝ) {i : ℕ} (hi : i ≤ a) (ha : 0 < a) :
    pushPath F w a (pushLevel a i) = pushPoint F w a i := by
  rw [pushPath, pushPoint, (pushLevel_spec hi ha).2]
  exact F.torus_eq_of_sub ⟨0, by simp⟩ ⟨i, by simp⟩

omit [RiemannSurface S] in
/-- A graph over the longitude as a closed curve. -/
theorem graphCircle_exp {h : ℝ → ℝ} (hh : ∀ u : ℝ, ∃ m : ℤ, h (u + 1) = h u + m) (θ : ℝ) :
    graphCircle F.longitudeChart (fun s => h (s / (2 * π))) (Circle.exp θ) =
      F.torus (θ / (2 * π), h (θ / (2 * π))) :=
  Manifold.circleDescent_exp (F.periodic_longitudeChart hh) θ

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A periodic domain is constant along a path that misses the circles. -/
theorem eq_of_path_notMem {C : Set S} {P : S → ℤ}
    (hP : ∀ x ∈ Cᶜ, ∀ y ∈ connectedComponentIn Cᶜ x, P y = P x) {γ : ℝ → S} {p q : ℝ}
    (hγ : ContinuousOn γ (Icc p q)) (hpq : p ≤ q) (hoff : ∀ s ∈ Icc p q, γ s ∉ C) :
    P (γ q) = P (γ p) :=
  hP _ (hoff _ (left_mem_Icc.2 hpq)) _ ((isPreconnected_Icc.image _ hγ).subset_connectedComponentIn
    (mem_image_of_mem _ (left_mem_Icc.2 hpq)) (by rintro _ ⟨s, hs, rfl⟩; exact hoff s hs)
    (mem_image_of_mem _ (right_mem_Icc.2 hpq)))

omit [RiemannSurface S] in
/-- The longitude is flat. -/
theorem isFlatGraph_zero : IsFlatGraph F w fun _ => 0 where
  contDiff := contDiff_const
  period _ := ⟨0, by simp⟩
  mem_cross u := F.longitude_mem_cross u
  small u _ := by
    simp only [abs_zero, deriv_const, zero_le_one, and_true]
    linarith [F.radius_pos]

namespace IsPush

variable (h : IsPush F a w)
include h

omit [RiemannSurface S] in
/-- The points of the climbing half in the coordinates. -/
theorem coordinate_mem {s : ℝ} (hs : s ∈ Icc (-(1 / 2) : ℝ) 0) :
    w * (2 + s) ∈ Icc (3 / 2 * w) (2 * w) ∧ |w * (2 + s)| < F.radius ∧
      ∀ v, (w * (2 + s), v) ∈ cross F.radius := by
  have hw := h.pos
  have hle := h.le_radius
  have hI : w * (2 + s) ∈ Icc (3 / 2 * w) (2 * w) := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have habs : |w * (2 + s)| < F.radius := by
    rw [abs_of_pos (by linarith [hI.1])]; linarith [hI.2]
  exact ⟨hI, habs, fun v => mem_cross.2 (Or.inl ⟨0, by simpa using habs⟩)⟩

omit [RiemannSurface S] in
/-- The curve is continuous on the climbing half. -/
theorem continuousAt_pushPath {s : ℝ} (hs : s ∈ Icc (-(1 / 2) : ℝ) 0) :
    ContinuousAt (pushPath F w a) s := by
  refine ContinuousAt.comp (g := F.torus)
    (F.torus_isLocalDiffeomorphAt _ ((h.coordinate_mem hs).2.2 _)).contMDiffAt.continuousAt ?_
  exact ((continuous_const.mul (continuous_const.add continuous_id)).prodMk
    (continuous_const.add (contDiff_pushTurns a).continuous)).continuousAt

/-- The curve is the push of a segment of the square. -/
theorem map_square {s : ℝ} (hs : s ∈ Icc (-(1 / 2) : ℝ) 0) :
    h.map (F.torus (w * (2 + s), F.radius / 2)) = pushPath F w a s := by
  rw [h.map_torus (h.coordinate_mem hs).2.1,
    show w * (2 + s) / w - 2 = s by rw [mul_div_cancel_left₀ _ h.pos.ne']; ring]
  rfl

omit [RiemannSurface S] in
/-- The segment of the square misses the lower circles, the cores and the meridian. -/
theorem square_notMem {s : ℝ} (hs : s ∈ Icc (-(1 / 2) : ℝ) 0) (v : ℝ) :
    F.torus (w * (2 + s), F.radius / 2) ∉ circleSet F.lower ∧
      F.torus (w * (2 + s), v) ∉ circleSet F.meridianSystem := by
  have hw := h.pos
  have hle := h.le_radius
  have hr := F.radius_lt
  obtain ⟨hI, habs, hmem⟩ := h.coordinate_mem hs
  refine ⟨F.lower_avoids _ habs.le ?_, fun hm => ?_⟩
  · rw [abs_of_pos (by linarith)]
    linarith
  rw [F.circleSet_meridianSystem] at hm
  rcases hm with hm | ⟨v', hv'⟩
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm
    exact F.band_ne_torus i (u, 0) (by simp) _ (hmem _) hu
  · obtain ⟨⟨m, hm⟩, -⟩ := F.torus_injective _ (F.meridian_mem_cross v') _ (hmem v) hv'
    dsimp only at hm
    have hint : |((m : ℤ) : ℝ)| < 1 := by
      rw [← hm, abs_lt]
      constructor <;> linarith [hI.1, hI.2]
    have hm0 : m = 0 := by exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hint : |m| < 1)
    subst hm0
    push_cast at hm
    linarith [hI.1]

/-- The curve misses the pushed lower circles, the cores and the meridian. -/
theorem pushPath_notMem {s : ℝ} (hs : s ∈ Icc (-(1 / 2) : ℝ) 0) :
    pushPath F w a s ∉ (circleSet fun k => h.map ∘ F.lower k) ∪ circleSet F.meridianSystem := by
  rintro (hm | hm)
  · obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm
    exact (h.square_notMem hs 0).1
      (mem_iUnion.2 ⟨k, u, h.map.injective (hu.trans (h.map_square hs).symm)⟩)
  · exact (h.square_notMem hs _).2 hm

/-- **The basepoints lie in one region of the pushed lower circles with the meridian system.** -/
theorem mem_connectedComponentIn (ha : 0 < a) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ a) :
    pushPoint F w a j ∈ connectedComponentIn
      ((circleSet fun k => h.map ∘ F.lower k) ∪ circleSet F.meridianSystem)ᶜ
      (pushPoint F w a i) := by
  rw [← pushPath_level F w hj ha, ← pushPath_level F w (hij.trans hj) ha]
  have hle := pushLevel_le hij hj ha
  have hsub : Icc (pushLevel a i) (pushLevel a j) ⊆ Icc (-(1 / 2)) 0 :=
    Icc_subset_Icc (pushLevel_spec (hij.trans hj) ha).1.1 (pushLevel_spec hj ha).1.2
  exact (isPreconnected_Icc.image _ fun s hs =>
    (h.continuousAt_pushPath (hsub hs)).continuousWithinAt).subset_connectedComponentIn
    (mem_image_of_mem _ (left_mem_Icc.2 hle))
    (by rintro _ ⟨s, hs, rfl⟩; exact h.pushPath_notMem (hsub hs))
    (mem_image_of_mem _ (right_mem_Icc.2 hle))

omit [RiemannSurface S] in
/-- **Before the push they lie in the region of the square**, of the lower circles with the
meridian system. -/
theorem mem_connectedComponentIn_square (ha : 0 < a) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ a) :
    F.torus (w * (2 + pushLevel a j), F.radius / 2) ∈ connectedComponentIn
      (circleSet F.lower ∪ circleSet F.meridianSystem)ᶜ
      (F.torus (w * (2 + pushLevel a i), F.radius / 2)) := by
  have hle := pushLevel_le hij hj ha
  have hsub : Icc (pushLevel a i) (pushLevel a j) ⊆ Icc (-(1 / 2)) 0 :=
    Icc_subset_Icc (pushLevel_spec (hij.trans hj) ha).1.1 (pushLevel_spec hj ha).1.2
  have hc : ContinuousOn (fun s => F.torus (w * (2 + s), F.radius / 2))
      (Icc (pushLevel a i) (pushLevel a j)) := fun s hs =>
    (ContinuousAt.comp (g := F.torus) (f := fun s : ℝ => (w * (2 + s), F.radius / 2))
      (F.torus_isLocalDiffeomorphAt _
        ((h.coordinate_mem (hsub hs)).2.2 (F.radius / 2))).contMDiffAt.continuousAt
      (by fun_prop : ContinuousAt (fun s : ℝ => (w * (2 + s), F.radius / 2)) s)).continuousWithinAt
  exact (isPreconnected_Icc.image _ hc).subset_connectedComponentIn
    (mem_image_of_mem _ (left_mem_Icc.2 hle))
    (by rintro _ ⟨s, hs, rfl⟩ (hm | hm)
        exacts [(h.square_notMem (hsub hs) 0).1 hm, (h.square_notMem (hsub hs) _).2 hm])
    (mem_image_of_mem _ (right_mem_Icc.2 hle))

omit [RiemannSurface S] in
/-- Between neighbouring basepoints the curve crosses a flat graph once, upwards. -/
theorem exists_crossing_parameter (ha : 0 < a) {g : ℝ → ℝ} (hg : IsFlatGraph F w g) {i : ℕ}
    (hi : i < a) :
    ∃ s₀ ∈ Ioo (pushLevel a i) (pushLevel a (i + 1)),
      F.radius / 2 + pushTurns a s₀ = g (w * (2 + s₀)) + (i + 1) ∧
      w * deriv g (w * (2 + s₀)) < deriv (pushTurns a) s₀ ∧
      ∀ s ∈ Icc (pushLevel a i) (pushLevel a (i + 1)),
        ∀ n : ℤ, F.radius / 2 + pushTurns a s = g (w * (2 + s)) + n → s = s₀ := by
  have hw := h.pos
  have hr := F.radius_pos
  have hr' := F.radius_lt
  obtain ⟨hl₁, hl₂⟩ := pushLevel_spec hi.le ha
  obtain ⟨hl₁', hl₂'⟩ := pushLevel_spec (show i + 1 ≤ a from hi) ha
  push_cast at hl₂'
  set p := pushLevel a i
  set q := pushLevel a (i + 1)
  have hpq : p ≤ q := pushLevel_le (Nat.le_succ i) hi ha
  have hsub : Icc p q ⊆ Icc (-(1 / 2)) 0 := Icc_subset_Icc hl₁.1 hl₁'.2
  set G : ℝ → ℝ := fun s => F.radius / 2 + pushTurns a s - g (w * (2 + s))
  have hG : ∀ s, HasDerivAt G (deriv (pushTurns a) s - deriv g (w * (2 + s)) * w) s := fun s =>
    ((hasDerivAt_pushTurns a s).const_add _).sub
      (((hg.contDiff.differentiable (by simp) _).hasDerivAt).comp s
        (by simpa using ((hasDerivAt_id s).const_add 2).const_mul w))
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun s => (hG s).continuousAt
  have hbd : ∀ s ∈ Icc p q, G s - pushTurns a s ∈ Icc (3 / 8 * F.radius) (5 / 8 * F.radius) :=
    fun s hs => by
      obtain ⟨h₁, h₂⟩ := abs_le.1 (hg.small _ (h.coordinate_mem (hsub hs)).1).1
      simp only [G]
      constructor <;> linarith
  have hrange : ∀ s ∈ Icc p q, pushTurns a s ∈ Icc (i : ℝ) (i + 1) := fun s hs =>
    ⟨hl₂ ▸ monotoneOn_pushTurns a hl₁ (hsub hs) hs.1,
      hl₂' ▸ monotoneOn_pushTurns a (hsub hs) hl₁' hs.2⟩
  -- the only level met
  have hlevel : ∀ s ∈ Icc p q, ∀ n : ℤ, G s = n → n = i + 1 := fun s hs n hn => by
    obtain ⟨h₁, h₂⟩ := hbd s hs
    obtain ⟨h₃, h₄⟩ := hrange s hs
    rw [hn] at h₁ h₂
    have e1 : ((i : ℤ) : ℝ) < n := by push_cast; linarith
    have e2 : ((n : ℤ) : ℝ) < ((i + 2 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 e1
    have := Int.cast_lt.1 e2
    omega
  obtain ⟨s₀, hs₀, hG₀⟩ : ∃ s₀ ∈ Ioo p q, G s₀ = i + 1 := by
    refine intermediate_value_Ioo hpq hGc.continuousOn ⟨?_, ?_⟩
    · have := (hbd p (left_mem_Icc.2 hpq)).2
      rw [hl₂] at this
      linarith
    · have := (hbd q (right_mem_Icc.2 hpq)).1
      rw [hl₂'] at this
      linarith
  -- the slope at the crossings
  obtain ⟨L, -, hsteep⟩ := h.steep
  have hslope : ∀ s ∈ Icc p q, pushTurns a s ∈ Icc ((i : ℝ) + 1 - 5 / 8 * F.radius)
      (i + 1 - 3 / 8 * F.radius) → 0 < deriv (pushTurns a) s - deriv g (w * (2 + s)) * w := by
    intro s hs hT
    have hs2 : s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
      ⟨(hsub hs).1, (hsub hs).2.trans (by norm_num)⟩
    obtain ⟨-, hw'⟩ := hsteep s hs2 fun n => by
      obtain ⟨h₁, h₂⟩ := hT
      rcases le_or_gt n i with hn | hn
      · have : (n : ℝ) ≤ i := by exact_mod_cast hn
        rw [abs_of_pos (by linarith)]
        linarith
      · have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hn
        rw [abs_of_neg (by linarith)]
        linarith
    have hnn : 0 ≤ deriv (pushTurns a) s := by
      have hs0 : s ≤ 0 := (hsub hs).2
      have hd : HasDerivWithinAt (fun y => (a : ℝ) * Real.smoothStep (-(1 / 2)) 0 y)
          (deriv (pushTurns a) s) (Iic s) s :=
        (hasDerivAt_pushTurns a s).hasDerivWithinAt.congr
          (fun y hy => (pushTurns_of_nonpos a (le_trans hy hs0)).symm)
          (pushTurns_of_nonpos a hs0).symm
      have hd' : HasDerivWithinAt (fun y => (a : ℝ) * Real.smoothStep (-(1 / 2)) 0 y)
          ((a : ℝ) * deriv (Real.smoothStep (-(1 / 2)) 0) s) (Iic s) s :=
        ((((Real.contDiff_smoothStep _ _).differentiable (by simp) s).hasDerivAt).const_mul
          (a : ℝ)).hasDerivWithinAt
      rw [(uniqueDiffWithinAt_Iic s).eq_deriv (Iic s) hd hd']
      exact mul_nonneg (Nat.cast_nonneg a) (Real.monotone_smoothStep (by norm_num)).deriv_nonneg
    rw [abs_of_nonneg hnn] at hw'
    have := (abs_le.1 (hg.small _ (h.coordinate_mem (hsub hs)).1).2).2
    nlinarith
  have hzero : ∀ s ∈ Icc p q, G s = i + 1 → pushTurns a s ∈
      Icc ((i : ℝ) + 1 - 5 / 8 * F.radius) (i + 1 - 3 / 8 * F.radius) := fun s hs e => by
    obtain ⟨h₁, h₂⟩ := hbd s hs
    rw [e] at h₁ h₂
    constructor <;> linarith
  refine ⟨s₀, hs₀, by simp only [G] at hG₀; linarith, ?_, fun s hs n hn => ?_⟩
  · have := hslope s₀ (Ioo_subset_Icc_self hs₀) (hzero _ (Ioo_subset_Icc_self hs₀) hG₀)
    linarith
  -- no second crossing
  have hn' : G s = n := by simp only [G]; linarith
  have hn'' : G s = i + 1 := by rw [hn', hlevel s hs n hn']; push_cast; ring
  by_contra hne
  have key : ∀ x y, x ∈ Icc p q → y ∈ Icc p q → x < y → G x = i + 1 → G y = i + 1 → False := by
    intro x y hx hy hxy ex ey
    have hmono : StrictMonoOn G (Icc x y) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hGc.continuousOn fun u hu => ?_
      rw [interior_Icc] at hu
      have huI : u ∈ Icc p q := ⟨hx.1.trans hu.1.le, hu.2.le.trans hy.2⟩
      rw [(hG u).deriv]
      exact hslope u huI
        ⟨(hzero x hx ex).1.trans (monotoneOn_pushTurns a (hsub hx) (hsub huI) hu.1.le),
          (monotoneOn_pushTurns a (hsub huI) (hsub hy) hu.2.le).trans (hzero y hy ey).2⟩
    exact (hmono (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy).ne (ex.trans ey.symm)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  exacts [key s s₀ hs (Ioo_subset_Icc_self hs₀) hlt hn'' hG₀,
    key s₀ s (Ioo_subset_Icc_self hs₀) hs hlt hG₀ hn'']

/-- **From one basepoint to the next** a periodic domain of the pushed lower circles, the meridian
system and a family whose last circle is a flat graph over the longitude, the others missing the
cross, grows by its coefficient at that graph. -/
theorem domain_succ_sub [Nonempty S] (ha : 0 < a) {c : Fin (t + 1) → Circle → S}
    (hc : IsCurveFamily c) {g : ℝ → ℝ} (hg : IsFlatGraph F w g)
    (hlast : c (Fin.last t) = graphCircle F.longitudeChart fun s => g (s / (2 * π)))
    (hother : ∀ k, ∀ x ∈ cross F.radius, F.torus x ∉ range (c (Fin.castSucc k)))
    {z : S} {P : S → ℤ} {ja jb jc : Fin (t + 1) → ℤ}
    (hP : HasPeriodicBoundary (fun k => h.map ∘ F.lower k) F.meridianSystem c z P ja jb jc)
    {i : ℕ} (hi : i < a) :
    P (pushPoint F w a (i + 1)) - P (pushPoint F w a i) = jc (Fin.last t) := by
  obtain ⟨s₀, hs₀, heq, hslope, honly⟩ := h.exists_crossing_parameter ha hg hi
  rw [← pushPath_level F w (show i + 1 ≤ a from hi) ha, ← pushPath_level F w hi.le ha]
  set p := pushLevel a i
  set q := pushLevel a (i + 1)
  have hsub : Icc p q ⊆ Icc (-(1 / 2)) 0 :=
    Icc_subset_Icc (pushLevel_spec hi.le ha).1.1 (pushLevel_spec (show i + 1 ≤ a from hi) ha).1.2
  have hs₀I := hsub (Ioo_subset_Icc_self hs₀)
  set A : Fin (t + 1) → Circle → S := fun k => h.map ∘ F.lower k
  set C := circleSet A ∪ circleSet F.meridianSystem ∪ circleSet c with hC
  set u₀ := w * (2 + s₀)
  set θ₀ := 2 * π * u₀
  have hθ : θ₀ / (2 * π) = u₀ := by simp [θ₀, Real.two_pi_pos.ne']
  have hcross : ∀ v, (u₀, v) ∈ cross F.radius := (h.coordinate_mem hs₀I).2.2
  have hc₀ : c (Fin.last t) (Circle.exp θ₀) = pushPath F w a s₀ := by
    rw [hlast, graphCircle_exp hg.period, hθ, pushPath]
    refine F.torus_eq_of_sub ⟨0, by simp [u₀]⟩ ⟨-(i + 1 : ℤ), ?_⟩
    push_cast
    linarith
  have hoffc : ∀ s ∈ Icc p q, ∀ k, pushPath F w a s ∈ range (c k) →
      k = Fin.last t ∧ s = s₀ := by
    intro s hs k hk
    obtain ⟨-, -, hmem⟩ := h.coordinate_mem (hsub hs)
    induction k using Fin.lastCases with
    | cast k => exact absurd hk (hother k _ (hmem _))
    | last =>
      obtain ⟨u, hu⟩ := hk
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      rw [hlast, graphCircle_exp hg.period] at hu
      obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective _ (hmem _) _ (hg.mem_cross _) hu.symm
      dsimp only at hm hn
      obtain ⟨k, hk⟩ := hg.exists_eq_add_intCast m (θ / (2 * π))
      rw [show θ / (2 * π) + m = w * (2 + s) by linarith] at hk
      refine ⟨rfl, honly s hs (n - k) ?_⟩
      push_cast
      linarith
  have hCcl : IsClosed C := by
    have hcl : ∀ (b : Fin (t + 1) → Circle → S), (∀ k, Continuous (b k)) →
        IsClosed (circleSet b) := fun b hb =>
      isClosed_iUnion_of_finite fun k => (isCompact_range (hb k)).isClosed
    exact ((hcl A fun k => (h.isSmoothEmbedding_map_comp k).contMDiff.continuous).union
      (hcl _ fun k => (F.isSmoothEmbedding_meridianSystem k).contMDiff.continuous)).union
      (hcl c hc.continuous)
  have hoff : ∀ s ∈ Icc p q, s ≠ s₀ → pushPath F w a s ∉ C := fun s hs hne hm => by
    rcases hm with hm | hm
    · exact h.pushPath_notMem (hsub hs) hm
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      exact hne (hoffc s hs k hk).2
  have hnot : c (Fin.last t) (Circle.exp θ₀) ∉
      otherCircles c (circleSet A ∪ circleSet F.meridianSystem) (Fin.last t) := by
    rw [hc₀]
    rintro (hm | hm)
    · exact h.pushPath_notMem hs₀I hm
    · obtain ⟨k, hne, hk⟩ := mem_iUnion₂.1 hm
      exact hne (hoffc s₀ (Ioo_subset_Icc_self hs₀) k hk).1
  have hocl : IsClosed (otherCircles c (circleSet A ∪ circleSet F.meridianSystem)
      (Fin.last t)) := by
    refine ((isClosed_iUnion_of_finite fun k => (isCompact_range
      (h.isSmoothEmbedding_map_comp k).contMDiff.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun k => (isCompact_range
        (F.isSmoothEmbedding_meridianSystem k).contMDiff.continuous).isClosed)).union
      ((Set.toFinite _).isClosed_biUnion fun k _ => (isCompact_range (hc.continuous k)).isClosed)
  have hloc : ∀ᶠ y in 𝓝 (c (Fin.last t) (Circle.exp θ₀)), y ∈ C → y ∈ range (c (Fin.last t)) := by
    filter_upwards [hocl.isOpen_compl.mem_nhds hnot] with y hy hyC
    rcases hyC with hy' | hy'
    · exact absurd (Or.inl hy') hy
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy'
      rcases eq_or_ne k (Fin.last t) with rfl | hne
      exacts [hk, absurd (Or.inr (mem_iUnion₂.2 ⟨k, hne, hk⟩)) hy]
  have hjump : HasJump P (c (Fin.last t)) θ₀ (jc (Fin.last t)) :=
    Translates.hasJump_of_hasCircleJump (hP.2.2.2.2 (Fin.last t)) hnot
  -- the velocities in the chart at the point
  set y₀ := c (Fin.last t) (Circle.exp θ₀) with hy₀
  set x' : ℝ × ℝ := (u₀, g u₀)
  have hx' : F.torus x' = y₀ := by rw [hy₀, hlast, graphCircle_exp hg.period, hθ]
  set Γ : ℝ × ℝ → ℂ := fun r => chartAt ℂ y₀ (F.torus r)
  have hmd := (F.torus_isLocalDiffeomorphAt x' (hcross _)).mdifferentiableAt (by simp)
  set D : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus x' with hDdef
  have hΓ : HasFDerivAt Γ D x' := by
    have := hmd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, Function.comp_id, modelWithCornersSelf_coe, Set.range_id,
      id_eq] at this
    refine HasFDerivWithinAt.hasFDerivAt (s := univ) ?_ univ_mem
    simp [hx', Function.comp_def, extChartAt] at this
    exact this
  have hJ : 0 < signedArea (D (1, 0)) (D (0, 1)) := F.torus_pos x' (hcross _)
  have hq : HasDerivAt (fun θ => (θ / (2 * π), g (θ / (2 * π))))
      ((2 * π)⁻¹, deriv g u₀ * (2 * π)⁻¹) θ₀ := by
    have h1 : HasDerivAt (fun θ : ℝ => θ / (2 * π)) (2 * π)⁻¹ θ₀ := by
      simpa [one_div] using (hasDerivAt_id θ₀).div_const (2 * π)
    refine h1.prodMk ((hg.contDiff.differentiable (by simp) u₀).hasDerivAt.comp_of_eq θ₀ h1 ?_)
    exact hθ.symm
  have hvel : coordVelocity (c (Fin.last t)) y₀ (Circle.exp θ₀) =
      D ((2 * π)⁻¹, deriv g u₀ * (2 * π)⁻¹) := by
    refine (hasDerivAt_coordVelocity (hc.contMDiff _) (mem_chart_source ℂ y₀)).unique ?_
    refine (hΓ.comp_hasDerivAt_of_eq θ₀ hq (by simp [x', hθ])).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun θ => by simp [Γ, hlast, graphCircle_exp hg.period]
  set σ : ℝ → S := fun τ => pushPath F w a (s₀ + τ)
  have hr : HasDerivAt
      (fun τ => (w * (2 + (s₀ + τ)), F.radius / 2 + pushTurns a (s₀ + τ) - (i + 1 : ℝ)))
      (w, deriv (pushTurns a) s₀) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => s₀ + τ) 1 0 := by simpa using (hasDerivAt_id 0).const_add s₀
    refine ((h1.const_add 2).const_mul w |>.congr_deriv (mul_one w)).prodMk ?_
    simpa using (((hasDerivAt_pushTurns a s₀).comp_of_eq 0 h1 (by simp)).const_add
      (F.radius / 2)).sub_const (i + 1 : ℝ)
  have hσ : HasDerivAt (fun τ => chartAt ℂ y₀ (σ τ)) (D (w, deriv (pushTurns a) s₀)) 0 := by
    refine (hΓ.comp_hasDerivAt_of_eq 0 hr (Prod.ext (by simp [x', u₀]) ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ => ?_)
    · simp only [x', add_zero]
      linarith
    · exact congrArg (chartAt ℂ y₀) (F.torus_eq_of_sub ⟨0, by simp⟩ ⟨(i + 1 : ℤ), by
        push_cast; ring⟩)
  have him : 0 < (conj (coordVelocity (c (Fin.last t)) y₀ (Circle.exp θ₀)) *
      D (w, deriv (pushTurns a) s₀)).im := by
    have hA := Isotopy.signedArea_map D ((2 * π)⁻¹, deriv g u₀ * (2 * π)⁻¹)
      (w, deriv (pushTurns a) s₀)
    have hpos : 0 < ((2 * π)⁻¹ * deriv (pushTurns a) s₀ -
        deriv g u₀ * (2 * π)⁻¹ * w) * signedArea (D (1, 0)) (D (0, 1)) := by
      refine mul_pos ?_ hJ
      have e : (2 * π)⁻¹ * deriv (pushTurns a) s₀ - deriv g u₀ * (2 * π)⁻¹ * w =
          (2 * π)⁻¹ * (deriv (pushTurns a) s₀ - w * deriv g u₀) := by ring
      rw [e]
      exact mul_pos (inv_pos.2 Real.two_pi_pos) (sub_pos.2 hslope)
    rw [← hA, ← hvel] at hpos
    simpa [signedArea, Complex.mul_im, neg_mul, ← sub_eq_add_neg] using hpos
  set τ₀ := min (q - s₀) (s₀ - p)
  have hτ : 0 < τ₀ := lt_min (by linarith [hs₀.2]) (by linarith [hs₀.1])
  have hτ₁ : τ₀ ≤ q - s₀ := min_le_left _ _
  have hτ₂ : τ₀ ≤ s₀ - p := min_le_right _ _
  have hin : ∀ τ ∈ Icc (-τ₀) τ₀, s₀ + τ ∈ Icc p q := fun τ hτ' =>
    ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
  have hσc : ContinuousOn σ (Icc (-τ₀) τ₀) := fun τ hτ' =>
    (ContinuousAt.comp (g := pushPath F w a) (h.continuousAt_pushPath (hsub (hin τ hτ')))
      (by fun_prop : ContinuousAt (fun τ : ℝ => s₀ + τ) τ)).continuousWithinAt
  have hPc : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, P v = P u := hP.1
  have key := (HS.sub_eq_of_crossing_path hCcl hPc (hc.injective _) (hc.contMDiff _)
    (hc.velocity_ne_zero _) hjump hloc (mem_chart_source ℂ y₀) hτ hσc
    (by simp [σ, ← hc₀, hy₀])
    (fun τ hτ' hτ0 => hoff _ (hin τ hτ') (by simpa using hτ0)) hσ).1 him
  have hpc : ∀ {x y : ℝ}, p ≤ x → x ≤ y → y ≤ q → s₀ ∉ Icc x y →
      P (pushPath F w a y) = P (pushPath F w a x) := fun hx hxy hy hne =>
    eq_of_path_notMem hPc
      (fun s hs => (h.continuousAt_pushPath
        (hsub ⟨hx.trans hs.1, hs.2.trans hy⟩)).continuousWithinAt) hxy
      fun s hs => hoff s ⟨hx.trans hs.1, hs.2.trans hy⟩ fun e => hne (e ▸ hs)
  rw [hpc (x := s₀ + τ₀) (by linarith) (by linarith) le_rfl (fun hh => by linarith [hh.1]),
    ← hpc (x := p) (y := s₀ + -τ₀) le_rfl (by linarith) (by linarith [hs₀.2])
      (fun hh => by linarith [hh.2])]
  exact key

/-- **A periodic domain at the basepoints**: from the `i`-th to the `j`-th it grows by `j - i`
times its coefficient at the flat graph. -/
theorem domain_sub_eq [Nonempty S] (ha : 0 < a) {c : Fin (t + 1) → Circle → S}
    (hc : IsCurveFamily c) {g : ℝ → ℝ} (hg : IsFlatGraph F w g)
    (hlast : c (Fin.last t) = graphCircle F.longitudeChart fun s => g (s / (2 * π)))
    (hother : ∀ k, ∀ x ∈ cross F.radius, F.torus x ∉ range (c (Fin.castSucc k)))
    {z : S} {P : S → ℤ} {ja jb jc : Fin (t + 1) → ℤ}
    (hP : HasPeriodicBoundary (fun k => h.map ∘ F.lower k) F.meridianSystem c z P ja jb jc)
    {i j : ℕ} (hi : i ≤ a) (hj : j ≤ a) :
    P (pushPoint F w a j) - P (pushPoint F w a i) = ((j : ℤ) - i) * jc (Fin.last t) := by
  have key : ∀ k ≤ a,
      P (pushPoint F w a k) = P (pushPoint F w a 0) + k * jc (Fin.last t) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have := h.domain_succ_sub ha hc hg hlast hother hP (show k < a from hk)
      rw [ih (by omega)] at this
      push_cast
      linarith
  rw [key i hi, key j hj]
  ring

omit [RiemannSurface S] in
/-- The middle curve of small width is flat. -/
theorem exists_isFlatGraph_middle :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → IsFlatGraph F w
      (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10)) := by
  have hw := h.pos
  have hle := h.le_radius
  have hr := F.radius_lt
  obtain ⟨ε₀, hε₀, hsmall⟩ := diagonalHeight_small (η := 1 / 8) (by norm_num) (by norm_num)
    (r := 3 / 2 * w) (by linarith) (c := 3 / 10) (by norm_num) (by norm_num)
    (δ := min (F.radius / 8) 1) (lt_min (by linarith) one_pos)
  refine ⟨min ε₀ F.radius, lt_min hε₀ F.radius_pos, fun ε hε hε' hlt => ?_⟩
  obtain ⟨hlt₀, hlt₁⟩ := lt_min_iff.1 hlt
  refine ⟨contDiff_diagonalHeight _ _ hε hε' _,
    fun u => ⟨-1, ?_⟩, fun u => diagonalHeight_mem_cross (by norm_num) (by norm_num) hε hε'
      (by norm_num) (by norm_num) hlt₁.le u, fun u hu => ?_⟩
  · have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) u 1
    push_cast at this ⊢
    linarith
  · obtain ⟨-, h₁, h₂⟩ := hsmall ε hε hε' hlt₀ u ⟨hu.1, by linarith [hu.2]⟩
    exact ⟨h₁.le.trans (min_le_left _ _), h₂.le.trans (min_le_right _ _)⟩

end IsPush

end FloerAnalysis.Winding

end
