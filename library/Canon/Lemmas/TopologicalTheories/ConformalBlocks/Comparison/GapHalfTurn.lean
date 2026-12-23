/-
Half twists seen from the gap between the last and the first standard point.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.EquatorExtension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.HalfTurnMotion

/-!
# Half twists in the chart opposite the gap

The chart centred opposite the middle between the last and the first standard point has all
standard points on the real axis, in increasing order.  A motion of the plane which exchanges two
neighbours there, the left one below the axis, keeps upward at them and leaves the others where
they are, ends at a diffeomorphism of the standard sphere which is isotopic to their half twist.

## Main definitions and results

* `BordismB.MarkedSurface.gapAngle n`, `BordismB.MarkedSurface.gapCoord n j`: the centre and the
  places of the points.
* `BordismB.MarkedSurface.exists_halfMotion_gap`: the motion of a half twist in this chart.
* `BordismB.MarkedSurface.exists_isotopic_halfTurn`: the criterion.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Set
open FarTopology.ConformalBlocks.PlanarMotion

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace BordismB

namespace MarkedSurface

/-- The angle opposite the middle between the last and the first of `n` standard points. -/
def gapAngle (n : ℕ) : ℝ :=
  Real.pi - Real.pi / n

/-- The place of a standard point on the real axis of the chart opposite the gap. -/
def gapCoord (n : ℕ) (l : Fin n) : ℝ :=
  Real.tan ((standardAngle n l - gapAngle n) / 2)

/-- Half the angle of a standard point from the centre of the chart is acute. -/
theorem half_standardAngle_sub_gapAngle_mem (n : ℕ) (l : Fin n) :
    (standardAngle n l - gapAngle n) / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast l.pos
  have hl : ((l : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast l.isLt
  have hl0 : (0 : ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
  have e : (standardAngle n l - gapAngle n) / 2 =
      Real.pi * (2 * (l : ℕ) + 1) / (2 * n) - Real.pi / 2 := by
    rw [standardAngle, gapAngle]
    field_simp
    ring
  rw [e]
  refine ⟨by linarith [show 0 < Real.pi * (2 * (l : ℕ) + 1) / (2 * n) by positivity], ?_⟩
  have : Real.pi * (2 * (l : ℕ) + 1) / (2 * n) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  linarith

/-- The places increase. -/
theorem strictMono_gapCoord (n : ℕ) : StrictMono (gapCoord n) := fun k l h => by
  obtain ⟨h1, -⟩ := half_standardAngle_sub_gapAngle_mem n k
  obtain ⟨-, h2⟩ := half_standardAngle_sub_gapAngle_mem n l
  refine Real.tan_lt_tan_of_lt_of_lt_pi_div_two h1 h2 ?_
  have h3 : standardAngle n k < standardAngle n l := by
    rw [standardAngle, standardAngle]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast h) Real.two_pi_pos)
      (by exact_mod_cast k.pos)
  linarith

/-- The chart puts the place on the standard point. -/
theorem equatorChart_gapCoord (n : ℕ) (l : Fin n) :
    equatorChart (gapAngle n) (gapCoord n l : ℂ) = standardPoint n l := by
  refine Subtype.ext ?_
  show chartVec (gapAngle n) _ = _
  rw [gapCoord, chartVec_tan _ _
    (Real.cos_pos_of_mem_Ioo (half_standardAngle_sub_gapAngle_mem n l)).ne', standardPoint_val,
    add_sub_cancel]

/-- The standard points are in the chart. -/
theorem standardPoint_ne_gap (n : ℕ) (l : Fin n) :
    standardPoint n l ≠ equatorChart (gapAngle n - Real.pi) 0 := fun h =>
  antipode_notMem_range _ ⟨_, (equatorChart_gapCoord n l).trans h⟩

/-- **A diffeomorphism which in the chart carries the places and upward is one of the standard
marked sphere.** -/
theorem isMarkedDiffeo_of_gap {n : ℕ} (σ : _root_.Equiv.Perm (Fin n)) {θ : Fin n → ℝ}
    (hθ : ∀ l, Complex.exp ((θ l : ℂ) * Complex.I) = 1) {f : ℂ → ℂ}
    (hf : Carries (fun l => (gapCoord n l : ℂ)) (fun l => (gapCoord n (σ l) : ℂ)) θ f)
    (hfd : ∀ l, DifferentiableAt ℝ f (gapCoord n l))
    (Φ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier)
    (ho : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) Φ)
    (hΦ : ∀ z, Φ (equatorChart (gapAngle n) z) = equatorChart (gapAngle n) (f z)) :
    Morphism.IsMarkedDiffeo (standardSphere n) (standardSphere n) Φ := by
  refine isMarkedDiffeo_of_charts Φ ho σ fun l => ?_
  obtain ⟨hl, c, hc, hcd⟩ := hf l
  rw [hθ, one_mul] at hcd
  exact ⟨gapAngle n, gapAngle n, gapCoord n l, gapCoord n (σ l), c, f, _, hc, hcd,
    equatorChart_gapCoord n l, equatorChart_gapCoord n _, hl, (hfd l).hasFDerivAt, .of_forall hΦ⟩

/-- The diffeomorphism of the standard marked sphere is `f` in the chart opposite the gap and
fixes the gap. -/
def GapExtends {n : ℕ} (φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n))
    (f : ℂ → ℂ) : Prop :=
  φ.1 (equatorChart (gapAngle n - Real.pi) 0) = equatorChart (gapAngle n - Real.pi) 0 ∧
    ∀ z, φ.1 (equatorChart (gapAngle n) z) = equatorChart (gapAngle n) (f z)

/-- The map in the chart determines the diffeomorphism. -/
theorem GapExtends.unique {n : ℕ}
    {φ ψ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)} {f : ℂ → ℂ}
    (hφ : GapExtends φ f) (hψ : GapExtends ψ f) : φ = ψ :=
  Morphism.MarkedDiffeo.ext_apply fun p => by
    rcases eq_antipode_or_mem_range (gapAngle n) p with rfl | ⟨z, rfl⟩
    · exact hφ.1.trans hψ.1.symm
    · exact (hφ.2 z).trans (hψ.2 z).symm

/-- A motion of the places which ends by permuting them and keeping upward extends. -/
theorem exists_gapExtends {n : ℕ} {F : ℝ → ℂ → ℂ} {a : Fin n → ℝ → ℝ}
    (hF : IsMotion (fun l => (gapCoord n l : ℂ)) F a) (σ : _root_.Equiv.Perm (Fin n))
    (hσ : ∀ l, F 1 (gapCoord n l) = gapCoord n (σ l))
    (hθ : ∀ l, Complex.exp ((a l 1 : ℂ) * Complex.I) = 1) :
    ∃ φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n), GapExtends φ (F 1) := by
  obtain ⟨Φ, -, hΦe, hΦ0, hΦo, -⟩ :=
    exists_chartFamily (gapAngle n) hF.toIsPlaneFamily hF.apply_zero
  exact ⟨⟨Φ 1, isMarkedDiffeo_of_gap σ hθ (fun l => ⟨hσ l, (hF.carries 1 l).2⟩)
    (fun l => hF.differentiable 1 _) (Φ 1) (hΦo 1) (hΦe 1)⟩, (hΦ0 1).self_of_nhds, hΦe 1⟩

/-- Joined maps give isotopic diffeomorphisms. -/
theorem exists_isotopic_of_gapJoined {n : ℕ} (σ : _root_.Equiv.Perm (Fin n)) {q : Fin n → ℂ}
    (hq : ∀ l, q l = (gapCoord n (σ l) : ℂ)) {θ : Fin n → ℝ}
    (hθ : ∀ l, Complex.exp ((θ l : ℂ) * Complex.I) = 1) {f g : ℂ → ℂ}
    (h : Joined (fun l => (gapCoord n l : ℂ)) q θ f g)
    {φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)} (hφ : GapExtends φ f) :
    ∃ ψ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n),
      GapExtends ψ g ∧ Morphism.Isotopic φ ψ := by
  obtain ⟨E, hE, hEc, hE0, hE1⟩ := h
  obtain ⟨E', hE', hl, hr⟩ := hE.exists_symm
  -- the family from the identity after `φ`
  obtain ⟨Φ, hΦ, hΦe, hΦ0, hΦo, hΦr⟩ := exists_chartFamily (gapAngle n)
    ((hE'.reparam (contDiff_const (c := (0 : ℝ)))).comp hE) (fun z => hr 0 z)
  have hX : ∀ τ z, (φ.1.trans (Φ τ)) (equatorChart (gapAngle n) z) =
      equatorChart (gapAngle n) (E τ z) := fun τ z => by
    show Φ τ (φ.1 (equatorChart (gapAngle n) z)) = _
    rw [hφ.2, hΦe]
    show equatorChart (gapAngle n) (E τ (E' 0 (f z))) = _
    rw [← hE0, hl]
  let G : ℝ → Morphism.MarkedDiffeo (standardSphere n) (standardSphere n) := fun τ =>
    ⟨φ.1.trans (Φ τ), isMarkedDiffeo_of_gap σ hθ
      (fun l => ⟨((hEc τ l).1).trans (hq l), (hEc τ l).2⟩) (fun l => hE.differentiable τ _) _
      (Manifold.Orientation.Preserves.diffeomorph_trans φ.2.1 (hΦo τ)) (hX τ)⟩
  have hgap : ∀ τ, (G τ).1 (equatorChart (gapAngle n - Real.pi) 0) =
      equatorChart (gapAngle n - Real.pi) 0 := fun τ => by
    show Φ τ (φ.1 _) = _
    rw [hφ.1]
    exact (hΦ0 τ).self_of_nhds
  exact ⟨G 1, ⟨hgap 1, fun z => (hX 1 z).trans (by rw [hE1])⟩, G,
    hΦ.comp (contMDiff_fst.prodMk (φ.1.contMDiff.comp contMDiff_snd)),
    Morphism.MarkedDiffeo.ext_apply fun p => hΦr (φ.1 p), rfl⟩

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- The middle of two neighbours and a step from it stay inside the chart. -/
theorem abs_gapSlope_mul_lt (j : Fin n) (hj : (j : ℕ) + 1 < n) :
    0 < Real.tan (Real.pi / (2 * n)) ∧
      |Real.tan ((standardAngle n j + Real.pi / n - gapAngle n) / 2) *
        Real.tan (Real.pi / (2 * n))| < 1 ∧
      Real.cos ((standardAngle n j + Real.pi / n - gapAngle n) / 2) ≠ 0 := by
  have hπ := Real.pi_pos
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  set q := Real.pi / (2 * n) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < Real.pi / 2 := by
    rw [hq, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  set d := (standardAngle n j + Real.pi / n - gapAngle n) / 2 with hd
  have hj' : ((j : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : (j : ℕ) + 2 ≤ n)
  have hval : d = (2 * ((j : ℕ) : ℝ) + 2) * q - Real.pi / 2 := by
    rw [hd, hq, standardAngle, gapAngle]
    field_simp
    ring
  have e : (2 * n : ℝ) * q = Real.pi := by
    rw [hq]
    field_simp
  have hd0 : -(Real.pi / 2) + q < d := by
    rw [hval]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (j : ℕ)) hq0.le]
  have hd1 : d < Real.pi / 2 - q := by
    rw [hval]
    nlinarith [mul_le_mul_of_nonneg_right hj' hq0.le]
  have hcd : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcq : 0 < Real.cos q := Real.cos_pos_of_mem_Ioo ⟨by linarith, hq1⟩
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two hq0 hq1, ?_, hcd.ne'⟩
  have h1 : 0 < Real.cos (d + q) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : 0 < Real.cos (d - q) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [Real.cos_add] at h1
  rw [Real.cos_sub] at h2
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_mul_div_comm, abs_div,
    abs_of_pos (mul_pos hcd hcq), div_lt_one (mul_pos hcd hcq), abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Near one of its two points the motion of a half twist is the turn of its small cap and then
that of the pair. -/
theorem eventually_halfMotion_pair (hn : 2 ≤ n) (j : Fin n) {l : Fin n}
    (hl : l = j ∨ l = j + 1) (τ : ℝ) :
    ∀ᶠ p in 𝓝 (standardPoint n l), halfMotion n j τ p =
      pairCap n j (Real.pi * τ) (pointCap n l (-(Real.pi * τ)) p) := by
  have hne : j ≠ j + 1 := fun h => by
    have h1 := congrArg Fin.val (add_left_cancel (h.symm.trans (add_zero j).symm))
    rw [Fin.val_one', Nat.mod_eq_of_lt hn] at h1
    simp at h1
  rcases hl with rfl | rfl
  · have h := ((pointCap n l (-(Real.pi * τ))).contMDiff.continuous.tendsto'
      _ _ (pointCap_standardPoint _ _)).eventually (eventually_pointCap_eq hne.symm)
    filter_upwards [h] with p hp
    rw [halfMotion_apply, neg_mul, pointCap_of_le (l + 1) _ hp.le]
  · filter_upwards [eventually_pointCap_eq hne] with p hp
    rw [halfMotion_apply, neg_mul, pointCap_of_le j _ hp.le]

/-- At one of its two points the motion of a half twist, read in the chart, turns the place round
the middle with the derivative of the change of centre. -/
theorem hasFDerivAt_halfMotion_gap (j : Fin n) (hj : (j : ℕ) + 1 < n) {l : Fin n}
    (hl : l = j ∨ l = j + 1) {e : ℝ}
    (hang : standardAngle n l = standardAngle n j + Real.pi / n + e)
    (hks : |Real.tan ((standardAngle n j + Real.pi / n - gapAngle n) / 2) *
      Real.tan (e / 2)| < 1) (he : Real.cos (e / 2) ≠ 0)
    (hce : Real.cos e = Real.cos (Real.pi / n)) (τ : ℝ) {f : ℂ → ℂ}
    (hf : ∀ w, halfMotion n j τ (equatorChart (gapAngle n) w) =
      equatorChart (gapAngle n) (f w)) :
    HasFDerivAt f (ContinuousLinearMap.mul ℝ ℂ
        (((1 - (Real.tan ((standardAngle n j + Real.pi / n - gapAngle n) / 2) : ℂ) *
          (Real.tan (e / 2) : ℝ)) / (1 - (Real.tan ((standardAngle n j + Real.pi / n -
            gapAngle n) / 2) : ℂ) *
          ((Real.tan (e / 2) : ℝ) * Complex.exp ((Real.pi * τ : ℝ) * Complex.I)))) ^ 2))
        (gapCoord n l : ℂ) ∧
      f (gapCoord n l : ℂ) = equatorMobius
        (Real.tan ((standardAngle n j + Real.pi / n - gapAngle n) / 2))
        ((Real.tan (e / 2) : ℝ) * Complex.exp ((Real.pi * τ : ℝ) * Complex.I)) := by
  obtain ⟨-, -, hc⟩ := abs_gapSlope_mul_lt j hj
  have hn2 : 2 ≤ n := by omega
  set β := gapAngle n with hβ
  set μ := standardAngle n j + Real.pi / n with hμ
  set k := Real.tan ((μ - β) / 2) with hk
  set s := Real.tan (e / 2) with hs
  set E := Complex.exp ((Real.pi * τ : ℝ) * Complex.I) with hE
  set E' := Complex.exp ((-(Real.pi * τ) : ℝ) * Complex.I) with hE'
  set x : ℂ := equatorMobius k (s : ℂ) with hx
  have hn : ∀ u : ℂ, ‖u‖ = 1 → 1 - (k : ℂ) * (s * u) ≠ 0 := fun u hu h => by
    have h2 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_mul, norm_mul, hu, Complex.norm_real, Complex.norm_real, norm_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul] at h2
    linarith
  have h1 : 1 - (k : ℂ) * (s : ℂ) ≠ 0 := by simpa using hn 1 (by simp)
  have hk2 : (1 : ℂ) + (k : ℂ) ^ 2 ≠ 0 := by
    have : (1 + k ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hmark : (gapCoord n l : ℂ) = x := by
    refine injective_equatorChart β (Subtype.ext ?_)
    rw [equatorChart_gapCoord]
    show (standardPoint n l).1 = chartVec β (equatorMobius k _)
    rw [hk, ← equatorChart_add β hc h1, add_sub_cancel, hs, chartVec_tan _ _ he,
      standardPoint_val, hang]
  have hx0 : 1 - ((-k : ℝ) : ℂ) * x ≠ 0 := by
    have e : 1 - ((-k : ℝ) : ℂ) * x = (1 + (k : ℂ) ^ 2) / (1 - k * s) := by
      rw [hx, equatorMobius, eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]
      push_cast
      ring
    exact e ▸ div_ne_zero hk2 h1
  have hs0 : 1 - ((-s : ℝ) : ℂ) * (s : ℂ) ≠ 0 := by
    have : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    push_cast
    rw [neg_mul, sub_neg_eq_add, ← sq]
    exact_mod_cast this
  -- the places on the way
  have t1 : Tendsto (fun w => equatorMobius (-k) w) (𝓝 x) (𝓝 (s : ℂ)) := by
    have h := equatorMobius_equatorMobius_neg (-k) (w := (s : ℂ)) (by simpa using h1)
    rw [neg_neg] at h
    exact h ▸ (hasDerivAt_equatorMobius hx0).continuousAt.tendsto
  have t2 : Tendsto (fun w => equatorMobius (-s) (equatorMobius (-k) w)) (𝓝 x) (𝓝 0) := by
    have h : equatorMobius (-s) (s : ℂ) = 0 := by simp [equatorMobius]
    exact (h ▸ (hasDerivAt_equatorMobius hs0).continuousAt.tendsto).comp t1
  have t3 : Tendsto (fun w => equatorMobius (-s) (equatorMobius (-k) w) * E') (𝓝 x) (𝓝 0) := by
    simpa using t2.mul_const E'
  have t4 : Tendsto (fun w => equatorMobius s (equatorMobius (-s) (equatorMobius (-k) w) * E'))
      (𝓝 x) (𝓝 (s : ℂ)) := by
    have h : equatorMobius s 0 = (s : ℂ) := by simp [equatorMobius]
    exact (h ▸ (hasDerivAt_equatorMobius (k := s) (z := 0) (by simp)).continuousAt.tendsto).comp t3
  have hden : ∀ (c : ℝ) (z : ℂ), 1 - (c : ℂ) * z ≠ 0 → ∀ᶠ u in 𝓝 z, 1 - (c : ℂ) * u ≠ 0 :=
    fun c z h => ((Continuous.tendsto' (by fun_prop) _ _ rfl :
      Tendsto (fun u : ℂ => 1 - (c : ℂ) * u) (𝓝 z) _)).eventually_ne h
  have hcap : ∀ᶠ u : ℂ in 𝓝 0, Real.cos (Real.pi / (4 * n)) ≤
      ⟪Surface.equatorPoint (standardAngle n l), chartVec (standardAngle n l) u⟫ := by
    refine ((continuous_const.inner (contDiff_chartVec _).continuous).tendsto' 0 1
      (by simp [inner_chartVec])).eventually (Ici_mem_nhds ?_)
    rw [← Real.cos_zero]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith [Real.pi_pos]
  have hpair : ∀ᶠ u : ℂ in 𝓝 (s : ℂ), Real.cos (3 * Real.pi / (2 * n)) ≤
      ⟪Surface.equatorPoint μ, chartVec μ u⟫ := by
    have h0 : ⟪Surface.equatorPoint μ, chartVec μ (s : ℂ)⟫ = Real.cos (Real.pi / n) := by
      rw [hs, chartVec_tan μ e he, Surface.inner_equatorPoint, sub_add_cancel_left, Real.cos_neg,
        hce]
    refine ((continuous_const.inner (contDiff_chartVec _).continuous).tendsto' _ _ h0).eventually
      (Ici_mem_nhds ?_)
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
  have hev := ((contMDiff_equatorChart β).continuous.tendsto' x _
    ((congrArg _ hmark.symm).trans (equatorChart_gapCoord n l))).eventually
      (eventually_halfMotion_pair hn2 j hl τ)
  have t5 : Tendsto (fun w => equatorMobius s (equatorMobius (-s) (equatorMobius (-k) w) * E') * E)
      (𝓝 x) (𝓝 ((s : ℂ) * E)) := t4.mul_const E
  have hloc : f =ᶠ[𝓝 x] fun w => equatorMobius k
      (equatorMobius s (equatorMobius (-s) (equatorMobius (-k) w) * E') * E) := by
    filter_upwards [hev, hden (-k) x hx0, t1.eventually (hden (-s) _ hs0),
      t1.eventually (hden k _ h1), t2.eventually (hden s 0 (by simp)),
      t3.eventually (hden s 0 (by simp)),
      t5.eventually (hden k _ (hn E (Complex.norm_exp_ofReal_mul_I _))),
      t2.eventually hcap, t4.eventually hpair] with w hw d0 d1 a1 a2 a3 a5 c2 c4
    refine injective_equatorChart β ((hf w).symm.trans (hw.trans (Subtype.ext ?_)))
    set v1 := equatorMobius (-k) w
    set v2 := equatorMobius (-s) v1
    have u1 : equatorMobius k v1 = w := equatorMobius_equatorMobius_neg k d0
    have u2 : equatorMobius s v2 = v1 := equatorMobius_equatorMobius_neg s d1
    show (pairCap n j (Real.pi * τ) (pointCap n l
      (-(Real.pi * τ)) (equatorChart β w))).1 = chartVec β _
    rw [pairCap_val, pointCap_val]
    show Surface.equatorTurn μ _ (Surface.equatorTurn _ _ (chartVec β w)) = _
    have e1 : chartVec β w = chartVec (standardAngle n l) v2 := by
      conv_lhs => rw [← u1]
      rw [hk, ← equatorChart_add β hc a1, add_sub_cancel]
      conv_lhs => rw [← u2]
      rw [hs, ← equatorChart_add μ he a2, hang]
    rw [e1, equatorTurn_equatorChart, capAngle_of_le (cos_pointRadius n) c2, hang,
      equatorChart_add μ he a3, equatorTurn_equatorChart,
      capAngle_of_le (cos_pairRadius hn2) c4,
      show μ = β + (μ - β) by ring, equatorChart_add β hc a5]
  refine ⟨?_, ?_⟩
  · rw [hmark]
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hloc
    refine ((hasDerivAt_pairTurn hks τ).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext w
    simp [hE, mul_comm]
  · rw [hmark, hloc.eq_of_nhds]
    simp only [hx]
    have h := equatorMobius_equatorMobius_neg (-k) (w := (s : ℂ)) (by simpa using h1)
    rw [neg_neg] at h
    rw [h]
    simp [equatorMobius]

/-- The gap is outside the caps of the half twist of two neighbours. -/
theorem inner_gap_lt (j : Fin n) (hj : (j : ℕ) + 1 < n) :
    ⟪Surface.equatorPoint (standardAngle n j + Real.pi / n),
        (equatorChart (gapAngle n - Real.pi) 0).1⟫ < Real.cos (7 * Real.pi / (4 * n)) ∧
      ⟪Surface.equatorPoint (standardAngle n j), (equatorChart (gapAngle n - Real.pi) 0).1⟫ <
        Real.cos (Real.pi / (2 * n)) ∧
      ⟪Surface.equatorPoint (standardAngle n (j + 1)),
          (equatorChart (gapAngle n - Real.pi) 0).1⟫ < Real.cos (Real.pi / (2 * n)) := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hπ := Real.pi_pos
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have hj2 : ((j : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : (j : ℕ) + 2 ≤ n)
  have hg : (equatorChart (gapAngle n - Real.pi) 0).1 =
      Surface.equatorPoint (gapAngle n - Real.pi) := by
    have h := chartVec_tan (gapAngle n - Real.pi) 0 (by simp)
    simp only [zero_div, Real.tan_zero, Complex.ofReal_zero, add_zero] at h
    exact h
  -- an angle of `c` steps of a half is further off than `r` of them
  have key : ∀ c r : ℝ, 0 ≤ r → r < c → r + c < 2 * n → r ≤ n →
      Real.cos (c * (Real.pi / n)) < Real.cos (r * (Real.pi / n)) := by
    intro c r hr hrc hc hrn
    have hq : 0 < Real.pi / n := by positivity
    have e : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
    rcases le_total c n with h | h
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    · rw [← Real.cos_two_pi_sub (c * (Real.pi / n))]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  have hj1 : ((j + 1 : Fin n) : ℕ) = (j : ℕ) + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt hj]
  rw [hg, Surface.inner_equatorPoint, Surface.inner_equatorPoint, Surface.inner_equatorPoint,
    gapAngle]
  refine ⟨?_, ?_, ?_⟩
  · convert key (2 * (j : ℕ) + 2) (7 / 4) (by norm_num) (by linarith) (by linarith) (by linarith)
      using 2
    · rw [standardAngle]; field_simp; ring
    · field_simp
  · convert key (2 * (j : ℕ) + 1) (1 / 2) (by norm_num) (by linarith) (by linarith) (by linarith)
      using 2
    · rw [standardAngle]; field_simp; ring
    · field_simp
  · convert key (2 * (j : ℕ) + 3) (1 / 2) (by norm_num) (by linarith) (by linarith) (by linarith)
      using 2
    · rw [standardAngle, hj1]; push_cast; field_simp; ring
    · field_simp

/-- The motion of a half twist read in the chart opposite the gap: a family of the plane which
is the identity near the places of the other points. -/
theorem exists_halfMotion_planeFamily (hn : 2 ≤ n) (j : Fin n) (hj : (j : ℕ) + 1 < n) :
    ∃ F, IsPlaneFamily F ∧ (∀ z, F 0 z = z) ∧
      (∀ τ z, halfMotion n j τ (equatorChart (gapAngle n) z) =
        equatorChart (gapAngle n) (F τ z)) ∧
      (∀ τ, halfMotion n j τ (equatorChart (gapAngle n - Real.pi) 0) =
        equatorChart (gapAngle n - Real.pi) 0) ∧
      ∀ τ l, l ≠ j → l ≠ j + 1 → F τ =ᶠ[𝓝 (gapCoord n l : ℂ)] id := by
  set β := gapAngle n with hβ
  set μ := standardAngle n j + Real.pi / n with hμ
  -- what the motion fixes
  set g := equatorChart (β - Real.pi) 0 with hg
  set V : Set (ClosedOrientedManifold.sphere 2).carrier := {p |
    ⟪Surface.equatorPoint μ, p.1⟫ < Real.cos (7 * Real.pi / (4 * n)) ∧
    ⟪Surface.equatorPoint (standardAngle n j), p.1⟫ < Real.cos (Real.pi / (2 * n)) ∧
    ⟪Surface.equatorPoint (standardAngle n (j + 1)), p.1⟫ < Real.cos (Real.pi / (2 * n))}
  have hVfix : ∀ τ, ∀ p ∈ V, halfMotion n j τ p = p := fun τ p ⟨h1, h2, h3⟩ => by
    rw [halfMotion_apply, pointCap_of_le j _ h2.le, pointCap_of_le (j + 1) _ h3.le]
    exact Subtype.ext ((pairCap_val _ _ _ p).trans (Surface.equatorTurn_of_cos_eq_one
      (by rw [capAngle_of_ge (cos_pairRadius hn) h1.le, Real.cos_zero])))
  have hVg : V ∈ 𝓝 g := by
    obtain ⟨h1, h2, h3⟩ := inner_gap_lt j hj
    have hopen : ∀ (v : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
        IsOpen {p : (ClosedOrientedManifold.sphere 2).carrier | ⟪v, p.1⟫ < r} := fun v r =>
      isOpen_lt (continuous_const.inner continuous_subtype_val) continuous_const
    exact ((hopen _ _).inter ((hopen _ _).inter (hopen _ _))).mem_nhds ⟨h1, h2, h3⟩
  obtain ⟨F, hF, hFe⟩ := exists_chartPlaneFamily β (halfMotion n j) (contMDiff_halfMotion n j)
    hVg hVfix
  have hF0 : ∀ z, F 0 z = z := fun z =>
    injective_equatorChart β ((hFe 0 z).symm.trans (halfMotion_zero _ _ _))
  have hV : ∀ l, l ≠ j → l ≠ j + 1 → V ∈ 𝓝 (standardPoint n l) := fun l h₁ h₂ => by
    have hmid : ∀ᶠ p in 𝓝 (standardPoint n l),
        ⟪Surface.equatorPoint μ, p.1⟫ < Real.cos (7 * Real.pi / (4 * n)) := by
      refine (isOpen_lt (continuous_const.inner continuous_subtype_val)
        continuous_const).mem_nhds ?_
      show ⟪_, (standardPoint n l).1⟫ < _
      rw [standardPoint_val, Surface.inner_equatorPoint]
      have h3 : (3 : ℝ) ≤ n := by
        have hj1 : ((j + 1 : Fin n) : ℕ) = (j : ℕ) + 1 := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega),
            Nat.mod_eq_of_lt hj]
        have h1' := Fin.val_ne_of_ne h₁
        have h2' := Fin.val_ne_of_ne h₂
        have := l.isLt
        exact_mod_cast (by omega : 3 ≤ n)
      refine (cos_middle_sub_le h₁ h₂).trans_lt
        (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
      · rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_pos]
    filter_upwards [hmid, eventually_pointCap_eq h₁.symm, eventually_pointCap_eq h₂.symm]
      with p a b c using ⟨a, b, c⟩
  refine ⟨F, hF, hF0, hFe, fun τ => hVfix τ g (mem_of_mem_nhds hVg), fun τ l h₁ h₂ => ?_⟩
  have h := ((contMDiff_equatorChart β).continuous.tendsto' _ _
    (equatorChart_gapCoord n l)).eventually (hV l h₁ h₂)
  filter_upwards [h] with w hw
  exact injective_equatorChart β ((hFe τ w).symm.trans (hVfix τ _ hw))

/-- **The motion of a half twist in the chart opposite the gap**: the two neighbours change
places, the left one below the axis, the others rest, and at the end no upward ray has turned. -/
theorem exists_halfMotion_gap (hn : 2 ≤ n) (j : Fin n) (hj : (j : ℕ) + 1 < n) :
    ∃ F a, IsMotion (fun l => (gapCoord n l : ℂ)) F a ∧ (∀ l, a l 1 = 0) ∧
      (∀ τ l, l ≠ j → l ≠ j + 1 → F τ (gapCoord n l) = gapCoord n l) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, (F t (gapCoord n j)).im < 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < (F t (gapCoord n (j + 1))).im) ∧
      (∀ l, F 1 (gapCoord n l) = gapCoord n (_root_.Equiv.swap j (j + 1) l)) ∧
      GapExtends (halfTurn n hn j) (F 1) := by
  set β := gapAngle n with hβ
  set μ := standardAngle n j + Real.pi / n with hμ
  have hπ := Real.pi_pos
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hj1 : ((j + 1 : Fin n) : ℕ) = (j : ℕ) + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt hj]
  have hne : j ≠ j + 1 := fun h => by
    have := congrArg Fin.val h
    omega
  have hang1 : standardAngle n (j + 1) = μ + Real.pi / n := by
    rw [hμ, standardAngle, standardAngle, hj1]
    push_cast
    field_simp
    ring
  obtain ⟨F, hF, hF0, hFe, hFg, hFid⟩ := exists_halfMotion_planeFamily hn j hj
  obtain ⟨hr, hkr, -⟩ := abs_gapSlope_mul_lt j hj
  set k := Real.tan ((μ - β) / 2) with hk
  set r := Real.tan (Real.pi / (2 * n)) with hrdef
  -- the two moving points
  set e : Fin n → ℝ := fun l => if l = j then -(Real.pi / n) else Real.pi / n with hedef
  have hej : Real.tan (e j / 2) = -r := by
    simp only [hedef, if_pos rfl]
    rw [neg_div, Real.tan_neg, hrdef, div_div, mul_comm]
  have hej1 : Real.tan (e (j + 1) / 2) = r := by
    simp only [hedef, if_neg hne.symm]
    rw [hrdef, div_div, mul_comm]
  have habs : ∀ l, l = j ∨ l = j + 1 → |k * Real.tan (e l / 2)| < 1 := fun l hl => by
    rcases hl with rfl | rfl
    · rw [hej, mul_neg, abs_neg]
      exact hkr
    · rw [hej1]
      exact hkr
  have hpt := fun τ l (hl : l = j ∨ l = j + 1) => hasFDerivAt_halfMotion_gap j hj hl (e := e l)
    (by
      rcases hl with rfl | rfl
      · simp only [hedef, if_pos rfl]; ring
      · simp only [hedef, if_neg hne.symm]; rw [hang1, hμ])
    (habs l hl)
    (by
      have : |e l / 2| < Real.pi / 2 := by
        have h2 : Real.pi / n / 2 < Real.pi / 2 :=
          div_lt_div_of_pos_right (div_lt_self hπ (by linarith)) two_pos
        have h3 : 0 < Real.pi / n / 2 := by positivity
        simp only [hedef]
        split_ifs
        · rw [neg_div, abs_neg, abs_of_pos h3]
          exact h2
        · rwa [abs_of_pos h3]
      exact (Real.cos_pos_of_mem_Ioo (abs_lt.1 this)).ne')
    (by
      simp only [hedef]
      split_ifs
      · rw [Real.cos_neg]
      · rfl)
    τ (hFe τ)
  set L : Fin n → ℝ → ℂ := fun l τ => if l = j ∨ l = j + 1 then
    2 * Complex.log (1 - (k : ℂ) * (Real.tan (e l / 2) : ℝ)) - 2 * Complex.log (1 - (k : ℂ) *
      ((Real.tan (e l / 2) : ℝ) * Complex.exp ((Real.pi * τ : ℝ) * Complex.I))) else 0 with hL
  have hslit : ∀ l, (l = j ∨ l = j + 1) → ∀ u : ℂ, ‖u‖ = 1 →
      1 - (k : ℂ) * ((Real.tan (e l / 2) : ℝ) * u) ∈ Complex.slitPlane := fun l hl u hu => by
    refine Complex.mem_slitPlane_iff.2 (.inl ?_)
    have h1 := Complex.re_le_norm ((k : ℂ) * ((Real.tan (e l / 2) : ℝ) * u))
    rw [norm_mul, norm_mul, hu, Complex.norm_real, Complex.norm_real, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, ← abs_mul] at h1
    rw [Complex.sub_re, Complex.one_re]
    linarith [habs l hl]
  have hLs : ∀ l, ContDiff ℝ ∞ (L l) := fun l => by
    simp only [hL]
    split_ifs with hl
    · refine contDiff_const.sub (contDiff_const.mul (contDiff_iff_contDiffAt.2 fun τ => ?_))
      exact ((Complex.contDiffAt_log
        (hslit l hl _ (Complex.norm_exp_ofReal_mul_I _))).restrict_scalars
        ℝ).comp τ (contDiff_const.sub (contDiff_const.mul (contDiff_const.mul
          ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
            contDiff_const).cexp))).contDiffAt
    · exact contDiff_const
  set a : Fin n → ℝ → ℝ := fun l τ => (L l τ).im with ha
  have hrest : ∀ τ l, l ≠ j → l ≠ j + 1 → F τ (gapCoord n l) = gapCoord n l :=
    fun τ l h₁ h₂ => (hFid τ l h₁ h₂).eq_of_nhds
  have hderiv : ∀ τ l, HasFDerivAt (F τ) (Real.exp (L l τ).re • ContinuousLinearMap.mul ℝ ℂ
      (Complex.exp ((a l τ : ℂ) * Complex.I))) (gapCoord n l : ℂ) := fun τ l => by
    have hexp : Real.exp (L l τ).re • ContinuousLinearMap.mul ℝ ℂ
        (Complex.exp ((a l τ : ℂ) * Complex.I)) =
        ContinuousLinearMap.mul ℝ ℂ (Complex.exp (L l τ)) := by
      rw [← map_smul, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, ha,
        Complex.re_add_im]
    rw [hexp]
    by_cases hl : l = j ∨ l = j + 1
    · have hne' : ∀ u : ℂ, ‖u‖ = 1 → 1 - (k : ℂ) * ((Real.tan (e l / 2) : ℝ) * u) ≠ 0 :=
        fun u hu => Complex.slitPlane_ne_zero (hslit l hl u hu)
      have h1 := hne' 1 (by simp)
      rw [mul_one] at h1
      rw [hL]
      simp only [if_pos hl]
      rw [Complex.exp_sub, two_mul, two_mul, Complex.exp_add, Complex.exp_add,
        Complex.exp_log h1, Complex.exp_log (hne' _ (Complex.norm_exp_ofReal_mul_I _)), ← sq, ← sq,
        ← div_pow]
      exact (hpt τ l hl).1
    · have hev : F τ =ᶠ[𝓝 (gapCoord n l : ℂ)] id := by
        rw [not_or] at hl
        exact hFid τ l hl.1 hl.2
      refine ((hasFDerivAt_id _).congr_of_eventuallyEq hev).congr_fderiv ?_
      ext w
      simp [hL, if_neg hl]
  have hhalf : Complex.exp ((Real.pi * 1 : ℝ) * Complex.I) = -1 := by
    rw [mul_one, Complex.exp_pi_mul_I]
  refine ⟨F, a, ⟨hF, hF0, fun l => Complex.imCLM.contDiff.comp (hLs l), fun l => ?_,
    fun τ l => ⟨rfl, ?_⟩⟩, fun l => ?_, hrest, fun t ht => ?_, fun t ht => ?_, fun l => ?_,
    ?_, fun w => ?_⟩
  · simp only [ha, hL]
    split_ifs <;> simp
  · refine ⟨Real.exp (L l τ).re, Real.exp_pos _, ?_⟩
    rw [(hderiv τ l).fderiv]
    simp
  · simp only [ha, hL]
    split_ifs with hl
    · rw [Complex.sub_im, Complex.mul_im, Complex.mul_im, hhalf, Complex.log_im, Complex.log_im]
      have h := abs_lt.1 (habs l hl)
      have e1 : (1 : ℂ) - (k : ℂ) * (Real.tan (e l / 2) : ℝ) =
          ((1 - k * Real.tan (e l / 2) : ℝ) : ℂ) := by push_cast; ring
      have e2 : (1 : ℂ) - (k : ℂ) * ((Real.tan (e l / 2) : ℝ) * -1) =
          ((1 + k * Real.tan (e l / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [e1, e2, Complex.arg_ofReal_of_nonneg (by linarith [h.2]),
        Complex.arg_ofReal_of_nonneg (by linarith [h.1])]
      simp
    · simp
  · rw [(hpt t j (.inl rfl)).2, hej]
    exact im_equatorMobius_neg (by linarith) (by simpa [abs_mul] using hkr)
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · rw [(hpt t (j + 1) (.inr rfl)).2, hej1]
    exact im_equatorMobius_pos hr hkr ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · refine injective_equatorChart β ((hFe 1 _).symm.trans ?_)
    rw [equatorChart_gapCoord, equatorChart_gapCoord, halfMotion_one]
    exact (eventually_halfTurnMap hn j l).eq_of_nhds
  · show (halfTurnMap n j) _ = _
    rw [← halfMotion_one]
    exact hFg 1
  · show (halfTurnMap n j) _ = _
    rw [← hFe 1 w, halfMotion_one]

/-- **A motion which exchanges two neighbours like a half twist ends at one isotopic to it**: the
left one goes below the axis, both keep upward and the others stay where they are. -/
theorem exists_isotopic_halfTurn (hn : 2 ≤ n) (j : Fin n) (hj : (j : ℕ) + 1 < n) {G : ℝ → ℂ → ℂ}
    (hG : IsPlaneFamily G) (hG0 : ∀ z, G 0 z = z)
    (hup : ∀ τ l, ∃ (c : ℝ) (D : ℂ →L[ℝ] ℂ), 0 < c ∧ HasFDerivAt (G τ) D (gapCoord n l : ℂ) ∧
      D Complex.I = c • Complex.I)
    (hrest : ∀ τ l, l ≠ j → l ≠ j + 1 → G τ (gapCoord n l) = gapCoord n l)
    (hleft : ∀ t ∈ Ioo (0 : ℝ) 1, (G t (gapCoord n j)).im < 0)
    (hright : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (G t (gapCoord n (j + 1))).im)
    (hend : ∀ l, G 1 (gapCoord n l) = gapCoord n (_root_.Equiv.swap j (j + 1) l)) :
    ∃ φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n),
      GapExtends φ (G 1) ∧ Morphism.Isotopic φ (halfTurn n hn j) := by
  obtain ⟨F, a, hF, ha, hFrest, hFl, hFr, hFend, hFext⟩ := exists_halfMotion_gap hn j hj
  set x : Fin n → ℂ := fun l => (gapCoord n l : ℂ) with hx
  set σ := _root_.Equiv.swap j (j + 1)
  have hGm : IsMotion x G fun _ _ => 0 := ⟨hG, hG0, fun _ => contDiff_const, fun _ => rfl,
    fun τ l => ⟨rfl, by
      obtain ⟨c, D, hc, hD, hDI⟩ := hup τ l
      refine ⟨c, hc, ?_⟩
      rw [hx, hD.fderiv, hDI]
      simp⟩⟩
  have hθ : ∀ _l : Fin n, Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := fun _ => by simp
  obtain ⟨φ, hφ⟩ := exists_gapExtends hGm σ hend hθ
  have hxi : Function.Injective x := fun p q h =>
    (strictMono_gapCoord n).injective (Complex.ofReal_injective h)
  let H : Fin n → ℝ × ℝ → ℂ := fun l p => (1 - p.1) • G p.2 (x l) + p.1 • F p.2 (x l)
  have hone : ∀ (s : ℝ) (z : ℂ), (1 - s) • z + s • z = z := fun s z => by
    rw [← add_smul, sub_add_cancel, one_smul]
  have hH : ∀ l, Continuous (H l) := fun l =>
    ((continuous_const.sub continuous_fst).smul
      (hG.contDiff.continuous.comp (continuous_snd.prodMk continuous_const))).add
      (continuous_fst.smul
        (hF.contDiff.continuous.comp (continuous_snd.prodMk continuous_const)))
  have hinj : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Function.Injective fun l => H l p := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · intro p q h
      simp only [H, hG0, hF.apply_zero, hone] at h
      exact hxi h
    rcases ht.2.eq_or_lt with rfl | h1
    · intro p q h
      simp only [H, hx, hend, hFend, hone] at h
      exact σ.injective (hxi h)
    have him : ∀ l, (H l (s, t)).im = (1 - s) * (G t (x l)).im + s * (F t (x l)).im := fun l => by
      simp [H]
    have hneg : (H j (s, t)).im < 0 := by
      rw [him]
      rcases hs.2.eq_or_lt with rfl | h2
      · simpa using hFl t ⟨h0, h1⟩
      · nlinarith [hleft t ⟨h0, h1⟩, hFl t ⟨h0, h1⟩, hs.1]
    have hpos : 0 < (H (j + 1) (s, t)).im := by
      rw [him]
      rcases hs.2.eq_or_lt with rfl | h2
      · simpa using hFr t ⟨h0, h1⟩
      · nlinarith [hright t ⟨h0, h1⟩, hFr t ⟨h0, h1⟩, hs.1]
    have hreal : ∀ l, l ≠ j → l ≠ j + 1 → H l (s, t) = x l := fun l h₁ h₂ => by
      simp only [H, hx, hrest t l h₁ h₂, hFrest t l h₁ h₂, hone]
    intro p q h
    simp only at h
    have hi := congrArg Complex.im h
    by_cases hp : p = j
    · subst hp
      by_cases hq : q = p + 1
      · subst hq; linarith
      · by_contra hq'
        rw [hreal q (Ne.symm hq') hq] at hi
        simp [hx] at hi
        linarith
    by_cases hp' : p = j + 1
    · subst hp'
      by_cases hq : q = j
      · subst hq; linarith
      · by_contra hq'
        rw [hreal q hq (Ne.symm hq')] at hi
        simp [hx] at hi
        linarith
    rw [hreal p hp hp'] at h hi
    by_cases hq : q = j
    · subst hq; simp [hx] at hi; linarith
    by_cases hq' : q = j + 1
    · subst hq'; simp [hx] at hi; linarith
    rw [hreal q hq hq'] at h
    exact hxi h
  obtain ⟨g, g', j1, j2, j3⟩ := exists_joined_of_homotopic hGm hF
    (fun l => (hFend l).trans (hend l).symm) (fun l => ha l) H hH hinj
    (fun l t _ => by simp [H]) (fun l t _ => by simp [H])
    (fun l s _ => by simp only [H, hG0, hF.apply_zero, hone])
    (fun l s _ => by simp only [H, hx, hend, hFend, hone])
  obtain ⟨ψ, hψ, i1⟩ := exists_isotopic_of_gapJoined σ hend hθ j1 hφ
  obtain ⟨ψ', hψ', i2⟩ := exists_isotopic_of_gapJoined σ hend hθ j2 hψ
  obtain ⟨ψ'', hψ'', i3⟩ := exists_isotopic_of_gapJoined σ hend hθ j3 hFext
  rw [← hψ'.unique hψ''] at i3
  exact ⟨φ, hφ, i1.trans (i2.trans i3.symm)⟩

end MarkedSurface

end BordismB

end
