/-
Pushing a compact subset of a manifold with boundary into the interior by embeddings.
-/
import Canon.Lemmas.Manifold.ChartExtension
import Canon.Lemmas.Manifold.InteriorPush
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Pushing compact sets into the interior by embeddings

Let `M` be a Hausdorff manifold with boundary or corners, modelled on a finite-dimensional real
vector space.  A compact subset of `M` can be moved off the boundary by an isotopy of
embeddings of `M` into itself that starts at the identity.  In a chart the range of the model is
a closed convex set with non-empty interior, and the points near a given point are moved along
a vector pointing to an interior point of the range, by an amount that a bump function damps to
zero; a short move is injective with injective derivative.  Finitely many such moves, one after
the other, push a compact set into the interior.

## Main definitions

* `Manifold.dampedPush f v c`: the self-map `y ↦ y + (c f(y)) v` of a normed space.
* `Manifold.IsPushOn I V ψ`: the smooth family of embeddings `ψ u` of `M` into itself starts at
  the identity, keeps interior points interior, fixes the points outside `V`, and for `u > 0`
  sends the points of `V` to interior points.

## Main results

* `Manifold.injective_dampedPush`, `Manifold.injective_fderiv_dampedPush`: a damped push along a
  short vector is injective, and so is its derivative at every point.
* `Manifold.contMDiff_chartExtend_of_target`: a smooth family of self-maps of the model vector
  space which fix the points of a chart target outside a compact subset of it extends to a
  smooth family of self-maps of the manifold.
* `Manifold.IsPushOn.comp`: a push of `V` followed by a push of `V'` is a push of `V ∪ V'`.
* `Manifold.exists_isPushOn_nhds`: every point has an open neighbourhood with a push.
* `Manifold.exists_isPushOn_of_isCompact`: every compact set lies in an open set with a push.
* `Manifold.exists_inward_push`: for every compact set `C` there is a smooth family of
  embeddings of `M` into itself, starting at the identity and keeping interior points interior,
  which sends `C` into the interior at every positive time.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Metric Function

noncomputable section

namespace Manifold

/-! ### The push of a vector space along a vector, damped by a function -/

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The self-map `y ↦ y + (c f(y)) v` of a normed space: every point is moved in the direction
of the vector `v`, by the amount `c f(y)`. -/
def dampedPush (f : E → ℝ) (v : E) (c : ℝ) (y : E) : E := y + (c * f y) • v

/-- If `f` is `C`-Lipschitz and `|c| C ‖v‖ < 1`, the damped push is injective. -/
theorem injective_dampedPush {f : E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) {v : E} {c : ℝ}
    (hc : |c| * C * ‖v‖ < 1) : Injective (dampedPush f v c) := by
  intro y y' h
  have h1 : y - y' = (c * (f y' - f y)) • v := by
    have h2 : y + (c * f y) • v = y' + (c * f y') • v := h
    rw [mul_sub, sub_smul, eq_sub_iff_add_eq, sub_add_eq_add_sub, sub_eq_iff_eq_add, h2,
      add_comm]
  have h3 : ‖y - y'‖ ≤ |c| * C * ‖v‖ * ‖y - y'‖ := by
    calc ‖y - y'‖ = |c| * |f y' - f y| * ‖v‖ := by
          rw [h1, norm_smul, Real.norm_eq_abs, abs_mul]
      _ ≤ |c| * (C * ‖y - y'‖) * ‖v‖ := by
          have h4 : |f y' - f y| ≤ C * ‖y - y'‖ := by
            have := hf.dist_le_mul y' y
            rwa [Real.dist_eq, dist_eq_norm, norm_sub_rev] at this
          gcongr
      _ = |c| * C * ‖v‖ * ‖y - y'‖ := by ring
  have h5 : ‖y - y'‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖y - y'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

/-- The derivative of the damped push. -/
theorem hasFDerivAt_dampedPush {f : E → ℝ} (hf : Differentiable ℝ f) (v : E) (c : ℝ) (y : E) :
    HasFDerivAt (dampedPush f v c)
      (ContinuousLinearMap.id ℝ E + (c • fderiv ℝ f y).smulRight v) y := by
  have h1 : HasFDerivAt (fun y => c * f y) (c • fderiv ℝ f y) y :=
    (hf y).hasFDerivAt.const_mul c
  exact (hasFDerivAt_id y).add (h1.smul_const v)

/-- If `f` is differentiable and `C`-Lipschitz and `|c| C ‖v‖ < 1`, the derivative of the damped
push is injective at every point. -/
theorem injective_fderiv_dampedPush {f : E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hd : Differentiable ℝ f) {v : E} {c : ℝ} (hc : |c| * C * ‖v‖ < 1) (y : E) :
    Injective (fderiv ℝ (dampedPush f v c) y) := by
  rw [(hasFDerivAt_dampedPush hd v c y).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h1 : w = -((c * fderiv ℝ f y w) • v) := by
    have h2 : w + (c * fderiv ℝ f y w) • v = 0 := by simpa using hw
    exact eq_neg_of_add_eq_zero_left h2
  have h3 : ‖w‖ ≤ |c| * C * ‖v‖ * ‖w‖ := by
    calc ‖w‖ = |c| * |fderiv ℝ f y w| * ‖v‖ := by
          conv_lhs => rw [h1]
          rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_mul]
      _ ≤ |c| * (C * ‖w‖) * ‖v‖ := by
          have h4 : |fderiv ℝ f y w| ≤ C * ‖w‖ := by
            have := (fderiv ℝ f y).le_opNorm w
            rw [Real.norm_eq_abs] at this
            exact this.trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf)
              (norm_nonneg w))
          gcongr
      _ = |c| * C * ‖v‖ * ‖w‖ := by ring
  by_contra hne
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hne
  nlinarith

end VectorSpace

/-! ### Extension of chart maps which are the identity outside a compact set of the target -/

section ChartExtend

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- At a point `x` of the chart domain, the extension of a map `g` is `g` read in the chart, as
soon as `g` fixes the chart coordinate of `x` if this coordinate lies outside `K`. -/
theorem chartExtend_of_mem_source_of_imp {a : S} {K : Set E} {g : E → E} {x : S}
    (hx : x ∈ (extChartAt I a).source)
    (hg : extChartAt I a x ∉ K → g (extChartAt I a x) = extChartAt I a x) :
    chartExtend I a K g x = (extChartAt I a).symm (g (extChartAt I a x)) := by
  unfold chartExtend
  by_cases hK : extChartAt I a x ∈ K
  · rw [if_pos ⟨hx, hK⟩]
  · rw [if_neg (fun h => hK h.2), hg hK, (extChartAt I a).left_inv hx]

/-- The extension of a smooth family of self-maps of the model vector space is smooth in the
parameter and the point together, if each map sends the compact subset `K` of the chart target
into itself and fixes the points of the chart target outside `K`.  Nothing is asked outside the
chart target, so that `K` may meet the boundary of the range of the model. -/
theorem contMDiff_chartExtend_of_target [IsManifold I ∞ S] [T2Space S] {a : S} {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I a).target) {g : V × E → E}
    (hg : ContDiff ℝ ∞ g) (hid : ∀ v, ∀ y ∈ (extChartAt I a).target, y ∉ K → g (v, y) = y)
    (hmap : ∀ v y, y ∈ K → g (v, y) ∈ K) :
    ContMDiff (𝓘(ℝ, V).prod I) I ∞
      (fun p : V × S => chartExtend I a K (fun y => g (p.1, y)) p.2) := by
  set φ := extChartAt I a with hφ
  have hK' : IsClosed (φ.symm '' K) :=
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hKt)).isClosed
  have hmaps : ∀ v y, y ∈ φ.target → g (v, y) ∈ φ.target := by
    intro v y hy
    by_cases hyK : y ∈ K
    · exact hKt (hmap v y hyK)
    · rw [hid v y hy hyK]; exact hy
  intro p
  by_cases hx : p.2 ∈ φ.source
  · have h1 : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, V × E) ∞ (fun q : V × S => (q.1, φ q.2))
        (univ ×ˢ φ.source) := by
      refine ContMDiffOn.prodMk_space contMDiff_fst.contMDiffOn ?_
      refine (contMDiffOn_extChartAt (x := a)).comp contMDiff_snd.contMDiffOn ?_
      intro q hq
      have := hq.2
      rw [hφ, extChartAt_source] at this
      exact this
    have h2 : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, E) ∞ (fun q : V × S => g (q.1, φ q.2))
        (univ ×ˢ φ.source) :=
      hg.contMDiff.comp_contMDiffOn h1
    have h3 : ContMDiffOn (𝓘(ℝ, V).prod I) I ∞ (fun q : V × S => φ.symm (g (q.1, φ q.2)))
        (univ ×ˢ φ.source) :=
      (contMDiffOn_extChartAt_symm a).comp h2
        (fun q hq => hmaps _ _ (φ.map_source hq.2))
    have hopen : IsOpen ((univ : Set V) ×ˢ φ.source) :=
      isOpen_univ.prod (isOpen_extChartAt_source a)
    have hmem : (univ : Set V) ×ˢ φ.source ∈ 𝓝 p := hopen.mem_nhds ⟨mem_univ _, hx⟩
    refine (h3.contMDiffAt hmem).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with q hq
    exact chartExtend_of_mem_source_of_imp hq.2 (hid q.1 _ (φ.map_source hq.2))
  · have hx' : p.2 ∉ φ.symm '' K := by
      rintro ⟨y, hy, hyx⟩
      exact hx (hyx ▸ φ.map_target (hKt hy))
    have hopen : IsOpen ((univ : Set V) ×ˢ (φ.symm '' K)ᶜ) := isOpen_univ.prod hK'.isOpen_compl
    have hmem : (univ : Set V) ×ˢ (φ.symm '' K)ᶜ ∈ 𝓝 p := hopen.mem_nhds ⟨mem_univ _, hx'⟩
    refine (contMDiff_snd.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with q hq
    exact chartExtend_of_notMem hq.2

end ChartExtend

/-! ### Pushes of a manifold -/

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The maps `ψ u : M → M`, `u` real, *push the subset `V` into the interior* of the manifold
`M`: the point `ψ u x` depends smoothly on `(u, x)`; `ψ 0` is the identity; every `ψ u` is
injective with injective differential at every point, and sends interior points to interior
points; for `u > 0` it sends the points of `V` to interior points; and it fixes the points
outside `V`. -/
structure IsPushOn (I : ModelWithCorners ℝ E H) (V : Set M) (ψ : ℝ → M → M) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2)
  zero : ∀ x, ψ 0 x = x
  injective : ∀ u, Injective (ψ u)
  injective_mfderiv : ∀ u x, Injective (mfderiv I I (ψ u) x)
  isInteriorPoint : ∀ u x, I.IsInteriorPoint x → I.IsInteriorPoint (ψ u x)
  isInteriorPoint_of_mem : ∀ u, 0 < u → ∀ x ∈ V, I.IsInteriorPoint (ψ u x)
  eq_self : ∀ u x, x ∉ V → ψ u x = x

/-- The constant family of identity maps pushes the empty set into the interior. -/
theorem isPushOn_id : IsPushOn I (∅ : Set M) fun (_ : ℝ) (x : M) => x where
  contMDiff := contMDiff_snd
  zero _ := rfl
  injective _ := injective_id
  injective_mfderiv u x := by
    have h : mfderiv I I (fun x : M => x) x = ContinuousLinearMap.id ℝ (TangentSpace I x) :=
      mfderiv_id
    rw [h]
    exact injective_id
  isInteriorPoint _ _ h := h
  isInteriorPoint_of_mem _ _ _ h := absurd h (notMem_empty _)
  eq_self _ _ _ := rfl

/-- Each map of a push is smooth. -/
theorem IsPushOn.contMDiff_apply {V : Set M} {ψ : ℝ → M → M} (h : IsPushOn I V ψ) (u : ℝ) :
    ContMDiff I I ∞ (ψ u) :=
  h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- A push of `V` followed by a push of `V'` is a push of `V ∪ V'`. -/
theorem IsPushOn.comp {V V' : Set M} {ψ ψ' : ℝ → M → M} (h : IsPushOn I V ψ)
    (h' : IsPushOn I V' ψ') : IsPushOn I (V ∪ V') fun u => ψ' u ∘ ψ u where
  contMDiff := h'.contMDiff.comp (contMDiff_fst.prodMk h.contMDiff)
  zero x := by simp [h.zero, h'.zero]
  injective u := (h'.injective u).comp (h.injective u)
  injective_mfderiv u x := by
    have hc : mfderiv I I (ψ' u ∘ ψ u) x =
        (mfderiv I I (ψ' u) (ψ u x)).comp (mfderiv I I (ψ u) x) :=
      mfderiv_comp x ((h'.contMDiff_apply u).mdifferentiableAt (by simp))
        ((h.contMDiff_apply u).mdifferentiableAt (by simp))
    rw [hc]
    exact (h'.injective_mfderiv u _).comp (h.injective_mfderiv u x)
  isInteriorPoint u x hx := h'.isInteriorPoint u _ (h.isInteriorPoint u x hx)
  isInteriorPoint_of_mem u hu x hx := by
    by_cases hxV : x ∈ V
    · exact h'.isInteriorPoint u _ (h.isInteriorPoint_of_mem u hu x hxV)
    · have hx' : x ∈ V' := hx.resolve_left hxV
      change I.IsInteriorPoint (ψ' u (ψ u x))
      rw [h.eq_self u x hxV]
      exact h'.isInteriorPoint_of_mem u hu x hx'
  eq_self u x hx := by
    change ψ' u (ψ u x) = x
    rw [h.eq_self u x fun hV => hx (Or.inl hV), h'.eq_self u x fun hV => hx (Or.inr hV)]

section Local

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- **The local push.**  Every point `a` of a Hausdorff manifold has an open neighbourhood `V`
which some family of maps pushes into the interior.  In the chart at `a` the maps are damped
pushes `y ↦ y + (s(u) δ f(y)) v`, where `f` is a bump function at the coordinate `c` of `a`,
`v = z₀ - c` points to an interior point `z₀` of the range of the model, which is convex, `s` is
a smooth step and `δ > 0` is small. -/
theorem exists_isPushOn_nhds (a : M) :
    ∃ (V : Set M) (ψ : ℝ → M → M), IsOpen V ∧ a ∈ V ∧ IsPushOn I V ψ := by
  have hI1 : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  set e := extChartAt I a with he
  set c := e a with hc
  have hct : c ∈ e.target := mem_extChartAt_target (I := I) a
  have hrange : e.target ⊆ range I := extChartAt_target_subset_range (I := I) a
  obtain ⟨z₀, hz₀⟩ := I.nonempty_interior
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z₀ hz₀
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) a)
  set v := z₀ - c with hv
  set r := min (ε / 3) ρ with hr
  have hr0 : 0 < r := lt_min (by positivity) hρ
  have hrε : 2 * r < ε := by
    have := min_le_left (ε / 3) ρ
    linarith
  have hrρ : r ≤ ρ := min_le_right _ _
  let f : ContDiffBump c := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport f.hasCompactSupport
    (f.contDiff (n := 1)) (by norm_num)
  set N := ‖v‖ + 1 with hN
  have hN0 : 0 < N := by positivity
  set δ := min 1 (min (r / N) (1 / (2 * (C + 1) * N))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδr : δ * ‖v‖ ≤ r := by
    have h1 : δ ≤ r / N := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ * N ≤ r := (le_div_iff₀ hN0).1 h1
    nlinarith [norm_nonneg v]
  have hδC : δ * C * ‖v‖ < 1 := by
    have h1 : δ ≤ 1 / (2 * (C + 1) * N) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ * (2 * (C + 1) * N) ≤ 1 := (le_div_iff₀ (by positivity)).1 h1
    have h3 : (0 : ℝ) ≤ C := C.coe_nonneg
    nlinarith [norm_nonneg v, mul_nonneg h3 (norm_nonneg v)]
  -- the damped pushes in the chart
  set K := closedBall c (2 * r) ∩ range I with hK
  have hKc : IsCompact K := (isCompact_closedBall c (2 * r)).inter_right I.isClosed_range
  have hKt : K ⊆ e.target := fun y hy =>
    hεt ⟨lt_of_le_of_lt (mem_closedBall.1 hy.1) hrε, hy.2⟩
  let g : ℝ × E → E := fun p => dampedPush f v (Real.smoothTransition p.1 * δ) p.2
  have hg : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × E => Real.smoothTransition p.1 * δ * f p.2 :=
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).mul
        (f.contDiff.comp contDiff_snd)
    exact contDiff_snd.add (h1.smul contDiff_const)
  have hs0 : ∀ u, 0 ≤ Real.smoothTransition u * δ := fun u =>
    mul_nonneg (Real.smoothTransition.nonneg u) hδ0.le
  have hsδ : ∀ u, Real.smoothTransition u * δ ≤ δ := fun u => by
    have := Real.smoothTransition.le_one u
    nlinarith
  have hlip : ∀ u, |Real.smoothTransition u * δ| * C * ‖v‖ < 1 := fun u => by
    rw [abs_of_nonneg (hs0 u)]
    have h3 : (0 : ℝ) ≤ C * ‖v‖ := mul_nonneg C.coe_nonneg (norm_nonneg v)
    have h4 := hsδ u
    nlinarith
  -- outside the ball of radius `r` nothing moves
  have hfix : ∀ u y, y ∉ ball c r → g (u, y) = y := by
    intro u y hy
    have h1 : f y = 0 := f.zero_of_le_dist (not_lt.1 hy)
    change y + (Real.smoothTransition u * δ * f y) • v = y
    rw [h1, mul_zero, zero_smul, add_zero]
  -- inside, the points of the range move inwards and stay near `c`
  have hmove : ∀ u y, y ∈ range I → y ∈ ball c r →
      g (u, y) ∈ closedBall c (2 * r) ∧ g (u, y) ∈ range I ∧
        (0 < u → g (u, y) ∈ interior (range I)) ∧
        (y ∈ interior (range I) → g (u, y) ∈ interior (range I)) := by
    intro u y hyI hy
    set t := Real.smoothTransition u * δ * f y with ht
    have hgt : g (u, y) = y + t • v := rfl
    have hfy : 0 < f y := f.pos_of_mem_ball hy
    have ht0 : 0 ≤ t := mul_nonneg (hs0 u) hfy.le
    have htδ : t ≤ δ := by
      have h1 := f.le_one (x := y)
      have h2 := hsδ u
      have h3 := hs0 u
      nlinarith
    have hyv : y + v ∈ interior (range I) := by
      apply hball
      rw [mem_ball, dist_eq_norm, hv]
      have h1 : y + (z₀ - c) - z₀ = y - c := by abel
      rw [h1, ← dist_eq_norm]
      exact lt_of_lt_of_le (mem_ball.1 hy) hrρ
    have hin : 0 < t → y + t • v ∈ interior (range I) := fun htpos =>
      I.convex_range.add_smul_mem_interior hyI hyv ⟨htpos, htδ.trans hδ1⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hgt, mem_closedBall, dist_eq_norm]
      have h1 : y + t • v - c = (y - c) + t • v := by abel
      rw [h1]
      have h2 : ‖y - c‖ < r := by
        rw [← dist_eq_norm]
        exact mem_ball.1 hy
      have h3 : ‖t • v‖ ≤ r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        exact (mul_le_mul_of_nonneg_right htδ (norm_nonneg v)).trans hδr
      have h4 := norm_add_le (y - c) (t • v)
      linarith
    · rcases ht0.eq_or_lt with h0 | h0
      · rw [hgt, ← h0, zero_smul, add_zero]
        exact hyI
      · rw [hgt]
        exact interior_subset (hin h0)
    · intro hu
      rw [hgt]
      exact hin (mul_pos (mul_pos (Real.smoothTransition.pos_of_pos hu) hδ0) hfy)
    · intro hyint
      rcases ht0.eq_or_lt with h0 | h0
      · rw [hgt, ← h0, zero_smul, add_zero]
        exact hyint
      · rw [hgt]
        exact hin h0
  have hid : ∀ u, ∀ y ∈ e.target, y ∉ K → g (u, y) = y := by
    intro u y hyt hyK
    refine hfix u y fun hy => hyK ⟨?_, hrange hyt⟩
    exact mem_closedBall.2 ((mem_ball.1 hy).le.trans (by linarith))
  have hmap : ∀ u y, y ∈ K → g (u, y) ∈ K := by
    intro u y hy
    by_cases hyb : y ∈ ball c r
    · exact ⟨(hmove u y hy.2 hyb).1, (hmove u y hy.2 hyb).2.1⟩
    · rw [hfix u y hyb]
      exact hy
  have hmaps : ∀ u y, y ∈ e.target → g (u, y) ∈ e.target := by
    intro u y hy
    by_cases hyK : y ∈ K
    · exact hKt (hmap u y hyK)
    · rw [hid u y hy hyK]
      exact hy
  -- a point of the target which the push has moved into the interior of the range lies in
  -- the interior of the target
  have hintt : ∀ z, z ∈ closedBall c (2 * r) → z ∈ interior (range I) → z ∈ interior e.target := by
    intro z hz hzi
    have hopen : IsOpen (ball c ε ∩ interior (range I)) := isOpen_ball.inter isOpen_interior
    have hsub : ball c ε ∩ interior (range I) ⊆ e.target := fun w hw =>
      hεt ⟨hw.1, interior_subset hw.2⟩
    exact interior_maximal hsub hopen ⟨lt_of_le_of_lt (mem_closedBall.1 hz) hrε, hzi⟩
  -- the family of maps of the manifold
  set ψ : ℝ → M → M := fun u => chartExtend I a K fun y => g (u, y) with hψ
  have hsrc : ∀ u x, x ∈ e.source → ψ u x = e.symm (g (u, e x)) := fun u x hx =>
    chartExtend_of_mem_source_of_imp hx (hid u _ (e.map_source hx))
  have hnsrc : ∀ u x, x ∉ e.source → ψ u x = x := fun u x hx =>
    chartExtend_of_notMem fun ⟨y, hy, hyx⟩ => hx (hyx ▸ e.map_target (hKt hy))
  have hsrc_mem : ∀ u x, x ∈ e.source → ψ u x ∈ e.source := fun u x hx => by
    rw [hsrc u x hx]
    exact e.map_target (hmaps u _ (e.map_source hx))
  have hcoord : ∀ u x, x ∈ e.source → e (ψ u x) = g (u, e x) := fun u x hx => by
    rw [hsrc u x hx]
    exact e.right_inv (hmaps u _ (e.map_source hx))
  have hsmooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) :=
    contMDiff_chartExtend_of_target hKc hKt hg hid hmap
  have hsmooth_u : ∀ u, ContMDiff I I ∞ (ψ u) := fun u =>
    hsmooth.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨e.source ∩ e ⁻¹' ball c r, ψ, isOpen_extChartAt_preimage' a isOpen_ball,
    ⟨mem_extChartAt_source a, mem_ball_self hr0⟩, ?_⟩
  refine ⟨hsmooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- at time `0`
    intro x
    by_cases hx : x ∈ e.source
    · rw [hsrc 0 x hx]
      have h0 : g (0, e x) = e x := by
        change e x + (Real.smoothTransition 0 * δ * f (e x)) • v = e x
        rw [Real.smoothTransition.zero, zero_mul, zero_mul, zero_smul, add_zero]
      rw [h0, e.left_inv hx]
    · exact hnsrc 0 x hx
  · -- injectivity
    intro u x x' hxx'
    by_cases hx : x ∈ e.source <;> by_cases hx' : x' ∈ e.source
    · have h1 : g (u, e x) = g (u, e x') := by
        rw [← hcoord u x hx, ← hcoord u x' hx', hxx']
      exact e.injOn hx hx' (injective_dampedPush hC (hlip u) h1)
    · exact absurd (hxx' ▸ hsrc_mem u x hx) (by rw [hnsrc u x' hx']; exact hx')
    · exact absurd (hxx' ▸ hsrc_mem u x' hx') (by rw [hnsrc u x hx]; exact hx)
    · rwa [hnsrc u x hx, hnsrc u x' hx'] at hxx'
  · -- the differential
    intro u x
    by_cases hx : x ∈ e.source
    · have hopen : e.source ∈ 𝓝 x := (isOpen_extChartAt_source a).mem_nhds hx
      have hev : (fun x' => e (ψ u x')) =ᶠ[𝓝 x] fun x' => g (u, e x') := by
        filter_upwards [hopen] with x' hx'
        exact hcoord u x' hx'
      have hsrcx : ψ u x ∈ (chartAt H a).source := by
        rw [← extChartAt_source I]
        exact hsrc_mem u x hx
      have hx0 : x ∈ (chartAt H a).source := by
        rwa [← extChartAt_source I]
      have he1 : MDifferentiableAt I 𝓘(ℝ, E) e (ψ u x) := mdifferentiableAt_extChartAt hsrcx
      have he2 : MDifferentiableAt I 𝓘(ℝ, E) e x := mdifferentiableAt_extChartAt hx0
      have hψd : MDifferentiableAt I I (ψ u) x := (hsmooth_u u).mdifferentiableAt (by simp)
      have hTd : Differentiable ℝ fun y => g (u, y) := fun y =>
        (hasFDerivAt_dampedPush (f.contDiff (n := 1)).differentiable_one v
          (Real.smoothTransition u * δ) y).differentiableAt
      have h1 : mfderiv I 𝓘(ℝ, E) (fun x' => e (ψ u x')) x =
          (mfderiv I 𝓘(ℝ, E) e (ψ u x)).comp (mfderiv I I (ψ u) x) :=
        mfderiv_comp x he1 hψd
      have h2 : mfderiv I 𝓘(ℝ, E) (fun x' => g (u, e x')) x =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => g (u, y)) (e x)).comp (mfderiv I 𝓘(ℝ, E) e x) :=
        mfderiv_comp x (hTd (e x)).mdifferentiableAt he2
      have h3 := hev.mfderiv_eq (I := I) (I' := 𝓘(ℝ, E))
      rw [h1, h2, mfderiv_eq_fderiv] at h3
      have key : ∀ w, mfderiv I 𝓘(ℝ, E) e (ψ u x) (mfderiv I I (ψ u) x w) =
          fderiv ℝ (fun y => g (u, y)) (e x) (mfderiv I 𝓘(ℝ, E) e x w) :=
        fun w => DFunLike.congr_fun h3 w
      intro w w' hww'
      have h4 := key w
      rw [hww', key w'] at h4
      have h6 := injective_fderiv_dampedPush hC (f.contDiff (n := 1)).differentiable_one (hlip u)
        (e x) h4
      exact (isInvertible_mfderiv_extChartAt hx).injective h6.symm
    · have hx' : x ∉ e.symm '' K := fun ⟨y, hy, hyx⟩ => hx (hyx ▸ e.map_target (hKt hy))
      have hcl : IsClosed (e.symm '' K) :=
        (hKc.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hKt)).isClosed
      have hev : ψ u =ᶠ[𝓝 x] id := by
        filter_upwards [hcl.isOpen_compl.mem_nhds hx'] with x' hx''
        exact chartExtend_of_notMem hx''
      have h1 : mfderiv I I (ψ u) x = mfderiv I I id x := hev.mfderiv_eq
      have h2 : mfderiv I I (id : M → M) x = ContinuousLinearMap.id ℝ (TangentSpace I x) :=
        mfderiv_id
      rw [h1, h2]
      exact injective_id
  · -- interior points stay interior
    intro u x hxi
    by_cases hx : x ∈ e.source
    · rw [hsrc u x hx]
      apply isInteriorPoint_extChartAt_symm
      have hy : e x ∈ interior e.target := extChartAt_mem_interior_target hx hxi
      have hyr : e x ∈ interior (range I) := interior_mono hrange hy
      by_cases hyb : e x ∈ ball c r
      · obtain ⟨h1, -, -, h4⟩ := hmove u (e x) (interior_subset hyr) hyb
        exact hintt _ h1 (h4 hyr)
      · rw [hfix u _ hyb]
        exact hy
    · rw [hnsrc u x hx]
      exact hxi
  · -- the points of the neighbourhood are pushed into the interior
    intro u hu x hx
    rw [hsrc u x hx.1]
    apply isInteriorPoint_extChartAt_symm
    obtain ⟨h1, -, h3, -⟩ := hmove u (e x) (hrange (e.map_source hx.1)) hx.2
    exact hintt _ h1 (h3 hu)
  · -- the other points are fixed
    intro u x hx
    by_cases hxs : x ∈ e.source
    · rw [hsrc u x hxs, hfix u _ fun hb => hx ⟨hxs, hb⟩, e.left_inv hxs]
    · exact hnsrc u x hxs

/-- **Pushing a compact set.**  Every compact subset `C` of a Hausdorff manifold lies in an open
set `V` which some family of maps pushes into the interior: finitely many of the neighbourhoods
of the local push cover `C`, and their pushes are composed. -/
theorem exists_isPushOn_of_isCompact {C : Set M} (hC : IsCompact C) :
    ∃ (V : Set M) (ψ : ℝ → M → M), IsOpen V ∧ C ⊆ V ∧ IsPushOn I V ψ := by
  choose V ψ hVo haV hψ using exists_isPushOn_nhds (I := I) (M := M)
  obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover V fun a _ => (hVo a).mem_nhds (haV a)
  have key : ∀ s : Finset M, ∃ ψ' : ℝ → M → M, IsPushOn I (⋃ a ∈ s, V a) ψ' := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, by simpa using isPushOn_id (I := I) (M := M)⟩
    | insert a s _ ih =>
      obtain ⟨ψ', hψ'⟩ := ih
      refine ⟨fun u => ψ' u ∘ ψ a u, ?_⟩
      rw [Finset.set_biUnion_insert]
      exact (hψ a).comp hψ'
  obtain ⟨ψ', hψ'⟩ := key t
  exact ⟨_, ψ', isOpen_biUnion fun a _ => hVo a, ht, hψ'⟩

/-- **Compact sets can be pushed into the interior.**  For every compact subset `C` of a
Hausdorff manifold `M` with boundary or corners, modelled on a finite-dimensional space, there
are maps `φ u : M → M`, `u` real, such that `φ u x` is smooth in `(u, x)`, `φ 0` is the
identity, every `φ u` is injective, has injective differential at every point and sends interior
points to interior points, and for `u > 0` the map `φ u` sends every point of `C` to an interior
point. -/
theorem exists_inward_push {C : Set M} (hC : IsCompact C) :
    ∃ φ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => φ p.1 p.2) ∧
      (∀ x, φ 0 x = x) ∧
      (∀ u, Injective (φ u) ∧ (∀ x, Injective (mfderiv I I (φ u) x)) ∧
        ∀ x, I.IsInteriorPoint x → I.IsInteriorPoint (φ u x)) ∧
      ∀ u, 0 < u → ∀ x ∈ C, I.IsInteriorPoint (φ u x) := by
  obtain ⟨V, ψ, -, hCV, hψ⟩ := exists_isPushOn_of_isCompact (I := I) hC
  exact ⟨ψ, hψ.contMDiff, hψ.zero,
    fun u => ⟨hψ.injective u, hψ.injective_mfderiv u, hψ.isInteriorPoint u⟩,
    fun u hu x hx => hψ.isInteriorPoint_of_mem u hu x (hCV hx)⟩

end Local

end Push

end Manifold
