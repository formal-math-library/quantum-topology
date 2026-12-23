import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.InwardPush
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Pushing a compact manifold with boundary inwards, with positive speed at the boundary

A compact Hausdorff manifold `M` with boundary, modelled on the half-space of `ℝⁿ`, has a smooth
family of self-maps `Ψ (t, ·)`, `t ∈ [0, ∞)`, which starts at the identity, sends `M` into its
interior for `t > 0`, and moves every boundary point inwards with positive speed at time `0`.

## Main definitions

* `Manifold.normalSpeed n Ψ x`: the first coordinate, in the preferred chart at `Ψ (0, x)`, of
  the velocity at time `0` of the curve `t ↦ Ψ (t, x)`.
* `Manifold.IsInwardPush n V Ψ`: the family `Ψ` pushes the subset `V` inwards.

## Main results

* `Manifold.contMDiff_chartExtend_of_contMDiff`: the extension by the identity of a family of
  maps in a chart, depending smoothly on a parameter in a manifold, is smooth.
* `Manifold.normalSpeed_comp`: normal speeds add up under composition.
* `Manifold.exists_isInwardPush_nhds`, `Manifold.exists_isInwardPush_of_isCompact`: the local
  push `y ↦ y + (σ(t) r f(y)) e₁` in a chart, and finite compositions of such pushes.
* `Manifold.exists_contMDiff_normalSpeed_pos`, `Manifold.exists_inwardPush`: the push of a
  compact manifold.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function

namespace Manifold

/-! ### Extension of chart maps depending on a parameter in a manifold -/

section ChartExtendParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]

/-- The extension of a family of self-maps of the model vector space, smooth in a parameter of
a manifold `P` and the point together, is smooth on `P × S`, if each map sends the compact
subset `K` of the chart target into itself and fixes the points of the chart target outside
`K`. -/
theorem contMDiff_chartExtend_of_contMDiff [IsManifold I ∞ S] [T2Space S] {a : S} {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I a).target) {g : P × E → E}
    (hg : ContMDiff (J.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ g)
    (hid : ∀ v, ∀ y ∈ (extChartAt I a).target, y ∉ K → g (v, y) = y)
    (hmap : ∀ v y, y ∈ K → g (v, y) ∈ K) :
    ContMDiff (J.prod I) I ∞
      (fun p : P × S => chartExtend I a K (fun y => g (p.1, y)) p.2) := by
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
  · have h1 : ContMDiffOn (J.prod I) (J.prod 𝓘(ℝ, E)) ∞ (fun q : P × S => (q.1, φ q.2))
        (univ ×ˢ φ.source) := by
      refine ContMDiffOn.prodMk contMDiff_fst.contMDiffOn ?_
      refine (contMDiffOn_extChartAt (x := a)).comp contMDiff_snd.contMDiffOn ?_
      intro q hq
      have := hq.2
      rw [hφ, extChartAt_source] at this
      exact this
    have h2 : ContMDiffOn (J.prod I) 𝓘(ℝ, E) ∞ (fun q : P × S => g (q.1, φ q.2))
        (univ ×ˢ φ.source) :=
      hg.comp_contMDiffOn h1
    have h3 : ContMDiffOn (J.prod I) I ∞ (fun q : P × S => φ.symm (g (q.1, φ q.2)))
        (univ ×ˢ φ.source) :=
      (contMDiffOn_extChartAt_symm a).comp h2
        (fun q hq => hmaps _ _ (φ.map_source hq.2))
    have hopen : IsOpen ((univ : Set P) ×ˢ φ.source) :=
      isOpen_univ.prod (isOpen_extChartAt_source a)
    have hmem : (univ : Set P) ×ˢ φ.source ∈ 𝓝 p := hopen.mem_nhds ⟨mem_univ _, hx⟩
    refine (h3.contMDiffAt hmem).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with q hq
    exact chartExtend_of_mem_source_of_imp hq.2 (hid q.1 _ (φ.map_source hq.2))
  · have hx' : p.2 ∉ φ.symm '' K := by
      rintro ⟨y, hy, hyx⟩
      exact hx (hyx ▸ φ.map_target (hKt hy))
    have hopen : IsOpen ((univ : Set P) ×ˢ (φ.symm '' K)ᶜ) := isOpen_univ.prod hK'.isOpen_compl
    have hmem : (univ : Set P) ×ˢ (φ.symm '' K)ᶜ ∈ 𝓝 p := hopen.mem_nhds ⟨mem_univ _, hx'⟩
    refine (contMDiff_snd.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with q hq
    exact chartExtend_of_notMem hq.2

end ChartExtendParam

/-! ### Pushes with a speed at the boundary -/

section Speed

variable (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- The normal speed at time `0` of a family of self-maps `Ψ (t, ·)` of a manifold with boundary,
`t` in the half line: the first coordinate, in the preferred chart at `Ψ (0, x)`, of the velocity
at time `0` of the curve `t ↦ Ψ (t, x)`. -/
noncomputable def normalSpeed (Ψ : EuclideanHalfSpace 1 × M → M) (x : M) : ℝ :=
  EuclideanSpace.proj (0 : Fin n)
    (mfderiv (𝓡∂ 1) (𝓡∂ n) (fun t => Ψ (t, x)) (halfLineMk 0)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))

/-- The maps `Ψ (t, ·) : M → M`, `t` in the half line, *push the subset `V` inwards*: the point
`Ψ (t, x)` depends smoothly on `(t, x)`; `Ψ (0, ·)` is the identity; every `Ψ (t, ·)` sends
interior points to interior points, and for `t > 0` it sends the points of `V` to interior
points; at time `0` no boundary point moves outwards, and the boundary points of `V` move
inwards with positive normal speed. -/
structure IsInwardPush (V : Set M) (Ψ : EuclideanHalfSpace 1 × M → M) : Prop where
  contMDiff : ContMDiff ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) ∞ Ψ
  zero : ∀ x, Ψ (halfLineMk 0, x) = x
  isInteriorPoint : ∀ t x, (𝓡∂ n).IsInteriorPoint x → (𝓡∂ n).IsInteriorPoint (Ψ (t, x))
  isInteriorPoint_of_mem : ∀ t, 0 < halfLineCoord t → ∀ x ∈ V,
    (𝓡∂ n).IsInteriorPoint (Ψ (t, x))
  eq_self : ∀ t x, x ∉ V → Ψ (t, x) = x
  normalSpeed_nonneg : ∀ x ∈ (𝓡∂ n).boundary M, 0 ≤ normalSpeed n Ψ x
  normalSpeed_pos : ∀ x ∈ (𝓡∂ n).boundary M, x ∈ V → 0 < normalSpeed n Ψ x

/-- The normal speed of the projection `(t, x) ↦ x` is zero. -/
theorem normalSpeed_snd (x : M) :
    normalSpeed n (Prod.snd : EuclideanHalfSpace 1 × M → M) x = 0 := by
  unfold normalSpeed
  rw [mfderiv_const]
  rfl

variable {n}

/-- The normal speeds of two families add up when the families are composed. -/
theorem normalSpeed_comp {Ψ Ψ' : EuclideanHalfSpace 1 × M → M}
    (h : ContMDiff ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) ∞ Ψ)
    (h' : ContMDiff ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) ∞ Ψ')
    (h0 : ∀ x, Ψ (halfLineMk 0, x) = x) (h0' : ∀ x, Ψ' (halfLineMk 0, x) = x) (x : M) :
    normalSpeed n (fun p => Ψ' (p.1, Ψ p)) x = normalSpeed n Ψ' x + normalSpeed n Ψ x := by
  set t₀ : EuclideanHalfSpace 1 := halfLineMk 0 with ht₀
  set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he₁
  have hγ : ContMDiff (𝓡∂ 1) (𝓡∂ n) ∞ (fun t => Ψ (t, x)) :=
    h.comp (contMDiff_id.prodMk contMDiff_const)
  have hγd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ n) (fun t => Ψ (t, x)) t₀ :=
    hγ.mdifferentiableAt (by simp)
  have hΘd : MDifferentiableAt (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡∂ n)) (fun t => (t, Ψ (t, x))) t₀ :=
    mdifferentiableAt_id.prodMk hγd
  have hΨ'd : ∀ p, MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ' p := fun p =>
    h'.mdifferentiableAt (by simp)
  -- the differential of `Ψ'` at time `0` on a vector with time component `e₁`
  have key : ∀ y : M, y = x → ∀ w : EuclideanSpace ℝ (Fin n),
      EuclideanSpace.proj (0 : Fin n)
        (mfderiv ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ' (t₀, y) (e₁, w)) =
        normalSpeed n Ψ' x + EuclideanSpace.proj (0 : Fin n) w := by
    rintro y rfl w
    have hsplit := mfderiv_prod_eq_add_apply
      (v := ((e₁, w) : TangentSpace ((𝓡∂ 1).prod (𝓡∂ n)) (t₀, y))) (hΨ'd (t₀, y))
    have hid : mfderiv (𝓡∂ n) (𝓡∂ n) (fun z : M => Ψ' (t₀, z)) y =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ n) y) := by
      rw [show (fun z : M => Ψ' (t₀, z)) = id from funext h0']
      exact mfderiv_id
    have hw : EuclideanSpace.proj (0 : Fin n)
        (mfderiv (𝓡∂ n) (𝓡∂ n) (fun z : M => Ψ' (t₀, z)) y w) =
        EuclideanSpace.proj (0 : Fin n) w :=
      congrArg (EuclideanSpace.proj (0 : Fin n)) (DFunLike.congr_fun hid w)
    refine (congrArg (EuclideanSpace.proj (0 : Fin n)) hsplit).trans
      ((map_add (EuclideanSpace.proj (0 : Fin n)) _ _).trans ?_)
    exact congrArg (fun r => normalSpeed n Ψ' y + r) hw
  have h1 : mfderiv (𝓡∂ 1) (𝓡∂ n) (Ψ' ∘ fun t => (t, Ψ (t, x))) t₀ =
      (mfderiv ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ' (t₀, Ψ (t₀, x))).comp
        (mfderiv (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡∂ n)) (fun t => (t, Ψ (t, x))) t₀) :=
    mfderiv_comp t₀ (hΨ'd _) hΘd
  have h2 : mfderiv (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡∂ n)) (fun t => (t, Ψ (t, x))) t₀ =
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) id t₀).prod (mfderiv (𝓡∂ 1) (𝓡∂ n) (fun t => Ψ (t, x)) t₀) :=
    mfderiv_prodMk mdifferentiableAt_id hγd
  have h3 : mfderiv (𝓡∂ 1) (𝓡∂ n) (Ψ' ∘ fun t => (t, Ψ (t, x))) t₀ e₁ =
      mfderiv ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ' (t₀, Ψ (t₀, x))
        (e₁, mfderiv (𝓡∂ 1) (𝓡∂ n) (fun t => Ψ (t, x)) t₀ e₁) := by
    rw [h1, h2, mfderiv_id]
    rfl
  exact (congrArg (EuclideanSpace.proj (0 : Fin n)) h3).trans (key _ (h0 x) _)

/-- The constant family of identity maps pushes the empty set inwards. -/
theorem isInwardPush_snd : IsInwardPush n (∅ : Set M) Prod.snd where
  contMDiff := contMDiff_snd
  zero _ := rfl
  isInteriorPoint _ _ h := h
  isInteriorPoint_of_mem _ _ _ h := absurd h (notMem_empty _)
  eq_self _ _ _ := rfl
  normalSpeed_nonneg x _ := (normalSpeed_snd n x).ge
  normalSpeed_pos _ _ h := absurd h (notMem_empty _)

/-- An inward push of `V` followed by an inward push of `V'` is an inward push of `V ∪ V'`. -/
theorem IsInwardPush.comp {V V' : Set M} {Ψ Ψ' : EuclideanHalfSpace 1 × M → M}
    (h : IsInwardPush n V Ψ) (h' : IsInwardPush n V' Ψ') :
    IsInwardPush n (V ∪ V') fun p => Ψ' (p.1, Ψ p) where
  contMDiff := h'.contMDiff.comp (contMDiff_fst.prodMk h.contMDiff)
  zero x := by
    change Ψ' (halfLineMk 0, Ψ (halfLineMk 0, x)) = x
    rw [h.zero, h'.zero]
  isInteriorPoint t x hx := h'.isInteriorPoint t _ (h.isInteriorPoint t x hx)
  isInteriorPoint_of_mem t ht x hx := by
    by_cases hxV : x ∈ V
    · exact h'.isInteriorPoint t _ (h.isInteriorPoint_of_mem t ht x hxV)
    · have hx' : x ∈ V' := hx.resolve_left hxV
      change (𝓡∂ n).IsInteriorPoint (Ψ' (t, Ψ (t, x)))
      rw [h.eq_self t x hxV]
      exact h'.isInteriorPoint_of_mem t ht x hx'
  eq_self t x hx := by
    change Ψ' (t, Ψ (t, x)) = x
    rw [h.eq_self t x fun hV => hx (Or.inl hV), h'.eq_self t x fun hV => hx (Or.inr hV)]
  normalSpeed_nonneg x hx := by
    rw [normalSpeed_comp h.contMDiff h'.contMDiff h.zero h'.zero]
    exact add_nonneg (h'.normalSpeed_nonneg x hx) (h.normalSpeed_nonneg x hx)
  normalSpeed_pos x hx hxV := by
    rw [normalSpeed_comp h.contMDiff h'.contMDiff h.zero h'.zero]
    rcases hxV with hxV | hxV
    · exact add_pos_of_nonneg_of_pos (h'.normalSpeed_nonneg x hx) (h.normalSpeed_pos x hx hxV)
    · exact add_pos_of_pos_of_nonneg (h'.normalSpeed_pos x hx hxV) (h.normalSpeed_nonneg x hx)

variable [IsManifold (𝓡∂ n) ∞ M] [T2Space M]

/-- **The local inward push.**  Every point `a` of a Hausdorff manifold with boundary has an open
neighbourhood `V` which some family of maps pushes inwards.  In the chart at `a` the maps are
`y ↦ y + (σ(t) r f(y)) e₁`, where `f` is a bump function at the coordinate of `a`, `e₁` is the
first coordinate vector, which points into the half-space, and `σ(t) = t / (1 + t²)`. -/
theorem exists_isInwardPush_nhds (a : M) :
    ∃ (V : Set M) (Ψ : EuclideanHalfSpace 1 × M → M), IsOpen V ∧ a ∈ V ∧ IsInwardPush n V Ψ := by
  set e := extChartAt (𝓡∂ n) a with he
  set c := e a with hc
  have hrange : range (𝓡∂ n) = {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace n
  obtain ⟨ε, hε, hεt⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ n) a)
  set r := ε / 3 with hr
  have hr0 : 0 < r := by positivity
  have hrε : 2 * r < ε := by rw [hr]; linarith
  let f : ContDiffBump c := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1 with hv
  have hv1 : ‖v‖ = 1 := by simp [hv]
  have hv0 : v 0 = 1 := by simp [hv]
  -- the time profile
  let σ : ℝ → ℝ := fun u => u / (1 + u ^ 2)
  have hden : ∀ u : ℝ, 1 + u ^ 2 ≠ 0 := fun u => by positivity
  have hσ : ContDiff ℝ ∞ σ := contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) hden
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσnn : ∀ u, 0 ≤ u → 0 ≤ σ u := fun u hu => div_nonneg hu (by positivity)
  have hσle : ∀ u, 0 ≤ u → σ u ≤ 1 := fun u hu => by
    change u / (1 + u ^ 2) ≤ 1
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (u - 1)]
  have hσpos : ∀ u, 0 < u → 0 < σ u := fun u hu => div_pos hu (by positivity)
  -- the damped pushes in the chart
  set K := closedBall c (2 * r) ∩ range (𝓡∂ n) with hK
  have hKc : IsCompact K := (isCompact_closedBall c (2 * r)).inter_right (𝓡∂ n).isClosed_range
  have hKt : K ⊆ e.target := fun y hy =>
    hεt ⟨lt_of_le_of_lt (mem_closedBall.1 hy.1) hrε, hy.2⟩
  let G : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q =>
    q.2 + (σ q.1 * r * f q.2) • v
  have hG : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin n) => σ q.1 * r * f q.2 :=
      ((hσ.comp contDiff_fst).mul contDiff_const).mul (f.contDiff.comp contDiff_snd)
    exact contDiff_snd.add (h1.smul contDiff_const)
  let g : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p => G (halfLineCoord p.1, p.2)
  have hg : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g :=
    hG.contMDiff.comp ((contMDiff_halfLineCoord.comp contMDiff_fst).prodMk_space contMDiff_snd)
  have hg0 : ∀ (t : EuclideanHalfSpace 1) (y : EuclideanSpace ℝ (Fin n)),
      g (t, y) 0 = y 0 + σ (halfLineCoord t) * r * f y := fun t y => by
    change (y + (σ (halfLineCoord t) * r * f y) • v) 0 = _
    rw [PiLp.add_apply, PiLp.smul_apply, hv0, smul_eq_mul, mul_one]
  have hs0 : ∀ t : EuclideanHalfSpace 1, 0 ≤ σ (halfLineCoord t) * r := fun t =>
    mul_nonneg (hσnn _ (halfLineCoord_nonneg t)) hr0.le
  have hsr : ∀ t : EuclideanHalfSpace 1, σ (halfLineCoord t) * r ≤ r := fun t => by
    have := hσle _ (halfLineCoord_nonneg t)
    nlinarith
  -- outside the ball of radius `r` nothing moves
  have hfix : ∀ t y, y ∉ ball c r → g (t, y) = y := by
    intro t y hy
    have h1 : f y = 0 := f.zero_of_le_dist (not_lt.1 hy)
    change y + (σ (halfLineCoord t) * r * f y) • v = y
    rw [h1, mul_zero, zero_smul, add_zero]
  -- inside, the points of the half-space stay in it, near `c`
  have hmove : ∀ t y, y ∈ range (𝓡∂ n) → y ∈ ball c r →
      g (t, y) ∈ closedBall c (2 * r) ∧ g (t, y) ∈ range (𝓡∂ n) := by
    intro t y hyI hy
    have hfy : 0 ≤ f y := f.nonneg
    refine ⟨?_, ?_⟩
    · change y + (σ (halfLineCoord t) * r * f y) • v ∈ closedBall c (2 * r)
      rw [mem_closedBall, dist_eq_norm]
      have h1 : y + (σ (halfLineCoord t) * r * f y) • v - c =
          (y - c) + (σ (halfLineCoord t) * r * f y) • v := by abel
      rw [h1]
      have h2 : ‖y - c‖ < r := by
        rw [← dist_eq_norm]
        exact mem_ball.1 hy
      have h3 : ‖(σ (halfLineCoord t) * r * f y) • v‖ ≤ r := by
        rw [norm_smul, hv1, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hs0 t) hfy)]
        have h4 := f.le_one (x := y)
        nlinarith [hs0 t, hsr t]
      have h4 := norm_add_le (y - c) ((σ (halfLineCoord t) * r * f y) • v)
      linarith
    · rw [hrange] at hyI ⊢
      change 0 ≤ g (t, y) 0
      rw [hg0]
      exact add_nonneg hyI (mul_nonneg (hs0 t) hfy)
  have hid : ∀ t, ∀ y ∈ e.target, y ∉ K → g (t, y) = y := by
    intro t y hyt hyK
    refine hfix t y fun hy => hyK ⟨?_, extChartAt_target_subset_range (I := 𝓡∂ n) a hyt⟩
    exact mem_closedBall.2 ((mem_ball.1 hy).le.trans (by linarith))
  have hmap : ∀ t y, y ∈ K → g (t, y) ∈ K := by
    intro t y hy
    by_cases hyb : y ∈ ball c r
    · exact hmove t y hy.2 hyb
    · rw [hfix t y hyb]
      exact hy
  have hmaps : ∀ t y, y ∈ e.target → g (t, y) ∈ e.target := by
    intro t y hy
    by_cases hyK : y ∈ K
    · exact hKt (hmap t y hyK)
    · rw [hid t y hy hyK]
      exact hy
  -- the family of maps of the manifold
  set Ψ : EuclideanHalfSpace 1 × M → M := fun p =>
    chartExtend (𝓡∂ n) a K (fun y => g (p.1, y)) p.2 with hΨ
  have hsrc : ∀ t x, x ∈ e.source → Ψ (t, x) = e.symm (g (t, e x)) := fun t x hx =>
    chartExtend_of_mem_source_of_imp hx (hid t _ (e.map_source hx))
  have hnsrc : ∀ t x, x ∉ e.source → Ψ (t, x) = x := fun t x hx =>
    chartExtend_of_notMem fun ⟨y, hy, (hyx : e.symm y = x)⟩ => hx (hyx ▸ e.map_target (hKt hy))
  have hsrc_mem : ∀ t x, x ∈ e.source → Ψ (t, x) ∈ e.source := fun t x hx => by
    rw [hsrc t x hx]
    exact e.map_target (hmaps t _ (e.map_source hx))
  have hcoord : ∀ t x, x ∈ e.source → e (Ψ (t, x)) = g (t, e x) := fun t x hx => by
    rw [hsrc t x hx]
    exact e.right_inv (hmaps t _ (e.map_source hx))
  have hsmooth : ContMDiff ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) ∞ Ψ :=
    contMDiff_chartExtend_of_contMDiff hKc hKt hg hid hmap
  -- interior points in the chart
  have hint : ∀ y, y ∈ e.source → ((𝓡∂ n).IsInteriorPoint y ↔ 0 < e y 0) := fun y hy =>
    BoundaryChartChange.mem_interior_iff_chart_pos (x := a) (by rwa [he, extChartAt_source] at hy)
  have hnonneg : ∀ y : M, 0 ≤ e y 0 := fun y => (chartAt (EuclideanHalfSpace n) a y).2
  -- the normal speed
  have hspeed0 : ∀ x, x ∉ e.source → normalSpeed n Ψ x = 0 := by
    intro x hx
    have hconst : (fun t => Ψ (t, x)) = fun _ => x := funext fun t => hnsrc t x hx
    unfold normalSpeed
    rw [hconst, mfderiv_const]
    rfl
  have hspeed : ∀ x, x ∈ e.source →
      normalSpeed n Ψ x = r * f (e x) * tangentCoordChange (𝓡∂ n) a x x v 0 := by
    intro x hx
    set t₀ : EuclideanHalfSpace 1 := halfLineMk 0 with ht₀
    set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he₁
    set γ : EuclideanHalfSpace 1 → M := fun t => Ψ (t, x) with hγ
    have hγ0 : γ t₀ = x := by
      change Ψ (halfLineMk 0, x) = x
      rw [hsrc _ x hx]
      have h0 : g (halfLineMk 0, e x) = e x := by
        change e x + (σ (halfLineCoord (halfLineMk 0)) * r * f (e x)) • v = e x
        rw [halfLineCoord_mk_of_nonneg le_rfl, hσ0, zero_mul, zero_mul, zero_smul, add_zero]
      rw [h0, e.left_inv hx]
    have hγd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ n) γ t₀ :=
      (hsmooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have hγs : γ t₀ ∈ (chartAt (EuclideanHalfSpace n) a).source := by
      rw [hγ0, ← extChartAt_source (𝓡∂ n)]
      exact hx
    have hed : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e (γ t₀) :=
      mdifferentiableAt_extChartAt hγs
    -- the curve in the chart
    let B : ℝ → EuclideanSpace ℝ (Fin n) := fun u => e x + (σ u * r * f (e x)) • v
    have hB : HasDerivAt B ((r * f (e x)) • v) 0 := by
      have hσd : HasDerivAt σ 1 0 := by
        have h1 := (hasDerivAt_id' (0 : ℝ)).div
          ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id' (0 : ℝ)).pow 2)) (hden 0)
        refine h1.congr_deriv ?_
        simp
      have h2 : HasDerivAt (fun u => σ u * r * f (e x)) (1 * r * f (e x)) 0 :=
        (hσd.mul_const r).mul_const (f (e x))
      have h3 := (h2.smul_const v).const_add (e x)
      rwa [one_mul] at h3
    have hcomp : (fun t => e (γ t)) = B ∘ halfLineCoord := funext fun t => hcoord t x hx
    have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (e ∘ γ) t₀ =
        (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e (γ t₀)).comp
          (mfderiv (𝓡∂ 1) (𝓡∂ n) γ t₀) := mfderiv_comp t₀ hed hγd
    have h2 : mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (B ∘ halfLineCoord) t₀ =
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) B (halfLineCoord t₀)).comp
          (mfderiv (𝓡∂ 1) 𝓘(ℝ) halfLineCoord t₀) :=
      mfderiv_comp t₀ (by
        rw [ht₀, halfLineCoord_mk_of_nonneg le_rfl]
        exact hB.differentiableAt.mdifferentiableAt)
        (hasMFDerivAt_halfLineCoord t₀).mdifferentiableAt
    have h3 : mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e (γ t₀)
        (mfderiv (𝓡∂ 1) (𝓡∂ n) γ t₀ e₁) = (r * f (e x)) • v := by
      have h4 : mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (e ∘ γ) t₀ e₁ =
          mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (B ∘ halfLineCoord) t₀ e₁ :=
        congrArg (fun F => mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F t₀ e₁) hcomp
      rw [h1, h2, (hasMFDerivAt_halfLineCoord t₀).mfderiv, mfderiv_eq_fderiv] at h4
      refine h4.trans ?_
      change fderiv ℝ B (halfLineCoord t₀) (e₁ 0) = _
      rw [ht₀, halfLineCoord_mk_of_nonneg le_rfl, he₁]
      simp only [PiLp.single_apply, if_true]
      rw [hB.hasFDerivAt.fderiv]
      simp
    have h5 : mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e (γ t₀) =
        tangentCoordChange (𝓡∂ n) (γ t₀) a (γ t₀) :=
      ((hasMFDerivAt_extChartAt hγs).mfderiv).trans (mfderiv_chartAt_eq_tangentCoordChange hγs)
    rw [h5] at h3
    have h3x : tangentCoordChange (𝓡∂ n) x a x (mfderiv (𝓡∂ 1) (𝓡∂ n) γ t₀ e₁) =
        (r * f (e x)) • v := by
      have h3' := h3
      rw [hγ0] at h3'
      exact h3'
    have hxx : x ∈ (extChartAt (𝓡∂ n) x).source := mem_extChartAt_source x
    have h6 : tangentCoordChange (𝓡∂ n) a x x ((r * f (e x)) • v) =
        mfderiv (𝓡∂ 1) (𝓡∂ n) γ t₀ e₁ := by
      have h7 := tangentCoordChange_comp (I := 𝓡∂ n) (w := x) (x := a) (y := x) (z := x)
        (v := (mfderiv (𝓡∂ 1) (𝓡∂ n) γ t₀ e₁ : EuclideanSpace ℝ (Fin n))) ⟨⟨hxx, hx⟩, hxx⟩
      rw [h3x] at h7
      exact h7.trans (tangentCoordChange_self hxx)
    have h8 : EuclideanSpace.proj (0 : Fin n) (mfderiv (𝓡∂ 1) (𝓡∂ n) γ t₀ e₁) =
        EuclideanSpace.proj (0 : Fin n)
          (tangentCoordChange (𝓡∂ n) a x x ((r * f (e x)) • v)) :=
      congrArg (EuclideanSpace.proj (0 : Fin n)) h6.symm
    refine h8.trans ?_
    rw [map_smul]
    simp [mul_assoc]
  have hpos : ∀ x ∈ (𝓡∂ n).boundary M, x ∈ e.source →
      0 < tangentCoordChange (𝓡∂ n) a x x v 0 := fun x hxb hx =>
    BoundaryChartChange.tangentCoordChange_single_zero_pos
      (by rwa [he, extChartAt_source] at hx) (mem_chart_source _ x) hxb
  refine ⟨e.source ∩ e ⁻¹' ball c r, Ψ, isOpen_extChartAt_preimage' a isOpen_ball,
    ⟨mem_extChartAt_source a, mem_ball_self hr0⟩, ?_⟩
  refine ⟨hsmooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- at time `0`
    intro x
    by_cases hx : x ∈ e.source
    · rw [hsrc _ x hx]
      have h0 : g (halfLineMk 0, e x) = e x := by
        change e x + (σ (halfLineCoord (halfLineMk 0)) * r * f (e x)) • v = e x
        rw [halfLineCoord_mk_of_nonneg le_rfl, hσ0, zero_mul, zero_mul, zero_smul, add_zero]
      rw [h0, e.left_inv hx]
    · exact hnsrc _ x hx
  · -- interior points stay interior
    intro t x hxi
    by_cases hx : x ∈ e.source
    · rw [hint _ (hsrc_mem t x hx), hcoord t x hx, hg0]
      exact add_pos_of_pos_of_nonneg ((hint x hx).1 hxi) (mul_nonneg (hs0 t) f.nonneg)
    · rw [hnsrc t x hx]
      exact hxi
  · -- the points of the neighbourhood are pushed into the interior
    intro t ht x hx
    rw [hint _ (hsrc_mem t x hx.1), hcoord t x hx.1, hg0]
    exact add_pos_of_nonneg_of_pos (hnonneg x)
      (mul_pos (mul_pos (hσpos _ ht) hr0) (f.pos_of_mem_ball hx.2))
  · -- the other points are fixed
    intro t x hx
    by_cases hxs : x ∈ e.source
    · rw [hsrc t x hxs, hfix t _ fun hb => hx ⟨hxs, hb⟩, e.left_inv hxs]
    · exact hnsrc t x hxs
  · -- no boundary point moves outwards
    intro x hxb
    by_cases hx : x ∈ e.source
    · rw [hspeed x hx]
      exact mul_nonneg (mul_nonneg hr0.le f.nonneg) (hpos x hxb hx).le
    · exact (hspeed0 x hx).ge
  · -- the boundary points of the neighbourhood move inwards
    intro x hxb hx
    rw [hspeed x hx.1]
    exact mul_pos (mul_pos hr0 (f.pos_of_mem_ball hx.2)) (hpos x hxb hx.1)

/-- **Pushing a compact set inwards.**  Every compact subset `C` of a Hausdorff manifold with
boundary lies in an open set `V` which some family of maps pushes inwards: finitely many of the
neighbourhoods of the local push cover `C`, and their pushes are composed. -/
theorem exists_isInwardPush_of_isCompact {C : Set M} (hC : IsCompact C) :
    ∃ (V : Set M) (Ψ : EuclideanHalfSpace 1 × M → M), IsOpen V ∧ C ⊆ V ∧ IsInwardPush n V Ψ := by
  choose V Ψ hVo haV hΨ using exists_isInwardPush_nhds (n := n) (M := M)
  obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover V fun a _ => (hVo a).mem_nhds (haV a)
  have key : ∀ s : Finset M, ∃ Ψ' : EuclideanHalfSpace 1 × M → M,
      IsInwardPush n (⋃ a ∈ s, V a) Ψ' := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, by simpa using isInwardPush_snd (n := n) (M := M)⟩
    | insert a s _ ih =>
      obtain ⟨Ψ', hΨ'⟩ := ih
      refine ⟨fun p => Ψ' (p.1, Ψ a p), ?_⟩
      rw [Finset.set_biUnion_insert]
      exact (hΨ a).comp hΨ'
  obtain ⟨Ψ', hΨ'⟩ := key t
  exact ⟨_, Ψ', isOpen_biUnion fun a _ => hVo a, ht, hΨ'⟩

/-- **A compact manifold with boundary can be pushed inwards with positive speed.**  For a
compact Hausdorff manifold `M` with boundary there are maps `Ψ (t, ·) : M → M`, `t` in the half
line, such that `Ψ (t, x)` is smooth in `(t, x)`, `Ψ (0, ·)` is the identity, for `t > 0` the
map `Ψ (t, ·)` sends every point to an interior point, and at time `0` every boundary point
moves inwards with positive normal speed. -/
theorem exists_contMDiff_normalSpeed_pos [CompactSpace M] :
    ∃ Ψ : EuclideanHalfSpace 1 × M → M, ContMDiff ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) ∞ Ψ ∧
      (∀ x, Ψ (halfLineMk 0, x) = x) ∧
      (∀ t x, 0 < halfLineCoord t → (𝓡∂ n).IsInteriorPoint (Ψ (t, x))) ∧
      ∀ x ∈ (𝓡∂ n).boundary M, 0 < normalSpeed n Ψ x := by
  obtain ⟨V, Ψ, -, hV, hΨ⟩ := exists_isInwardPush_of_isCompact (n := n) (M := M) isCompact_univ
  exact ⟨Ψ, hΨ.contMDiff, hΨ.zero, fun t x ht => hΨ.isInteriorPoint_of_mem t ht x (hV trivial),
    fun x hx => hΨ.normalSpeed_pos x hx (hV trivial)⟩

end Speed

/-- The normal speed of a family `Ψ` at `x` is the first coordinate of the value of the
differential of `Ψ` at `(0, x)` on the unit vector of the time direction. -/
theorem normalSpeed_eq_proj_mfderiv {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {Ψ : EuclideanHalfSpace 1 × M → M} {x : M}
    (h : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ (halfLineMk 0, x)) :
    normalSpeed n Ψ x = EuclideanSpace.proj (0 : Fin n) (mfderiv ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ
      (halfLineMk 0, x) ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
        (0 : EuclideanSpace ℝ (Fin n)))) := by
  have hsplit := mfderiv_prod_eq_add_apply
    (v := (((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
      (0 : EuclideanSpace ℝ (Fin n))) : TangentSpace ((𝓡∂ 1).prod (𝓡∂ n)) (halfLineMk 0, x))) h
  have hB : mfderiv (𝓡∂ n) (𝓡∂ n) (fun z : M => Ψ (halfLineMk 0, z)) x
      (0 : EuclideanSpace ℝ (Fin n)) = 0 := map_zero _
  exact (congrArg (EuclideanSpace.proj (0 : Fin n))
    (hsplit.trans ((congrArg (_ + ·) hB).trans (add_zero _)))).symm

/-- **The inward push of a compact manifold with boundary.**  A compact Hausdorff manifold `F`
with boundary has a smooth map `Ψ : [0, ∞) × F → F` with `Ψ (0, x) = x` whose velocity at time
`0` points strictly inwards at every boundary point `x`: the first coordinate, in the preferred
chart at `x`, of the value of the differential of `Ψ` at `(0, x)` on the unit vector of the time
direction is positive. -/
theorem exists_inwardPush {n : ℕ} [NeZero n] {F : Type*} [TopologicalSpace F] [T2Space F]
    [CompactSpace F] [ChartedSpace (EuclideanHalfSpace n) F] [IsManifold (𝓡∂ n) ∞ F] :
    ∃ Ψ : EuclideanHalfSpace 1 × F → F,
      ContMDiff ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) ∞ Ψ ∧ (∀ x, Ψ (halfLineMk 0, x) = x) ∧
      ∀ x ∈ (𝓡∂ n).boundary F,
        0 < EuclideanSpace.proj (0 : Fin n) (mfderiv ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ
          (halfLineMk 0, x) ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
            (0 : EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨Ψ, hΨ, hΨ0, -, hΨspeed⟩ := exists_contMDiff_normalSpeed_pos (n := n) (M := F)
  refine ⟨Ψ, hΨ, hΨ0, fun x hx => ?_⟩
  rw [← normalSpeed_eq_proj_mfderiv (hΨ.mdifferentiableAt (by simp))]
  exact hΨspeed x hx

end Manifold
