/-
The centre lines of a smoothing of a good parametrisation of a relative framed link.
-/
import Canon.Lemmas.Skein.Fibred.SmoothingCores
import Canon.Lemmas.Skein.RelFibred.Span.GoodParam
import Canon.Lemmas.Skein.RelFibred.Span.StandardChart
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.SurfaceDiagram.LocalModels

/-!
# The centre lines of a smoothing of a relative framed link

Let `p : W → F` be a fibred map from an oriented three-manifold to a surface with boundary, with
a section `s`, and let `(b, a)` be a good parametrisation of a relative framed link
(`Skein.RelFibred.IsGenericParam`) whose centre lines are standard at a crossing in a fibre
chart `φ` (`Skein.RelFibred.IsStandardCoresOn`).  A smoothing of the crossing replaces the two
strands of the centre lines in the image of the standard ball by the two arcs of a standard
smoothing, which lie in the horizontal plane of the chart.  This file shows that the smoothed
parametrisation is again good, of the same size, and that the crossings of its shadows are
crossings of the old shadows other than the centre of the chart.

Near each of its points in the interior a new centre line is an old centre line run through
with another parameter, or the image in the chart of a band of the smoothing; so its shadow is
immersed.  A point of a new centre line lies outside the image of the ball, where it is a point
of an old centre line, or on an arc of the smoothing; no point of an old centre line outside the
image of the ball lies over the shadow of the ball, and two points of the arcs with the same
shadow coincide.  So two different points of the new centre lines with the same shadow are two
such points of the old centre lines.

## Main statements

* `Skein.RelFibred.isRegularOverOn_of_exists_isFibreChart`: the shadows of a system of closed
  curves and arcs are regular as soon as the conditions hold in one fibre chart around each
  point.
* `Skein.RelFibred.IsStandardCoresOn.shadowCrossings_subset`: the crossings of the shadows of a
  smoothing are crossings of the old shadows other than the centre of the chart.
* `Skein.RelFibred.IsStandardCoresOn.isRegularOverOn_smoothing`: the centre lines of a smoothing
  have regular shadows.
* `Skein.RelFibred.IsStandardCoresOn.isGenericParam_smoothing`: the smoothing of a good
  parametrisation is a good parametrisation with fewer crossings.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The shadow of a curve run through with another parameter.**  If near the parameter `s`
the curve `τ` is the curve `γ` run through by a function `θ` which is differentiable at `s`,
and `γ` is smooth at `θ s`, then the velocity at `s` of the shadow of `τ`, read in the base
chart of a fibre chart, is the derivative of `θ` at `s` times the velocity of the shadow of `γ`
at `θ s`. -/
theorem IsFibreChart.deriv_shadow_comp (h : IsFibreChart o p e ψ) {γ τ : ℝ → M} {θ : ℝ → ℝ}
    {s : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ (θ s)) (hi : I.IsInteriorPoint (γ (θ s)))
    (hs : p (γ (θ s)) ∈ e.source) (hθ : DifferentiableAt ℝ θ s)
    (hev : ∀ᶠ r in 𝓝 s, τ r = γ (θ r)) :
    deriv (fun r => e (p (τ r))) s = deriv θ s • deriv (fun t => e (p (γ t))) (θ s) := by
  have h1 : (fun r => e (p (τ r))) =ᶠ[𝓝 s] fun r => (fun t => e (p (γ t))) (θ r) := by
    filter_upwards [hev] with r hr
    rw [hr]
  rw [h1.deriv_eq]
  have hr : γ (θ s) ∈ range ψ := h.mem_range _ hi hs
  have h2 : DifferentiableAt ℝ (fun t => e (p (γ t))) (θ s) := by
    have h3 : ContDiffAt ℝ ∞ (fun t => Reidemeister.shadowL (fibreInv ψ (γ t))) (θ s) :=
      Reidemeister.shadowL.contDiff.contDiffAt.comp (θ s) (h.deriv_chart_shadow hγ hr).1
    refine (h3.differentiableAt (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hγ.continuousAt.eventually (h.isOpen_range.mem_nhds hr)] with u hu
    exact h.chart_proj_fibreInv hu
  exact (h2.hasDerivAt.scomp s hθ.hasDerivAt).deriv

end Skein.Fibred

namespace Skein.RelFibred

open Skein.Fibred
open Skein.KauffmanSphere (zeroArcs inftyArcs smoothingStrip axis crossBox)
open Skein.KRel (coreDom)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I W} {p : W → F}

/-! ### Regularity in one fibre chart -/

/-- **Regularity in one fibre chart, for closed curves and arcs.**  Let the curves of a system,
closed or arcs according to the flags, be smooth with interior points at every parameter whose
shadow lies in the domain of the base chart of a fibre chart.  Then their shadows are regular
over `Q` as soon as, at every such parameter with shadow in `Q`, the velocity of the shadow is
nonzero in some fibre chart, at every such pair of different parameter points with the same
shadow in `Q` the two velocities are linearly independent in some fibre chart, and no three
different parameter points have the same shadow in `Q`. -/
theorem isRegularOverOn_of_exists_isFibreChart {N : ℕ} {c : Fin N → ℝ → W} {per : Fin N → Bool}
    {Q : Set F}
    (hsm : ∀ e ψ, IsFibreChart o p e ψ → ∀ x, ∀ s ∈ window per x, p (c x s) ∈ e.source →
      ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (c x) s ∧ I.IsInteriorPoint (c x s))
    (h1 : ∀ e ψ, IsFibreChart o p e ψ → ∀ x, ∀ s ∈ window per x, p (c x s) ∈ Q →
      p (c x s) ∈ e.source → ∃ e₀ ψ₀, IsFibreChart o p e₀ ψ₀ ∧ p (c x s) ∈ e₀.source ∧
        deriv (fun s => e₀ (p (c x s))) s ≠ 0)
    (h2 : ∀ e ψ, IsFibreChart o p e ψ → ∀ x y, ∀ s ∈ window per x, ∀ s' ∈ window per y,
      p (c x s) ∈ Q → p (c x s) ∈ e.source → p (c x s) = p (c y s') →
      ¬ SameParam per x y s s' → ∃ e₀ ψ₀, IsFibreChart o p e₀ ψ₀ ∧ p (c x s) ∈ e₀.source ∧
        LinearIndependent ℝ
          ![deriv (fun s => e₀ (p (c x s))) s, deriv (fun s => e₀ (p (c y s))) s'])
    (h3 : ∀ x y z, ∀ s ∈ window per x, ∀ s' ∈ window per y, ∀ s'' ∈ window per z,
      p (c x s) ∈ Q → p (c x s) = p (c y s') → p (c y s') = p (c z s'') →
      SameParam per x y s s' ∨ SameParam per y z s' s'' ∨ SameParam per x z s s'') :
    IsRegularOverOn o p c per Q := by
  refine ⟨fun e ψ h x s hs hQ hsrc => ?_, fun e ψ h x y s hs s' hs' hQ hsrc hxy hne => ?_, h3⟩
  · obtain ⟨e₀, ψ₀, h₀, hs₀, hne₀⟩ := h1 e ψ h x s hs hQ hsrc
    obtain ⟨L, hL⟩ := h₀.exists_linearEquiv_deriv h hs₀ hsrc
    obtain ⟨hc, hi⟩ := hsm e ψ h x s hs hsrc
    rw [hL (c x) s hc hi rfl]
    exact fun h0 => hne₀ (L.map_eq_zero_iff.1 h0)
  · obtain ⟨e₀, ψ₀, h₀, hs₀, hli⟩ := h2 e ψ h x y s hs s' hs' hQ hsrc hxy hne
    obtain ⟨L, hL⟩ := h₀.exists_linearEquiv_deriv h hs₀ hsrc
    obtain ⟨hc, hi⟩ := hsm e ψ h x s hs hsrc
    obtain ⟨hc', hi'⟩ := hsm e ψ h y s' hs' (hxy ▸ hsrc)
    rw [hL (c x) s hc hi rfl, hL (c y) s' hc' hi' hxy.symm]
    have hmap := hli.map' (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (LinearMap.ker_eq_bot.2 L.injective)
    have hfun : ![L (deriv (fun t => e₀ (p (c x t))) s), L (deriv (fun t => e₀ (p (c y t))) s')] =
        ⇑(L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘
          ![deriv (fun t => e₀ (p (c x t))) s, deriv (fun t => e₀ (p (c y t))) s'] := by
      ext k : 1
      fin_cases k <;> rfl
    rw [hfun]
    exact hmap

/-! ### Closed bands and rectangles indexed by a sum -/

section Cores

variable {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] in
/-- The system of curves of a parametrisation, with its closed bands and its rectangles indexed
by a sum. -/
theorem relGerm_finSumFinEquiv (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W)
    (x : Fin n ⊕ Fin m) : relGerm b a (finSumFinEquiv x) = Sum.elim b a x := by
  cases x with
  | inl i => rw [finSumFinEquiv_apply_left, relGerm_castAdd, Sum.elim_inl]
  | inr j => rw [finSumFinEquiv_apply_right, relGerm_natAdd, Sum.elim_inr]

/-- The windows of the system of curves of a parametrisation, with its closed bands and its
rectangles indexed by a sum. -/
theorem window_finSumFinEquiv (x : Fin n ⊕ Fin m) :
    window (relPer n m) (finSumFinEquiv x) = coreDom x := by
  cases x with
  | inl i =>
    rw [finSumFinEquiv_apply_left, window_eq_univ (relPer_castAdd i)]
    rfl
  | inr j =>
    rw [finSumFinEquiv_apply_right, window_eq_Icc (relPer_natAdd j)]
    rfl

end Cores

/-! ### The points of the centre lines over the ball -/

section Smoothing

variable [T2Space W] [ChartedSpace (EuclideanHalfSpace 2) F] {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} {δ δ' : ℝ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 3) → W}
  {C : Set (EuclideanSpace ℝ (Fin 3))}

omit [T2Space W] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- **The points over the shadow of the ball lie in the ball.**  A point of a system of curves
which is standard at a crossing whose shadow is the shadow of a point of the image of the
standard ball lies in this image: it is a point of one of the two strands. -/
theorem IsStandardCoresOn.mem_image_standardBall {N : ℕ} {c : Fin N → ℝ → W}
    {per : Fin N → Bool} {x₁ x₂ : Fin N} {t₁ c₁ t₂ c₂ : ℝ}
    (hstd : IsStandardCoresOn o p c per e φ x₁ x₂ t₁ c₁ t₂ c₂) {x : Fin N} {σ : ℝ}
    (hσ : σ ∈ window per x) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall)
    (hpq : p (c x σ) = p (φ q)) : c x σ ∈ φ '' standardBall := by
  have h0 : |q 0| ≤ 3 := hq 0
  have h1 : |q 1| ≤ 3 := hq 1
  have hhill : ∀ x : ℝ, |hill x| ≤ 3 := fun x =>
    abs_le.2 ⟨by linarith [hill_nonneg x], by linarith [hill_le_one x]⟩
  rcases hstd.column x σ hσ q (by linarith) (by linarith) hpq with ⟨-, h⟩ | ⟨-, h⟩
  · refine ⟨_, fun k => ?_, h.symm⟩
    fin_cases k
    · simpa using h0
    · simp
    · simpa using hhill (q 0)
  · refine ⟨_, fun k => ?_, h.symm⟩
    fin_cases k
    · simp
    · simpa using h1
    · simpa using hhill (q 1)

omit [T2Space W] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- **Two points of a smoothing with the same shadow.**  Let the centre lines of `(b, a)` be
standard at a crossing in the fibre chart `φ`, and let every point of the centre lines of
`(b', a')` be a point of the centre lines of `(b, a)` outside the image of the standard ball or
a point of the image of a set `C` in the horizontal plane of the chart.  Then a point of the
centre lines of `(b', a')` which has the shadow of another one is a point of the centre lines of
`(b, a)` outside the image of the ball. -/
theorem IsStandardCoresOn.mem_relCoreSet_of_ne {x₁ x₂ : Fin (n + m)} {t₁ c₁ t₂ c₂ : ℝ}
    (hstd : IsStandardCoresOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) e φ
      x₁ x₂ t₁ c₁ t₂ c₂)
    (hC : ∀ q ∈ C, q 2 = 0)
    (hcore : relCoreSet b' a' ⊆ relCoreSet b a \ φ '' standardBall ∪ φ '' (C ∩ standardBall))
    {y y' : W} (hy : y ∈ relCoreSet b' a') (hy' : y' ∈ relCoreSet b' a') (hne : y ≠ y')
    (hsh : p y = p y') : y ∈ relCoreSet b a ∧ y ∉ φ '' standardBall := by
  rcases hcore hy with h | ⟨q, ⟨hqC, hq⟩, rfl⟩
  · exact h
  · exfalso
    rcases hcore hy' with ⟨h0, hout⟩ | ⟨q', ⟨hq'C, -⟩, rfl⟩
    · obtain ⟨x, σ, hσ, rfl⟩ := mem_relCoreSet_iff.1 h0
      exact hout (hstd.mem_image_standardBall hσ hq hsh.symm)
    · apply hne
      have hsh' : Reidemeister.shadowL q = Reidemeister.shadowL q' := by
        rw [← hstd.chart.chart_proj, ← hstd.chart.chart_proj, hsh]
      rw [Reidemeister.eq_of_shadowL_eq_of_heightL_eq hsh' (by simp [hC q hqC, hC q' hq'C])]

omit [T2Space W] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- **The crossings of the shadows of a smoothing.**  Let the centre lines of `(b, a)` be
standard at a crossing in the fibre chart `φ`, and let every point of the centre lines of
`(b', a')` be a point of the centre lines of `(b, a)` outside the image of the standard ball or
a point of the image of a set `C` in the horizontal plane of the chart.  Then the crossings of
the shadows of the centre lines of `(b', a')` are crossings of the shadows of the centre lines
of `(b, a)` other than the centre of the chart. -/
theorem IsStandardCoresOn.shadowCrossings_subset {x₁ x₂ : Fin (n + m)} {t₁ c₁ t₂ c₂ : ℝ}
    (hstd : IsStandardCoresOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) e φ
      x₁ x₂ t₁ c₁ t₂ c₂)
    (hC : ∀ q ∈ C, q 2 = 0)
    (hcore : relCoreSet b' a' ⊆ relCoreSet b a \ φ '' standardBall ∪ φ '' (C ∩ standardBall)) :
    shadowCrossings p (relCoreSet b' a') ⊆ shadowCrossings p (relCoreSet b a) \ {p (φ 0)} := by
  rintro y ⟨z, hz, z', hz', hne, rfl, hzz'⟩
  obtain ⟨h1, h2⟩ := hstd.mem_relCoreSet_of_ne hC hcore hz hz' hne hzz'.symm
  obtain ⟨h1', -⟩ := hstd.mem_relCoreSet_of_ne hC hcore hz' hz hne.symm hzz'
  refine ⟨⟨z, h1, z', h1', hne, rfl, hzz'⟩, fun hy => h2 ?_⟩
  obtain ⟨x, σ, hσ, rfl⟩ := mem_relCoreSet_iff.1 h1
  exact hstd.mem_image_standardBall hσ (fun k => by simp) hy

/-! ### The shadows of the centre lines of a smoothing -/

omit [T2Space W] in
/-- **No fibre chart sees the ends**, for a smoothly fibred map with a section.  A parameter of
a centre line of a relative band germ with ends in standard position whose shadow lies in the
domain of the base chart of a fibre chart is in the interior of its window. -/
theorem IsRelBandGerm.window_mem_nhds_of_isSmoothlyFibred (hba : IsRelBandGerm I s χ δ b a)
    (hp : IsSmoothlyFibred o p) (hps : ∀ y, p (s y) = y) (hst : IsStandardEnds s ξ χ)
    {ψ : EuclideanSpace ℝ (Fin 3) → W} (h : IsFibreChart o p e ψ) {x : Fin (n + m)} {σ : ℝ}
    (hσ : σ ∈ window (relPer n m) x) (hsrc : p (relGerm b a x (σ, 0)) ∈ e.source) :
    window (relPer n m) x ∈ 𝓝 σ := by
  by_contra hcon
  obtain ⟨i, hi, -⟩ := hba.exists_collar_of_window_notMem_nhds hσ hcon
  rw [hi, proj_collarBand hps] at hsrc
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (SurfaceDiagram.isInteriorPoint_of_isSmoothChart (hp.2 e ψ h) hsrc)
    ((hst.isBoundaryPoint_symm_halfPoint_iff i zero_le_one (by simp)).2 le_rfl)

omit [T2Space W] in
/-- **The centre lines of a smoothing have regular shadows.**  Let the centre lines of the
relative band germ `(b, a)` be standard at a crossing in the fibre chart `φ`, with regular
shadows.  If the points of the centre lines of the relative band germ `(b', a')` are points of
the centre lines of `(b, a)` outside the image of the standard ball or points of the image of a
set `C` in the horizontal plane of the chart, and if near each parameter in the interior of its
window a centre line of `(b', a')` is a centre line of `(b, a)` run through with another
parameter or, at a point of the box `crossBox` inside the ball, the centre line of a band of a
smoothing, then the centre lines of `(b', a')` have regular shadows. -/
theorem IsStandardCoresOn.isRegularOverOn_smoothing (hp : IsSmoothlyFibred o p)
    (hps : ∀ y, p (s y) = y) (hst : IsStandardEnds s ξ χ) {x₁ x₂ : Fin (n + m)}
    {t₁ c₁ t₂ c₂ : ℝ}
    (hstd : IsStandardCoresOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) e φ
      x₁ x₂ t₁ c₁ t₂ c₂)
    (hba : IsRelBandGerm I s χ δ b a) (hba' : IsRelBandGerm I s χ δ' b' a')
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    (hC : ∀ q ∈ C, q 2 = 0)
    (hcore : relCoreSet b' a' ⊆ relCoreSet b a \ φ '' standardBall ∪ φ '' (C ∩ standardBall))
    (hloc : ∀ x σ, window (relPer n' m') x ∈ 𝓝 σ →
      (∃ (x₀ : Fin (n + m)) (θ : ℝ → ℝ), ContDiffAt ℝ ∞ θ σ ∧ deriv θ σ ≠ 0 ∧
        ∀ᶠ r in 𝓝 σ, θ r ∈ window (relPer n m) x₀ ∧
          relGerm b' a' x (r, 0) = relGerm b a x₀ (θ r, 0)) ∨
      ∃ (d d' : Fin 4) (θ : ℝ → ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ ContDiffAt ℝ ∞ θ σ ∧
        deriv θ σ ≠ 0 ∧ smoothingStrip (axis d) (axis d') (θ σ, 0) ∈ crossBox ∧
        ∀ᶠ r in 𝓝 σ, relGerm b' a' x (r, 0) = φ (smoothingStrip (axis d) (axis d') (θ r, 0))) :
    IsRegularOverOn o p (fun x σ => relGerm b' a' x (σ, 0)) (relPer n' m') univ := by
  have hφ := hstd.chart
  have hmem : ∀ x, ∀ σ ∈ window (relPer n' m') x, relGerm b' a' x (σ, 0) ∈ relCoreSet b' a' :=
    fun x σ hσ => mem_relCoreSet_iff.2 ⟨x, σ, hσ, rfl⟩
  -- near each of its interior parameters a new centre line is an old one, or lies in the ball
  have hkind : ∀ x σ, window (relPer n' m') x ∈ 𝓝 σ →
      (∃ (x₀ : Fin (n + m)) (θ : ℝ → ℝ), DifferentiableAt ℝ θ σ ∧ deriv θ σ ≠ 0 ∧
        θ σ ∈ window (relPer n m) x₀ ∧ relGerm b' a' x (σ, 0) = relGerm b a x₀ (θ σ, 0) ∧
        ∀ᶠ r in 𝓝 σ, relGerm b' a' x (r, 0) = relGerm b a x₀ (θ r, 0)) ∨
      (relGerm b' a' x (σ, 0) ∈ φ '' standardBall ∧
        deriv (fun r => e (p (relGerm b' a' x (r, 0)))) σ ≠ 0) := by
    intro x σ hn
    rcases hloc x σ hn with ⟨x₀, θ, hθ, hθ', hev⟩ | ⟨d, d', θ, hdd, hθ, hθ', hball, hev⟩
    · exact Or.inl ⟨x₀, θ, hθ.differentiableAt (by simp), hθ', hev.self_of_nhds.1,
        hev.self_of_nhds.2, hev.mono fun r hr => hr.2⟩
    · exact Or.inr ⟨⟨_, fun k => (hball k).trans (by norm_num), hev.self_of_nhds.symm⟩,
        hφ.deriv_shadow_smoothingStrip_ne_zero hdd
          (hθ.differentiableAt (by simp)).hasDerivAt hθ' hev⟩
  -- near an interior parameter outside the image of the ball a new centre line is an old one
  have hold : ∀ x σ, window (relPer n' m') x ∈ 𝓝 σ → relGerm b' a' x (σ, 0) ∉ φ '' standardBall →
      ∃ (x₀ : Fin (n + m)) (θ : ℝ → ℝ), DifferentiableAt ℝ θ σ ∧ deriv θ σ ≠ 0 ∧
        θ σ ∈ window (relPer n m) x₀ ∧ relGerm b' a' x (σ, 0) = relGerm b a x₀ (θ σ, 0) ∧
        ∀ᶠ r in 𝓝 σ, relGerm b' a' x (r, 0) = relGerm b a x₀ (θ r, 0) := by
    intro x σ hn hout
    rcases hkind x σ hn with h | ⟨h, -⟩
    · exact h
    · exact absurd h hout
  refine isRegularOverOn_of_exists_isFibreChart (fun e₁ ψ₁ h₁ x σ hσ hsrc => ?_)
    (fun e₁ ψ₁ h₁ x σ hσ _ hsrc => ?_) (fun e₁ ψ₁ h₁ x y σ hσ σ' hσ' _ hsrc hsh hne => ?_)
    (fun x y z σ hσ σ' hσ' σ'' hσ'' _ hsh hsh' => ?_)
  · -- the centre lines are smooth with interior points where a fibre chart sees them
    have hn := hba'.window_mem_nhds_of_isSmoothlyFibred hp hps hst h₁ hσ hsrc
    exact ⟨(hba'.eventually_contMDiffAt_core hn).self_of_nhds, hba'.isInteriorPoint_relGerm hn⟩
  · -- the shadows are immersed
    have hn := hba'.window_mem_nhds_of_isSmoothlyFibred hp hps hst h₁ hσ hsrc
    rcases hkind x σ hn with ⟨x₀, θ, hθ, hθ', hθσ, h0, hev⟩ | ⟨⟨q, -, hq⟩, hne⟩
    · have hsrc₀ : p (relGerm b a x₀ (θ σ, 0)) ∈ e₁.source := by
        rw [← h0]
        exact hsrc
      have hn₀ := hba.window_mem_nhds_of_isSmoothlyFibred hp hps hst h₁ hθσ hsrc₀
      refine ⟨e₁, ψ₁, h₁, hsrc, ?_⟩
      rw [h₁.deriv_shadow_comp (γ := fun t => relGerm b a x₀ (t, 0))
        (hba.eventually_contMDiffAt_core hn₀).self_of_nhds (hba.isInteriorPoint_relGerm hn₀)
        hsrc₀ hθ hev]
      exact smul_ne_zero hθ' (hreg.1 e₁ ψ₁ h₁ x₀ _ hθσ (mem_univ _) hsrc₀)
    · exact ⟨e, φ, hφ, by rw [← hq]; exact hφ.proj_mem_source q, hne⟩
  · -- the double points are transversal
    have hsrc' : p (relGerm b' a' y (σ', 0)) ∈ e₁.source := hsh ▸ hsrc
    have hn := hba'.window_mem_nhds_of_isSmoothlyFibred hp hps hst h₁ hσ hsrc
    have hn' := hba'.window_mem_nhds_of_isSmoothlyFibred hp hps hst h₁ hσ' hsrc'
    have hne' : relGerm b' a' x (σ, 0) ≠ relGerm b' a' y (σ', 0) := fun h =>
      hne (hba'.sameParam hσ hσ' h)
    obtain ⟨-, hout⟩ := hstd.mem_relCoreSet_of_ne hC hcore (hmem x σ hσ) (hmem y σ' hσ') hne' hsh
    obtain ⟨-, hout'⟩ := hstd.mem_relCoreSet_of_ne hC hcore (hmem y σ' hσ') (hmem x σ hσ)
      hne'.symm hsh.symm
    obtain ⟨x₀, θ, hθ, hθ', hθσ, h0, hev⟩ := hold x σ hn hout
    obtain ⟨y₀, ϑ, hϑ, hϑ', hϑσ, h0', hev'⟩ := hold y σ' hn' hout'
    have hsrc₀ : p (relGerm b a x₀ (θ σ, 0)) ∈ e₁.source := by
      rw [← h0]
      exact hsrc
    have hsrc₀' : p (relGerm b a y₀ (ϑ σ', 0)) ∈ e₁.source := by
      rw [← h0']
      exact hsrc'
    have hn₀ := hba.window_mem_nhds_of_isSmoothlyFibred hp hps hst h₁ hθσ hsrc₀
    have hn₀' := hba.window_mem_nhds_of_isSmoothlyFibred hp hps hst h₁ hϑσ hsrc₀'
    have hsh₀ : p (relGerm b a x₀ (θ σ, 0)) = p (relGerm b a y₀ (ϑ σ', 0)) := by
      rw [← h0, ← h0', hsh]
    refine ⟨e₁, ψ₁, h₁, hsrc, ?_⟩
    rw [h₁.deriv_shadow_comp (γ := fun t => relGerm b a x₀ (t, 0))
      (hba.eventually_contMDiffAt_core hn₀).self_of_nhds (hba.isInteriorPoint_relGerm hn₀)
      hsrc₀ hθ hev,
      h₁.deriv_shadow_comp (γ := fun t => relGerm b a y₀ (t, 0))
      (hba.eventually_contMDiffAt_core hn₀').self_of_nhds (hba.isInteriorPoint_relGerm hn₀')
      hsrc₀' hϑ hev']
    have hli := hreg.2.1 e₁ ψ₁ h₁ x₀ y₀ (θ σ) hθσ (ϑ σ') hϑσ (mem_univ _) hsrc₀ hsh₀
      (fun hs => hne' (by
        rw [h0, h0']
        exact hba.isGermSystem.apply_eq_of_sameParam hs 0))
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro u v huv
    rw [smul_smul, smul_smul] at huv
    obtain ⟨hu, hv⟩ := hli _ _ huv
    exact ⟨(mul_eq_zero.1 hu).resolve_right hθ', (mul_eq_zero.1 hv).resolve_right hϑ'⟩
  · -- no triple points
    by_contra hcon
    have hxy : relGerm b' a' x (σ, 0) ≠ relGerm b' a' y (σ', 0) := fun h =>
      hcon (Or.inl (hba'.sameParam hσ hσ' h))
    have hyz : relGerm b' a' y (σ', 0) ≠ relGerm b' a' z (σ'', 0) := fun h =>
      hcon (Or.inr (Or.inl (hba'.sameParam hσ' hσ'' h)))
    have hxz : relGerm b' a' x (σ, 0) ≠ relGerm b' a' z (σ'', 0) := fun h =>
      hcon (Or.inr (Or.inr (hba'.sameParam hσ hσ'' h)))
    obtain ⟨hK, -⟩ := hstd.mem_relCoreSet_of_ne hC hcore (hmem x σ hσ) (hmem y σ' hσ') hxy hsh
    obtain ⟨hK', -⟩ := hstd.mem_relCoreSet_of_ne hC hcore (hmem y σ' hσ') (hmem x σ hσ)
      hxy.symm hsh.symm
    obtain ⟨hK'', -⟩ := hstd.mem_relCoreSet_of_ne hC hcore (hmem z σ'' hσ'') (hmem y σ' hσ')
      hyz.symm hsh'.symm
    obtain ⟨x₀, τ, hτ, h0⟩ := mem_relCoreSet_iff.1 hK
    obtain ⟨y₀, τ', hτ', h0'⟩ := mem_relCoreSet_iff.1 hK'
    obtain ⟨z₀, τ'', hτ'', h0''⟩ := mem_relCoreSet_iff.1 hK''
    rw [← h0, ← h0'] at hsh hxy
    rw [← h0', ← h0''] at hsh' hyz
    rw [← h0, ← h0''] at hxz
    rcases hreg.2.2 x₀ y₀ z₀ τ hτ τ' hτ' τ'' hτ'' (mem_univ _) hsh hsh' with h | h | h
    · exact hxy (hba.isGermSystem.apply_eq_of_sameParam h 0)
    · exact hyz (hba.isGermSystem.apply_eq_of_sameParam h 0)
    · exact hxz (hba.isGermSystem.apply_eq_of_sameParam h 0)

/-! ### The smoothing of a good parametrisation -/

/-- **The smoothing of a good parametrisation is good.**  Let `(b, a)` be a good parametrisation of
size `δ` whose centre lines are standard at a crossing in the fibre chart `φ`, the square of the
chart lying off the zone of size `δ`, and let `(b', a')` parametrise a relative framed link
such that: the points of its centre lines are the points of the centre lines of `(b, a)`
outside the image of the standard ball together with the arcs `C` of a smoothing; near each
parameter of its centre lines it is `(b, a)` run through with other parameters or, at a point of
the box `crossBox` inside the ball, a band of the smoothing; and its rectangles end as those of
`(b, a)` do, on the collars of size `δ`.  Then `(b', a')` is a good parametrisation of size `δ`,
and the crossings of the shadows of its centre lines are crossings of the shadows of the centre
lines of `(b, a)` other than the centre of the chart.  The hypotheses on `(b', a')` are the
conclusions of the smoothing of a standard crossing of a parametrised relative framed link. -/
theorem IsStandardCoresOn.isGenericParam_smoothing (hp : IsSmoothlyFibred o p)
    (hps : ∀ y, p (s y) = y) (hst : IsStandardEnds s ξ χ) {x₁ x₂ : Fin (n + m)}
    {t₁ c₁ t₂ c₂ : ℝ}
    (hstd : IsStandardCoresOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) e φ
      x₁ x₂ t₁ c₁ t₂ c₂)
    (h : IsGenericParam o p s ξ χ δ b a)
    (hzone : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 4 → |q 1| ≤ 4 → p (φ q) ∉ zone χ δ)
    (hC : C = zeroArcs ∨ C = inftyArcs) (hb' : IsRelLinkParam I univ ξ b' a')
    (hcore : ∀ x, ((∃ i s, b' i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a' j (s, 0) = x) ↔
      (((∃ i s, b i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x) ∧
        x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    (hloc : ∀ (x' : Fin n' ⊕ Fin m'), ∀ s ∈ coreDom (n := n') (m := m') x',
      (∃ (x₀ : Fin n ⊕ Fin m) (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ s ∧
        deriv θ s ≠ 0 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n') (m := m') x' →
          θ q.1 ∈ coreDom (n := n) (m := m) x₀ ∧
            Sum.elim b' a' x' q = Sum.elim b a x₀ (θ q.1, e * q.2)) ∨
      ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
        ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
        smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          Sum.elim b' a' x' q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)))
    (hends : ∀ j' : Fin m',
      ((∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (σ, t) = a j (σ, t)) ∨
        ∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (σ, t) = a j (1 - σ, -t)) ∧
      ((∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (1 - σ, t) = a j (1 - σ, t)) ∨
        ∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (1 - σ, t) = a j (σ, -t))) :
    IsGenericParam o p s ξ χ δ b' a' ∧
      shadowCrossings p (relCoreSet b' a') ⊆ shadowCrossings p (relCoreSet b a) \ {p (φ 0)} := by
  have hC2 : ∀ q ∈ C, q 2 = 0 := by
    rcases hC with rfl | rfl <;> exact fun q hq => hq.1
  have hcoreS : relCoreSet b' a' ⊆
      relCoreSet b a \ φ '' standardBall ∪ φ '' (C ∩ standardBall) := fun x hx => (hcore x).1 hx
  have hsub := hstd.shadowCrossings_subset hC2 hcoreS
  -- the new rectangles are collared: they end as the old ones do, some of them reversed
  have hcol' : IsCollared s χ δ a' := by
    obtain ⟨hδ, hδ', hcol⟩ := h.isCollared
    refine ⟨hδ, hδ', fun j' => ?_⟩
    obtain ⟨hj0, hj1⟩ := hends j'
    have hneg : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → -t ∈ Icc (-1 : ℝ) 1 := fun ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨i, hi⟩ : ∃ i, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        a' j' (σ, t) = collarBand s (χ i) (σ, -t) := by
      rcases hj0 with ⟨j, hj⟩ | ⟨j, hj⟩
      · obtain ⟨i, _, hii⟩ := hcol j
        exact ⟨i, fun σ hσ t ht => (hj σ hσ t ht).trans (hii σ hσ t ht).1⟩
      · obtain ⟨_, i', hii⟩ := hcol j
        exact ⟨i', fun σ hσ t ht => (hj σ hσ t ht).trans (hii σ hσ (-t) (hneg ht)).2⟩
    obtain ⟨i', hi'⟩ : ∃ i', ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        a' j' (1 - σ, t) = collarBand s (χ i') (σ, t) := by
      rcases hj1 with ⟨j, hj⟩ | ⟨j, hj⟩
      · obtain ⟨_, i', hii⟩ := hcol j
        exact ⟨i', fun σ hσ t ht => (hj σ hσ t ht).trans (hii σ hσ t ht).2⟩
      · obtain ⟨i, _, hii⟩ := hcol j
        refine ⟨i, fun σ hσ t ht => (hj σ hσ t ht).trans ?_⟩
        have h1 := (hii σ hσ (-t) (hneg ht)).1
        rwa [neg_neg] at h1
    exact ⟨i, i', fun σ hσ t ht => ⟨hi σ hσ t ht, hi' σ hσ t ht⟩⟩
  have hba := h.isRelBandGerm hst
  have hba' := hb'.isRelBandGerm hst hcol'
  refine ⟨⟨hb', hcol', fun x σ hσ hz => ?_, ?_, h.finite.subset (hsub.trans sdiff_subset)⟩, hsub⟩
  · -- over the zone there are only the old centre lines: the square of the chart lies off it
    rcases hcoreS (mem_relCoreSet_iff.2 ⟨x, σ, hσ, rfl⟩) with ⟨hK, -⟩ | ⟨q, ⟨-, hq⟩, hqx⟩
    · obtain ⟨x₀, σ₀, hσ₀, h0⟩ := mem_relCoreSet_iff.1 hK
      rw [← h0] at hz ⊢
      exact h.isClean x₀ σ₀ hσ₀ hz
    · exfalso
      rw [← hqx] at hz
      exact hzone q ((hq 0).trans (by norm_num)) ((hq 1).trans (by norm_num)) hz
  · -- the shadows are regular
    refine hstd.isRegularOverOn_smoothing hp hps hst hba hba' h.isRegularOverOn hC2 hcoreS
      fun x σ hn => ?_
    obtain ⟨x', rfl⟩ := finSumFinEquiv.surjective x
    have hσ : σ ∈ coreDom x' := by
      rw [← window_finSumFinEquiv]
      exact mem_of_mem_nhds hn
    have hline : Tendsto (fun r : ℝ => ((r, 0) : ℝ × ℝ)) (𝓝 σ) (𝓝 (σ, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto σ
    rcases hloc x' σ hσ with ⟨x₀, θ, ε, -, hθ, hθ', hev⟩ |
      ⟨d, d', θ, ε, hdd, -, hθ, hθ', hball, hev⟩
    · refine Or.inl ⟨finSumFinEquiv x₀, θ, hθ, hθ', ?_⟩
      filter_upwards [hline.eventually hev, hn] with r hr hrn
      rw [window_finSumFinEquiv] at hrn ⊢
      obtain ⟨h1, h2⟩ := hr hrn
      refine ⟨h1, ?_⟩
      rw [relGerm_finSumFinEquiv, relGerm_finSumFinEquiv, h2, mul_zero]
    · refine Or.inr ⟨d, d', θ, hdd, hθ, hθ', hball, ?_⟩
      filter_upwards [hline.eventually hev] with r hr
      rw [relGerm_finSumFinEquiv, hr, mul_zero]

end Smoothing

end Skein.RelFibred
