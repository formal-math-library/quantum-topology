/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.ImplantWindow

/-!
# Linear implants with vertical transversals

In a wall chart, let a band of a germ of a tangle be, along a window, the band
`(x, t) ↦ (L x, Y₀ x, H₀ (x, t))` with vertical transversals, and let
`(x, t) ↦ (L x, Y₁ x, H₁ (x, t))` be another band with vertical transversals over a curve with
the same first coordinate `L`.  The bands between the two,
`(x, t) ↦ (L x, Y₀ x + u β x (Y₁ x - Y₀ x), H₀ (x, t) + u β x (H₁ (x, t) - H₀ (x, t)))`,
for a cut-off `β` which vanishes off the inner window wherever the two bands differ, form a
family of germs of tangles, as soon as their cores are embedded and meet no other core
(`Skein.KRel.exists_implant_family_linear`).  When the first coordinate is strictly monotone
along the window, the cores are embedded (`Skein.KRel.exists_implant_family_fixedLevel`).  The
same for a germ with an implant window, which the germs of the family keep
(`Skein.KRel.IsImplantWindow.exists_linear_step`).
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

section LinearImplant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-- A band of `ℝ³` with vertical transversals is smooth in its parameters and in a parameter of
a linear interpolation to another such band. -/
theorem contDiff_linearBand {L Y₀ Y₁ β : ℝ → ℝ} {H₀ H₁ : ℝ × ℝ → ℝ} (hL : ContDiff ℝ ∞ L)
    (hY₀ : ContDiff ℝ ∞ Y₀) (hY₁ : ContDiff ℝ ∞ Y₁) (hH₀ : ContDiff ℝ ∞ H₀)
    (hH₁ : ContDiff ℝ ∞ H₁) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (!₂[L q.2.1, Y₀ q.2.1 + q.1 * β q.2.1 * (Y₁ q.2.1 - Y₀ q.2.1),
      H₀ q.2 + q.1 * β q.2.1 * (H₁ q.2 - H₀ q.2)] : EuclideanSpace ℝ (Fin 3)) := by
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 * β q.2.1 := contDiff_fst.mul (hβ.comp hx)
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact hL.comp hx
  · exact (hY₀.comp hx).add (hu.mul ((hY₁.comp hx).sub (hY₀.comp hx)))
  · exact (hH₀.comp contDiff_snd).add
      (hu.mul ((hH₁.comp contDiff_snd).sub (hH₀.comp contDiff_snd)))

/-- A convex combination of two positive numbers is positive. -/
theorem mix_pos {b p q : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hp : 0 < p) (hq : 0 < q) :
    0 < (1 - b) * p + b * q := by
  rcases le_total b (1 / 2) with h | h
  · nlinarith [mul_nonneg hb0 hq.le, mul_nonneg (sub_nonneg.2 h) hp.le]
  · nlinarith [mul_nonneg (sub_nonneg.2 hb1) hp.le, mul_nonneg (sub_nonneg.2 h) hq.le]

/-- The derivative of a differentiable function of two variables along the second variable. -/
theorem fderiv_apply_zero_prod {K : ℝ × ℝ → ℝ} {x : ℝ} (hK : DifferentiableAt ℝ K (x, 0))
    (w : ℝ) : fderiv ℝ K (x, 0) (0, w) = w * deriv (fun t => K (x, t)) 0 := by
  have hcurve : HasDerivAt (fun t : ℝ => ((x, t) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ))
  have hcomp : HasDerivAt (fun t : ℝ => K (x, t)) (fderiv ℝ K (x, 0) (0, 1)) 0 :=
    hK.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve
  rw [hcomp.deriv]
  have hw : ((0, w) : ℝ × ℝ) = w • ((0, 1) : ℝ × ℝ) := by simp
  rw [hw, map_smul, smul_eq_mul]

/-- A band of `ℝ³` between two bands with vertical transversals run through upwards, over
curves with the same first coordinate, is immersed at a point of its core at which the first
or the second coordinate of the core has a non-zero derivative. -/
theorem injective_fderiv_linearBand {L Y₀ Y₁ β : ℝ → ℝ} {H₀ H₁ : ℝ × ℝ → ℝ}
    (hL : ContDiff ℝ ∞ L) (hY₀ : ContDiff ℝ ∞ Y₀) (hY₁ : ContDiff ℝ ∞ Y₁)
    (hH₀ : ContDiff ℝ ∞ H₀) (hH₁ : ContDiff ℝ ∞ H₁) (hβ : ContDiff ℝ ∞ β) {u x : ℝ}
    (hb : u * β x ∈ Icc (0 : ℝ) 1)
    (hup : 0 < deriv (fun t => H₀ (x, t)) 0 ∧ 0 < deriv (fun t => H₁ (x, t)) 0)
    (himm : deriv L x ≠ 0 ∨ deriv (fun x => Y₀ x + u * β x * (Y₁ x - Y₀ x)) x ≠ 0) :
    Injective (fderiv ℝ (fun p : ℝ × ℝ => (!₂[L p.1, Y₀ p.1 + u * β p.1 * (Y₁ p.1 - Y₀ p.1),
      H₀ p + u * β p.1 * (H₁ p - H₀ p)] : EuclideanSpace ℝ (Fin 3))) (x, 0)) := by
  set M : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[L p.1, Y₀ p.1 + u * β p.1 * (Y₁ p.1 - Y₀ p.1), H₀ p + u * β p.1 * (H₁ p - H₀ p)]
    with hMdef
  have hMu : ContDiff ℝ ∞ M :=
    (contDiff_linearBand hL hY₀ hY₁ hH₀ hH₁ hβ).comp (contDiff_const.prodMk contDiff_id)
  have hd : HasFDerivAt M (fderiv ℝ M (x, 0)) (x, 0) :=
    (hMu.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hproj : ∀ i : Fin 3, HasFDerivAt (fun p : ℝ × ℝ => M p i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ M (x, 0)))
      (x, 0) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp (x, 0) hd
  have hcomp : ∀ f : ℝ → ℝ, DifferentiableAt ℝ f x → HasFDerivAt (fun p : ℝ × ℝ => f p.1)
      (deriv f x • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, 0) := fun f hf =>
    HasDerivAt.comp_hasFDerivAt (h₂ := f) (f := fun p : ℝ × ℝ => p.1) (x, 0)
      hf.hasDerivAt hasFDerivAt_fst
  have hdL : DifferentiableAt ℝ L x := (hL.differentiable (by simp)).differentiableAt
  have hdY₀ : DifferentiableAt ℝ Y₀ x := (hY₀.differentiable (by simp)).differentiableAt
  have hdY₁ : DifferentiableAt ℝ Y₁ x := (hY₁.differentiable (by simp)).differentiableAt
  have hdβ : DifferentiableAt ℝ β x := (hβ.differentiable (by simp)).differentiableAt
  set g : ℝ → ℝ := fun x => Y₀ x + u * β x * (Y₁ x - Y₀ x) with hgdef
  have hdg : HasDerivAt g (deriv Y₀ x + (u * deriv β x * (Y₁ x - Y₀ x) +
      u * β x * (deriv Y₁ x - deriv Y₀ x))) x :=
    hdY₀.hasDerivAt.add (((hdβ.hasDerivAt.const_mul u).mul
      (hdY₁.hasDerivAt.sub hdY₀.hasDerivAt)))
  have h0 : HasFDerivAt (fun p : ℝ × ℝ => M p 0)
      (deriv L x • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, 0) := hcomp L hdL
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => M p 1)
      (deriv g x • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, 0) := hcomp g hdg.differentiableAt
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e0 := congrArg (fun F : ℝ × ℝ →L[ℝ] ℝ => F v) ((hproj 0).unique h0)
  have e1 := congrArg (fun F : ℝ × ℝ →L[ℝ] ℝ => F v) ((hproj 1).unique h1)
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero, smul_apply,
    ContinuousLinearMap.coe_fst', smul_eq_mul] at e0 e1
  have hv1 : v.1 = 0 := by
    rcases himm with hne | hne
    · exact (mul_eq_zero.1 e0.symm).resolve_left hne
    · exact (mul_eq_zero.1 e1.symm).resolve_left hne
  -- the transversal component
  set K : ℝ × ℝ → ℝ := fun p => M p 2 with hKdef
  have hKd : DifferentiableAt ℝ K (x, 0) := (hproj 2).differentiableAt
  have hKt : deriv (fun t => K (x, t)) 0 = (1 - u * β x) * deriv (fun t => H₀ (x, t)) 0 +
      u * β x * deriv (fun t => H₁ (x, t)) 0 := by
    have hcurve : ∀ F : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F →
        HasDerivAt (fun t => F (x, t)) (deriv (fun t => F (x, t)) 0) 0 := fun F hF =>
      ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)).differentiableAt.hasDerivAt
    have hsum : HasDerivAt (fun t => K (x, t)) (deriv (fun t => H₀ (x, t)) 0 +
        u * β x * (deriv (fun t => H₁ (x, t)) 0 - deriv (fun t => H₀ (x, t)) 0)) 0 :=
      (hcurve H₀ hH₀).add (((hcurve H₁ hH₁).sub (hcurve H₀ hH₀)).const_mul (u * β x))
    rw [hsum.deriv]
    ring
  have e2 : fderiv ℝ K (x, 0) v = 0 := by
    rw [((hproj 2).fderiv : fderiv ℝ K (x, 0) = _), ContinuousLinearMap.comp_apply, hv, map_zero]
  have hv' : v = (0, v.2) := Prod.ext hv1 rfl
  rw [hv', fderiv_apply_zero_prod hKd, hKt] at e2
  have hpos : 0 < (1 - u * β x) * deriv (fun t => H₀ (x, t)) 0 +
      u * β x * deriv (fun t => H₁ (x, t)) 0 := by
    obtain ⟨hp0, hp1⟩ := hup
    exact mix_pos hb.1 hb.2 hp0 hp1
  exact Prod.ext hv1 ((mul_eq_zero.1 e2).resolve_right hpos.ne')

/-- The core of a band of `ℝ³` given by its three coordinates is injective on a set on which
the triple of its coordinates is. -/
theorem injOn_core_of_coords {X Y Z : ℝ → ℝ} {s : Set ℝ}
    (h : InjOn (fun x => (X x, Y x, Z x)) s) :
    InjOn (fun x => (!₂[X x, Y x, Z x] : EuclideanSpace ℝ (Fin 3))) s := by
  intro x hx x' hx' hxx
  refine h hx hx' ?_
  have e0 := congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) hxx) 0
  have e1 := congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) hxx) 1
  have e2 := congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) hxx) 2
  exact Prod.ext (by simpa using e0) (Prod.ext (by simpa using e1) (by simpa using e2))

/-- **A linear implant with vertical transversals.**  Let the band of the component `k₀` of the
germ `(c, a)` be, in a wall chart, the band `(x, t) ↦ (L x, Y₀ x, H₀ (x, t))` along a window,
and let `Q` be a set of the chart which contains no other point of the cores.  Let
`(x, t) ↦ (L x, Y₁ x, H₁ (x, t))` be a second band over a curve with the same first coordinate,
both with transversals run through upwards, and let `β` be a cut-off with values in `[0, 1]`
which vanishes at the points off the inner window where the two bands differ.  Suppose that,
at each point of the inner window, the first or the second coordinate of the core of each band
between the two has a non-zero derivative (for the second coordinate it is enough that the
cut-off is stationary and the second coordinates of the two curves have derivatives of one
strict sign); and that the cores of the bands between the two
are injective on the window and stay in `Q`.  Then these bands are implanted: there is a
smooth family of germs of tangles from `(c, a)`, which coincide with it off the inner window
and which on the window are the bands between the two; the set `Q` contains no other point of
their cores. -/
theorem exists_implant_family_linear (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ ℓ x₁ x₂ y₁ y₂ τ : ℝ} (hℓ : 0 < ℓ) (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ)
    (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    {L Y₀ Y₁ β : ℝ → ℝ} {H₀ H₁ : ℝ × ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hY₀ : ContDiff ℝ ∞ Y₀)
    (hY₁ : ContDiff ℝ ∞ Y₁) (hH₀ : ContDiff ℝ ∞ H₀) (hH₁ : ContDiff ℝ ∞ H₁)
    (hβ : ContDiff ℝ ∞ β)
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ !₂[L x, Y₀ x, H₀ (x, t)])
    {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ ψ '' Q →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    (hoff : ∀ x, x ∉ Ioo y₁ y₂ → β x = 0 ∨ Y₁ x = Y₀ x ∧ ∀ t, H₁ (x, t) = H₀ (x, t))
    (hβ1 : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    (hup : ∀ x ∈ Icc y₁ y₂,
      0 < deriv (fun t => H₀ (x, t)) 0 ∧ 0 < deriv (fun t => H₁ (x, t)) 0)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc y₁ y₂,
      deriv L x ≠ 0 ∨ deriv (fun x => Y₀ x + u * β x * (Y₁ x - Y₀ x)) x ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun x => (L x, Y₀ x + u * β x * (Y₁ x - Y₀ x),
      H₀ (x, 0) + u * β x * (H₁ (x, 0) - H₀ (x, 0)))) (Icc x₁ x₂))
    (hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂, (!₂[L x, Y₀ x + u * β x * (Y₁ x - Y₀ x),
      H₀ (x, 0) + u * β x * (H₁ (x, 0) - H₀ (x, 0))] : EuclideanSpace ℝ (Fin 3)) ∈ Q) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C A ∧ C 0 = c ∧ A 0 = a ∧
      (∀ u, EqOffArc (C u) c (A u) a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂)) ∧
      (∀ u, ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ / 3 →
        Sum.elim (C u) (A u) k₀ (s₀ + ℓ * x, t) = ψ !₂[L x, Y₀ x + u * β x * (Y₁ x - Y₀ x),
          H₀ (x, t) + u * β x * (H₁ (x, t) - H₀ (x, t))]) ∧
      ∀ u, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core (C u) (A u) k s ∈ ψ '' Q →
        ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x) := by
  set M₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => !₂[L p.1, Y₀ p.1, H₀ p] with hM₀def
  set M : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun u p =>
    !₂[L p.1, Y₀ p.1 + u * β p.1 * (Y₁ p.1 - Y₀ p.1), H₀ p + u * β p.1 * (H₁ p - H₀ p)]
    with hMdef
  have hMsm : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => M q.1 q.2 :=
    contDiff_linearBand hL hY₀ hY₁ hH₀ hH₁ hβ
  have hMu : ∀ u, ContDiff ℝ ∞ (M u) := fun u =>
    hMsm.comp (contDiff_const.prodMk contDiff_id)
  have hM0 : ∀ p, M 0 p = M₀ p := fun p => by
    simp only [hMdef, hM₀def, zero_mul, add_zero]
  have hM₀sm : ContDiff ℝ ∞ M₀ := by
    have : M₀ = M 0 := funext fun p => (hM0 p).symm
    rw [this]
    exact hMu 0
  -- the bands are immersed along their cores
  have hMimm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc y₁ y₂, Injective (fderiv ℝ (M u) (x, 0)) :=
    fun u hu x hx => injective_fderiv_linearBand hL hY₀ hY₁ hH₀ hH₁ hβ
      ⟨mul_nonneg hu.1 (hβ1 x).1, mul_le_one₀ hu.2 (hβ1 x).1 (hβ1 x).2⟩ (hup x hx) (himm u hu x hx)
  -- the cores are injective on the window
  have hMinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun x => M u (x, 0)) (Icc x₁ x₂) :=
    fun u hu => injOn_core_of_coords (hinj u hu)
  obtain ⟨C, A, hfam, hoffArc, hwinEq, hrest⟩ :=
    exists_implant_germ_family_of_subset hψ hg hℓ hlt hτ hy hwin hM₀sm
      (fun x hx t ht => hstd x hx t ht) hfree hMsm (T := univ) (subset_univ _)
      (fun u _ x t hx => by
        rcases hoff x hx with h0 | ⟨hY, hH⟩
        · simp only [hMdef, hM₀def, h0, mul_zero, zero_mul, add_zero]
        · simp only [hMdef, hM₀def, hY, hH t, sub_self, mul_zero, add_zero])
      hMimm hMinj (fun u hu x hx => hbox u hu x hx)
  obtain ⟨hC0, hA0⟩ := hrest 0 fun x t => hM0 (x, t)
  refine ⟨C, A, hfam, hC0, hA0, fun u => hoffArc u (mem_univ u),
    fun u x hx t ht => hwinEq u (mem_univ u) x hx t ht, fun u k s hs hmem => ?_⟩
  -- the free region persists
  by_cases hin : ∃ s' ∈ Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂), SameParam k k₀ s s'
  · obtain ⟨s', hs', hsame⟩ := hin
    refine ⟨(s' - s₀) / ℓ, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hℓ]
      nlinarith [hs'.1, hy.1]
    · rw [div_le_iff₀ hℓ]
      nlinarith [hs'.2, hy.2.2]
    · have : s₀ + ℓ * ((s' - s₀) / ℓ) = s' := by
        field_simp
        ring
      rwa [this]
  · have hcore : ∀ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ),
        core c' a' k s = Sum.elim c' a' k (s, 0) := fun c' a' => by cases k <;> rfl
    rw [hcore, hoffArc u (mem_univ u) k s hs hin 0, ← hcore] at hmem
    exact hfree k s hs hmem

/-- **A linear implant at fixed level.**  The special case of
`Skein.KRel.exists_implant_family_linear` in which the first coordinate `L` of the two curves
is strictly monotone along the window: it is injective on the window, with a non-zero
derivative on the inner window.  Then the cores of the bands between the two are embedded. -/
theorem exists_implant_family_fixedLevel (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ ℓ x₁ x₂ y₁ y₂ τ : ℝ} (hℓ : 0 < ℓ) (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ)
    (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    {L Y₀ Y₁ β : ℝ → ℝ} {H₀ H₁ : ℝ × ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hY₀ : ContDiff ℝ ∞ Y₀)
    (hY₁ : ContDiff ℝ ∞ Y₁) (hH₀ : ContDiff ℝ ∞ H₀) (hH₁ : ContDiff ℝ ∞ H₁)
    (hβ : ContDiff ℝ ∞ β)
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ !₂[L x, Y₀ x, H₀ (x, t)])
    {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ ψ '' Q →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    (hoff : ∀ x, x ∉ Ioo y₁ y₂ → β x = 0 ∨ Y₁ x = Y₀ x ∧ ∀ t, H₁ (x, t) = H₀ (x, t))
    (hβ1 : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    (hup : ∀ x ∈ Icc y₁ y₂,
      0 < deriv (fun t => H₀ (x, t)) 0 ∧ 0 < deriv (fun t => H₁ (x, t)) 0)
    (hL' : ∀ x ∈ Icc y₁ y₂, deriv L x ≠ 0) (hLinj : InjOn L (Icc x₁ x₂))
    (hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂, (!₂[L x, Y₀ x + u * β x * (Y₁ x - Y₀ x),
      H₀ (x, 0) + u * β x * (H₁ (x, 0) - H₀ (x, 0))] : EuclideanSpace ℝ (Fin 3)) ∈ Q) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C A ∧ C 0 = c ∧ A 0 = a ∧
      (∀ u, EqOffArc (C u) c (A u) a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂)) ∧
      (∀ u, ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ / 3 →
        Sum.elim (C u) (A u) k₀ (s₀ + ℓ * x, t) = ψ !₂[L x, Y₀ x + u * β x * (Y₁ x - Y₀ x),
          H₀ (x, t) + u * β x * (H₁ (x, t) - H₀ (x, t))]) ∧
      ∀ u, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core (C u) (A u) k s ∈ ψ '' Q →
        ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x) :=
  exists_implant_family_linear hψ hg hℓ hlt hτ hy hwin hL hY₀ hY₁ hH₀ hH₁ hβ hstd hfree hoff hβ1
    hup (fun _ _ x hx => Or.inl (hL' x hx))
    (fun _ _ _ hx _ hx' hxx => hLinj hx hx' (congrArg Prod.fst hxx)) hbox

/-- **A linear implant in an implant window.**  The form of
`Skein.KRel.exists_implant_family_linear` for a germ with an implant window whose model is the
band `(x, t) ↦ (L x, Y₀ x, H₀ (x, t))`: the germs of the family, at the times of `[0, 1]`, have
the implant window with the same parameters and the same free region, a third of the width, and
the bands between the two as models. -/
theorem IsImplantWindow.exists_linear_step (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {s₀ ℓ x₁ x₂ τ : ℝ} {L Y₀ Y₁ β : ℝ → ℝ} {H₀ H₁ : ℝ × ℝ → ℝ}
    {P : Set (S × ℝ)}
    (hw : IsImplantWindow ψ c a k₀ s₀ ℓ x₁ x₂ τ
      (fun p => (!₂[L p.1, Y₀ p.1, H₀ p] : EuclideanSpace ℝ (Fin 3))) P)
    {y₁ y₂ : ℝ} (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂) (hL : ContDiff ℝ ∞ L)
    (hY₀ : ContDiff ℝ ∞ Y₀) (hY₁ : ContDiff ℝ ∞ Y₁) (hH₀ : ContDiff ℝ ∞ H₀)
    (hH₁ : ContDiff ℝ ∞ H₁) (hβ : ContDiff ℝ ∞ β)
    (hoff : ∀ x, x ∉ Ioo y₁ y₂ → β x = 0 ∨ Y₁ x = Y₀ x ∧ ∀ t, H₁ (x, t) = H₀ (x, t))
    (hβ1 : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    (hup : ∀ x ∈ Icc y₁ y₂,
      0 < deriv (fun t => H₀ (x, t)) 0 ∧ 0 < deriv (fun t => H₁ (x, t)) 0)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc y₁ y₂,
      deriv L x ≠ 0 ∨ deriv (fun x => Y₀ x + u * β x * (Y₁ x - Y₀ x)) x ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun x => (L x, Y₀ x + u * β x * (Y₁ x - Y₀ x),
      H₀ (x, 0) + u * β x * (H₁ (x, 0) - H₀ (x, 0)))) (Icc x₁ x₂))
    (hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂, ψ !₂[L x, Y₀ x + u * β x * (Y₁ x - Y₀ x),
      H₀ (x, 0) + u * β x * (H₁ (x, 0) - H₀ (x, 0))] ∈ P) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C A ∧ C 0 = c ∧ A 0 = a ∧
      ∀ u ∈ Icc (0 : ℝ) 1, EqOffArc (C u) c (A u) a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ∧
        IsImplantWindow ψ (C u) (A u) k₀ s₀ ℓ x₁ x₂ (τ / 3)
          (fun p => (!₂[L p.1, Y₀ p.1 + u * β p.1 * (Y₁ p.1 - Y₀ p.1),
            H₀ p + u * β p.1 * (H₁ p - H₀ p)] : EuclideanSpace ℝ (Fin 3))) P :=
  hw.exists_step hψ hg hy
    (M := fun u p => !₂[L p.1, Y₀ p.1 + u * β p.1 * (Y₁ p.1 - Y₀ p.1),
      H₀ p + u * β p.1 * (H₁ p - H₀ p)])
    (contDiff_linearBand hL hY₀ hY₁ hH₀ hH₁ hβ)
    (fun x t => by simp only [zero_mul, add_zero])
    (fun u _ x t hx => by
      rcases hoff x hx with h0 | ⟨hY, hH⟩
      · simp only [h0, mul_zero, zero_mul, add_zero]
      · simp only [hY, hH t, sub_self, mul_zero, add_zero])
    (fun u hu x hx => injective_fderiv_linearBand hL hY₀ hY₁ hH₀ hH₁ hβ
      ⟨mul_nonneg hu.1 (hβ1 x).1, mul_le_one₀ hu.2 (hβ1 x).1 (hβ1 x).2⟩ (hup x hx) (himm u hu x hx))
    (fun u hu => injOn_core_of_coords (hinj u hu)) hbox

end LinearImplant

end Skein.KRel
