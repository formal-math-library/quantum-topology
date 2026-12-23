/-
The correcting potential of a transgression form.
-/
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Manifold3.KKT.Family

/-!
# The correcting potential

A one-form on the triples `(u, x, d)` of a parameter, a point and a direction is carried to the
pairs of points by a secant `D`: it is read at `(u, x, D (x, y))` and at `(u, y, D (x, y))`, the
two readings are averaged and cut off.  Its exterior derivative corrects a propagator to a family
of propagators whose boundary data differs by the derivative of the one-form.

## Main definitions

* `Manifold3.KKT.IsTransgression`: the one-forms in question.
* `Manifold3.KKT.secantPotential`: the one-form on pairs of points.

## Main results

* `Manifold3.KKT.secantPotential_swap`: it is antisymmetric.
* `Manifold3.KKT.isSmoothFormOn_secantPotential`: it is smooth off the diagonal and infinity.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A one-form on `ℝ × (M × ℝ³)` that may serve as transgression of boundary data: it is smooth
at the nonzero directions, depends on their rays alone, is odd, vanishes over the ball of radius
`r` at infinity and at the parameter zero kills the vectors without parameter component. -/
structure IsTransgression (e : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ)
    (Θ : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) →
      TangentSpace familyModel q [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  /-- It is smooth. -/
  smooth : IsSmoothFormOn familyModel {q | q.2.2 ≠ 0} Θ
  /-- It is basic for the positive multiples of the directions. -/
  basic : ∀ (u : ℝ) (x : M) (d : EuclideanSpace ℝ (Fin 3)) (c : ℝ), d ≠ 0 → 0 < c →
    ∀ (s t : ℝ) (a v : EuclideanSpace ℝ (Fin 3)),
      Θ (u, x, c • d) ![(s, a, c • v + t • d)] = Θ (u, x, d) ![(s, a, v)]
  /-- It is odd. -/
  odd : ∀ (u : ℝ) (x : M) (d : EuclideanSpace ℝ (Fin 3)), d ≠ 0 →
    ∀ (s : ℝ) (a v : EuclideanSpace ℝ (Fin 3)),
      Θ (u, x, -d) ![(s, a, -v)] = -Θ (u, x, d) ![(s, a, v)]
  /-- It vanishes near infinity. -/
  nearInfinity : ∀ (u : ℝ) (w d : EuclideanSpace ℝ (Fin 3)), d ≠ 0 → ‖w‖ < r →
    Θ (u, e w, d) = 0
  /-- It vanishes at the start. -/
  initial : ∀ (x : M) (d : EuclideanSpace ℝ (Fin 3)), d ≠ 0 →
    ∀ a v : EuclideanSpace ℝ (Fin 3), Θ (0, x, d) ![(0, a, v)] = 0

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H X]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a map to the triples is that of its components. -/
theorem mfderiv_triple {u : X → ℝ} {f : X → M} {g : X → E3} {q : X}
    (hu : MDifferentiableAt J 𝓘(ℝ, ℝ) u q) (hf : MDifferentiableAt J (𝓡 3) f q)
    (hg : MDifferentiableAt J (𝓡 3) g q) (w : TangentSpace J q) :
    mfderiv J familyModel (fun x => (u x, f x, g x)) q w =
      (mfderiv J 𝓘(ℝ, ℝ) u q w, mfderiv J (𝓡 3) f q w, mfderiv J (𝓡 3) g q w) := by
  rw [hu.mfderiv_prod (hf.prodMk hg), hf.mfderiv_prod hg]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- A pull-back of a one-form evaluated at a vector. -/
theorem pullback_oneForm_apply
    (Θ : (q : ℝ × (M × E3)) → TangentSpace familyModel q [⋀^Fin 1]→L[ℝ] ℝ)
    (f : X → ℝ × (M × E3)) (q : X) (w : TangentSpace J q) :
    pullback J familyModel f Θ q ![w] = Θ (f q) ![mfderiv J familyModel f q w] := by
  rw [pullback_apply]
  congr 1
  funext i
  fin_cases i
  rfl

variable (D : M × M → EuclideanSpace ℝ (Fin 3))
  (Θ : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 1]→L[ℝ] ℝ)
  (χ : M × M → ℝ)

/-- The average of the two readings of `Θ` through the secant `D`, cut off by `χ`. -/
def secantPotential (q : ℝ × (M × M)) : TangentSpace familyModel q [⋀^Fin 1]→L[ℝ] ℝ :=
  χ q.2 • (1 / 2 : ℝ) •
    (pullback familyModel familyModel (fun q : ℝ × (M × M) => (q.1, q.2.1, D q.2)) Θ q +
      pullback familyModel familyModel (fun q : ℝ × (M × M) => (q.1, q.2.2, D q.2)) Θ q)

variable {D Θ χ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value of the potential where the secant is differentiable. -/
theorem secantPotential_apply (q : ℝ × (M × M))
    (hD : MDifferentiableAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) D q.2) (s : ℝ) (a b : E3) :
    secantPotential D Θ χ q ![(s, a, b)] = χ q.2 * ((1 / 2) *
      (Θ (q.1, q.2.1, D q.2) ![(s, a, mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) D q.2 (a, b))] +
        Θ (q.1, q.2.2, D q.2) ![(s, b, mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) D q.2 (a, b))])) := by
  have h1 : MDifferentiableAt familyModel 𝓘(ℝ, ℝ) (Prod.fst : ℝ × (M × M) → ℝ) q :=
    mdifferentiableAt_fst
  have h2 : MDifferentiableAt familyModel ((𝓡 3).prod (𝓡 3))
      (Prod.snd : ℝ × (M × M) → M × M) q := mdifferentiableAt_snd
  have hx : MDifferentiableAt familyModel (𝓡 3) (fun q : ℝ × (M × M) => q.2.1) q :=
    mdifferentiableAt_fst.comp q h2
  have hy : MDifferentiableAt familyModel (𝓡 3) (fun q : ℝ × (M × M) => q.2.2) q :=
    mdifferentiableAt_snd.comp q h2
  have hDq : MDifferentiableAt familyModel (𝓡 3) (fun q : ℝ × (M × M) => D q.2) q :=
    hD.comp q h2
  have e1 : mfderiv familyModel 𝓘(ℝ, ℝ) (Prod.fst : ℝ × (M × M) → ℝ) q (s, a, b) = s := by
    rw [mfderiv_fst]; rfl
  have ex : mfderiv familyModel (𝓡 3) (fun q : ℝ × (M × M) => q.2.1) q (s, a, b) = a := by
    rw [show (fun q : ℝ × (M × M) => q.2.1) = Prod.fst ∘ Prod.snd from rfl,
      mfderiv_comp q mdifferentiableAt_fst h2, mfderiv_fst, mfderiv_snd]
    rfl
  have ey : mfderiv familyModel (𝓡 3) (fun q : ℝ × (M × M) => q.2.2) q (s, a, b) = b := by
    rw [show (fun q : ℝ × (M × M) => q.2.2) = Prod.snd ∘ Prod.snd from rfl,
      mfderiv_comp q mdifferentiableAt_snd h2, mfderiv_snd, mfderiv_snd]
    rfl
  have eD : mfderiv familyModel (𝓡 3) (fun q : ℝ × (M × M) => D q.2) q (s, a, b) =
      mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) D q.2 (a, b) := by
    rw [show (fun q : ℝ × (M × M) => D q.2) = D ∘ Prod.snd from rfl,
      mfderiv_comp q hD h2, mfderiv_snd]
    rfl
  simp only [secantPotential, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, smul_eq_mul]
  erw [pullback_oneForm_apply, pullback_oneForm_apply, mfderiv_triple h1 hx hDq,
    mfderiv_triple h1 hy hDq, e1, ex, ey, eD]
  rfl

variable {e : EuclideanSpace ℝ (Fin 3) → M} {r : ℝ}

/-- The rule of odd forms at every direction, for a form that is zero at direction zero. -/
theorem IsTransgression.odd_all (hΘ : IsTransgression e r Θ) (h0 : ∀ u x, Θ (u, x, 0) = 0)
    (u : ℝ) (x : M) (d : E3) (s : ℝ) (a v : E3) :
    Θ (u, x, -d) ![(s, a, -v)] = -Θ (u, x, d) ![(s, a, v)] := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [neg_zero, h0]
    simp
  · exact hΘ.odd u x d hd s a v

/-- A form zero at direction zero vanishes over the ball at infinity at every direction. -/
theorem IsTransgression.eq_zero_of_mem (hΘ : IsTransgression e r Θ)
    (h0 : ∀ u x, Θ (u, x, 0) = 0) (u : ℝ) {x : M} (hx : x ∈ e '' Metric.ball 0 r) (d : E3) :
    Θ (u, x, d) = 0 := by
  obtain ⟨w, hw, rfl⟩ := hx
  rcases eq_or_ne d 0 with rfl | hd
  · exact h0 u (e w)
  · exact hΘ.nearInfinity u w d hd (mem_ball_zero_iff.1 hw)

omit [IsManifold (𝓡 3) ∞ M] in
/-- Where the cut-off vanishes, so does the potential. -/
theorem secantPotential_eq_zero {q : ℝ × (M × M)} (h : χ q.2 = 0) :
    secantPotential D Θ χ q = 0 := by
  rw [secantPotential, h, zero_smul]

/-- Over the ball at infinity the potential vanishes. -/
theorem secantPotential_eq_zero_of_mem (hΘ : IsTransgression e r Θ)
    (h0 : ∀ u x, Θ (u, x, 0) = 0) {q : ℝ × (M × M)}
    (h : q.2 ∈ (e '' Metric.ball 0 r) ×ˢ (e '' Metric.ball 0 r)) :
    secantPotential D Θ χ q = 0 := by
  simp only [secantPotential, pullback, hΘ.eq_zero_of_mem h0 _ h.1,
    hΘ.eq_zero_of_mem h0 _ h.2]
  ext v
  simp

/-- The potential is antisymmetric. -/
theorem secantPotential_swap (hΘ : IsTransgression e r Θ) (h0 : ∀ u x, Θ (u, x, 0) = 0)
    (hDsymm : ∀ x y, D (y, x) = -D (x, y)) (hχ : ∀ x y, χ (y, x) = χ (x, y)) (q : ℝ × (M × M))
    (hD : MDifferentiableAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) D q.2)
    (hD' : MDifferentiableAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) D q.2.swap) :
    pullback familyModel familyModel (fun q : ℝ × (M × M) => (q.1, q.2.2, q.2.1))
        (secantPotential D Θ χ) q =
      -secantPotential D Θ χ q := by
  obtain ⟨u, x, y⟩ := q
  ext v
  obtain ⟨⟨s, a, b⟩, hv⟩ : ∃ w : ℝ × E3 × E3, v = ![w] :=
    ⟨v 0, funext fun i => by fin_cases i; rfl⟩
  have hs : mfderiv familyModel familyModel (fun q : ℝ × (M × M) => (q.1, q.2.2, q.2.1))
      (u, x, y) (s, a, b) = (s, b, a) := by
    have hswap : (fun q : ℝ × (M × M) => (q.1, q.2.2, q.2.1)) =
        fun q : ℝ × (M × M) => (q.1, q.2.swap) := rfl
    have h2 : MDifferentiableAt familyModel ((𝓡 3).prod (𝓡 3))
        (Prod.snd : ℝ × (M × M) → M × M) (u, x, y) := mdifferentiableAt_snd
    have hsw : MDifferentiableAt ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3))
        (Prod.swap : M × M → M × M) (x, y) :=
      mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
    have hswd : mfderiv ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) (Prod.swap : M × M → M × M)
        (x, y) (a, b) = (b, a) := by
      rw [show (Prod.swap : M × M → M × M) = fun p => (p.2, p.1) from rfl,
        mdifferentiableAt_snd.mfderiv_prod mdifferentiableAt_fst, mfderiv_snd, mfderiv_fst]
      rfl
    rw [hswap]
    erw [mdifferentiableAt_fst.mfderiv_prod (hsw.comp (u, x, y) h2), mfderiv_fst]
    refine Prod.ext rfl ?_
    show mfderiv familyModel ((𝓡 3).prod (𝓡 3)) (Prod.swap ∘ Prod.snd) (u, x, y) (s, a, b) = _
    rw [mfderiv_comp (u, x, y) hsw h2, mfderiv_snd]
    exact hswd
  have hanti : mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) D (y, x) (b, a) =
      -mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) D (x, y) (a, b) := by
    have hcomp : D ∘ Prod.swap = -D := funext fun p => hDsymm p.1 p.2
    have hsw : MDifferentiableAt ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3))
        (Prod.swap : M × M → M × M) (x, y) :=
      mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
    have h := congrArg (fun L => L (a, b)) (mfderiv_comp (x, y) hD' hsw)
    rw [hcomp, mfderiv_neg] at h
    rw [show (Prod.swap : M × M → M × M) = fun p => (p.2, p.1) from rfl,
      mdifferentiableAt_snd.mfderiv_prod mdifferentiableAt_fst, mfderiv_snd, mfderiv_fst] at h
    exact h.symm
  subst hv
  have hp : pullback familyModel familyModel (fun q : ℝ × (M × M) => (q.1, q.2.2, q.2.1))
      (secantPotential D Θ χ) (u, x, y) ![(s, a, b)] =
        secantPotential D Θ χ (u, y, x) ![(s, b, a)] := by
    rw [pullback_apply]
    congr 1
    funext i
    fin_cases i
    exact hs
  refine hp.trans ?_
  show secantPotential D Θ χ (u, y, x) ![(s, b, a)] = -(secantPotential D Θ χ (u, x, y) ![(s, a, b)])
  erw [secantPotential_apply (u, y, x) hD',
    secantPotential_apply (u, x, y) hD, hanti, hDsymm x y, hχ x y, hΘ.odd_all h0,
    hΘ.odd_all h0]
  ring

/-- At the start the potential kills the vectors without parameter component. -/
theorem secantPotential_initial (hΘ : IsTransgression e r Θ) (h0 : ∀ u x, Θ (u, x, 0) = 0)
    (p : M × M) (hD : MDifferentiableAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) D p) (a b : E3) :
    secantPotential D Θ χ (0, p) ![(0, a, b)] = 0 := by
  have key : ∀ (x : M) (d a v : E3), Θ (0, x, d) ![(0, a, v)] = 0 := by
    intro x d a v
    rcases eq_or_ne d 0 with rfl | hd
    · simp [h0]
    · exact hΘ.initial x d hd a v
  refine (secantPotential_apply (0, p) hD 0 a b).trans ?_
  erw [key, key]
  simp

variable [T2Space M] {a : M}

/-- The potential is smooth at the pairs of distinct points off infinity, outside the support of
the cut-off and over the ball at infinity. -/
theorem isSmoothFormOn_secantPotential (hΘ : IsTransgression e r Θ)
    (h0 : ∀ u x, Θ (u, x, 0) = 0) (hZ : IsOpen (e '' Metric.ball 0 r))
    (hDs : ∀ p : M × M, p.1 ≠ a → p.2 ≠ a →
      ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ D p)
    (hχs : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ χ)
    (hχ : tsupport χ ⊆ {p | p.1 = p.2 ∨ D p ≠ 0}) :
    IsSmoothFormOn familyModel {q : ℝ × (M × M) | (q.2.1 ≠ q.2.2 ∧ q.2.1 ≠ a ∧ q.2.2 ≠ a) ∨
      q.2 ∉ tsupport χ ∨ q.2 ∈ (e '' Metric.ball 0 r) ×ˢ (e '' Metric.ball 0 r)}
      (secantPotential D Θ χ) := by
  set S : Set (M × M) := {p | p.1 ≠ p.2 ∧ p.1 ≠ a ∧ p.2 ≠ a} with hS
  have hSo : IsOpen S := (isOpen_ne_fun continuous_fst continuous_snd).inter
    ((isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))
  have hDc : ContinuousOn D S := fun p hp =>
    (hDs p hp.2.1 hp.2.2).continuousAt.continuousWithinAt
  set V : Set (ℝ × (M × M)) := Prod.snd ⁻¹' (S ∩ D ⁻¹' {0}ᶜ) with hV
  have hVo : IsOpen V :=
    (hDc.isOpen_inter_preimage hSo isOpen_compl_singleton).preimage continuous_snd
  have hm : ∀ q ∈ V, ContMDiffAt familyModel (𝓡 3) ∞ (fun q : ℝ × (M × M) => D q.2) q :=
    fun q hq => (hDs q.2 hq.1.2.1 hq.1.2.2).comp q contMDiffAt_snd
  have hs1 : IsSmoothFormOn familyModel V (pullback familyModel familyModel
      (fun q : ℝ × (M × M) => (q.1, q.2.1, D q.2)) Θ) := by
    refine hΘ.smooth.pullback hVo (fun q hq => ?_) fun q hq => hq.2
    exact contMDiffAt_fst.prodMk ((contMDiffAt_fst.comp q contMDiffAt_snd).prodMk (hm q hq))
  have hs2 : IsSmoothFormOn familyModel V (pullback familyModel familyModel
      (fun q : ℝ × (M × M) => (q.1, q.2.2, D q.2)) Θ) := by
    refine hΘ.smooth.pullback hVo (fun q hq => ?_) fun q hq => hq.2
    exact contMDiffAt_fst.prodMk ((contMDiffAt_snd.comp q contMDiffAt_snd).prodMk (hm q hq))
  have hav := ((hs1.add hs2).smul (1 / 2))
  have h1 : IsSmoothFormOn familyModel (Prod.snd ⁻¹' S) (secantPotential D Θ χ) := by
    refine IsSmoothFormOn.fun_smul (U := Prod.snd ⁻¹' tsupport χ) ?_
      (hχs.comp contMDiff_snd)
      (closure_minimal (fun q hq => subset_tsupport χ hq)
        ((isClosed_tsupport χ).preimage continuous_snd))
    exact hav.mono fun q hq => ⟨hq.1, (hχ hq.2).resolve_left hq.1.1⟩
  have hO2 : IsOpen (Prod.snd ⁻¹' (tsupport χ)ᶜ : Set (ℝ × (M × M))) :=
    (isClosed_tsupport χ).isOpen_compl.preimage continuous_snd
  have hO3 : IsOpen (Prod.snd ⁻¹' ((e '' Metric.ball 0 r) ×ˢ (e '' Metric.ball 0 r)) :
      Set (ℝ × (M × M))) := (hZ.prod hZ).preimage continuous_snd
  intro q hq
  rcases hq with hq | hq | hq
  · exact h1 q hq
  · exact isSmoothFormOn_zero.congr hO2
      (fun x hx => secantPotential_eq_zero (image_eq_zero_of_notMem_tsupport hx)) q hq
  · exact isSmoothFormOn_zero.congr hO3
      (fun x hx => secantPotential_eq_zero_of_mem hΘ h0 hx) q hq

end Manifold3.KKT

end
