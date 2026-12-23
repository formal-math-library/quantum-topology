/-
Primitives along one line of closed forms on the cylinder over a manifold.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.FormCalculus
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.TimeIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The Poincaré lemma along one line

For a closed form `T` on `M × ℝ` the integral of `T` from a base time to the time of the point,
pulled back from `M`, has derivative `T` minus its slice at the base time.  If `T` vanishes outside
`a ≤ t ≤ b` and its integral over this interval is `dβ`, subtracting the derivative of `F(t) β`,
for a function `F` rising from `0` to `1`, gives a primitive of `T` that vanishes for large `|t|`.
This is one step of the Poincaré lemma with compact supports.

## Main definitions and results

* `Manifold.linePrimitive T a`: the primitive.
* `Manifold.extDeriv_linePrimitive`: its derivative.
* `Manifold.boundedPrimitive T β a b`: the primitive with support bounded along the line, with
  its derivative, support and naturality.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ}
  {T : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ} {a : ℝ}
  {U : Set M}

/-- The integral of `T` from the time `a` to the time of the point, as a form on the cylinder. -/
def linePrimitive (T : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (a : ℝ) : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin q]→L[ℝ] ℝ := fun p =>
  show (E × ℝ) [⋀^Fin q]→L[ℝ] ℝ from
    (show E [⋀^Fin q]→L[ℝ] ℝ from timeIntegral T a p.2 p.1).compContinuousLinearMap
      (ContinuousLinearMap.fst ℝ E ℝ)

/-- The contraction of the time coordinate to `a`, parametrised by the last coordinate. -/
def timeContraction (a : ℝ) (p : (M × ℝ) × ℝ) : M × ℝ := (p.1.1, a + p.2 * (p.1.2 - a))

omit [IsManifold I ∞ M] in
/-- The contraction is smooth. -/
theorem contMDiff_timeContraction (a : ℝ) :
    ContMDiff ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (timeContraction (M := M) a) := by
  refine (contMDiff_fst.comp contMDiff_fst).prodMk ?_
  exact ((contDiff_const.add (contDiff_snd.mul (contDiff_fst.sub contDiff_const)) :
    ContDiff ℝ ∞ fun r : ℝ × ℝ => a + r.2 * (r.1 - a))).comp_contMDiff
      ((contMDiff_snd.comp contMDiff_fst).prodMk_space contMDiff_snd)

omit [IsManifold I ∞ M] in
/-- The derivative of the contraction. -/
theorem mfderiv_timeContraction (a : ℝ) (x : M) (s u : ℝ) (v : E) (r c : ℝ) :
    (show (E × ℝ) × ℝ →L[ℝ] E × ℝ from
      mfderiv ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (timeContraction a) ((x, s), u))
        ((v, r), c) = (v, c * (s - a) + u * r) := by
  have h1 := (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ)) (x, s)).comp ((x, s), u)
    (hasMFDerivAt_fst (I := I.prod 𝓘(ℝ)) (I' := 𝓘(ℝ)) ((x, s), u))
  have h2 := (hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ)) (x, s)).comp ((x, s), u)
    (hasMFDerivAt_fst (I := I.prod 𝓘(ℝ)) (I' := 𝓘(ℝ)) ((x, s), u))
  have h3 := hasMFDerivAt_snd (I := I.prod 𝓘(ℝ)) (I' := 𝓘(ℝ)) ((x, s), u)
  have hF : HasFDerivAt (fun r : ℝ × ℝ => a + r.2 * (r.1 - a))
      (u • ContinuousLinearMap.fst ℝ ℝ ℝ + (s - a) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, u) :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, u) : ℝ × ℝ))).mul
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, u) : ℝ × ℝ))).sub_const a)).const_add a
  have h4 : HasMFDerivAt ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun p : (M × ℝ) × ℝ => a + p.2 * (p.1.2 - a)) ((x, s), u)
      ((u • ContinuousLinearMap.fst ℝ ℝ ℝ + (s - a) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ (E × ℝ) ℝ)).prod
          (ContinuousLinearMap.snd ℝ (E × ℝ) ℝ))) :=
    HasMFDerivAt.comp (f := fun p : (M × ℝ) × ℝ => (p.1.2, p.2)) ((x, s), u)
      (show HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) _ (s, u) _ from hF.hasMFDerivAt)
      (show HasMFDerivAt ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) _ ((x, s), u) _ by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact h2.prodMk h3)
  have h5 := (h1.prodMk h4).mfderiv
  rw [show (show (E × ℝ) × ℝ →L[ℝ] E × ℝ from
      mfderiv ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (timeContraction a) ((x, s), u)) = _ from h5]
  show (v, u * r + (s - a) * c) = (v, c * (s - a) + u * r)
  rw [add_comm, mul_comm (s - a)]

section Boundaryless

variable [I.Boundaryless] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The primitive is the integral over the interval `[0, 1]` of the form pulled back by the
contraction. -/
theorem linePrimitive_eq_timeIntegral (hU : IsOpen U)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) T) {p : M × ℝ} (hp : p.1 ∈ U) :
    linePrimitive T a p = timeIntegral (Manifold.pullback ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ))
      (I.prod 𝓘(ℝ)) (timeContraction a) T) 0 1 p := by
  obtain ⟨x, s⟩ := p
  ext v
  revert v
  show ∀ v : Fin q → E × ℝ, _
  intro v
  have hG : IsSmoothFormOn ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ))
      (Manifold.pullback ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (timeContraction a) T) :=
    h.pullback ((hU.prod isOpen_univ).prod isOpen_univ)
      (fun p _ => contMDiff_timeContraction a p) fun p hp => ⟨hp.1.1, mem_univ _⟩
  refine (timeIntegral_apply h hp (fun i => (v i).1)).trans ?_
  refine Eq.trans ?_ (timeIntegral_apply hG (x := (x, s)) ⟨hp, mem_univ _⟩ v).symm
  set f : ℝ → ℝ := fun t => T (x, t)
    (Fin.cons (0, 1) (fun i => ((v i).1, 0)) : Fin (q + 1) → E × ℝ)
  have key : ∀ u : ℝ, Manifold.pullback ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      (timeContraction a) T ((x, s), u)
        (Fin.cons (0, 1) (fun i => (v i, 0)) : Fin (q + 1) → (E × ℝ) × ℝ) =
      (s - a) * f (a + u * (s - a)) := by
    intro u
    set w : (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ := T (x, a + u * (s - a)) with hw
    show w (fun i => (show (E × ℝ) × ℝ →L[ℝ] E × ℝ from mfderiv ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ))
        (I.prod 𝓘(ℝ)) (timeContraction a) ((x, s), u))
          ((Fin.cons (0, 1) (fun i => (v i, 0)) : Fin (q + 1) → (E × ℝ) × ℝ) i)) =
      (s - a) * w (Fin.cons (0, 1) (fun i => ((v i).1, 0)) : Fin (q + 1) → E × ℝ)
    have hv : (fun i => (show (E × ℝ) × ℝ →L[ℝ] E × ℝ from mfderiv ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ))
        (I.prod 𝓘(ℝ)) (timeContraction a) ((x, s), u))
          ((Fin.cons (0, 1) (fun i => (v i, 0)) : Fin (q + 1) → (E × ℝ) × ℝ) i)) =
        (Fin.cons ((s - a) • ((0, 1) : E × ℝ))
          (fun i => ((v i).1, 0) + (u * (v i).2) • ((0, 1) : E × ℝ)) : Fin (q + 1) → E × ℝ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        rw [show ((0, 1) : (E × ℝ) × ℝ) = (((0 : E), (0 : ℝ)), (1 : ℝ)) from rfl,
          mfderiv_timeContraction]
        simp
      · simp only [Fin.cons_succ]
        rw [show ((v j, 0) : (E × ℝ) × ℝ) = (((v j).1, (v j).2), (0 : ℝ)) from rfl,
          mfderiv_timeContraction]
        simp
    rw [hv, ← smul_eq_mul]
    exact apply_cons_add_smul w (s - a) ((0, 1) : E × ℝ) _ _
  refine Eq.trans ?_ (intervalIntegral.integral_congr (f := fun u => (s - a) * f (a + u * (s - a)))
    fun u _ => (key u).symm)
  rw [intervalIntegral.integral_const_mul]
  have := intervalIntegral.smul_integral_comp_mul_add f (s - a) a (a := 0) (b := 1)
  rw [smul_eq_mul] at this
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at this
  show (∫ t in a..s, f t) = _
  rw [← this]
  congr 2
  funext u
  ring_nf
where
  /-- Adding multiples of the first vector to the others does not change the value. -/
  apply_cons_add_smul {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (w : G [⋀^Fin (q + 1)]→L[ℝ] ℝ) (c : ℝ) (e : G) (y : Fin q → G) (r : Fin q → ℝ) :
      w (Fin.cons (c • e) fun i => y i + r i • e) = c • w (Fin.cons e y) := by
    have h1 : w (Fin.cons (c • e) fun i => y i + r i • e) =
        c • w (Fin.cons e fun i => y i + r i • e) :=
      w.toContinuousMultilinearMap.toMultilinearMap.cons_smul _ c e
    rw [h1]
    congr 1
    classical
    suffices h : ∀ t : Finset (Fin q),
        w (Fin.cons e fun i => if i ∈ t then y i + r i • e else y i) = w (Fin.cons e y) by
      simpa using h Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      set g : Fin q → G := fun i => if i ∈ t then y i + r i • e else y i with hg
      have hu : (fun i => if i ∈ insert j t then y i + r i • e else y i) =
          Function.update g j (y j + r j • e) := by
        funext i
        rcases eq_or_ne i j with rfl | hi
        · simp
        · simp [hi, hg]
      have hgj : Function.update g j (y j) = g := by
        conv_rhs => rw [← Function.update_eq_self j g]
        simp [hg, hj]
      rw [hu, Fin.cons_update, w.map_update_add, w.map_update_smul, ← Fin.cons_update,
        ← Fin.cons_update, hgj]
      have h0 : w (Fin.cons e (Function.update g j e)) = 0 :=
        w.map_eq_zero_of_eq _ (i := 0) (j := j.succ) (by simp) (Fin.succ_ne_zero j).symm
      show w (Fin.cons e g) + r j • w (Fin.cons e (Function.update g j e)) = _
      rw [h0, smul_zero, add_zero, ih]

/-- The primitive is smooth on the lines over an open set on which the form is. -/
theorem IsSmoothFormOn.linePrimitive (hU : IsOpen U)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) T) (a : ℝ) :
    IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) (Manifold.linePrimitive T a) := by
  have hG := h.pullback (I := (I.prod 𝓘(ℝ)).prod 𝓘(ℝ))
    (V := (U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) ((hU.prod isOpen_univ).prod isOpen_univ)
    (fun p _ => contMDiff_timeContraction a p) fun p hp => ⟨hp.1.1, mem_univ _⟩
  exact (hG.timeIntegral (hU.prod isOpen_univ) 0 1).congr (hU.prod isOpen_univ) fun p hp =>
    linePrimitive_eq_timeIntegral hU h hp.1

/-- The derivative of the primitive of a closed form: the form minus its slice at the base
time. -/
theorem extDeriv_linePrimitive (hU : IsOpen U)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) T)
    (hd : ∀ p ∈ U ×ˢ (univ : Set ℝ), extDeriv (I.prod 𝓘(ℝ)) T p = 0) {p : M × ℝ}
    (hp : p.1 ∈ U) :
    extDeriv (I.prod 𝓘(ℝ)) (Manifold.linePrimitive T a) p =
      T p - Manifold.pullback (I.prod 𝓘(ℝ)) I Prod.fst
        (Manifold.pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, a)) T) p := by
  have hV : IsOpen ((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) :=
    (hU.prod isOpen_univ).prod isOpen_univ
  have hG := h.pullback (I := (I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) hV
    (fun p _ => contMDiff_timeContraction a p) fun p hp => ⟨hp.1.1, mem_univ _⟩
  have hGd : ∀ z ∈ (U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ), extDeriv ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ))
      (Manifold.pullback ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (timeContraction a) T) z = 0 := by
    intro z hz
    rw [h.extDeriv_pullback hV (fun p _ => contMDiff_timeContraction a p)
      (fun p hp => ⟨hp.1.1, mem_univ _⟩) hz]
    ext v
    rw [pullback_apply, hd (timeContraction a z) ⟨hz.1.1, mem_univ _⟩]
    rfl
  have hpU : p ∈ U ×ˢ (univ : Set ℝ) := ⟨hp, mem_univ _⟩
  rw [extDeriv_congr_of_eqOn (hU.prod isOpen_univ)
    (fun z hz => linePrimitive_eq_timeIntegral hU h hz.1) hpU,
    extDeriv_timeIntegral (hU.prod isOpen_univ) hG hGd hpU]
  have hc : ∀ u : ℝ, Manifold.pullback (I.prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ))
      (fun y : M × ℝ => (y, u))
      (Manifold.pullback ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (timeContraction a) T) p =
      Manifold.pullback (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
        (timeContraction a ∘ fun y : M × ℝ => (y, u)) T p := fun u => by
    rw [pullback_comp ((contMDiff_timeContraction a).mdifferentiable (by simp))
      ((contMDiff_slice u).mdifferentiable (by simp))]
  have h1 : (timeContraction a ∘ fun y : M × ℝ => (y, (1 : ℝ))) = id := by
    funext y
    refine Prod.ext rfl ?_
    show a + 1 * (y.2 - a) = y.2
    ring
  have h0 : (timeContraction a ∘ fun y : M × ℝ => (y, (0 : ℝ))) =
      ((fun y : M => (y, a)) ∘ Prod.fst) := by
    funext y
    refine Prod.ext rfl ?_
    show a + 0 * (y.2 - a) = a
    ring
  rw [hc, hc, h1, h0, pullback_id, pullback_comp ((contMDiff_slice a).mdifferentiable (by simp))
    mdifferentiable_fst]

/-- The function that rises from zero to one between `a - 1/2` and `b + 1/2`. -/
def lineStep (a b t : ℝ) : ℝ := Real.smoothTransition ((t - (a - 1 / 2)) / (b - a + 1))

theorem contDiff_lineStep (a b : ℝ) : ContDiff ℝ ∞ (lineStep a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem lineStep_of_le {b t : ℝ} (hab : a ≤ b) (ht : t ≤ a - 1 / 2) : lineStep a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem lineStep_of_ge {b t : ℝ} (hab : a ≤ b) (ht : b + 1 / 2 ≤ t) : lineStep a b t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

variable {b : ℝ}

/-- The primitive `∫ₐᵗ T - d (F(t) β)` of a closed form `T` with `∫ₐᵇ T = dβ`. -/
def boundedPrimitive (T : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 2)]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) (a b : ℝ) :
    (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
  Manifold.linePrimitive T a - extDeriv (I.prod 𝓘(ℝ)) (fun p : M × ℝ =>
    lineStep a b p.2 • Manifold.pullback (I.prod 𝓘(ℝ)) I (Prod.fst : M × ℝ → M) β p)

variable {T : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 2)]→L[ℝ] ℝ}
  {β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem IsSmoothFormOn.lineStep_smul_fst (hU : IsOpen U) (hβ : IsSmoothFormOn I U β) (a b : ℝ) :
    IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) fun p : M × ℝ =>
      lineStep a b p.2 • Manifold.pullback (I.prod 𝓘(ℝ)) I (Prod.fst : M × ℝ → M) β p :=
  (hβ.pullback (hU.prod isOpen_univ) (fun _ _ => contMDiffAt_fst) fun _ hp => hp.1).smul_fun
    ((contDiff_lineStep a b).contMDiff.comp contMDiff_snd)

/-- The bounded primitive is smooth. -/
theorem IsSmoothFormOn.boundedPrimitive (hU : IsOpen U)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) T) (hβ : IsSmoothFormOn I U β)
    (a b : ℝ) :
    IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) (Manifold.boundedPrimitive T β a b) :=
  (h.linePrimitive hU a).sub ((hβ.lineStep_smul_fst hU a b).extDeriv (hU.prod isOpen_univ))

/-- **One step of the Poincaré lemma with compact supports**: the bounded primitive of a closed
form that vanishes at the time `a` is a primitive. -/
theorem extDeriv_boundedPrimitive (hU : IsOpen U)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) T)
    (hd : ∀ p ∈ U ×ˢ (univ : Set ℝ), extDeriv (I.prod 𝓘(ℝ)) T p = 0)
    (ha : ∀ x ∈ U, T (x, a) = 0) (hβ : IsSmoothFormOn I U β) {p : M × ℝ} (hp : p.1 ∈ U) :
    extDeriv (I.prod 𝓘(ℝ)) (Manifold.boundedPrimitive T β a b) p = T p := by
  have hV : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hθ := hβ.lineStep_smul_fst hU a b
  have hpU : p ∈ U ×ˢ (univ : Set ℝ) := ⟨hp, mem_univ _⟩
  rw [Manifold.boundedPrimitive, (h.linePrimitive hU a).extDeriv_sub (hθ.extDeriv hV) hpU,
    extDeriv_linePrimitive hU h hd hp, extDeriv_extDeriv_apply hV hθ hpU]
  have h0 : Manifold.pullback (I.prod 𝓘(ℝ)) I Prod.fst
      (Manifold.pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, a)) T) p = 0 := by
    ext v
    show T (p.1, a) _ = 0
    rw [ha p.1 hp]
    rfl
  rw [h0, sub_zero, sub_zero]

omit [FiniteDimensional ℝ E] in
/-- The line primitive vanishes before the support and, where the integral of the form vanishes,
after it. -/
theorem linePrimitive_eq_zero {k : ℕ}
    {T : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) T) {x : M} (hx : x ∈ U)
    (hsupp : ∀ t, t ∉ Ioo a b → T (x, t) = 0) (hint : Manifold.timeIntegral T a b x = 0)
    {t : ℝ} (ht : t ∉ Ioo a b) : Manifold.linePrimitive T a (x, t) = 0 := by
  suffices hz : Manifold.timeIntegral T a t x = 0 by
    show (show E [⋀^Fin k]→L[ℝ] ℝ from
      Manifold.timeIntegral T a t x).compContinuousLinearMap _ = 0
    rw [hz]
    rfl
  rcases le_or_gt t a with hta | hta
  · exact timeIntegral_eq_zero fun s hs => hsupp s fun h' => by
      rw [uIcc_of_ge hta] at hs
      exact absurd h'.1 (not_lt.2 hs.2)
  · rw [← hint]
    exact timeIntegral_eq_of_ge h hx hsupp (not_lt.1 fun hlt => ht ⟨hta, hlt⟩)
where
  /-- Past the support the integral no longer changes. -/
  timeIntegral_eq_of_ge {k : ℕ}
      {T : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (k + 1)]→L[ℝ] ℝ}
      (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) T) {x : M} (hx : x ∈ U)
      (hsupp : ∀ t, t ∉ Ioo a b → T (x, t) = 0) {t : ℝ} (ht : b ≤ t) :
      Manifold.timeIntegral T a t x = Manifold.timeIntegral T a b x := by
    have hc := continuous_timeInsertion h hx
    show (∫ s in a..t, timeInsertion E k _) = ∫ s in a..b, timeInsertion E k _
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := b)
      (hc.intervalIntegrable a b) (hc.intervalIntegrable b t),
      intervalIntegral.integral_congr (a := b) (b := t) (g := fun _ => 0) fun s hs => by
        rw [uIcc_of_le ht] at hs
        show timeInsertion E k _ = 0
        rw [hsupp s fun h' => absurd h'.2 (not_lt.2 hs.1)]
        exact map_zero _]
    simp

omit [FiniteDimensional ℝ E] in
/-- The bounded primitive vanishes outside `[a - 1/2, b + 1/2]`. -/
theorem boundedPrimitive_eq_zero (hU : IsOpen U) (hab : a ≤ b)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) T) (hβ : IsSmoothFormOn I U β)
    {x : M} (hx : x ∈ U) (hsupp : ∀ t, t ∉ Ioo a b → T (x, t) = 0)
    (hβd : extDeriv I β x = Manifold.timeIntegral T a b x) {t : ℝ}
    (ht : t ∉ Icc (a - 1 / 2) (b + 1 / 2)) : Manifold.boundedPrimitive T β a b (x, t) = 0 := by
  have hV : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  set η := Manifold.pullback (I.prod 𝓘(ℝ)) I (Prod.fst : M × ℝ → M) β with hη
  have hconst : ∀ (c : ℝ) (S : Set ℝ), IsOpen S → t ∈ S → (∀ s ∈ S, lineStep a b s = c) →
      extDeriv (I.prod 𝓘(ℝ)) (fun p : M × ℝ => lineStep a b p.2 • η p) (x, t) =
        c • extDeriv (I.prod 𝓘(ℝ)) η (x, t) := fun c S hS hp hc =>
    extDeriv_smul_fun_of_eventually (f := fun p : M × ℝ => lineStep a b p.2)
      (eventually_of_mem ((hS.preimage continuous_snd).mem_nhds hp) fun y hy => hc _ hy)
  rw [Manifold.boundedPrimitive, Pi.sub_apply]
  rcases lt_or_ge t (a - 1 / 2) with hlo | hhi
  · rw [hconst 0 (Iio (a - 1 / 2)) isOpen_Iio (show t < a - 1 / 2 from hlo)
      fun s hs => lineStep_of_le hab (le_of_lt hs), zero_smul, sub_zero]
    show (show E [⋀^Fin (q + 1)]→L[ℝ] ℝ from
      Manifold.timeIntegral T a t x).compContinuousLinearMap _ = 0
    rw [timeIntegral_eq_zero (x := x) fun s hs => hsupp s fun h' => by
      rw [uIcc_of_ge (by linarith)] at hs
      exact absurd h'.1 (not_lt.2 hs.2)]
    rfl
  · have hbp : b + 1 / 2 < t := not_le.1 fun hle => ht ⟨hhi, hle⟩
    rw [hconst 1 (Ioi (b + 1 / 2)) isOpen_Ioi (show b + 1 / 2 < t from hbp)
      fun s hs => lineStep_of_ge hab (le_of_lt hs), one_smul, hη,
      hβ.extDeriv_pullback hV (fun _ _ => contMDiffAt_fst) (fun _ hp => hp.1) ⟨hx, mem_univ _⟩]
    refine sub_eq_zero.2 (ContinuousAlternatingMap.ext fun v => ?_)
    rw [pullback_apply, mfderiv_fst (I := I) (I' := 𝓘(ℝ)), hβd]
    show (show E [⋀^Fin (q + 1)]→L[ℝ] ℝ from Manifold.timeIntegral T a t x) _ = _
    rw [linePrimitive_eq_zero.timeIntegral_eq_of_ge h hx hsupp (by linarith)]
    rfl

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
/-- The bounded primitive vanishes on the lines near which the data vanish. -/
theorem boundedPrimitive_eq_zero_of_eventually {x : M}
    (hev : ∀ᶠ y in 𝓝 x, β y = 0 ∧ ∀ t, T (y, t) = 0) (t : ℝ) :
    Manifold.boundedPrimitive T β a b (x, t) = 0 := by
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hev
  have hI : Manifold.linePrimitive T a (x, t) = 0 := by
    show (show E [⋀^Fin (q + 1)]→L[ℝ] ℝ from
      Manifold.timeIntegral T a t x).compContinuousLinearMap _ = 0
    rw [timeIntegral_eq_zero (x := x) fun t _ => (hW x hxW).2 t]
    rfl
  set η := Manifold.pullback (I.prod 𝓘(ℝ)) I (Prod.fst : M × ℝ → M) β with hη
  have hθ0 : ∀ z ∈ W ×ˢ (univ : Set ℝ), lineStep a b z.2 • η z =
      ((0 : ℝ) • η : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin q]→L[ℝ] ℝ) z :=
    fun z hz => by
      ext v
      show lineStep a b z.2 * β z.1 _ = 0 * β z.1 _
      rw [(hW z.1 hz.1).1]
      simp
  rw [Manifold.boundedPrimitive, Pi.sub_apply, hI,
    extDeriv_congr_of_eqOn (hWo.prod isOpen_univ) hθ0 ⟨hxW, mem_univ _⟩, Manifold.extDeriv_smul,
    Pi.smul_apply, zero_smul, sub_zero]

/-- The integral over the support of a closed form is closed. -/
theorem extDeriv_timeIntegral_eq_zero {k : ℕ}
    {T : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hU : IsOpen U)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) T)
    (hd : ∀ p ∈ U ×ˢ (univ : Set ℝ), extDeriv (I.prod 𝓘(ℝ)) T p = 0) {x : M} (hx : x ∈ U)
    (ha : T (x, a) = 0) (hb : T (x, b) = 0) :
    extDeriv I (Manifold.timeIntegral T a b) x = 0 := by
  rw [extDeriv_timeIntegral hU h hd hx]
  ext v
  rw [ContinuousAlternatingMap.sub_apply, pullback_apply, pullback_apply, ha, hb]
  exact sub_self _

section Naturality

variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {f : N → M} {V : Set N}

omit [FiniteDimensional ℝ E] in
/-- The line primitive commutes with the pull-back along a map of the base. -/
theorem pullback_linePrimitive {k : ℕ}
    {T : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) T) (hV : IsOpen V)
    (hf : ∀ y ∈ V, ContMDiffAt I' I ∞ f y) (hVU : MapsTo f V U) {p : N × ℝ} (hp : p.1 ∈ V) :
    Manifold.pullback (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (fun p : N × ℝ => (f p.1, p.2))
        (Manifold.linePrimitive T a) p =
      Manifold.linePrimitive (Manifold.pullback (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
        (fun p : N × ℝ => (f p.1, p.2)) T) a p := by
  obtain ⟨y, t⟩ := p
  have hd : mfderiv (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (fun p : N × ℝ => (f p.1, p.2)) (y, t) =
      (show E' × ℝ →L[ℝ] E × ℝ from ((show E' →L[ℝ] E from mfderiv I' I f y).comp
        (ContinuousLinearMap.fst ℝ E' ℝ)).prod (ContinuousLinearMap.snd ℝ E' ℝ)) := by
    refine HasMFDerivAt.mfderiv ?_
    exact (((hf y hp).mdifferentiableAt (by simp)).hasMFDerivAt.comp (y, t)
      (hasMFDerivAt_fst (y, t))).prodMk (hasMFDerivAt_snd (y, t))
  ext v
  revert v
  show ∀ v : Fin k → E' × ℝ, _
  intro v
  show Manifold.linePrimitive T a (f y, t) (fun i => mfderiv (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
    (fun p : N × ℝ => (f p.1, p.2)) (y, t) (v i)) = _
  rw [hd]
  exact congrArg (fun w => w fun i => (v i).1)
    (pullback_timeIntegral (a := a) (b := t) (I' := I') hV h hf hVU hp)

omit [FiniteDimensional ℝ E] in
/-- The bounded primitive commutes with the pull-back along a map of the base. -/
theorem pullback_boundedPrimitive (hU : IsOpen U)
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) T) (hβ : IsSmoothFormOn I U β)
    (hV : IsOpen V) (hf : ∀ y ∈ V, ContMDiffAt I' I ∞ f y) (hVU : MapsTo f V U) {p : N × ℝ}
    (hp : p.1 ∈ V) :
    Manifold.pullback (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (fun p : N × ℝ => (f p.1, p.2))
        (Manifold.boundedPrimitive T β a b) p =
      Manifold.boundedPrimitive (Manifold.pullback (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
        (fun p : N × ℝ => (f p.1, p.2)) T) (Manifold.pullback I' I f β) a b p := by
  set F : N × ℝ → M × ℝ := fun p => (f p.1, p.2)
  have hVo : IsOpen (V ×ˢ (univ : Set ℝ)) := hV.prod isOpen_univ
  have hF : ∀ p ∈ V ×ˢ (univ : Set ℝ), ContMDiffAt (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ F p :=
    fun p hp => ((hf p.1 hp.1).comp p contMDiffAt_fst).prodMk contMDiffAt_snd
  have hθ := hβ.lineStep_smul_fst hU a b
  have hpV : p ∈ V ×ˢ (univ : Set ℝ) := ⟨hp, mem_univ _⟩
  have hmaps : MapsTo F (V ×ˢ (univ : Set ℝ)) (U ×ˢ (univ : Set ℝ)) :=
    fun p hp => ⟨hVU hp.1, mem_univ _⟩
  have hθ' : ∀ z ∈ V ×ˢ (univ : Set ℝ), Manifold.pullback (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) F
      (fun p : M × ℝ => lineStep a b p.2 •
        Manifold.pullback (I.prod 𝓘(ℝ)) I (Prod.fst : M × ℝ → M) β p) z =
      (fun z : N × ℝ => lineStep a b z.2 • Manifold.pullback (I'.prod 𝓘(ℝ)) I'
        (Prod.fst : N × ℝ → N) (Manifold.pullback I' I f β) z) z := by
    intro z hz
    have hfz : MDifferentiableAt I' I f z.1 := (hf z.1 hz.1).mdifferentiableAt (by simp)
    have h1 : mfderiv (I'.prod 𝓘(ℝ)) I (Prod.fst ∘ F) z =
        (mfderiv (I.prod 𝓘(ℝ)) I (Prod.fst : M × ℝ → M) (F z)).comp
          (mfderiv (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) F z) :=
      mfderiv_comp z (mdifferentiableAt_fst) ((hF z hz).mdifferentiableAt (by simp))
    have h2 : mfderiv (I'.prod 𝓘(ℝ)) I (f ∘ (Prod.fst : N × ℝ → N)) z =
        (mfderiv I' I f z.1).comp (mfderiv (I'.prod 𝓘(ℝ)) I' (Prod.fst : N × ℝ → N) z) :=
      mfderiv_comp z hfz mdifferentiableAt_fst
    ext v
    show lineStep a b z.2 * β (f z.1) (fun i => (mfderiv (I.prod 𝓘(ℝ)) I
        (Prod.fst : M × ℝ → M) (F z)).comp (mfderiv (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) F z) (v i)) =
      lineStep a b z.2 * β (f z.1) (fun i => (mfderiv I' I f z.1).comp
        (mfderiv (I'.prod 𝓘(ℝ)) I' (Prod.fst : N × ℝ → N) z) (v i))
    rw [← h1, ← h2]
    rfl
  rw [Manifold.boundedPrimitive, Manifold.boundedPrimitive, Pi.sub_apply,
    ← pullback_linePrimitive h hV hf hVU hp, ← extDeriv_congr_of_eqOn hVo hθ' hpV,
    hθ.extDeriv_pullback hVo hF hmaps hpV]
  ext v
  rw [ContinuousAlternatingMap.sub_apply, pullback_apply, pullback_apply, pullback_apply,
    Pi.sub_apply, ContinuousAlternatingMap.sub_apply]

end Naturality

end Boundaryless

end Manifold
