/-
Variations along a trajectory which solve the linearised equation to all orders at time zero.
-/
import Canon.Lemmas.Manifold.TaylorFamily
import Canon.Lemmas.MonopoleFloer.BlownUp.DecayingVariations
import Canon.Lemmas.MonopoleFloer.BlownUp.TangentFlow
import Canon.Lemmas.MonopoleFloer.BlownUp.TestPaths

/-!
# Formal solutions of the linearised equation

Along a trajectory on the blow-up each tangent vector at time zero is the value of a smooth path of
variations which solves the linearised flow equation at time zero to all orders.  So the values of
the equation at positive times, continued by zero, form a smooth path again.

## Main results

* `MonopoleFloer.exists_tangentPath_taylor`: paths of variations with given Taylor coefficients.
* `MonopoleFloer.exists_formalSolution`: the formal solutions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Finset FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- **Borel's lemma for paths of variations**, also inside the boundary. -/
theorem exists_tangentPath_taylor [T2Space Y] [SigmaCompactSpace Y] {w : ℕ → ℝ → Tangent Y}
    (hw : ∀ k, IsSmoothTangentPath (w k)) {T : Set (ℝ → Tangent Y)}
    (hT : T = univ ∨ T = boundaryVariations) (hwT : ∀ k, w k ∈ T) :
    ∃ h ∈ T, IsSmoothTangentPath h ∧ ∀ n : ℕ, ∃ S ∈ T, IsSmoothTangentPath S ∧
      ∀ t, h t = ∑ k ∈ Finset.range n, t ^ k • w k t + t ^ n • S t := by
  have hd : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) ∞
      fun p : ℝ × Y => (p.1, p) := contMDiff_fst.prodMk contMDiff_id
  obtain ⟨A, hA, hA'⟩ := exists_family_taylor (c := fun k (p : ℝ × Y) => (w k p.1).1 p.2)
    fun k => (hw k).1.1
  obtain ⟨B, hB, hB'⟩ := exists_family_taylor (c := fun k (p : ℝ × Y) => (w k p.1).2.2 p.2)
    fun k => (hw k).1.2
  obtain ⟨r, hr, hrT, hr'⟩ : ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (T = boundaryVariations → r = 0) ∧
      ∀ n : ℕ, ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (T = boundaryVariations → s = 0) ∧
        ∀ t, r t = ∑ k ∈ Finset.range n, t ^ k * (w k t).2.1 + t ^ n * s t := by
    by_cases h : T = boundaryVariations
    · refine ⟨0, contDiff_const, fun _ => rfl, fun n => ⟨0, contDiff_const, fun _ => rfl,
        fun t => ?_⟩⟩
      have h1 (k : ℕ) : (w k t).2.1 = 0 := (h ▸ hwT k : w k ∈ boundaryVariations) t
      simp [h1]
    · obtain ⟨R, hR, hR'⟩ := exists_family_taylor (c := fun k (t : ℝ) => (w k t).2.1)
        fun k => (hw k).2.contMDiff
      have h1 : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ fun t : ℝ => (t, t) :=
        contMDiff_id.prodMk contMDiff_id
      refine ⟨fun t => R (t, t), (hR.comp h1).contDiff, fun h2 => absurd h2 h, fun n => ?_⟩
      obtain ⟨G, hG, hG'⟩ := hR' n
      exact ⟨fun t => G (t, t), (hG.comp h1).contDiff, fun h2 => absurd h2 h, fun t => hG' t t⟩
  have hmem {a : ℝ → Y → Fin 3 → ℝ} {b : ℝ → Y → ℍ[ℝ]} {r : ℝ → ℝ}
      (h : T = boundaryVariations → r = 0) : (fun t => (a t, r t, b t)) ∈ T := by
    rcases hT with rfl | rfl
    · trivial
    · exact fun t => congrFun (h rfl) t
  refine ⟨fun t => (fun y => A (t, t, y), r t, fun y => B (t, t, y)), hmem hrT,
    ⟨⟨hA.comp hd, hB.comp hd⟩, hr⟩, fun n => ?_⟩
  obtain ⟨A₁, hA₁, hA₁'⟩ := hA' n
  obtain ⟨B₁, hB₁, hB₁'⟩ := hB' n
  obtain ⟨s, hs, hsT, hs'⟩ := hr' n
  refine ⟨fun t => (fun y => A₁ (t, t, y), s t, fun y => B₁ (t, t, y)), hmem hsT,
    ⟨⟨hA₁.comp hd, hB₁.comp hd⟩, hs⟩, fun t => Prod.ext (funext fun y => ?_)
      (Prod.ext ?_ (funext fun y => ?_))⟩
  · simpa [Prod.fst_sum] using hA₁' t (t, y)
  · simpa [Prod.fst_sum, Prod.snd_sum] using hs' t
  · simpa [Prod.snd_sum] using hB₁' t (t, y)

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

variable (e) in
/-- The part of a variation which keeps the norm of the spinor. -/
def tangentPart (c : BlownUp Y) (v : Tangent Y) : Tangent Y :=
  (v.1, v.2.1, fun y => v.2.2 y - (∫ x, ⟪c.spinor x, v.2.2 x⟫ ∂frameVolume e) • c.spinor y)

section Part

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

omit [CompactSpace Y] in
/-- The tangent part of a tangent vector. -/
theorem tangentPart_of_isTangent {c : BlownUp Y} {v : Tangent Y} (hv : IsTangent e c v) :
    tangentPart e c v = v := by
  simp [tangentPart, hv.2]

include he

private theorem tangentPart_add_smul {c : BlownUp Y} (hc : IsConfiguration e c) {v w : Tangent Y}
    (hv : IsTangent e c v) (hw : IsSmoothField (w.1, w.2.2)) (r : ℝ) :
    tangentPart e c (v + r • w) = v + r • tangentPart e c w := by
  have hφ := hc.1.2.continuous
  have h : ∫ x, ⟪c.spinor x, (v + r • w).2.2 x⟫ ∂frameVolume e =
      r * ∫ x, ⟪c.spinor x, w.2.2 x⟫ ∂frameVolume e := by
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, inner_add_right,
      real_inner_smul_right]
    rw [integral_add (integrable_frameVolume he (hφ.inner hv.1.2.continuous))
      ((integrable_frameVolume he (hφ.inner hw.2.continuous)).const_mul r), hv.2, zero_add,
      integral_const_mul]
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  rw [tangentPart, h]
  simp only [tangentPart, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
  module

/-- The tangent parts of a path of variations along a path of points. -/
theorem isTangentAlong_tangentPart {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration e (γ t))
    {v : ℝ → Tangent Y} (hv : IsSmoothTangentPath v) :
    IsTangentAlong e γ fun t => tangentPart e (γ t) (v t) := by
  have h1 : ContDiff ℝ ∞ fun t => ∫ y, ⟪(γ t).spinor y, (v t).2.2 y⟫ ∂frameVolume e := by
    have h2 := contDiff_fieldInner he (z := fun t => ((0, (γ t).spinor) : Field Y))
      (w := fun t => (0, (v t).2.2)) ⟨contMDiff_const, hγ.1.2⟩ ⟨contMDiff_const, hv.1.2⟩
    simpa [fieldInner] using h2
  have h2 : IsSmoothTangentPath fun t => tangentPart e (γ t) (v t) :=
    ⟨⟨hv.1.1, hv.1.2.sub ((h1.contMDiff.comp contMDiff_fst).smul hγ.1.2)⟩, hv.2⟩
  refine ⟨h2, fun t => ⟨isSmoothField_slice h2.1 t, ?_⟩⟩
  have i1 : Integrable (fun y => ‖(γ t).spinor y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he ((hc t).1.2.continuous.norm.pow 2)
  have i2 : Integrable (fun y => ⟪(γ t).spinor y, (v t).2.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he
      ((hc t).1.2.continuous.inner (isSmoothField_slice hv.1 t).2.continuous)
  simp only [tangentPart, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [integral_sub i2 (i1.const_mul _), integral_const_mul, (hc t).2.2, mul_one, sub_self]

/-- Sums of paths of variations along a path of points. -/
theorem IsTangentAlong.add {γ : ℝ → BlownUp Y} (hc : ∀ t, IsConfiguration e (γ t))
    {v w : ℝ → Tangent Y} (hv : IsTangentAlong e γ v) (hw : IsTangentAlong e γ w) :
    IsTangentAlong e γ fun t => v t + w t := by
  refine ⟨⟨isSmoothFamily_add hv.1.1 hw.1.1, hv.1.2.add hw.1.2⟩, fun t => ?_⟩
  have hφ := (hc t).1.2.continuous
  refine ⟨⟨(hv.2 t).1.1.add (hw.2 t).1.1, (hv.2 t).1.2.add (hw.2 t).1.2⟩, ?_⟩
  simp only [Prod.snd_add, Pi.add_apply, inner_add_right]
  rw [integral_add (integrable_frameVolume he (hφ.inner (hv.2 t).1.2.continuous))
    (integrable_frameVolume he (hφ.inner (hw.2 t).1.2.continuous)), (hv.2 t).2, (hw.2 t).2,
    add_zero]

end Part

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ))
  (hc : ∀ t, IsConfiguration e (γ t))
  (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t))

include hu hu0 hq hγ hc hf

/-- **Formal solutions**: each tangent vector at time zero is the value of a path of variations for
which the linearised equation holds to all orders at time zero, also inside the boundary. -/
theorem exists_formalSolution {T : Set (ℝ → Tangent Y)}
    (hT : T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations) {w : Tangent Y}
    (hw : IsTangent e (γ 0) w) (hwT : (fun _ => w) ∈ T) :
    ∃ h ∈ T, IsTangentAlong e γ h ∧ h 0 = w ∧ ∀ n : ℕ, ∃ S ∈ T, IsTangentAlong e γ S ∧
      ∀ t, linearisedFlow he u q γ h t = t ^ n • S t := by
  have hTa {v w : ℝ → Tangent Y} (hv : v ∈ T) (hw : w ∈ T) : (fun t => v t + w t) ∈ T := by
    rcases hT with rfl | ⟨-, rfl⟩
    · trivial
    · exact fun t => (congrArg₂ (· + ·) (hv t) (hw t)).trans (add_zero 0)
  have hTs (χ : ℝ → ℝ) {v : ℝ → Tangent Y} (hv : v ∈ T) : (fun t => χ t • v t) ∈ T := by
    rcases hT with rfl | ⟨-, rfl⟩
    · trivial
    · exact fun t => (congrArg (χ t * ·) (hv t)).trans (mul_zero _)
  have hTL {v : ℝ → Tangent Y} (hv : v ∈ T) : linearisedFlow he u q γ v ∈ T := by
    rcases hT with rfl | ⟨hr, rfl⟩
    · trivial
    · intro t
      have hv' : ∀ t, (v t).2.1 = 0 := hv
      simp [linearisedFlow, tangentTimeDeriv, hessian, blownGradient, BlownUp.move, hr, hv']
  have hTp {v : ℝ → Tangent Y} (hv : v ∈ T) : (fun t => tangentPart e (γ t) (v t)) ∈ T := by
    rcases hT with rfl | ⟨-, rfl⟩
    · trivial
    · exact hv
  have hL {v : ℝ → Tangent Y} (hv : IsTangentAlong e γ v) :=
    IsTangentAlong.linearisedFlow hu hu0 hq hγ hc hf hv
  -- the coefficients
  obtain ⟨c, hc0, hcs⟩ : ∃ c : ℕ → ℝ → Tangent Y, (c 0 = fun t => tangentPart e (γ t) w) ∧
      ∀ k : ℕ, c (k + 1) = fun t => (-((k : ℝ) + 1)⁻¹) • linearisedFlow he u q γ (c k) t :=
    ⟨fun k => Nat.rec (fun t => tangentPart e (γ t) w)
      (fun k c t => (-((k : ℝ) + 1)⁻¹) • linearisedFlow he u q γ c t) k, rfl, fun _ => rfl⟩
  have hcT (k : ℕ) : c k ∈ T ∧ IsTangentAlong e γ (c k) := by
    induction k with
    | zero =>
      rw [hc0]
      exact ⟨hTp hwT, isTangentAlong_tangentPart he hγ hc
        ⟨⟨hw.1.1.comp contMDiff_snd, hw.1.2.comp contMDiff_snd⟩, contDiff_const⟩⟩
    | succ k ih =>
      rw [hcs]
      exact ⟨hTs (fun _ => -((k : ℝ) + 1)⁻¹) (hTL ih.1), (hL ih.2).smul contDiff_const⟩
  have hcL (k : ℕ) (t : ℝ) : linearisedFlow he u q γ (c k) t = -((k : ℝ) + 1) • c (k + 1) t := by
    rw [hcs, smul_smul, neg_mul_neg, mul_inv_cancel₀ (by positivity), one_smul]
  have hpow (k : ℕ) : ContDiff ℝ ∞ fun t : ℝ => t ^ k := contDiff_id.pow k
  have hsum (n : ℕ) : IsTangentAlong e γ (fun t => ∑ k ∈ range (n + 1), t ^ k • c k t) ∧
      ∀ t, linearisedFlow he u q γ (fun t => ∑ k ∈ range (n + 1), t ^ k • c k t) t =
        -(((n : ℝ) + 1) * t ^ n) • c (n + 1) t := by
    induction n with
    | zero => simpa using And.intro (hcT 0).2 fun t => by simpa using hcL 0 t
    | succ n ih =>
      have h1 := (hcT (n + 1)).2.smul (hpow (n + 1))
      have h2 : (fun t => ∑ k ∈ range (n + 1 + 1), t ^ k • c k t) =
          fun t => ∑ k ∈ range (n + 1), t ^ k • c k t + t ^ (n + 1) • c (n + 1) t :=
        funext fun t => Finset.sum_range_succ _ _
      rw [h2]
      refine ⟨IsTangentAlong.add he hc ih.1 h1, fun t => ?_⟩
      rw [linearisedFlow_add hu hu0 hq (fun t => (hc t).1) ih.1.1 h1.1, Pi.add_apply, ih.2,
        linearisedFlow_smul γ (hpow (n + 1)) (hcT (n + 1)).2.1, hcL, deriv_pow_field]
      push_cast
      module
  obtain ⟨h, hhT, hh, hhS⟩ := exists_tangentPath_taylor (fun k => (hcT k).2.1)
    (hT.imp_right And.right) fun k => (hcT k).1
  refine ⟨fun t => tangentPart e (γ t) (h t), hTp hhT, isTangentAlong_tangentPart he hγ hc hh, ?_,
    fun n => ?_⟩
  · obtain ⟨S, -, -, hS⟩ := hhS 1
    have h1 : h 0 = w := by simpa [hc0, tangentPart_of_isTangent hw] using hS 0
    simp only [h1, tangentPart_of_isTangent hw]
  · obtain ⟨S, hST, hS, hhS⟩ := hhS (n + 1)
    have hS' := isTangentAlong_tangentPart he hγ hc hS
    set S' := fun t => tangentPart e (γ t) (S t)
    have h1 : (fun t => tangentPart e (γ t) (h t)) =
        fun t => ∑ k ∈ range (n + 1), t ^ k • c k t + t ^ (n + 1) • S' t := funext fun t => by
      rw [hhS, tangentPart_add_smul he (hc t) ((hsum n).1.2 t) (isSmoothField_slice hS.1 t)]
    have h2 := hS'.smul (hpow (n + 1))
    refine ⟨fun t => (-((n : ℝ) + 1)) • c (n + 1) t +
      (((n : ℝ) + 1) • S' t + t • linearisedFlow he u q γ S' t), ?_, ?_, fun t => ?_⟩
    · exact hTa (hTs (fun _ => -((n : ℝ) + 1)) (hcT _).1)
        (hTa (hTs (fun _ => (n : ℝ) + 1) (hTp hST)) (hTs (fun t => t) (hTL (hTp hST))))
    · exact IsTangentAlong.add he hc ((hcT _).2.smul contDiff_const)
        (IsTangentAlong.add he hc (hS'.smul contDiff_const) ((hL hS').smul contDiff_id))
    · rw [h1, linearisedFlow_add hu hu0 hq (fun t => (hc t).1) (hsum n).1.1 h2.1, Pi.add_apply,
        (hsum n).2, linearisedFlow_smul γ (hpow (n + 1)) hS'.1, deriv_pow_field]
      push_cast
      module

end MonopoleFloer
