/-
Unknowns that complete the operator along a trajectory.
-/
import Canon.Lemmas.MonopoleFloer.Signs.Borders
import Canon.Lemmas.MonopoleFloer.Signs.RadialPart

/-!
# Unknowns that complete the operator along a trajectory

The borders that orient a trajectory have no further unknowns where the linearised flow equation is
onto.  From a stable to an unstable class it is not, in the boundary obstructed case, and there the
outward normal completes its image.  In both cases all borders of the same kind, at the trajectory
and at its translates, are connected by borders.

## Main definition

* `MonopoleFloer.HasUnknowns`: unknowns of a kind exist and are connected.

## Main results

* `MonopoleFloer.hasUnknowns_zero`: no unknowns.
* `MonopoleFloer.hasUnknowns_obstructing`: the outward normal.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.MonopoleKnot
open SingularInstanton (Border)

noncomputable section

namespace MonopoleFloer

/-- Obstructing vectors along a path and a translate form a convex set. -/
theorem IsObstructingVector.combine {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {γ : ℝ → BlownUp Y} {τ : ℝ}
    {ψ ψ' : ExtendedPath Y} (h : IsObstructingVector γ ψ)
    (h' : IsObstructingVector (fun t => γ (t + τ)) ψ') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsObstructingVector γ ((1 - s) • ψ + s • shift τ ψ') := by
  obtain ⟨χ, h1, h2, h3, h4, rfl⟩ := h
  obtain ⟨χ', h1', h2', h3', h4', rfl⟩ := h'
  have hs' := sub_nonneg.2 hs.2
  refine ⟨fun t => (1 - s) * χ t + s * χ' (t - τ), (contDiff_const.mul h1).add
    (contDiff_const.mul (h1'.comp (contDiff_id.sub contDiff_const))),
    (h2.mul_left (f := fun _ => 1 - s)).add
      ((h2'.comp_homeomorph (Homeomorph.subRight τ)).mul_left (f := fun _ => s)),
    fun t => add_nonneg (mul_nonneg hs' (h3 t)) (mul_nonneg hs.1 (h3' _)), fun h0 => ?_, ?_⟩
  · have h5 (t : ℝ) := (add_eq_zero_iff_of_nonneg (mul_nonneg hs' (h3 t))
      (mul_nonneg hs.1 (h3' (t - τ)))).1 (congrFun h0 t)
    rcases eq_or_ne s 1 with rfl | hs1
    · exact h4' (funext fun t => by simpa using (h5 (t + τ)).2)
    · exact h4 (funext fun t => (mul_eq_zero.1 (h5 t).1).resolve_left (sub_ne_zero.2 hs1.symm))
  · refine funext fun t => Prod.ext (by simp [shift]) (Prod.ext (by simp [shift])
      (funext fun y => ?_))
    simp only [shift, Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd, sub_add_cancel]
    module

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- The condition `C` on borders is met along `γ` by unknowns that complete the image of the
operator, and all unknowns of this kind for the translates of `γ` by times in `S` are connected to
them by such ones. -/
def HasUnknowns (C : (ℝ → BlownUp Y) → Border (ExtendedPath Y) (ExtendedPath Y) → Prop) (S : Set ℝ)
    (γ : ℝ → BlownUp Y) : Prop :=
  ∃ (m : ℕ) (ψ : Fin m → ExtendedPath Y), (∀ j, ψ j ∈ weightedPaths Y) ∧
    (∀ f ∈ weightedPaths Y, (∃ R : ℝ, ∀ t, R ≤ |t| → f t = 0) →
      ∃ w ∈ weightedPaths Y, ∃ p : Fin m → ℝ,
        pathOperator he u q γ (fun _ => 0) w + ∑ j, p j • ψ j = f) ∧
    (∀ w ∈ weightedPaths Y, ∀ p : Fin m → ℝ,
      pathOperator he u q γ (fun _ => 0) w + ∑ j, p j • ψ j = 0 → p = 0) ∧
    (∀ n Q, C γ ⟨m, n, ψ, Q, 0⟩) ∧ ∀ τ ∈ S, ∀ β, C (fun t => γ (t + τ)) β → ∃ hm : β.m = m,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ weightedPaths Y, ∀ p : Fin m → ℝ,
        pathOperator he u q γ (fun _ => 0) w + ∑ j, p j • ((1 - s) • ψ j +
          s • shift τ (β.ψ (Fin.cast hm.symm j))) = 0 → p = 0

variable {he u q} [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ) {S : Set ℝ}

include hu hu0 hq hN hγ

/-- No unknowns are needed where the linearised equation is onto. -/
theorem hasUnknowns_zero (h : IsRegularWithin he u q univ γ) :
    HasUnknowns he u q (fun _ β => β.m = 0) S γ := by
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
  refine ⟨0, Fin.elim0, fun j => j.elim0, fun f hf hR => ?_, fun _ _ p _ => Subsingleton.elim p 0,
    fun _ _ => rfl, fun τ _ β hβ => ⟨hβ, fun _ _ _ _ p _ => Subsingleton.elim p 0⟩⟩
  obtain ⟨w, hw, hwf⟩ := h.exists_pathOperator_eq hu hu0 hq hγ (hN _ hc.1) (hN _ hc'.1) h₀ h₁ hf hR
  exact ⟨w, hw, 0, by simpa using hwf⟩

/-- **In the boundary obstructed case** the outward normal completes the borders. -/
theorem hasUnknowns_obstructing (hr : ∀ t, (γ t).radius = 0) (ha : a ∈ stableClasses he u q)
    (hb : b ∈ unstableClasses he u q) (h : IsRegularWithin he u q boundaryVariations γ) :
    HasUnknowns he u q IsCompleted S γ := by
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ (t : ℝ) (ht : 2 ≤ |t|) : χ t = 0 := χ.zero_of_le_dist (by simpa using ht)
  have hχ1 : ⇑χ ≠ 0 := fun h => one_ne_zero
    ((χ.one_of_mem_closedBall (Metric.mem_closedBall_self one_pos.le)).symm.trans (congrFun h 0))
  set ψ : ExtendedPath Y := fun t => (0, (0, fun y => -χ t • (γ t).spinor y))
  have hψ : IsObstructingVector γ ψ :=
    ⟨χ, χ.contDiff, χ.hasCompactSupport, fun t => χ.nonneg, hχ1, rfl⟩
  have key {ψ : ExtendedPath Y} (hψ : IsObstructingVector γ ψ) {w : ExtendedPath Y}
      (hw : w ∈ weightedPaths Y) {p : Fin 1 → ℝ}
      (h : pathOperator he u q γ (fun _ => 0) w + ∑ j, p j • ψ = 0) : p = 0 := by
    rw [Fin.sum_univ_one] at h
    exact funext (Fin.forall_fin_one.2
      (eq_zero_of_pathOperator_add_obstructing hu hu0 hq hγ hr ha hb hψ hw h))
  refine ⟨1, fun _ => ψ, fun _ => ?_, fun f hf ⟨R, hR⟩ => ?_, fun w hw p hp => key hψ hw hp,
    fun n Q => ⟨rfl, fun _ => hψ⟩, fun τ _ β ⟨hm, hβ⟩ => ⟨hm, fun s hs w hw p hp => ?_⟩⟩
  · refine mem_slowPaths_of_eq_zero (R := 2) contMDiff_const ⟨contMDiff_const,
      (χ.contDiff.neg.contMDiff.comp contMDiff_fst).smul hγ.1.1.2⟩ (fun t ht => ?_) 0
    simp only [ψ, hχ t ht, neg_zero, zero_smul]
    rfl
  · obtain ⟨v, hv, p, hvp⟩ := exists_linearisedFlow_add_obstructing hu hu0 hq hγ hr h
      χ.contDiff χ.hasCompactSupport (fun t => χ.nonneg) hχ1
        (isTangentAlong_of_isSmoothFamily he hγ.1 hγ.2.1 hf.2.1) ⟨R, fun t ht => by
          rw [hR t ht]
          exact Prod.ext rfl (Prod.ext (by simp [toTangent]) (funext fun y => by simp [toTangent]))⟩
    obtain ⟨w, hw, hwf⟩ := exists_pathOperator_eq_of_linearisedFlow hu hu0 hq hγ (hN _ hc.1)
      (hN _ hc'.1) h₀ h₁ hf (R := max R 2) (fun t ht => hR t ((le_max_left _ _).trans ht))
        (χ := fun t => p * χ t) (fun t ht => by rw [hχ t ((le_max_right _ _).trans ht), mul_zero])
          hv (hvp.trans (funext fun t => by simp))
    refine ⟨w, hw, fun _ => p, hwf ▸ funext fun t => ?_⟩
    rw [Fin.sum_univ_one]
    refine Prod.ext (by simp [ψ]) (Prod.ext (by simp [ψ]) (funext fun y => ?_))
    simp only [ψ, Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd]
    module
  · refine key (hψ.combine (hβ (Fin.cast hm.symm 0)) hs) hw (p := p) ?_
    rw [Fin.sum_univ_one] at hp ⊢
    exact hp

end MonopoleFloer
