/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.MullerBasisProof.Class.Heights
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Reorder
import Canon.Lemmas.Skein.StackAbove
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.QuantumTrace.Unique.ArcPeel

/-!
# Vertical bands over disjoint curves and arcs with the states `+`

Let a system of disjoint closed curves and arcs carry vertical bands with all states `+`.  The
closed curves split off as a factor below the arcs, so two height functions give classes which
differ by a unit, a power of `r`, and the product of such a system with one more disjoint arc,
on either side, is the class of the larger system for some heights.

## Main statements

* `Skein.IsLoopArcSystem.mk_eq_mul`: the closed curves split off.
* `Skein.IsLoopArcSystem.exists_mk_eq_smul`: the heights change the class by a unit.
* `Skein.IsLoopArcSystem.exists_mk_mul_mk_eq`: the products with one more arc.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*)
  [CommRing R] (r : Rˣ) {n m : ℕ} {δ : Fin n → ℝ → S} {α : Fin m → ℝ → S}

omit [T2Space S] in
/-- The product of two tangles of which the first lies above the second is their union. -/
theorem StatedSkein.mk_mul_mk_eq_of_union
    {T₁ T₂ U : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ}
    (habove : ∀ p ∈ T₁.1.1, ∀ q ∈ T₂.1.1, p.1 = q.1 → q.2 < p.2)
    (hends : ∀ p ∈ T₁.1.1, ∀ q ∈ T₂.1.1,
      p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) q.1 → q.2 < p.2)
    (hU : U.1 = (T₁.1.1 ∪ T₂.1.1, fun l => T₁.1.2 l ∪ T₂.1.2 l)) :
    StatedSkein.mk o R r T₁ * StatedSkein.mk o R r T₂ = StatedSkein.mk o R r U := by
  rw [StatedSkein.mk_mul_mk]
  exact StatedSkein.mk_eq_of_isotopic (StatedTangle.stack_isotopic_union habove hends hU)

namespace IsLoopArcSystem

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] in
/-- The closed curves of a system form a system. -/
theorem elim0 (hS : IsLoopArcSystem δ α) : IsLoopArcSystem δ (Fin.elim0 : Fin 0 → ℝ → S) :=
  ⟨hS.isCurveSystem, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0⟩

variable {ζ ζ' : Fin n → ℝ → ℝ} {η η' : Fin m → ℝ → ℝ} {ρ ρ' : ℝ}

omit [T2Space S] in
/-- **The closed curves split off** as a factor below the arcs. -/
theorem mk_eq_mul (hS : IsLoopArcSystem δ α) (σ : Fin m → Bool → ℤˣ)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => verticalBand (δ i) (ζ i) ρ)
      fun j => verticalBand (α j) (η j) ρ)
    (ha : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (α j) (η j) ρ)
    (hc : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => verticalBand (δ i) (ζ i) ρ)
      (Fin.elim0 : Fin 0 → ℝ × ℝ → S × ℝ)) :
    StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
      StatedSkein.mk o R r (StatedTangle.ofParam ha σ) *
        StatedSkein.mk o R r (StatedTangle.ofParam hc (Fin.elim0 : Fin 0 → Bool → ℤˣ)) := by
  have ha' : (StatedTangle.ofParam ha σ).1.1 = arcBandSet fun j => verticalBand (α j) (η j) ρ :=
    bandSystemSet_elim0 _
  have hc' : (StatedTangle.ofParam hc (Fin.elim0 : Fin 0 → Bool → ℤˣ)).1.1 =
      bandSet fun i => verticalBand (δ i) (ζ i) ρ := HalfPlaneBand.bandSystemSet_elim0_right _
  refine (StatedSkein.mk_mul_mk_eq_of_union o R r (fun p hp q hq e => ?_)
    (fun p _ q hq _ hqb _ => ?_) (Prod.ext ?_ (funext fun l => ?_))).symm
  · rw [ha'] at hp
    rw [hc'] at hq
    obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨i, s, t, -, rfl⟩ := hq
    exact absurd e (hS.ne_curve j i s x.1 hx.1)
  · rw [hc'] at hq
    obtain ⟨i, s, t, -, rfl⟩ := hq
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hqb
    exact absurd hqb.1 (ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left
      (hS.isCurveSystem.isInteriorPoint i s))
  · rw [ha', hc']
    exact Set.union_comm _ _
  · change bandEnds _ σ l = bandEnds _ σ l ∪ bandEnds _ Fin.elim0 l
    refine (union_eq_self_of_subset_right ?_).symm
    rintro _ ⟨j, -⟩
    exact j.elim0

/-- **The heights change the class of a system with the states `+` by a unit.** -/
theorem exists_mk_eq_smul (hS : IsLoopArcSystem δ α) {pos : Fin m × Bool → ℝ}
    (htr : ∀ p : Fin m × Bool, IsTransverseEnd (α p.1) (endParam p.2))
    (hne : ∀ p q : Fin m × Bool, p ≠ q →
      connectedComponentIn ((𝓡∂ 2).boundary S) (α p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (α q.1 (endParam q.2)) → pos p ≠ pos q)
    (hpos : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (α p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (α q.1 (endParam q.2)) → pos q < pos p →
      ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧
        α p.1 (endParam p.2) = ψ (halfPlanePt 0 (-1)) ∧
        α q.1 (endParam q.2) = ψ (halfPlanePt 0 1))
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hζ : ∀ i, ContDiff ℝ ∞ (ζ i)) (hζp : ∀ i, Periodic (ζ i) 1)
    (hζ' : ∀ i, ContDiff ℝ ∞ (ζ' i)) (hζp' : ∀ i, Periodic (ζ' i) 1)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => verticalBand (δ i) (ζ i) ρ)
      fun j => verticalBand (α j) (η j) ρ)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => verticalBand (δ i) (ζ' i) ρ')
      fun j => verticalBand (α j) (η' j) ρ') :
    ∃ u : Rˣ, StatedSkein.mk o R r (StatedTangle.ofParam h fun _ _ => 1) =
      (u : R) • StatedSkein.mk o R r (StatedTangle.ofParam h' fun _ _ => 1) := by
  have split : ∀ {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ},
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => verticalBand (δ i) (ζ i) ρ)
        (fun j => verticalBand (α j) (η j) ρ) →
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
        (fun j => verticalBand (α j) (η j) ρ) ∧
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => verticalBand (δ i) (ζ i) ρ)
        (Fin.elim0 : Fin 0 → ℝ × ℝ → S × ℝ) := by
    intro ζ η ρ h
    refine ⟨?_, ?_⟩
    · have h0 := h.reindex (e := (Fin.elim0 : Fin 0 → Fin n)) (fun i => i.elim0)
        (e' := id) injective_id
      rwa [show (fun l : Fin 0 => verticalBand (δ l.elim0) (ζ l.elim0) ρ) =
        fun i : Fin 0 => i.elim0 from funext fun i => i.elim0] at h0
    · have h0 := h.reindex (e := id) injective_id
        (e' := (Fin.elim0 : Fin 0 → Fin m)) (fun j => j.elim0)
      rwa [show (fun l : Fin 0 => verticalBand (α l.elim0) (η l.elim0) ρ) =
        (Fin.elim0 : Fin 0 → ℝ × ℝ → S × ℝ) from funext fun j => j.elim0] at h0
  obtain ⟨ha, hc⟩ := split h
  obtain ⟨ha', hc'⟩ := split h'
  refine ⟨r ^ (negativeOrderExponent α pos (fun _ _ => 1) (fun p => η p.1 (endParam p.2)) -
    negativeOrderExponent α pos (fun _ _ => 1) fun p => η' p.1 (endParam p.2)), ?_⟩
  rw [hS.mk_eq_mul o R r _ h ha hc, hS.mk_eq_mul o R r _ h' ha' hc', ← smul_mul_assoc,
    StatedSkein.mk_verticalBand_reorder o R r hS.contMDiffOn hS.mfderivWithin_ne_zero hS.eq_imp
      htr hne hpos hρ hρ' hη hη' ha ha' (fun _ _ => 1)
      fun p q _ _ _ hp => absurd hp (by decide)]
  refine congrArg _ ?_
  have e0 : (fun j : Fin 0 => verticalBand ((Fin.elim0 : Fin 0 → ℝ → S) j)
      ((Fin.elim0 : Fin 0 → ℝ → ℝ) j) ρ) = Fin.elim0 := funext fun j => j.elim0
  have e0' : (fun j : Fin 0 => verticalBand ((Fin.elim0 : Fin 0 → ℝ → S) j)
      ((Fin.elim0 : Fin 0 → ℝ → ℝ) j) ρ') = Fin.elim0 := funext fun j => j.elim0
  have hiso := hS.elim0.isotopicB (η := Fin.elim0) (η' := Fin.elim0) hρ hρ' hζ hζp hζ' hζp'
    (fun j => j.elim0) (fun j => j.elim0) (e0.symm ▸ hc) (e0'.symm ▸ hc') (fun p => p.1.elim0)
    (Fin.elim0 : Fin 0 → Bool → ℤˣ)
  refine StatedSkein.mk_eq_of_isotopic ?_
  convert hiso using 2

omit [T2Space S] in
/-- **The products with one more arc.**  The products, in both orders, of a system with the
states `+` and of a band with the states `+` over a further arc of the enlarged system are
classes of the enlarged system, for some heights. -/
theorem exists_mk_mul_mk_eq {g : ℝ → S}
    (hS : IsLoopArcSystem δ (Fin.snoc α g : Fin (m + 1) → ℝ → S))
    (hρ : 0 < ρ) (hζ : ∀ i, ContDiff ℝ ∞ (ζ i)) (hζp : ∀ i, Periodic (ζ i) 1)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => verticalBand (δ i) (ζ i) ρ)
      fun j => verticalBand (α j) (η j) ρ)
    {η₀ : ℝ → ℝ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hη₀ : ContDiffOn ℝ ∞ η₀ (Icc 0 1))
    (hU : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun _ : Fin 1 => verticalBand g η₀ ρ₀) :
    ∀ top : Bool, ∃ (H : Fin (m + 1) → ℝ → ℝ)
      (hH : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => verticalBand (δ i) (ζ i) ρ)
        fun j => verticalBand ((Fin.snoc α g : Fin (m + 1) → ℝ → S) j) (H j) ρ),
      (∀ j, ContDiffOn ℝ ∞ (H j) (Icc 0 1)) ∧
      (bif top then
        StatedSkein.mk o R r (StatedTangle.ofParam hU fun _ _ => 1) *
          StatedSkein.mk o R r (StatedTangle.ofParam h fun _ _ => 1)
      else StatedSkein.mk o R r (StatedTangle.ofParam h fun _ _ => 1) *
          StatedSkein.mk o R r (StatedTangle.ofParam hU fun _ _ => 1)) =
        StatedSkein.mk o R r (StatedTangle.ofParam hH fun _ _ => 1) := by
  intro top
  have hα : ∀ j : Fin m, (Fin.snoc α g : Fin (m + 1) → ℝ → S) j.castSucc = α j := fun j =>
    Fin.snoc_castSucc ..
  have hg : (Fin.snoc α g : Fin (m + 1) → ℝ → S) (Fin.last m) = g := Fin.snoc_last ..
  -- the shift of the further arc
  set κ : ℝ := ρ / ρ₀ with hκ
  have hκ0 : 0 < κ := div_pos hρ hρ₀
  set M : ℝ := (∑ p : Fin m × Bool, |η p.1 (endParam p.2)|) + κ * (|η₀ 0| + |η₀ 1|) + 3 * ρ
    with hM
  set s : ℝ := bif top then M else -M with hs
  set η₁ : ℝ → ℝ := fun t => κ * η₀ t + s with hη₁
  have hη₁s : ContDiffOn ℝ ∞ η₁ (Icc 0 1) := (contDiffOn_const.mul hη₀).add contDiffOn_const
  -- the arc with the shifted heights
  have hsingle : ∀ p q : Fin 1 × Bool, p ≠ q →
      connectedComponentIn ((𝓡∂ 2).boundary S) (g (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (g (endParam q.2)) →
      2 * ρ < |η₁ (endParam p.2) - η₁ (endParam q.2)| := by
    intro p q hpq e
    have := hU.two_mul_lt_abs_sub_of_verticalBand (γ := fun _ => g) (η := fun _ => η₀) hρ₀ hpq e
    rw [hη₁, show κ * η₀ (endParam p.2) + s - (κ * η₀ (endParam q.2) + s) =
      κ * (η₀ (endParam p.2) - η₀ (endParam q.2)) by ring, abs_mul, abs_of_pos hκ0]
    calc 2 * ρ = κ * (2 * ρ₀) := by rw [hκ]; field_simp
      _ < κ * |η₀ (endParam p.2) - η₀ (endParam q.2)| := mul_lt_mul_of_pos_left this hκ0
  have hU₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun _ : Fin 1 => verticalBand g η₁ ρ := by
    refine isTangleParam_verticalBand_of_ends hρ (γ := fun _ => g) (η := fun _ => η₁)
      (fun _ => hg ▸ hS.contMDiffOn (Fin.last m))
      (fun _ => hg ▸ hS.mfderivWithin_ne_zero (Fin.last m)) (fun _ => hη₁s)
      (fun j j' t ht t' ht' e => ⟨Subsingleton.elim j j', ?_⟩)
      (fun _ => hg ▸ hS.mem_boundary_iff (Fin.last m))
      (fun p => hg ▸ hS.end_mem (Fin.last m, p.2)) hsingle
    exact (hS.eq_imp (Fin.last m) (Fin.last m) t ht t' ht' (by rw [hg]; exact e)).2
  have hUeq : StatedSkein.mk o R r (StatedTangle.ofParam hU fun _ _ => (1 : ℤˣ)) =
      StatedSkein.mk o R r (StatedTangle.ofParam hU₁ fun _ _ => (1 : ℤˣ)) := by
    refine StatedSkein.mk_eq_of_isotopic (isotopicB_ofParam_verticalBand_of_order hρ₀ hρ
      (γ := fun _ => g) (η := fun _ => η₀) (η' := fun _ => η₁)
      (fun _ => hg ▸ hS.contMDiffOn (Fin.last m))
      (fun _ => hg ▸ hS.mfderivWithin_ne_zero (Fin.last m)) (fun _ => hη₀) (fun _ => hη₁s)
      (fun j j' t ht t' ht' e => ⟨Subsingleton.elim j j', ?_⟩) hU hU₁
      (fun p q _ => ?_) _)
    · exact (hS.eq_imp (Fin.last m) (Fin.last m) t ht t' ht' (by rw [hg]; exact e)).2
    · simp only [hη₁, add_lt_add_iff_right]
      exact (mul_lt_mul_iff_right₀ hκ0).symm
  -- the shifted arc lies beyond the ends of the system
  have hfar : ∀ (p : Fin m × Bool) (b : Bool),
      bif top then η p.1 (endParam p.2) + 2 * ρ < η₁ (endParam b)
      else η₁ (endParam b) + 2 * ρ < η p.1 (endParam p.2) := by
    intro p b
    have h1 : |η p.1 (endParam p.2)| ≤ ∑ p : Fin m × Bool, |η p.1 (endParam p.2)| :=
      Finset.single_le_sum (f := fun p : Fin m × Bool => |η p.1 (endParam p.2)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
    have h2 : |κ * η₀ (endParam b)| ≤ κ * (|η₀ 0| + |η₀ 1|) := by
      rw [abs_mul, abs_of_pos hκ0]
      refine mul_le_mul_of_nonneg_left ?_ hκ0.le
      cases b
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 h2
    cases top <;> simp only [hη₁, hs, hM, cond_true, cond_false] <;> linarith
  set H : Fin (m + 1) → ℝ → ℝ := Fin.snoc η η₁ with hH
  have hHc : ∀ j, ContDiffOn ℝ ∞ (H j) (Icc 0 1) :=
    Fin.lastCases (by simp only [hH, Fin.snoc_last]; exact hη₁s)
      fun j => by simp only [hH, Fin.snoc_castSucc]; exact hη j
  have harcs : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (α j) (η j) ρ := by
    have h0 := h.reindex (e := (Fin.elim0 : Fin 0 → Fin n)) (fun i => i.elim0)
      (e' := id) injective_id
    rwa [show (fun l : Fin 0 => verticalBand (δ l.elim0) (ζ l.elim0) ρ) =
      fun i : Fin 0 => i.elim0 from funext fun i => i.elim0] at h0
  have hhH : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => verticalBand (δ i) (ζ i) ρ)
      fun j => verticalBand ((Fin.snoc α g : Fin (m + 1) → ℝ → S) j) (H j) ρ := by
    refine hS.isTangleParam hρ hζ hζp hHc ?_
    rintro ⟨j, b⟩ ⟨j', b'⟩ hne
    cases j using Fin.lastCases with
    | last =>
      cases j' using Fin.lastCases with
      | last =>
        simp only [hH, Fin.snoc_last]
        exact hsingle (0, b) (0, b') (by simpa using hne)
      | cast j' =>
        intro _
        simp only [hH, Fin.snoc_last, Fin.snoc_castSucc]
        have := hfar (j', b') b
        cases top
        · rw [cond_false] at this
          rw [abs_sub_comm]
          exact lt_of_lt_of_le (by linarith) (le_abs_self _)
        · rw [cond_true] at this
          exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    | cast j =>
      cases j' using Fin.lastCases with
      | last =>
        intro _
        simp only [hH, Fin.snoc_last, Fin.snoc_castSucc]
        have := hfar (j, b) b'
        cases top
        · rw [cond_false] at this
          exact lt_of_lt_of_le (by linarith) (le_abs_self _)
        · rw [cond_true] at this
          rw [abs_sub_comm]
          exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      | cast j' =>
        simp only [hH, hα, Fin.snoc_castSucc]
        exact harcs.two_mul_lt_abs_sub_of_verticalBand hρ (p := (j, b)) (q := (j', b'))
          (by simpa using hne)
  refine ⟨H, hhH, hHc, ?_⟩
  rw [hUeq]
  have hD : (StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)).1.1 =
      bandSystemSet (fun i => verticalBand (δ i) (ζ i) ρ) fun j => verticalBand (α j) (η j) ρ :=
    rfl
  have hU' : (StatedTangle.ofParam hU₁ fun _ _ => (1 : ℤˣ)).1.1 =
      arcBandSet fun _ : Fin 1 => verticalBand g η₁ ρ := bandSystemSet_elim0 _
  have eA : (fun j : Fin m => verticalBand ((Fin.snoc α g : Fin (m + 1) → ℝ → S) j.castSucc)
      (H j.castSucc) ρ) = fun j => verticalBand (α j) (η j) ρ := by
    funext j
    simp only [hH, hα, Fin.snoc_castSucc]
  have eL : verticalBand ((Fin.snoc α g : Fin (m + 1) → ℝ → S) (Fin.last m)) (H (Fin.last m)) ρ =
      verticalBand g η₁ ρ := by
    simp only [hH, hg, Fin.snoc_last]
  have e₁ : (StatedTangle.ofParam hhH fun _ _ => (1 : ℤˣ)).1.1 =
      (StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)).1.1 ∪
        (StatedTangle.ofParam hU₁ fun _ _ => (1 : ℤˣ)).1.1 := by
    rw [hD, hU']
    change bandSet _ ∪ arcBandSet _ = _
    rw [arcBandSet_succ, eA, eL, union_comm (arcBandSet _), ← union_assoc]
    rfl
  have e₂ : ∀ l, (StatedTangle.ofParam hhH fun _ _ => (1 : ℤˣ)).1.2 l =
      (StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)).1.2 l ∪
        (StatedTangle.ofParam hU₁ fun _ _ => (1 : ℤˣ)).1.2 l := fun l => by
    simp only [StatedTangle.ofParam_val]
    rw [bandEnds_succ, eA, eL, union_comm]
  -- a point of the system and a point of the shifted arc
  have hpts : ∀ p ∈ (StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)).1.1,
      ∀ q ∈ (StatedTangle.ofParam hU₁ fun _ _ => (1 : ℤˣ)).1.1,
      p.1 ≠ q.1 ∧ (p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
        q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
        bif top then p.2 < q.2 else q.2 < p.2) := by
    intro p hp q hq
    rw [hD] at hp
    rw [hU'] at hq
    obtain ⟨-, ⟨x, y⟩, hxy, rfl⟩ := mem_iUnion.1 hq
    have hgx : ∀ z, z = g x → z = (Fin.snoc α g : Fin (m + 1) → ℝ → S) (Fin.last m) x :=
      fun z hz => hg.symm ▸ hz
    rcases hp with hp | hp
    · obtain ⟨i, u, v, -, rfl⟩ := hp
      refine ⟨fun e => hS.ne_curve (Fin.last m) i u x hxy.1 (hgx _ e).symm, fun hpb => ?_⟩
      rw [ModelWithCorners.boundary_of_boundaryless_right] at hpb
      exact absurd hpb.1 (ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left
        (hS.isCurveSystem.isInteriorPoint i u))
    · obtain ⟨j, ⟨u, v⟩, huv, rfl⟩ := mem_iUnion.1 hp
      refine ⟨fun e => (Fin.castSucc_lt_last j).ne (hS.eq_imp j.castSucc (Fin.last m) u huv.1 x
        hxy.1 ((congrFun (hα j) u).trans (hgx _ e))).1, fun hpb hqb => ?_⟩
      rw [ModelWithCorners.boundary_of_boundaryless_right] at hpb hqb
      obtain ⟨b, rfl⟩ : ∃ b, endParam b = u := by
        rcases (hS.mem_boundary_iff j.castSucc u huv.1).1 (by rw [hα]; exact hpb.1) with h | h
        exacts [⟨false, h.symm⟩, ⟨true, h.symm⟩]
      obtain ⟨b', rfl⟩ : ∃ b', endParam b' = x := by
        rcases (hS.mem_boundary_iff (Fin.last m) x hxy.1).1 (by rw [hg]; exact hqb.1) with h | h
        exacts [⟨false, h.symm⟩, ⟨true, h.symm⟩]
      have h3 := hfar (j, b) b'
      have h4 : |ρ * v| ≤ ρ := by
        rw [abs_mul, abs_of_pos hρ]
        exact mul_le_of_le_one_right hρ.le (abs_le.2 huv.2)
      have h5 : |ρ * y| ≤ ρ := by
        rw [abs_mul, abs_of_pos hρ]
        exact mul_le_of_le_one_right hρ.le (abs_le.2 hxy.2)
      have a4 := abs_le.1 h4
      have a5 := abs_le.1 h5
      cases top
      · rw [cond_false] at h3 ⊢
        change η₁ (endParam b') + ρ * y < η j (endParam b) + ρ * v
        linarith
      · rw [cond_true] at h3 ⊢
        change η j (endParam b) + ρ * v < η₁ (endParam b') + ρ * y
        linarith
  cases top
  · rw [cond_false]
    exact StatedSkein.mk_mul_mk_eq_of_union o R r
      (fun p hp q hq e => absurd e (hpts p hp q hq).1)
      (fun p hp q hq hpb hqb _ => (hpts p hp q hq).2 hpb hqb)
      (Prod.ext e₁ (funext e₂))
  · rw [cond_true]
    exact StatedSkein.mk_mul_mk_eq_of_union o R r
      (fun p hp q hq e => absurd e.symm (hpts q hq p hp).1)
      (fun p hp q hq hpb hqb _ => (hpts q hq p hp).2 hqb hpb)
      (Prod.ext (e₁.trans (union_comm _ _)) (funext fun l => (e₂ l).trans (union_comm _ _)))

end IsLoopArcSystem

end Skein
