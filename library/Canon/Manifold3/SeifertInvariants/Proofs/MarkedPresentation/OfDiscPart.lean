/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Invariants
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedEnds
import Canon.Manifold3.SeifertInvariants.Proofs.DiscPart.Defs

/-!
# A marked presentation from the part over a disc

A chart of the space of fibres has the centres of all tubes at `0, …, r`, the regular one last.
When the group over the punctured base is twisted free on the loops of the cones, the surface and
the fibre of the chart, and the loop of the last point is a conjugate of the inverse word of the
base by the word of the surface, the small tubes give a marked presentation.

## Main results

* `NormalSurfaces.SeifertClass.DiscPart.exists_markedPresentation`: the marked presentation.
-/

open Set Manifold3 FundamentalGroup
open scoped Manifold

universe u

namespace NormalSurfaces.SeifertClass

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {J : ℂ → Quotient S.fibres} {s : Quotient S.fibres → M}

/-- The small tubes of distinct points are disjoint. -/
theorem DiscPart.disjoint_tube {n : ℕ} {α : Fin n → ℕ} {β : Fin n → ℤ}
    (D : DiscPart o S J s α β) (hJ : Function.Injective J) {i j : Fin n} (h : i ≠ j) :
    Disjoint (range (D.tube i).toFun) (range (D.tube j).toFun) := by
  refine disjoint_left.2 fun y hi hj => ?_
  obtain ⟨z, hz, hzy⟩ := D.tube_range i hi
  obtain ⟨z', hz', hzy'⟩ := D.tube_range j hj
  obtain rfl := hJ (hzy.trans hzy'.symm)
  have h1 : ‖((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)‖ < 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hz hz'
    have := norm_sub_le_norm_sub_add_norm_sub ((i : ℕ) : ℂ) z ((j : ℕ) : ℂ)
    rw [norm_sub_rev] at hz
    linarith
  have hne : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
    have := fun hh => h (Fin.ext hh)
    omega
  refine absurd h1 (not_lt.2 ?_)
  rw [show ((i : ℕ) : ℂ) - ((j : ℕ) : ℂ) = ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℂ) by
    push_cast; rfl, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hne

/-- **A marked presentation from the part over a disc.** -/
theorem DiscPart.exists_markedPresentation {r : ℕ} {α : Fin (r + 1) → ℕ}
    {β : Fin (r + 1) → ℤ} (D : DiscPart o S J s α β) (hJ : Function.Injective J)
    (hα : α (Fin.last r) = 1) {U : Set M}
    (hU : U = S.fibreMk ⁻¹' (range fun k : Fin (r + 1) => J ((k : ℕ) : ℂ))ᶜ)
    [PathConnectedSpace U] (hsub : discSpace S J (r + 1) ⊆ U) {ε : Bool} {g : ℕ}
    {x : Option (Gen ε g r) → FundamentalGroup U
      (ContinuousMap.inclusion hsub (D.sectionMap (Canon.AxisPunctures.base (r + 1))))}
    (hx : IsTwistedFree x)
    (hnone : x none = FundamentalGroup.map (ContinuousMap.inclusion hsub) _ D.fibreClass)
    (hcone : ∀ i : Fin r, x (some (cone i)) =
      FundamentalGroup.map (ContinuousMap.inclusion hsub) _ (coneLoop D.sectionMap i.castSucc))
    (hlast : FundamentalGroup.map (ContinuousMap.inclusion hsub) _
        (coneLoop D.sectionMap (Fin.last r)) =
      FreeGroup.lift x (liftWord (surfaceWord ε g r)) *
        (FreeGroup.lift x (liftWord (baseWord ε g r)))⁻¹ *
        (FreeGroup.lift x (liftWord (surfaceWord ε g r)))⁻¹) :
    Nonempty (MarkedPresentation o S ε g (fun i : Fin r => α i.castSucc)
      (fun i : Fin r => β i.castSucc) (β (Fin.last r))) := by
  -- the regular tube goes first
  let π : Fin (r + 1) → Fin (r + 1) := Fin.cons (Fin.last r) Fin.castSucc
  have hπ : Function.Injective π := Fin.cons_injective_iff.2
    ⟨fun h => by
      obtain ⟨i, hi⟩ := h
      exact (Fin.castSucc_lt_last i).ne hi, Fin.castSucc_injective r⟩
  let V : Fin (r + 1) → S.FibredTube := fun k => D.tube (π k)
  have hV : Pairwise fun i j => Disjoint (range (V i).toFun) (range (V j).toFun) := fun i j h =>
    D.disjoint_tube hJ (hπ.ne h)
  have hU' : U = (⋃ k, (V k).core)ᶜ := by
    rw [hU, preimage_compl]
    congr 1
    ext y
    simp only [mem_preimage, mem_range, mem_iUnion]
    refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ =>
      ⟨π k, ((D.tube_centre (π k)).symm.trans ((V k).mem_core_iff.1 hk).symm)⟩⟩
    obtain ⟨l, rfl⟩ := (Finite.injective_iff_surjective.1 hπ) k
    exact ⟨l, (V l).mem_core_iff.2 (hk.symm.trans (D.tube_centre _).symm)⟩
  have hA : ∀ k y, (V k).boundaryPoint y ∈ U := fun k y =>
    hsub (boundaryPoint_mem (V k) (D.tube_mem (π k)) y)
  let incl : C(discSpace S J (r + 1), U) := ContinuousMap.inclusion hsub
  let t : ∀ k, Path (boundaryMap (V k) (hA k) (1, 1))
      (incl (D.sectionMap (Canon.AxisPunctures.base (r + 1)))) :=
    fun k => (D.tether (π k)).map incl.continuous
  have htr : ∀ k a c, fundamentalGroupMulEquivOfPath (t k)
      (FundamentalGroup.map (boundaryMap (V k) (hA k)) _ (torusClass (1, 1) a c)) =
      FundamentalGroup.map incl _ (fundamentalGroupMulEquivOfPath (D.tether (π k))
        (FundamentalGroup.map
          (boundaryMap (V k) (boundaryPoint_mem (V k) (D.tube_mem (π k)))) _
          (torusClass (1, 1) a c))) := fun k a c => by
    rw [map_fundamentalGroupMulEquivOfPath]
    exact congrArg (fundamentalGroupMulEquivOfPath (t k)) (map_comp_apply incl
      (boundaryMap (V k) (boundaryPoint_mem (V k) (D.tube_mem (π k)))) (1, 1)
      (torusClass (1, 1) a c))
  set Sw := FreeGroup.lift x (liftWord (surfaceWord ε g r))
  set B := FreeGroup.lift x (liftWord (baseWord ε g r))
  have hB : Commute B (x none) :=
    commute_lift_liftWord hx.conj (lift_baseSign_eq_one (α := fun i => α i.castSucc)
      (Set.mem_insert _ _))
  have hSw : Commute Sw (x none) := commute_lift_liftWord hx.conj lift_baseSign_surfaceWord
  refine exists_markedPresentation_of_ends (V := V) hV ((D.tube_α _).trans hα)
    (D.tube_isPositive _) hU' hA t hx (fun i => ?_)
    (FundamentalGroup.map incl _ (D.conj (Fin.last r)) * Sw) (D.sign (Fin.last r)) ?_ ?_
  · refine ⟨FundamentalGroup.map incl _ (D.conj i.castSucc), D.sign i.castSucc, ?_⟩
    rw [htr, D.map_meridian, show π i.succ = i.castSucc from Fin.cons_succ _ _ i, map_mul,
      map_mul, map_inv, map_zpow, map_mul, map_pow, map_zpow, ← hcone, ← hnone]
    congr 3
    simp [coneWord, liftWord, fibreGen]
  · rw [htr, D.map_tubeFibre, show π 0 = Fin.last r from Fin.cons_zero _ _, map_mul, map_mul,
      map_inv, map_zpow, ← hnone, mul_inv_rev, mul_assoc _ Sw, (hSw.zpow_right _).eq,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel_right]
  · rw [htr, D.map_meridian, show π 0 = Fin.last r from Fin.cons_zero _ _, hα, pow_one, map_mul,
      map_mul, map_inv, map_zpow, map_mul, map_zpow, hlast, ← hnone]
    have key : Sw * B⁻¹ * Sw⁻¹ * x none ^ β (Fin.last r) =
        Sw * (B * x none ^ (-β (Fin.last r)))⁻¹ * Sw⁻¹ := by
      rw [mul_assoc _ Sw⁻¹, (hSw.zpow_right (β (Fin.last r))).inv_left.eq, ← mul_assoc,
        mul_inv_rev, ← zpow_neg, neg_neg, mul_assoc Sw, (hB.zpow_right _).inv_left.eq]
    rw [key, conj_zpow, inv_zpow', map_mul, map_zpow]
    simp only [fibreGen, FreeGroup.lift_apply_of, mul_inv_rev, mul_assoc]
    rfl

end NormalSurfaces.SeifertClass
