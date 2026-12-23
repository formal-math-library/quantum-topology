/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallArc.Basic
import Canon.Lemmas.Skein.Wall.ArcSqueeze
import Canon.Lemmas.Skein.StackAbove
import Canon.Lemmas.Skein.EndWeightBoundary

/-!
# The union of a tangle of the strip with a trivial arc, as a parametrised tangle

A stated tangle of the thickened strip which is the union of the tangle of a parametrisation
`(c, a)` with a trivial arc at a wall, off this tangle, is the stated tangle of the
parametrisation `(c, Fin.snoc a (returnBand ψ f))`: the band of the arc is one more arc.  That
the ends of the arc have other heights than the ends of `(c, a)` over the same wall needs no
hypothesis: the union is a stated tangle.

## Main statements

* `Skein.returnBand_zero_zero`, `Skein.returnBand_one_zero`: the two end points of the core of
  the band of a trivial arc.
* `Skein.Bigon.exists_isTangleParam_snoc_returnBand`: the parametrisation of the union.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {S : Type*}

/-- The core of the band of a trivial arc starts at the upper end of the arc: the image of the
point `(0, -1)` of the boundary of the half-plane, at the height `f 1`. -/
theorem returnBand_zero_zero (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) :
    returnBand ψ f (0, 0) = (ψ (halfPlanePt 0 (-1)), f 1) := by
  have h : arch (fun t : ℝ => 2 * t - 1) 0 = halfPlanePt 0 (-1) :=
    PuncturedHalfPlane.ext_val (by rw [arch_val_zero, halfPlanePt_val_zero]; norm_num)
      (by rw [arch_val_one, halfPlanePt_val_one]; norm_num)
  have hc : halfDiscCompress (halfPlanePt 0 (-1)) = halfPlanePt 0 (-1) :=
    halfDiscCompress_of_abs_le fun k => by
      fin_cases k
      · change |(halfPlanePt 0 (-1)).val 0| ≤ 2
        rw [halfPlanePt_val_zero]
        norm_num
      · change |(halfPlanePt 0 (-1)).val 1| ≤ 2
        rw [halfPlanePt_val_one]
        norm_num
  refine Prod.ext ?_ ?_
  · change ψ (halfDiscCompress (arch (fun t : ℝ => 2 * t - 1) 0)) = ψ (halfPlanePt 0 (-1))
    rw [h, hc]
  · change f (1 + (0 - 1) * 0 + 1 / 4 * 0) = f 1
    norm_num

/-- The core of the band of a trivial arc ends at the lower end of the arc: the image of the
point `(0, 1)` of the boundary of the half-plane, at the height `f 0`. -/
theorem returnBand_one_zero (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) :
    returnBand ψ f (1, 0) = (ψ (halfPlanePt 0 1), f 0) := by
  have h : arch (fun t : ℝ => 2 * t - 1) 1 = halfPlanePt 0 1 :=
    PuncturedHalfPlane.ext_val (by rw [arch_val_zero, halfPlanePt_val_zero]; norm_num)
      (by rw [arch_val_one, halfPlanePt_val_one]; norm_num)
  have hc : halfDiscCompress (halfPlanePt 0 1) = halfPlanePt 0 1 :=
    halfDiscCompress_of_abs_le fun k => by
      fin_cases k
      · change |(halfPlanePt 0 1).val 0| ≤ 2
        rw [halfPlanePt_val_zero]
        norm_num
      · change |(halfPlanePt 0 1).val 1| ≤ 2
        rw [halfPlanePt_val_one]
        norm_num
  refine Prod.ext ?_ ?_
  · change ψ (halfDiscCompress (arch (fun t : ℝ => 2 * t - 1) 1)) = ψ (halfPlanePt 0 1)
    rw [h, hc]
  · change f (1 + (0 - 1) * 1 + 1 / 4 * 0) = f 0
    norm_num

namespace Bigon

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ}
  {f : ℝ → ℝ}

/-- **The union with a trivial arc, as a parametrised tangle.**  The union of the stated tangle
of a parametrisation with a trivial arc off it is the stated tangle of the parametrisation with
the band of the arc as one more arc.  The end `t = 0` of the new arc is the upper end of the
trivial arc, with the state `μ`, and the end `t = 1` the lower one, with the state `ν`. -/
theorem exists_isTangleParam_snoc_returnBand
    (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (σ : Fin m → Bool → ℤˣ) (hψ : IsOrientedHalfDisc orientation ψ) (hf : IsHeightChange f)
    (hdisj : Disjoint (Prod.map ψ f '' standardHalfBall) (bandSystemSet c a)) {μ ν : ℤˣ}
    {T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hB : T'.1.1 = bandSystemSet c a ∪ Prod.map ψ f '' returnArc)
    (he : T'.1.2 =
      addEnds (bandEnds a σ) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν) :
    ∃ hc' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c (Fin.snoc a (returnBand ψ f)),
      T' = StatedTangle.ofParam hc' (Fin.snoc σ fun b => cond b ν μ) := by
  have hsub : Prod.map ψ f '' returnArc ⊆ Prod.map ψ f '' standardHalfBall :=
    image_mono returnArc_subset_standardHalfBall
  have hc0 : (Fin.append c
      fun i : Fin 0 => (i.elim0 : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)) = c := by
    rw [Fin.append_right_nil c _ rfl]
    rfl
  have ha1 : (Fin.append a fun _ : Fin 1 => returnBand ψ f) = Fin.snoc a (returnBand ψ f) :=
    Fin.append_right_eq_snoc a _
  have hσ1 : (Fin.append σ fun _ : Fin 1 => fun b : Bool => bif b then ν else μ) =
      Fin.snoc σ fun b => cond b ν μ := Fin.append_right_eq_snoc σ _
  have happ : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (Fin.append c fun i : Fin 0 => (i.elim0 : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ))
      (Fin.append a fun _ : Fin 1 => returnBand ψ f) := by
    refine TangleStack.isTangleParam_append_of_ends hc (isTangleParam_returnBand hψ hf) ?_ ?_
    · rw [bandSystemSet_returnBand]
      exact (hdisj.mono_left hsub).symm
    · rw [bandSystemSet_returnBand]
      intro p hp q hq hpb hqb hpq hheight
      obtain ⟨n', m', c', a', σ', hp', hTB, -⟩ := T'.2
      have hpT : p ∈ bandSystemSet c' a' := by
        rw [← hTB, hB]
        exact Or.inl hp
      have hqT : q ∈ bandSystemSet c' a' := by
        rw [← hTB, hB]
        exact Or.inr hq
      have hpq' : p = q := hp'.2.2.2 p hpT q hqT hpb hqb hpq hheight
      exact disjoint_left.1 hdisj (hsub hq) (hpq' ▸ hp)
  have hset : bandSystemSet
      (Fin.append c fun i : Fin 0 => (i.elim0 : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ))
      (Fin.append a fun _ : Fin 1 => returnBand ψ f) =
      bandSystemSet c a ∪ Prod.map ψ f '' returnArc := by
    rw [TangleStack.bandSystemSet_append, bandSystemSet_returnBand]
  have hends : ∀ l : ℤˣ, bandEnds (Fin.append a fun _ : Fin 1 => returnBand ψ f)
      (Fin.append σ fun _ : Fin 1 => fun b : Bool => bif b then ν else μ) l =
      addEnds (bandEnds a σ) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν l := by
    intro l
    rw [TangleStack.bandEnds_append, bandEnds_returnBand]
    simp only [addEnds, empty_union, union_assoc]
  rw [hc0, ha1] at happ hset
  rw [ha1, hσ1] at hends
  refine ⟨happ, Subtype.ext ?_⟩
  rw [StatedTangle.ofParam_val]
  exact Prod.ext (hB.trans hset.symm) (he.trans (funext fun l => (hends l).symm))

end Bigon

end Skein
