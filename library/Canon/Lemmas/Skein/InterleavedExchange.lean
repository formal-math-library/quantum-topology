/-
The exchange arc and the exchange loop of the thickened half-plane next to the far arc.
-/
import Canon.Lemmas.Skein.InterleavedArcs
import Canon.Lemmas.Skein.ExchangeTriple

/-!
# An exchange of states with a foreign end between the two ends

The exchange arc of the thickened half-plane has its two ends at the heights `1` and `0`, the
far arc has its ends at the heights `3/2` and `1/2`: in the order of the heights the lower end
of the far arc stands between the two ends of the exchange arc.  The exchange arc next to the
far arc, the same with the two labels of the exchange arc exchanged, and the exchange loop next
to the far arc have, inside and outside the box `x₀ ≤ 3`, `|x₁| ≤ 3`, `|h| ≤ 3`, the shape of the
three tangles of an exchange of states, but the two ends are not consecutive.  Their end weights
do not satisfy the relation of an exchange at consecutive ends.  The sets are written out, so
that the statements can be read against the standard pictures of the boundary relations of
stated skein modules without importing them.

## Main definitions and statements

* `Skein.exchangeFarTangle μ ν μ' ν'`: the exchange arc together with the far arc.
* `Skein.loopFarTangle μ' ν'`: the exchange loop together with the far arc.
* `Skein.exchangeFarTangle_bands_inter`, `Skein.loopFarTangle_bands_inter`,
  `Skein.exchangeFarTangle_bands_diff`, `Skein.mem_exchangeFarTangle_ends`: the two tangles
  inside and outside the box, and their ends.
* `Skein.exchangeFarTangle_endWeight`, `Skein.loopFarTangle_endWeight`: the end weights.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {L : Type*}

/-! ### The far arc next to the exchange arc -/

/-- The far arc and the exchange arc, side by side, parametrise a boundary tangle of the
thickened half-plane: the two arcs are disjoint, and their four ends stand at the heights `3/2`,
`1/2`, `1` and `0`, with half-widths `1/8` and `1/4`. -/
theorem isTangleParam_exchangeFar :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Fin.append (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0))
      (Fin.append
        (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t + 4)
          (fun t => 3 / 2 + (1 / 2 - 3 / 2) * t) (1 / 8))
        (fun _ : Fin 1 => verticalBand (scaledArch 16 exchangeCoord) exchangeHeight (1 / 4))) := by
  refine TangleStack.isTangleParam_append_of_disjoint isTangleParam_farReturnArc
    isTangleParam_exchangeArc ?_ ?_
  · rw [bandSystemSet_fin_zero_one, bandSystemSet_fin_zero_one]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨t, s⟩, ht, rfl⟩ ⟨⟨t', s'⟩, ht', e⟩
    have h1 := congrArg (fun p : EuclideanHalfSpace 2 × ℝ => p.1.val 1) e
    simp only [verticalBand_apply, arch_val_one, scaledArch_val_one] at h1
    have h2 := capCoord_sq (4 * t' - 2)
    have h3 := capProfile_le_one ((4 * t' - 2) ^ 2)
    rw [exchangeCoord] at h1
    nlinarith [ht.1.1, ht.1.2]
  · rw [bandSystemSet_fin_zero_one, bandSystemSet_fin_zero_one]
    rintro _ ⟨⟨t, s⟩, ht, rfl⟩ _ ⟨⟨t', s'⟩, ht', rfl⟩ hp hq
    have h1 : t = 0 ∨ t = 1 := (isTangleParam_farReturnArc.1.2.2.2.2.1 0 (t, s) ht).1 hp
    have h2 : t' = 0 ∨ t' = 1 := (isTangleParam_exchangeArc.1.2.2.2.2.1 0 (t', s') ht').1 hq
    simp only [verticalBand_apply]
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      simp only [exchangeHeight_zero, exchangeHeight_one] <;> intro h <;>
      linarith [ht.2.1, ht.2.2, ht'.2.1, ht'.2.2]

/-- The exchange arc of the thickened half-plane together with the far arc, as a stated tangle:
the exchange arc has the label `μ` on its end at height `1` and the label `ν` on its end at
height `0`, the far arc has the label `μ'` on its end at height `3/2` and the label `ν'` on its
end at height `1/2`.  In the order of the heights the ends of the two arcs alternate. -/
def exchangeFarTangle (μ ν μ' ν' : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  ⟨((farReturnTangle μ' ν').1.1 ∪ (exchangeArc μ ν).1.1,
    fun l => (farReturnTangle μ' ν').1.2 l ∪ (exchangeArc μ ν).1.2 l),
    ⟨0 + 0, 1 + 1, _, _,
      Fin.append (fun _ b => bif b then ν' else μ') (fun _ b => bif b then ν else μ),
      isTangleParam_exchangeFar, (TangleStack.bandSystemSet_append _ _ _ _).symm,
      funext fun l => by rw [TangleStack.bandEnds_append]; rfl⟩⟩

/-- The ends with a given label of the exchange arc together with the far arc: those of the far
arc, the vertical segment of heights `[3/4, 5/4]` over the boundary point `(0, -1)` if the label
is `μ`, and the vertical segment of heights `[-1/4, 1/4]` over the boundary point `(0, 1)` if the
label is `ν`. -/
theorem mem_exchangeFarTangle_ends (μ ν μ' ν' l : L) (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (exchangeFarTangle μ ν μ' ν').1.2 l ↔
      p ∈ (farReturnTangle μ' ν').1.2 l ∨
        (p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2 - 1| ≤ 1 / 4) ∧ μ = l ∨
          (p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2| ≤ 1 / 4) ∧ ν = l := by
  rw [← mem_exchangeArc_ends]
  rfl

/-- The far arc does not meet the box `x₀ ≤ 3`, `|x₁| ≤ 3`, `|h| ≤ 3`. -/
theorem farReturnTangle_inter_box (μ ν : L) :
    (farReturnTangle μ ν).1.1 ∩
      ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  have h4 := four_le_of_mem_farReturnTangle μ ν hp.1
  have h3 := (abs_le.1 (hp.2.1 1)).2
  linarith

/-- **The exchange arc next to the far arc, inside the box.**  Inside the box `x₀ ≤ 3`,
`|x₁| ≤ 3`, `|h| ≤ 3` the exchange arc together with the far arc consists of the vertical ribbons
of half-width `1/4` over the half-lines `x₁ = -1` and `x₁ = 1`, with middle lines at the heights
`smoothTransition (1 - x₀)` and `0`. -/
theorem exchangeFarTangle_bands_inter (μ ν μ' ν' : L) :
    (exchangeFarTangle μ ν μ' ν').1.1 ∩
        ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) =
      ({p : EuclideanHalfSpace 2 × ℝ |
          p.1.1 1 = -1 ∧ |p.2 - Real.smoothTransition (1 - p.1.1 0)| ≤ 1 / 4} ∪
        {p | p.1.1 1 = 1 ∧ |p.2| ≤ 1 / 4}) ∩
        ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) := by
  rw [← exchangeArc_bands_inter μ ν]
  change ((farReturnTangle μ' ν').1.1 ∪ (exchangeArc μ ν).1.1) ∩ _ = _
  rw [union_inter_distrib_right, farReturnTangle_inter_box, empty_union]

/-! ### The far arc next to the exchange loop -/

/-- The points of the exchange loop have `x₁² ≤ 1`. -/
theorem sq_le_one_of_mem_exchangeLoop {q : EuclideanHalfSpace 2 × ℝ}
    (hq : q ∈ (exchangeLoop L).1.1) : q.1.1 1 ^ 2 ≤ 1 := by
  rw [((mem_exchangeLoop_bands q).1 hq).1]
  have a1 := capProfile_le_one (q.1.1 0 - 3 / 2)
  have a2 := neg_one_le_capProfile (q.1.1 0 - 3 / 2)
  have b1 := capProfile_le_one (4 - q.1.1 0)
  have b2 := neg_one_le_capProfile (4 - q.1.1 0)
  nlinarith

/-- The far arc and the exchange loop, side by side, parametrise a boundary tangle of the
thickened half-plane. -/
theorem isTangleParam_loopFar :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Fin.append (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => verticalBand loopCurve (fun _ => 0) (1 / 4)))
      (Fin.append
        (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t + 4)
          (fun t => 3 / 2 + (1 / 2 - 3 / 2) * t) (1 / 8))
        (fun i : Fin 0 => i.elim0)) := by
  refine TangleStack.isTangleParam_append_of_disjoint isTangleParam_farReturnArc
    (isTangleParam_of_isBandFamily isBandFamily_exchangeLoop _) ?_ ?_
  · rw [bandSystemSet_fin_zero_right]
    refine Set.disjoint_left.2 fun p hp hq => ?_
    have h4 := four_le_of_mem_farReturnTangle () () (show p ∈ (farReturnTangle () ()).1.1 from hp)
    have h1 := sq_le_one_of_mem_exchangeLoop (L := Unit) (show p ∈ (exchangeLoop Unit).1.1 from hq)
    nlinarith
  · intro p _ q hq _ hqb
    rw [bandSystemSet_fin_zero_right] at hq
    obtain ⟨i, s, t, ht, rfl⟩ := hq
    exact absurd hqb ((((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (isBandFamily_exchangeLoop.2.2.2.2 i s t ht))

/-- The exchange loop of the thickened half-plane together with the far arc, as a stated tangle:
the far arc has the label `μ'` on its end at height `3/2` and the label `ν'` on its end at
height `1/2`, and the loop has no ends. -/
def loopFarTangle (μ' ν' : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  ⟨((farReturnTangle μ' ν').1.1 ∪ (exchangeLoop L).1.1, (farReturnTangle μ' ν').1.2),
    ⟨0 + 1, 1 + 0, _, _,
      Fin.append (fun _ b => bif b then ν' else μ') (fun i : Fin 0 => i.elim0),
      isTangleParam_loopFar, by
        rw [TangleStack.bandSystemSet_append, bandSystemSet_fin_zero_right]
        rfl,
      funext fun l => by
        rw [TangleStack.bandEnds_append, bandEnds_fin_zero, union_empty]
        rfl⟩⟩

/-- **The exchange loop next to the far arc, inside the box.**  Inside the box `x₀ ≤ 3`,
`|x₁| ≤ 3`, `|h| ≤ 3` the exchange loop together with the far arc is the vertical ribbon
`|h| ≤ 1/4` over the curve `x₁² + 2 * smoothTransition (2 - x₀) = 1`. -/
theorem loopFarTangle_bands_inter (μ' ν' : L) :
    (loopFarTangle μ' ν').1.1 ∩
        ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) =
      {p : EuclideanHalfSpace 2 × ℝ |
          p.1.1 1 * p.1.1 1 + 2 * Real.smoothTransition (2 - p.1.1 0) = 1 ∧ |p.2| ≤ 1 / 4} ∩
        ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) := by
  rw [← exchangeLoop_bands_inter (L := L)]
  change ((farReturnTangle μ' ν').1.1 ∪ (exchangeLoop L).1.1) ∩ _ = _
  rw [union_inter_distrib_right, farReturnTangle_inter_box, empty_union]

/-- **Outside the box** `x₀ ≤ 3`, `|x₁| ≤ 3`, `|h| ≤ 3` the exchange arc together with the far
arc and the exchange loop together with the far arc coincide. -/
theorem exchangeFarTangle_bands_diff (μ ν μ' ν' : L) :
    (exchangeFarTangle μ ν μ' ν').1.1 \
        ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) =
      (loopFarTangle μ' ν').1.1 \
        ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) := by
  change ((farReturnTangle μ' ν').1.1 ∪ (exchangeArc μ ν).1.1) \ _ =
    ((farReturnTangle μ' ν').1.1 ∪ (exchangeLoop L).1.1) \ _
  rw [union_sdiff_distrib, union_sdiff_distrib, exchangeArc_bands_diff]

/-! ### End weights -/

section Weight

variable {R : Type*} [CommRing R]

/-- The half-plane is a Hausdorff space. -/
local instance t2Space_halfPlane_interleavedExchange : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The end weight of the exchange arc together with the far arc: minus the product of the end
weights of the two arcs. -/
theorem exchangeFarTangle_endWeight (c₀ : R) (μ ν μ' ν' : ℤˣ) :
    (exchangeFarTangle μ ν μ' ν').endWeight c₀ =
      -(c₀ * (((ν : ℤ) : R) - ((μ : ℤ) : R))) * (c₀ * (((ν' : ℤ) : R) - ((μ' : ℤ) : R))) := by
  rw [StatedTangle.endWeight_eq c₀ isPreconnected_boundary_halfPlane _ isTangleParam_exchangeFar
    (TangleStack.bandSystemSet_append _ _ _ _).symm
    (σ := Fin.append (fun _ b => bif b then ν' else μ') (fun _ b => bif b then ν else μ))
    (funext fun l => by rw [TangleStack.bandEnds_append]; rfl),
    EndWeight.weight_succ_mul (m := 1), EndWeight.weight_succ_mul (m := 0),
    EndWeight.weight_zero]
  have eF : Fin.append
      (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t + 4)
        (fun t => 3 / 2 + (1 / 2 - 3 / 2) * t) (1 / 8))
      (fun _ : Fin 1 => verticalBand (scaledArch 16 exchangeCoord) exchangeHeight (1 / 4))
        (0 : Fin (1 + 1)) =
      verticalBand (arch fun t => 2 * t + 4) (fun t => 3 / 2 + (1 / 2 - 3 / 2) * t) (1 / 8) :=
    rfl
  have eR : ∀ i : Fin 1, Fin.append
      (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t + 4)
        (fun t => 3 / 2 + (1 / 2 - 3 / 2) * t) (1 / 8))
      (fun _ : Fin 1 => verticalBand (scaledArch 16 exchangeCoord) exchangeHeight (1 / 4))
        i.succ =
      verticalBand (scaledArch 16 exchangeCoord) exchangeHeight (1 / 4) := by
    intro i
    fin_cases i
    rfl
  have sF : ∀ b, Fin.append (fun (_ : Fin 1) (b : Bool) => bif b then ν' else μ')
      (fun (_ : Fin 1) (b : Bool) => bif b then ν else μ) (0 : Fin (1 + 1)) b =
      bif b then ν' else μ' := fun _ => rfl
  have sR : ∀ (i : Fin 1) b, Fin.append (fun (_ : Fin 1) (b : Bool) => bif b then ν' else μ')
      (fun (_ : Fin 1) (b : Bool) => bif b then ν else μ) i.succ b =
      bif b then ν else μ := by
    intro i b
    fin_cases i
    rfl
  have hF0 : (verticalBand (arch fun t => 2 * t + 4) (fun t => 3 / 2 + (1 / 2 - 3 / 2) * t)
      (1 / 8) (0, 0)).2 = 3 / 2 := by
    simp only [verticalBand_apply]
    norm_num
  have hF1 : (verticalBand (arch fun t => 2 * t + 4) (fun t => 3 / 2 + (1 / 2 - 3 / 2) * t)
      (1 / 8) (1, 0)).2 = 1 / 2 := by
    simp only [verticalBand_apply]
    norm_num
  have hR0 : (verticalBand (scaledArch 16 exchangeCoord) exchangeHeight (1 / 4) (0, 0)).2 = 1 := by
    simp only [verticalBand_apply, exchangeHeight_zero]
    norm_num
  have hR1 : (verticalBand (scaledArch 16 exchangeCoord) exchangeHeight (1 / 4) (1, 0)).2 = 0 := by
    simp only [verticalBand_apply, exchangeHeight_one]
    norm_num
  have s1 : SignType.sign ((1 : ℝ) / 2 - 3 / 2) = -1 := sign_neg (by norm_num)
  have s2 : SignType.sign ((1 : ℝ) - 3 / 2) = -1 := sign_neg (by norm_num)
  have s3 : SignType.sign ((1 : ℝ) - 1 / 2) = 1 := sign_pos (by norm_num)
  have s4 : SignType.sign ((0 : ℝ) - 3 / 2) = -1 := sign_neg (by norm_num)
  have s5 : SignType.sign ((0 : ℝ) - 1 / 2) = -1 := sign_neg (by norm_num)
  have s6 : SignType.sign ((0 : ℝ) - 1) = -1 := sign_neg (by norm_num)
  simp only [endHeight, endParam, eF, eR, sF, sR, Fintype.prod_prod_type, cond_true, cond_false,
    Fintype.prod_bool, Fin.prod_univ_one, Finset.univ_eq_empty, Finset.prod_empty, hF0, hF1, hR0,
    hR1, s1, s2, s3, s4, s5, s6]
  simp only [SignType.coe_neg_one, SignType.coe_one, Int.cast_neg, Int.cast_one, Int.cast_mul]
  ring

/-- The end weight of the exchange loop together with the far arc is the end weight of the far
arc: a component without ends does not count. -/
theorem loopFarTangle_endWeight (c₀ : R) (μ' ν' : ℤˣ) :
    (loopFarTangle μ' ν').endWeight c₀ = c₀ * (((ν' : ℤ) : R) - ((μ' : ℤ) : R)) := by
  rw [← farReturnTangle_endWeight]
  refine (StatedTangle.endWeight_eq_of_subset c₀ isPreconnected_boundary_halfPlane
    (T := farReturnTangle μ' ν') (T' := loopFarTangle μ' ν') rfl isTangleParam_farReturnArc rfl
    ⟨none, fun j _ y hy => Or.inl ?_⟩).symm
  rw [farReturnTangle, arcTangle_bands]
  exact hy

end Weight

end Skein
