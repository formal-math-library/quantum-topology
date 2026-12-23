/-
Two arcs of the thickened half-plane whose ends alternate in the order of the heights.
-/
import Canon.Lemmas.Skein.ReturnArc
import Canon.Lemmas.Skein.EndMatching
import Canon.Lemmas.Skein.TangleEndOrder

/-!
# Two arcs with alternating ends

The standard trivial arc of the thickened half-plane has its two ends at the heights `1` and `0`.
The *far arc* is a second arc of the same shape, over the boundary points `(0, 4)` and `(0, 6)`,
with its two ends at the heights `3/2` and `1/2`.  The two arcs are disjoint, and in the order
of the heights their ends alternate: the lower end of the far arc stands between the two ends of
the standard arc.  The end weight of the two arcs together is minus the product of the end
weights of the two arcs, whereas an arc whose ends are consecutive splits off with the sign `+`.
The sets are written out, so that the statements can be read against the standard pictures of
the boundary relations of stated skein modules without importing them.

## Main definitions and statements

* `Skein.EndWeight.weight_succ_mul`: a first arc splits off from the weight of a system of arcs,
  with a sign for every end between its two ends.
* `Skein.TangleStack.isTangleParam_append_of_disjoint`: two disjoint boundary tangles whose
  boundary points have different heights form a boundary tangle.
* `Skein.farReturnTangle μ ν`, `Skein.farReturnTangle_bands`, `Skein.mem_farReturnTangle_ends`:
  the far arc as a stated tangle, its bands and its ends.
* `Skein.interleavedTangle μ ν μ' ν'`, `Skein.interleavedTangle_bands`,
  `Skein.mem_interleavedTangle_ends`: the standard trivial arc together with the far arc.
* `Skein.farReturnTangle_endWeight`, `Skein.interleavedTangle_endWeight`: the end weights.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace EndWeight

variable {R : Type*} [CommRing R]

/-- A first arc splits off from the weight of a system of arcs: the weight is the weight of the
other arcs times the factor of the first arc and, for every end of the other arcs, the sign `-1`
if its height lies between the heights of the two ends of the first arc, and `1` otherwise. -/
theorem weight_succ_mul (c : R) {m : ℕ} (h : Fin (m + 1) × Bool → ℝ)
    (ε : Fin (m + 1) × Bool → ℤˣ) :
    weight c (m + 1) h ε =
      c * ((((ε (0, false) : ℤ) : R) - ((ε (0, true) : ℤ) : R)) *
        ((SignType.sign (h (0, true) - h (0, false)) : ℤ) : R)) *
        (((∏ e : Fin m × Bool, (SignType.sign (h (e.1.succ, e.2) - h (0, false)) : ℤ) *
          (SignType.sign (h (e.1.succ, e.2) - h (0, true)) : ℤ) : ℤ) : ℤ) : R) *
        weight c m (fun e => h (e.1.succ, e.2)) (fun e => ε (e.1.succ, e.2)) := by
  obtain ⟨h0, h1, h2⟩ := endIdx_succ_symm m
  have hcons : (h ∘ (endIdx (m + 1)).symm : Fin (2 * m + 1 + 1) → ℝ) =
      Fin.cons (h (0, false)) (Fin.cons (h (0, true))
        ((fun e : Fin m × Bool => h (e.1.succ, e.2)) ∘ (endIdx m).symm)) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [Function.comp_apply, h0, Fin.cons_zero]
    · refine Fin.cases ?_ (fun k => ?_) k
      · rw [Function.comp_apply, Fin.cons_succ, Fin.cons_zero]
        exact congrArg h h1
      · rw [Function.comp_apply, Fin.cons_succ, Fin.cons_succ, Function.comp_apply, h2]
  have hprod : (∏ j : Fin (2 * m),
      ((SignType.sign (((fun e : Fin m × Bool => h (e.1.succ, e.2)) ∘ (endIdx m).symm) j -
          h (0, false)) : SignType) : ℤ) *
        ((SignType.sign (((fun e : Fin m × Bool => h (e.1.succ, e.2)) ∘ (endIdx m).symm) j -
          h (0, true)) : SignType) : ℤ)) =
      ∏ e : Fin m × Bool, (SignType.sign (h (e.1.succ, e.2) - h (0, false)) : ℤ) *
        (SignType.sign (h (e.1.succ, e.2) - h (0, true)) : ℤ) :=
    Equiv.prod_comp (endIdx m).symm (fun e : Fin m × Bool =>
      (SignType.sign (h (e.1.succ, e.2) - h (0, false)) : ℤ) *
        (SignType.sign (h (e.1.succ, e.2) - h (0, true)) : ℤ))
  have hv : vsign (h ∘ (endIdx (m + 1)).symm) =
      (SignType.sign (h (0, true) - h (0, false)) : ℤ) *
        (∏ e : Fin m × Bool, (SignType.sign (h (e.1.succ, e.2) - h (0, false)) : ℤ) *
          (SignType.sign (h (e.1.succ, e.2) - h (0, true)) : ℤ)) *
        vsign ((fun e : Fin m × Bool => h (e.1.succ, e.2)) ∘ (endIdx m).symm) := by
    change vsign (n := 2 * m + 1 + 1) (h ∘ (endIdx (m + 1)).symm) = _
    rw [hcons, vsign_cons, vsign_cons, Fin.prod_univ_succ, ← hprod]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Finset.prod_mul_distrib]
    ring
  rw [weight, weight, hv, Fin.prod_univ_succ, pow_succ]
  push_cast
  ring

end EndWeight

namespace TangleStack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- Two disjoint boundary tangles with end locus `X` such that no boundary point of the first
has the same height as a boundary point of the second form, put side by side, a boundary tangle
with end locus `X`. -/
theorem isTangleParam_append_of_disjoint {X : Set S} (hc : IsTangleParam I X c a)
    (hc' : IsTangleParam I X c' a')
    (hdisj : Disjoint (bandSystemSet c a) (bandSystemSet c' a'))
    (hsep : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c' a',
      p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      p.2 ≠ q.2) :
    IsTangleParam I X (Fin.append c c') (Fin.append a a') := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  obtain ⟨h1', h2', h3', h4'⟩ := hc'
  refine ⟨isBandSystem_append h1 h1' hdisj, fun j => ?_, fun j => ?_, ?_⟩
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h2 j
    | right j => rw [Fin.append_right]; exact h2' j
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h3 j
    | right j => rw [Fin.append_right]; exact h3' j
  · rw [bandSystemSet_append]
    rintro p (hp | hp) q (hq | hq) hpb hqb hpq hheight
    · exact h4 p hp q hq hpb hqb hpq hheight
    · exact absurd hheight (hsep p hp q hq hpb hqb)
    · exact absurd hheight.symm (hsep q hq p hp hqb hpb)
    · exact h4' p hp q hq hpb hqb hpq hheight

end TangleStack

/-! ### The far arc -/

/-- The vertical band over the parabola `t ↦ (t (1 - t), 2 t + 4)`, with heights going from
`3/2` to `1/2` and half-width `1/8`, is a boundary tangle of the thickened half-plane. -/
theorem isTangleParam_farReturnArc :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t + 4)
        (fun t => 3 / 2 + (1 / 2 - 3 / 2) * t) (1 / 8)) := by
  refine isTangleParam_arch (g := fun t => 2 * t + 4) (by fun_prop) ?_ (by norm_num)
    (by norm_num) (fun t _ t' _ e => Or.inl ?_) _
  · have h : deriv (fun t : ℝ => 2 * t + 4) (1 / 2) = 2 := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * t + 4) (2 * 1) (1 / 2) :=
        ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).add_const 4
      rw [mul_one] at h1
      exact h1.deriv
    rw [h]
    norm_num
  · have := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
    simp only [arch_val_one] at this
    linarith

variable {L : Type*}

/-- The far arc of the thickened half-plane as a stated tangle: the vertical ribbon of half-width
`1/8` over the arc of parabola `4 x₀ = 1 - (x₁ - 5)²`, with the label `μ` on its end over the
boundary point `(0, 4)`, at height `3/2`, and the label `ν` on its end over the boundary point
`(0, 6)`, at height `1/2`. -/
def farReturnTangle (μ ν : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle isTangleParam_farReturnArc μ ν

/-- The bands of the far arc: the points over the parabola `4 x₀ = 1 - (x₁ - 5)²` whose height
differs from `(7 - x₁) / 2` by at most `1/8`. -/
theorem farReturnTangle_bands (μ ν : L) :
    (farReturnTangle μ ν).1.1 =
      {p | 4 * p.1.1 0 = 1 - (p.1.1 1 - 5) ^ 2 ∧ |p.2 - (7 - p.1.1 1) / 2| ≤ 1 / 8} := by
  rw [farReturnTangle, arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  ext p
  constructor
  · rintro ⟨t, ht, e, hp⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    have e0 : p.1.1 0 = t * (1 - t) := by
      rw [e, arch_val_zero, max_eq_left h0]
    have e1 : p.1.1 1 = 2 * t + 4 := by
      rw [e, arch_val_one]
    refine ⟨by rw [e0, e1]; ring, ?_⟩
    have e2 : (7 - p.1.1 1) / 2 = 3 / 2 + (1 / 2 - 3 / 2) * t := by
      rw [e1]
      ring
    rw [e2]
    exact hp
  · rintro ⟨h1, h2⟩
    have hx : 0 ≤ p.1.1 0 := p.1.2
    have hb := abs_le_one_iff_mul_self_le_one.2
      (by nlinarith : (p.1.1 1 - 5) * (p.1.1 1 - 5) ≤ 1)
    rw [abs_le] at hb
    have ht : (p.1.1 1 - 4) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    refine ⟨(p.1.1 1 - 4) / 2, ht, ?_, ?_⟩
    · refine Subtype.ext ?_
      ext i
      fin_cases i
      · have h0 : 0 ≤ (p.1.1 1 - 4) / 2 * (1 - (p.1.1 1 - 4) / 2) :=
          mul_nonneg ht.1 (by linarith [ht.2])
        change p.1.1 0 = (arch (fun t => 2 * t + 4) ((p.1.1 1 - 4) / 2)).val 0
        rw [arch_val_zero, max_eq_left h0]
        linarith
      · change p.1.1 1 = (arch (fun t => 2 * t + 4) ((p.1.1 1 - 4) / 2)).val 1
        rw [arch_val_one]
        ring
    · have e2 : 3 / 2 + (1 / 2 - 3 / 2) * ((p.1.1 1 - 4) / 2) = (7 - p.1.1 1) / 2 := by ring
      rw [e2]
      exact h2

/-- The ends of the far arc with a given label: the vertical segment of heights `[11/8, 13/8]`
over the boundary point `(0, 4)` if the label is `μ`, and the vertical segment of heights
`[3/8, 5/8]` over the boundary point `(0, 6)` if the label is `ν`. -/
theorem mem_farReturnTangle_ends (μ ν l : L) (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (farReturnTangle μ ν).1.2 l ↔
      (p.1.1 0 = 0 ∧ p.1.1 1 = 4 ∧ |p.2 - 3 / 2| ≤ 1 / 8) ∧ μ = l ∨
        (p.1.1 0 = 0 ∧ p.1.1 1 = 6 ∧ |p.2 - 1 / 2| ≤ 1 / 8) ∧ ν = l := by
  rw [farReturnTangle, mem_arcTangle_ends]
  have hpt : ∀ (q : EuclideanHalfSpace 2) (a b : ℝ), q.1 0 = a → q.1 1 = b →
      ∀ q' : EuclideanHalfSpace 2, q'.1 0 = a → q'.1 1 = b → q = q' := by
    intro q a b h0 h1 q' h0' h1'
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact h0.trans h0'.symm
    · exact h1.trans h1'.symm
  have a0 : (arch (fun t => 2 * t + 4) 0).val 0 = 0 := by
    rw [arch_val_zero]
    norm_num
  have a1 : (arch (fun t => 2 * t + 4) 0).val 1 = 4 := by
    rw [arch_val_one]
    norm_num
  have b0 : (arch (fun t => 2 * t + 4) 1).val 0 = 0 := by
    rw [arch_val_zero]
    norm_num
  have b1 : (arch (fun t => 2 * t + 4) 1).val 1 = 6 := by
    rw [arch_val_one]
    norm_num
  constructor
  · rintro ⟨s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · refine Or.inl ⟨⟨a0, a1, ?_⟩, hl⟩
      simp only [verticalBand_apply]
      rw [abs_le] at *
      constructor <;> linarith [hs.1, hs.2]
    · refine Or.inr ⟨⟨b0, b1, ?_⟩, hl⟩
      simp only [verticalBand_apply]
      rw [abs_le] at *
      constructor <;> linarith [hs.1, hs.2]
  · rintro (⟨⟨h0, h1, h2⟩, hl⟩ | ⟨⟨h0, h1, h2⟩, hl⟩)
    · rw [abs_le] at h2
      refine ⟨8 * (p.2 - 3 / 2), ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inl ⟨hl, ?_⟩⟩
      refine Prod.ext (hpt _ _ _ a0 a1 _ h0 h1) ?_
      simp only [verticalBand_apply]
      ring
    · rw [abs_le] at h2
      refine ⟨8 * (p.2 - 1 / 2), ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inr ⟨hl, ?_⟩⟩
      refine Prod.ext (hpt _ _ _ b0 b1 _ h0 h1) ?_
      simp only [verticalBand_apply]
      ring

/-! ### The standard trivial arc next to the far arc -/

/-- The far arc lies over points with `x₁ ≥ 4`. -/
theorem four_le_of_mem_farReturnTangle (μ ν : L) {p : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ (farReturnTangle μ ν).1.1) : 4 ≤ p.1.1 1 := by
  rw [farReturnTangle_bands] at hp
  have hx : 0 ≤ p.1.1 0 := p.1.2
  nlinarith [hp.1]

/-- The far arc and the standard trivial arc, side by side, parametrise a boundary tangle of the
thickened half-plane: the two arcs are disjoint, and their four ends stand at the heights `3/2`,
`1/2`, `1` and `0`, with half-widths `1/8` and `1/4`. -/
theorem isTangleParam_interleaved :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Fin.append (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0))
      (Fin.append
        (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t + 4)
          (fun t => 3 / 2 + (1 / 2 - 3 / 2) * t) (1 / 8))
        (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t - 1)
          (fun t => 1 + (0 - 1) * t) (1 / 4))) := by
  refine TangleStack.isTangleParam_append_of_disjoint isTangleParam_farReturnArc
    isTangleParam_returnArc ?_ ?_
  · rw [bandSystemSet_fin_zero_one, bandSystemSet_fin_zero_one]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨t, s⟩, ht, rfl⟩ ⟨⟨t', s'⟩, ht', e⟩
    have := congrArg (fun p : EuclideanHalfSpace 2 × ℝ => p.1.val 1) e
    simp only [verticalBand_apply, arch_val_one] at this
    linarith [ht.1.1, ht.1.2, ht'.1.1, ht'.1.2]
  · rw [bandSystemSet_fin_zero_one, bandSystemSet_fin_zero_one]
    rintro _ ⟨⟨t, s⟩, ht, rfl⟩ _ ⟨⟨t', s'⟩, ht', rfl⟩ hp hq
    have h1 : t = 0 ∨ t = 1 := (isTangleParam_farReturnArc.1.2.2.2.2.1 0 (t, s) ht).1 hp
    have h2 : t' = 0 ∨ t' = 1 := (isTangleParam_returnArc.1.2.2.2.2.1 0 (t', s') ht').1 hq
    simp only [verticalBand_apply]
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> intro h <;>
      linarith [ht.2.1, ht.2.2, ht'.2.1, ht'.2.2]

/-- The standard trivial arc of the thickened half-plane together with the far arc, as a stated
tangle: the standard arc has the label `μ` on its end at height `1` and the label `ν` on its end
at height `0`, the far arc has the label `μ'` on its end at height `3/2` and the label `ν'` on
its end at height `1/2`.  In the order of the heights the ends of the two arcs alternate. -/
def interleavedTangle (μ ν μ' ν' : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  ⟨((farReturnTangle μ' ν').1.1 ∪ (returnTangle μ ν).1.1,
    fun l => (farReturnTangle μ' ν').1.2 l ∪ (returnTangle μ ν).1.2 l),
    ⟨0 + 0, 1 + 1, _, _,
      Fin.append (fun _ b => bif b then ν' else μ') (fun _ b => bif b then ν else μ),
      isTangleParam_interleaved, (TangleStack.bandSystemSet_append _ _ _ _).symm,
      funext fun l => by rw [TangleStack.bandEnds_append]; rfl⟩⟩

/-- The bands of the standard trivial arc together with the far arc: those of the far arc and
the points over the parabola `4 x₀ = 1 - x₁²` whose height differs from `(1 - x₁) / 2` by at most
`1/4`. -/
theorem interleavedTangle_bands (μ ν μ' ν' : L) :
    (interleavedTangle μ ν μ' ν').1.1 = (farReturnTangle μ' ν').1.1 ∪
      {p | 4 * p.1.1 0 = 1 - p.1.1 1 ^ 2 ∧ |p.2 - (1 - p.1.1 1) / 2| ≤ 1 / 4} := by
  rw [← returnTangle_bands μ ν]
  rfl

/-- The ends with a given label of the standard trivial arc together with the far arc: those of
the far arc, the vertical segment of heights `[3/4, 5/4]` over the boundary point `(0, -1)` if
the label is `μ`, and the vertical segment of heights `[-1/4, 1/4]` over the boundary point
`(0, 1)` if the label is `ν`. -/
theorem mem_interleavedTangle_ends (μ ν μ' ν' l : L) (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (interleavedTangle μ ν μ' ν').1.2 l ↔
      p ∈ (farReturnTangle μ' ν').1.2 l ∨
        (p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2 - 1| ≤ 1 / 4) ∧ μ = l ∨
          (p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2| ≤ 1 / 4) ∧ ν = l := by
  rw [← mem_returnTangle_ends]
  rfl

/-! ### End weights -/

section Weight

variable {R : Type*} [CommRing R]

/-- The half-plane is a Hausdorff space. -/
local instance t2Space_halfPlane_interleaved : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The end weight of the far arc with the label `μ` on the higher and the label `ν` on the
lower end. -/
theorem farReturnTangle_endWeight (c₀ : R) (μ ν : ℤˣ) :
    (farReturnTangle μ ν).endWeight c₀ = c₀ * (((ν : ℤ) : R) - ((μ : ℤ) : R)) := by
  rw [StatedTangle.endWeight_eq c₀ isPreconnected_boundary_halfPlane _
    isTangleParam_farReturnArc rfl (σ := fun _ b => bif b then ν else μ) rfl,
    EndWeight.weight_succ_mul (m := 0), EndWeight.weight_zero]
  have hs : SignType.sign ((2 : ℝ)⁻¹ - 3 / 2) = -1 := sign_neg (by norm_num)
  simp [endHeight, endParam]
  rw [hs]
  simp only [SignType.coe_neg_one]
  ring

/-- The end weight of the standard trivial arc together with the far arc: minus the product of
the end weights of the two arcs. -/
theorem interleavedTangle_endWeight (c₀ : R) (μ ν μ' ν' : ℤˣ) :
    (interleavedTangle μ ν μ' ν').endWeight c₀ =
      -(c₀ * (((ν : ℤ) : R) - ((μ : ℤ) : R))) * (c₀ * (((ν' : ℤ) : R) - ((μ' : ℤ) : R))) := by
  rw [StatedTangle.endWeight_eq c₀ isPreconnected_boundary_halfPlane _ isTangleParam_interleaved
    (TangleStack.bandSystemSet_append _ _ _ _).symm
    (σ := Fin.append (fun _ b => bif b then ν' else μ') (fun _ b => bif b then ν else μ))
    (funext fun l => by rw [TangleStack.bandEnds_append]; rfl),
    EndWeight.weight_succ_mul (m := 1), EndWeight.weight_succ_mul (m := 0),
    EndWeight.weight_zero]
  have eF : Fin.append
      (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t + 4)
        (fun t => 3 / 2 + (1 / 2 - 3 / 2) * t) (1 / 8))
      (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t - 1)
        (fun t => 1 + (0 - 1) * t) (1 / 4)) (0 : Fin (1 + 1)) =
      verticalBand (arch fun t => 2 * t + 4) (fun t => 3 / 2 + (1 / 2 - 3 / 2) * t) (1 / 8) :=
    rfl
  have eR : ∀ i : Fin 1, Fin.append
      (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t + 4)
        (fun t => 3 / 2 + (1 / 2 - 3 / 2) * t) (1 / 8))
      (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t - 1)
        (fun t => 1 + (0 - 1) * t) (1 / 4)) i.succ =
      verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4) := by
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
  have hR0 : (verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t)
      (1 / 4) (0, 0)).2 = 1 := by
    simp only [verticalBand_apply]
    norm_num
  have hR1 : (verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t)
      (1 / 4) (1, 0)).2 = 0 := by
    simp only [verticalBand_apply]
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

end Weight

end Skein
