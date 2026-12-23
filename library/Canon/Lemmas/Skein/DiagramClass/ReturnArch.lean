/-
The trivial arc of the half-plane with any heights of its two ends.
-/
import Canon.Lemmas.Skein.ReturnArc
import Canon.Lemmas.Skein.TangleDiagram.ArchPair
import Canon.Lemmas.Skein.StatedEndWeight
import Canon.Lemmas.Skein.TangleEndOrder
import Canon.Skein.MullerBasis

/-!
# The trivial arc of the half-plane at any heights

The vertical band of half-width `1/4` over the arc of parabola `4 x₀ = 1 - x₁²` of the
half-plane, whose middle line goes from the height `h₀` over the boundary point `(0, -1)` to the
height `h₁` over the boundary point `(0, 1)`, is a stated tangle of the half-plane when
`1/2 < |h₀ - h₁|`.  For `h₀ = 1` and `h₁ = 0` it is the standard trivial arc
`Skein.returnTangle`.  All these tangles stand in diagram position over the same arc, and they
are positively ordered exactly when `h₁ < h₀`.

## Main definitions and statements

* `Skein.returnArch h₀ h₁ hh μ ν`: the arc as a stated tangle, with the label `μ` on its end over
  `(0, -1)` and the label `ν` on its end over `(0, 1)`.
* `Skein.mem_returnArch_iff`, `Skein.mem_returnArch_ends`: its points and its ends.
* `Skein.isInDiagramPosition_returnArch`, `Skein.isPositivelyOrdered_returnArch_iff`.
* `Skein.endWeight_returnArch`: its end weight, which tells the two orders of the heights apart.
* `Skein.StatedSkein.mk_returnArch_ne`, `Skein.StatedSkein.mk_returnTangle_ne_zero`: over the
  field with nine elements, the class of the trivial arc in the negative order is not the class
  of the standard trivial arc, which is not zero.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open HalfPlaneBoundary

/-- The second coordinate `t ↦ 2 t - 1` of the parabola has the derivative `2`. -/
theorem deriv_returnCoord (t : ℝ) : deriv (fun t : ℝ => 2 * t - 1) t = 2 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) (2 * 1) t :=
    ((hasDerivAt_id t).const_mul 2).sub_const 1
  rw [mul_one] at h1
  exact h1.deriv

/-- The parabola `t ↦ (t (1 - t), 2 t - 1)` is injective. -/
theorem injective_arch_returnCoord : Function.Injective (arch fun t => 2 * t - 1) := by
  intro t t' e
  have := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
  simp only [arch_val_one] at this
  linarith

variable {h₀ h₁ : ℝ}

/-- The vertical band over the parabola `t ↦ (t (1 - t), 2 t - 1)`, with heights going from `h₀`
to `h₁` and half-width `1/4`, is a boundary tangle of the thickened half-plane when
`1/2 < |h₀ - h₁|`. -/
theorem isTangleParam_returnArch (hh : 1 / 2 < |h₀ - h₁|) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 =>
        verticalBand (arch fun t => 2 * t - 1) (fun t => h₀ + (h₁ - h₀) * t) (1 / 4)) := by
  refine isTangleParam_arch (g := fun t => 2 * t - 1) (by fun_prop) ?_ (by norm_num)
    (by linarith) (fun t _ t' _ e => Or.inl (injective_arch_returnCoord e)) _
  rw [deriv_returnCoord]
  norm_num

/-- The band over the parabola stands in diagram position: its shadow is an embedded arc. -/
theorem isDiagramPosition_returnArch (hh : 1 / 2 < |h₀ - h₁|) :
    IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 =>
        verticalBand (arch fun t => 2 * t - 1) (fun t => h₀ + (h₁ - h₀) * t) (1 / 4)) := by
  refine isDiagramPosition_verticalArcs (γ := fun _ => arch fun t => 2 * t - 1)
    (η := fun _ t => h₀ + (h₁ - h₀) * t) (r := fun _ => 1 / 4) _ (isTangleParam_returnArch hh)
    ?_ ?_ ?_
  · intro j t ht
    exact mfderivWithin_arch_ne_zero (by fun_prop) ht
      (Or.inr (by rw [deriv_returnCoord]; norm_num))
  · refine finite_empty.subset ?_
    rintro z ⟨j, j', t, ht, t', ht', hne, hz, hz'⟩
    exact hne (Prod.ext (Subsingleton.elim _ _) (injective_arch_returnCoord (hz.trans hz'.symm)))
  · intro j j' t ht t' ht' hne heq
    exact absurd (Prod.ext (Subsingleton.elim _ _) (injective_arch_returnCoord heq)) hne

variable {L : Type*}

/-- The trivial arc of the thickened half-plane at the heights `h₀` and `h₁`, as a stated tangle:
the vertical ribbon of half-width `1/4` over the arc of parabola `4 x₀ = 1 - x₁²`, with the label
`μ` on its end over the boundary point `(0, -1)`, at height `h₀`, and the label `ν` on its end
over the boundary point `(0, 1)`, at height `h₁`. -/
def returnArch (h₀ h₁ : ℝ) (hh : 1 / 2 < |h₀ - h₁|) (μ ν : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle (isTangleParam_returnArch hh) μ ν

/-- The standard trivial arc is the one at the heights `1` and `0`. -/
theorem returnArch_one_zero (μ ν : L) : returnArch 1 0 (by norm_num) μ ν = returnTangle μ ν :=
  rfl

/-- The trivial arc at any heights stands in diagram position. -/
theorem isInDiagramPosition_returnArch (hh : 1 / 2 < |h₀ - h₁|) (μ ν : L) :
    (returnArch h₀ h₁ hh μ ν).IsInDiagramPosition :=
  ⟨0, 1, _, _, _, isDiagramPosition_returnArch hh, rfl⟩

/-- The points of the trivial arc at the heights `h₀` and `h₁`: the points over the parabola
`4 x₀ = 1 - x₁²` whose height differs from `h₀ + (h₁ - h₀) (x₁ + 1) / 2` by at most `1/4`. -/
theorem mem_returnArch_iff (hh : 1 / 2 < |h₀ - h₁|) (μ ν : L) (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (returnArch h₀ h₁ hh μ ν).1.1 ↔ 4 * p.1.1 0 = 1 - p.1.1 1 ^ 2 ∧
      |p.2 - (h₀ + (h₁ - h₀) * ((p.1.1 1 + 1) / 2))| ≤ 1 / 4 := by
  rw [returnArch, arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  constructor
  · rintro ⟨t, ht, e, hp⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    have e0 : p.1.1 0 = t * (1 - t) := by
      rw [e, arch_val_zero, max_eq_left h0]
    have e1 : p.1.1 1 = 2 * t - 1 := by
      rw [e, arch_val_one]
    refine ⟨by rw [e0, e1]; ring, ?_⟩
    have e2 : (p.1.1 1 + 1) / 2 = t := by
      rw [e1]
      ring
    rw [e2]
    exact hp
  · rintro ⟨h1, h2⟩
    have hx : 0 ≤ p.1.1 0 := p.1.2
    have hb := abs_le_one_iff_mul_self_le_one.2 (by nlinarith : p.1.1 1 * p.1.1 1 ≤ 1)
    rw [abs_le] at hb
    have ht : (p.1.1 1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    refine ⟨(p.1.1 1 + 1) / 2, ht, ?_, h2⟩
    refine (eq_arch_iff _ ht _).2 ⟨?_, ?_⟩
    · linear_combination h1 / 4
    · ring

/-- The ends of the trivial arc at the heights `h₀` and `h₁` with a given label: the vertical
segment of half-length `1/4` around the height `h₀` over the boundary point `(0, -1)` if the
label is `μ`, and the one around the height `h₁` over the boundary point `(0, 1)` if the label
is `ν`. -/
theorem mem_returnArch_ends (hh : 1 / 2 < |h₀ - h₁|) (μ ν l : L)
    (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (returnArch h₀ h₁ hh μ ν).1.2 l ↔
      (p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2 - h₀| ≤ 1 / 4) ∧ μ = l ∨
        (p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2 - h₁| ≤ 1 / 4) ∧ ν = l := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have key := mem_bandEnds_verticalBand (arch fun t => 2 * t - 1)
    (fun t => h₀ + (h₁ - h₀) * t) (by norm_num : (0 : ℝ) < 1 / 4) μ ν l p
  simp only [eq_arch_iff _ h0, eq_arch_iff _ h1, mul_zero, add_zero, mul_one, sub_self,
    sub_zero, add_sub_cancel, zero_sub] at key
  have hmem : p ∈ (returnArch h₀ h₁ hh μ ν).1.2 l ↔
      p ∈ bandEnds (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t - 1)
        (fun t => h₀ + (h₁ - h₀) * t) (1 / 4)) (fun _ b => bif b then ν else μ) l := Iff.rfl
  rw [hmem, key]
  norm_num
  tauto

/-- The end of the trivial arc over the boundary point `(0, -1)`, at the height `h₀`. -/
theorem bpt_neg_one_mem_returnArch (hh : 1 / 2 < |h₀ - h₁|) (μ ν : L) :
    (bpt (-1), h₀) ∈ (returnArch h₀ h₁ hh μ ν).1.1 := by
  rw [mem_returnArch_iff]
  simp only [bpt_val_zero, bpt_val_one]
  norm_num

/-- The end of the trivial arc over the boundary point `(0, 1)`, at the height `h₁`. -/
theorem bpt_one_mem_returnArch (hh : 1 / 2 < |h₀ - h₁|) (μ ν : L) :
    (bpt 1, h₁) ∈ (returnArch h₀ h₁ hh μ ν).1.1 := by
  rw [mem_returnArch_iff]
  simp only [bpt_val_zero, bpt_val_one]
  norm_num

/-- Two points of the trivial arc at the heights `h₀` and `h₁` over two boundary points of
which the first comes before the second: the first lies on the end over `(0, 1)`, within `1/4`
of the height `h₁`, and the second on the end over `(0, -1)`, within `1/4` of the height `h₀`. -/
theorem abs_sub_le_of_mem_returnArch (hh : 1 / 2 < |h₀ - h₁|) (μ ν : L)
    {p q : EuclideanHalfSpace 2 × ℝ} (hp : p ∈ (returnArch h₀ h₁ hh μ ν).1.1)
    (hq : q ∈ (returnArch h₀ h₁ hh μ ν).1.1)
    (hpq : BoundaryPrecedes halfPlaneOrientation p.1 q.1) :
    |p.2 - h₁| ≤ 1 / 4 ∧ |q.2 - h₀| ≤ 1 / 4 := by
  have hpq' := hpq
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, -, hxp, hyq⟩ := hpq'
  have hpb : p.1.1 0 = 0 :=
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 (hxp ▸ (hψ.2.2.2 x).2 hx)
  have hqb : q.1.1 0 = 0 :=
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 (hyq ▸ (hψ.2.2.2 y).2 hy)
  rw [eq_bpt hpb, eq_bpt hqb, boundaryPrecedes_bpt_iff] at hpq
  obtain ⟨hp1, hp2⟩ := (mem_returnArch_iff hh μ ν p).1 hp
  obtain ⟨hq1, hq2⟩ := (mem_returnArch_iff hh μ ν q).1 hq
  rw [hpb] at hp1
  rw [hqb] at hq1
  have hp' : (p.1.1 1 - 1) * (p.1.1 1 + 1) = 0 := by linear_combination hp1
  have hq' : (q.1.1 1 - 1) * (q.1.1 1 + 1) = 0 := by linear_combination hq1
  have hpe : p.1.1 1 = 1 := by
    rcases mul_eq_zero.1 hp' with h | h
    · linarith
    · rcases mul_eq_zero.1 hq' with h' | h' <;> linarith
  have hqe : q.1.1 1 = -1 := by
    rcases mul_eq_zero.1 hq' with h | h
    · linarith
    · linarith
  rw [hpe] at hp2
  rw [hqe] at hq2
  constructor
  · convert hp2 using 2
    ring
  · convert hq2 using 2
    ring

/-- **The trivial arc at the heights `h₀` and `h₁` is positively ordered exactly when
`h₁ < h₀`**: the boundary point `(0, 1)` comes first on the boundary line, so the end over it has
to be the lower one. -/
theorem isPositivelyOrdered_returnArch_iff (hh : 1 / 2 < |h₀ - h₁|) (μ ν : ℤˣ) :
    (returnArch h₀ h₁ hh μ ν).IsPositivelyOrdered halfPlaneOrientation ↔ h₁ < h₀ := by
  constructor
  · intro h
    exact h (bpt 1, h₁) (bpt_one_mem_returnArch hh μ ν) (bpt (-1), h₀)
      (bpt_neg_one_mem_returnArch hh μ ν) (boundaryPrecedes_bpt (by norm_num))
  · intro hlt p hp q hq hpq
    obtain ⟨hp2, hq2⟩ := abs_sub_le_of_mem_returnArch hh μ ν hp hq hpq
    rw [abs_le] at hp2 hq2
    have hgap : 1 / 2 < h₀ - h₁ := by rwa [abs_of_pos (by linarith)] at hh
    linarith [hp2.2, hq2.1]

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- **The end weight of the trivial arc at the heights `h₀` and `h₁`** is
`c₀ (μ - ν) sign (h₁ - h₀)`: it changes its sign with the order of the heights of the two
ends. -/
theorem endWeight_returnArch {R : Type*} [CommRing R] (c₀ : R) (hh : 1 / 2 < |h₀ - h₁|)
    (μ ν : ℤˣ) :
    (returnArch h₀ h₁ hh μ ν).endWeight c₀ =
      c₀ * ((((μ : ℤ) : R) - ((ν : ℤ) : R)) * ((SignType.sign (h₁ - h₀) : ℤ) : R)) := by
  rw [StatedTangle.endWeight_eq c₀ isPreconnected_boundary_halfPlane _
    (isTangleParam_returnArch hh) rfl (σ := fun _ b => bif b then ν else μ) rfl,
    EndWeight.weight_succ _ _ _ (fun e => e.1.elim0), EndWeight.weight_zero, mul_one]
  simp [endHeight, endParam, verticalBand_apply]

/-- **The two orders of the heights give different classes.**  In the stated skein module of the
half-plane over the field with nine elements `𝔽₃[i]`, at its unit `i`, the class of the trivial
arc with the states `+` and `-` whose end over `(0, -1)` is the lower one is not the class of
the standard trivial arc with the same states, whose end over `(0, -1)` is the higher one: the
end weight takes the values `2 / i` and `-2 / i` on them. -/
theorem StatedSkein.mk_returnArch_ne :
    StatedSkein.mk halfPlaneOrientation F9 F9.i (returnArch 0 1 (by norm_num) 1 (-1)) ≠
      StatedSkein.mk halfPlaneOrientation F9 F9.i (returnTangle 1 (-1)) := by
  intro h
  have h1 := congrArg (StatedSkein.endWeightFunctional halfPlaneOrientation
    isPreconnected_boundary_halfPlane F9.i F9.three_eq_zero F9.i_sq) h
  rw [StatedSkein.endWeightFunctional_mk, StatedSkein.endWeightFunctional_mk,
    ← returnArch_one_zero, endWeight_returnArch, endWeight_returnArch] at h1
  have h3 : (3 : F9) = 0 := F9.three_eq_zero
  have hu : ((F9.i⁻¹ : F9ˣ) : F9) = 0 := by
    norm_num at h1
    linear_combination h1 - (((F9.i⁻¹ : F9ˣ) : F9)) * h3
  exact (F9.i⁻¹).ne_zero hu

/-- Over the field with nine elements, the class of the standard trivial arc with the states
`+` and `-` is not zero: its end weight is `-2 / i`. -/
theorem StatedSkein.mk_returnTangle_ne_zero :
    StatedSkein.mk halfPlaneOrientation F9 F9.i (returnTangle 1 (-1)) ≠ 0 := by
  intro h
  have h1 := congrArg (StatedSkein.endWeightFunctional halfPlaneOrientation
    isPreconnected_boundary_halfPlane F9.i F9.three_eq_zero F9.i_sq) h
  rw [StatedSkein.endWeightFunctional_mk, map_zero, ← returnArch_one_zero,
    endWeight_returnArch] at h1
  have h3 : (3 : F9) = 0 := F9.three_eq_zero
  norm_num at h1
  have h0 : (1 : F9) = 0 := by linear_combination h3 - h1
  exact one_ne_zero h0

end Skein
