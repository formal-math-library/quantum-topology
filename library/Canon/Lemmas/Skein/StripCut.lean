/-
Cutting the arc across the strip along the middle line.
-/
import Canon.Skein.TangleLift
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.StripGluing
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The lifts of the arc across the strip to the two halves of the strip

The strip `[0, 1] × ℝ` is cut along its middle line into two strips, by the maps
`Skein.stripLeft` and `Skein.stripRight` onto its two halves.  The arc across the strip is
vertically transverse to the middle line, and its lifts to the two halves are the pairs of half
arcs that keep the labels of its two ends and carry a common label at the two new ends, over the
middle line: there is one lift for each label.

## Main results

* `Skein.stripTangle_isVerticallyTransverse`: the arc across the strip is vertically transverse
  to every line `x = x₀` with `0 < x₀ < 1`.
* `Skein.stripHalves_image_connectedComponentIn`,
  `Skein.stripTangle_isVerticallyTransverse_cut`: the cuts of the two halves are the middle
  line, and the arc is vertically transverse to them.
* `Skein.isFaceLift_stripHalves_iff`: the lifts of the arc to the two halves.
* `Skein.finsum_isFaceLift_stripHalves`: a sum over the lifts of the arc is a sum over the
  labels.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {L : Type*} {h₀ h₁ r : ℝ}

/-- **The arc across the strip crosses the vertical lines.**  The arc across the strip
`[0, 1] × ℝ` over the path `t ↦ (t, 0)` is vertically transverse to the line `x = x₀`, for
`0 < x₀ < 1`: its path crosses the line once, with velocity `1` in the direction of `x`, and its
band is vertical. -/
theorem stripTangle_isVerticallyTransverse {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (ε₀ ε₁ : ℤˣ) :
    (stripTangle h₀ h₁ r hr ε₀ ε₁).IsVerticallyTransverse {z | (z.1 : ℝ) = x₀} := by
  refine ⟨0, 1, fun i => i.elim0,
    fun _ => verticalBand stripPath (fun t => h₀ + (h₁ - h₀) * t) r,
    fun _ b => bif b then ε₁ else ε₀, isTangleParam_stripPath hr _, rfl, fun i => i.elim0, ?_, ?_⟩
  · intro j p hp hc
    have hp1 : p.1 = x₀ := by
      have e : ((stripPath p.1).1 : ℝ) = x₀ := hc
      rwa [stripPath_fst_coe hp.1] at e
    refine ⟨fun s _ => rfl, fun s _ s' _ hss' => ?_, univ, Filter.univ_mem,
      fun z => (z.1 : ℝ) - x₀, ?_, ?_, 1, one_ne_zero, ?_⟩
    · simp only [verticalBand_apply]
      nlinarith
    · exact ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).sub contMDiff_const).contMDiffOn
    · ext z
      simp [sub_eq_zero]
    · have hev : ∀ᶠ t in 𝓝 p.1, ((fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ) - x₀) ∘
          fun t => (verticalBand stripPath (fun t => h₀ + (h₁ - h₀) * t) r (t, p.2)).1) t =
            t - x₀ := by
        rw [hp1]
        filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with t ht
        simp only [Function.comp_apply, verticalBand_apply,
          stripPath_fst_coe ⟨ht.1.le, ht.2.le⟩]
      exact ((hasDerivAt_id _).sub_const _).congr_of_eventuallyEq hev
  · intro p hp q hq hpc hqc hh
    rw [mem_stripTangle_bands] at hp hq
    exact Prod.ext (Prod.ext (Subtype.ext ((show (p.1.1 : ℝ) = x₀ from hpc).trans
      (show (q.1.1 : ℝ) = x₀ from hqc).symm)) (hp.1.trans hq.1.symm)) hh

/-- **The cut of the two halves of the strip.**  A boundary line of the strip which one of the
maps onto the two halves does not send to the boundary is sent to the middle line `x = 1 / 2`:
it is the line `x = 1` for the left half and the line `x = 0` for the right half. -/
theorem stripHalves_image_connectedComponentIn (f : Bool) {x : Icc (0 : ℝ) 1 × ℝ}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (hf : (bif f then stripRight else stripLeft) x ∉
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) :
    (bif f then stripRight else stripLeft) ''
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x =
        {z | (z.1 : ℝ) = 1 / 2} := by
  rw [connectedComponentIn_boundary_strip hx]
  have hx' := (mem_boundary_strip_iff x).1 hx
  cases f
  · have h1 : (x.1 : ℝ) = 1 := hx'.resolve_left fun h => hf ((stripLeft_mem_boundary_iff x).2 h)
    rw [h1]
    exact stripLeft_image_line_one
  · have h0 : (x.1 : ℝ) = 0 := hx'.resolve_right fun h => hf ((stripRight_mem_boundary_iff x).2 h)
    rw [h0]
    exact stripRight_image_line_zero

/-- The arc across the strip is vertically transverse to the cuts of the two halves of the
strip. -/
theorem stripTangle_isVerticallyTransverse_cut (hr : 0 < r) (ε₀ ε₁ : ℤˣ) (f : Bool)
    {x : Icc (0 : ℝ) 1 × ℝ} (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (hf : (bif f then stripRight else stripLeft) x ∉
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) :
    (stripTangle h₀ h₁ r hr ε₀ ε₁).IsVerticallyTransverse
      ((bif f then stripRight else stripLeft) ''
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x) := by
  rw [stripHalves_image_connectedComponentIn f hx hf]
  exact stripTangle_isVerticallyTransverse ⟨by norm_num, by norm_num⟩ hr ε₀ ε₁

/-- **The lifts of the arc across the strip.**  A pair of stated tangles of the two halves of
the strip is a lift of the arc across the strip, from height `h₀` with label `ε₀` to height `h₁`
with label `ε₁`, exactly when for some label `μ` it consists of the arc across the left half
from `h₀` with label `ε₀` to the middle height with label `μ`, and of the arc across the right
half from the middle height with label `μ` to `h₁` with label `ε₁`. -/
theorem isFaceLift_stripHalves_iff (hr : 0 < r) (ε₀ ε₁ : L)
    (T₀ : Bool → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) :
    StatedTangle.IsFaceLift (fun i : Bool => bif i then stripRight else stripLeft)
        (stripTangle h₀ h₁ r hr ε₀ ε₁) T₀ ↔
      ∃ μ : L, T₀ = fun i => bif i then stripTangle ((h₀ + h₁) / 2) h₁ r hr μ ε₁
        else stripTangle h₀ ((h₀ + h₁) / 2) r hr ε₀ μ := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨δ₀, μ, hL⟩ := exists_eq_stripTangle_of_bands_eq hr ε₀ ε₀ (T₀ false)
      ((h1 false).trans (stripTangle_bands_left hr ε₀ ε₁ ε₀ ε₀).symm)
    obtain ⟨μ', δ₁, hR⟩ := exists_eq_stripTangle_of_bands_eq hr ε₁ ε₁ (T₀ true)
      ((h1 true).trans (stripTangle_bands_right hr ε₀ ε₁ ε₁ ε₁).symm)
    have e0 : δ₀ = ε₀ := by
      have hp : stripLeft ((⟨0, z0⟩, 0) : Icc (0 : ℝ) 1 × ℝ) ∈
          ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
        (stripLeft_mem_boundary_iff _).2 rfl
      have hm : (((⟨0, z0⟩, 0), h₀) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ (T₀ false).1.2 δ₀ := by
        rw [hL]
        exact (mem_stripTangle_ends hr δ₀ μ δ₀ _).2 ⟨rfl, Or.inl ⟨rfl, rfl, by simp [hr.le]⟩⟩
      have hm' := (h2 false δ₀ ((⟨0, z0⟩, 0), h₀) hp).1 hm
      rw [mem_stripTangle_ends] at hm'
      rcases hm'.2 with ⟨e, -, -⟩ | ⟨-, e, -⟩
      · exact e.symm
      · simp [stripLeft] at e
    have e1 : δ₁ = ε₁ := by
      have hp : stripRight ((⟨1, z1⟩, 0) : Icc (0 : ℝ) 1 × ℝ) ∈
          ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
        (stripRight_mem_boundary_iff _).2 rfl
      have hm : (((⟨1, z1⟩, 0), h₁) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ (T₀ true).1.2 δ₁ := by
        rw [hR]
        exact (mem_stripTangle_ends hr μ' δ₁ δ₁ _).2 ⟨rfl, Or.inr ⟨rfl, rfl, by simp [hr.le]⟩⟩
      have hm' := (h2 true δ₁ ((⟨1, z1⟩, 0), h₁) hp).1 hm
      rw [mem_stripTangle_ends] at hm'
      rcases hm'.2 with ⟨-, e, -⟩ | ⟨e, -, -⟩
      · simp [stripRight] at e
      · exact e.symm
    have e2 : μ = μ' := by
      have e : stripLeft ((⟨1, z1⟩, 0) : Icc (0 : ℝ) 1 × ℝ) =
          stripRight ((⟨0, z0⟩, 0) : Icc (0 : ℝ) 1 × ℝ) :=
        (stripLeft_eq_stripRight_iff _ _).2 ⟨rfl, rfl, rfl⟩
      have hm : (((⟨1, z1⟩, 0), (h₀ + h₁) / 2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
          (T₀ false).1.2 μ := by
        rw [hL]
        exact (mem_stripTangle_ends hr δ₀ μ μ _).2 ⟨rfl, Or.inr ⟨rfl, rfl, by simp [hr.le]⟩⟩
      have hm' := (h3 false true μ ((⟨1, z1⟩, 0), (h₀ + h₁) / 2)
        ((⟨0, z0⟩, 0), (h₀ + h₁) / 2) e rfl).1 hm
      rw [hR, mem_stripTangle_ends] at hm'
      rcases hm'.2 with ⟨e, -, -⟩ | ⟨-, e, -⟩
      · exact e.symm
      · simp at e
    refine ⟨μ, funext fun i => ?_⟩
    cases i
    · rw [hL, e0]
      rfl
    · rw [hR, e1, e2]
      rfl
  · rintro ⟨μ, rfl⟩
    refine ⟨fun f => ?_, fun f l p hp => ?_, fun f g l p q hpq hh => ?_⟩
    · cases f
      · exact stripTangle_bands_left hr ε₀ ε₁ ε₀ μ
      · exact stripTangle_bands_right hr ε₀ ε₁ μ ε₁
    · cases f
      · exact stripTangle_ends_left hr ε₀ ε₁ μ l p ((stripLeft_mem_boundary_iff p.1).1 hp)
      · exact stripTangle_ends_right hr ε₀ ε₁ μ l p ((stripRight_mem_boundary_iff p.1).1 hp)
    · cases f <;> cases g
      · have e : p = q := Prod.ext (injective_stripLeft hpq) hh
        rw [e]
      · exact stripTangle_ends_middle hr ε₀ μ ε₁ l p q hpq hh
      · exact (stripTangle_ends_middle hr ε₀ μ ε₁ l q p hpq.symm hh.symm).symm
      · have e : p = q := Prod.ext (injective_stripRight hpq) hh
        rw [e]

/-- **A sum over the lifts of the arc across the strip** to the two halves of the strip is a sum
over the labels: the lifts are the pairs of half arcs with a common label `μ` at the middle
line, one for each label. -/
theorem finsum_isFaceLift_stripHalves [Fintype L] {M : Type*} [AddCommMonoid M] (hr : 0 < r)
    (ε₀ ε₁ : L)
    (g : (Bool → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) → M) :
    ∑ᶠ (T₀ : Bool → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L)
        (_ : StatedTangle.IsFaceLift (fun i : Bool => bif i then stripRight else stripLeft)
          (stripTangle h₀ h₁ r hr ε₀ ε₁) T₀), g T₀ =
      ∑ μ : L, g fun i => bif i then stripTangle ((h₀ + h₁) / 2) h₁ r hr μ ε₁
        else stripTangle h₀ ((h₀ + h₁) / 2) r hr ε₀ μ := by
  have hinj : Function.Injective fun (μ : L) (i : Bool) =>
      bif i then stripTangle ((h₀ + h₁) / 2) h₁ r hr μ ε₁
        else stripTangle h₀ ((h₀ + h₁) / 2) r hr ε₀ μ := by
    intro μ μ' h
    exact ((stripTangle_eq_stripTangle_iff hr ε₀ μ ε₀ μ').1 (congrFun h false)).2
  have hset : {T₀ | StatedTangle.IsFaceLift (fun i : Bool => bif i then stripRight else stripLeft)
      (stripTangle h₀ h₁ r hr ε₀ ε₁) T₀} = range fun (μ : L) (i : Bool) =>
        bif i then stripTangle ((h₀ + h₁) / 2) h₁ r hr μ ε₁
          else stripTangle h₀ ((h₀ + h₁) / 2) r hr ε₀ μ := by
    ext T₀
    rw [mem_ofPred_eq, isFaceLift_stripHalves_iff]
    exact ⟨fun ⟨μ, h⟩ => ⟨μ, h.symm⟩, fun ⟨μ, h⟩ => ⟨μ, h.symm⟩⟩
  rw [← finsum_eq_sum_of_fintype, ← finsum_mem_range hinj, ← hset]
  rfl

end Skein
