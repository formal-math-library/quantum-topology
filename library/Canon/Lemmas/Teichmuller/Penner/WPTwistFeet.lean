/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsSeams
import Canon.Lemmas.Teichmuller.Penner.WPAssembly
import Canon.Lemmas.Teichmuller.Penner.WPAxesGlue
import Canon.Lemmas.Teichmuller.Penner.WPSeamGlue

/-!
# Twist values and the feet of deck elements

In the frame of the axis of a deck element the foot of another one is `½ log |b / c|`.  So if in
the frames of the axes of a pants system the seam feet on the two sides of a curve are the
translates of the feet of two deck elements by half periods, the twist values are the differences
of the two feet up to multiples of half the length.

## Main statements

* `Teichmuller.Penner.axisLength_eq_of_frame`: the length in a frame.
* `Teichmuller.Penner.twistCoord_eq_of_frame`: the twist coordinate in a frame.
* `Teichmuller.Penner.mem_twistValues_iff_twistCoord`: **the twist values**.
-/

open UpperHalfPlane Topology Filter Set Matrix
open FareySet FareySet.IdealTriangulation FareySet.Developing
open scoped MatrixGroups

noncomputable section

namespace Teichmuller.Penner

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : FareySet.IdealTriangulation G p cusp ι}
  {B : BaseFace T} {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  (hdet : ∀ g y, (ρ g y).det = 1)
  (hsgn : ∀ g c, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • c) = s • (ρ g y *ᵥ logVec T B y c))
  {y : ι → ℝ} {a : G} {g : SL(2, ℝ)} {t : ℝ} (ht : 0 < t)
  (hg : ∀ w : ℍ, HSMul.hSMul (α := SL(2, ℝ)) ⟨ρ a y, hdet a y⟩ (g • w) = g • dil t • w)

include hdet ht hg

omit [Group G] in
/-- The length of an element in its frame. -/
theorem axisLength_eq_of_frame : axisLength ρ a y = 2 * t := by
  rw [axisLength]
  exact congrArg (2 * ·) (arcosh_trace_of_frame ht.le hg)

omit [Group G] in
/-- The generator of an element in its frame. -/
theorem axisMat_eq_of_frame : axisMat (ρ a y) =
    (g : Matrix (Fin 2) (Fin 2) ℝ) * !![(1 / 2 : ℝ), 0; 0, -(1 / 2)] *
      (g : Matrix (Fin 2) (Fin 2) ℝ).adjugate :=
  axisMat_of_frame ht hg

include hsgn

/-- The coordinates of a cusp in the frame do not vanish. -/
theorem cusp_coord_ne_zero (hyp : ∀ y, 2 < |ρ a y 0 0 + ρ a y 1 1|) (b : C) :
    ((g : Matrix (Fin 2) (Fin 2) ℝ).adjugate *ᵥ logVec T B y b) 0 ≠ 0 ∧
      ((g : Matrix (Fin 2) (Fin 2) ℝ).adjugate *ᵥ logVec T B y b) 1 ≠ 0 := by
  have h := axisForm_ne_zero (T := T) (B := B) hdet hsgn hyp y b
  rw [axisMat_eq_of_frame hdet ht hg, ← mulVec_adjugate_mulVec g.det_coe (logVec T B y b),
    axisForm_frame g.det_coe, neg_ne_zero] at h
  exact mul_ne_zero_iff.1 h

/-- In the frame the twist coordinate is the difference of the logarithms of the two feet. -/
theorem twistCoord_eq_of_frame (hyp : ∀ y, 2 < |ρ a y 0 0 + ρ a y 1 1|) (b : C) {hl hr : G}
    (hne : ∀ h ∈ ({hl, hr} : Set G),
      ((g : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ h y * g) 0 1 ≠ 0 ∧
        ((g : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ h y * g) 1 0 ≠ 0) :
    twistCoord T B ρ a b hl hr y =
      Real.log |((g : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ hl y * g) 0 1 /
        ((g : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ hl y * g) 1 0| / 2 -
      Real.log |((g : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ hr y * g) 0 1 /
        ((g : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ hr y * g) 1 0| / 2 := by
  obtain ⟨hw0, hw1⟩ := cusp_coord_ne_zero (T := T) (B := B) hdet hsgn ht hg hyp b
  rw [twistCoord, footCoord_of_frame g.det_coe (axisMat_eq_of_frame hdet ht hg) hw0 hw1
      (hne hl (by simp)).1 (hne hl (by simp)).2,
    footCoord_of_frame g.det_coe (axisMat_eq_of_frame hdet ht hg) hw0 hw1
      (hne hr (by simp)).1 (hne hr (by simp)).2,
    abs_div, abs_div, Real.log_div (abs_ne_zero.2 (hne hl (by simp)).1)
      (abs_ne_zero.2 (hne hl (by simp)).2),
    Real.log_div (abs_ne_zero.2 (hne hr (by simp)).1) (abs_ne_zero.2 (hne hr (by simp)).2)]
  ring

omit hg ht

/-- **The twist values.**  If in frames `g k` of the axes the seam feet on each side of the axis of
`γ i` are those of deck elements up to half periods, the twist values are the differences of their
feet up to half lengths. -/
theorem mem_twistValues_iff_twistCoord [Fintype ι] {Sbar : Type*} [TopologicalSpace Sbar]
    {j : S → Sbar} {g₀ k₀ n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} {F K κ : Type*} {T₁ : Surface.IdealTriangulation S F K}
    {c : κ → C(Circle, S)} (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (ε : F ≃ Fin n) (hε : ∀ f z, T₁.faceMap f z = T₀.faceMap (ε f) z)
    {Φ : E ≃ₜ ℍ} {x : DecoratedSpace j}
    (hx : IsVectorModel T j (pennerVec T (fun i => Real.exp (y i)) B) Φ x)
    {γ : κ → G} (hyp : ∀ k y, 2 < |ρ (γ k) y 0 0 + ρ (γ k) y 1 1|)
    (hlift : ∀ k, ∃ l : C(ℝ, E), (∀ s : ℝ, p (l s) = c k (Circle.exp (2 * Real.pi * s))) ∧
      γ k • l 0 = l 1)
    {g : κ → SL(2, ℝ)} {t : κ → ℝ} (ht : ∀ k, 0 < t k)
    (hg : ∀ k (w : ℍ),
      HSMul.hSMul (α := SL(2, ℝ)) ⟨ρ (γ k) y, hdet (γ k) y⟩ (g k • w) = g k • dil (t k) • w)
    (i : κ) (b : C) {hl hr : G}
    (hne : ∀ h ∈ ({hl, hr} : Set G),
      ((g i : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ h y * g i) 0 1 ≠ 0 ∧
        ((g i : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ h y * g i) 1 0 ≠ 0)
    (hright : ∀ R, IsSeamFoot j (fun z => p (Φ.symm (g i • z)))
        (⋃ k, range fun r => p (Φ.symm (g k • radialPoint r 0))) 1 R ↔
      ∃ m : ℤ, Real.log R =
        Real.log |((g i : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ hr y * g i) 0 1 /
          ((g i : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ hr y * g i) 1 0| / 2 + m * t i)
    (hleft : ∀ R, IsSeamFoot j (fun z => p (Φ.symm (g i • z)))
        (⋃ k, range fun r => p (Φ.symm (g k • radialPoint r 0))) (-1) R ↔
      ∃ m : ℤ, Real.log R =
        Real.log |((g i : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ hl y * g i) 0 1 /
          ((g i : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ hl y * g i) 1 0| / 2 + m * t i)
    (τ : ℝ) :
    τ ∈ twistValues j T₁ c i x.forget ↔
      ∃ m : ℤ, τ = twistCoord T B ρ (γ i) b hl hr y + m * (axisLength ρ (γ i) y / 2) := by
  obtain ⟨Δ, hΔ, hmem⟩ := exists_isUniformization_developed T Φ hx.map_smul hx.exists_matrix
  have hu : ∀ a b c, sbtw a c b → 0 < vecDet3 (pennerVec T (fun i => Real.exp (y i)) B a)
      (pennerVec T (fun i => Real.exp (y i)) B c) (pennerVec T (fun i => Real.exp (y i)) B b) :=
    fun a b c h => vecDet3_pos_of_sbtw
      (fun a b c he hc => vecDet3_pennerVec_pos T (fun i => Real.exp_pos (y i)) B he hc) h
  choose l hl' hγ using hlift
  have hkey := hx.mem_twistValues_iff hS hu hπ hL ε hε hΔ
    (l := fun k => ⟨fun s => Φ (l k s), Φ.continuous.comp (l k).continuous⟩)
    (fun k s => by simpa using hl' k s) (M := fun k => ⟨ρ (γ k) y, hdet (γ k) y⟩) (g := g)
    (fun k => (hmem _).2 ⟨γ k, mobVec_holonomy hdet hsgn (γ k) y⟩)
    (fun k => by
      show HSMul.hSMul (α := SL(2, ℝ)) _ (Φ (l k 0)) = Φ (l k 1)
      rw [← hγ k, holonomy_smul_eq hdet hsgn hx])
    (L := fun k => 2 * t k) (fun k => mul_pos two_pos (ht k))
    (fun k z => by rw [hg, mul_div_cancel_left₀ _ two_ne_zero]) i τ
  rw [hkey, twistCoord_eq_of_frame hdet hsgn (ht i) (hg i) (hyp i) b hne,
    axisLength_eq_of_frame hdet (ht i) (hg i)]
  constructor
  · rintro ⟨Rr, Rl, h1, h2, rfl⟩
    obtain ⟨m, hm⟩ := (hright Rr).1 h1
    obtain ⟨m', hm'⟩ := (hleft Rl).1 h2
    exact ⟨m' - m, by rw [hm, hm']; push_cast; ring⟩
  · rintro ⟨m, rfl⟩
    refine ⟨⟨Real.exp _, Real.exp_pos _⟩, ⟨Real.exp _, Real.exp_pos _⟩,
      (hright _).2 ⟨0, Real.log_exp _⟩, (hleft _).2 ⟨m, Real.log_exp _⟩, ?_⟩
    simp only [Real.log_exp]
    push_cast
    ring

end Teichmuller.Penner
