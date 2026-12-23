/-
The right cap of the bigon with the states `-` and `+`.
-/
import Canon.Lemmas.Skein.BigonIsotopies
import Canon.Lemmas.Skein.ReturnArcImage

/-!
# The right cap of the bigon with the states `-` and `+`

The right cap of the bigon (`Skein.Bigon.rightCapTangle`) is a trivial arc at the right edge.
Raised by `1 / 2` it is the image of the standard trivial arc of the half-plane under the chart
`(x₀, x₁) ↦ (1 / (1 + x₀), -8 x₁)`, an embedding of the half-plane into the bigon, so its class
with the state `-` on the higher and the state `+` on the lower end is `-r⁻⁵` times the unit of
the stated skein algebra of the bigon.

## Main statements

* `Skein.Bigon.IsRibbonFamily.height_add_const`,
  `Skein.Bigon.isotopic_ribbonTangle_height_add_const`: raising all the ribbons of a tangle by a
  constant is an isotopy.
* `Skein.Bigon.injective_rightChart`, `Skein.Bigon.injective_leftChart`: the charts of the two
  edges are injective.
* `Skein.Bigon.mk_rightCapTangle_neg_pos`: the value of the right cap.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- A point lies in the image of a set under a map of the base that keeps the heights exactly
when the point lowered by `c` lies in the image of the set under the same map of the base with
the heights lowered by `c`. -/
theorem mem_image_prodMap_sub_iff {S : Type*} (ψ : EuclideanHalfSpace 2 → S) (c : ℝ)
    (A : Set (EuclideanHalfSpace 2 × ℝ)) (q : S × ℝ) :
    (q.1, q.2 - c) ∈ Prod.map ψ (fun h : ℝ => h - c) '' A ↔
      q ∈ Prod.map ψ (id : ℝ → ℝ) '' A := by
  constructor
  · rintro ⟨p, hp, e⟩
    have e1 : ψ p.1 = q.1 := congrArg Prod.fst e
    have e2 : p.2 - c = q.2 - c := congrArg Prod.snd e
    exact ⟨p, hp, Prod.ext e1 (by simpa using e2)⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩

variable {m : ℕ} {L : Type*}

/-- Raising all the ribbons of a tangle by a constant gives the ribbons of a tangle. -/
theorem IsRibbonFamily.height_add_const {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (c : ℝ) : IsRibbonFamily X Y (fun j t => H j t + c) where
  contDiffOn_fst := h.contDiffOn_fst
  contDiffOn_snd := h.contDiffOn_snd
  contDiffOn_height := fun j => (h.contDiffOn_height j).add contDiffOn_const
  mem_Icc := h.mem_Icc
  boundary_iff := h.boundary_iff
  velocity := h.velocity
  separated := by
    intro j j' t ht t' ht' e1 e2
    rw [add_sub_add_right_eq_sub]
    exact h.separated j j' t ht t' ht' e1 e2
  ends_separated := by
    intro j j' t ht t' ht' e1
    rw [add_sub_add_right_eq_sub]
    exact h.ends_separated j j' t ht t' ht' e1

/-- Raising all the ribbons of a tangle by a constant is an isotopy. -/
theorem isotopic_ribbonTangle_height_add_const {X Y H : Fin m → ℝ → ℝ}
    (h : IsRibbonFamily X Y H) (c : ℝ) (σ : Fin m → Bool → L) :
    (ribbonTangle X Y H h σ).IsotopicB
      (ribbonTangle X Y (fun j t => H j t + c) (h.height_add_const c) σ) := by
  refine isotopic_ribbonTangle_of_eq (X := fun _ => X) (Y := fun _ => Y)
    (H := fun u j t => H j t + u * c)
    (fun j => (h.contDiffOn_fst j).comp contDiff_snd.contDiffOn fun p hp => hp.2)
    (fun j => (h.contDiffOn_snd j).comp contDiff_snd.contDiffOn fun p hp => hp.2)
    (fun j => ((h.contDiffOn_height j).comp contDiff_snd.contDiffOn fun p hp => hp.2).add
      (contDiff_fst.mul contDiff_const).contDiffOn)
    (fun u _ => h.height_add_const (u * c)) h (h.height_add_const c) rfl rfl ?_ rfl rfl ?_ σ
  · funext j t
    simp
  · funext j t
    simp

/-- The charts `(x₀, x₁) ↦ (1 / (1 + x₀), b - a x₁)` of the right edge of the bigon, `a ≠ 0`,
are injective. -/
theorem injective_rightChart {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Function.Injective (rightChart a b) := by
  have hpos : ∀ x : EuclideanHalfSpace 2, 0 < 1 + x.1 0 := fun x => by
    have := x.2
    linarith
  intro x y h
  have h0 : 1 / (1 + x.1 0) = 1 / (1 + y.1 0) := by
    rw [← rightChart_fst_coe a b x, ← rightChart_fst_coe a b y, h]
  have h1 : b - a * x.1 1 = b - a * y.1 1 := congrArg Prod.snd h
  have h0' : x.1 0 = y.1 0 := by
    rw [div_eq_div_iff (hpos x).ne' (hpos y).ne'] at h0
    linarith
  have h1' : x.1 1 = y.1 1 := mul_left_cancel₀ ha (sub_right_injective h1)
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0'
  · exact h1'

/-- The charts `(x₀, x₁) ↦ (x₀ / (1 + x₀), a x₁ + b)` of the left edge of the bigon, `a ≠ 0`,
are injective. -/
theorem injective_leftChart {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Function.Injective (leftChart a b) := by
  have hpos : ∀ x : EuclideanHalfSpace 2, 0 < 1 + x.1 0 := fun x => by
    have := x.2
    linarith
  intro x y h
  have h0 : x.1 0 / (1 + x.1 0) = y.1 0 / (1 + y.1 0) := by
    rw [← leftChart_fst_coe a b x, ← leftChart_fst_coe a b y, h]
  have h1 : a * x.1 1 + b = a * y.1 1 + b := congrArg Prod.snd h
  have h0' : x.1 0 = y.1 0 := by
    rw [div_eq_div_iff (hpos x).ne' (hpos y).ne'] at h0
    linarith
  have h1' : x.1 1 = y.1 1 := mul_left_cancel₀ ha (add_right_cancel h1)
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0'
  · exact h1'

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The right cap with the states `-` and `+`.**  In the stated skein algebra of the bigon
the class of the right cap with the state `-` on its higher and the state `+` on its lower end
is `-r⁻⁵`, that is `-q^(-5/2)`. -/
theorem mk_rightCapTangle_neg_pos (τ : Bool → ℤˣ) (h1 : τ true = -1) (h0 : τ false = 1) :
    StatedSkein.mk orientation R r (rightCapTangle τ) =
      -((((r ^ 5)⁻¹ : Rˣ) : R) • (1 : StatedSkein orientation R r)) := by
  have hiso := isotopic_ribbonTangle_height_add_const (isRibbonFamily_cap.comp_injective
    (e := fun _ : Fin 1 => (1 : Fin 2)) (Function.injective_of_subsingleton _)) (1 / 2)
    (fun _ : Fin 1 => τ)
  have hψ : IsOrientedHalfDisc orientation (rightChart 8 0) :=
    isOrientedHalfDisc_rightChart (by norm_num) 0
  rw [rightCapTangle, StatedSkein.mk_eq_of_isotopic hiso, StatedSkein.one_def]
  refine StatedSkein.mk_image_returnArc_neg_pos R r hψ (injective_rightChart (by norm_num) 0)
    ?_ ?_
  · ext q
    rw [mem_ribbonTangle_bands, ← mem_image_prodMap_sub_iff _ (1 / 2),
      mem_image_rightChart_returnArc]
    have e : ∀ t : ℝ, q.2 - 1 / 2 - capH 1 t = q.2 - (capH 1 t + 1 / 2) := fun t => by ring
    constructor
    · rintro ⟨-, t, ht, e1, e2, e3⟩
      refine ⟨t, ht, e1, e2, ?_⟩
      show |q.2 - 1 / 2 - capH 1 t| ≤ 1 / 4
      rw [e]
      exact e3
    · rintro ⟨t, ht, e1, e2, e3⟩
      refine ⟨0, t, ht, e1, e2, ?_⟩
      have e3' : |q.2 - 1 / 2 - capH 1 t| ≤ 1 / 4 := e3
      rw [e] at e3'
      exact e3'
  · funext l
    ext q
    rw [mem_ribbonTangle_ends]
    simp only [addEnds, mem_union, mem_ofPred_eq, mem_empty_iff_false, false_or]
    rw [← mem_image_prodMap_sub_iff _ (1 / 2) upperEnd,
      ← mem_image_prodMap_sub_iff _ (1 / 2) lowerEnd, mem_image_rightChart_upperEnd,
      mem_image_rightChart_lowerEnd, h0, h1]
    have ea : q.2 - 1 / 2 - 1 / 2 = q.2 - 1 := by ring
    have eb : q.2 - 1 / 2 + 1 / 2 = q.2 := by ring
    have ec : q.2 - (capH 1 0 + 1 / 2) = q.2 := by
      rw [capH_one]
      ring
    have ed : q.2 - (capH 1 1 + 1 / 2) = q.2 - 1 := by
      rw [capH_one]
      ring
    have ex0 : capX 1 0 = 1 := by
      rw [capX_one]
      norm_num
    have ex1 : capX 1 1 = 1 := by
      rw [capX_one]
      norm_num
    have ey0 : capY 1 0 = -8 := by
      rw [capY_apply]
      norm_num
    have ey1 : capY 1 1 = 8 := by
      rw [capY_apply]
      norm_num
    show (∃ j : Fin 1, (1 = l ∧ (q.1.1 : ℝ) = capX 1 0 ∧ q.1.2 = capY 1 0 ∧
        |q.2 - (capH 1 0 + 1 / 2)| ≤ 1 / 4) ∨
      (-1 = l ∧ (q.1.1 : ℝ) = capX 1 1 ∧ q.1.2 = capY 1 1 ∧
        |q.2 - (capH 1 1 + 1 / 2)| ≤ 1 / 4)) ↔
      ((q.1.1 : ℝ) = 1 ∧ q.1.2 = 8 ∧ |q.2 - 1 / 2 - 1 / 2| ≤ 1 / 4) ∧ -1 = l ∨
        ((q.1.1 : ℝ) = 1 ∧ q.1.2 = -8 ∧ |q.2 - 1 / 2 + 1 / 2| ≤ 1 / 4) ∧ 1 = l
    rw [ea, eb, ec, ed, ex0, ex1, ey0, ey1]
    constructor
    · rintro ⟨-, h | h⟩
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩
    · rintro (h | h)
      · exact ⟨0, Or.inr ⟨h.2, h.1⟩⟩
      · exact ⟨0, Or.inl ⟨h.2, h.1⟩⟩

end Bigon

end Skein
