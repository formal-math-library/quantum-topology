import Canon.Lemmas.RefinedNotions.StringNet.CrossArms
import Canon.Lemmas.RefinedNotions.StringNet.CrossingColour

/-!
# A crossing and a turn on a vertical strand

On a vertical strand through an annulus there are a vertex where its direction turns and a vertex
where a horizontal circle crosses it. The value of a rectangle that contains both is the same
whichever of them is above.

## Main results

* `RefinedNotions.StringNet.hasValue_turn_crossing`: the crossing is above the turn.
* `RefinedNotions.StringNet.hasValue_crossing_turn`: the crossing is below the turn.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory ExactPairing Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe t v u

/-- The vertical line in a rectangle. -/
theorem re_eq_half_of_patch {a b h : ℝ} {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1)
    (e : patch (1 / 4) (3 / 4) a b z = proj ⟨1 / 2, h⟩) :
    z.re = 1 / 2 ∧ a + (b - a) * z.im = h := by
  rw [patch_apply] at e
  obtain ⟨⟨m, hm⟩, h⟩ := proj_eq_iff.1 e
  simp only at hm h
  have h1 : (-1 : ℝ) < m := by linarith [hz.1]
  have h2 : (m : ℝ) < 1 := by linarith [hz.2]
  norm_cast at h1 h2
  obtain rfl : m = 0 := by omega
  rw [Int.cast_zero] at hm
  exact ⟨by linarith, h⟩

/-- The vertical line above and below a point. -/
theorem mem_crossArm_vertical (y h : ℝ) :
    proj ⟨1 / 2, h⟩ ∈ crossArm y 0 ∨ proj ⟨1 / 2, h⟩ ∈ crossArm y 2 :=
  (le_total y h).imp (fun h' => ⟨_, ⟨rfl, h'⟩, rfl⟩) fun h' => ⟨_, ⟨rfl, h'⟩, rfl⟩

/-- The horizontal circle on the left and on the right of a point. -/
theorem mem_crossArm_horizontal {r y : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    proj ⟨r, y⟩ ∈ crossArm y 1 ∨ proj ⟨r, y⟩ ∈ crossArm y 3 :=
  (le_total r (1 / 2)).imp (fun h' => ⟨_, ⟨⟨hr.1, h'⟩, rfl⟩, rfl⟩)
    fun h' => ⟨_, ⟨⟨h', hr.2⟩, rfl⟩, rfl⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {τ : SurfaceOrientation T} {φ : Cylinder → T} {X B : C}

section Box

variable (hφ : IsSurfaceEmbedding orientation τ φ) (G : ColouredGraph C τ univ) {a b c e p q : ℝ}
  (hab : a < b) (hs : ∀ y : Cylinder, y.2 ∈ Icc a b → φ y ∈ G.support →
    y = proj ⟨1 / 2, y.2⟩ ∨ y.2 = a + (b - a) * q)
  (hv : ∀ w, ∀ y : Cylinder, y.2 ∈ Icc a b → G.vertex w = φ y →
    y = proj ⟨1 / 2, a + (b - a) * p⟩ ∨ y = proj ⟨1 / 2, a + (b - a) * q⟩)

include hφ hab hs hv

/-- The value of the turn. -/
theorem hasValue_turn (hc : 0 ≤ c) (he : e ≤ 1) (hp : p ∈ Ioo c e) (hq : q ∉ Icc c e)
    (H : HasNode G.toGraphData (φ (proj ⟨1 / 2, a + (b - a) * p⟩))
      ([0, 2].map fun i => φ '' crossArm (a + (b - a) * p) i) [(X, false), ((Xᘁ : C), false)]
      (turnOn ((Xᘁ : C), true))) :
    HasValue G.toGraphData (φ ∘ patch (1 / 4) (3 / 4) a b) (Icc 0 1 ×ℂ Icc c e)
      [⟨⟨1 / 2, e⟩, (X, false)⟩, ⟨⟨1 / 2, c⟩, ((Xᘁ : C), false)⟩] (turnOn ((Xᘁ : C), true)) := by
  have hba := sub_pos.2 hab
  have hI : ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc c e, a + (b - a) * z.im ∈ Icc a b := fun z hz => by
    have h1 : c ≤ z.im := hz.2.1
    have h2 : z.im ≤ e := hz.2.2
    constructor <;> nlinarith
  refine HasNode.hasValue_box hφ G hab hc hp.1 hp.2 he rfl H (fun w z hz h => ?_) fun z hz h => ?_
  · have h1 := hI z hz
    rcases hv w _ (by rw [patch_apply]; exact h1) h with e' | e'
    · obtain ⟨h2, h3⟩ := re_eq_half_of_patch hz.1 e'
      exact Complex.ext h2 (mul_left_cancel₀ hba.ne' (add_left_cancel h3))
    · obtain ⟨-, h3⟩ := re_eq_half_of_patch hz.1 e'
      exact (hq (mul_left_cancel₀ hba.ne' (add_left_cancel h3) ▸ hz.2)).elim
  · rcases hs _ (by rw [patch_apply]; exact hI z hz) h with e' | e'
    · rw [e']
      simpa using mem_crossArm_vertical _ _
    · rw [patch_apply] at e'
      exact (hq (mul_left_cancel₀ hba.ne' (add_left_cancel (show a + (b - a) * z.im = _ from e')) ▸
        hz.2)).elim

/-- The value of the crossing. -/
theorem hasValue_cross (hc : 0 ≤ c) (he : e ≤ 1) (hq : q ∈ Ioo c e) (hp : p ∉ Icc c e)
    {l : List (Fin 4)} {L : List (Leg C)} (hL : L.map Leg.point = l.map (armEnd c e q))
    (hl : ∀ i, i ∈ l) {x : 𝟙_ C ⟶ legsObj L}
    (H : HasNode G.toGraphData (φ (proj ⟨1 / 2, a + (b - a) * q⟩))
      (l.map fun i => φ '' crossArm (a + (b - a) * q) i) (L.map Leg.colour) x) :
    HasValue G.toGraphData (φ ∘ patch (1 / 4) (3 / 4) a b) (Icc 0 1 ×ℂ Icc c e) L x := by
  have hba := sub_pos.2 hab
  have hI : ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc c e, a + (b - a) * z.im ∈ Icc a b := fun z hz => by
    have h1 : c ≤ z.im := hz.2.1
    have h2 : z.im ≤ e := hz.2.2
    constructor <;> nlinarith
  refine HasNode.hasValue_box hφ G hab hc hq.1 hq.2 he hL H (fun w z hz h => ?_) fun z hz h => ?_
  · have h1 := hI z hz
    rcases hv w _ (by rw [patch_apply]; exact h1) h with e' | e'
    · obtain ⟨-, h3⟩ := re_eq_half_of_patch hz.1 e'
      exact (hp (mul_left_cancel₀ hba.ne' (add_left_cancel h3) ▸ hz.2)).elim
    · obtain ⟨h2, h3⟩ := re_eq_half_of_patch hz.1 e'
      exact Complex.ext h2 (mul_left_cancel₀ hba.ne' (add_left_cancel h3))
  · rcases hs _ (by rw [patch_apply]; exact hI z hz) h with e' | e'
    · rw [e']
      exact (mem_crossArm_vertical _ _).elim (fun h => ⟨_, hl _, h⟩) fun h => ⟨_, hl _, h⟩
    · rw [patch_apply] at e' ⊢
      rw [show a + (b - a) * z.im = a + (b - a) * q from e']
      have h1 : 0 ≤ z.re := hz.1.1
      have h2 : z.re ≤ 1 := hz.1.2
      exact (mem_crossArm_horizontal ⟨by linarith, by linarith⟩).elim (fun h => ⟨_, hl _, h⟩)
        fun h => ⟨_, hl _, h⟩

variable (H : HasNode G.toGraphData (φ (proj ⟨1 / 2, a + (b - a) * p⟩))
  ([0, 2].map fun i => φ '' crossArm (a + (b - a) * p) i) [(X, false), ((Xᘁ : C), false)]
  (turnOn ((Xᘁ : C), true)))

include H

/-- **A crossing above the turn.** -/
theorem hasValue_turn_crossing {β : HalfBraiding X} {β' : HalfBraiding (Xᘁ : C)}
    (hβ : ∀ U, (β'.β U).hom = rotate X (Xᘁ : C) (β.β U).inv) (h₀ : 0 < p) (hpq : p < q) (h₁ : q < 1)
    (H' : HasNode G.toGraphData (φ (proj ⟨1 / 2, a + (b - a) * q⟩))
      ([0, 1, 2, 3].map fun i => φ '' crossArm (a + (b - a) * q) i)
      [(X, false), (B, true), (X, true), (B, false)]
      (letterCrossing (⟨X, β⟩ : Center C) (B, true))) :
    HasValue G.toGraphData (φ ∘ patch (1 / 4) (3 / 4) a b) unitSquare
      [⟨⟨1 / 2, 0⟩, ((Xᘁ : C), false)⟩, ⟨⟨1, q⟩, (B, false)⟩, ⟨⟨1 / 2, 1⟩, (X, false)⟩,
        ⟨⟨0, q⟩, (B, true)⟩] (letterCrossing (⟨_, β'⟩ : Center C) (B, false)) := by
  obtain ⟨m, h₂, h₃⟩ := exists_between hpq
  exact hasValue_crossing_above β β' hβ (h₀.trans h₂) h₃ h₁
    (hasValue_turn hφ G hab hs hv le_rfl (h₃.trans h₁).le ⟨h₀, h₂⟩ (fun h => h₃.not_ge h.2) H)
    (hasValue_cross hφ G hab hs hv (h₀.trans h₂).le le_rfl ⟨h₃, h₁⟩ (fun h => h₂.not_ge h.1) rfl
      (by decide) H')

/-- **A crossing below the turn.** -/
theorem hasValue_crossing_turn {β' : HalfBraiding (Xᘁ : C)} (h₀ : 0 < q) (hqp : q < p) (h₁ : p < 1)
    (H' : HasNode G.toGraphData (φ (proj ⟨1 / 2, a + (b - a) * q⟩))
      ([2, 3, 0, 1].map fun i => φ '' crossArm (a + (b - a) * q) i)
      [((Xᘁ : C), false), (B, false), ((Xᘁ : C), true), (B, true)]
      (letterCrossing (⟨_, β'⟩ : Center C) (B, false))) :
    HasValue G.toGraphData (φ ∘ patch (1 / 4) (3 / 4) a b) unitSquare
      [⟨⟨1 / 2, 0⟩, ((Xᘁ : C), false)⟩, ⟨⟨1, q⟩, (B, false)⟩, ⟨⟨1 / 2, 1⟩, (X, false)⟩,
        ⟨⟨0, q⟩, (B, true)⟩] (letterCrossing (⟨_, β'⟩ : Center C) (B, false)) := by
  obtain ⟨m, h₂, h₃⟩ := exists_between hqp
  exact hasValue_crossing_below β' h₀ h₂ (h₃.trans h₁)
    (hasValue_cross hφ G hab hs hv le_rfl (h₃.trans h₁).le ⟨h₀, h₂⟩ (fun h => h₃.not_ge h.2) rfl
      (by decide) H')
    (hasValue_turn hφ G hab hs hv (h₀.trans h₂).le le_rfl ⟨h₃, h₁⟩ (fun h => h₂.not_ge h.1) H)

end Box

end RefinedNotions.StringNet
