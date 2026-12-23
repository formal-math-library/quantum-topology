import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Visits
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister

/-!
# Triangles in the order of visits

Three strands, a top, a middle and a bottom one, that meet pairwise in consecutive visits bound
a triangle when their order on the strands and their signs fit three lines in general position.
Sliding it changes the two visits on each strand.
-/

noncomputable section

namespace Canon

namespace UnorientedDiagram

variable {D : UnorientedDiagram} {a b c : Fin D.numCrossings} (s t u : Fin 4)

/-- The slide on the twelve slots round the triangle. -/
theorem triangleSlide_apply (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    D.triangleSlide a b c s t u (a, s) = (b, t + 2) ∧
    D.triangleSlide a b c s t u (a, s + 2) = (b, t) ∧
    D.triangleSlide a b c s t u (b, t) = (a, s + 2) ∧
    D.triangleSlide a b c s t u (b, t + 2) = (a, s) ∧
    D.triangleSlide a b c s t u (b, t + 1) = (c, u + 2) ∧
    D.triangleSlide a b c s t u (b, t + 3) = (c, u) ∧
    D.triangleSlide a b c s t u (c, u) = (b, t + 3) ∧
    D.triangleSlide a b c s t u (c, u + 2) = (b, t + 1) ∧
    D.triangleSlide a b c s t u (c, u + 1) = (a, s + 1) ∧
    D.triangleSlide a b c s t u (c, u + 3) = (a, s + 3) ∧
    D.triangleSlide a b c s t u (a, s + 3) = (c, u + 3) ∧
    D.triangleSlide a b c s t u (a, s + 1) = (c, u + 1) := by
  simp [triangleSlide, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Prod.ext_iff, hab, hab.symm,
    hbc, hbc.symm, hca, hca.symm]

/-- The slide fixes the slots away from the triangle. -/
theorem triangleSlide_apply_of_ne {x : Fin D.numCrossings × Fin 4} (ha : x.1 ≠ a) (hb : x.1 ≠ b)
    (hc : x.1 ≠ c) : D.triangleSlide a b c s t u x = x := by
  simp [triangleSlide, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Prod.ext_iff, ha, hb, hc]

end UnorientedDiagram

namespace LinkDiagram

variable {D D' : LinkDiagram}

/-- The slot of a visit `x` on the side of the visit `y`, if `o` says that `x` comes first. -/
def sideSlot (D : LinkDiagram) (x : Fin D.numCrossings × Bool) (o : Bool) : Fin 4 :=
  if o then D.outSlot x.1 x.2 else D.inSlot x.1 x.2

/-- An edge between two visits, the first of which comes first when `o` holds. -/
def IsSide (D : LinkDiagram) (x y : Fin D.numCrossings × Bool) (o : Bool) : Prop :=
  D.edge (x.1, D.sideSlot x o) = (y.1, D.sideSlot y (!o))

lemma isSide_iff {x y : Fin D.numCrossings × Bool} {o : Bool} :
    D.IsSide x y o ↔ if o then D.edge (x.1, D.outSlot x.1 x.2) = (y.1, D.inSlot y.1 y.2)
      else D.edge (y.1, D.outSlot y.1 y.2) = (x.1, D.inSlot x.1 x.2) := by
  unfold IsSide sideSlot
  cases o
  · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true]
    exact ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [← h, D.edge_edge]⟩
  · simp

/-- Two visits of one component, the first in time of which is followed directly by the other,
bound a side. -/
theorem FollowsOrder.isSide_of_next {ι : Type*} {v : Fin D.numCrossings × Bool → ι × ℝ}
    (hv : D.FollowsOrder v) {x y : Fin D.numCrossings × Bool} (hxy : (v y).1 = (v x).1)
    (hne : x ≠ y)
    (hx : (v x).2 < (v y).2 → ∀ z, (v z).1 = (v x).1 → z ≠ y →
      circleGap (v x).2 (v y).2 < circleGap (v x).2 (v z).2)
    (hy : (v y).2 < (v x).2 → ∀ z, (v z).1 = (v y).1 → z ≠ x →
      circleGap (v y).2 (v x).2 < circleGap (v y).2 (v z).2) :
    D.IsSide x y (decide ((v x).2 < (v y).2)) := by
  rw [isSide_iff]
  have hne' : (v x).2 ≠ (v y).2 := fun h => hne (hv.1 x y hxy.symm ⟨0, by simpa using h⟩)
  by_cases hlt : (v x).2 < (v y).2
  · simpa [hlt] using hv.edge_eq hxy (hx hlt)
  · simpa [hlt] using hv.edge_eq hxy.symm (hy ((not_lt.1 hlt).lt_of_ne hne'.symm))

/-- The visits changed by the slide of the triangle with top strand through `a₁` and `a₂`, middle
strand through `a₁` and `a₃` and bottom strand through `a₂` and `a₃`. -/
def triangleVisits {α : Type*} [DecidableEq α] (a₁ a₂ a₃ : α) : Equiv.Perm (α × Bool) :=
  Equiv.swap (a₁, true) (a₂, true) * Equiv.swap (a₁, false) (a₃, true) *
    Equiv.swap (a₂, false) (a₃, false)

/-- The slots of three pairwise crossing lines fit one of the two cyclic orders. -/
lemma sideSlot_cases : ∀ δ p₁ p₂ p₃ : Bool,
    let oT := δ == p₂; let oM := δ == p₃; let oB := (δ == p₂) == (p₁ == p₃)
    let out : Bool → Bool → Fin 4 := fun p b => if b then (if p then 1 else 3) else 2
    let inn : Bool → Bool → Fin 4 := fun p b => if b then (if p then 3 else 1) else 0
    let T₁ := if oT then out p₁ true else inn p₁ true
    let T₂ := if !oT then out p₂ true else inn p₂ true
    let M₁ := if oM then out p₁ false else inn p₁ false
    let M₃ := if !oM then out p₃ true else inn p₃ true
    let B₂ := if oB then out p₂ false else inn p₂ false
    let B₃ := if !oB then out p₃ false else inn p₃ false
    (B₂ = T₂ + 1 ∧ M₃ = B₃ + 1 ∧ M₁ = T₁ + 3) ∨ (M₁ = T₁ + 1 ∧ B₃ = M₃ + 1 ∧ B₂ = T₂ + 3) := by
  decide

lemma sideSlot_add_two (x : Fin D.numCrossings × Bool) (o : Bool) :
    D.sideSlot x o + 2 = D.sideSlot x (!o) := by
  unfold sideSlot inSlot outSlot
  cases o <;> cases x.2 <;> cases D.isPositive x.1 <;> decide

/-- The slide moves the slots of a visit at one end of a side to the like slots at the other. -/
lemma triangleSlide_sideSlot {a b c : Fin D.numCrossings} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    {β o₁ o₂ o₃ : Bool}
    (hb : D.sideSlot (b, false) o₂ = D.sideSlot (b, true) (!o₁) + 1)
    (hc : D.sideSlot (c, !β) o₃ = D.sideSlot (c, β) (!o₂) + 1)
    (ha : D.sideSlot (a, false) (!o₃) = D.sideSlot (a, true) o₁ + 3) (o : Bool) :
    let π := D.triangleSlide a b c (D.sideSlot (a, true) o₁) (D.sideSlot (b, true) (!o₁))
      (D.sideSlot (c, β) (!o₂))
    π (a, D.sideSlot (a, true) o) = (b, D.sideSlot (b, true) o) ∧
    π (b, D.sideSlot (b, true) o) = (a, D.sideSlot (a, true) o) ∧
    π (b, D.sideSlot (b, false) o) = (c, D.sideSlot (c, β) o) ∧
    π (c, D.sideSlot (c, β) o) = (b, D.sideSlot (b, false) o) ∧
    π (c, D.sideSlot (c, !β) o) = (a, D.sideSlot (a, false) o) ∧
    π (a, D.sideSlot (a, false) o) = (c, D.sideSlot (c, !β) o) := by
  intro π
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, k₁₁, k₁₂⟩ :=
    UnorientedDiagram.triangleSlide_apply (D := D.toUnorientedDiagram)
      (D.sideSlot (a, true) o₁) (D.sideSlot (b, true) (!o₁)) (D.sideSlot (c, β) (!o₂)) hab hbc hca
  have h₁ : ∀ s : Fin 4, s + 3 = s + 1 + 2 ∧ s + 1 = s + 3 + 2 := by decide
  rw [sideSlot_add_two, Bool.not_not] at k₁ k₄ k₅ k₈
  rw [sideSlot_add_two] at k₂ k₃
  rw [← hb] at k₅ k₈
  rw [(h₁ _).1, ← hb, sideSlot_add_two] at k₆ k₇
  rw [(h₁ (D.sideSlot (a, true) o₁)).2, ← ha, sideSlot_add_two, Bool.not_not, ← hc] at k₉ k₁₂
  rw [(h₁ (D.sideSlot (c, β) (!o₂))).1, ← hc, sideSlot_add_two, ← ha] at k₁₀ k₁₁
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases o.eq_or_eq_not o₁ with rfl | rfl
    exacts [k₁, k₂]
  · rcases o.eq_or_eq_not o₁ with rfl | rfl
    exacts [k₄, k₃]
  · rcases o.eq_or_eq_not o₂ with rfl | rfl
    exacts [k₅, k₆]
  · rcases o.eq_or_eq_not o₂ with rfl | rfl
    exacts [k₈, k₇]
  · rcases o.eq_or_eq_not o₃ with rfl | rfl
    exacts [k₉, k₁₀]
  · rcases o.eq_or_eq_not o₃ with rfl | rfl
    exacts [k₁₂, k₁₁]

lemma triangleVisits_apply {α : Type*} [DecidableEq α] {a₁ a₂ a₃ : α} (h₁₂ : a₁ ≠ a₂)
    (h₂₃ : a₂ ≠ a₃)
    (h₁₃ : a₁ ≠ a₃) :
    triangleVisits a₁ a₂ a₃ (a₁, true) = (a₂, true) ∧
    triangleVisits a₁ a₂ a₃ (a₂, true) = (a₁, true) ∧
    triangleVisits a₁ a₂ a₃ (a₁, false) = (a₃, true) ∧
    triangleVisits a₁ a₂ a₃ (a₃, true) = (a₁, false) ∧
    triangleVisits a₁ a₂ a₃ (a₂, false) = (a₃, false) ∧
    triangleVisits a₁ a₂ a₃ (a₃, false) = (a₂, false) ∧
    ∀ x, x.1 ≠ a₁ → x.1 ≠ a₂ → x.1 ≠ a₃ → triangleVisits a₁ a₂ a₃ x = x := by
  simp +contextual [triangleVisits, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Prod.ext_iff,
    h₁₂, h₁₂.symm, h₂₃, h₂₃.symm, h₁₃, h₁₃.symm]

/-- For a triangle whose slots turn the first way, the slide moves the two slots of each visit to
the like slots of the visit that it changes places with. -/
lemma triangleSlide_visits {a₁ a₂ a₃ : Fin D.numCrossings} (h₁₂ : a₁ ≠ a₂) (h₂₃ : a₂ ≠ a₃)
    (h₁₃ : a₁ ≠ a₃) {o₁ o₂ o₃ : Bool}
    (e₁ : D.sideSlot (a₂, false) o₂ = D.sideSlot (a₂, true) (!o₁) + 1)
    (e₂ : D.sideSlot (a₃, true) (!o₃) = D.sideSlot (a₃, false) (!o₂) + 1)
    (e₃ : D.sideSlot (a₁, false) o₃ = D.sideSlot (a₁, true) o₁ + 3)
    (x : Fin D.numCrossings × Bool) (o : Bool) :
    D.triangleSlide a₁ a₂ a₃ (D.sideSlot (a₁, true) o₁) (D.sideSlot (a₂, true) (!o₁))
        (D.sideSlot (a₃, false) (!o₂)) (x.1, D.sideSlot x o) =
      ((triangleVisits a₁ a₂ a₃ x).1, D.sideSlot (triangleVisits a₁ a₂ a₃ x) o) := by
  obtain ⟨x, γ⟩ := x
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := triangleSlide_sideSlot h₁₂ h₂₃ h₁₃.symm (β := false)
    (o₁ := o₁) (o₂ := o₂) (o₃ := !o₃) e₁ e₂ (by rwa [Bool.not_not]) o
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := triangleVisits_apply h₁₂ h₂₃ h₁₃
  by_cases hx : x = a₁ ∨ x = a₂ ∨ x = a₃
  · rcases hx with rfl | rfl | rfl <;> cases γ <;>
      simp only [r₁, r₂, r₃, r₄, r₅, r₆]
    exacts [g₆, g₁, g₃, g₂, g₄, g₅]
  · simp only [not_or] at hx
    rw [r₇ _ hx.1 hx.2.1 hx.2.2, UnorientedDiagram.triangleSlide_apply_of_ne]
    all_goals simp [hx]

/-- Three sides between consecutive visits with the orders of three lines in general position
bound a triangle, and the slide exchanges the visits at the ends of each side. -/
theorem exists_isTriangle {a₁ a₂ a₃ : Fin D.numCrossings} (h₁₂ : a₁ ≠ a₂) (h₂₃ : a₂ ≠ a₃)
    (h₁₃ : a₁ ≠ a₃) (δ : Bool)
    (hT : D.IsSide (a₁, true) (a₂, true) (δ == D.isPositive a₂))
    (hM : D.IsSide (a₁, false) (a₃, true) (δ == D.isPositive a₃))
    (hB : D.IsSide (a₂, false) (a₃, false)
      ((δ == D.isPositive a₂) == (D.isPositive a₁ == D.isPositive a₃))) :
    ∃ (a b c : Fin D.numCrossings) (s t u : Fin 4), D.IsTriangle a b c s t u ∧
      (a = a₁ ∨ a = a₂) ∧ (b = a₁ ∨ b = a₂) ∧ c = a₃ ∧
      ∀ x o, D.triangleSlide a b c s t u (x.1, D.sideSlot x o) =
        ((triangleVisits a₁ a₂ a₃ x).1, D.sideSlot (triangleVisits a₁ a₂ a₃ x) o) := by
  set oT := (δ == D.isPositive a₂)
  set oM := (δ == D.isPositive a₃)
  set oB := (oT == (D.isPositive a₁ == D.isPositive a₃))
  have hpar : ∀ c o, ((D.sideSlot (c, true) o : Fin 4) : ℕ) % 2 = 1 := fun c o => by
    unfold sideSlot inSlot outSlot
    cases o <;> cases D.isPositive c <;> simp
  rcases sideSlot_cases δ (D.isPositive a₁) (D.isPositive a₂) (D.isPositive a₃) with
      ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩
  · change D.sideSlot (a₂, false) oB = D.sideSlot (a₂, true) (!oT) + 1 at e₁
    change D.sideSlot (a₃, true) (!oM) = D.sideSlot (a₃, false) (!oB) + 1 at e₂
    change D.sideSlot (a₁, false) oM = D.sideSlot (a₁, true) oT + 3 at e₃
    refine ⟨a₁, a₂, a₃, D.sideSlot (a₁, true) oT, D.sideSlot (a₂, true) (!oT),
      D.sideSlot (a₃, false) (!oB), ⟨h₁₂, h₂₃, h₁₃.symm, hT, ?_, ?_, hpar _ _, hpar _ _⟩,
      by simp, by simp, rfl, triangleSlide_visits h₁₂ h₂₃ h₁₃ e₁ e₂ e₃⟩
    · rw [← e₁]; exact hB
    · rw [← e₂, ← e₃]; exact (congrArg D.edge hM.symm).trans (D.edge_edge _)
  · change D.sideSlot (a₁, false) oM = D.sideSlot (a₁, true) oT + 1 at e₁
    change D.sideSlot (a₃, false) (!oB) = D.sideSlot (a₃, true) (!oM) + 1 at e₂
    change D.sideSlot (a₂, false) oB = D.sideSlot (a₂, true) (!oT) + 3 at e₃
    refine ⟨a₂, a₁, a₃, D.sideSlot (a₂, true) (!oT), D.sideSlot (a₁, true) oT,
      D.sideSlot (a₃, true) (!oM), ⟨h₁₂.symm, h₁₃, h₂₃.symm, ?_, ?_, ?_, hpar _ _, hpar _ _⟩,
      by simp, by simp, rfl, ?_⟩
    · exact (congrArg D.edge hT.symm).trans (D.edge_edge _)
    · rw [← e₁]; exact hM
    · rw [← e₂, ← e₃]; exact (congrArg D.edge hB.symm).trans (D.edge_edge _)
    · rintro ⟨x, γ⟩ o
      obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := triangleSlide_sideSlot h₁₂.symm h₁₃ h₂₃.symm (β := true)
        (o₁ := !oT) (o₂ := oM) (o₃ := !oB) (by rwa [Bool.not_not]) e₂ (by rwa [Bool.not_not]) o
      rw [Bool.not_not] at g₁ g₂ g₃ g₄ g₅ g₆
      obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := triangleVisits_apply h₁₂ h₂₃ h₁₃
      by_cases hx : x = a₁ ∨ x = a₂ ∨ x = a₃
      · rcases hx with rfl | rfl | rfl <;> cases γ <;>
          simp only [r₁, r₂, r₃, r₄, r₅, r₆]
        exacts [g₃, g₂, g₆, g₁, g₅, g₄]
      · simp only [not_or] at hx
        rw [r₇ _ hx.1 hx.2.1 hx.2.2, UnorientedDiagram.triangleSlide_apply_of_ne]
        all_goals simp [hx]

variable {ι ι' : Type*} {v : Fin D.numCrossings × Bool → ι × ℝ}
  {v' : Fin D'.numCrossings × Bool → ι' × ℝ} {e : Fin D.numCrossings ≃ Fin D'.numCrossings}

/-- If the visits change places in pairs along the sides of a triangle and otherwise keep their
order, the renumbering carries the codes into each other by a slide of that triangle. -/
theorem exists_triangleSlide_of_keepsOrder (hv : D.FollowsOrder v) (hv' : D'.FollowsOrder v')
    (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c) {a₁ a₂ a₃ : Fin D.numCrossings}
    (h₁₂ : a₁ ≠ a₂) (h₂₃ : a₂ ≠ a₃) (h₁₃ : a₁ ≠ a₃) (δ : Bool)
    (hT : D.IsSide (a₁, true) (a₂, true) (δ == D.isPositive a₂))
    (hM : D.IsSide (a₁, false) (a₃, true) (δ == D.isPositive a₃))
    (hB : D.IsSide (a₂, false) (a₃, false)
      ((δ == D.isPositive a₂) == (D.isPositive a₁ == D.isPositive a₃)))
    (hk : KeepsOrder v v' (Prod.map e id ∘ triangleVisits a₁ a₂ a₃)) :
    ∃ (a b c : Fin D.numCrossings) (s t u : Fin 4), D.IsTriangle a b c s t u ∧
      (a = a₁ ∨ a = a₂) ∧ (b = a₁ ∨ b = a₂) ∧ c = a₃ ∧
      ∀ w, Prod.map e id (D.triangleSlide a b c s t u (D.edge w)) =
        D'.edge (Prod.map e id (D.triangleSlide a b c s t u w)) := by
  obtain ⟨a, b, c, s, t, u, htri, hea, heb, hec, hslide⟩ :=
    exists_isTriangle h₁₂ h₂₃ h₁₃ δ hT hM hB
  refine ⟨a, b, c, s, t, u, htri, hea, heb, hec, fun w => ?_⟩
  have key : ∀ x : Fin D.numCrossings × Bool,
      D'.edge (Prod.map e id (D.triangleSlide a b c s t u (x.1, D.outSlot x.1 x.2))) =
        Prod.map e id (D.triangleSlide a b c s t u (D.edge (x.1, D.outSlot x.1 x.2))) := by
    intro x
    obtain ⟨y, hy, -⟩ := hv.2 x
    have h := hk.edge_eq hv hv' (e.surjective.prodMap Function.surjective_id |>.comp
      (triangleVisits a₁ a₂ a₃).surjective) hy
    have hx := hslide x true
    have hy' := hslide y false
    simp only [sideSlot, if_true, Bool.false_eq_true, if_false] at hx hy'
    rw [hy, hx, hy']
    simpa [outSlot, inSlot, hsign] using h
  obtain ⟨x, rfl | rfl⟩ := exists_outgoing w
  · exact (key x).symm
  · rw [D.edge_edge, ← key x, D'.edge_edge]

/-- If the visits change places in pairs along the sides of a triangle and otherwise keep their
order, the codes differ by a triangle slide. -/
theorem isReidemeisterThree_of_keepsOrder (hv : D.FollowsOrder v) (hv' : D'.FollowsOrder v')
    (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c) {a₁ a₂ a₃ : Fin D.numCrossings}
    (h₁₂ : a₁ ≠ a₂) (h₂₃ : a₂ ≠ a₃) (h₁₃ : a₁ ≠ a₃) (δ : Bool)
    (hT : D.IsSide (a₁, true) (a₂, true) (δ == D.isPositive a₂))
    (hM : D.IsSide (a₁, false) (a₃, true) (δ == D.isPositive a₃))
    (hB : D.IsSide (a₂, false) (a₃, false)
      ((δ == D.isPositive a₂) == (D.isPositive a₁ == D.isPositive a₃)))
    (hk : KeepsOrder v v' (Prod.map e id ∘ triangleVisits a₁ a₂ a₃))
    (hfree : D'.numFreeCircles = D.numFreeCircles) : D.IsReidemeisterThree D' :=
  let ⟨a, b, c, s, t, u, htri, _, _, _, h⟩ :=
    exists_triangleSlide_of_keepsOrder hv hv' hsign h₁₂ h₂₃ h₁₃ δ hT hM hB hk
  ⟨hfree, a, b, c, s, t, u, e, htri, hsign, h⟩

end LinkDiagram

end Canon
