/-
Faces of the pattern in a complex that passes the final test.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutSphere
import Canon.Lemmas.NormalSurfaces.Knottedness.EndTestTable
import Canon.Lemmas.NormalSurfaces.Knottedness.SphereSide
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Path
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Trivial

/-!
# The faces in the final test

When a complex passes the final test, each face of the pattern on a sphere with lakes is a disc, so
the crossings of unmarked edges there are differences of one value for each region in the universal
group of faces. Over the integers mod two the classes of the regions up to unmarked edges are the
faces too: a set of marked edges whose sum is zero among these classes has a crossing number of
closed chains, so it cuts the sphere into two sides.

## Main definitions

* `PatternedComplex.slitSubmodule`, `PatternedComplex.faceClass`: regions up to unmarked edges.

## Main results

* `PatternedComplex.PassesEndTest.exists_faceConstants`: values of the regions.
* `PatternedComplex.exists_turnPotential`: the two sides.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable (C : PatternedComplex)

open Classical in
/-- The flags of marked edges are kept, the others go to the other region. -/
noncomputable def cutMatePerm : Perm C.BoundaryFlag :=
  let g : C.BoundaryFlag → C.BoundaryFlag := fun φ =>
    if C.mark φ.1.1 = true then φ else C.matePerm φ
  have hg : Function.Involutive g := fun φ => by
    by_cases h : C.mark φ.1.1 = true
    · simp [g, h]
    · simp only [g, if_neg h]
      rw [if_neg (by simpa [mark_boundaryMate] using h)]
      exact (C.isFlagSurface_boundary).invol₂ φ
  hg.toPerm g

/-- Chains that sum to zero round every region, and pairs of darts of unmarked edges. -/
noncomputable def slitSubmodule : Submodule (ZMod 2) (Fin C.size → ZMod 2) :=
  Submodule.span (ZMod 2) ({z | ∀ d, ∑ e ∈ C.regionDarts d, z e = 0} ∪
    {z | ∃ d, C.mark d = false ∧ z = Pi.single d 1 + Pi.single (C.boundaryMate d) 1})

/-- The face of a dart: its region up to unmarked edges, mod two. -/
noncomputable def faceClass (d : Fin C.size) : (Fin C.size → ZMod 2) ⧸ C.slitSubmodule :=
  Submodule.Quotient.mk (Pi.single d 1)

variable {C} {φ₀ : C.BoundaryFlag}

/-- The cut permutation on a flag of an unmarked edge. -/
theorem cutMatePerm_of_not_mark {φ : C.BoundaryFlag} (h : ¬ C.mark φ.1.1 = true) :
    C.cutMatePerm φ = C.matePerm φ :=
  if_neg h

/-- The cut permutation on a flag of a marked edge. -/
theorem cutMatePerm_of_mark {φ : C.BoundaryFlag} (h : C.mark φ.1.1 = true) :
    C.cutMatePerm φ = φ :=
  if_pos h

/-- The boundary cut along the marks is a surface with boundary. -/
theorem isBorderedSurface_cut : IsBorderedSurface C.endPerm C.cornerPerm C.cutMatePerm := by
  have h := C.isFlagSurface_boundary
  refine ⟨h.invol₀, h.invol₁, fun φ => ?_, h.ne₀, h.ne₁, fun φ => ?_, fun φ => ?_⟩
  · by_cases hm : C.mark φ.1.1 = true
    · rw [cutMatePerm_of_mark hm, cutMatePerm_of_mark hm]
    · rw [cutMatePerm_of_not_mark hm, cutMatePerm_of_not_mark (φ := C.matePerm φ)
        (by simpa [mark_boundaryMate] using hm), h.invol₂]
  · by_cases hm : C.mark φ.1.1 = true
    · rw [cutMatePerm_of_mark hm, cutMatePerm_of_mark (φ := C.endPerm φ) hm]
    · rw [cutMatePerm_of_not_mark hm, cutMatePerm_of_not_mark (φ := C.endPerm φ) hm, h.comm]
  · by_cases hm : C.mark φ.1.1 = true
    · rw [cutMatePerm_of_mark hm]
      exact h.ne₀ φ
    · rw [cutMatePerm_of_not_mark hm]
      exact h.ne₀₂ φ

/-- One face along a rim. -/
theorem faceClass_next (d : Fin C.size) : C.faceClass (C.next d) = C.faceClass d := by
  classical
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl fun x => ?_))
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', mem_regionDarts,
    Perm.sameCycle_apply_right, SameRegion, sub_self]

/-- One face across an unmarked edge. -/
theorem faceClass_boundaryMate {d : Fin C.size} (h : C.mark d = false) :
    C.faceClass (C.boundaryMate d) = C.faceClass d := by
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr ⟨d, h, ?_⟩))
  rw [sub_eq_add_neg, ZModModule.neg_eq_self, add_comm]

/-- One face on both sides of an unmarked turn. -/
theorem faceClass_turn {d : Fin C.size} (h : C.mark d = false) :
    C.faceClass (C.turn d) = C.faceClass d := by
  rw [turn_apply, faceClass_next, faceClass_boundaryMate h]

/-- The corner after a turn is in the face across the edge. -/
theorem faceClass_turn' (d : Fin C.size) :
    C.faceClass (C.turn d) = C.faceClass (C.boundaryMate d) := by
  rw [turn_apply, faceClass_next]

/-- A component is closed under turning. -/
theorem onSphere_turn_iff {d : Fin C.size} : C.OnSphere φ₀ (C.turn d) ↔ C.OnSphere φ₀ d := by
  rw [turn_apply, onSphere_next_iff, onSphere_boundaryMate_iff]

/-- **Two sides on a sphere.** Marked edges with a sum zero among the faces change the value of a
function of the vertices, and nothing else does. -/
theorem exists_turnPotential (hS : C.IsSphereAt φ₀) {w : Fin C.size → ZMod 2}
    (hmate : ∀ d, w (C.boundaryMate d) = w d) (hw : w ∈ C.slitSubmodule) :
    ∃ t : Fin C.size → ZMod 2, (∀ d, t (C.turn d) = t d) ∧
      ∀ d, C.OnSphere φ₀ d → C.mark d = true → w d = t d + t (C.boundaryMate d) := by
  classical
  -- a chain that differs from the given one on unmarked edges only
  obtain ⟨u, humate, hun, hrim⟩ : ∃ u : Fin C.size → ZMod 2,
      (∀ d, u (C.boundaryMate d) = u d) ∧ (∀ d, C.mark d = true → u d = 0) ∧
        ∀ d, ∑ e ∈ C.regionDarts d, (w + u) e = 0 := by
    suffices ∀ z ∈ C.slitSubmodule, ∃ u : Fin C.size → ZMod 2,
        (∀ d, u (C.boundaryMate d) = u d) ∧ (∀ d, C.mark d = true → u d = 0) ∧
          ∀ d, ∑ e ∈ C.regionDarts d, (z + u) e = 0 from this w hw
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      rcases hz with hz | ⟨d, hd, rfl⟩
      · exact ⟨0, fun _ => rfl, fun _ _ => rfl, by simpa using hz⟩
      · refine ⟨Pi.single d 1 + Pi.single (C.boundaryMate d) 1, fun x => ?_, fun x hx => ?_,
          fun x => by simp [← two_mul, show (2 : ZMod 2) = 0 from rfl]⟩
        · simp only [Pi.add_apply, Pi.single_apply, C.boundaryMate.injective.eq_iff]
          rw [add_comm]
          congr 2
          exact propext ⟨fun e => by rw [← e, boundaryMate_boundaryMate],
            fun e => by rw [e, boundaryMate_boundaryMate]⟩
        · have h₁ : x ≠ d := fun e => by rw [e, hd] at hx; exact Bool.noConfusion hx
          have h₂ : x ≠ C.boundaryMate d := fun e => by
            rw [e, mark_boundaryMate, hd] at hx; exact Bool.noConfusion hx
          simp [h₁, h₂]
    | zero => exact ⟨0, fun _ => rfl, fun _ _ => rfl, by simp⟩
    | add z z' _ _ ih ih' =>
      obtain ⟨u, h₁, h₂, h₃⟩ := ih
      obtain ⟨u', h₁', h₂', h₃'⟩ := ih'
      refine ⟨u + u', fun d => by simp [h₁, h₁'], fun d hd => by simp [h₂ d hd, h₂' d hd],
        fun d => ?_⟩
      rw [add_add_add_comm]
      simp only [Pi.add_apply] at h₃ h₃' ⊢
      rw [Finset.sum_add_distrib, h₃, h₃', add_zero]
    | smul a z _ ih =>
      obtain ⟨u, h₁, h₂, h₃⟩ := ih
      refine ⟨a • u, fun d => by simp [h₁], fun d hd => by simp [h₂ d hd], fun d => ?_⟩
      rw [← smul_add]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h₃, mul_zero]
  obtain ⟨g, hg⟩ := exists_rimPrimitive_of_sum hrim
  let c : C.BoundaryFlag → ZMod 2 := fun φ => (w + u) φ.1.1
  have hc : IsCochain C.endPerm C.matePerm c :=
    ⟨fun φ => (CharTwo.neg_eq _).symm, fun φ => by simp [c, hmate, humate]⟩
  have hcl : FlagSurface.IsClosed C.endPerm C.cornerPerm c := by
    refine isClosed_of_exists (P := fun φ => g (C.tailDart φ))
      (fun φ => congrArg g (tailDart_cornerPerm φ)) fun φ => ?_
    obtain ⟨d, _ | _⟩ := φ <;>
      simp only [c, endPerm_apply, tailDart, Bool.not_false, Bool.not_true, if_true,
        Bool.false_eq_true, if_false, hg, CharTwo.sub_eq_add] <;>
      generalize g d.1 = a, (w + u) d.1 = v <;> revert a v <;> decide
  obtain ⟨Q, hQ₁, hQ₂, hQ₀⟩ :=
    isExact_of_eulerChar_eq_two (FlagMove.isFlagSurface_component C.isFlagSurface_boundary φ₀)
      (FlagMove.isConnected_component C.endPerm C.cornerPerm C.matePerm φ₀)
      ⟨fun x => hc.apply₀ x.1, fun x => hc.apply₂ x.1⟩
      (FlagMove.isClosed_component hcl φ₀) hS
  let q : C.BoundaryFlag → ZMod 2 := fun φ =>
    if h : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ then Q ⟨φ, h⟩ else 0
  have hq₁ : ∀ φ, q (C.cornerPerm φ) = q φ := fun φ => by
    by_cases h : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ
    · simp only [q, dif_pos h, dif_pos (Setoid.trans' _ h (flagSetoid_apply₁ _ _ _ φ))]
      exact hQ₁ ⟨φ, h⟩
    · simp only [q, dif_neg h, dif_neg fun e => h (Setoid.trans' _ e
        (Setoid.symm' _ (flagSetoid_apply₁ C.endPerm C.cornerPerm C.matePerm φ)))]
  have hq₂ : ∀ φ, q (C.matePerm φ) = q φ := fun φ => by
    by_cases h : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ
    · simp only [q, dif_pos h, dif_pos (Setoid.trans' _ h (flagSetoid_apply₂ _ _ _ φ))]
      exact hQ₂ ⟨φ, h⟩
    · simp only [q, dif_neg h, dif_neg fun e => h (Setoid.trans' _ e
        (Setoid.symm' _ (flagSetoid_apply₂ C.endPerm C.cornerPerm C.matePerm φ)))]
  let t : Fin C.size → ZMod 2 := fun d =>
    if h : C.kind d ≠ .glued then q (⟨d, h⟩, false) else 0
  refine ⟨t, fun d => ?_, fun d hd hm => ?_⟩
  · by_cases h : C.kind d ≠ .glued
    · simp only [t, dif_pos h, dif_pos ((kind_turn_ne_iff d).2 h)]
      exact ((hq₁ (⟨C.boundaryMate d, kind_boundaryMate_ne h⟩, true)).trans
        (hq₂ (⟨d, h⟩, false)))
    · simp only [t, dif_neg h, dif_neg fun e => h ((kind_turn_ne_iff d).1 e)]
  · have hm' : C.kind (C.boundaryMate d) ≠ .glued := kind_boundaryMate_ne hd.1
    simp only [t, dif_pos hd.1, dif_pos hm']
    have hf := hd.flag false
    have h₂ : q (C.matePerm (⟨d, hd.1⟩, true)) = q (⟨d, hd.1⟩, true) := hq₂ _
    refine Eq.trans ?_ (congrArg (q (⟨d, hd.1⟩, false) + ·) h₂.symm)
    have h₀ := hQ₀ ⟨(⟨d, hd.1⟩, false), hf⟩
    simp only [q, dif_pos hf, dif_pos (hd.flag true)]
    have hwu : (w + u) d = w d := by simp [hun d hm]
    rw [← hwu]
    refine h₀.trans ?_
    rw [CharTwo.sub_eq_add, add_comm]
    rfl

/-- Across an unmarked edge the corners at the two ends of a side have one ratio. -/
private theorem faceCorner_ratio_matePerm {φ : C.BoundaryFlag} (hm : C.mark φ.1.1 = false) :
    (C.faceCorner (C.tailDart (C.matePerm φ)))⁻¹ *
        C.faceCorner (C.tailDart (C.endPerm (C.matePerm φ))) =
      (C.faceCorner (C.tailDart φ))⁻¹ * C.faceCorner (C.tailDart (C.endPerm φ)) := by
  obtain ⟨⟨d, hd⟩, b⟩ := φ
  have hrel := C.faceCochain.crossing_mate d hd hm
  simp only [crossing, turn_apply, boundaryMate_boundaryMate] at hrel
  generalize hA : C.faceCochain.corner (C.boundaryMate d) = A at hrel
  generalize hB : C.faceCochain.corner (C.next d) = B at hrel
  generalize hC : C.faceCochain.corner d = Q at hrel
  generalize hD : C.faceCochain.corner (C.next (C.boundaryMate d)) = D at hrel
  have hA' : A = (B⁻¹ * Q * D⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hrel]; group)
  cases b <;> simp only [endPerm_apply, matePerm_apply, tailDart, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, if_true, if_false, faceCorner, hA, hB, hC, hD, hA'] <;>
    group

/-- A marked flag of the boundary is at a line. -/
private theorem isLineDart_of_flag (φ : C.BoundaryFlag) (hm : C.mark φ.1.1 = true) :
    C.IsLineDart φ.1.1 := by
  refine ⟨hm, ?_⟩
  cases hk : C.kind φ.1.1 with
  | glued => exact absurd hk φ.1.2
  | lake => rfl
  | cap => exact absurd hk (C.kind_ne_cap_of_mark _ hm)

/-- Cutting along the marks keeps each component. -/
private theorem cutMatePerm_mem_component_iff (φ : C.BoundaryFlag) :
    C.cutMatePerm φ ∈ FlagMove.Component C.endPerm C.cornerPerm C.matePerm φ₀ ↔
      φ ∈ FlagMove.Component C.endPerm C.cornerPerm C.matePerm φ₀ := by
  by_cases hm : C.mark φ.1.1 = true
  · rw [cutMatePerm_of_mark hm]
  · rw [cutMatePerm_of_not_mark hm]
    exact FlagMove.apply_mem_class_iff (flagSetoid_apply₂ _ _ _) φ₀ φ

namespace PassesEndTest

variable (hP : C.PassesEndTest)
include hP

/-- **The faces are discs.** On a component with lakes the crossings of unmarked edges are
differences of one value for each region. -/
theorem exists_faceConstants (h₀ : C.kind φ₀.1.1 = .lake) :
    ∃ L : Fin C.size → C.FacePi, (∀ d, L (C.next d) = L d) ∧
      ∀ d, C.OnSphere φ₀ d → C.mark d = false →
        C.crossing C.faceCorner d = L d * (L (C.boundaryMate d))⁻¹ := by
  classical
  let K := FlagMove.Component C.endPerm C.cornerPerm C.matePerm φ₀
  let r₀ := FlagMove.componentPerm₀ C.endPerm C.cornerPerm C.matePerm φ₀
  let r₁ := FlagMove.componentPerm₁ C.endPerm C.cornerPerm C.matePerm φ₀
  let r₂ := FlagMove.componentPerm₂ C.endPerm C.cornerPerm C.matePerm φ₀
  have hkeep : ∀ φ, C.cutMatePerm φ ∈ K ↔ φ ∈ K := cutMatePerm_mem_component_iff
  let s₂ : Perm K := C.cutMatePerm.subtypePerm hkeep
  have hs : IsBorderedSurface r₀ r₁ s₂ := isBorderedSurface_cut.subtypePerm _ _ _
  let M : Set K := {φ | C.mark φ.1.1.1 = true}
  let flag : ∀ {d}, C.OnSphere φ₀ d → K := fun {d} h => ⟨(⟨d, h.1⟩, false), h.2⟩
  have hline : ∀ φ : K, φ ∈ M → C.IsLineDart φ.1.1.1 := fun φ hφ => isLineDart_of_flag φ.1 hφ
  let R : K → K → Prop := fun a b =>
    a ∈ M ∧ b ∈ M ∧ (b = r₀ a ∨ circleSetoid r₁ r₂ a b)
  have hconn : ∀ x ∈ M, ∀ y ∈ M, Relation.EqvGen R x y := by
    intro x hx y hy
    have hl := hP.connected x.1 y.1 (hline x hx) (hline y hy)
      (Setoid.trans' _ (Setoid.symm' _ x.2) y.2)
    have hto : ∀ z : K, z ∈ M → Relation.EqvGen R z (flag (onSphere_of_flag z.2)) := by
      rintro ⟨⟨d, _ | _⟩, hz⟩ hm
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ ⟨hm, hm, Or.inl (Subtype.ext rfl)⟩
    have key : ∀ d e, C.lineSetoid [] d e → (C.OnSphere φ₀ d ↔ C.OnSphere φ₀ e) ∧
        ∀ (hd : C.OnSphere φ₀ d) (he : C.OnSphere φ₀ e),
          Relation.EqvGen R (flag hd) (flag he) := by
      intro d e hde
      induction hde with
      | rel d e hde =>
        rcases hde.2.2 with hc | ⟨-, rfl⟩
        · have hde' : C.OnSphere φ₀ d ↔ C.OnSphere φ₀ e := by
            refine iff_of_eq (eq_of_sameCycle (g := fun d => C.OnSphere φ₀ d)
              (fun d => propext onSphere_turn_iff) hc).symm
          refine ⟨hde', fun hd he => Relation.EqvGen.rel _ _
            ⟨hde.1.1, hde.2.1.1, Or.inr ?_⟩⟩
          show circleSetoid (C.cornerPerm.subtypePerm _) (C.matePerm.subtypePerm _) _ _
          rw [FlagMove.circleSetoid_subtypePerm]
          exact (circleSetoid_corner_mate_iff _ _).2 hc
        · refine ⟨onSphere_boundaryMate_iff.symm, fun hd he => ?_⟩
          refine Relation.EqvGen.trans _ (r₀ (r₂ (flag hd))) _ ?_ ?_
          · refine Relation.EqvGen.trans _ (r₂ (flag hd)) _ (Relation.EqvGen.rel _ _
              ⟨hde.1.1, (mark_boundaryMate d).trans hde.1.1,
                Or.inr (circleSetoid_right r₁ r₂ _)⟩) (Relation.EqvGen.rel _ _ ?_)
            exact ⟨(mark_boundaryMate d).trans hde.1.1, (mark_boundaryMate d).trans hde.1.1,
              Or.inl rfl⟩
          · rw [show r₀ (r₂ (flag hd)) = flag he from Subtype.ext rfl]
            exact Relation.EqvGen.refl _
      | refl d => exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _⟩
      | symm d e _ ih => exact ⟨ih.1.symm, fun hd he => (ih.2 he hd).symm _ _⟩
      | trans d e f _ _ ih ih' =>
        exact ⟨ih.1.trans ih'.1, fun hd hf =>
          (ih.2 hd (ih.1.1 hd)).trans _ _ _ (ih'.2 (ih.1.1 hd) hf)⟩
    exact (hto x hx).trans _ _ _ (((key _ _ hl).2 (onSphere_of_flag x.2)
      (onSphere_of_flag y.2)).trans _ _ _ ((hto y hy).symm _ _))
  let ψ : K → C.FacePi := fun φ => C.faceCorner (C.tailDart φ.1)
  have hψ : ∀ φ, ψ (r₁ φ) = ψ φ := fun φ => congrArg C.faceCorner (tailDart_cornerPerm φ.1)
  have hside : ∀ φ, (ψ (s₂ φ))⁻¹ * ψ (r₀ (s₂ φ)) = (ψ φ)⁻¹ * ψ (r₀ φ) := by
    intro φ
    by_cases hm : C.mark φ.1.1.1 = true
    · rw [show s₂ φ = φ from Subtype.ext (cutMatePerm_of_mark hm)]
    · rw [show s₂ φ = r₂ φ from Subtype.ext (cutMatePerm_of_not_mark hm)]
      exact faceCorner_ratio_matePerm (φ := φ.1) (by simpa using hm)
  obtain ⟨P, hP₁, hP₂, hP₀⟩ := exists_potential_cut (s₂ := s₂) (M := M)
    (FlagMove.isFlagSurface_component C.isFlagSurface_boundary φ₀) hs
    (FlagMove.isConnected_component C.endPerm C.cornerPerm C.matePerm φ₀) (hP.sphere φ₀ h₀)
    ⟨φ₀, Setoid.refl' (flagSetoid C.endPerm C.cornerPerm C.matePerm) φ₀⟩ (σ := fun φ => φ.1.2)
    (fun _ => rfl)
    (fun φ => by obtain ⟨⟨d, _ | _⟩, hd⟩ := φ <;> rfl) (fun _ => rfl)
    (fun φ hφ => Subtype.ext (cutMatePerm_of_mark hφ))
    (fun φ hφ => Subtype.ext (cutMatePerm_of_not_mark hφ)) (fun φ hφ => hφ)
    (fun φ hφ => (mark_boundaryMate φ.1.1.1).trans hφ) hconn hψ hside
  let L : Fin C.size → C.FacePi := fun d =>
    if h : C.OnSphere φ₀ d then ψ (flag h) * (P (flag h))⁻¹ else 1
  have hconst : ∀ φ, ψ (r₀ φ) * (P (r₀ φ))⁻¹ = ψ φ * (P φ)⁻¹ := fun φ => by
    have e : P (r₀ φ) = P φ * ((ψ φ)⁻¹ * ψ (r₀ φ)) := inv_mul_eq_iff_eq_mul.1 (hP₀ φ)
    rw [e]
    group
  refine ⟨L, fun d => ?_, fun d hd hm => ?_⟩
  · by_cases hd : C.OnSphere φ₀ d
    · have hn : C.OnSphere φ₀ (C.next d) := onSphere_next_iff.2 hd
      simp only [L, dif_pos hd, dif_pos hn]
      refine Eq.trans ?_ (hconst (flag hd))
      have e : r₁ (r₀ (flag hd)) = flag hn := Subtype.ext rfl
      rw [← e, hψ, hP₁]
    · simp only [L, dif_neg hd, dif_neg fun h => hd (onSphere_next_iff.1 h)]
  · have hm' : C.OnSphere φ₀ (C.boundaryMate d) := onSphere_boundaryMate_iff.2 hd
    simp only [L, dif_pos hd, dif_pos hm', crossing]
    have e₁ : ψ (flag hd) = C.faceCorner d := rfl
    have e₂ : ψ (r₂ (flag hd)) = C.faceCorner (C.turn d) := rfl
    have e₃ : P (r₂ (flag hd)) = P (flag hd) := by
      have := hP₂ (flag hd)
      rwa [show s₂ (flag hd) = r₂ (flag hd) from
        Subtype.ext (cutMatePerm_of_not_mark
          (show ¬ C.mark d = true by simp [hm]))] at this
    have e₄ : r₀ (r₂ (flag hd)) = flag hm' := Subtype.ext rfl
    rw [← e₄, hconst, e₃, ← e₁, ← e₂]
    group

end PassesEndTest

end NormalSurfaces.Knottedness.PatternedComplex
