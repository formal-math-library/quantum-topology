/-
Invariants of tangles read off the end points. A change of parametrisation, a rescaling of the
box and a smooth family of tangles all match the end points with their faces and their
left-to-right order, so the words of signs on the two boundary lines are invariants of isotopy
with free ends; a fixed-end isotopy moreover keeps the end points of every arc. The relations
between framed tangles imply those between the underlying tangles, so the same invariants hold
for framed tangles.
-/
import Canon.Lemmas.Tangle.EndWord
import Canon.Lemmas.Tangle.Isotopy
import Canon.Tangle.FramedIsotopy
import Mathlib.Topology.Order.IntermediateValue

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Change of parametrisation -/

/-- A change of parametrisation keeps the end points of every arc, up to the bijection between
the arcs. -/
theorem IsReparam.exists_perm_endPoint {T T' : TangleB a c} (h : T.IsReparam T') :
    ∃ σ : Equiv.Perm (Fin a), ∀ e : Fin a × Bool, T'.endPoint (σ e.1, e.2) = T.endPoint e := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  refine ⟨σ, ?_⟩
  rintro ⟨i, b⟩
  cases b
  · show T'.arc (σ i) 0 = T.arc i 0
    rw [h.arc_eq i (left_mem_Icc.2 zero_le_one), h.arc_zero]
  · show T'.arc (σ i) 1 = T.arc i 1
    rw [h.arc_eq i (right_mem_Icc.2 zero_le_one), h.arc_one]

/-- A change of parametrisation matches the end points. -/
theorem IsReparam.exists_endsMatch {T T' : TangleB a c} (h : T.IsReparam T') :
    ∃ σ : Equiv.Perm (Fin a), T.EndsMatch T' σ := by
  obtain ⟨σ, hσ⟩ := h.exists_perm_endPoint
  exact ⟨σ, endsMatch_of_endPoint_eq h.height_eq hσ⟩

/-- A change of parametrisation does not change the image of a tangle. -/
theorem IsReparam.carrier_eq {T T' : TangleB a c} (h : T.IsReparam T') :
    T.carrier = T'.carrier := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  have harc : ∀ i, T'.arc (σ i) '' Icc (0 : ℝ) 1 = T.arc i '' Icc (0 : ℝ) 1 := by
    intro i
    have hd := h.arc_diffeo i
    have e0 : Function.invFun (φ i) 0 = 0 := by
      conv_lhs => rw [← h.arc_zero i]
      exact hd.invFun_apply 0
    have e1 : Function.invFun (φ i) 1 = 1 := by
      conv_lhs => rw [← h.arc_one i]
      exact hd.invFun_apply 1
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨φ i t, hd.mem_Icc (h.arc_zero i) (h.arc_one i) ht, (h.arc_eq i ht).symm⟩
    · rintro ⟨u, hu, rfl⟩
      have ht := hd.invFun.mem_Icc e0 e1 hu
      refine ⟨Function.invFun (φ i) u, ht, ?_⟩
      rw [h.arc_eq i ht, hd.apply_invFun]
  have hcirc : ∀ j, range (T'.circle (τ j)) = range (T.circle j) := by
    intro j
    have hd := h.circle_diffeo j
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨ψ j t, (h.circle_eq j t).symm⟩
    · rintro ⟨u, rfl⟩
      refine ⟨Function.invFun (ψ j) u, ?_⟩
      rw [h.circle_eq j, hd.apply_invFun]
  unfold carrier
  rw [← σ.surjective.iUnion_comp fun i => T'.arc i '' Icc (0 : ℝ) 1,
    ← τ.surjective.iUnion_comp fun j => range (T'.circle j)]
  simp only [harc, hcirc]

/-! ### Rescaling -/

/-- A rescaling of the box matches the end points, arc by arc. -/
theorem IsRescaling.endsMatch {T T' : TangleB a c} (h : T.IsRescaling T') :
    T.EndsMatch T' (Equiv.refl _) := by
  obtain ⟨f, g, h⟩ := h
  have hpt : ∀ e : Fin a × Bool, T'.endPoint e =
      (f (T.endPoint e).1, (T.endPoint e).2.1, g (T.endPoint e).2.2) := fun e => h.arc_eq e.1 _
  refine ⟨fun e => ?_, fun e e' _ hlt => ?_⟩
  · show (T'.endPoint e).2.2 = T'.height ↔ (T.endPoint e).2.2 = T.height
    rw [hpt e, ← h.snd_height]
    exact h.diffeo_snd.strictMono.injective.eq_iff
  · show (T'.endPoint e).1 < (T'.endPoint e').1
    rw [hpt e, hpt e']
    exact h.diffeo_fst.strictMono hlt

/-! ### Smooth families -/

/-- In a smooth family of tangles every end point moves continuously. -/
theorem IsSmoothFamily.continuous_endPoint {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (e : Fin a × Bool) : Continuous fun s => (F s).endPoint e :=
  (hF.contDiff_arc e.1).continuous.comp (continuous_id.prodMk continuous_const)

/-- In a smooth family of tangles no end point changes face. -/
theorem IsSmoothFamily.isTopEnd_iff {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (e : Fin a × Bool) (s : ℝ) : (F s).IsTopEnd e ↔ (F 0).IsTopEnd e := by
  have hz : Continuous fun s => ((F s).endPoint e).2.2 :=
    continuous_snd.comp (continuous_snd.comp (hF.continuous_endPoint e))
  have hpos : 0 < (F 0).height := (F 0).height_pos
  have key : ∀ s, ((F s).endPoint e).2.2 = 0 ∨ ((F s).endPoint e).2.2 = (F 0).height := by
    intro s
    obtain ⟨-, -, -, h⟩ := (F s).endPoint_mem_endLines e
    rw [hF.height_eq s 0] at h
    exact h
  have mixed : ∀ s₁ s₂, ((F s₁).endPoint e).2.2 = 0 →
      ((F s₂).endPoint e).2.2 = (F 0).height → False := by
    intro s₁ s₂ h1 h2
    obtain ⟨s', hs'⟩ : (F 0).height / 2 ∈ range fun s => ((F s).endPoint e).2.2 :=
      mem_range_of_exists_le_of_exists_ge hz ⟨s₁, by rw [h1]; linarith⟩
        ⟨s₂, by rw [h2]; linarith⟩
    have hs'' : ((F s').endPoint e).2.2 = (F 0).height / 2 := hs'
    rcases key s' with h3 | h3
    · rw [h3] at hs''
      linarith
    · rw [h3] at hs''
      linarith
  have top_iff : ∀ s, (F s).IsTopEnd e ↔ ((F s).endPoint e).2.2 = (F 0).height := by
    intro s
    rw [IsTopEnd, hF.height_eq s 0]
  rw [top_iff s, top_iff 0]
  rcases key s with h1 | h1 <;> rcases key 0 with h2 | h2
  · rw [h1, h2]
  · exact (mixed s 0 h1 h2).elim
  · exact (mixed 0 s h2 h1).elim
  · rw [h1, h2]

/-- In a smooth family of tangles two end points on the same face never change their
left-to-right order. -/
theorem IsSmoothFamily.fst_endPoint_lt {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    {e e' : Fin a × Bool} (hface : (F 0).IsTopEnd e ↔ (F 0).IsTopEnd e')
    (hlt : ((F 0).endPoint e).1 < ((F 0).endPoint e').1) (s : ℝ) :
    ((F s).endPoint e).1 < ((F s).endPoint e').1 := by
  by_contra hge
  have hne : e ≠ e' := by
    rintro rfl
    exact lt_irrefl _ hlt
  have hd : Continuous fun s => ((F s).endPoint e').1 - ((F s).endPoint e).1 :=
    (continuous_fst.comp (hF.continuous_endPoint e')).sub
      (continuous_fst.comp (hF.continuous_endPoint e))
  obtain ⟨s', hs'⟩ : (0 : ℝ) ∈ range fun s => ((F s).endPoint e').1 - ((F s).endPoint e).1 :=
    mem_range_of_exists_le_of_exists_ge hd ⟨s, by linarith [not_lt.1 hge]⟩ ⟨0, by linarith⟩
  have hs'' : ((F s').endPoint e').1 - ((F s').endPoint e).1 = 0 := hs'
  refine (F s').fst_endPoint_ne hne ?_ (by linarith)
  rw [hF.isTopEnd_iff e s', hF.isTopEnd_iff e' s']
  exact hface

/-- All members of a smooth family of tangles have matching end points, arc by arc. -/
theorem IsSmoothFamily.endsMatch {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) (s : ℝ) :
    (F 0).EndsMatch (F s) (Equiv.refl _) :=
  ⟨fun e => hF.isTopEnd_iff e s, fun _ _ hface hlt => hF.fst_endPoint_lt hface hlt s⟩

/-! ### The isotopy relations -/

/-- Tangles that are isotopic with free ends have matching end points: some bijection between
their arcs matches the faces of the end points and their left-to-right order on each face. -/
theorem FreeEndIsotopic.exists_endsMatch {T T' : TangleB a c} (h : T.FreeEndIsotopic T') :
    ∃ σ : Equiv.Perm (Fin a), T.EndsMatch T' σ := by
  obtain ⟨T₁, hr, F, hF, h0, h1⟩ := h
  obtain ⟨σ₀, hσ₀⟩ := h0.exists_endsMatch
  obtain ⟨σ₁, hσ₁⟩ := h1.exists_endsMatch
  exact ⟨_, ((hr.endsMatch.trans hσ₀).trans (hF.endsMatch 1)).trans hσ₁⟩

/-- The word of signs on the top line is invariant under isotopy with free ends. -/
theorem FreeEndIsotopic.topWord_eq {T T' : TangleB a c} (h : T.FreeEndIsotopic T') :
    T.topWord = T'.topWord := by
  obtain ⟨σ, hσ⟩ := h.exists_endsMatch
  exact hσ.topWord_eq

/-- The word of signs on the bottom line is invariant under isotopy with free ends. -/
theorem FreeEndIsotopic.botWord_eq {T T' : TangleB a c} (h : T.FreeEndIsotopic T') :
    T.botWord = T'.botWord := by
  obtain ⟨σ, hσ⟩ := h.exists_endsMatch
  exact hσ.botWord_eq

/-- The word of signs on the top line is invariant under isotopy. -/
theorem IsotopicB.topWord_eq {T T' : TangleB a c} (h : T.IsotopicB T') : T.topWord = T'.topWord :=
  h.freeEndIsotopic.topWord_eq

/-- The word of signs on the bottom line is invariant under isotopy. -/
theorem IsotopicB.botWord_eq {T T' : TangleB a c} (h : T.IsotopicB T') : T.botWord = T'.botWord :=
  h.freeEndIsotopic.botWord_eq

/-- The word of signs on the top line is invariant under fixed-end isotopy. -/
theorem FixedEndIsotopic.topWord_eq {T T' : TangleB a c} (h : T.FixedEndIsotopic T') :
    T.topWord = T'.topWord :=
  h.isotopic.topWord_eq

/-- The word of signs on the bottom line is invariant under fixed-end isotopy. -/
theorem FixedEndIsotopic.botWord_eq {T T' : TangleB a c} (h : T.FixedEndIsotopic T') :
    T.botWord = T'.botWord :=
  h.isotopic.botWord_eq

/-- The word of signs on the top line is invariant under change of parametrisation. -/
theorem IsReparam.topWord_eq {T T' : TangleB a c} (h : T.IsReparam T') : T.topWord = T'.topWord :=
  h.fixedEndIsotopic.topWord_eq

/-- The word of signs on the bottom line is invariant under change of parametrisation. -/
theorem IsReparam.botWord_eq {T T' : TangleB a c} (h : T.IsReparam T') : T.botWord = T'.botWord :=
  h.fixedEndIsotopic.botWord_eq

/-- The word of signs on the top line is invariant under rescaling of the box. -/
theorem IsRescaling.topWord_eq {T T' : TangleB a c} (h : T.IsRescaling T') :
    T.topWord = T'.topWord :=
  h.endsMatch.topWord_eq

/-- The word of signs on the bottom line is invariant under rescaling of the box. -/
theorem IsRescaling.botWord_eq {T T' : TangleB a c} (h : T.IsRescaling T') :
    T.botWord = T'.botWord :=
  h.endsMatch.botWord_eq

/-- Fixed-end isotopic tangles have the same end points arc by arc, up to a bijection between
their arcs: the isotopy does not change which end points are joined, nor in which direction. -/
theorem FixedEndIsotopic.exists_perm_endPoint {T T' : TangleB a c} (h : T.FixedEndIsotopic T') :
    ∃ σ : Equiv.Perm (Fin a), ∀ e : Fin a × Bool, T'.endPoint (σ e.1, e.2) = T.endPoint e := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  obtain ⟨σ₀, hσ₀⟩ := h0.exists_perm_endPoint
  obtain ⟨σ₁, hσ₁⟩ := h1.exists_perm_endPoint
  have hfix : ∀ e : Fin a × Bool, (F 1).endPoint e = (F 0).endPoint e := by
    rintro ⟨i, b⟩
    cases b
    · exact hE.arc_zero 1 0 i
    · exact hE.arc_one 1 0 i
  refine ⟨σ₀.trans σ₁, fun e => ?_⟩
  rw [Equiv.trans_apply, hσ₁ (σ₀ e.1, e.2), hfix, hσ₀ e]

end TangleB

/-! ### Framed tangles -/

namespace FramedTangleB

variable {a c : ℕ}

/-- A change of parametrisation of framed tangles is one of the underlying tangles. -/
theorem IsReparam.toTangleB {T T' : FramedTangleB a c} (h : T.IsReparam T') :
    T.toTangleB.IsReparam T'.toTangleB := by
  obtain ⟨σ, τ, φ, ψ, h, -, -⟩ := h
  exact ⟨σ, τ, φ, ψ, h⟩

/-- A rescaling of framed tangles is one of the underlying tangles. -/
theorem IsRescaling.toTangleB {T T' : FramedTangleB a c} (h : T.IsRescaling T') :
    T.toTangleB.IsRescaling T'.toTangleB := by
  obtain ⟨f, g, h, -, -⟩ := h
  exact ⟨f, g, h⟩

/-- The underlying tangles of a smooth family of framed tangles form a smooth family. -/
theorem IsSmoothFamily.toTangleB {F : ℝ → FramedTangleB a c} (h : IsSmoothFamily F) :
    TangleB.IsSmoothFamily fun s => (F s).toTangleB :=
  h.1

/-- Fixed-end isotopic framed tangles have fixed-end isotopic underlying tangles. -/
theorem FixedEndIsotopic.toTangleB {T T' : FramedTangleB a c} (h : T.FixedEndIsotopic T') :
    T.toTangleB.FixedEndIsotopic T'.toTangleB := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  exact ⟨fun s => (F s).toTangleB, hF.toTangleB, hE, h0.toTangleB, h1.toTangleB⟩

/-- Isotopic framed tangles have isotopic underlying tangles. -/
theorem IsotopicB.toTangleB {T T' : FramedTangleB a c} (h : T.IsotopicB T') :
    T.toTangleB.IsotopicB T'.toTangleB := by
  obtain ⟨T₁, hr, hfe⟩ := h
  exact TangleB.IsotopicB.of_rescaling hr.toTangleB hfe.toTangleB

/-- Framed tangles that are isotopic with free ends have underlying tangles that are isotopic
with free ends. -/
theorem FreeEndIsotopic.toTangleB {T T' : FramedTangleB a c} (h : T.FreeEndIsotopic T') :
    T.toTangleB.FreeEndIsotopic T'.toTangleB := by
  obtain ⟨T₁, hr, F, hF, h0, h1⟩ := h
  exact ⟨T₁.toTangleB, hr.toTangleB, fun s => (F s).toTangleB, hF.toTangleB, h0.toTangleB,
    h1.toTangleB⟩

/-- The word of signs on the top line is invariant under isotopy with free ends of framed
tangles. -/
theorem FreeEndIsotopic.topWord_eq {T T' : FramedTangleB a c} (h : T.FreeEndIsotopic T') :
    T.topWord = T'.topWord :=
  h.toTangleB.topWord_eq

/-- The word of signs on the bottom line is invariant under isotopy with free ends of framed
tangles. -/
theorem FreeEndIsotopic.botWord_eq {T T' : FramedTangleB a c} (h : T.FreeEndIsotopic T') :
    T.botWord = T'.botWord :=
  h.toTangleB.botWord_eq

/-- Fixed-end isotopic framed tangles have the same end points arc by arc, up to a bijection
between their arcs. -/
theorem FixedEndIsotopic.exists_perm_endPoint {T T' : FramedTangleB a c}
    (h : T.FixedEndIsotopic T') :
    ∃ σ : Equiv.Perm (Fin a), ∀ e : Fin a × Bool, T'.endPoint (σ e.1, e.2) = T.endPoint e :=
  h.toTangleB.exists_perm_endPoint

end FramedTangleB
