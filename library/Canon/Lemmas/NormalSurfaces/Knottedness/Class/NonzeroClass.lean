/-
An integral surface of non-zero class.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Dimension
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.DualPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent
import Mathlib.Tactic.LinearCombination

/-!
# A non-zero class exists

When the caps make spheres and some component of the boundary is no sphere, a rational cocycle
that is not null can be changed by the changes of heights at the vertices until it avoids the
caps, and a multiple of it is integral. So there is a two-sided surface of non-zero class.

## Main results

* `PatternedComplex.exists_intCocycle_not_isNull`: an integral cocycle avoiding the caps that is
  not null.
* `PatternedComplex.exists_pattern_not_isNull`: a two-sided pattern of non-zero class.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex}

/-- The changes of a height for each vertex are a cocycle. -/
theorem isCocycle_of_vertexSetoid {A : Type*} [AddCommGroup A] {g : Fin C.size → A}
    (hg : ∀ d e, C.vertexSetoid d e → g d = g e) :
    C.IsCocycle fun d => g (C.next d) - g d where
  flip d := by
    rw [next_flip, ← hg d (C.rot d) (Relation.EqvGen.rel _ _ (Or.inl rfl)),
      hg (C.flip d) (C.next d) (Relation.EqvGen.rel _ _ (Or.inl rfl)), neg_sub]
  glue d hd := by
    have hd' : C.kind (C.next d) = .glued := (C.kind_next d).trans hd
    rw [← hg d (C.next (C.glue d)) (Relation.EqvGen.rel _ _ (Or.inr ⟨hd, rfl⟩)),
      hg (C.next d) (C.glue d)
        (Relation.EqvGen.rel _ _ (Or.inr ⟨hd', (C.next_glue_next d hd).symm⟩)),
      neg_sub]
  rim d := by
    simp only [Finset.sum_sub_distrib, sub_eq_zero]
    exact Finset.sum_equiv C.next (fun e => by simp [SameRegion, -next_apply]) fun e _ => rfl

/-- **A cocycle changed to avoid caps.** When the caps make spheres and each vertex is one point of
the boundary, every rational cocycle differs from one that is zero on caps by a null one. -/
theorem exists_cocycle_zero_on_caps (hreg : C.HasRegularVertices) (hS : C.HasSeparateCaps)
    (hcaps : C.HasSphereCaps) {w : Fin C.size → ℚ} (hw : C.IsCocycle w) :
    ∃ v, C.IsCocycle v ∧ (∀ d, C.kind d = .cap → v d = 0) ∧ C.IsNull (w - v) := by
  classical
  let c : C.BoundaryFlag → ℚ := fun φ =>
    if C.kind φ.1.1 = .cap then (if φ.2 then -w φ.1.1 else w φ.1.1) else 0
  have hmate : ∀ φ : C.BoundaryFlag, C.kind (C.boundaryMate φ.1.1) = C.kind φ.1.1 := fun φ =>
    hS.kind_eq_of_flagSetoid (flagSetoid_apply₂ C.endPerm C.cornerPerm C.matePerm φ)
  have hc : IsCochain C.endPerm C.matePerm c := by
    refine ⟨fun φ => ?_, fun φ => ?_⟩
    · obtain ⟨d, _ | _⟩ := φ <;> by_cases hd : C.kind d.1 = .cap <;> simp [c, hd]
    · obtain ⟨d, b⟩ := φ
      have hk : C.kind (C.boundaryMate d.1) = C.kind d.1 := hmate (d, b)
      have hn := apply_boundaryMate_eq_neg hw.flip hw.glue d.2
      cases b <;> by_cases hd : C.kind d.1 = .cap <;> simp [c, hk, hn, hd]
  obtain ⟨f, hf⟩ := hw.exists_rimPrimitive
  have hcl : FlagSurface.IsClosed C.endPerm C.cornerPerm c := by
    refine FlagSurface.isClosed_of_exists (P := fun φ : C.BoundaryFlag =>
      if C.kind φ.1.1 = .cap then (if φ.2 then f (C.next φ.1.1) else f φ.1.1) else 0) ?_ ?_
    · rintro ⟨⟨d, hd⟩, _ | _⟩
      · obtain ⟨e, rfl⟩ := C.next.surjective d
        simp [cornerPerm_tail, -next_apply, show C.kind (C.next e) = C.kind e from
          C.kind_next e]
      · simp [cornerPerm_head, show C.kind (C.next d) = C.kind d from C.kind_next d, -next_apply]
    · rintro ⟨⟨d, hd⟩, _ | _⟩ <;> by_cases h : C.kind d = .cap <;>
        simp [c, h, hf, -next_apply]
  obtain ⟨P, hP₁, hP₂, hP₀⟩ := FlagMove.isExact_of_component (c := c) fun φ₀ => by
    by_cases hφ : C.kind φ₀.1.1 = .cap
    · exact isExact_rat_of_one_le_eulerChar
        (FlagMove.isFlagSurface_component C.isFlagSurface_boundary φ₀)
        (FlagMove.isConnected_component _ _ _ φ₀) ⟨fun x => hc.apply₀ x.1, fun x => hc.apply₂ x.1⟩
        (FlagMove.isClosed_component hcl φ₀) (by rw [hcaps φ₀ hφ]; norm_num)
    · refine ⟨0, fun _ => rfl, fun _ => rfl, fun x => ?_⟩
      have hx : C.kind x.1.1.1 ≠ .cap := by
        rw [hS.kind_eq_of_flagSetoid (φ := φ₀) x.2]
        exact hφ
      simp [c, hx]
  have hpoint : ∀ φ ψ, C.vertexSetoid (C.tailDart φ) (C.tailDart ψ) → P φ = P ψ := fun φ ψ h =>
    circleSetoid_le (r := Setoid.ker P) (fun x => (hP₁ x).symm) (fun x => (hP₂ x).symm)
      (hreg φ ψ h)
  let gq : Quotient C.vertexSetoid → ℚ := fun q =>
    if h : ∃ φ, (⟦C.tailDart φ⟧ : Quotient C.vertexSetoid) = q then P h.choose else 0
  have hgq : ∀ φ, gq ⟦C.tailDart φ⟧ = P φ := fun φ => by
    have h : ∃ ψ, (⟦C.tailDart ψ⟧ : Quotient C.vertexSetoid) = ⟦C.tailDart φ⟧ := ⟨φ, rfl⟩
    simp only [gq, dif_pos h]
    exact hpoint _ _ (Quotient.exact h.choose_spec)
  let g : Fin C.size → ℚ := fun d => gq ⟦d⟧
  have hg : ∀ d e, C.vertexSetoid d e → g d = g e := fun d e h =>
    congrArg gq (Quotient.sound h)
  have hco := isCocycle_of_vertexSetoid hg
  refine ⟨fun d => w d - (g (C.next d) - g d), ⟨fun d => ?_, fun d hd => ?_, fun d => ?_⟩,
    fun d hd => ?_, ⟨g, hg, fun d => ?_⟩⟩
  · linear_combination hw.flip d - hco.flip d
  · linear_combination hw.glue d hd - hco.glue d hd
  · rw [Finset.sum_sub_distrib, hw.rim, hco.rim, sub_zero]
  · have hne : C.kind d ≠ .glued := by rw [hd]; decide
    have h0 : P (⟨d, hne⟩, false) = g d := (hgq (⟨d, hne⟩, false)).symm
    have h1 : P (⟨d, hne⟩, true) = g (C.next d) := (hgq (⟨d, hne⟩, true)).symm
    have h2 := hP₀ (⟨d, hne⟩, false)
    simp only [c, hd, if_true, Bool.false_eq_true, if_false, endPerm_apply, Bool.not_false, h0,
      h1] at h2
    linarith
  · simp only [Pi.sub_apply]
    ring

/-- **An integral cocycle avoiding the caps that is not null**, when some component of the
boundary is no sphere. -/
theorem exists_intCocycle_not_isNull (hC : C.IsSpherical) (hL : C.HasDiscLinks)
    (hreg : C.HasRegularVertices) (hS : C.HasSeparateCaps) (hcaps : C.HasSphereCaps)
    (hb : C.HasConnectedBoundary) {φ₀ : C.BoundaryFlag} (hφ₀ : ¬ C.IsSphereAt φ₀) :
    ∃ w : Fin C.size → ℤ, C.IsCocycle w ∧ (∀ d, C.kind d = .cap → w d = 0) ∧ ¬ C.IsNull w := by
  classical
  obtain ⟨w₀, hw₀, hnull⟩ := exists_cocycle_not_isNull hC hL hS hb hφ₀
  obtain ⟨w, hw, hcap, hsub⟩ := exists_cocycle_zero_on_caps hreg hS hcaps hw₀
  set N : ℕ := ∏ d, (w d).den with hN
  have hN0 : (N : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun d _ => (w d).den_nz)
  have hint : ∀ d, ∃ z : ℤ, (N : ℚ) * w d = z := fun d => by
    refine ⟨(∏ e ∈ Finset.univ.erase d, (w e).den : ℕ) * (w d).num, ?_⟩
    rw [hN, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d), Nat.cast_mul, Int.cast_mul,
      Int.cast_natCast, ← Rat.mul_den_eq_num (w d)]
    ring
  choose z hz using hint
  refine ⟨z, ⟨fun d => ?_, fun d hd => ?_, fun d => ?_⟩, fun d hd => ?_, fun h => hnull ?_⟩
  · apply Int.cast_injective (α := ℚ)
    rw [Int.cast_neg, ← hz, ← hz, hw.flip, mul_neg]
  · apply Int.cast_injective (α := ℚ)
    rw [Int.cast_neg, ← hz, ← hz, hw.glue d hd, mul_neg]
  · apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum, Int.cast_zero, Finset.sum_congr rfl fun e _ => (hz e).symm,
      ← Finset.mul_sum, hw.rim, mul_zero]
  · apply Int.cast_injective (α := ℚ)
    rw [← hz, hcap d hd, mul_zero, Int.cast_zero]
  · obtain ⟨g, hg, hgw⟩ := h
    have hnw : C.IsNull w := by
      refine ⟨fun d => (g d : ℚ) / N, fun d e h => by simp [hg d e h], fun d => ?_⟩
      simp only [hgw, Int.cast_add, ← hz]
      field_simp
    simpa using hsub.add hnw

/-- **A two-sided surface of non-zero class exists** when some component of the boundary is no
sphere. -/
theorem exists_pattern_not_isNull (hC : C.IsSpherical) (hL : C.HasDiscLinks)
    (hreg : C.HasRegularVertices) (hS : C.HasSeparateCaps) (hcaps : C.HasSphereCaps)
    (hb : C.HasConnectedBoundary) {φ₀ : C.BoundaryFlag} (hφ₀ : ¬ C.IsSphereAt φ₀) :
    ∃ (P : C.Pattern) (s : Point P.count → Bool), P.IsCoorientation s ∧
      ¬ C.IsNull (P.signedCount s) ∧ ∀ p, (P.arc p).1 ≠ p.1 := by
  obtain ⟨w, hw, hcap, hnull⟩ := exists_intCocycle_not_isNull hC hL hreg hS hcaps hb hφ₀
  obtain ⟨P, s, hs, hsw, -, harc⟩ := hw.exists_pattern hC hcap
  exact ⟨P, s, hs, hsw ▸ hnull, harc⟩

end NormalSurfaces.Knottedness.PatternedComplex
