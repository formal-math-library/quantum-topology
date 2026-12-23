/-
Rim runs of the classes of the bundle.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimRuns

/-!
# Rim runs of the classes of the bundle

The curves below the gaps of one class of the bundle end where the gap across the glued region is
outside the class, hence not parallel. So each such side lies in a rim run of strips that has
parallel gaps on one side only, all in the class, and none inward when the class has none.

## Main results

* `PatternedComplex.Pattern.exists_isRimRun_of_bundleClass`: the run.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- **A rim run of a class without inward gaps**, through sides joined to a given one of its
frontier. -/
theorem exists_isRimRun_of_bundleClass (hs : P.IsCoorientation s) {x : Place P.count}
    (hcoh : ∀ y, P.bundleSetoid x y → ¬ P.IsInwardGap s y) {p₀ : Point P.count}
    (hk : C.kind p₀.1 = .glued) (hx₀ : P.bundleSetoid x (P.upperGap s p₀))
    (hpar : P.IsParallelGap (P.upperGap s p₀))
    (hout : ¬ P.IsParallelGap (P.upperGap s (P.gluePoint p₀))) :
    ∃ R, P.IsRimRun s R ∧
      (∀ q ∈ R, ∃ p, (p = p₀ ∨ p = P.arc p₀) ∧ s p = false ∧
        P.rimJoin (P.IsFrontierSide s fun u =>
          P.IsParallelGap (P.upperGap s u) ∧ P.bundleSetoid x (P.upperGap s u)) p q) ∧
      ∀ p, p ∈ R ∨ P.arc p ∈ R → P.IsStrip (P.upperGap s p) ∧
        ¬ P.IsInwardGap s (P.upperGap s p) ∧
        ¬ (P.IsParallelGap (P.upperGap s p) ∧ P.IsParallelGap (P.upperGap s (P.gluePoint p))) ∧
        (P.IsParallelGap (P.upperGap s p) → P.bundleSetoid x (P.upperGap s p)) := by
  let T : Point P.count → Prop := fun u =>
    P.IsParallelGap (P.upperGap s u) ∧ P.bundleSetoid x (P.upperGap s u)
  have hstep : ∀ {y z}, P.IsBundleStep y z → P.bundleSetoid x y → P.bundleSetoid x z := fun h hy =>
    Setoid.trans' _ hy (Relation.EqvGen.rel _ _ h)
  have harc : ∀ p, T (P.arc p) ↔ T p := by
    have key : ∀ p, T p → T (P.arc p) := fun p ⟨h, hb⟩ => by
      simp only [T, upperGap_arc hs h.isStrip]
      exact ⟨h.stripMate, hstep ⟨h, h.stripMate, .inr (.inl rfl)⟩ hb⟩
    exact fun p => ⟨fun h => P.arc_arc p ▸ key _ h, key p⟩
  have hflip : ∀ p, T (P.flipPoint p) ↔ T p := by
    have key : ∀ p, T p → T (P.flipPoint p) := fun p ⟨h, hb⟩ => by
      simp only [T, upperGap_flipPoint hs]
      exact ⟨h.flipGap, hstep ⟨h, h.flipGap, .inl rfl⟩ hb⟩
    exact fun p => ⟨fun h => P.flipPoint_flipPoint p ▸ key _ h, key p⟩
  have hfst : ∀ p, (P.upperGap s p).1 = p.1 := fun p => by
    cases h : s p
    · rw [upperGap_of_down h]
      rfl
    · rw [upperGap_of_up h]
      rfl
  -- one end of the side is seen from below
  obtain ⟨p, hp, hpF⟩ : ∃ p, (p = p₀ ∨ p = P.arc p₀) ∧ P.IsFrontierSide s T p := by
    have hT : T p₀ := ⟨hpar, hx₀⟩
    have hT' : ¬ T (P.gluePoint p₀) := fun h => hout h.1
    cases hsp : s p₀
    · exact ⟨p₀, .inl rfl, hk, hsp, fun e => hT' (e.1 hT)⟩
    · refine ⟨P.arc p₀, .inr rfl, (P.kind_arc p₀).trans hk, by rw [hs.arc, hsp]; rfl,
        fun e => hT' ?_⟩
      rw [harc, ← P.arc_gluePoint, harc] at e
      exact e.1 hT
  obtain ⟨R, hR, hjoin⟩ := exists_isRimRun_subset hs harc hflip hpF
  refine ⟨R, hR, fun q hq => ⟨p, hp, hpF.2.1, (hjoin q hq).2⟩, fun p hp => ?_⟩
  obtain ⟨hpk, hchange⟩ : C.kind p.1 = .glued ∧ ¬ (T p ↔ T (P.gluePoint p)) := by
    rcases hp with hp | hp
    · exact ⟨(hjoin p hp).1.1, (hjoin p hp).1.2.2⟩
    · obtain ⟨hk', -, hch⟩ := (hjoin _ hp).1
      rw [harc, ← P.arc_gluePoint, harc] at hch
      exact ⟨(P.kind_arc p).symm.trans hk', hch⟩
  have hkg : C.kind (P.upperGap s p).1 = .glued := by rw [hfst, hpk]
  have hglue := upperGap_gluePoint hs hpk
  have hnb : ∀ (h₁ : P.IsParallelGap (P.upperGap s p))
      (_ : P.IsParallelGap (P.upperGap s (P.gluePoint p))), T p ↔ T (P.gluePoint p) :=
      fun h₁ h₂ => by
    have hst : P.IsBundleStep (P.upperGap s p) (P.upperGap s (P.gluePoint p)) :=
      ⟨h₁, h₂, .inr (.inr ⟨hkg, hglue⟩)⟩
    exact ⟨fun h => ⟨h₂, hstep hst h.2⟩,
      fun h => ⟨h₁, Setoid.trans' _ h.2 (Setoid.symm' _ (Relation.EqvGen.rel _ _ hst))⟩⟩
  by_cases hTp : T p
  · exact ⟨hTp.1.isStrip, hcoh _ hTp.2, fun h => hchange (hnb h.1 h.2), fun _ => hTp.2⟩
  · obtain ⟨hg, hgx⟩ : T (P.gluePoint p) := by_contra fun h => hchange (iff_of_false hTp h)
    refine ⟨?_, fun h => hcoh _ hgx ?_, fun h => hchange (hnb h.1 h.2),
      fun h => absurd ((hnb h hg).2 ⟨hg, hgx⟩) hTp⟩
    · have := hg.isStrip.glueGap (by rw [hfst, fst_gluePoint, C.kind_glue, hpk])
      rwa [hglue, P.glueGap_glueGap] at this
    · rw [hglue]
      exact h.glueGap hs hkg

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
