/-
The periodic side between a periodic line and the line of its twins.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.BandRegluing
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.PeriodicLine

/-!
# Wall bands

A wall band is a periodic side between a periodic line and the line of its twins in one
component.  A periodic set of regions of the component that changes at ends alone changes at both
lines or at neither, and at neither if it misses the band, when it is empty; so the band is one
piece and a translate with a piece off it shares no end.

## Main definitions

* `NormalSurfaces.Haken.Naming.IsWallBand`: the band of a periodic line.

## Main results

* `NormalSurfaces.Haken.Naming.IsWallBand.jumpsIn_iff_twin`: changes at both lines or neither.
* `NormalSurfaces.Haken.Naming.IsWallBand.eq_false_of_disjoint`: nothing else ends there.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}

/-- Regions of the component of a periodic line between it and the line of its twins. -/
structure IsWallBand (N : Naming g hx) (hκ : ∀ f, κ f * κ (g.partner f) = 1) (k : G) (n : ℕ)
    (f : ℤ → CellFlag (liftCoordinates G x) × ℕ)
    (U : CellFlag (liftCoordinates G x) × ℕ → Bool) : Prop where
  /-- The line. -/
  line : N.IsPeriodicLine hκ k n f
  /-- Its twins are in the component. -/
  wall : flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) ((N.lift hκ).twin (f 0)).1 (f 0).1
  /-- The regions are a periodic side of the two lines. -/
  side : N.IsPeriodicSide hκ k
    (Set.range f ∪ Set.range fun i => (N.lift hκ).twin (f i)) U
  /-- They are in the component. -/
  supp : ∀ a, U a = true → flagSetoid (endPerm (liftCoordinates G x))
    (sidePerm (liftCoordinates G x)) ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
    (f 0).1 a.1

variable {N : Naming g hx} {hκ : ∀ f, κ f * κ (g.partner f) = 1}

/-- A translation keeps or moves a periodic line as its first trace. -/
theorem IsPeriodicLine.traceSetoid_translate_iff {k : G} {n : ℕ}
    {f : ℤ → CellFlag (liftCoordinates G x) × ℕ} (hf : N.IsPeriodicLine hκ k n f)
    (s : CellFlag (liftCoordinates G x) × ℕ) :
    (N.lift hκ).traceSetoid (f 0) (translateRegion k s) ↔ (N.lift hκ).traceSetoid (f 0) s := by
  refine ⟨fun h => ?_, fun h => Setoid.trans' _ ?_ (N.traceSetoid_translate hκ k h)⟩
  · have h' := N.traceSetoid_translate hκ k⁻¹ h
    rw [translateRegion_inv_translateRegion] at h'
    have e : translateRegion k⁻¹ (f 0) = f (0 - n) := by
      rw [show f 0 = translateRegion k (f (0 - n)) by rw [hf.shift, sub_add_cancel],
        translateRegion_inv_translateRegion]
    rw [e] at h'
    exact Setoid.trans' _ (hf.traceSetoid _) h'
  · rw [hf.shift]
    exact hf.traceSetoid _

namespace IsWallBand

variable {k : G} {n : ℕ} {f : ℤ → CellFlag (liftCoordinates G x) × ℕ}
  {U : CellFlag (liftCoordinates G x) × ℕ → Bool} (hB : N.IsWallBand hκ k n f U)
include hB

/-- It ends at the two curves alone. -/
theorem jump {a : CellFlag (liftCoordinates G x) × ℕ} (ha : (N.lift hκ).IsTrace a.1 a.2) :
    jumpsIn U a ↔ (N.lift hκ).traceSetoid (f 0) a ∨
      (N.lift hκ).traceSetoid ((N.lift hκ).twin (f 0)) a := by
  refine (hB.side.jump a.1 a.2 ha).trans ?_
  rw [Set.mem_union, hB.line.range_eq, hB.line.twin.range_eq]
  rfl

/-- An end is at one of its ends' curves or their twins. -/
theorem jump_iff_of_jump {a s : CellFlag (liftCoordinates G x) × ℕ}
    (ha : (N.lift hκ).IsTrace a.1 a.2) (hja : jumpsIn U a) (hs : (N.lift hκ).IsTrace s.1 s.2) :
    jumpsIn U s ↔ (N.lift hκ).traceSetoid a s ∨
      (N.lift hκ).traceSetoid ((N.lift hκ).twin a) s := by
  rw [hB.jump hs]
  rcases (hB.jump ha).1 hja with e | e
  · exact or_congr ⟨Setoid.trans' _ (Setoid.symm' _ e), Setoid.trans' _ e⟩
      ⟨Setoid.trans' _ (Setoid.symm' _ ((N.lift hκ).twin_traceSetoid e)),
        Setoid.trans' _ ((N.lift hκ).twin_traceSetoid e)⟩
  · have e' := (N.lift hκ).twin_traceSetoid e
    rw [(N.lift hκ).twin_twin (hB.line.isTrace 0)] at e'
    exact or_comm.trans (or_congr ⟨Setoid.trans' _ (Setoid.symm' _ e), Setoid.trans' _ e⟩
      ⟨Setoid.trans' _ (Setoid.symm' _ e'), Setoid.trans' _ e'⟩)

/-- An end and its twin are in the component. -/
theorem flagSetoid_of_jump {a : CellFlag (liftCoordinates G x) × ℕ}
    (ha : (N.lift hκ).IsTrace a.1 a.2) (hja : jumpsIn U a) :
    flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
        ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) (f 0).1 a.1 ∧
      flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
        ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) (f 0).1
          ((N.lift hκ).twin a).1 := by
  rcases (hB.jump ha).1 hja with e | e
  · exact flagSetoid_twin_of_traceSetoid hB.wall e
  · have e' := (N.lift hκ).twin_traceSetoid e
    rw [(N.lift hκ).twin_twin (hB.line.isTrace 0)] at e'
    obtain ⟨h₁, h₂⟩ := flagSetoid_twin_of_traceSetoid hB.wall e'
    rw [(N.lift hκ).twin_twin ha] at h₂
    exact ⟨h₂, h₁⟩

variable {K : CellFlag (liftCoordinates G x) × ℕ → Bool}
  (hpatch : ∀ a b, (N.lift hκ).patchSetoid a b → K a = K b)
  (hregion : ∀ a, K a = true → (N.lift hκ).IsRegion a.1 a.2)
  (hwall : ∀ a, K a = true → flagSetoid (endPerm (liftCoordinates G x))
    (sidePerm (liftCoordinates G x)) ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
    (f 0).1 a.1)
  (hends : ∀ a, (N.lift hκ).IsTrace a.1 a.2 → jumpsIn K a → jumpsIn U a)
include hpatch hregion hwall hends

/-- A set that changes at ends alone is periodic. -/
theorem periodic_of_ends (r : CellFlag (liftCoordinates G x) × ℕ) :
    K (translateRegion k r) = K r := by
  refine hB.line.periodic_of_jump hpatch hregion hwall (fun a ha => ?_) r
  have key : ∀ a, (N.lift hκ).IsTrace a.1 a.2 → (jumpsIn K a ↔
      (jumpsIn K (f 0) ∧ (N.lift hκ).traceSetoid (f 0) a) ∨
        (jumpsIn K ((N.lift hκ).twin (f 0)) ∧
          (N.lift hκ).traceSetoid ((N.lift hκ).twin (f 0)) a)) := fun a ha => by
    refine ⟨fun h => ((hB.jump ha).1 (hends a ha h)).imp
      (fun e => ⟨(jumpsIn_congr hpatch e).2 h, e⟩) fun e => ⟨(jumpsIn_congr hpatch e).2 h, e⟩,
      fun h => ?_⟩
    rcases h with ⟨h, e⟩ | ⟨h, e⟩ <;> exact (jumpsIn_congr hpatch e).1 h
  rw [key a ha, key _ ((N.isTrace_translate hκ k a).2 ha), hB.line.traceSetoid_translate_iff,
    hB.line.twin.traceSetoid_translate_iff]

variable (hplaced : IsEdgePlaced g κ) {k' : G}
  (hfin : HasFiniteOrbits k' (Prod.fst '' {a | K a = true}))
include hplaced hfin

/-- **It changes at both lines or at neither.** -/
theorem jumpsIn_iff_twin : jumpsIn K (f 0) ↔ jumpsIn K ((N.lift hκ).twin (f 0)) := by
  have hper := hB.periodic_of_ends hpatch hregion hwall hends
  refine ⟨fun h => by_contra fun hno => ?_, fun h => by_contra fun hno => ?_⟩
  · refine hB.line.not_side hplaced hpatch hregion hper hfin fun a ha => ?_
    rw [hB.line.range_eq]
    refine ⟨fun ha' => ?_, fun e => (jumpsIn_congr hpatch e).1 h⟩
    exact ((hB.jump ha).1 (hends a ha ha')).resolve_right
      fun e => hno ((jumpsIn_congr hpatch e).2 ha')
  · refine hB.line.twin.not_side hplaced hpatch hregion hper hfin fun a ha => ?_
    rw [hB.line.twin.range_eq]
    refine ⟨fun ha' => ?_, fun e => (jumpsIn_congr hpatch e).1 h⟩
    exact ((hB.jump ha).1 (hends a ha ha')).resolve_left
      fun e => hno ((jumpsIn_congr hpatch e).2 ha')

variable (hsurf : IsExactSurface (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
  ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)))
include hsurf

/-- **A set off the band that changes at ends alone is empty.** -/
theorem eq_false_of_disjoint (hdisj : ∀ a, K a = true → U a = false)
    (r : CellFlag (liftCoordinates G x) × ℕ) : K r = false := by
  classical
  by_contra hne
  have hr : K r = true := by simpa using hne
  have hper := hB.periodic_of_ends hpatch hregion hwall hends
  have hiff := hB.jumpsIn_iff_twin hpatch hregion hwall hends hplaced hfin
  set M := N.lift hκ
  -- with the band it makes the whole component, or it is the whole component
  let F : CellFlag (liftCoordinates G x) × ℕ → Bool := fun a =>
    K a || (decide (jumpsIn K (f 0)) && U a)
  have hF : ∀ a, M.IsRegion a.1 a.2 → flagSetoid (endPerm (liftCoordinates G x))
      (sidePerm (liftCoordinates G x)) ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
      (f 0).1 a.1 → F a = true := fun a ha hWa => by
    refine (eq_on_component (F := F) (fun a b h => ?_) (fun φ v _ hv => ?_) ha (hregion r hr) hWa
      (hwall r hr)).trans (by simp [F, hr])
    · simp only [F, hpatch a b h, hB.side.patch a b h]
    · by_cases h0 : jumpsIn K (f 0)
      · have hj : jumpsIn U (φ, v) → jumpsIn K (φ, v) := fun hj => by
          rcases (hB.jump (a := (φ, v)) hv).1 hj with e | e
          exacts [(jumpsIn_congr hpatch e).1 h0, (jumpsIn_congr hpatch e).1 (hiff.1 h0)]
        have hj' := hends (φ, v) hv
        have hd := hdisj (φ, v)
        have hd' := hdisj (φ, v + 1)
        simp only [F, h0, decide_true, Bool.true_and]
        simp only [jumpsIn] at hj hj'
        revert hj hj' hd hd'
        cases K (φ, v) <;> cases K (φ, v + 1) <;> cases U (φ, v) <;> cases U (φ, v + 1) <;> simp
      · have hnone : ¬ jumpsIn K (φ, v) := fun hj => by
          rcases (hB.jump (a := (φ, v)) hv).1 (hends _ hv hj) with e | e
          exacts [h0 ((jumpsIn_congr hpatch e).2 hj),
            h0 (hiff.2 ((jumpsIn_congr hpatch e).2 hj))]
        simp only [F, h0, decide_false, Bool.false_and, Bool.or_false]
        exact not_not.1 hnone
  refine hB.line.not_covered hplaced hsurf (T := Prod.fst '' {a | K a = true})
    (T' := Prod.fst '' {a | U a = true}) hfin (fun ψ => ?_) ⟨r.1, r, hr, rfl⟩ hB.side.finite
    fun ψ hψ => ?_
  · constructor
    · rintro ⟨a, ha, e⟩
      refine ⟨translateRegion k⁻¹ a, ?_, by
        show translate k⁻¹ a.1 = ψ
        rw [e, translate_inv_translate]⟩
      show K _ = true
      rw [← hper, translateRegion_mul, mul_inv_cancel, translateRegion_one]
      exact ha
    · rintro ⟨a, ha, rfl⟩
      exact ⟨translateRegion k a, (hper a).trans ha, rfl⟩
  · have h := hF (ψ, flagHeight (M.names 0) ψ) (M.isRegion_flagHeight 0 ψ) hψ
    simp only [F, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    exacts [Or.inl ⟨_, h, rfl⟩, Or.inr ⟨_, h.2, rfl⟩]

end IsWallBand

end NormalSurfaces.Haken.Naming
