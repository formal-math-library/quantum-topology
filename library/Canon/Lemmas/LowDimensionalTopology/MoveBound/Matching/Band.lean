/-
Bands on surfaces given by chord systems.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Flags
import Canon.Lemmas.NormalSurfaces.Pattern.FlagBand

/-!
# Bands on a level

Two chords of a level are cut and their ends are joined the other way.  When the two new chord ends
lie on one polygon with opposite orientations, as they do when a chord of a neighbouring level joins
them, the band cuts that polygon in two, so spheres and discs stay spheres and discs.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.CanBand`: the two new chords have no crossings.
* `LowDimensionalTopology.Matching.Sheet.band`: the surface after the band.

## Main results

* `LowDimensionalTopology.Matching.Sheet.isSpherical_band_of_circle`, `isSpherical_band`.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness NormalSurfaces.FlagMove

variable {n : ℕ} {R : Rim n}

namespace Sheet

variable (S : Sheet R) (k : ZMod n) (a b : Point n)

/-- The pairing after a band between the chords at two points of a level. -/
def bandMate (k' : ZMod n) (p : Point n) : Point n :=
  if k' = k then
    if p = a then b
    else if p = b then a
    else if p = S.mate k a then S.mate k b
    else if p = S.mate k b then S.mate k a
    else S.mate k' p
  else S.mate k' p

/-- Two points of a level may be joined by a band: they are met on both sides, their chords
differ, and no chord separates them. -/
structure CanBand : Prop where
  /-- The first point is on the level. -/
  mem_left : a ∈ R.levelPts S.pts k
  /-- The second point is on the level. -/
  mem_right : b ∈ R.levelPts S.pts k
  /-- The first point is met on both sides. -/
  meets_left : ∀ t, R.Meets a t
  /-- The second point is met on both sides. -/
  meets_right : ∀ t, R.Meets b t
  /-- The two points differ. -/
  ne : a ≠ b
  /-- The two chords differ. -/
  mate_ne : S.mate k a ≠ b
  /-- The other chords do not separate the points. -/
  side_mate : ∀ q ∈ R.levelPts S.pts k, q ≠ a → q ≠ b → q ≠ S.mate k a → q ≠ S.mate k b →
    R.side a b (S.mate k q) = R.side a b q
  /-- The other two ends are not separated either. -/
  side_ends : R.side a b (S.mate k a) = R.side a b (S.mate k b)

variable {S k a b}

namespace CanBand

variable (h : S.CanBand k a b)
include h

/-- The four ends are different. -/
theorem ne_ends : S.mate k a ≠ a ∧ S.mate k b ≠ b ∧ S.mate k b ≠ a ∧ S.mate k a ≠ S.mate k b := by
  refine ⟨S.mate_ne k a h.mem_left, S.mate_ne k b h.mem_right, fun e => h.mate_ne ?_, fun e => ?_⟩
  · rw [← e, S.mate_mate k b h.mem_right]
  · exact h.ne (by
      simpa [S.mate_mate k a h.mem_left, S.mate_mate k b h.mem_right] using congrArg (S.mate k) e)

/-- The values of the new pairing at the four ends. -/
theorem bandMate_apply : S.bandMate k a b k a = b ∧ S.bandMate k a b k b = a ∧
    S.bandMate k a b k (S.mate k a) = S.mate k b ∧
      S.bandMate k a b k (S.mate k b) = S.mate k a := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.ne_ends
  simp [bandMate, h.ne.symm, h₁, h₂, h₃, h₄.symm, h.mate_ne]

omit h in
/-- The pairing stays away from the four ends. -/
theorem bandMate_of_ne {k' : ZMod n} {p : Point n}
    (hp : k' = k → p ≠ a ∧ p ≠ b ∧ p ≠ S.mate k a ∧ p ≠ S.mate k b) :
    S.bandMate k a b k' p = S.mate k' p := by
  by_cases hk : k' = k
  · simp [bandMate, hp hk]
  · simp [bandMate, hk]

/-- The pairing stays at points met on one side only. -/
theorem bandMate_of_not_meets {k' : ZMod n} {p : Point n} {t : Bool} (ht : ¬ R.Meets p t) :
    S.bandMate k a b k' p = S.mate k' p := by
  refine bandMate_of_ne fun _ => ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact ht (h.meets_left t)
  · exact ht (h.meets_right t)
  · exact ht ((S.meets_mate_iff h.mem_left t).2 (h.meets_left t))
  · exact ht ((S.meets_mate_iff h.mem_right t).2 (h.meets_right t))

/-- A point of the level is one of the four ends or is paired as before with another such point. -/
theorem mate_ne_ends {p : Point n} (hp : p ∈ R.levelPts S.pts k)
    (hne : p ≠ a ∧ p ≠ b ∧ p ≠ S.mate k a ∧ p ≠ S.mate k b) :
    S.mate k p ≠ a ∧ S.mate k p ≠ b ∧ S.mate k p ≠ S.mate k a ∧ S.mate k p ≠ S.mate k b := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hne
  refine ⟨fun e => h₃ ?_, fun e => h₄ ?_, fun e => h₁ ?_, fun e => h₂ ?_⟩
  · rw [← e, S.mate_mate k p hp]
  · rw [← e, S.mate_mate k p hp]
  · simpa [S.mate_mate k p hp, S.mate_mate k a h.mem_left] using congrArg (S.mate k) e
  · simpa [S.mate_mate k p hp, S.mate_mate k b h.mem_right] using congrArg (S.mate k) e

/-- The new pairing is one of the level. -/
theorem bandMate_spec (k' : ZMod n) {p : Point n} (hp : p ∈ R.levelPts S.pts k') :
    S.bandMate k a b k' p ∈ R.levelPts S.pts k' ∧
      S.bandMate k a b k' (S.bandMate k a b k' p) = p ∧ S.bandMate k a b k' p ≠ p := by
  have hother : (k' = k → p ≠ a ∧ p ≠ b ∧ p ≠ S.mate k a ∧ p ≠ S.mate k b) →
      S.bandMate k a b k' p ∈ R.levelPts S.pts k' ∧
        S.bandMate k a b k' (S.bandMate k a b k' p) = p ∧ S.bandMate k a b k' p ≠ p := by
    intro hne
    rw [bandMate_of_ne hne, bandMate_of_ne fun e => ?_]
    · exact ⟨S.mate_mem k' p hp, S.mate_mate k' p hp, S.mate_ne k' p hp⟩
    · subst e
      exact h.mate_ne_ends hp (hne rfl)
  by_cases hk : k' = k
  · subst hk
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.ne_ends
    obtain ⟨v₁, v₂, v₃, v₄⟩ := h.bandMate_apply
    by_cases c₁ : p = a
    · subst c₁; rw [v₁, v₂]; exact ⟨h.mem_right, rfl, h.ne.symm⟩
    by_cases c₂ : p = b
    · subst c₂; rw [v₂, v₁]; exact ⟨h.mem_left, rfl, h.ne⟩
    by_cases c₃ : p = S.mate k' a
    · subst c₃; rw [v₃, v₄]; exact ⟨S.mate_mem k' b h.mem_right, rfl, h₄.symm⟩
    by_cases c₄ : p = S.mate k' b
    · subst c₄; rw [v₄, v₃]; exact ⟨S.mate_mem k' a h.mem_left, rfl, h₄⟩
    exact hother fun _ => ⟨c₁, c₂, c₃, c₄⟩
  · exact hother fun e => absurd e hk

/-- No new chord separates the ends of another one. -/
theorem side_bandMate {p q : Point n} (hp : p ∈ R.levelPts S.pts k)
    (hq : q ∈ R.levelPts S.pts k) (hqp : q ≠ p) (hqm : q ≠ S.bandMate k a b k p) :
    R.side p (S.bandMate k a b k p) (S.bandMate k a b k q) =
      R.side p (S.bandMate k a b k p) q := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.ne_ends
  obtain ⟨v₁, v₂, v₃, v₄⟩ := h.bandMate_apply
  have hm := fun {u} hu => h.mate_ne_ends (p := u) hu
  have hxy : R.side (S.mate k a) (S.mate k b) a = R.side (S.mate k a) (S.mate k b) b :=
    R.side_eq_side_swap h₁ h.mate_ne h₃ h₂ h.side_ends
  have hab : ∀ {q}, q ∈ R.levelPts S.pts k → q ≠ a → q ≠ b →
      R.side a b (S.bandMate k a b k q) = R.side a b q := fun {q} hq hqa hqb => by
    by_cases c₃ : q = S.mate k a
    · subst c₃; rw [v₃, h.side_ends]
    by_cases c₄ : q = S.mate k b
    · subst c₄; rw [v₄, h.side_ends]
    rw [bandMate_of_ne fun _ => ⟨hqa, hqb, c₃, c₄⟩, h.side_mate q hq hqa hqb c₃ c₄]
  have hends : ∀ {q}, q ∈ R.levelPts S.pts k → q ≠ S.mate k a → q ≠ S.mate k b →
      R.side (S.mate k a) (S.mate k b) (S.bandMate k a b k q) =
        R.side (S.mate k a) (S.mate k b) q := fun {q} hq hqx hqy => by
    by_cases c₁ : q = a
    · subst c₁; rw [v₁, hxy]
    by_cases c₂ : q = b
    · subst c₂; rw [v₂, hxy]
    have hne : q ≠ a ∧ q ≠ b ∧ q ≠ S.mate k a ∧ q ≠ S.mate k b := ⟨c₁, c₂, hqx, hqy⟩
    rw [bandMate_of_ne fun _ => hne]
    simp only [R.side_trans (S.mate k a) a (S.mate k b), R.side_trans a b (S.mate k b)]
    simp only [R.side_comm (S.mate k a) a]
    rw [S.side_mate h.mem_left hq c₁ hqx,
      S.side_mate h.mem_right hq c₂ hqy, h.side_mate q hq c₁ c₂ hqx hqy]
  by_cases c₁ : p = a
  · subst c₁; rw [v₁] at hqm ⊢; exact hab hq hqp hqm
  by_cases c₂ : p = b
  · subst c₂; rw [v₂] at hqm ⊢; rw [R.side_comm p a, R.side_comm p a]; exact hab hq hqm hqp
  by_cases c₃ : p = S.mate k a
  · subst c₃; rw [v₃] at hqm ⊢; exact hends hq hqp hqm
  by_cases c₄ : p = S.mate k b
  · subst c₄; rw [v₄] at hqm ⊢
    rw [R.side_comm (S.mate k b), R.side_comm (S.mate k b)]
    exact hends hq hqm hqp
  have hne : p ≠ a ∧ p ≠ b ∧ p ≠ S.mate k a ∧ p ≠ S.mate k b := ⟨c₁, c₂, c₃, c₄⟩
  obtain ⟨m₁, m₂, m₃, m₄⟩ := hm hp hne
  rw [bandMate_of_ne fun _ => hne] at hqm ⊢
  have hpab : R.side p (S.mate k p) a = R.side p (S.mate k p) b :=
    R.side_eq_side_swap c₁ c₂ m₁ m₂ (h.side_mate p hp c₁ c₂ c₃ c₄).symm
  have hx := S.side_mate hp h.mem_left (Ne.symm c₁) m₁.symm
  have hy := S.side_mate hp h.mem_right (Ne.symm c₂) m₂.symm
  by_cases d₁ : q = a
  · subst d₁; rw [v₁, hpab]
  by_cases d₂ : q = b
  · subst d₂; rw [v₂, hpab]
  by_cases d₃ : q = S.mate k a
  · subst d₃; rw [v₃, hy, hx, hpab]
  by_cases d₄ : q = S.mate k b
  · subst d₄; rw [v₄, hy, hx, hpab]
  rw [bandMate_of_ne fun _ => ⟨d₁, d₂, d₃, d₄⟩]
  exact S.side_mate hp hq hqp hqm

end CanBand

/-- The surface after a band. -/
abbrev band (S : Sheet R) (k : ZMod n) (a b : Point n) (h : S.CanBand k a b) : Sheet R where
  pts := S.pts
  mate := S.bandMate k a b
  mate_mem k' _ hp := (h.bandMate_spec k' hp).1
  mate_mate k' _ hp := (h.bandMate_spec k' hp).2.1
  mate_ne k' _ hp := (h.bandMate_spec k' hp).2.2
  noncrossing k' p hp q hq h₁ h₂ := by
    refine R.noncrossing_of_side (fun u hu => (h.bandMate_spec k' hu).2.1)
      (fun u hu v hv hvu hvm => ?_) hp hq h₁ h₂
    by_cases hk : k' = k
    · subst hk; exact h.side_bandMate hu hv hvu hvm
    · simp only [CanBand.bandMate_of_ne fun e => absurd e hk] at hvm ⊢
      exact S.side_mate hu hv hvu hvm
  mate_start s := by
    rw [h.bandMate_of_not_meets (t := false) (by simp [Rim.Meets, Rim.startPt]), S.mate_start]
  mate_end s := by
    rw [h.bandMate_of_not_meets (t := true) (by simp [Rim.Meets, Rim.endPt]), S.mate_end]

/-- The change of the end on the double when only some copies have had their band. -/
def stage (h : S.CanBand k a b) (T : Bool → Bool) : Perm (R.Flag S.pts × Bool) :=
  Equiv.prodCongrLeft fun t => cond (T t) (S.band k a b h).changeEnd S.changeEnd

/-- Before any band. -/
theorem stage_false (h : S.CanBand k a b) : stage h (fun _ => false) = S.doubleEnd :=
  Equiv.ext fun _ => rfl

/-- After both bands. -/
theorem stage_true (h : S.CanBand k a b) :
    stage h (fun _ => true) = (S.band k a b h).doubleEnd :=
  Equiv.ext fun _ => rfl

/-- A copy of the band keeps away from the boundary, so it commutes with the change of the
polygon. -/
theorem stage_doublePolygon (h : S.CanBand k a b) (T : Bool → Bool) (u : R.Flag S.pts × Bool) :
    stage h T (S.doublePolygon u) = S.doublePolygon (stage h T u) := by
  obtain ⟨φ, t⟩ := u
  have hcomm : ∀ c : Bool,
      (cond c (S.band k a b h).changeEnd S.changeEnd) (R.changePolygon S.pts φ) =
      R.changePolygon S.pts ((cond c (S.band k a b h).changeEnd S.changeEnd) φ) := by
    intro c
    cases c
    · exact S.isBorderedSurface.comm φ
    · exact (S.band k a b h).isBorderedSurface.comm φ
  simp only [stage, Equiv.prodCongrLeft_apply, doubleSwap_apply]
  by_cases hφ : R.changePolygon S.pts φ = φ
  · have hflip : R.changePolygon S.pts ((cond (T t) (S.band k a b h).changeEnd S.changeEnd) φ) =
        (cond (T t) (S.band k a b h).changeEnd S.changeEnd) φ := by rw [← hcomm, hφ]
    rw [if_pos hφ, if_pos hflip]
    have hnm := (R.changePolygon_eq_self_iff S.pts φ).1 hφ
    have heq : (S.band k a b h).changeEnd φ = S.changeEnd φ := Subtype.ext (by
      simp only [changeEnd_val]
      exact Prod.ext rfl (Prod.ext (h.bandMate_of_not_meets hnm) rfl))
    have hall : ∀ c : Bool,
        (cond c (S.band k a b h).changeEnd S.changeEnd) φ = S.changeEnd φ := fun c => by
      cases c
      · rfl
      · exact heq
    exact Prod.ext ((hall _).trans (hall _).symm) rfl
  · have hflip : R.changePolygon S.pts ((cond (T t) (S.band k a b h).changeEnd S.changeEnd) φ) ≠
        (cond (T t) (S.band k a b h).changeEnd S.changeEnd) φ := by
      rw [← hcomm]
      exact fun e => hφ ((cond (T t) (S.band k a b h).changeEnd S.changeEnd).injective e)
    rw [if_neg hφ, if_neg hflip]
    exact Prod.ext (hcomm _) rfl

/-- The orientation changes with the end in every copy. -/
theorem sign_stage (h : S.CanBand k a b) (T : Bool → Bool) (u : R.Flag S.pts × Bool) :
    R.sign S.pts (stage h T u).1 = !R.sign S.pts u.1 := by
  obtain ⟨χ, s⟩ := u
  simp only [stage, Equiv.prodCongrLeft_apply]
  cases T s
  · exact S.sign_changeEnd χ
  · exact (S.band k a b h).sign_changeEnd χ

/-- The ends of a chord lie in one half of the double: side of the level and copy together. -/
theorem half_stage (h : S.CanBand k a b) (T : Bool → Bool) (u : R.Flag S.pts × Bool) :
    ((stage h T u).1.1.2.2 != (stage h T u).2) = (u.1.1.2.2 != u.2) := by
  obtain ⟨χ, s⟩ := u
  simp only [stage, Equiv.prodCongrLeft_apply]
  cases T s <;> rfl

/-- The two polygons at an end lie in the two halves of the double. -/
theorem half_doublePolygon (S : Sheet R) (u : R.Flag S.pts × Bool) :
    ((S.doublePolygon u).1.1.2.2 != (S.doublePolygon u).2) = !(u.1.1.2.2 != u.2) := by
  rw [doubleSwap_apply]
  by_cases hu : R.changePolygon S.pts u.1 = u.1
  · rw [if_pos hu]; cases u.1.1.2.2 <;> cases u.2 <;> rfl
  · rw [if_neg hu, Rim.changePolygon_val, if_pos]
    · cases u.1.1.2.2 <;> cases u.2 <;> rfl
    · exact not_not.1 fun e => hu ((R.changePolygon_eq_self_iff S.pts u.1).2 e)

/-- The band in one copy. -/
theorem band_stage (h : S.CanBand k a b) {T : Bool → Bool} {s : Bool} (hT : T s = false)
    (hfs : IsFlagSurface (stage h T) (doublePerm (R.changeSide S.pts)) S.doublePolygon)
    {φ ψ : R.Flag S.pts} {t : Bool} (hφ : φ.1 = (k, a, t)) (hψ : ψ.1 = (k, b, t)) :
    NormalSurfaces.FlagMove.band (stage h T) S.doublePolygon (φ, s) (ψ, s) =
      stage h (Function.update T s true) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.ne_ends
  obtain ⟨w₁, w₂, w₃, w₄⟩ := h.bandMate_apply
  set ρ : R.Flag S.pts × Bool → Bool := fun u => u.1.1.2.2 != u.2
  have hρ₀ : ∀ u, ρ (stage h T u) = ρ u := half_stage h T
  have hρ₂ : ∀ u, ρ (S.doublePolygon u) = !ρ u := half_doublePolygon S
  have hρ : ρ (φ, s) = ρ (ψ, s) := by simp [ρ, hφ, hψ]
  have hab : (φ, s) ≠ (ψ, s) := fun e => h.ne (by
    simpa [hφ, hψ] using congrArg (fun u : R.Flag S.pts × Bool => u.1.1.2.1) e)
  have hX : stage h T (φ, s) = (S.changeEnd φ, s) := by simp [stage, hT]
  have hY : stage h T (ψ, s) = (S.changeEnd ψ, s) := by simp [stage, hT]
  obtain ⟨v₁, v₂, v₃, v₄⟩ := repair_apply hfs.invol₀ hfs.ne₀ hab
  rw [hX, hY] at v₃ v₄
  have hval : ∀ u, ρ u = ρ (φ, s) →
      repair (stage h T) (φ, s) (ψ, s) u = stage h (Function.update T s true) u := by
    rintro ⟨χ, s'⟩ hu
    have hnew : ∀ χ : R.Flag S.pts,
        stage h (Function.update T s true) (χ, s) = ((S.band k a b h).changeEnd χ, s) := fun χ => by
      simp [stage]
    by_cases c₁ : ((χ, s') : R.Flag S.pts × Bool) = (φ, s)
    · rw [c₁, v₁, hnew]
      refine Prod.ext (Subtype.ext ?_) rfl
      simp [changeEnd_val, hφ, hψ, band, w₁]
    by_cases c₂ : ((χ, s') : R.Flag S.pts × Bool) = (S.changeEnd φ, s)
    · rw [c₂, v₃, hnew]
      refine Prod.ext (Subtype.ext ?_) rfl
      simp [changeEnd_val, hφ, hψ, band, w₃]
    by_cases c₃ : ((χ, s') : R.Flag S.pts × Bool) = (ψ, s)
    · rw [c₃, v₂, hnew]
      refine Prod.ext (Subtype.ext ?_) rfl
      simp [changeEnd_val, hφ, hψ, band, w₂]
    by_cases c₄ : ((χ, s') : R.Flag S.pts × Bool) = (S.changeEnd ψ, s)
    · rw [c₄, v₄, hnew]
      refine Prod.ext (Subtype.ext ?_) rfl
      simp [changeEnd_val, hφ, hψ, band, w₄]
    rw [repair_of_ne hfs.invol₀ c₁ (by rw [hX]; exact c₂) c₃ (by rw [hY]; exact c₄)]
    by_cases hs : s' = s
    · subst hs
      rw [hnew, stage, Equiv.prodCongrLeft_apply, hT]
      refine Prod.ext (Subtype.ext ?_) rfl
      simp only [cond_false, changeEnd_val, band]
      have ht : χ.1.1 = k → χ.1.2.1 = a ∨ χ.1.2.1 = b ∨ χ.1.2.1 = S.mate k a ∨
          χ.1.2.1 = S.mate k b → False := by
        intro hk hp
        have hb : χ.1.2.2 = t := by simpa [ρ, hφ] using hu
        rcases hp with e | e | e | e
        · exact c₁ (Prod.ext (Subtype.ext (by rw [hφ]; exact Prod.ext hk (Prod.ext e hb))) rfl)
        · exact c₃ (Prod.ext (Subtype.ext (by rw [hψ]; exact Prod.ext hk (Prod.ext e hb))) rfl)
        · exact c₂ (Prod.ext (Subtype.ext (by
            rw [changeEnd_val, hφ]; exact Prod.ext hk (Prod.ext e hb))) rfl)
        · exact c₄ (Prod.ext (Subtype.ext (by
            rw [changeEnd_val, hψ]; exact Prod.ext hk (Prod.ext e hb))) rfl)
      refine Prod.ext rfl (Prod.ext (CanBand.bandMate_of_ne fun hk => ?_).symm rfl)
      exact ⟨fun e => ht hk (.inl e), fun e => ht hk (.inr (.inl e)),
        fun e => ht hk (.inr (.inr (.inl e))), fun e => ht hk (.inr (.inr (.inr e)))⟩
    · simp [stage, Function.update_of_ne hs]
  refine Equiv.ext fun u => ?_
  have hband := fun v hv => band_apply hfs hab hρ₀ hρ₂ hρ (u := v) hv
  rcases exists_half hfs hρ₂ (φ, s) u with hu | ⟨v, hv, rfl⟩
  · rw [(hband u hu).1, hval u hu]
  · rw [(hband v hv).2, hval v hv, stage_doublePolygon]

/-- One copy of the band keeps spheres, when it joins two points of one polygon with opposite
orientations. -/
theorem isSpherical_stage [NeZero n] (h : S.CanBand k a b) {T : Bool → Bool} {s : Bool}
    (hT : T s = false)
    (hfs : IsFlagSurface (stage h T) (doublePerm (R.changeSide S.pts)) S.doublePolygon)
    (hsph : NormalSurfaces.FlagMove.IsSpherical (stage h T) (doublePerm (R.changeSide S.pts))
      S.doublePolygon)
    {φ ψ : R.Flag S.pts} {t : Bool} (hφ : φ.1 = (k, a, t)) (hψ : ψ.1 = (k, b, t))
    (hpoly : circleSetoid (R.changeSide S.pts) S.changeEnd φ ψ)
    (hsign : R.sign S.pts φ ≠ R.sign S.pts ψ) :
    IsFlagSurface (stage h (Function.update T s true)) (doublePerm (R.changeSide S.pts))
        S.doublePolygon ∧
      NormalSurfaces.FlagMove.IsSpherical (stage h (Function.update T s true))
        (doublePerm (R.changeSide S.pts)) S.doublePolygon := by
  set ρ : R.Flag S.pts × Bool → Bool := fun u => u.1.1.2.2 != u.2
  have hρ₀ : ∀ u, ρ (stage h T u) = ρ u := half_stage h T
  have hρ₂ : ∀ u, ρ (S.doublePolygon u) = !ρ u := half_doublePolygon S
  have hρ : ρ (φ, s) = ρ (ψ, s) := by simp [ρ, hφ, hψ]
  have hab : (φ, s) ≠ (ψ, s) := fun e => h.ne (by
    simpa [hφ, hψ] using congrArg (fun u : R.Flag S.pts × Bool => u.1.1.2.1) e)
  have hab' : stage h T (φ, s) ≠ (ψ, s) := fun e => h.mate_ne (by
    simpa [stage, hT, changeEnd_val, hφ, hψ] using
      congrArg (fun u : R.Flag S.pts × Bool => u.1.1.2.1) e)
  rw [← band_stage h hT hfs hφ hψ]
  refine ⟨(isFlagSurface_band hfs hab hρ₀ hρ₂ hρ).1,
    NormalSurfaces.FlagMove.isSpherical_band hfs hsph hab hab' hρ₀ hρ₂ hρ (Or.inl ⟨?_,
      fun u => R.sign S.pts u.1, fun u => R.sign_changeSide S.pts u.1, sign_stage h T, hsign⟩)⟩
  let r : Setoid (R.Flag S.pts) := Setoid.comap (fun u => (u, s))
    (circleSetoid (doublePerm (R.changeSide S.pts)) (stage h T))
  refine circleSetoid_le (r := r) (fun u => ?_) (fun u => ?_) hpoly
  · exact circleSetoid_left (doublePerm (R.changeSide S.pts)) (stage h T) (u, s)
  · have e : stage h T (u, s) = (S.changeEnd u, s) := by simp [stage, hT]
    show circleSetoid _ _ (u, s) (S.changeEnd u, s)
    exact e ▸ circleSetoid_right (doublePerm (R.changeSide S.pts)) (stage h T) (u, s)

/-- **Discs and spheres stay so under a band inside a polygon.** The ends of the band lie on one
polygon beside the level, with opposite orientations. -/
theorem isSpherical_band_of_circle [NeZero n] (hS : S.IsSpherical) (h : S.CanBand k a b)
    {φ ψ : R.Flag S.pts} {t : Bool} (hφ : φ.1 = (k, a, t)) (hψ : ψ.1 = (k, b, t))
    (hpoly : circleSetoid (R.changeSide S.pts) S.changeEnd φ ψ)
    (hsign : R.sign S.pts φ ≠ R.sign S.pts ψ) : (S.band k a b h).IsSpherical := by
  have h₀ : IsFlagSurface (stage h fun _ => false) (doublePerm (R.changeSide S.pts))
      S.doublePolygon := by
    rw [stage_false]; exact S.isBorderedSurface.isFlagSurface_double
  obtain ⟨h₁, s₁⟩ := isSpherical_stage h (s := false) rfl h₀ (by rw [stage_false]; exact hS)
    hφ hψ hpoly hsign
  have h₂ := (isSpherical_stage h (T := Function.update (fun _ => false) false true) (s := true)
    rfl h₁ s₁ hφ hψ hpoly hsign).2
  rw [show Function.update (Function.update (fun _ : Bool => false) false true) true true =
    fun _ => true by funext i; cases i <;> rfl, stage_true] at h₂
  exact h₂

/-- **Discs and spheres stay so under a band beside a chord.** The ends of the band are joined by
a chord of a neighbouring level. -/
theorem isSpherical_band [NeZero n] (hS : S.IsSpherical) (h : S.CanBand k a b)
    {φ ψ : R.Flag S.pts} {t : Bool} (hφ : φ.1 = (k, a, t)) (hψ : ψ.1 = (k, b, t))
    (hcup : S.changeEnd (R.changeSide S.pts φ) = R.changeSide S.pts ψ) :
    (S.band k a b h).IsSpherical := by
  refine isSpherical_band_of_circle hS h hφ hψ ?_ ?_
  · have e₂ := circleSetoid_right (R.changeSide S.pts) S.changeEnd (R.changeSide S.pts φ)
    rw [hcup] at e₂
    exact Setoid.trans' _ (circleSetoid_left _ _ φ)
      (Setoid.trans' _ e₂ (Setoid.symm' _ (circleSetoid_left _ _ ψ)))
  · have e := S.sign_changeEnd (R.changeSide S.pts φ)
    rw [hcup, R.sign_changeSide, R.sign_changeSide, Bool.not_not] at e
    rw [← e]
    cases R.sign S.pts φ <;> simp

end Sheet

end LowDimensionalTopology.Matching
