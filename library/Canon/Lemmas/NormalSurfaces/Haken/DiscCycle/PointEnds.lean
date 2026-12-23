/-
The sides of the ends of a regluing towards the points.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.TowardName
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Regluing

/-!
# Ends away from the point

When the copies do not turn the colours round, the two layers that end at twins are both on the
side of the points or both on the other.  In the latter case a point there is in neither layer,
and in the regluing with the layers exchanged and reversed both are on the side of the points.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.mem_toward_twin`: both towards a name or both away.
* `NormalSurfaces.Haken.Naming.Regluing.exists_absent_point`: a point in neither layer.
* `NormalSurfaces.Haken.Naming.Regluing.exists_kept_region`: a kept region, where copies end.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming.Regluing

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2} (R : N.Regluing u)

/-- **Both ends are on one side of the points**, when the copies do not turn the colours. -/
theorem mem_toward_twin (hflip : R.flip = false) {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2)
    {ℓ ℓ' : Bool} (hl : jumpsIn (R.mem ℓ) p) (hl' : jumpsIn (R.mem ℓ') (N.twin p)) (t : Bool) :
    R.mem ℓ' (traceSide (N.twin p) (!t)) = R.mem ℓ (traceSide p t) := by
  have h := R.junction ℓ ℓ' p hp hl hl'
  simp only [hflip, Bool.and_false, Bool.xor_false, presentSide] at h
  have e₁ := (jumpsIn_iff _ _ true).1 hl
  have e₂ := (jumpsIn_iff _ _ true).1 hl'
  rw [Bool.not_true] at e₁ e₂
  revert h e₁ e₂
  cases t <;> simp only [Bool.not_true, Bool.not_false] <;>
    generalize R.mem ℓ (traceSide p true) = a <;> generalize R.mem ℓ (traceSide p false) = b <;>
    generalize R.mem ℓ' (traceSide (N.twin p) true) = c <;>
    generalize R.mem ℓ' (traceSide (N.twin p) false) = d <;> revert a b c d <;> decide

variable {G : Type} [Group G] {κ : τ × Fin 4 → G} {hκ : ∀ f, κ f * κ (g.partner f) = 1}

/-- At the twin of an end of the copies the kept layer ends. -/
theorem jumpsIn_twin (hT : (R.lift hκ).IsTight) {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2)
    (hl : jumpsIn (R.mem true) p) : jumpsIn (R.mem false) (N.twin p) := by
  have hψ : flagBelow (liftFlag p.1 (1 : G)) = p.1 := rfl
  have h := hT.copy_twin (liftFlag p.1 1, p.2)
    ((N.isTrace_lift hκ _ p.2).2 (by rwa [hψ])) hl
  change jumpsIn (R.mem false) (flagBelow ((N.lift hκ).twin (liftFlag p.1 1, p.2)).1,
    ((N.lift hκ).twin (liftFlag p.1 1, p.2)).2) at h
  rwa [N.twin_below hκ, hψ] at h

/-- **A point in neither layer**, when both ends are away from the points. -/
theorem exists_absent_point (hflip : R.flip = false) (hT : (R.lift hκ).IsTight)
    {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2) {ℓ ℓ' : Bool} (hl : jumpsIn (R.mem ℓ) p)
    (hl' : jumpsIn (R.mem ℓ') (N.twin p)) {t : Bool} (ht : N.IsToward 2 p t)
    (hlast : ∀ l t, N.IsToward 2 p t →
      R.mem l (p.1, flagHeight N.point p.1) = R.mem l (traceSide p t))
    (hlast' : ∀ l t, N.IsToward 2 (N.twin p) t →
      R.mem l ((N.twin p).1, flagHeight N.point (N.twin p).1) = R.mem l (traceSide (N.twin p) t))
    (haway : R.mem ℓ (traceSide p t) = false) :
    ∃ φ : CellFlag x, R.mem false (φ, flagHeight N.point φ) = false ∧
      R.mem true (φ, flagHeight N.point φ) = false := by
  cases ℓ
  · exact ⟨p.1, (hlast _ _ ht).trans haway, (hlast _ _ ht).trans (R.absent p hp hl t)⟩
  · obtain rfl := R.layer_unique (N.isTrace_twin hp) hl' (R.jumpsIn_twin hT hp hl)
    have ht' := (N.isToward_twin 2 hp t).2 ht
    exact ⟨(N.twin p).1,
      ((hlast' _ _ ht').trans (R.mem_toward_twin hflip hp hl hl' t)).trans haway,
      (hlast' _ _ ht').trans (R.absent _ (N.isTrace_twin hp) hl' _)⟩

/-- **A kept region**, where copies end. -/
theorem exists_kept_region (hT : (R.lift hκ).IsTight) {p : CellFlag x × ℕ}
    (hp : N.IsTrace p.1 p.2) (hl : jumpsIn (R.mem true) p) :
    ∃ r, N.IsRegion r.1 r.2 ∧ R.mem false r = true :=
  ⟨_, N.isRegion_traceSide (N.isTrace_twin hp) _,
    (R.jumpsIn_twin hT hp hl).mem_presentSide.1⟩

end NormalSurfaces.Haken.Naming.Regluing
