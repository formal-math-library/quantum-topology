/-
The regluing along the sides of a closed trace curve and of its twin.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.BandBelow
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.MiddleColour
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.ShadowEnds

/-!
# The regluing along two discs

Let a closed trace curve of the lift and its twin bound two sides, no translate of the twin curve
meet the first side, and translates of one side that meet be equal.  Below, the copies are the
translates of the first side and the kept layer is all outside the translates of the second.
These are the data of a regluing.

## Main results

* `NormalSurfaces.Haken.Naming.exists_regluing_of_sides`: the regluing.

This file contains auxiliary lemmas only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {G : Type} [Group G] {κ : τ × Fin 4 → G} {hκ : ∀ f, κ f * κ (g.partner f) = 1}
  {p : CellFlag (liftCoordinates G x) × ℕ} {f : CellFlag (liftCoordinates G x) × ℕ → Bool}

/-- A side is beside a trace of its curve on the geometric side where it is chosen. -/
theorem IsFiniteSide.traceSide_true (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f) {i : Bool}
    (hi : f (traceSide p i) = true) : f (traceSide p true) = i := by
  have h := (jumpsIn_iff f p i).1
    ((hf.jump p.1 p.2 hp).2 (Setoid.refl' (N.lift hκ).traceSetoid p))
  cases i
  · simpa [hi] using h.symm
  · exact hi

/-- A side that no translate of a curve touches has no translate beside that curve. -/
theorem shadow_traceSide_eq_false {r : CellFlag (liftCoordinates G x) × ℕ}
    (hpatch : ∀ a b, (N.lift hκ).patchSetoid a b → f a = f b)
    (hout : ∀ k i, f (traceSide (translateRegion k r) i) = false)
    {a : CellFlag (liftCoordinates G x) × ℕ} {k : G}
    (hk : (N.lift hκ).traceSetoid r (translateRegion k a)) (i : Bool) :
    shadow f (traceSide (flagBelow a.1, a.2) i) = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  obtain ⟨l, hl⟩ := (shadow_below f (traceSide a i)).1 h
  have hc := N.traceSetoid_translate hκ (l * k⁻¹) hk
  rw [translateRegion_mul, inv_mul_cancel_right] at hc
  have e := hpatch _ _ ((N.lift hκ).patchSetoid_traceSide hc i)
  exact Bool.false_ne_true ((hout _ i).symm.trans (e.trans hl))

/-- **The data of the regluing along two discs.** -/
theorem exists_regluing_of_sides {u : τ → Fin 4 → ZMod 2} (hu : IsVertexColour g x u)
    (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f)
    {f₂ : CellFlag (liftCoordinates G x) × ℕ → Bool}
    (hf₂ : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass ((N.lift hκ).twin p)) f₂)
    (heq : ∀ a b r, f (translateRegion a r) = true → f (translateRegion b r) = true →
      ∀ r', f (translateRegion a r') = f (translateRegion b r'))
    (heq₂ : ∀ a b r, f₂ (translateRegion a r) = true → f₂ (translateRegion b r) = true →
      ∀ r', f₂ (translateRegion a r') = f₂ (translateRegion b r'))
    (hout : ∀ k i, f (traceSide (translateRegion k ((N.lift hκ).twin p)) i) = false)
    (straight j : Bool) (hj : f (traceSide p j) = true)
    (hj₂ : f₂ (traceSide ((N.lift hκ).twin p) (j ^^ straight)) = true) :
    ∃ R : N.Regluing u, R.flip = straight ∧ R.mem true = shadow f ∧
      R.mem false = fun r => !shadow f₂ r := by
  let L := N.lift hκ
  have hp' : L.IsTrace (L.twin p).1 (L.twin p).2 := L.isTrace_twin hp
  let m : Bool → CellFlag x × ℕ → Bool := fun ℓ r => if ℓ then shadow f r else !shadow f₂ r
  have hneg : ∀ (F : CellFlag x × ℕ → Bool) q, jumpsIn (fun r => !F r) q ↔ jumpsIn F q :=
    fun F q => by simp [jumpsIn]
  -- the two layers end below the translates of the two curves
  have hend : ∀ ℓ (a : CellFlag (liftCoordinates G x) × ℕ),
      L.IsTrace a.1 a.2 → (jumpsIn (m ℓ) (flagBelow a.1, a.2) ↔
      ∃ k, L.traceSetoid (if ℓ then p else L.twin p) (translateRegion k a)) := fun ℓ a ha => by
    cases ℓ
    · exact (hneg _ _).trans (jumpsIn_shadow_iff hp' hf₂ heq₂ ha)
    · exact jumpsIn_shadow_iff hp hf heq ha
  have hswap : ∀ ℓ (a : CellFlag (liftCoordinates G x) × ℕ),
      L.IsTrace a.1 a.2 → jumpsIn (m ℓ) (flagBelow a.1, a.2) →
      jumpsIn (m (!ℓ)) (flagBelow (L.twin a).1, (L.twin a).2) := fun ℓ a ha h => by
    obtain ⟨k, hk⟩ := (hend ℓ a ha).1 h
    refine (hend (!ℓ) _ (L.isTrace_twin ha)).2 ⟨k, ?_⟩
    have h' := L.twin_traceSetoid hk
    rw [N.twin_translate hκ] at h'
    cases ℓ
    · simpa [L, (N.lift hκ).twin_twin hp] using h'
    · exact h'
  have habsent : ∀ (a : CellFlag (liftCoordinates G x) × ℕ),
      L.IsTrace a.1 a.2 → jumpsIn (m false) (flagBelow a.1, a.2) →
      ∀ i, shadow f (traceSide (flagBelow a.1, a.2) i) = false := fun a ha h i => by
    obtain ⟨k, hk⟩ := (hend false a ha).1 h
    exact shadow_traceSide_eq_false hf.patch hout hk i
  have hone : ∀ (a : CellFlag (liftCoordinates G x) × ℕ),
      L.IsTrace a.1 a.2 → ¬ (jumpsIn (m true) (flagBelow a.1, a.2) ∧
      jumpsIn (m false) (flagBelow a.1, a.2)) := fun a ha h =>
    (jumpsIn_iff _ _ true).1 h.1 ((habsent a ha h.2 true).trans (habsent a ha h.2 _).symm)
  have habove : ∀ q : CellFlag x × ℕ, N.IsTrace q.1 q.2 →
      ∃ a : CellFlag (liftCoordinates G x) × ℕ, L.IsTrace a.1 a.2 ∧ (flagBelow a.1, a.2) = q :=
    fun q hq => ⟨(liftFlag q.1 1, q.2), (N.isTrace_lift hκ _ _).2 hq, rfl⟩
  obtain ⟨R, hR, hflip⟩ : ∃ R : N.Regluing u, R.mem = m ∧ R.flip = straight := ⟨
    { mem := m
      patch := fun ℓ a b h => by
        cases ℓ
        · exact congrArg (fun v => !v) (shadow_patch hκ hf₂.patch h)
        · exact shadow_patch hκ hf.patch h
      twin := fun ℓ q hq h => by
        obtain ⟨a, ha, rfl⟩ := habove q hq
        refine ⟨!ℓ, ?_⟩
        rw [← N.twin_below hκ]
        exact hswap ℓ a ha h
      absent := fun q hq h i => by
        obtain ⟨a, ha, rfl⟩ := habove q hq
        exact habsent a ha h i
      side₀ := middleColour u (flagBelow p.1, p.2)
      middle := fun ℓ q hq h => by
        obtain ⟨a, ha, rfl⟩ := habove q hq
        obtain ⟨k, hk⟩ := (hend ℓ a ha).1 h
        have e := middleColour_congr hu (traceSetoid_below hk)
        refine e.symm.trans ?_
        cases ℓ
        · show middleColour u (flagBelow (L.twin p).1, (L.twin p).2) = _
          rw [N.twin_below hκ]
          exact middleColour_twin hu ((N.isTrace_lift hκ _ _).1 hp)
        · rfl
      flip := straight
      junction := fun ℓ ℓ' q hq h h' => by
        obtain ⟨a, ha, rfl⟩ := habove q hq
        have hat := L.isTrace_twin ha
        rw [← N.twin_below hκ] at h' ⊢
        have hs := hswap ℓ a ha h
        obtain rfl : ℓ' = !ℓ := by
          cases ℓ <;> cases ℓ'
          exacts [absurd ⟨hs, h'⟩ (hone _ hat), rfl, rfl, absurd ⟨h', hs⟩ (hone _ hat)]
        have hside : ∀ b : CellFlag (liftCoordinates G x) × ℕ,
            L.IsTrace b.1 b.2 → ∀ ℓ, jumpsIn (m ℓ) (flagBelow b.1, b.2) →
            presentSide (m ℓ) (flagBelow b.1, b.2) = if ℓ then j else !(j ^^ straight) :=
          fun b hb ℓ hbj => by
            cases ℓ
            · obtain ⟨k, hk⟩ := (hend _ b hb).1 hbj
              have e := presentSide_shadow hp' hf₂ heq₂ hb hk
              rw [hf₂.traceSide_true hp' hj₂] at e
              exact congrArg (fun v => !v) e
            · obtain ⟨k, hk⟩ := (hend _ b hb).1 hbj
              exact (presentSide_shadow hp hf heq hb hk).trans (hf.traceSide_true hp hj)
        rw [hside a ha ℓ h, hside _ hat _ h']
        cases ℓ <;> cases j <;> cases straight <;> rfl }, rfl, rfl⟩
  exact ⟨R, hflip, by rw [hR]; rfl, by rw [hR]; rfl⟩

end NormalSurfaces.Haken.Naming
