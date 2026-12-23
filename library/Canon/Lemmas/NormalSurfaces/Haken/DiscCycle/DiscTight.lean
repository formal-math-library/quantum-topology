/-
The regluing of the shadows of two sides is tight.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.ShadowEnds

/-!
# Tightness of the regluing of two shadows

Let a regluing copy the shadow of a finite side and keep what is outside the shadow of a finite
side of the twin curve, each side with translates equal or disjoint, no translate of the twin
curve being the curve.  A component of the copies, or of what is removed, lies in one translate,
so the lifted regluing is tight.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.isTight_lift_of_shadow`: it is tight.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming.Regluing

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {hκ : ∀ f, κ f * κ (g.partner f) = 1} {x : τ × Fin 10 → ℕ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2} {R : N.Regluing u} {p : CellFlag (liftCoordinates G x) × ℕ}
  {f : CellFlag (liftCoordinates G x) × ℕ → Bool}

/-- A component of a layer does not leave a translate. -/
private theorem eq_translate_of_component {ℓ : Bool}
    (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f)
    (hjump : ∀ q, (N.lift hκ).IsTrace q.1 q.2 →
      (jumpsIn ((R.lift hκ).mem ℓ) q ↔ ∃ k, (N.lift hκ).traceSetoid p (translateRegion k q)))
    {a b : CellFlag (liftCoordinates G x) × ℕ} (h : (R.lift hκ).componentSetoid ℓ a b) (k : G) :
    f (translateRegion k a) = f (translateRegion k b) := by
  induction h with
  | rel a b h =>
    rcases h with h | ⟨q, j, hq, hn, rfl, rfl⟩
    · exact hf.patch _ _ (N.patchSetoid_translate hκ k h)
    · exact hf.eq_traceSide ((N.isTrace_translate hκ k q).2 hq)
        (fun hm => hn ((hjump q hq).2 ⟨k, hm⟩)) j (!j)
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- **The regluing of two shadows is tight.** -/
theorem isTight_lift_of_shadow (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f)
    {f₂ : CellFlag (liftCoordinates G x) × ℕ → Bool}
    (hf₂ : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass ((N.lift hκ).twin p)) f₂)
    (hdis : ∀ a b r, f (translateRegion a r) = true → f (translateRegion b r) = true →
      ∀ r', f (translateRegion a r') = f (translateRegion b r'))
    (hdis₂ : ∀ a b r, f₂ (translateRegion a r) = true → f₂ (translateRegion b r) = true →
      ∀ r', f₂ (translateRegion a r') = f₂ (translateRegion b r'))
    (hnt : ∀ k, ¬ (N.lift hκ).traceSetoid p (translateRegion k ((N.lift hκ).twin p)))
    (hcopy : R.mem true = shadow f) (hkept : R.mem false = fun r => !shadow f₂ r) :
    (R.lift hκ).IsTight := by
  have htw := (N.lift hκ).isTrace_twin hp
  have hc : ∀ q, (N.lift hκ).IsTrace q.1 q.2 → (jumpsIn ((R.lift hκ).mem true) q ↔
      ∃ k, (N.lift hκ).traceSetoid p (translateRegion k q)) := fun q hq => by
    rw [← jumpsIn_shadow_iff hp hf hdis hq, ← hcopy]
    exact Iff.rfl
  have hk : ∀ q, (N.lift hκ).IsTrace q.1 q.2 → (jumpsIn ((R.lift hκ).mem false) q ↔
      ∃ k, (N.lift hκ).traceSetoid ((N.lift hκ).twin p) (translateRegion k q)) := fun q hq => by
    rw [← jumpsIn_shadow_iff htw hf₂ hdis₂ hq]
    show jumpsIn (R.mem false) (flagBelow q.1, q.2) ↔ _
    rw [hkept]
    simp [jumpsIn]
  -- the twin of an end of one layer is an end of the other
  have htwin : ∀ {s : CellFlag (liftCoordinates G x) × ℕ} {k : G} {q},
      (N.lift hκ).traceSetoid s (translateRegion k q) →
      (N.lift hκ).traceSetoid ((N.lift hκ).twin s) (translateRegion k ((N.lift hκ).twin q)) :=
    fun h => by
      have h' := (N.lift hκ).twin_traceSetoid h
      rwa [N.twin_translate hκ] at h'
  have hback : ∀ {k : G} {q}, (N.lift hκ).traceSetoid ((N.lift hκ).twin p) (translateRegion k q) →
      (N.lift hκ).traceSetoid p (translateRegion k ((N.lift hκ).twin q)) := fun h => by
    have h' := htwin h
    rwa [(N.lift hκ).twin_twin hp] at h'
  -- the sides at the ends
  have hcs : ∀ q, (N.lift hκ).IsTrace q.1 q.2 → jumpsIn ((R.lift hκ).mem true) q →
      f (traceSide p (presentSide ((R.lift hκ).mem true) q)) = true := fun q hq hj => by
    obtain ⟨k, h⟩ := (hc q hq).1 hj
    rw [← shadow_traceSide hp hf hdis hq h, ← hcopy]
    exact hj.mem_presentSide.1
  have hks : ∀ q, (N.lift hκ).IsTrace q.1 q.2 → jumpsIn ((R.lift hκ).mem false) q →
      f₂ (traceSide ((N.lift hκ).twin p) (!presentSide ((R.lift hκ).mem false) q)) = true :=
    fun q hq hj => by
    obtain ⟨k, h⟩ := (hk q hq).1 hj
    rw [← shadow_traceSide htw hf₂ hdis₂ hq h]
    have e : R.mem false (traceSide (flagBelow q.1, q.2)
        (!presentSide ((R.lift hκ).mem false) q)) = false := hj.mem_presentSide.2
    rw [hkept] at e
    simpa using e
  refine ⟨fun q hq hj hj' => ?_, fun q q' hq hq' hj hj' h => Or.inl ?_,
    fun q q' hq hq' hj hj' h => ?_, fun r hr hm => ?_, fun q hq hj => ?_,
    fun ℓ q hq hj _ => ?_⟩
  · -- twins are not both ends of the kept layer
    obtain ⟨k, h⟩ := (hk q hq).1 hj
    obtain ⟨a, ha⟩ := (hk _ ((N.lift hκ).isTrace_twin hq)).1 hj'
    have h' := N.traceSetoid_translate hκ (k * a⁻¹) ha
    rw [translateRegion_mul, inv_mul_cancel_right] at h'
    exact absurd (Setoid.trans' _ (hback h) (Setoid.symm' _ h')) (hnt _)
  · obtain ⟨k, h₁⟩ := (hk q hq).1 hj
    obtain ⟨a, h₂⟩ := (hk q' hq').1 hj'
    exact traceSetoid_of_sides hf₂ hdis₂ hq' h₁ h₂ (hks q hq hj) (hks q' hq' hj')
      (eq_translate_of_component hf₂ hk h k)
  · obtain ⟨k, h₁⟩ := (hc q hq).1 hj
    obtain ⟨a, h₂⟩ := (hc q' hq').1 hj'
    exact traceSetoid_of_sides hf hdis hq' h₁ h₂ (hcs q hq hj) (hcs q' hq' hj')
      (eq_translate_of_component hf hc h k)
  · change R.mem true (flagBelow r.1, r.2) = true at hm
    rw [hcopy] at hm
    obtain ⟨k, h⟩ := (shadow_below f r).1 hm
    exact (hf.finite.preimage (translateRegion_injective k).injOn).subset fun s hs =>
      (eq_translate_of_component hf hc hs k).symm.trans h
  · obtain ⟨k, h⟩ := (hc q hq).1 hj
    exact (hk _ ((N.lift hκ).isTrace_twin hq)).2 ⟨k, htwin h⟩
  · cases ℓ
    · obtain ⟨k, h⟩ := (hk q hq).1 hj
      exact Or.inr ((hc _ ((N.lift hκ).isTrace_twin hq)).2 ⟨k, hback h⟩)
    · exact Or.inl hj

end NormalSurfaces.Haken.Naming.Regluing
