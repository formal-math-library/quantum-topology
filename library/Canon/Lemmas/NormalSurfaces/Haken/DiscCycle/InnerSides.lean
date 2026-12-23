/-
Sides without inner trace and their translates.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.LeastSide
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Regluing
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.SideHeights
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TwinTranslate

/-!
# Sides without inner trace and their translates

A side without inner trace has no region beside a trace outside its boundary.  So its translates
end at every trace of its boundary and at no other, and when as many points lie in the side of the
twin, one of them in no translate of the first side, then no translate of the first side lies in
that of the twin.

## Main results

* `NormalSurfaces.Haken.Naming.HasNoInner.traceSide_eq_false`: nothing beside other traces.
* `NormalSurfaces.Haken.Naming.HasNoInner.translate_eq_false`: beyond the boundary no translate.
* `NormalSurfaces.Haken.Naming.IsFiniteSide.traceSide_eq_false_of_point`: no translate inside.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

/-- A side has one value on both sides of a trace outside its boundary. -/
theorem IsFiniteSide.eq_traceSide {C : Set (CellFlag x × ℕ)} {f : CellFlag x × ℕ → Bool}
    (hf : N.IsFiniteSide C f) {q : CellFlag x × ℕ} (hq : N.IsTrace q.1 q.2) (hC : q ∉ C)
    (i j : Bool) : f (traceSide q i) = f (traceSide q j) := by
  have h : f q = f (q.1, q.2 + 1) := not_not.1 (mt (hf.jump q.1 q.2 hq).1 hC)
  have e : ∀ i, f (traceSide q i) = f q := fun i => by
    unfold traceSide
    split_ifs
    exacts [rfl, h.symm]
  rw [e i, e j]

/-- At a trace of its class a side is on one side. -/
theorem IsFiniteSide.exists_traceSide {p : CellFlag x × ℕ} {f : CellFlag x × ℕ → Bool}
    (hf : N.IsFiniteSide (N.traceClass p) f) (hp : N.IsTrace p.1 p.2) :
    ∃ i, f (traceSide p i) = true ∧ f (traceSide p (!i)) = false := by
  have e := (jumpsIn_iff f p true).1 ((hf.jump p.1 p.2 hp).2 (Setoid.refl' N.traceSetoid p))
  cases hi : f (traceSide p true)
  · exact ⟨false, by simpa [hi] using e, hi⟩
  · exact ⟨true, hi, by simpa [hi] using e⟩

/-- A class with a finite side is finite. -/
theorem IsFiniteSide.finite_traceClass {p : CellFlag x × ℕ} {f : CellFlag x × ℕ → Bool}
    (hf : N.IsFiniteSide (N.traceClass p) f) (hp : N.IsTrace p.1 p.2) :
    (N.traceClass p).Finite :=
  (hf.finite.union (hf.finite.image fun r : CellFlag x × ℕ => (r.1, r.2 - 1))).subset fun r hr => by
    have hj := (hf.jump r.1 r.2 ((N.isTrace_iff_of_traceSetoid hr).1 hp)).2 hr
    rcases Bool.eq_false_or_eq_true (f r) with e | e
    · exact Or.inl e
    · refine Or.inr ⟨(r.1, r.2 + 1), ?_, rfl⟩
      revert hj
      rw [Prod.mk.eta, e]
      simp

/-- **A side without inner trace has nothing beside a trace outside its boundary.** -/
theorem HasNoInner.traceSide_eq_false {p : CellFlag x × ℕ} {f : CellFlag x × ℕ → Bool}
    (hin : N.HasNoInner f) (hf : N.IsFiniteSide (N.traceClass p) f) {q : CellFlag x × ℕ}
    (hq : N.IsTrace q.1 q.2) (hpq : ¬ N.traceSetoid p q) (i : Bool) :
    f (traceSide q i) = false := by
  by_contra hne
  rw [Bool.not_eq_false] at hne
  have h := hf.eq_traceSide hq hpq i
  refine hin q.1 q.2 hq ?_ ?_
  · have e := (h (decide (q.2 % 2 = 1))).symm.trans hne
    simpa [traceSide] using e
  · have e := (h (!decide (q.2 % 2 = 1))).symm.trans hne
    simpa [traceSide] using e

section Lift

variable {G : Type} [Group G] {κ : τ × Fin 4 → G} {hκ : ∀ f, κ f * κ (g.partner f) = 1}
  {p : CellFlag (liftCoordinates G x) × ℕ} {f : CellFlag (liftCoordinates G x) × ℕ → Bool}

/-- **Beyond its boundary a side without inner trace has no translate.** -/
theorem HasNoInner.translate_eq_false (hin : (N.lift hκ).HasNoInner f)
    (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f)
    {q : CellFlag (liftCoordinates G x) × ℕ} (hpq : (N.lift hκ).traceSetoid p q) {i : Bool}
    (hi : f (traceSide p i) = false) (k : G) :
    f (translateRegion k (traceSide q i)) = false := by
  have hq := ((N.lift hκ).isTrace_iff_of_traceSetoid hpq).1 hp
  show f (traceSide (translateRegion k q) i) = false
  by_cases hkq : (N.lift hκ).traceSetoid p (translateRegion k q)
  · rwa [← hf.patch _ _ ((N.lift hκ).patchSetoid_traceSide hkq i)]
  · exact hin.traceSide_eq_false hf ((N.isTrace_translate hκ k q).2 hq) hkq i

/-- A translate of a side contains as many points. -/
theorem card_chosenAt_translate (f : CellFlag (liftCoordinates G x) × ℕ → Bool) (k : G)
    (s : Fin 3) :
    Nat.card {φ // (N.lift hκ).chosenAt (fun r => f (translateRegion k⁻¹ r)) s φ = true} =
      Nat.card {φ // (N.lift hκ).chosenAt f s φ = true} := by
  refine Nat.card_congr
    { toFun := fun φ => ⟨Haken.translate k⁻¹ φ.1, ?_⟩
      invFun := fun φ => ⟨Haken.translate k φ.1, ?_⟩
      left_inv := fun φ => Subtype.ext ?_
      right_inv := fun φ => Subtype.ext (translate_inv_translate k φ.1) }
  · have h := φ.2
    unfold chosenAt at h ⊢
    rw [N.flagHeight_translate hκ]
    exact h
  · have h := φ.2
    unfold chosenAt at h ⊢
    rw [N.flagHeight_translate hκ]
    simpa [translateRegion, translate_inv_translate] using h
  · show Haken.translate k (Haken.translate k⁻¹ φ.1) = φ.1
    rw [← translate_mul, mul_inv_cancel, translate_one]

/-- **No translate of a side lies in that of the twin**, when the latter has as many points and
one of them in no translate of the former. -/
theorem IsFiniteSide.traceSide_eq_false_of_point (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hinf : ∀ φ, {ψ | flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) φ ψ}.Infinite)
    (hnt : ∀ k, ¬ (N.lift hκ).traceSetoid p (translateRegion k ((N.lift hκ).twin p)))
    (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f)
    {f₂ : CellFlag (liftCoordinates G x) × ℕ → Bool}
    (hf₂ : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass ((N.lift hκ).twin p)) f₂)
    (hcard : Nat.card {φ // (N.lift hκ).chosenAt f 2 φ = true} =
      Nat.card {φ // (N.lift hκ).chosenAt f₂ 2 φ = true})
    {ψ : CellFlag (liftCoordinates G x)} (hψ₂ : (N.lift hκ).chosenAt f₂ 2 ψ = true)
    (hψ : ∀ k, f (translateRegion k (ψ, flagHeight (N.lift hκ).point ψ)) = false)
    (k : G) (i : Bool) : f₂ (traceSide (translateRegion k p) i) = false := by
  have hkp := (N.isTrace_translate hκ k p).2 hp
  have hnotin : ¬ (N.lift hκ).traceSetoid ((N.lift hκ).twin p) (translateRegion k p) := fun h => by
    have h' := (N.lift hκ).twin_traceSetoid h
    rw [(N.lift hκ).twin_twin hp, N.twin_translate hκ] at h'
    exact hnt k h'
  by_contra hb
  rw [Bool.not_eq_false] at hb
  have hin₂ : f₂ (translateRegion k p) = true := by
    have e := (hf₂.eq_traceSide hkp hnotin i
      (decide ((translateRegion k p).2 % 2 = 1))).symm.trans hb
    simpa [traceSide] using e
  have hle : ∀ r, f (translateRegion k⁻¹ r) = true → f₂ r = true := fun r =>
    hf₂.le_of_mem hinf (q := translateRegion k p) ((N.lift hκ).isTrace_twin hp) hkp
      (hf.translate hκ k) hnotin hin₂
  have hsame := Set.eq_of_subset_of_ncard_le
    (s := {φ | (N.lift hκ).chosenAt (fun r => f (translateRegion k⁻¹ r)) 2 φ = true})
    (t := {φ | (N.lift hκ).chosenAt f₂ 2 φ = true}) (fun φ h => hle _ h)
    (by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact ((card_chosenAt_translate f k 2).trans hcard).ge)
    (hf₂.finite_chosenAt 2)
  have h : ψ ∈ {φ | (N.lift hκ).chosenAt (fun r => f (translateRegion k⁻¹ r)) 2 φ = true} :=
    hsame ▸ hψ₂
  exact Bool.noConfusion ((hψ k⁻¹).symm.trans h)

end Lift

end NormalSurfaces.Haken.Naming
