/-
The band of an infinite trace curve whose twin is in its component.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.BandTranslate
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.PeriodicBand
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TraceBand

/-!
# Bands exist

When all trace curves of the lift are infinite and a trace has its twin in its component, the
periodic side between its line and the line of the twins, in that component, is a band.

## Main results

* `NormalSurfaces.Haken.Naming.exists_traceBand`: the band.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}

namespace IsWallBand

variable {N : Naming g hx} {hκ : ∀ f, κ f * κ (g.partner f) = 1} {k : G} {n : ℕ}
  {f : ℤ → CellFlag (liftCoordinates G x) × ℕ}
  {U : CellFlag (liftCoordinates G x) × ℕ → Bool} (hB : N.IsWallBand hκ k n f U)
  (hexact : ∀ c : τ × G → Fin 4 → Fin 4 → ZMod 2,
    IsEdgeCocycle (liftGluing g κ hκ) c → IsExactCocycle (liftGluing g κ hκ) c)
include hB hexact

/-- Twins have the band on opposite sides. -/
theorem fold {a : CellFlag (liftCoordinates G x) × ℕ} {j : Bool}
    (ha : (N.lift hκ).IsTrace a.1 a.2) (hja : jumpsIn U a) (hj : U (traceSide a j) = true) :
    U (traceSide ((N.lift hκ).twin a) (!j)) = true :=
  band_fold hexact (hB.line.isTrace 0) hB.wall hB.side.patch (fun _ hb => hB.jump hb) ha hja hj

variable (hplaced : IsEdgePlaced g κ)
include hplaced

/-- **A wall band is one piece from an end to the twin.** -/
theorem connected {a : CellFlag (liftCoordinates G x) × ℕ} {j : Bool}
    (ha : (N.lift hκ).IsTrace a.1 a.2) (hja : jumpsIn U a) (hj : U (traceSide a j) = true) :
    (N.lift hκ).bandSetoid U (traceSide a j) (traceSide ((N.lift hκ).twin a) (!j)) := by
  classical
  set M := N.lift hκ
  have h0 := hB.line.isTrace 0
  have hunique : ∀ {b : CellFlag (liftCoordinates G x) × ℕ}, jumpsIn U b → ∀ {i i'},
      U (traceSide b i) = true → U (traceSide b i') = true → i = i' := fun {b} hb {i i'} h h' => by
    have hne := (jumpsIn_iff U b true).1 hb
    revert h h' hne
    cases i <;> cases i' <;> simp +contextual
  have hval : ∀ {b c}, M.bandSetoid U b c → U b = U c := fun {b c} h => by
    induction h with
    | rel b c h =>
      rcases h with h | ⟨q, i, -, hq, rfl, rfl⟩
      · exact hB.side.patch b c h
      · exact not_not.1 fun e => hq ((jumpsIn_iff U q i).2 e)
    | refl b => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  -- the piece at the base
  have hj0 := (hB.jump h0).2 (Or.inl (Setoid.refl' _ _))
  obtain ⟨i₀, hi₀⟩ : ∃ i, U (traceSide (f 0) i) = true := ⟨_, hj0.mem_presentSide.1⟩
  let K : CellFlag (liftCoordinates G x) × ℕ → Bool := fun r =>
    decide (M.bandSetoid U (traceSide (f 0) i₀) r)
  have hKU : ∀ r, K r = true → U r = true := fun r hr =>
    (hval (of_decide_eq_true hr)).symm.trans hi₀
  have hpatch : ∀ b c, M.patchSetoid b c → K b = K c := fun b c h => by
    simp only [K, decide_eq_decide]
    exact ⟨fun hb => Setoid.trans' _ hb (Relation.EqvGen.rel _ _ (Or.inl h)),
      fun hc => Setoid.trans' _ hc (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl h)))⟩
  have hends : ∀ b, M.IsTrace b.1 b.2 → jumpsIn K b → jumpsIn U b := fun b hb hjb => by
    by_contra hno
    refine (jumpsIn_iff K b true).1 hjb ?_
    simp only [K, decide_eq_decide]
    have h : M.bandSetoid U (traceSide b true) (traceSide b (!true)) :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨b, true, hb, hno, rfl, rfl⟩)
    exact ⟨fun h' => Setoid.trans' _ h' h, fun h' => Setoid.trans' _ h' (Setoid.symm' _ h)⟩
  have hiff := hB.jumpsIn_iff_twin hpatch (fun r hr => hB.side.region r (hKU r hr))
    (fun r hr => hB.supp r (hKU r hr)) hends hplaced
    (hB.side.finite.mono (Set.image_mono fun r hr => hKU r hr))
  have hbase : jumpsIn K (f 0) := by
    refine (jumpsIn_iff K (f 0) i₀).2 ?_
    have h₁ : K (traceSide (f 0) i₀) = true := decide_eq_true (Setoid.refl' _ _)
    have h₂ : K (traceSide (f 0) (!i₀)) = false := by
      cases h : K (traceSide (f 0) (!i₀))
      · rfl
      · have := hunique hj0 hi₀ (hKU _ h)
        exact absurd this (by cases i₀ <;> decide)
    rw [h₁, h₂]
    decide
  have htwin : M.bandSetoid U (traceSide (f 0) i₀) (traceSide (M.twin (f 0)) (!i₀)) := by
    obtain ⟨i, hi⟩ : ∃ i, K (traceSide (M.twin (f 0)) i) = true :=
      ⟨_, (hiff.1 hbase).mem_presentSide.1⟩
    obtain rfl : i = !i₀ := hunique ((hB.jump (M.isTrace_twin h0)).2 (Or.inr (Setoid.refl' _ _)))
      (hKU _ hi) (hB.fold hexact h0 hj0 hi₀)
    exact of_decide_eq_true hi
  -- along the curves
  have hcarry : ∀ {b}, M.traceSetoid (f 0) b → ∀ {i}, U (traceSide b i) = true →
      M.bandSetoid U (traceSide b i) (traceSide (M.twin b) (!i)) := fun {b} hb {i} hi => by
    have hp := M.patchSetoid_traceSide hb i
    obtain rfl : i = i₀ := hunique hj0 ((hB.side.patch _ _ hp).trans hi) hi₀
    exact Setoid.trans' _ (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl hp)))
      (Setoid.trans' _ htwin (Relation.EqvGen.rel _ _
        (Or.inl (M.patchSetoid_traceSide (M.twin_traceSetoid hb) (!i)))))
  rcases (hB.jump ha).1 hja with e | e
  · exact hcarry e hj
  · have e' := M.twin_traceSetoid e
    rw [M.twin_twin h0] at e'
    have h := hcarry e' (hB.fold hexact ha hja hj)
    rw [M.twin_twin ha, Bool.not_not] at h
    exact Setoid.symm' _ h

end IsWallBand

/-- **An infinite trace curve whose twin is in its component has a band.** -/
theorem exists_traceBand [Finite τ] (N : Naming g hx) {hκ : ∀ f, κ f * κ (g.partner f) = 1}
    (hplaced : IsEdgePlaced g κ) (hG : ∀ a : G, a * a = 1 → a = 1)
    {u : τ → Fin 4 → ZMod 2} (hu : IsVertexColour g x u)
    (hexact : ∀ c : τ × G → Fin 4 → Fin 4 → ZMod 2,
      IsEdgeCocycle (liftGluing g κ hκ) c → IsExactCocycle (liftGluing g κ hκ) c)
    (hsurf : IsExactSurface (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)))
    (hsc : IsFlipSimplyConnected ![endPerm (liftCoordinates G x), sidePerm (liftCoordinates G x),
      (liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)])
    (hinf : ∀ p, (N.lift hκ).IsTrace p.1 p.2 → {q | (N.lift hκ).traceSetoid p q}.Infinite)
    {p : CellFlag (liftCoordinates G x) × ℕ} (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hwall : flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) ((N.lift hκ).twin p).1 p.1) :
    ∃ U, N.IsTraceBand hκ p U := by
  classical
  obtain ⟨k, n, f, hf, rfl⟩ := exists_periodicLine hG hp (hinf p hp)
  set M := N.lift hκ
  set W := flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
  have hclass : ∀ s, (s ∈ Set.range f ∪ Set.range fun i => M.twin (f i)) ↔
      M.traceSetoid (f 0) s ∨ M.traceSetoid (M.twin (f 0)) s := fun s => by
    rw [Set.mem_union, hf.range_eq, hf.twin.range_eq]
    rfl
  obtain ⟨U₀, hU₀⟩ := exists_periodicBand (N := N) hsurf hsc hf.inj hf.twin.inj hf.step
    hf.twin.step (fun a b hab ha => by
      rw [hclass] at ha ⊢
      exact ha.imp (fun e => Setoid.trans' _ e (Relation.EqvGen.rel _ _ hab))
        fun e => Setoid.trans' _ e (Relation.EqvGen.rel _ _ hab))
    (Set.disjoint_left.2 fun s hs hs' => hf.twin_ne (by
      rw [hf.range_eq] at hs
      rw [hf.twin.range_eq] at hs'
      exact Setoid.trans' M.traceSetoid hs (Setoid.symm' M.traceSetoid hs')))
    hf.pos hf.shift hf.twin.shift (Setoid.symm' _ hwall)
  -- in the component of the line
  let U : CellFlag (liftCoordinates G x) × ℕ → Bool := fun a => U₀ a && decide (W (f 0).1 a.1)
  have hB : N.IsWallBand hκ k n f U := by
    refine ⟨hf, hwall, ?_, fun a ha => of_decide_eq_true (Bool.and_eq_true_iff.1 ha).2⟩
    refine ⟨fun a b hab => ?_, fun a ha => hU₀.region a (Bool.and_eq_true_iff.1 ha).1,
      fun a => ?_, hU₀.finite.mono ?_, fun φ v hv => ?_⟩
    · have hW : W a.1 b.1 := flagSetoid_of_patchSetoid hab
      simp only [U, hU₀.patch a b hab]
      congr 1
      rw [decide_eq_decide]
      exact ⟨fun h => Setoid.trans' _ h hW, fun h => Setoid.trans' _ h (Setoid.symm' _ hW)⟩
    · simp only [U, hU₀.periodic]
      congr 1
      rw [decide_eq_decide]
      exact hf.flagSetoid_translate_iff a.1
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, (Bool.and_eq_true_iff.1 ha).1, rfl⟩
    · by_cases hW : W (f 0).1 φ
      · simp only [U, hW, decide_true, Bool.and_true]
        exact hU₀.jump φ v hv
      · simp only [U, hW, decide_false, Bool.and_false, ne_eq, not_true_eq_false, false_iff]
        intro hE
        rcases (hclass _).1 hE with e | e
        · exact hW (flagSetoid_of_traceSetoid e)
        · exact hW (Setoid.trans' _ (Setoid.symm' _ hwall) (flagSetoid_of_traceSetoid e))
  exact ⟨U, {
    patch := hB.side.patch
    jump := fun a ha => hB.jump ha
    fold := fun a j ha hja hj => hB.fold hexact ha hja hj
    inner := fun h a ha hno hUa => hB.inner hu hexact hplaced hsurf hinf ha hno hUa
    same := fun h a j ha hja hja' => hB.same hplaced hsurf j ha hja hja'
    connected := fun a j ha hja hj => hB.connected hexact hplaced ha hja hj }⟩

end NormalSurfaces.Haken.Naming
