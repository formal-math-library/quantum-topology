/-
Trace curves of a lift as periodic lines.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.SummandDevelops
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Translate
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.LineParam

/-!
# Periodic trace curves

An infinite trace curve of a naming is a line.  In the lift of finite coordinates it has two
traces over one, so a translation moves it along itself, and as no translation is an involution
every translation that keeps it moves it by one number of steps.

## Main results

* `NormalSurfaces.Haken.Naming.exists_traceLine`: the numbering of an infinite trace curve.
* `NormalSurfaces.Haken.Naming.exists_shift`: a translation of the curve.
* `NormalSurfaces.Haken.Naming.exists_period`: some translation keeps the curve.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- On an infinite curve a trace has a second neighbour. -/
theorem exists_traceStep_ne {p q : CellFlag x × ℕ} (h : N.TraceStep p q)
    (hinf : {r | N.traceSetoid p r}.Infinite) : ∃ r, r ≠ q ∧ N.TraceStep p r := by
  by_contra hone
  push Not at hone
  have honly : ∀ r, N.TraceStep p r → r = q := fun r hr => by_contra fun e => hone r e hr
  -- both crossed sides lead to `q`, so they are those of the face and of the tetrahedron
  obtain ⟨φ, v⟩ := p
  have hnoend : ¬ CrossesSide φ N.piece N.arc v := fun h0 => by
    have e0 := honly _ (Or.inl ⟨h0, rfl⟩)
    by_cases h1 : CrossesSide φ N.piece N.point v
    · exact sideFlip_ne_endFlip φ
        (congrArg Prod.fst ((honly _ (Or.inr (Or.inl ⟨h1, rfl⟩))).trans e0.symm))
    · have h2 : CrossesSide φ N.arc N.point v := by
        unfold CrossesSide at h0 h1 ⊢
        omega
      exact sheetFlip_ne_endFlip hx φ
        (congrArg Prod.fst ((honly _ (Or.inr (Or.inr ⟨h2, rfl⟩))).trans e0.symm))
  obtain ⟨h1, h2⟩ : CrossesSide φ N.piece N.point v ∧ CrossesSide φ N.arc N.point v := by
    unfold TraceStep at h
    dsimp only at h
    rcases h with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨h2, -⟩
    · exact absurd h0 hnoend
    · refine ⟨h1, ?_⟩
      unfold CrossesSide at hnoend h1 ⊢
      omega
    · refine ⟨?_, h2⟩
      unfold CrossesSide at hnoend h2 ⊢
      omega
  have e1 := honly _ (Or.inr (Or.inl ⟨h1, rfl⟩))
  have e2 := honly _ (Or.inr (Or.inr ⟨h2, rfl⟩))
  dsimp only at e1 e2
  subst e2
  simp only [Prod.mk.injEq] at e1
  obtain ⟨ef, ev⟩ := e1
  -- the curve consists of these two traces
  have hclosed : ∀ r, N.TraceStep (g.sheetFlip hx φ, v) r → r = (φ, v) := by
    obtain ⟨hA2, hQ2⟩ := N.flagHeight_arc_sheetFlip φ
    obtain ⟨hP1, hQ1⟩ := N.flagHeight_piece_sideFlip φ
    have hT := N.total_sideFlip φ
    have hinv := φ.sideFlip_sideFlip
    have hinv' := g.sheetFlip_sheetFlip hx φ
    have hback := traceHeight_sideFlip (N := N) (φ := φ) (j := v)
      (isTrace_of_crossesSide (a := 0) (b := 2) h1)
    rw [ev] at hback
    rw [ef] at hP1 hQ1 hT hinv hback
    have hP : flagHeight N.piece φ ≤ 2 * N.total φ := N.flagHeight_le 0 φ
    have hQ : flagHeight N.point φ ≤ 2 * N.total φ := N.flagHeight_le 2 φ
    clear honly hinf h
    revert hA2 hQ2 hP1 hQ1 hT hinv hinv' hback
    generalize g.sheetFlip hx φ = ψ
    intro hA2 hQ2 hP1 hQ1 hT hinv hinv' hback r hr
    have hno : ¬ CrossesSide ψ N.piece N.arc v := by
      simp only [CrossesSide, hA2, hP1, sideHeight, traceHeight] at h1 h2 hnoend ev ⊢
      split_ifs at ev ⊢ <;> omega
    rcases hr with ⟨h0, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · exact absurd h0 hno
    · rw [e]
      dsimp only
      rw [hinv, hback]
    · rw [e]
      dsimp only
      rw [hinv']
  refine hinf ((Set.toFinite {(φ, v), (g.sheetFlip hx φ, v)}).subset fun r hr => ?_)
  have key : ∀ a b, N.traceSetoid a b →
      ((a = (φ, v) ∨ a = (g.sheetFlip hx φ, v)) ↔ (b = (φ, v) ∨ b = (g.sheetFlip hx φ, v))) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      constructor
      · rintro (rfl | rfl)
        exacts [Or.inr (honly b h), Or.inl (hclosed b h)]
      · rintro (rfl | rfl)
        exacts [Or.inr (honly a h.symm), Or.inl (hclosed a h.symm)]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ hr).1 (Or.inl rfl)

/-- A trace has a step across a side of its flag. -/
theorem exists_traceStep {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2) :
    ∃ q, N.TraceStep p q := by
  obtain ⟨s, t, hst⟩ := (N.isTrace_iff _ _).1 hp
  have h : CrossesSide p.1 N.piece N.arc p.2 ∨ CrossesSide p.1 N.piece N.point p.2 := by
    simp only [CrossesSide] at *
    fin_cases s <;> fin_cases t <;> simp [names] at hst ⊢ <;> omega
  rcases h with h | h
  exacts [⟨_, Or.inl ⟨h, rfl⟩⟩, ⟨_, Or.inr (Or.inl ⟨h, rfl⟩)⟩]

/-- **An infinite trace curve is numbered by the integers.** -/
theorem exists_traceLine {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2)
    (hinf : {r | N.traceSetoid p r}.Infinite) :
    ∃ f : ℤ → CellFlag x × ℕ, f 0 = p ∧ Function.Injective f ∧
      (∀ i, N.TraceStep (f i) (f (i + 1))) ∧ ∀ r, N.traceSetoid p r → ∃ i, f i = r := by
  classical
  obtain ⟨q, hq⟩ := N.exists_traceStep hp
  let R : CellFlag x × ℕ → CellFlag x × ℕ → Prop := fun a b =>
    N.traceSetoid p a ∧ N.TraceStep a b
  have hmem : ∀ a b, R a b → N.traceSetoid p b := fun a b h =>
    Setoid.trans' _ h.1 (Relation.EqvGen.rel _ _ h.2)
  have hclass : ∀ a, N.traceSetoid p a → Relation.EqvGen R p a := by
    intro a ha
    have key : ∀ a b, N.traceSetoid a b → N.traceSetoid p a → Relation.EqvGen R a b := by
      intro a b hab
      induction hab with
      | rel a b h => exact fun ha => Relation.EqvGen.rel _ _ ⟨ha, h⟩
      | refl a => exact fun _ => Relation.EqvGen.refl a
      | symm a b hab ih =>
        exact fun hb => Relation.EqvGen.symm _ _ (ih (Setoid.trans' _ hb (Setoid.symm' _ hab)))
      | trans a b c hab _ ih ih' =>
        exact fun ha => Relation.EqvGen.trans _ _ _ (ih ha) (ih' (Setoid.trans' _ ha hab))
    exact key p a ha (Setoid.refl' _ p)
  have hback : ∀ a, Relation.EqvGen R p a → N.traceSetoid p a := fun a ha => by
    have key : ∀ a b, Relation.EqvGen R a b → N.traceSetoid a b := by
      intro a b hab
      induction hab with
      | rel a b h => exact Relation.EqvGen.rel _ _ h.2
      | refl a => exact Setoid.refl' _ a
      | symm a b _ ih => exact Setoid.symm' _ ih
      | trans a b c _ _ ih ih' => exact Setoid.trans' _ ih ih'
    exact key p a ha
  obtain ⟨f, h0, hinj, hstep, hall⟩ := exists_lineParam (R := R)
    (fun a b h => ⟨hmem a b h, h.2.symm⟩) (fun a h => h.2.ne rfl)
    (fun _ _ _ _ ha hb hc => TraceStep.eq_or_eq ha.2 hb.2 hc.2)
    (fun a b h => by
      obtain ⟨r, hr, hr'⟩ := N.exists_traceStep_ne h.2
        (hinf.mono fun r hr => Setoid.trans' _ (Setoid.symm' _ h.1) hr)
      exact ⟨r, hr, h.1, hr'⟩)
    (show R p q from ⟨Setoid.refl' _ p, hq⟩) (hinf.mono fun r hr => hclass r hr)
  exact ⟨f, h0, hinj, fun i => (hstep i).2, fun r hr => hall r (hclass r hr)⟩

variable {G : Type} [Group G] {κ : τ × Fin 4 → G} (hκ : ∀ f, κ f * κ (g.partner f) = 1)

/-- **A translation that keeps an infinite curve of the lift moves it by one number of steps.** -/
theorem exists_shift (hG : ∀ a : G, a * a = 1 → a = 1)
    {f : ℤ → CellFlag (liftCoordinates G x) × ℕ} (hinj : Function.Injective f)
    (hstep : ∀ i, (N.lift hκ).TraceStep (f i) (f (i + 1))) {k : G} (hk1 : k ≠ 1)
    (hk : ∃ n, translateRegion k (f 0) = f n) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ i, translateRegion k (f i) = f (i + n) := by
  have hne : translateRegion k (translateRegion k (f 0)) ≠ f 0 := fun h => by
    rw [translateRegion_mul] at h
    have h' : translate (k * k) (f 0).1 = (f 0).1 := congrArg Prod.fst h
    exact hk1 (hG k (eq_one_of_translate_eq h'))
  exact exists_lineShift (R := (N.lift hκ).TraceStep) (fun _ _ h => TraceStep.symm h)
    (fun _ _ _ _ => TraceStep.eq_or_eq) hinj hstep (translateRegion_injective k)
    (fun _ _ h => N.traceStep_translate hκ k h) hk hne

/-- **Some translation keeps an infinite curve of the lift of finite coordinates.** -/
theorem exists_period [Finite τ] {p : CellFlag (liftCoordinates G x) × ℕ}
    (hp : (N.lift hκ).IsTrace p.1 p.2) (hinf : {r | (N.lift hκ).traceSetoid p r}.Infinite) :
    ∃ k : G, k ≠ 1 ∧ (N.lift hκ).traceSetoid p (translateRegion k p) := by
  classical
  let below : CellFlag (liftCoordinates G x) × ℕ → CellFlag x × ℕ := fun r =>
    (flagBelow r.1, r.2)
  have hfin : ({r : CellFlag x × ℕ | r.2 < 2 * N.total r.1}).Finite := by
    refine ((Set.finite_univ (α := CellFlag x)).biUnion fun φ _ =>
      (Set.finite_Iio (2 * N.total φ)).image (Prod.mk φ)).subset ?_
    exact fun r hr => Set.mem_biUnion (Set.mem_univ r.1) ⟨r.2, hr, rfl⟩
  have hlt : ∀ r, (N.lift hκ).traceSetoid p r → below r ∈ {r : CellFlag x × ℕ |
      r.2 < 2 * N.total r.1} := fun r hr => by
    have htr : (N.lift hκ).IsTrace r.1 r.2 := by
      have key : ∀ a b, (N.lift hκ).traceSetoid a b →
          ((N.lift hκ).IsTrace a.1 a.2 ↔ (N.lift hκ).IsTrace b.1 b.2) := by
        intro a b hab
        induction hab with
        | rel a b h => exact iff_of_true h.isTrace.1 h.isTrace.2
        | refl a => rfl
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih ih' => exact ih.trans ih'
      exact (key p r hr).1 hp
    obtain ⟨-, s, hs⟩ := (N.isTrace_lift hκ r.1 r.2).1 htr
    exact hs.trans_le (N.flagHeight_le s _)
  obtain ⟨a, ha, b, hb, hab, he⟩ := hinf.exists_ne_map_eq_of_mapsTo (f := below) hlt hfin
  obtain ⟨k, hk⟩ := exists_eq_translate (congrArg Prod.fst he)
  have hbk : b = translateRegion k a := Prod.ext hk (congrArg Prod.snd he).symm
  refine ⟨k, fun h => hab ?_, Setoid.trans' _ hb (Setoid.symm' _ ?_)⟩
  · rw [hbk, h, translateRegion_one]
  · rw [hbk]
    exact N.traceSetoid_translate hκ k ha

end NormalSurfaces.Haken.Naming
