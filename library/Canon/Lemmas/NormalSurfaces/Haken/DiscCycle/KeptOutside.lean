/-
A named place of the kept layer outside all finite sides of its ends.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.PeriodicSide
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.SideHeights
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TetrahedronHandshake

/-!
# Kept places outside the finite sides

When all curves where the kept layer of a tight lifted regluing ends are finite, the region just
outside a side of greatest size lies outside all sides, and it is kept, as an absent component
ends at one curve and its twin.  If no height of a name were such a place, the traces of the
outer curve would be followed by a strip to the next end, and this strip would be a finite side.

## Main definitions

* `NormalSurfaces.Haken.Naming.Regluing.IsOutside`: outside the finite sides of kept ends.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.exists_keptHeight_outside`: the kept place.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming.Regluing

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2}

/-- A region outside every finite side of curves where the kept layer ends. -/
def IsOutside (R : N.Regluing u) (r : CellFlag x × ℕ) : Prop :=
  ∀ (C : Set (CellFlag x × ℕ)) (f : CellFlag x × ℕ → Bool), C.Finite →
    (∀ p ∈ C, N.IsTrace p.1 p.2 ∧ jumpsIn (R.mem false) p) →
    (∀ p q, N.TraceStep p q → p ∈ C → q ∈ C) → N.IsFiniteSide C f → f r = false

variable {R : N.Regluing u}

/-- Outside is the same on a patch. -/
theorem IsOutside.congr {r s : CellFlag x × ℕ} (h : N.patchSetoid r s) :
    R.IsOutside r ↔ R.IsOutside s :=
  ⟨fun hr C f hC hJ hs hf => (hf.patch r s h).symm.trans (hr C f hC hJ hs hf),
    fun hr C f hC hJ hs hf => (hf.patch r s h).trans (hr C f hC hJ hs hf)⟩

/-- Outside of the sides of the single curves is outside. -/
theorem isOutside_of_forall_class
    (hinf : ∀ φ : CellFlag x,
      {ψ | flagSetoid (endPerm x) (TetrahedralGluing.sidePerm x) (g.sheetPerm hx) φ ψ}.Infinite)
    (hside : ∀ p, N.IsTrace p.1 p.2 → jumpsIn (R.mem false) p →
      ∃ f, N.IsFiniteSide (N.traceClass p) f)
    {r : CellFlag x × ℕ}
    (hr : ∀ p f, N.IsTrace p.1 p.2 → jumpsIn (R.mem false) p →
      N.IsFiniteSide (N.traceClass p) f → f r = false) : R.IsOutside r := by
  suffices key : ∀ n C f, C.Finite → Set.ncard C = n →
      (∀ p ∈ C, N.IsTrace p.1 p.2 ∧ jumpsIn (R.mem false) p) →
      (∀ p q, N.TraceStep p q → p ∈ C → q ∈ C) → N.IsFiniteSide C f → f r = false from
    fun C f hC => key _ C f hC rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C f hC hn hJ hstep hf
    rcases C.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact hf.eq_false hinf (fun φ v _ h => h) r
    obtain ⟨fp, hfp⟩ := hside p (hJ p hp).1 (hJ p hp).2
    have hsub : ∀ q, N.traceSetoid p q → q ∈ C := fun q h =>
      (mem_iff_of_traceSetoid hstep h).1 hp
    have hlt : (C \ N.traceClass p).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h =>
        (h hp).2 (Setoid.refl' N.traceSetoid p)⟩ hC
    have hrest : N.IsFiniteSide (C \ N.traceClass p) fun q => xor (f q) (fp q) := by
      refine (hf.combine hfp xor rfl).congr fun φ v hv => ?_
      have h₁ := hf.jump φ v hv
      have h₂ := hfp.jump φ v hv
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
      by_cases hC' : (φ, v) ∈ C <;> by_cases hP : (φ, v) ∈ N.traceClass p
      · revert h₁ h₂
        cases f (φ, v) <;> cases f (φ, v + 1) <;> cases fp (φ, v) <;> cases fp (φ, v + 1) <;>
          simp [hC', hP]
      · revert h₁ h₂
        cases f (φ, v) <;> cases f (φ, v + 1) <;> cases fp (φ, v) <;> cases fp (φ, v + 1) <;>
          simp [hC', hP]
      · exact absurd (hsub _ hP) hC'
      · revert h₁ h₂
        cases f (φ, v) <;> cases f (φ, v + 1) <;> cases fp (φ, v) <;> cases fp (φ, v + 1) <;>
          simp [hC', hP]
    have h := ih _ hlt _ _ (hC.subset Set.sdiff_subset) rfl (fun q hq => hJ q hq.1)
      (fun q q' hqq hq => ⟨hstep q q' hqq hq.1, fun h => hq.2
        (Setoid.trans' N.traceSetoid h (Relation.EqvGen.rel _ _ hqq.symm))⟩) hrest
    rw [hr p fp (hJ p hp).1 (hJ p hp).2 hfp, Bool.xor_false] at h
    exact h

/-- The numbers of the traces between a region and a trace. -/
private def IsBetween (h v w : ℕ) : Prop :=
  h ≤ w ∧ w < v ∨ v < w ∧ w < h

/-- A kept region outside that reaches a trace of the curve `p₀` before any end. -/
private def IsStrip (R : N.Regluing u) (p₀ q : CellFlag x × ℕ) : Prop :=
  N.IsRegion q.1 q.2 ∧ R.mem false q = true ∧ R.IsOutside q ∧
    ∃ v, N.traceSetoid p₀ (q.1, v) ∧ ∀ w, IsBetween q.2 v w → ¬ jumpsIn (R.mem false) (q.1, w)

/-- Without a kept height outside, a step moves strips to strips. -/
private theorem isStrip_step {p₀ : CellFlag x × ℕ} (hp₀ : N.IsTrace p₀.1 p₀.2)
    (hno : ∀ s φ, R.mem false (φ, flagHeight (N.names s) φ) = true →
      ¬ R.IsOutside (φ, flagHeight (N.names s) φ))
    {φ : CellFlag x} {h : ℕ} (hq : IsStrip R p₀ (φ, h)) {k : Fin 3}
    (hs : Surrounds φ (N.names (sideNames k).1) (N.names (sideNames k).2) h) {q' : CellFlag x × ℕ}
    (hpatch : N.patchSetoid (φ, h) q') (hreg : N.IsRegion q'.1 q'.2)
    (hfst : q'.1 = flips g hx k φ)
    (hmap : ∀ v, v < 2 * N.total φ → ∀ w', IsBetween q'.2 (N.kindFlip k (φ, v)).2 w' →
      ∃ w, IsBetween h v w ∧ (N.kindFlip k (φ, w)).2 = w') :
    IsStrip R p₀ q' := by
  obtain ⟨hr, hm, ho, v, hv, hbetween⟩ := hq
  dsimp only at hr hm ho hv hbetween
  have hvt : N.IsTrace φ v := (N.isTrace_iff_of_traceSetoid hv).1 hp₀
  -- the regions from `h` to the trace are kept and outside
  have hall : ∀ j, (h ≤ j ∧ j ≤ v ∨ v < j ∧ j ≤ h) →
      R.mem false (φ, j) = true ∧ R.IsOutside (φ, j) := by
    intro j hj
    have hrj : N.IsRegion φ j := by
      obtain ⟨⟨a, ha⟩, b, hb⟩ := hr
      obtain ⟨⟨a', ha'⟩, b', hb'⟩ := hvt
      rcases hj with hj | hj
      exacts [⟨⟨a, ha.trans hj.1⟩, b', by omega⟩, ⟨⟨a', by omega⟩, b, hj.2.trans hb⟩]
    have e : (R.mem false (φ, h) = true ∧ R.IsOutside (φ, h)) =
        (R.mem false (φ, j) = true ∧ R.IsOutside (φ, j)) :=
      eq_of_forall_trace (fun i => R.mem false (φ, i) = true ∧ R.IsOutside (φ, i)) hr hrj
        fun w h₁ h₂ hw => by
        have hnj : ¬ jumpsIn (R.mem false) (φ, w) :=
          hbetween w (by unfold IsBetween; omega)
        refine propext ((and_congr (Eq.congr_left (not_not.1 hnj)) ⟨?_, ?_⟩))
        · intro ho C f hC hJ hs hf
          rw [← not_not.1 (mt (hf.jump φ w hw).1 fun h => hnj (hJ _ h).2)]
          exact ho C f hC hJ hs hf
        · intro ho C f hC hJ hs hf
          rw [not_not.1 (mt (hf.jump φ w hw).1 fun h => hnj (hJ _ h).2)]
          exact ho C f hC hJ hs hf
    exact e.mp ⟨hm, ho⟩
  have hoff : ∀ s, ¬ (h ≤ flagHeight (N.names s) φ ∧ flagHeight (N.names s) φ ≤ v ∨
      v < flagHeight (N.names s) φ ∧ flagHeight (N.names s) φ ≤ h) := fun s hs =>
    hno s φ (hall _ hs).1 (hall _ hs).2
  -- so the traces up to it cross the side
  have hcross : ∀ w, IsBetween h v w ∨ w = v → N.CrossesKind k (φ, w) := fun w hw => by
    have ha := hoff (sideNames k).1
    have hb := hoff (sideNames k).2
    show CrossesSide φ _ _ w
    unfold Surrounds at hs
    unfold CrossesSide
    unfold IsBetween at hw
    omega
  have hstep : ∀ w, IsBetween h v w ∨ w = v →
      N.traceSetoid (φ, w) (q'.1, (N.kindFlip k (φ, w)).2) := fun w hw => by
    rw [hfst, ← kindFlip_fst k (φ, w)]
    exact Relation.EqvGen.rel _ _ (traceStep_kindFlip (hcross w hw))
  refine ⟨hreg, (R.patch false _ _ hpatch).symm.trans hm, (IsOutside.congr hpatch).1 ho,
    (N.kindFlip k (φ, v)).2, Setoid.trans' _ hv (hstep v (Or.inr rfl)), fun w' hw' hj => ?_⟩
  have hlt : v < 2 * N.total φ := by
    have := hvt.isRegion.2.le_total N
    omega
  obtain ⟨w, hw, rfl⟩ := hmap v hlt w' hw'
  exact hbetween w hw ((R.jumpsIn_congr (hstep w (Or.inl hw)) false).2 hj)

/-- Without a kept height outside, patches keep strips. -/
private theorem isStrip_patch {p₀ : CellFlag x × ℕ} (hp₀ : N.IsTrace p₀.1 p₀.2)
    (hno : ∀ s φ, R.mem false (φ, flagHeight (N.names s) φ) = true →
      ¬ R.IsOutside (φ, flagHeight (N.names s) φ))
    {q q' : CellFlag x × ℕ} (h : N.patchSetoid q q') : IsStrip R p₀ q ↔ IsStrip R p₀ q' := by
  have hend : ∀ {p p'}, N.EndStep p p' → IsStrip R p₀ p → IsStrip R p₀ p' := by
    intro p p' hst hp
    obtain ⟨φ, h⟩ := p
    have hreg := (isRegion_of_endStep hst).2
    obtain ⟨hs, rfl⟩ := hst
    exact isStrip_step hp₀ hno hp (k := 0) hs (Relation.EqvGen.rel _ _ (Or.inl ⟨hs, rfl⟩)) hreg
      (flips_apply φ).1.symm fun v _ w' hw' => ⟨w', hw', rfl⟩
  have hsheet : ∀ {p p'}, N.SheetStep p p' → IsStrip R p₀ p → IsStrip R p₀ p' := by
    intro p p' hst hp
    obtain ⟨φ, h⟩ := p
    have hreg := (isRegion_of_sheetStep hst).2
    obtain ⟨hs, rfl⟩ := hst
    exact isStrip_step hp₀ hno hp (k := 2) hs
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨hs, rfl⟩))) hreg
      (flips_apply φ).2.2.symm fun v _ w' hw' => ⟨w', hw', rfl⟩
  have hside : ∀ {p p'}, N.SideStep p p' → IsStrip R p₀ p → IsStrip R p₀ p' := by
    intro p p' hst hp
    obtain ⟨φ, h⟩ := p
    obtain ⟨hr, hr'⟩ := isRegion_of_sideStep hst
    have hle := hr.le_total N
    obtain ⟨hs, rfl⟩ := hst
    refine isStrip_step hp₀ hno hp (k := 1) hs
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨hs, rfl⟩))) hr'
      (flips_apply φ).2.1.symm fun v hv w' hw' => ?_
    simp only [(kindFlip_apply _).2.1, traceHeight, sideHeight, IsBetween] at hw' ⊢
    by_cases hc : φ.sideFlip.corner = φ.corner
    · simp only [hc, if_true] at hw' ⊢
      exact ⟨w', hw', rfl⟩
    · simp only [hc, if_false] at hw' ⊢
      exact ⟨2 * N.total φ - (w' + 1), by omega, by omega⟩
  induction h with
  | rel q q' h =>
    rcases h with h | h | h
    · refine ⟨hend h, hend ⟨h.surrounds, ?_⟩⟩
      obtain ⟨-, rfl⟩ := h
      exact Prod.ext ((g.isFlagSurface hx).invol₀ q.1).symm rfl
    · refine ⟨hside h, hside ⟨h.surrounds, ?_⟩⟩
      have hle := (isRegion_of_sideStep h).1.le_total N
      obtain ⟨-, rfl⟩ := h
      exact Prod.ext q.1.sideFlip_sideFlip.symm
        (by rw [N.total_sideFlip, sideHeight_sideFlip q.1 hle])
    · refine ⟨hsheet h, hsheet ⟨h.surrounds, ?_⟩⟩
      obtain ⟨-, rfl⟩ := h
      exact Prod.ext (g.sheetFlip_sheetFlip hx q.1).symm rfl
  | refl q => rfl
  | symm q q' _ ih => exact ih.symm
  | trans q q' q'' _ _ ih ih' => exact ih.trans ih'

/-- **A kept height outside**, from a kept region outside next to a finite curve of ends. -/
theorem exists_height_of_isOutside {p₀ : CellFlag x × ℕ} (hp₀ : N.IsTrace p₀.1 p₀.2)
    (hj₀ : jumpsIn (R.mem false) p₀) (hfin : (N.traceClass p₀).Finite) {i : Bool}
    (hi : R.mem false (traceSide p₀ i) = true) (ho : R.IsOutside (traceSide p₀ i)) :
    ∃ s φ, R.mem false (φ, flagHeight (N.names s) φ) = true ∧
      R.IsOutside (φ, flagHeight (N.names s) φ) := by
  classical
  by_contra hnone
  push Not at hnone
  let f : CellFlag x × ℕ → Bool := fun q => decide (IsStrip R p₀ q)
  have hpatch : ∀ q q', N.patchSetoid q q' → f q = f q' := fun q q' h =>
    decide_eq_decide.2 (isStrip_patch hp₀ hnone h)
  have hffin : {q | f q = true}.Finite := by
    refine (finite_regions (N := N) (hfin.image Prod.fst)).subset fun q hq => ?_
    obtain ⟨hr, -, -, v, hv, -⟩ := of_decide_eq_true hq
    exact ⟨⟨_, hv, rfl⟩, hr⟩
  -- it changes only at ends
  have hjump : ∀ φ w, N.IsTrace φ w → f (φ, w) ≠ f (φ, w + 1) →
      jumpsIn (R.mem false) (φ, w) := by
    intro φ w hw hne
    by_contra hnj
    refine hne (decide_eq_decide.2 ?_)
    have hm : R.mem false (φ, w) = R.mem false (φ, w + 1) := not_not.1 hnj
    have hout : R.IsOutside (φ, w) ↔ R.IsOutside (φ, w + 1) := by
      refine forall_congr' fun C => forall_congr' fun h => imp_congr_right fun _ =>
        ⟨fun H hJ hs hf => ?_, fun H hJ hs hf => ?_⟩ <;>
      have e : h (φ, w) = h (φ, w + 1) :=
        not_not.1 (mt (hf.jump φ w hw).1 fun h' => hnj (hJ _ h').2)
      exacts [e ▸ H hJ hs hf, e.symm ▸ H hJ hs hf]
    refine and_congr (iff_of_true hw.isRegion.1 hw.isRegion.2) (and_congr (by rw [hm])
      (and_congr hout (exists_congr fun v => and_congr_right fun hv => ?_)))
    have hvj : jumpsIn (R.mem false) (φ, v) := (R.jumpsIn_congr hv false).1 hj₀
    have hvw : v ≠ w := fun e => hnj (e ▸ hvj)
    refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩ <;> unfold IsBetween at hj h <;> dsimp only at hj h
    · by_cases e : j = w
      · exact e ▸ hnj
      · exact h j (by omega)
    · by_cases e : j = w
      · exact e ▸ hnj
      · exact h j (by omega)
  let C : Set (CellFlag x × ℕ) := {q | N.IsTrace q.1 q.2 ∧ f q ≠ f (q.1, q.2 + 1)}
  have hC : C.Finite := by
    refine (hffin.union (hffin.image fun r : CellFlag x × ℕ => (r.1, r.2 - 1))).subset
      fun q hq => ?_
    rcases Bool.eq_false_or_eq_true (f q) with e | e
    · exact Or.inl e
    · exact Or.inr ⟨(q.1, q.2 + 1), by simpa [e] using hq.2, by simp⟩
  have hside : ∀ q, f q ≠ f (q.1, q.2 + 1) ↔ f (traceSide q true) ≠ f (traceSide q false) :=
    fun q => jumpsIn_iff f q true
  have hs : N.IsFiniteSide C f := ⟨hpatch, fun q hq => (of_decide_eq_true hq).1, hffin,
    fun φ v hv => ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩⟩
  have hone : f (traceSide p₀ i) = true := decide_eq_true ⟨N.isRegion_traceSide hp₀ i, hi, ho,
    p₀.2, Setoid.refl' _ p₀, fun w hw => absurd hw (by
      unfold IsBetween traceSide
      dsimp only
      split_ifs <;> omega)⟩
  refine Bool.false_ne_true ((ho C f hC (fun q hq => ⟨hq.1, hjump q.1 q.2 hq.1 hq.2⟩)
    (fun q q' hqq hq => ⟨hqq.isTrace.2, ?_⟩) hs).symm.trans hone)
  have h : N.traceSetoid q q' := Relation.EqvGen.rel _ _ hqq
  rw [hside, ← hpatch _ _ (N.patchSetoid_traceSide h true),
    ← hpatch _ _ (N.patchSetoid_traceSide h false), ← hside]
  exact hq.2

section Lift

variable {G : Type} [Group G] {κ : τ × Fin 4 → G} (hκ : ∀ f, κ f * κ (g.partner f) = 1)

/-- Translations keep outside. -/
theorem IsOutside.translate {r : CellFlag (liftCoordinates G x) × ℕ}
    (h : (R.lift hκ).IsOutside r) (k : G) : (R.lift hκ).IsOutside (translateRegion k r) := by
  intro C f hC hJ hstep hf
  refine h (translateRegion k ⁻¹' C) (fun q => f (translateRegion k q))
    (hC.preimage (translateRegion_injective k).injOn)
    (fun p hp => ⟨(N.isTrace_translate hκ k p).1 (hJ _ hp).1, (hJ _ hp).2⟩)
    (fun p q hpq hp => hstep _ _ (N.traceStep_translate hκ k hpq) hp) ?_
  exact ⟨fun p q hpq => hf.patch _ _ (N.patchSetoid_translate hκ k hpq),
    fun p hp => (N.isRegion_translate hκ k p).1 (hf.region _ hp),
    hf.finite.preimage (translateRegion_injective k).injOn,
    fun φ v hv => hf.jump (Haken.translate k φ) v ((N.isTrace_translate hκ k (φ, v)).2 hv)⟩

variable [Finite τ]
  (hinf : ∀ φ : CellFlag (liftCoordinates G x),
    {ψ | flagSetoid (endPerm (liftCoordinates G x))
      (TetrahedralGluing.sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) φ ψ}.Infinite)
include hinf

/-- A region outside next to a curve where the kept layer ends, when all these curves are
finite. -/
theorem exists_isOutside_traceSide
    (hside : ∀ p, (N.lift hκ).IsTrace p.1 p.2 → jumpsIn ((R.lift hκ).mem false) p →
      ∃ f, (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f)
    (hne : ∃ p, (N.lift hκ).IsTrace p.1 p.2 ∧ jumpsIn ((R.lift hκ).mem false) p) :
    ∃ p i, (N.lift hκ).IsTrace p.1 p.2 ∧ jumpsIn ((R.lift hκ).mem false) p ∧
      (R.lift hκ).IsOutside (traceSide p i) := by
  classical
  let size : CellFlag (liftCoordinates G x) × ℕ → ℕ := fun p =>
    if h : ∃ f, (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f
    then Set.ncard {q | h.choose q = true} else 0
  have hsize : ∀ p f, (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f →
      size p = Set.ncard {q | f q = true} := fun p f hf => by
    have h : ∃ f, (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f := ⟨f, hf⟩
    rw [show size p = _ from dif_pos h, h.choose_spec.unique hinf hf]
  have hfin : (size '' {p | (N.lift hκ).IsTrace p.1 p.2 ∧
      jumpsIn ((R.lift hκ).mem false) p}).Finite := by
    have hbelow : {q : CellFlag x × ℕ | N.IsTrace q.1 q.2}.Finite :=
      (finite_regions (N := N) Set.finite_univ).subset fun q hq => ⟨trivial, hq.isRegion.1⟩
    refine (hbelow.image fun q => size (liftFlag q.1 1, q.2)).subset ?_
    rintro _ ⟨p, ⟨hp, hj⟩, rfl⟩
    obtain ⟨ψ, v⟩ := p
    obtain ⟨φ, k, rfl⟩ := exists_liftFlag ψ
    refine ⟨(φ, v), (N.isTrace_lift hκ (liftFlag φ k) v).1 hp, ?_⟩
    obtain ⟨f, hf⟩ := hside _ hp hj
    have hf' := IsFiniteSide.translate hκ hf k⁻¹
    rw [translateRegion_liftFlag, inv_mul_cancel] at hf'
    show size (liftFlag φ 1, v) = size (liftFlag φ k, v)
    rw [hsize _ f hf, hsize _ _ hf', ← Set.ncard_preimage_of_injective_subset_range
      (translateRegion_injective (x := x) k⁻¹⁻¹) (s := {q | f q = true}) fun q _ =>
        ⟨translateRegion k⁻¹ q, translateRegion_inv_translateRegion k⁻¹ q⟩]
    rfl
  obtain ⟨n, ⟨p, ⟨hp, hj⟩, rfl⟩, hmax⟩ :=
    hfin.exists_maximal (hne.imp' size fun p hp => ⟨p, hp, rfl⟩)
  obtain ⟨f, hf⟩ := hside p hp hj
  obtain ⟨i, -, hi⟩ := hf.exists_traceSide hp
  refine ⟨p, !i, hp, hj, isOutside_of_forall_class hinf hside fun q fq hq hjq hfq => ?_⟩
  by_contra hne'
  rw [Bool.not_eq_false] at hne'
  by_cases hqp : (N.lift hκ).traceSetoid q p
  · have e : (N.lift hκ).traceClass q = (N.lift hκ).traceClass p := Set.ext fun r =>
      ⟨fun h => Setoid.trans' _ (Setoid.symm' _ hqp) h, fun h => Setoid.trans' _ hqp h⟩
    rw [e] at hfq
    rw [hfq.unique hinf hf, hi] at hne'
    exact Bool.false_ne_true hne'
  have hin : fq p = true := by
    obtain ⟨h₁, h₂⟩ := hfq.eq_of_notMem hp (fun r hr hrq =>
      hqp (Setoid.trans' _ hrq (Setoid.symm' _ hr))) (Setoid.refl' _ p)
    unfold traceSide at hne'
    split_ifs at hne'
    exacts [hne', h₂.symm.trans hne']
  have hlt : Set.ncard {r | f r = true} < Set.ncard {r | fq r = true} := by
    refine Set.ncard_lt_ncard ⟨fun r hr => hfq.le_of_mem hinf hq hp hf hqp hin hr, fun h => ?_⟩
      hfq.finite
    exact Bool.false_ne_true (hi.symm.trans (h hne'))
  rw [← hsize p f hf, ← hsize q fq hfq] at hlt
  exact absurd (hmax ⟨q, ⟨hq, hjq⟩, rfl⟩ hlt.le) (not_le.2 hlt)

/-- Infinitely many translations keep a component. -/
theorem infinite_translations (ψ₁ : CellFlag (liftCoordinates G x)) :
    {k : G | flagSetoid (endPerm (liftCoordinates G x))
      (TetrahedralGluing.sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
      ψ₁ (Haken.translate k ψ₁)}.Infinite := by
  obtain ⟨χ, hχ⟩ : ∃ χ : CellFlag x, {ψ | flagSetoid (endPerm (liftCoordinates G x))
      (TetrahedralGluing.sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) ψ₁ ψ ∧ flagBelow ψ = χ}.Infinite := by
    by_contra hall
    simp only [not_exists, Set.not_infinite] at hall
    exact hinf ψ₁ ((Set.finite_iUnion hall).subset fun ψ hψ =>
      Set.mem_iUnion.2 ⟨flagBelow ψ, hψ, rfl⟩)
  obtain ⟨ψ₀, hψ₀, hbelow⟩ := hχ.nonempty
  refine Set.Infinite.of_image (fun k => Haken.translate k ψ₀) (hχ.mono fun ψ hψ => ?_)
  obtain ⟨k, rfl⟩ := exists_eq_translate (hbelow.trans hψ.2.symm)
  exact ⟨k, Setoid.trans' _ hψ.1 (Setoid.symm' _ (flagSetoid_translate hκ (hx := hx) k hψ₀)), rfl⟩

/-- Outside next to an end the kept layer is present. -/
theorem mem_of_isOutside
    (hsurf : IsExactSurface (endPerm (liftCoordinates G x))
      (TetrahedralGluing.sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)))
    (hsc : IsFlipSimplyConnected ![endPerm (liftCoordinates G x),
      TetrahedralGluing.sidePerm (liftCoordinates G x),
      (liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)])
    (hT : (R.lift hκ).IsTight)
    (hfin : ∀ p, (N.lift hκ).IsTrace p.1 p.2 → jumpsIn ((R.lift hκ).mem false) p →
      ((N.lift hκ).traceClass p).Finite)
    {p : CellFlag (liftCoordinates G x) × ℕ} (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hj : jumpsIn ((R.lift hκ).mem false) p) {i : Bool}
    (ho : (R.lift hκ).IsOutside (traceSide p i)) :
    (R.lift hκ).mem false (traceSide p i) = true := by
  classical
  by_contra hm
  rw [Bool.not_eq_true] at hm
  obtain ⟨hon, hoff⟩ := hj.mem_presentSide
  have hi : i = !presentSide ((R.lift hκ).mem false) p := by
    rcases Bool.eq_or_eq_not i (presentSide ((R.lift hκ).mem false) p) with e | e
    · rw [e, hon] at hm
      exact absurd hm (by decide)
    · exact e
  subst hi
  set r := traceSide p !presentSide ((R.lift hκ).mem false) p with hrdef
  let A : CellFlag (liftCoordinates G x) × ℕ → Bool := fun s =>
    decide ((R.lift hκ).componentSetoid false r s)
  let C : Set (CellFlag (liftCoordinates G x) × ℕ) :=
    {s | (N.lift hκ).IsTrace s.1 s.2 ∧ A s ≠ A (s.1, s.2 + 1)}
  have hA : ∀ s s', (R.lift hκ).componentSetoid false s s' → A s = A s' := fun s s' h =>
    decide_eq_decide.2 ⟨fun h' => Setoid.trans' _ h' h,
      fun h' => Setoid.trans' _ h' (Setoid.symm' _ h)⟩
  have hCJ : ∀ s ∈ C, jumpsIn ((R.lift hκ).mem false) s := fun s hs => by
    by_contra hnj
    refine hs.2 (hA _ _ (Relation.EqvGen.rel _ _
      (Or.inr ⟨s, decide (s.2 % 2 = 1), hs.1, hnj, ?_, ?_⟩)))
    exacts [(traceSide_lower s.1 s.2).symm, (traceSide_upper s.1 s.2).symm]
  have hCfin : C.Finite := by
    refine ((hfin p hp hj).union ((hfin p hp hj).image (N.lift hκ).twin)).subset fun s hs => ?_
    have hjs := hCJ s hs
    obtain ⟨hons, hoffs⟩ := hjs.mem_presentSide
    have hin : (R.lift hκ).componentSetoid false r
        (traceSide s !presentSide ((R.lift hκ).mem false) s) := by
      have hAp : A (traceSide s (presentSide ((R.lift hκ).mem false) s)) = false := by
        refine decide_eq_false fun h => ?_
        have := (R.lift hκ).mem_eq_of_component h
        rw [hons, hm] at this
        exact Bool.false_ne_true this
      have hne := (jumpsIn_iff A s (presentSide ((R.lift hκ).mem false) s)).1 hs.2
      rw [hAp] at hne
      exact of_decide_eq_true (Bool.of_not_eq_false (Ne.symm hne))
    rcases hT.kept_boundary p s hp hs.1 hj hjs hin with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(N.lift hκ).twin s, by
        have h' := (N.lift hκ).twin_traceSetoid h
        rwa [(N.lift hκ).twin_twin hp] at h', (N.lift hκ).twin_twin hs.1⟩
  have hstep : ∀ s s', (N.lift hκ).TraceStep s s' → s ∈ C → s' ∈ C := fun s s' h hs => by
    have h' : (N.lift hκ).traceSetoid s s' := Relation.EqvGen.rel _ _ h
    refine ⟨h.isTrace.2, (jumpsIn_iff A s' true).2 ?_⟩
    rw [← hA _ _ (Relation.EqvGen.rel _ _ (Or.inl ((N.lift hκ).patchSetoid_traceSide h' true))),
      ← hA _ _ (Relation.EqvGen.rel _ _ (Or.inl ((N.lift hκ).patchSetoid_traceSide h' _)))]
    exact (jumpsIn_iff A s true).1 hs.2
  obtain ⟨f, hf⟩ := exists_isFiniteSide hsurf hsc hCfin (fun s hs => hs.1) hstep
  let F : CellFlag (liftCoordinates G x) × ℕ → Bool := fun s => A s ^^ f s
  have hrF : F r = true := by
    have : f r = false := ho C f hCfin (fun s hs => ⟨hs.1, hCJ s hs⟩) hstep hf
    simp only [F, this, Bool.xor_false]
    exact decide_eq_true (Setoid.refl' _ r)
  have hconst : ∀ s, (N.lift hκ).IsRegion s.1 s.2 →
      flagSetoid (endPerm (liftCoordinates G x))
        (TetrahedralGluing.sidePerm (liftCoordinates G x))
        ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) p.1 s.1 →
      (R.lift hκ).mem false s = true → f s = true := fun s hs hc hms => by
    have e : F s = F r := eq_on_component (M := N.lift hκ) (F := F) (φ₀ := p.1)
      (fun a b h => congrArg₂ xor (hA a b (Relation.EqvGen.rel _ _ (Or.inl h))) (hf.patch a b h))
      (fun φ v _ hv => by
        have h := hf.jump φ v hv
        have e : (φ, v) ∈ C ↔ A (φ, v) ≠ A (φ, v + 1) := ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
        rw [e] at h
        simp only [F]
        revert h
        cases A (φ, v) <;> cases A (φ, v + 1) <;> cases f (φ, v) <;> cases f (φ, v + 1) <;> simp)
      hs ((N.lift hκ).isRegion_traceSide hp _) hc (Setoid.refl' _ _)
    have hAs : A s = false := decide_eq_false fun h => by
      have := (R.lift hκ).mem_eq_of_component h
      rw [hms, hm] at this
      exact Bool.false_ne_true this
    simpa only [F, hAs, Bool.false_xor, hrF] using e
  -- infinitely many translations keep the component
  let s := traceSide p (presentSide ((R.lift hκ).mem false) p)
  have hK := infinite_translations hκ (hx := hx) hinf p.1
  refine (hK.image (f := fun k => translateRegion k s) fun k _ k' _ h => ?_) (hf.finite.subset ?_)
  · have h' : Haken.translate k s.1 = Haken.translate k' s.1 := congrArg Prod.fst h
    exact mul_right_cancel (congrArg (fun ψ : CellFlag (liftCoordinates G x) => ψ.tetrahedron.2) h')
  rintro _ ⟨k, hk, rfl⟩
  exact hconst _ ((N.isRegion_translate hκ k s).2 ((N.lift hκ).isRegion_traceSide hp _)) hk hon

/-- **A kept height outside all finite sides of kept ends**, when all these curves are finite. -/
theorem exists_keptHeight_outside
    (hsurf : IsExactSurface (endPerm (liftCoordinates G x))
      (TetrahedralGluing.sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)))
    (hsc : IsFlipSimplyConnected ![endPerm (liftCoordinates G x),
      TetrahedralGluing.sidePerm (liftCoordinates G x),
      (liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)])
    (hT : (R.lift hκ).IsTight) (hkept : ∃ r, N.IsRegion r.1 r.2 ∧ R.mem false r = true)
    (hfin : ∀ p, (N.lift hκ).IsTrace p.1 p.2 → jumpsIn ((R.lift hκ).mem false) p →
      ((N.lift hκ).traceClass p).Finite) :
    ∃ s φ, (R.lift hκ).mem false (φ, flagHeight ((N.lift hκ).names s) φ) = true ∧
      ∀ k, (R.lift hκ).IsOutside
        (translateRegion k (φ, flagHeight ((N.lift hκ).names s) φ)) := by
  suffices h : ∃ s φ, (R.lift hκ).mem false (φ, flagHeight ((N.lift hκ).names s) φ) = true ∧
      (R.lift hκ).IsOutside (φ, flagHeight ((N.lift hκ).names s) φ) by
    obtain ⟨s, φ, hm, ho⟩ := h
    exact ⟨s, φ, hm, fun k => ho.translate hκ k⟩
  by_cases hne : ∃ p, (N.lift hκ).IsTrace p.1 p.2 ∧ jumpsIn ((R.lift hκ).mem false) p
  · obtain ⟨p, i, hp, hj, ho⟩ := exists_isOutside_traceSide hκ hinf (fun p hp hj =>
      exists_isFiniteSide hsurf hsc (hfin p hp hj)
        (fun q hq => ((N.lift hκ).isTrace_iff_of_traceSetoid hq).1 hp)
        fun q q' h hq => Setoid.trans' (N.lift hκ).traceSetoid hq (Relation.EqvGen.rel _ _ h)) hne
    exact exists_height_of_isOutside hp hj (hfin p hp hj)
      (mem_of_isOutside hκ hinf hsurf hsc hT hfin hp hj ho) ho
  · obtain ⟨⟨φ, v⟩, hr, hm⟩ := hkept
    have hr' : (N.lift hκ).IsRegion (liftFlag φ (1 : G)) v :=
      (N.isRegion_lift hκ (liftFlag φ 1) v).2 hr
    refine ⟨0, liftFlag φ 1, ?_, fun C f _ hJ _ hf => ?_⟩
    · exact (eq_of_forall_trace (fun j => (R.lift hκ).mem false (liftFlag φ 1, j)) hr'
        ((N.lift hκ).isRegion_flagHeight 0 _) fun w _ _ hw =>
          not_not.1 fun h => hne ⟨(_, w), hw, h⟩).symm.trans hm
    · exact hf.eq_false hinf (fun φ w _ h => hne ⟨(φ, w), hJ _ h⟩) _

end Lift

end NormalSurfaces.Haken.Naming.Regluing
