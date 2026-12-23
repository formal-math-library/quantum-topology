/-
Periodic lines of a lift and what a periodic side beside them can be.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.BandColour
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Halves
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.LineSide
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TraceLine

/-!
# Periodic lines

An infinite trace curve of the lift of finite coordinates is a line that a translation moves
along itself, and so is the line of the twins, which is another one.  A value on the regions of
the component whose changes the translation keeps is periodic.  As one line bounds no periodic
side, the component has infinitely many orbits, it is not covered by two sets with finitely many
orbits, one of another translation and kept by the first, and no set with finitely many orbits of
any translation has one line as boundary.

## Main definitions

* `NormalSurfaces.Haken.Naming.IsPeriodicLine`: a numbered trace curve moved along itself.

## Main results

* `NormalSurfaces.Haken.Naming.exists_periodicLine`: infinite trace curves are periodic lines.
* `NormalSurfaces.Haken.Naming.IsPeriodicLine.twin_ne`: twins are on another line.
* `NormalSurfaces.Haken.Naming.IsPeriodicLine.periodic_of_jump`: periodic values.
* `NormalSurfaces.Haken.Naming.IsPeriodicLine.not_covered`: the component is large.
* `NormalSurfaces.Haken.Naming.IsPeriodicLine.not_side`: one line is no boundary.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}

/-- The line `f` of traces of the lift is a whole curve, moved `n` steps along by `k`. -/
structure IsPeriodicLine (N : Naming g hx) (hκ : ∀ f, κ f * κ (g.partner f) = 1) (k : G) (n : ℕ)
    (f : ℤ → CellFlag (liftCoordinates G x) × ℕ) : Prop where
  /-- No trace occurs twice. -/
  inj : Function.Injective f
  /-- Neighbours are steps apart. -/
  step : ∀ i, (N.lift hκ).TraceStep (f i) (f (i + 1))
  /-- It is the whole curve. -/
  range_eq : Set.range f = {r | (N.lift hκ).traceSetoid (f 0) r}
  /-- The translation moves it. -/
  pos : 0 < n
  /-- By `n` steps. -/
  shift : ∀ i, translateRegion k (f i) = f (i + n)

variable {N : Naming g hx} {hκ : ∀ f, κ f * κ (g.partner f) = 1}

/-- **An infinite trace curve of the lift of finite coordinates is a periodic line.** -/
theorem exists_periodicLine [Finite τ] (hG : ∀ a : G, a * a = 1 → a = 1)
    {p : CellFlag (liftCoordinates G x) × ℕ} (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hinf : {r | (N.lift hκ).traceSetoid p r}.Infinite) :
    ∃ k n f, N.IsPeriodicLine hκ k n f ∧ f 0 = p := by
  obtain ⟨f, h0, hinj, hstep, hall⟩ := (N.lift hκ).exists_traceLine hp hinf
  have hrange : Set.range f = {r | (N.lift hκ).traceSetoid (f 0) r} := by
    rw [h0]
    refine Set.Subset.antisymm ?_ fun r hr => hall r hr
    rintro _ ⟨i, rfl⟩
    show (N.lift hκ).traceSetoid p (f i)
    induction i using Int.induction_on with
    | zero => rw [h0]
    | succ i ih => exact Setoid.trans' _ ih (Relation.EqvGen.rel _ _ (hstep i))
    | pred i ih =>
      have h := hstep (-(i : ℤ) - 1)
      rw [sub_add_cancel] at h
      exact Setoid.trans' _ ih (Setoid.symm' _ (Relation.EqvGen.rel _ _ h))
  obtain ⟨k, hk1, hk⟩ := N.exists_period hκ hp hinf
  obtain ⟨m, hm⟩ := hall _ hk
  obtain ⟨n, hn, hshift⟩ := N.exists_shift hκ hG hinj hstep hk1 ⟨m, by rw [h0, hm]⟩
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · refine ⟨k⁻¹, (-n).toNat, f, ⟨hinj, hstep, hrange, by omega, fun i => ?_⟩, h0⟩
    rw [Int.toNat_of_nonneg (by omega), show i = i - n + n by ring, ← hshift,
      translateRegion_inv_translateRegion]
    congr 1
    ring
  · refine ⟨k, n.toNat, f, ⟨hinj, hstep, hrange, by omega, fun i => ?_⟩, h0⟩
    rw [Int.toNat_of_nonneg hpos.le]
    exact hshift i

namespace IsPeriodicLine

variable {k : G} {n : ℕ} {f : ℤ → CellFlag (liftCoordinates G x) × ℕ}
  (hf : N.IsPeriodicLine hκ k n f)
include hf

/-- All its members are traces of one curve. -/
theorem traceSetoid (i : ℤ) : (N.lift hκ).traceSetoid (f 0) (f i) :=
  (Set.ext_iff.1 hf.range_eq (f i)).1 ⟨i, rfl⟩

/-- The first is a trace. -/
theorem isTrace (i : ℤ) : (N.lift hκ).IsTrace (f i).1 (f i).2 :=
  (hf.step i).isTrace.1

/-- The powers of the translation. -/
theorem shift_zpow (m : ℤ) (i : ℤ) : translateRegion (k ^ m) (f i) = f (i + m * n) :=
  translateRegion_zpow_shift hf.shift m i

/-- The translation has infinite order. -/
theorem zpow_ne_one (m : ℤ) (hm : m ≠ 0) : k ^ m ≠ 1 := by
  intro h
  have e := hf.shift_zpow m 0
  rw [h, translateRegion_one, zero_add] at e
  exact mul_ne_zero hm (Int.natCast_ne_zero.2 hf.pos.ne') (hf.inj e).symm

/-- The twins make another periodic line. -/
theorem twin : N.IsPeriodicLine hκ k n fun i => (N.lift hκ).twin (f i) where
  inj i j h := hf.inj (by
    have := congrArg (N.lift hκ).twin h
    rwa [(N.lift hκ).twin_twin (hf.isTrace i), (N.lift hκ).twin_twin (hf.isTrace j)] at this)
  step i := (hf.step i).twin
  range_eq := by
    refine Set.Subset.antisymm ?_ fun r hr => ?_
    · rintro _ ⟨i, rfl⟩
      exact (N.lift hκ).twin_traceSetoid (hf.traceSetoid i)
    · have h := (N.lift hκ).twin_traceSetoid hr
      rw [(N.lift hκ).twin_twin (hf.isTrace 0)] at h
      obtain ⟨i, hi⟩ := (Set.ext_iff.1 hf.range_eq _).2 h
      exact ⟨i, by
        simp only [hi]
        exact (N.lift hκ).twin_twin
          ((N.lift hκ).isTrace_iff_of_traceSetoid hr
            |>.1 ((N.lift hκ).isTrace_twin (hf.isTrace 0)))⟩
  pos := hf.pos
  shift i := by rw [← N.twin_translate hκ, hf.shift]

/-- **The twins are on another line.** -/
theorem twin_ne : ¬ (N.lift hκ).traceSetoid (f 0) ((N.lift hκ).twin (f 0)) := by
  intro h
  obtain ⟨c, hc⟩ := (Set.ext_iff.1 hf.range_eq _).2 h
  -- one of two twins on the line comes first
  obtain ⟨b, d, hbd, hb, hd⟩ : ∃ b d, b ≤ d ∧ (N.lift hκ).twin (f b) = f d ∧
      (N.lift hκ).twin (f d) = f b := by
    have hc' : (N.lift hκ).twin (f c) = f 0 := by
      rw [hc, (N.lift hκ).twin_twin (hf.isTrace 0)]
    rcases le_total 0 c with h₀ | h₀
    exacts [⟨0, c, h₀, hc.symm, hc'⟩, ⟨c, 0, h₀, hc', hc.symm⟩]
  have hnext : ∀ i m r, (N.lift hκ).twin (f i) = f m → (N.lift hκ).TraceStep (f i) r →
      (N.lift hκ).twin r = f (m + 1) ∨ (N.lift hκ).twin r = f (m - 1) := fun i m r e hr => by
    have hback := hf.step (m - 1)
    rw [sub_add_cancel] at hback
    rcases TraceStep.eq_or_eq (e ▸ hr.twin) (hf.step m) hback.symm with e' | e' | e'
    exacts [Or.inl e', Or.inr e', absurd (hf.inj e') (by omega)]
  obtain ⟨ε, hε, h1⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (N.lift hκ).twin (f (b + 1)) = f (d + ε) := by
    rcases hnext b d _ hb (hf.step b) with e | e
    exacts [⟨1, Or.inl rfl, e⟩, ⟨-1, Or.inr rfl, e⟩]
  have htr : ∀ {i j}, (N.lift hκ).twin (f i) = f j → (N.lift hκ).twin (f j) = f i := fun e => by
    rw [← e, (N.lift hκ).twin_twin (hf.isTrace _)]
  have key : ∀ m : ℕ, (N.lift hκ).twin (f (b + m)) = f (d + ε * m) ∧
      (N.lift hκ).twin (f (b + m + 1)) = f (d + ε * (m + 1)) := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using hb, by simpa using h1⟩
    | succ m ih =>
      refine ⟨by push_cast; rw [← add_assoc]; exact ih.2, ?_⟩
      push_cast
      rw [← add_assoc]
      rcases hnext _ _ _ ih.2 (hf.step (b + m + 1)) with e | e <;>
        rcases hε with rfl | rfl <;>
        first
          | exact e.trans (congrArg f (by omega))
          | (exfalso
             have := hf.inj ((htr e).symm.trans
               ((congrArg (fun j => (N.lift hκ).twin (f j)) (by omega)).trans (htr ih.1)))
             omega)
  rcases hε with rfl | rfl
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, d = b + m := ⟨(d - b).toNat, by omega⟩
    have e := (key m).1
    rw [← hm, hd] at e
    have := hf.inj e
    obtain rfl : d = b := by omega
    exact twin_fst_ne (hf.isTrace d) (congrArg Prod.fst hd)
  · have e := (key n).1
    rw [← hf.shift, N.twin_translate hκ, hb, hf.shift] at e
    have := hf.inj e
    have := hf.pos
    omega

/-- The component of the line. -/
theorem flagSetoid_translate_iff (ψ : CellFlag (liftCoordinates G x)) :
    flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
        ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) (f 0).1 (translate k ψ) ↔
      flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
        ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) (f 0).1 ψ := by
  set W := flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
  have hstep : ∀ i, W (f i).1 (f (i + 1)).1 := fun i =>
    flagSetoid_of_traceSetoid (.rel _ _ (hf.step i))
  have hn : W (f 0).1 (f n).1 := by
    have : ∀ m : ℕ, W (f 0).1 (f m).1 := fun m => by
      induction m with
      | zero => exact Setoid.refl' _ _
      | succ m ih => exact Setoid.trans' _ ih (by push_cast; exact hstep m)
    exact this n
  have hT : W (f 0).1 (translate k (f 0).1) := by
    rw [show translate k (f 0).1 = (f n).1 from
      congrArg Prod.fst ((hf.shift 0).trans (congrArg f (zero_add _)))]
    exact hn
  constructor
  · intro h
    have h' : W (translate k (f 0).1) (translate k ψ) := Setoid.trans' _ (Setoid.symm' _ hT) h
    have h'' := flagSetoid_translate hκ (hx := hx) k⁻¹ h'
    rwa [translate_inv_translate, translate_inv_translate] at h''
  · exact fun h => Setoid.trans' _ hT (flagSetoid_translate hκ (hx := hx) k h)

/-- **A value whose changes the translation keeps is periodic on the component.** -/
theorem periodic_of_jump {K : CellFlag (liftCoordinates G x) × ℕ → Bool}
    (hpatch : ∀ a b, (N.lift hκ).patchSetoid a b → K a = K b)
    (hregion : ∀ a, K a = true → (N.lift hκ).IsRegion a.1 a.2)
    (hwall : ∀ a, K a = true → flagSetoid (endPerm (liftCoordinates G x))
      (sidePerm (liftCoordinates G x)) ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
      (f 0).1 a.1)
    (hjump : ∀ a, (N.lift hκ).IsTrace a.1 a.2 →
      (jumpsIn K (translateRegion k a) ↔ jumpsIn K a)) (r) :
    K (translateRegion k r) = K r := by
  set W := flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
  by_cases hr : (N.lift hκ).IsRegion r.1 r.2 ∧ W (f 0).1 r.1
  · have h0 := (N.lift hκ).isRegion_traceSide (hf.isTrace 0) true
    have e : xor (K (translateRegion k r)) (K r) = false := by
      refine (eq_on_component (F := fun r => xor (K (translateRegion k r)) (K r))
        (fun a b h => ?_) (fun φ v _ hv => ?_) hr.1 h0 hr.2 (Setoid.refl' _ _)).trans ?_
      · rw [hpatch a b h, hpatch _ _ (N.patchSetoid_translate hκ k h)]
      · have h := hjump (φ, v) hv
        simp only [jumpsIn, translateRegion] at h
        revert h
        simp only [translateRegion]
        cases K (translate k φ, v) <;> cases K (translate k φ, v + 1) <;> cases K (φ, v) <;>
          cases K (φ, v + 1) <;> simp
      · have e : K (traceSide (f (0 + n)) true) = K (traceSide (f 0) true) :=
          hpatch _ _ ((N.lift hκ).patchSetoid_traceSide
            (Setoid.symm' _ (hf.traceSetoid _)) true)
        rw [← hf.shift] at e
        show xor (K (translateRegion k (traceSide (f 0) true))) _ = false
        rw [show translateRegion k (traceSide (f 0) true) =
          traceSide (translateRegion k (f 0)) true from rfl, e, Bool.xor_self]
    revert e
    cases K (translateRegion k r) <;> cases K r <;> decide
  · have h₁ : K r ≠ true := fun h => hr ⟨hregion r h, hwall r h⟩
    have h₂ : K (translateRegion k r) ≠ true := fun h => hr
      ⟨(N.isRegion_translate hκ k r).1 (hregion _ h),
        (hf.flagSetoid_translate_iff r.1).1 (hwall _ h)⟩
    rw [Bool.eq_false_iff.2 h₁, Bool.eq_false_iff.2 h₂]

variable (hplaced : IsEdgePlaced g κ)
  (hsurf : IsExactSurface (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)))
include hplaced

/-- **No set with finitely many orbits of any translation has the line as its boundary.** -/
theorem not_side {K : CellFlag (liftCoordinates G x) × ℕ → Bool}
    (hpatch : ∀ a b, (N.lift hκ).patchSetoid a b → K a = K b)
    (hregion : ∀ a, K a = true → (N.lift hκ).IsRegion a.1 a.2)
    (hperiodic : ∀ a, K (translateRegion k a) = K a) {k' : G}
    (hfin : HasFiniteOrbits k' (Prod.fst '' {a | K a = true}))
    (hjump : ∀ a, (N.lift hκ).IsTrace a.1 a.2 → (jumpsIn K a ↔ a ∈ Set.range f)) : False := by
  obtain ⟨r, hr⟩ : ∃ r, K r = true := by
    have h := (hjump _ (hf.isTrace 0)).2 ⟨0, rfl⟩
    exact ⟨_, h.mem_presentSide.1⟩
  obtain ⟨i, m, hi, hm, hpow⟩ := hfin.exists_zpow_eq hf.zpow_ne_one (fun ψ hψ j => by
    obtain ⟨a, ha, rfl⟩ := hψ
    exact ⟨translateRegion (k ^ j) a,
      (apply_translateRegion_zpow hperiodic j a).trans ha, rfl⟩) ⟨r.1, r, hr, rfl⟩
  refine not_isPeriodicSide_line (N := N) (hκ := hκ) hplaced hf.inj hf.step
    (k := k ^ i) (n := i * n) (mul_ne_zero hi (Int.natCast_ne_zero.2 hf.pos.ne'))
    (fun j => hf.shift_zpow i j) K ?_
  exact
    { patch := hpatch
      region := hregion
      periodic := apply_translateRegion_zpow hperiodic i
      finite := hpow ▸ hfin.zpow hm
      jump := fun φ v hv => hjump (φ, v) hv }

include hsurf

/-- **The component has infinitely many orbits.** -/
theorem not_hasFiniteOrbits :
    ¬ HasFiniteOrbits k {ψ | flagSetoid (endPerm (liftCoordinates G x))
      (sidePerm (liftCoordinates G x)) ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
      (f 0).1 ψ} := by
  classical
  intro hW
  set W := flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
  have hclosed : ∀ a b, (N.lift hκ).TraceStep a b → a ∈ Set.range f → b ∈ Set.range f :=
    fun a b hab ha => by
      rw [hf.range_eq] at ha ⊢
      exact Setoid.trans' (N.lift hκ).traceSetoid ha (Relation.EqvGen.rel a b hab)
  obtain ⟨q, hq, hqe, hqs, hqt⟩ :=
    exists_crossingParity (N := N.lift hκ) (C := Set.range f) hsurf hclosed
  let K : CellFlag (liftCoordinates G x) × ℕ → Bool := fun a =>
    decide ((N.lift hκ).IsRegion a.1 a.2 ∧ W (f 0).1 a.1 ∧ q a = 1)
  have hWstep : ∀ {a b}, (N.lift hκ).patchSetoid a b → (W (f 0).1 a.1 ↔ W (f 0).1 b.1) ∧
      q a = q b := by
    intro a b h
    induction h with
    | rel a b h =>
      have hW' : W a.1 b.1 := flagSetoid_of_patchSetoid (.rel _ _ h)
      refine ⟨⟨fun h' => Setoid.trans' _ h' hW',
        fun h' => Setoid.trans' _ h' (Setoid.symm' _ hW')⟩, ?_⟩
      obtain ⟨ψ, v⟩ := a
      rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
      exacts [(hqe ψ v hs).symm, (hqs ψ v hs).symm, (hqt ψ v hs).symm]
    | refl a => exact ⟨Iff.rfl, rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩
  have hpatch : ∀ a b, (N.lift hκ).patchSetoid a b → K a = K b := fun a b h => by
    simp only [K, (N.lift hκ).isRegion_iff_of_patch h, (hWstep h).1, (hWstep h).2]
  have hregion : ∀ a, K a = true → (N.lift hκ).IsRegion a.1 a.2 := fun a h =>
    (of_decide_eq_true h).1
  have hjump : ∀ a, (N.lift hκ).IsTrace a.1 a.2 → (jumpsIn K a ↔ a ∈ Set.range f) := by
    rintro ⟨φ, v⟩ hv
    obtain ⟨hr, hr'⟩ := hv.isRegion
    by_cases hW' : W (f 0).1 φ
    · simp only [jumpsIn, K, ne_eq, decide_eq_decide, hr, hr', hW', true_and, hq]
      generalize q (φ, v) = a
      by_cases hC : (φ, v) ∈ Set.range f <;> simp only [hC, if_true, if_false, iff_true, iff_false]
        <;> revert a <;> decide
    · refine iff_of_false (by simp [jumpsIn, K, hW']) fun h => hW' ?_
      rw [hf.range_eq] at h
      exact flagSetoid_of_traceSetoid h
  refine hf.not_side hplaced hpatch hregion (fun a => hf.periodic_of_jump hpatch hregion
    (fun a h => (of_decide_eq_true h).2.1) (fun a ha => ?_) a) (k' := k) (hW.mono ?_) hjump
  · rw [hjump a ha, hjump _ ((N.isTrace_translate hκ k a).2 ha)]
    exact ⟨fun ⟨i, hi⟩ => ⟨i - n, translateRegion_injective k (by
        rw [hf.shift, sub_add_cancel, hi])⟩, fun ⟨i, hi⟩ => ⟨i + n, by rw [← hf.shift, hi]⟩⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (of_decide_eq_true ha).2.1

/-- **The component is not covered** by two sets with finitely many orbits, one of another
translation and kept by that of the line. -/
theorem not_covered {k' : G} {T T' : Set (CellFlag (liftCoordinates G x))}
    (hT : HasFiniteOrbits k' T) (hTk : ∀ ψ, translate k ψ ∈ T ↔ ψ ∈ T) (hne : T.Nonempty)
    (hT' : HasFiniteOrbits k T')
    (hcover : ∀ ψ, flagSetoid (endPerm (liftCoordinates G x))
      (sidePerm (liftCoordinates G x)) ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
      (f 0).1 ψ → ψ ∈ T ∪ T') : False := by
  have hkeep : ∀ (j : ℤ) ψ, translate (k ^ j) ψ ∈ T ↔ ψ ∈ T := by
    intro j
    induction j using Int.induction_on with
    | zero => simp [translate_one]
    | succ j ih => exact fun ψ => by rw [zpow_add_one, translate_mul, ih, hTk]
    | pred j ih =>
      intro ψ
      rw [zpow_sub_one, translate_mul, ih, ← hTk (translate k⁻¹ ψ), ← translate_mul,
        mul_inv_cancel, translate_one]
  obtain ⟨i, m, hi, hm, hpow⟩ :=
    hT.exists_zpow_eq hf.zpow_ne_one (fun ψ hψ j => (hkeep j ψ).2 hψ) hne
  exact hf.not_hasFiniteOrbits hplaced hsurf
    (((hpow ▸ hT.zpow hm : HasFiniteOrbits (k ^ i) T).of_zpow.union hT').mono hcover)

end IsPeriodicLine

end NormalSurfaces.Haken.Naming
