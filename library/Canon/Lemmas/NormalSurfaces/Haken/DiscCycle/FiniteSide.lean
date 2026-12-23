/-
Finite sides of finite trace classes.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.CrossingParity

/-!
# Finite sides of finite trace classes

On a simply connected exact surface a finite set of traces, closed under steps, is the boundary of
finitely many regions: the parity of crossings with the traces has changes that are those of
finitely many cells, so it differs from a finite set by a constant on every component.  When all
components are infinite these regions are unique, so the sides of two classes are nested or
disjoint.  When the space has exact cocycles mod two, a class with a finite side has at most one
trace in a flag, and its twin class is another one.

## Main definitions

* `NormalSurfaces.Haken.Naming.IsFiniteSide`: finitely many regions bounded by given traces.
* `NormalSurfaces.Haken.Naming.traceClass`: the traces of one trace curve.

## Main results

* `NormalSurfaces.Haken.Naming.exists_isFiniteSide`: finite sets of closed traces bound.
* `NormalSurfaces.Haken.Naming.IsFiniteSide.unique`: finite sides are unique.
* `NormalSurfaces.Haken.Naming.IsFiniteSide.le_of_mem`: a side with its boundary inside another.
* `NormalSurfaces.Haken.Naming.IsFiniteSide.eq_of_flag`: one trace of a class in a flag.
* `NormalSurfaces.Haken.Naming.IsFiniteSide.not_traceSetoid_twin`: twins bound different sides.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

variable (N) in
/-- The traces of the trace curve of a trace. -/
def traceClass (p : CellFlag x × ℕ) : Set (CellFlag x × ℕ) :=
  {q | N.traceSetoid p q}

variable (N) in
/-- Finitely many regions, whole patches, whose boundary is the set `C` of traces. -/
structure IsFiniteSide (C : Set (CellFlag x × ℕ)) (f : CellFlag x × ℕ → Bool) : Prop where
  /-- A patch is chosen as a whole. -/
  patch : ∀ p q, N.patchSetoid p q → f p = f q
  /-- Only regions are chosen. -/
  region : ∀ p, f p = true → N.IsRegion p.1 p.2
  /-- They are finitely many. -/
  finite : {p | f p = true}.Finite
  /-- The choice changes across the traces of `C` alone. -/
  jump : ∀ φ v, N.IsTrace φ v → (f (φ, v) ≠ f (φ, v + 1) ↔ (φ, v) ∈ C)

/-- **A finite set of traces that is closed under steps bounds finitely many regions** on a simply
connected exact surface. -/
theorem exists_isFiniteSide (hsurf : IsExactSurface (endPerm x) (sidePerm x) (g.sheetPerm hx))
    (hsc : IsFlipSimplyConnected ![endPerm x, sidePerm x, g.sheetPerm hx])
    {C : Set (CellFlag x × ℕ)} (hC : C.Finite) (htr : ∀ p ∈ C, N.IsTrace p.1 p.2)
    (hstep : ∀ p q, N.TraceStep p q → p ∈ C → q ∈ C) : ∃ f, N.IsFiniteSide C f := by
  classical
  obtain ⟨q, hq, hqe, hqs, hqt⟩ := exists_crossingParity (C := C) hsurf hstep
  obtain ⟨w₁, w₂, hw₀, hw₁, hw₂, h01⟩ := exists_sideWeights hsc hC htr hstep hq
  let H : Fin 3 → CellFlag x → ℕ := fun s φ => flagHeight (N.names s) φ
  let D : CellFlag x → ZMod 2 := fun φ => q (φ, H 0 φ) + w₂ φ
  have hD1 : ∀ φ, D φ = q (φ, H 1 φ) + w₁ φ := fun φ => by
    have h := h01 φ
    show q (φ, H 0 φ) + w₂ φ = _
    revert h
    generalize q (φ, H 0 φ) = a
    generalize q (φ, H 1 φ) = b
    generalize w₁ φ = c
    generalize w₂ φ = d
    revert a b c d
    decide
  have hD₀ : ∀ φ, D φ.endFlip = D φ := fun φ => by
    show q (φ.endFlip, H 0 φ.endFlip) + w₂ φ.endFlip = _
    rw [hw₀, show H 0 φ.endFlip = H 0 φ from (N.flagHeight_piece_endFlip φ).1]
    exact congrArg (· + w₂ φ) (hqe φ (H 0 φ) (surrounds_self φ N.piece N.arc).1)
  have hD₁ : ∀ φ, D φ.sideFlip = D φ := fun φ => by
    show q (φ.sideFlip, H 0 φ.sideFlip) + w₂ φ.sideFlip = _
    rw [hw₁,
      show H 0 φ.sideFlip = sideHeight φ (N.total φ) (H 0 φ) from
        (N.flagHeight_piece_sideFlip φ).1]
    exact congrArg (· + w₂ φ) (hqs φ (H 0 φ) (surrounds_self φ N.piece N.point).1)
  have hD₂ : ∀ φ, D (g.sheetFlip hx φ) = D φ := fun φ => by
    rw [hD1, hD1]
    show q (g.sheetFlip hx φ, H 1 (g.sheetFlip hx φ)) + w₁ (g.sheetFlip hx φ) = _
    rw [hw₂,
      show H 1 (g.sheetFlip hx φ) = H 1 φ from (N.flagHeight_arc_sheetFlip φ).1]
    exact congrArg (· + w₁ φ) (hqt φ (H 1 φ) (surrounds_self φ N.arc N.point).1)
  refine ⟨fun p => decide (N.IsRegion p.1 p.2 ∧ q p + D p.1 = 1), ⟨fun p p' h => ?_,
    fun p hp => (of_decide_eq_true hp).1, ?_, fun φ v hv => ?_⟩⟩
  · suffices e : q p + D p.1 = q p' + D p'.1 by
      simp only [N.isRegion_iff_of_patch h, e]
    induction h with
    | rel p p' h =>
      obtain ⟨φ, v⟩ := p
      rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;> dsimp only at hs ⊢
      · rw [hD₀, hqe φ v hs]
      · rw [hD₁, hqs φ v hs]
      · rw [hD₂, hqt φ v hs]
    | refl p => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · refine (finite_regions (N := N)
      ((hC.image Prod.fst).union w₂.support.finite_toSet)).subset fun p hp => ?_
    obtain ⟨hr, h1⟩ := of_decide_eq_true hp
    refine ⟨?_, hr⟩
    by_contra hT
    simp only [Set.mem_union, Set.mem_image, not_or, Finset.mem_coe,
      Finsupp.mem_support_iff, not_not] at hT
    have e : q (p.1, p.2) = q (p.1, H 0 p.1) :=
      eq_of_forall_trace (fun v => q (p.1, v)) hr (N.isRegion_flagHeight 0 p.1) fun v _ _ _ => by
        rw [hq, if_neg fun h => hT.1 ⟨(p.1, v), h, rfl⟩, add_zero]
    rw [show q p = q (p.1, p.2) from rfl, e] at h1
    revert h1
    show q (p.1, H 0 p.1) + (q (p.1, H 0 p.1) + w₂ p.1) = 1 → False
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, hT.2]
    decide
  · obtain ⟨hr, hr'⟩ := hv.isRegion
    simp only [ne_eq, decide_eq_decide, hr, hr', true_and, hq]
    generalize q (φ, v) = a
    generalize D φ = d
    by_cases hC : (φ, v) ∈ C <;> simp only [hC, if_true, if_false, iff_true, iff_false] <;>
      revert a d <;> decide

omit N in
/-- The side of a trace away from the corner. -/
theorem traceSide_upper (φ : CellFlag x) (v : ℕ) :
    traceSide (φ, v) (!decide (v % 2 = 1)) = (φ, v + 1) := by
  simp [traceSide]

omit N in
/-- The side of a trace toward the corner. -/
theorem traceSide_lower (φ : CellFlag x) (v : ℕ) :
    traceSide (φ, v) (decide (v % 2 = 1)) = (φ, v) := by
  simp [traceSide]

/-- A step keeps the middle cell. -/
theorem middle_of_step {a b : CellFlag x × ℕ} (h : N.TraceStep a b) :
    N.cellSetoid (middleNode a false) (middleNode b false) := by
  obtain ⟨φ, v⟩ := a
  have hsur : ∀ {a b : CellFlag x → Bool}, CrossesSide φ a b v →
      Surrounds φ a b (traceSide (φ, v) false).2 := fun {a b} hc => by
    unfold CrossesSide at hc
    unfold Surrounds traceSide
    dsimp only
    split_ifs <;> omega
  rcases h with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · exact N.sideNode_endStep (p := traceSide (φ, v) false) ⟨hsur hc, rfl⟩ _
  · have hv : v < 2 * N.total φ := by
      have h₀ : flagHeight N.piece φ ≤ 2 * N.total φ := N.flagHeight_le 0 φ
      have h₂ : flagHeight N.point φ ≤ 2 * N.total φ := N.flagHeight_le 2 φ
      simp only [CrossesSide] at hc
      omega
    have h := N.sideNode_sideStep (p := traceSide (φ, v) false)
      (q := (φ.sideFlip, sideHeight φ (N.total φ) (traceSide (φ, v) false).2))
      ⟨hsur hc, rfl⟩ (decide (v % 2 = 0))
    have e : decide (traceHeight φ (N.total φ) v % 2 = 0) =
        if φ.sideFlip.corner = φ.corner then decide (v % 2 = 0) else !decide (v % 2 = 0) := by
      unfold traceHeight
      split_ifs
      · rfl
      · simp only [← decide_not, decide_eq_decide]
        omega
    unfold middleNode
    dsimp only
    rw [traceSide_sideFlip φ hv false, e]
    exact h
  · exact N.sideNode_sheetStep (p := traceSide (φ, v) false) ⟨hsur hc, rfl⟩ _

section Middle

variable (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
include hexact

/-- The middle of the next trace of a flag is on the other side. -/
theorem middleSign_succ {φ : CellFlag x} {v : ℕ} (hv : N.IsTrace φ v)
    (hv' : N.IsTrace φ (v + 1)) :
    N.middleSign hexact (φ, v + 1) = !N.middleSign hexact (φ, v) := by
  have h := N.sideColour_ne hexact (p := (φ, v + 1)) hv'.isRegion.1 (decide (v % 2 = 0))
  rw [← N.sideColour_middleNode hexact (p := (φ, v)) hv (!decide (v % 2 = 1)),
    ← N.sideColour_middleNode hexact (p := (φ, v + 1)) hv' (decide ((v + 1) % 2 = 1))]
  unfold middleNode
  rw [traceSide_upper, traceSide_lower]
  dsimp only
  rw [show decide ((v + 1) % 2 = 0) = !decide (v % 2 = 0) by
    simp only [← decide_not, decide_eq_decide]; omega]
  exact h


/-- The middles of one trace curve are on one side. -/
theorem middleSign_congr {a b : CellFlag x × ℕ} (h : N.traceSetoid a b) :
    N.middleSign hexact a = N.middleSign hexact b := by
  induction h with
  | rel a b h => exact congrArg (N.sideColour hexact) (Quotient.sound (middle_of_step h))
  | refl a => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Middle

namespace IsFiniteSide

variable {C D : Set (CellFlag x × ℕ)} {f f' : CellFlag x × ℕ → Bool}

/-- Two sides combined. -/
theorem combine (hf : N.IsFiniteSide C f) (hf' : N.IsFiniteSide D f') (o : Bool → Bool → Bool)
    (ho : o false false = false) :
    N.IsFiniteSide {p | o (f p) (f' p) ≠ o (f (p.1, p.2 + 1)) (f' (p.1, p.2 + 1))}
      fun p => o (f p) (f' p) where
  patch p q h := by rw [hf.patch p q h, hf'.patch p q h]
  region p hp := by
    by_cases h : f p = true
    · exact hf.region p h
    · refine hf'.region p ?_
      revert hp
      cases hfp : f' p <;> simp [Bool.eq_false_iff.2 h, ho]
  finite := (hf.finite.union hf'.finite).subset fun p hp => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Bool.not_eq_true] at h
    simp [h.1, h.2, ho] at hp
  jump φ v _ := Iff.rfl

/-- The boundary matters only at traces. -/
theorem congr (hf : N.IsFiniteSide C f)
    (h : ∀ φ v, N.IsTrace φ v → ((φ, v) ∈ C ↔ (φ, v) ∈ D)) : N.IsFiniteSide D f where
  patch := hf.patch
  region := hf.region
  finite := hf.finite
  jump φ v hv := (hf.jump φ v hv).trans (h φ v hv)

variable (hinf : ∀ φ : CellFlag x,
  {ψ | flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) φ ψ}.Infinite)
include hinf

/-- **Finite sides are unique**, when all components are infinite. -/
theorem unique (hf : N.IsFiniteSide C f) (hf' : N.IsFiniteSide C f') : f = f' := by
  have hu := hf.combine hf' xor rfl
  set u : CellFlag x × ℕ → Bool := fun p => xor (f p) (f' p) with hudef
  have hflag : ∀ φ h, N.IsRegion φ h → u (φ, h) = u (φ, flagHeight (N.names 0) φ) := fun φ h hr =>
    eq_of_forall_trace (fun v => u (φ, v)) hr (N.isRegion_flagHeight 0 φ) fun v _ _ hv => by
      have h₁ := hf.jump φ v hv
      have h₂ := hf'.jump φ v hv
      revert h₁ h₂
      simp only [hudef]
      by_cases hm : (φ, v) ∈ C <;> cases f (φ, v) <;> cases f (φ, v + 1) <;> cases f' (φ, v) <;>
        cases f' (φ, v + 1) <;> simp [hm]
  let F : CellFlag x → Bool := fun φ => u (φ, flagHeight (N.names 0) φ)
  have hF : ∀ φ ψ, flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) φ ψ → F φ = F ψ := by
    refine fun φ ψ h => flagSetoid_le (r := Setoid.ker F) ?_ ?_ ?_ h <;> intro φ
    · show F φ = F φ.endFlip
      refine Eq.trans ?_ (congrArg (fun v => u (φ.endFlip, v))
        (N.flagHeight_piece_endFlip φ).1.symm)
      exact hu.patch _ _ (.rel _ _ (Or.inl ⟨(surrounds_self φ N.piece N.arc).1, rfl⟩))
    · show F φ = F φ.sideFlip
      refine Eq.trans ?_ (congrArg (fun v => u (φ.sideFlip, v))
        (N.flagHeight_piece_sideFlip φ).1.symm)
      exact hu.patch _ _ (.rel _ _ (Or.inr (Or.inl ⟨(surrounds_self φ N.piece N.point).1, rfl⟩)))
    · show F φ = F (g.sheetFlip hx φ)
      have e₁ : ∀ χ, F χ = u (χ, flagHeight (N.names 1) χ) := fun χ =>
        (hflag χ _ (N.isRegion_flagHeight 1 χ)).symm
      rw [e₁, e₁]
      refine Eq.trans ?_ (congrArg (fun v => u (g.sheetFlip hx φ, v))
        (N.flagHeight_arc_sheetFlip φ).1.symm)
      exact hu.patch _ _ (.rel _ _ (Or.inr (Or.inr ⟨(surrounds_self φ N.arc N.point).1, rfl⟩)))
  funext p
  by_contra hne
  have hp : u p = true := by
    revert hne
    simp only [hudef]
    cases f p <;> cases f' p <;> decide
  refine hinf p.1 (((hu.finite).image Prod.fst).subset fun ψ hψ => ?_)
  refine ⟨(ψ, flagHeight (N.names 0) ψ), ?_, rfl⟩
  exact (hF _ _ hψ).symm.trans ((hflag p.1 p.2 (hu.region p hp)).symm.trans hp)

/-- Without boundary nothing is chosen. -/
theorem eq_false (hf : N.IsFiniteSide C f) (h : ∀ φ v, N.IsTrace φ v → (φ, v) ∉ C) (p) :
    f p = false := by
  have h0 : N.IsFiniteSide (∅ : Set (CellFlag x × ℕ)) fun _ => false :=
    ⟨fun _ _ _ => rfl, fun _ h => absurd h (by simp), by simp, fun _ _ _ => by simp⟩
  exact congrFun ((hf.congr fun φ v hv => iff_of_false (h φ v hv) id).unique hinf h0) p

omit hinf

variable {p q : CellFlag x × ℕ}

/-- A side has one value beside a class outside its boundary. -/
theorem eq_of_notMem (hf : N.IsFiniteSide C f) (hp : N.IsTrace p.1 p.2)
    (hC : ∀ r, N.traceSetoid p r → r ∉ C) (h : N.traceSetoid p q) :
    f q = f p ∧ f (q.1, q.2 + 1) = f p := by
  have hq := (N.isTrace_iff_of_traceSetoid h).1 hp
  have hside : ∀ r, N.IsTrace r.1 r.2 → N.traceSetoid p r →
      f (r.1, r.2 + 1) = f r ∧ f (traceSide r false) = f r := fun r hr hpr => by
    have e : f (r.1, r.2 + 1) = f r := by
      by_contra hne
      exact hC r hpr ((hf.jump r.1 r.2 hr).1 (Ne.symm hne))
    refine ⟨e, ?_⟩
    unfold traceSide
    split_ifs
    exacts [rfl, e]
  have e : f q = f p := by
    rw [← (hside q hq h).2, ← (hside p hp (Setoid.refl' _ p)).2]
    exact (hf.patch _ _ (N.patchSetoid_traceSide h false)).symm
  exact ⟨e, (hside q hq h).1.trans e⟩

include hinf in
/-- **A side whose boundary lies inside another side lies inside it.** -/
theorem le_of_mem (hp : N.IsTrace p.1 p.2) (hq : N.IsTrace q.1 q.2)
    (hf : N.IsFiniteSide (N.traceClass p) f) (hf' : N.IsFiniteSide (N.traceClass q) f')
    (hne : ¬ N.traceSetoid p q) (hin : f q = true) {r} (hr : f' r = true) : f r = true := by
  have hjump : ∀ φ v, N.IsTrace φ v →
      (N.traceSetoid p (φ, v) → f' (φ, v) = f' p ∧ f' (φ, v + 1) = f' p ∧
        ¬ N.traceSetoid q (φ, v)) ∧
      (N.traceSetoid q (φ, v) → f (φ, v) = f q ∧ f (φ, v + 1) = f q ∧
        ¬ N.traceSetoid p (φ, v)) := fun φ v _ => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h₁, h₂⟩ := hf'.eq_of_notMem hp
        (fun r hr hrq => hne (Setoid.trans' _ hr (Setoid.symm' _ hrq))) h
      exact ⟨h₁, h₂, fun h' => hne (Setoid.trans' _ h (Setoid.symm' _ h'))⟩
    · obtain ⟨h₁, h₂⟩ := hf.eq_of_notMem hq
        (fun r hr hrp => hne (Setoid.trans' _ hrp (Setoid.symm' _ hr))) h
      exact ⟨h₁, h₂, fun h' => hne (Setoid.trans' _ h' (Setoid.symm' _ h))⟩
  have hand := hf.combine hf' and rfl
  cases hfp : f' p
  · -- the common part has the boundary of `f'`
    have e := (hand.congr (D := N.traceClass q) fun φ v hv => ?_).unique hinf hf'
    · have h := congrFun e r
      simp only [hr, Bool.and_true] at h
      exact h
    have h₁ := hf.jump φ v hv
    have h₂ := hf'.jump φ v hv
    obtain ⟨hp', hq'⟩ := hjump φ v hv
    simp only [Set.mem_ofPred_eq, traceClass, hin, hfp] at h₁ h₂ hp' hq' ⊢
    revert h₁ h₂ hp' hq'
    by_cases hP : N.traceSetoid p (φ, v) <;> by_cases hQ : N.traceSetoid q (φ, v) <;>
      cases f (φ, v) <;> cases f (φ, v + 1) <;> cases f' (φ, v) <;> cases f' (φ, v + 1) <;>
        simp [hP, hQ]
  · -- both boundaries would lie inside both
    have hxor := hf.combine hf' xor rfl
    have e := (hand.congr (D := {r | xor (f r) (f' r) ≠ xor (f (r.1, r.2 + 1))
      (f' (r.1, r.2 + 1))}) fun φ v hv => ?_).unique hinf hxor
    · have h := congrFun e p
      simp only [hfp] at h
      revert h
      cases f p <;> simp
    have h₁ := hf.jump φ v hv
    have h₂ := hf'.jump φ v hv
    obtain ⟨hp', hq'⟩ := hjump φ v hv
    simp only [Set.mem_ofPred_eq, traceClass, hin, hfp] at h₁ h₂ hp' hq' ⊢
    revert h₁ h₂ hp' hq'
    by_cases hP : N.traceSetoid p (φ, v) <;> by_cases hQ : N.traceSetoid q (φ, v) <;>
      cases f (φ, v) <;> cases f (φ, v + 1) <;> cases f' (φ, v) <;> cases f' (φ, v + 1) <;>
        simp [hP, hQ]

omit hinf

variable (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
include hexact

/-- **A class with a finite side has one trace in a flag at most.** -/
theorem eq_of_flag (hp : N.IsTrace p.1 p.2) (hf : N.IsFiniteSide (N.traceClass p) f)
    {φ : CellFlag x} {v v' : ℕ} (hv : N.traceSetoid p (φ, v)) (hv' : N.traceSetoid p (φ, v')) :
    v = v' := by
  suffices key : ∀ {v v' : ℕ}, v < v' → N.traceSetoid p (φ, v) → ¬ N.traceSetoid p (φ, v') by
    rcases lt_trichotomy v v' with h | h | h
    exacts [absurd hv' (key h hv), h, absurd hv (key h hv')]
  intro v v' hlt hv hv'
  classical
  have hex : ∃ w, v < w ∧ N.traceSetoid p (φ, w) := ⟨v', hlt, hv'⟩
  obtain ⟨hvw, hw⟩ := Nat.find_spec hex
  set w := Nat.find hex
  have ht : ∀ {u}, N.traceSetoid p (φ, u) → N.IsTrace φ u := fun {u} h =>
    (N.isTrace_iff_of_traceSetoid h).1 hp
  have hbetween : ∀ u, v ≤ u → u ≤ w → N.IsTrace φ u := fun u h₁ h₂ => by
    obtain ⟨⟨a, ha⟩, -⟩ := ht hv
    obtain ⟨-, b, hb⟩ := ht hw
    exact ⟨⟨a, ha.trans h₁⟩, b, h₂.trans_lt hb⟩
  have hmid : ∀ d, v + d ≤ w →
      N.middleSign hexact (φ, v + d) = (N.middleSign hexact (φ, v) ^^ decide (d % 2 = 1)) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc,
        middleSign_succ hexact (v := v + d) (hbetween _ (by omega) (by omega))
          (hbetween _ (by omega) hd),
        ih (by omega), show decide ((d + 1) % 2 = 1) = !decide (d % 2 = 1) by
          simp only [← decide_not, decide_eq_decide]; omega, Bool.xor_not]
  have hsame := hmid (w - v) (by omega)
  rw [show v + (w - v) = w by omega,
    ← middleSign_congr hexact (Setoid.trans' _ (Setoid.symm' _ hv) hw)] at hsame
  have heven : (w - v) % 2 = 0 := by
    by_contra h
    rw [decide_eq_true (show (w - v) % 2 = 1 by omega)] at hsame
    revert hsame
    cases N.middleSign hexact (φ, v) <;> decide
  -- above both the same is chosen
  have hup : f (φ, v + 1) = f (φ, w + 1) := by
    have h := hf.patch _ _ (N.patchSetoid_traceSide (Setoid.trans' _ (Setoid.symm' _ hv) hw)
      (!decide (v % 2 = 1)))
    rw [traceSide_upper, show decide (v % 2 = 1) = decide (w % 2 = 1) by
      simp only [decide_eq_decide]; omega, traceSide_upper] at h
    exact h
  have hlow : f (φ, v + 1) = f (φ, w) :=
    eq_of_forall_trace (fun u => f (φ, u)) (ht hv).isRegion.2 (ht hw).isRegion.1
      fun u h₁ h₂ hu => by
        by_contra hne
        have hm := (hf.jump φ u hu).1 hne
        exact Nat.find_min hex (show u < w by omega) ⟨by omega, hm⟩
  exact (hf.jump φ w (ht hw)).2 hw (hlow.symm.trans hup)

/-- **Twins bound different sides.** -/
theorem not_traceSetoid_twin (hp : N.IsTrace p.1 p.2) (hf : N.IsFiniteSide (N.traceClass p) f) :
    ¬ N.traceSetoid p (N.twin p) := by
  intro hself
  have hclosed : ∀ r, N.IsTrace r.1 r.2 → (N.traceSetoid p r ↔ N.traceSetoid p (N.twin r)) :=
    fun r hr => ⟨fun h => Setoid.trans' _ hself (N.twin_traceSetoid h), fun h => by
      have h' := Setoid.trans' _ hself (N.twin_traceSetoid h)
      rwa [N.twin_twin hr] at h'⟩
  let U : CellFlag x × ℕ → ZMod 2 := fun r => if f r = true then 1 else 0
  have hU : N.IsEvenParity U := by
    refine ⟨fun a b h => by simp only [U, hf.patch a b h], fun φ v hv => ?_⟩
    have h₁ := hf.jump φ v hv
    have h₂ := hf.jump (N.twin (φ, v)).1 (N.twin (φ, v)).2 (N.isTrace_twin hv)
    have h₃ := hclosed (φ, v) hv
    simp only [traceClass, Set.mem_ofPred_eq, Prod.mk.eta] at h₁ h₂
    simp only [U]
    revert h₁ h₂ h₃
    by_cases hP : N.traceSetoid p (φ, v) <;> by_cases hQ : N.traceSetoid p (N.twin (φ, v)) <;>
      cases f (φ, v) <;> cases f (φ, v + 1) <;> cases f (N.twin (φ, v)) <;>
        cases f ((N.twin (φ, v)).1, (N.twin (φ, v)).2 + 1) <;> simp [hP, hQ] <;> decide
  obtain ⟨col, hcol⟩ := N.exists_cellColour hexact hU
  have hval : ∀ r, N.traceSetoid p r → ∀ j, f (traceSide r j) ≠ f (traceSide r (!j)) := by
    intro r hr j
    have h := (hf.jump r.1 r.2 ((N.isTrace_iff_of_traceSetoid hr).1 hp)).2 hr
    unfold traceSide
    rcases Nat.mod_two_eq_zero_or_one r.2 with hpar | hpar <;> cases j <;>
      simp [hpar, h, Ne.symm h]
  obtain ⟨j, hj⟩ : ∃ j, f (traceSide p j) = true := by
    have := hval p (Setoid.refl' _ p) false
    rw [Bool.not_false] at this
    cases h : f (traceSide p false)
    · refine ⟨true, ?_⟩
      revert this
      rw [h]
      cases f (traceSide p true) <;> simp
    · exact ⟨false, h⟩
  have hpq := N.patchSetoid_traceSide hself j
  have hj' : f (traceSide (N.twin p) j) = true := (hf.patch _ _ hpq).symm.trans hj
  have hout : ∀ r, N.traceSetoid p r → f (traceSide r j) = true →
      f (traceSide r (!j)) = false := fun r hr h => by
    have := hval r hr j
    rw [h] at this
    exact Bool.eq_false_iff.2 (Ne.symm this)
  have := N.band_side hexact col hcol hp (i := j) (j := j)
    (if_pos hj) (if_neg (by rw [hout p (Setoid.refl' _ p) hj]; decide))
    (if_pos hj') (if_neg (by rw [hout _ hself hj']; decide))
    (N.plusColour_congr hexact col hpq)
  exact Bool.self_ne_not _ this

end IsFiniteSide

end NormalSurfaces.Haken.Naming
