/-
Values along the curves where layers end.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.EdgePotential
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingHandshake
import Mathlib.SetTheory.Cardinal.Order

/-!
# Values along the ends of the layers

Of an end of a layer and its twin one is primary: the end of a copy, or either of two ends of the
kept layer.  Given values on the chords, the primary ends carry a function that changes by the
differences of these values where a curve crosses a side between an arc and a point: along the
finite curves the differences cancel by counting over the copies.  Twins share it.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.exists_jumpValue`: the function on the ends.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

variable {H : Type} [CommGroup H]

omit [CommGroup H] in
/-- A function kept across the changes of the end and of the face is kept at the twins of a
change of the end. -/
private theorem apply_twin_endFlip {P : CellFlag x × ℕ → H}
    (hP₀ : ∀ φ j, CrossesSide φ N.piece N.arc j → P (φ.endFlip, j) = P (φ, j))
    (hP₁ : ∀ φ j, CrossesSide φ N.piece N.point j →
      P (φ.sideFlip, traceHeight φ (N.total φ) j) = P (φ, j))
    {φ : CellFlag x} {j : ℕ} (hc : CrossesSide φ N.piece N.arc j) :
    P (N.twin (φ.endFlip, j)) = P (N.twin (φ, j)) := by
  have ht : N.TraceStep (φ, j) (φ.endFlip, j) := Or.inl ⟨hc, rfl⟩
  rcases ht.twin with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
  · rw [e]
    exact hP₀ _ _ h
  · rw [e]
    exact hP₁ _ _ h
  · have hback := N.twin_sheetFlip (N.twin (φ, j)).1 (N.twin (φ, j)).2
    rw [← e, N.twin_twin ht.isTrace.2, N.twin_twin ht.isTrace.1] at hback
    exact absurd (congrArg Prod.fst hback) ((g.isFlagSurface hx).ne₀₂ φ)

open scoped Classical in
/-- **Values at the crossings of sides between arcs and points are differences along the trace
curves**, when they cancel over every finite union of curves. -/
theorem exists_sheetTracePotential (hH : ∀ a : H, a * a = 1) (v : CellFlag x × ℕ → H)
    (hv : ∀ S : Finset (CellFlag x × ℕ), (∀ p ∈ S, N.IsTrace p.1 p.2) →
      (∀ p ∈ S, ∀ q, N.TraceStep p q → q ∈ S) →
      ∏ p ∈ S.filter (fun p => CrossesSide p.1 N.arc N.point p.2), v p = 1) :
    ∃ P : CellFlag x × ℕ → H,
      (∀ φ j, CrossesSide φ N.piece N.arc j → P (φ.endFlip, j) = P (φ, j)) ∧
      (∀ φ j, CrossesSide φ N.piece N.point j →
        P (φ.sideFlip, traceHeight φ (N.total φ) j) = P (φ, j)) ∧
      ∀ φ j, CrossesSide φ N.arc N.point j →
        P (g.sheetFlip hx φ, j) = P (φ, j) * (v (φ, j) * v (g.sheetFlip hx φ, j)) := by
  let D := {d : (CellFlag x × ℕ) × Fin 3 // N.CrossesKind d.2 d.1}
  let α : D → D := fun d => ⟨(N.kindFlip d.1.2 d.1.1, d.1.2), d.2.kindFlip.1⟩
  have hα : Function.Involutive α := fun d =>
    Subtype.ext (Prod.ext d.2.kindFlip.2 rfl)
  let w : D → H := fun d => if d.1.2 = 2 then v d.1.1 else 1
  obtain ⟨P, hP⟩ := exists_edgePotential hH hα (fun d : D => d.1.1) w fun c hc hb => by
    let S := c.support.image fun d : D => d.1.1
    have hback : ∀ d ∈ c.support, α d ∈ c.support := fun d hd => by
      have h : c.mapDomain α (α d) = c d := Finsupp.mapDomain_apply hα.injective c d
      rw [hc] at h
      rw [Finsupp.mem_support_iff] at hd ⊢
      rwa [h]
    -- with one dart of a trace both are in the family
    have hboth : ∀ d ∈ c.support, ∀ d' : D, d'.1.1 = d.1.1 → d' ∈ c.support := by
      intro d hd d' hd'
      by_contra hn
      obtain ⟨d₂, hd₂, he, hne⟩ : ∃ d₂ ∈ c.support, d₂.1.1 = d.1.1 ∧ d₂ ≠ d := by
        by_contra hnot
        push Not at hnot
        have h := congrArg (fun b : CellFlag x × ℕ →₀ ZMod 2 => b d.1.1) hb
        simp only [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.coe_zero, Pi.zero_apply] at h
        rw [Finsupp.sum, Finset.sum_eq_single d (fun b hb' hbd =>
          Finsupp.single_eq_of_ne fun e => hbd (hnot b hb' e.symm)) fun h' => absurd hd h',
          Finsupp.single_eq_same] at h
        exact Finsupp.mem_support_iff.1 hd h
      have hk : d.1.2 ≠ d₂.1.2 := fun e => hne (Subtype.ext (Prod.ext he e.symm))
      have hk' : d'.1.2 ≠ d.1.2 := fun e => hn (by rwa [Subtype.ext (Prod.ext hd' e)])
      have hk₂ : d'.1.2 ≠ d₂.1.2 := fun e =>
        hn (by rwa [Subtype.ext (Prod.ext (hd'.trans he.symm) e)])
      obtain ⟨k, hk₀⟩ := N.not_crossesKind_all d.1.1
      have h₁ := d.2
      have h₂ := d₂.2
      have h₃ := d'.2
      rw [he] at h₂
      rw [hd'] at h₃
      rcases (by decide : ∀ a b c k : Fin 3, a ≠ b → c ≠ a → c ≠ b → k = a ∨ k = b ∨ k = c)
        _ _ _ k hk hk' hk₂ with rfl | rfl | rfl
      exacts [hk₀ h₁, hk₀ h₂, hk₀ h₃]
    have hS : ∀ p ∈ S, ∀ q, N.TraceStep p q → q ∈ S := by
      intro p hp q hq
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨k, hk, rfl⟩ := exists_kind_of_traceStep hq
      exact Finset.mem_image.2 ⟨_, hback _ (hboth d hd ⟨(d.1.1, k), hk⟩ rfl), rfl⟩
    have hSt : ∀ p ∈ S, N.IsTrace p.1 p.2 := fun p hp => by
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hp
      exact d.2.isTrace
    rw [← hv S hSt hS, ← Finset.prod_filter]
    refine Finset.prod_bij (fun d _ => d.1.1) (fun d hd => ?_) (fun a ha b hb' e => ?_)
      (fun p hp => ?_) fun d _ => rfl
    · obtain ⟨hd, hk⟩ := Finset.mem_filter.1 hd
      exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨d, hd, rfl⟩,
        (show N.CrossesKind 2 d.1.1 from hk ▸ d.2)⟩
    · exact Subtype.ext (Prod.ext e ((Finset.mem_filter.1 ha).2.trans
        (Finset.mem_filter.1 hb').2.symm))
    · obtain ⟨hp, hcr⟩ := Finset.mem_filter.1 hp
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨⟨(d.1.1, 2), hcr⟩, Finset.mem_filter.2 ⟨hboth d hd _ rfl, rfl⟩, rfl⟩
  exact ⟨P, fun φ j h => (hP ⟨((φ, j), 0), h⟩).trans (by simp [w, α]),
    fun φ j h => (hP ⟨((φ, j), 1), h⟩).trans (by simp [w, α]),
    fun φ j h => (hP ⟨((φ, j), 2), h⟩).trans rfl⟩

namespace Regluing

variable {u : τ → Fin 4 → ZMod 2} (R : N.Regluing u)

open scoped Classical in
/-- The curve of the end of a copy, or the first of two curves. -/
private def IsPrimary (p : CellFlag x × ℕ) : Prop :=
  jumpsIn (R.mem true) p ∨ ¬ jumpsIn (R.mem true) (N.twin p) ∧
    WellOrderingRel (Quotient.mk N.traceSetoid p) (Quotient.mk N.traceSetoid (N.twin p))

/-- A whole curve is primary with one of its traces. -/
private theorem isPrimary_congr {p q : CellFlag x × ℕ} (h : N.traceSetoid p q) :
    R.IsPrimary p ↔ R.IsPrimary q := by
  rw [IsPrimary, IsPrimary, R.jumpsIn_congr h, R.jumpsIn_congr (N.twin_traceSetoid h),
    Quotient.sound h, Quotient.sound (N.twin_traceSetoid h)]

/-- Of an end and its twin one is primary. -/
private theorem isPrimary_twin (hR : R.IsTight) {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2)
    {ℓ : Bool} (hj : jumpsIn (R.mem ℓ) p) : R.IsPrimary (N.twin p) ↔ ¬ R.IsPrimary p := by
  have hcopy : ∀ q, N.IsTrace q.1 q.2 → jumpsIn (R.mem true) q →
      ¬ jumpsIn (R.mem true) (N.twin q) := fun q hq h h' =>
    Bool.false_ne_true (R.layer_unique (N.isTrace_twin hq) (hR.copy_twin q hq h) h')
  simp only [IsPrimary, N.twin_twin hp]
  by_cases h₁ : jumpsIn (R.mem true) p
  · simp [h₁, hcopy p hp h₁]
  by_cases h₂ : jumpsIn (R.mem true) (N.twin p)
  · simp [h₁, h₂]
  -- two ends of the kept layer lie on two curves
  simp only [h₁, h₂, false_or, not_false_eq_true, true_and]
  have hf : jumpsIn (R.mem false) p := by
    cases ℓ
    exacts [hj, absurd hj h₁]
  obtain ⟨ℓ', hj'⟩ := R.twin false p hp hf
  have hf' : jumpsIn (R.mem false) (N.twin p) := by
    cases ℓ'
    exacts [hj', absurd hj' h₂]
  have hne : Quotient.mk N.traceSetoid p ≠ Quotient.mk N.traceSetoid (N.twin p) := fun e => by
    have h := R.junction false false p hp hf hf'
    rw [← R.presentSide_congr (Quotient.exact e) false] at h
    simp at h
  refine ⟨fun h h' => asymm_of WellOrderingRel h h', fun h => ?_⟩
  rcases trichotomous_of WellOrderingRel (Quotient.mk N.traceSetoid p)
    (Quotient.mk N.traceSetoid (N.twin p)) with h' | h' | h'
  exacts [absurd h' h, absurd h' hne, h']

/-- **The function on the ends of the layers**: twins share it, it is kept across the changes of
the end and of the face, and across the change of the tetrahedron it moves by the difference of
the values of the interval beside it. -/
theorem exists_jumpValue (hR : R.IsTight) (hH : ∀ a : H, a * a = 1)
    {f : Bool × CellFlag x × ℕ → H} (hf : ∀ a b, R.Link a b → f a = f b) {F : R.Node → H}
    (hF : ∀ n, F (R.sidePerm n) = F n)
    (hnode : ∀ n, f (R.nodeSeg n) * f (R.nodeSeg (R.sheetPerm n)) = F n * F (R.sheetPerm n)) :
    ∃ s : CellFlag x × ℕ → H,
      (∀ ℓ p, N.IsTrace p.1 p.2 → jumpsIn (R.mem ℓ) p → s (N.twin p) = s p) ∧
      (∀ ℓ φ j, CrossesSide φ N.piece N.arc j → jumpsIn (R.mem ℓ) (φ, j) →
        s (φ.endFlip, j) = s (φ, j)) ∧
      (∀ ℓ φ j, CrossesSide φ N.piece N.point j → jumpsIn (R.mem ℓ) (φ, j) →
        s (φ.sideFlip, traceHeight φ (N.total φ) j) = s (φ, j)) ∧
      ∀ ℓ φ j, CrossesSide φ N.arc N.point j → jumpsIn (R.mem ℓ) (φ, j) →
        s (g.sheetFlip hx φ, j) = s (φ, j) *
          (f (ℓ, traceSide (φ, j) (presentSide (R.mem ℓ) (φ, j))) * f (sheetSeg (g := g) (hx := hx)
            (ℓ, traceSide (φ, j) (presentSide (R.mem ℓ) (φ, j))))) := by
  classical
  let layer : CellFlag x × ℕ → Bool := fun p => decide (jumpsIn (R.mem true) p)
  let v : CellFlag x × ℕ → H := fun p =>
    if R.IsPrimary p ∧ ∃ ℓ, jumpsIn (R.mem ℓ) p then
      f (layer p, traceSide p (presentSide (R.mem (layer p)) p)) else 1
  have hlayer : ∀ {p ℓ}, N.IsTrace p.1 p.2 → jumpsIn (R.mem ℓ) p → layer p = ℓ := by
    intro p ℓ hp h
    cases ℓ
    · exact decide_eq_false fun h' => Bool.false_ne_true (R.layer_unique hp h h')
    · exact decide_eq_true h
  obtain ⟨P, hP₀, hP₁, hP₂⟩ := exists_sheetTracePotential (N := N) hH v fun S hSt hS => by
    have hclass : ∀ p ∈ S, {q | N.traceSetoid p q}.Finite := fun p hp =>
      S.finite_toSet.subset fun q h => (mem_iff_of_traceSetoid
        (J := (S : Set (CellFlag x × ℕ))) (fun p q hpq hp => hS p hp q hpq) h).1 hp
    have hval : ∀ p ∈ S, jumpsIn (R.mem true) p →
        v p = f (true, traceSide p (presentSide (R.mem true) p)) := fun p hp h => by
      simp only [v]
      rw [if_pos ⟨Or.inl h, true, h⟩, hlayer (hSt p hp) h]
    rw [← R.prod_copyEnds_eq_one hR hH hf hF hnode S hS]
    refine (Finset.prod_subset (fun p hp => ?_) fun p hp hn => ?_).symm.trans
      (Finset.prod_congr rfl fun p hp => hval p (Finset.mem_filter.1 hp).1
        (Finset.mem_filter.1 hp).2.2)
    · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2.1⟩
    · obtain ⟨hp, hc⟩ := Finset.mem_filter.1 hp
      refine if_neg fun ⟨hpr, ℓ, hj⟩ => hn (Finset.mem_filter.2 ⟨hp, hc, ?_⟩)
      rcases hR.finite_class ℓ p (hSt p hp) hj (hclass p hp) with h | h
      · exact h
      · exact absurd hpr ((R.isPrimary_twin hR (hSt p hp) hj).1 (Or.inl h))
  let s : CellFlag x × ℕ → H := fun p => if R.IsPrimary p then P p else P (N.twin p)
  refine ⟨s, fun ℓ p hp hj => ?_, fun ℓ φ j hc hj => ?_, fun ℓ φ j hc hj => ?_,
    fun ℓ φ j hc hj => ?_⟩
  · have h := R.isPrimary_twin hR hp hj
    by_cases hpr : R.IsPrimary p
    · simp only [s, if_pos hpr, if_neg fun h' => h.1 h' hpr, N.twin_twin hp]
    · simp only [s, if_neg hpr, if_pos (h.2 hpr)]
  · have hst : N.traceSetoid (φ, j) (φ.endFlip, j) := .rel _ _ (Or.inl ⟨hc, rfl⟩)
    by_cases hpr : R.IsPrimary (φ, j)
    · simp only [s, if_pos hpr, if_pos ((R.isPrimary_congr hst).1 hpr), hP₀ φ j hc]
    simp only [s, if_neg hpr, if_neg (mt (R.isPrimary_congr hst).2 hpr)]
    exact apply_twin_endFlip hP₀ hP₁ hc
  · have hst : N.traceSetoid (φ, j) (φ.sideFlip, traceHeight φ (N.total φ) j) :=
      .rel _ _ (Or.inr (Or.inl ⟨hc, rfl⟩))
    by_cases hpr : R.IsPrimary (φ, j)
    · simp only [s, if_pos hpr, if_pos ((R.isPrimary_congr hst).1 hpr), hP₁ φ j hc]
    obtain ⟨h, e⟩ := N.twin_sideFlip hc
    simp only [s, if_neg hpr, if_neg (mt (R.isPrimary_congr hst).2 hpr), e]
    exact hP₁ _ _ h
  · have htw := N.twin_sheetFlip φ j
    have hct := N.crossesSide_twin (p := (φ, j)) (s := 1) (t := 2) hc
    have hp : N.IsTrace φ j := isTrace_of_crossesSide (a := 1) (b := 2) hc
    have ht : N.TraceStep (φ, j) (g.sheetFlip hx φ, j) := Or.inr (Or.inr ⟨hc, rfl⟩)
    have hst : N.traceSetoid (φ, j) (g.sheetFlip hx φ, j) := .rel _ _ ht
    have hv : ∀ {q q' : CellFlag x × ℕ} {m}, N.TraceStep q q' → R.IsPrimary q →
        jumpsIn (R.mem m) q → q' = (g.sheetFlip hx q.1, q.2) → v q * v q' =
          f (m, traceSide q (presentSide (R.mem m) q)) *
            f (sheetSeg (g := g) (hx := hx) (m, traceSide q (presentSide (R.mem m) q))) := by
      intro q q' m hq hpr hm e
      have hqq : N.traceSetoid q q' := .rel _ _ hq
      have hm' := (R.jumpsIn_congr hqq m).1 hm
      simp only [v, if_pos (show R.IsPrimary q ∧ ∃ ℓ, jumpsIn (R.mem ℓ) q from ⟨hpr, m, hm⟩),
        if_pos (show R.IsPrimary q' ∧ ∃ ℓ, jumpsIn (R.mem ℓ) q' from
          ⟨(R.isPrimary_congr hqq).1 hpr, m, hm'⟩),
        hlayer hq.isTrace.1 hm, hlayer hq.isTrace.2 hm', ← R.presentSide_congr hqq m]
      rw [e]
      rfl
    by_cases hpr : R.IsPrimary (φ, j)
    · simp only [s, if_pos hpr, if_pos ((R.isPrimary_congr hst).1 hpr)]
      rw [hP₂ φ j hc, hv ht hpr hj rfl]
    obtain ⟨m, hm⟩ := R.twin ℓ (φ, j) hp hj
    have hpr' : R.IsPrimary (N.twin (φ, j)) :=
      (R.isPrimary_twin (p := (φ, j)) (ℓ := ℓ) hR hp hj).2 hpr
    have ht' : N.TraceStep (N.twin (φ, j))
        (g.sheetFlip hx (N.twin (φ, j)).1, (N.twin (φ, j)).2) := Or.inr (Or.inr ⟨hct, rfl⟩)
    have hval := hv ht' hpr' hm rfl
    simp only [s, if_neg hpr, if_neg (mt (R.isPrimary_congr hst).2 hpr), htw]
    rw [hP₂ _ _ hct, hval]
    have hl : R.Link (ℓ, traceSide (φ, j) (presentSide (R.mem ℓ) (φ, j)))
        (m, traceSide (N.twin (φ, j)) (presentSide (R.mem m) (N.twin (φ, j)))) :=
      Or.inr (Or.inr ⟨(φ, j), hc, hj, hm, rfl, rfl⟩)
    rw [← hf _ _ hl, ← Link.apply_sheetSeg hf hl]

end Regluing

end NormalSurfaces.Haken.Naming
