/-
Values of the gaps of a sheet above a level.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.SheetValues

/-!
# Values above a level

In a stack of sheets let values on edges change at glued regions by the falls to a level, and let
values in the lakes follow them. The corners then have values whose changes at glued regions are
the falls, an edge with ends takes its values from them, and a bridge takes them from the corner on
the near side of its bottom: this gives values to all gaps above the level.

## Main results

* `PatternedComplex.Pattern.IsSheetHeight.exists_edgeValue`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles

variable {C : PatternedComplex} {Q : C.Pattern} {g : Place Q.count → ℤ}

/-- The edge of the dart is a bridge: all regions round it are glued. -/
private abbrev OnBridge (d : Fin C.size) : Prop :=
  ∀ e, circleSetoid C.flip C.glue d e → C.kind e = .glued

private theorem onBridge_flip {d : Fin C.size} : OnBridge (C.flip d) ↔ OnBridge d :=
  forall_congr' fun _ => imp_congr_left ⟨Setoid.trans' _ (circleSetoid_left _ _ d),
    Setoid.trans' _ (Setoid.symm' _ (circleSetoid_left _ _ d))⟩

private theorem onBridge_glue {d : Fin C.size} : OnBridge (C.glue d) ↔ OnBridge d :=
  forall_congr' fun _ => imp_congr_left ⟨Setoid.trans' _ (circleSetoid_right _ _ d),
    Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right _ _ d))⟩

private theorem not_onBridge {d : Fin C.size} (hd : C.kind d ≠ .glued) : ¬ OnBridge d :=
  fun hb => hd (hb _ (Setoid.refl' _ _))

private theorem flipGap_first (d : Fin C.size) :
    Q.flipGap ⟨d, 0⟩ = ⟨C.flip d, Fin.last _⟩ :=
  Place.ext_val rfl (by simp [flipGap, reverseGap, Q.count_flip])

private theorem flipGap_last (d : Fin C.size) :
    Q.flipGap ⟨d, Fin.last _⟩ = ⟨C.flip d, 0⟩ :=
  Place.ext_val rfl (by simp [flipGap, reverseGap])

private theorem glueGap_first (d : Fin C.size) :
    Q.glueGap ⟨d, 0⟩ = ⟨C.glue d, Fin.last _⟩ :=
  Place.ext_val rfl (by simp [glueGap, reverseGap, Q.count_glue])

private theorem glueGap_last (d : Fin C.size) :
    Q.glueGap ⟨d, Fin.last _⟩ = ⟨C.glue d, 0⟩ :=
  Place.ext_val rfl (by simp [glueGap, reverseGap])

private theorem mateGap_first (d : Fin C.size) :
    Q.mateGap ⟨d, 0⟩ = ⟨C.boundaryMate d, Fin.last _⟩ :=
  Place.ext_val rfl (by simp [val_mateGap, Q.count_boundaryMate])

/-- The gap lies before the bottom of its edge. -/
private abbrev BeforeBottom (g : Place Q.count → ℤ) (x : Place Q.count) : Prop :=
  ∃ t : Fin (Q.count x.1 + 1), g ⟨x.1, t⟩ = 0 ∧ x.2.1 < t.1

/-- On a valley a gap is before the bottom just when its place is. -/
private theorem beforeBottom_iff {x : Place Q.count} {i : ℕ} (hi : i ≤ Q.count x.1)
    (hv : ∀ t : Fin (Q.count x.1 + 1), g ⟨x.1, t⟩ = |(t : ℤ) - i|) :
    BeforeBottom g x ↔ x.2.1 < i := by
  refine ⟨?_, fun hlt => ⟨⟨i, by omega⟩, by rw [hv]; simp, hlt⟩⟩
  rintro ⟨t, ht, hlt⟩
  rw [hv, abs_eq_zero] at ht
  omega

/-- The corners have values: those of the edges into the boundary there, changing at glued
regions by the changes along those edges. -/
private theorem exists_cornerPotential (hcap : C.IsVertexCapped) (hopen : C.HasOpenSideEdges)
    {c ψ κ : Place Q.count → ZMod 2} (hκc : ∀ d, κ ⟨C.next d, 0⟩ = κ ⟨d, Fin.last _⟩)
    (hcf : ∀ x, c (Q.flipGap x) = c x)
    (hcg : ∀ x : Place Q.count, C.kind x.1 = .glued → ¬ OnBridge x.1 →
      c x + c (Q.glueGap x) = κ x)
    (hψc : ∀ d, C.kind d ≠ .glued → ψ ⟨C.next d, 0⟩ = ψ ⟨d, Fin.last _⟩)
    (hψm : ∀ x : Place Q.count, C.kind x.1 ≠ .glued →
      ψ x + ψ (Q.mateGap x) = c x + c (Q.mateGap x)) :
    ∃ Ψ₀ : Fin C.size → ZMod 2,
      (∀ d x, C.rot.SameCycle d x → C.kind x ≠ .glued → Ψ₀ d = ψ ⟨x, 0⟩) ∧
      (∀ d, Ψ₀ (C.rot d) = Ψ₀ d) ∧
      ∀ d, C.kind d = .glued → Ψ₀ (C.next (C.glue d)) + Ψ₀ d = κ ⟨d, 0⟩ := by
  choose a ha using hcap.exists_ne_glued
  have hstep : ∀ x, C.kind x ≠ .glued → C.kind (C.rot x) ≠ .glued →
      ψ ⟨C.rot x, 0⟩ = ψ ⟨x, 0⟩ := fun x hx hr => by
    have hf : C.kind (C.flip x) ≠ .glued := by rwa [← kind_rot]
    have e := hψm ⟨x, 0⟩ hx
    rw [show Q.mateGap ⟨x, 0⟩ = Q.flipGap ⟨x, 0⟩ from
      Place.ext_val (boundaryMate_eq_flip hx hf) rfl, hcf, CharTwo.add_self_eq_zero, flipGap_first,
      ← hψc _ hf, next_flip] at e
    exact (CharTwo.add_eq_zero.1 e).symm
  have hΨ : ∀ {d x}, C.rot.SameCycle d x → C.kind x ≠ .glued → ψ ⟨a d, 0⟩ = ψ ⟨x, 0⟩ :=
    fun {d x} hdx hx => by
      rcases sameCycle_rot_iff.1 ((ha d).1.symm.trans hdx) with rfl | rfl | rfl
      · rfl
      · exact (hstep (a d) (ha d).2 hx).symm
      · have := hstep (C.rot (C.rot (a d))) hx (by rw [C.rot_rot_rot]; exact (ha d).2)
        rwa [C.rot_rot_rot] at this
  refine ⟨fun d => ψ ⟨a d, 0⟩, fun _ _ => hΨ, fun d => (hΨ (d := C.rot d)
    (Perm.SameCycle.trans (Perm.SameCycle.symm ⟨1, by simp⟩) (ha d).1) (ha d).2), fun d hd => ?_⟩
  show ψ ⟨a _, 0⟩ + ψ ⟨a d, 0⟩ = _
  obtain ⟨e, rfl⟩ := C.next.surjective d
  have he : C.kind e = .glued := by rwa [next_apply, C.kind_next] at hd
  have key : ∀ u, C.kind u = .glued → C.IsOpenSideEdge u →
      C.boundaryMate (C.flip u) = C.flip (C.glue u) := fun u hu ho => by
    refine ((eq_or_eq_boundaryMate ho.1 ho.2 ?_).resolve_left fun hh => ?_).symm
    · exact Setoid.trans' _ (circleSetoid_left C.flip C.glue _) (by
        rw [C.flip_flip]
        exact Setoid.trans' _ (circleSetoid_right C.flip C.glue _)
          (circleSetoid_left C.flip C.glue _))
    · exact (C.glue_ne_iff u).2 hu (C.flip.injective hh)
  rw [show C.next (C.glue (C.next e)) = C.glue e from C.next_glue_next e he]
  rcases hopen e he with ho | ho
  · -- the open edge ends at the vertex
    have hb : ¬ OnBridge e := fun hb => not_onBridge ho.1 (onBridge_flip.2 hb)
    have h₁ := hψm ⟨C.flip e, 0⟩ ho.1
    have h₂ := hcg ⟨e, Fin.last _⟩ he hb
    rw [mateGap_first, key e he ho, ← hψc _ ho.2, next_flip, ← hcf ⟨C.flip e, 0⟩, flipGap_first,
      C.flip_flip, ← hcf ⟨C.flip (C.glue e), Fin.last _⟩, flipGap_last, C.flip_flip] at h₁
    rw [glueGap_last] at h₂
    rw [hΨ (d := C.glue e) ⟨1, by simp⟩ (show C.kind (C.rot (C.glue e)) ≠ _ by
        rw [kind_rot]; exact ho.2),
      hΨ (d := C.next e) (Perm.SameCycle.symm ⟨1, by simp⟩) ho.1, hκc]
    linear_combination h₁ + h₂
  · -- the open edge starts at the vertex
    have hd' : C.kind (C.next e) = .glued := hd
    have hb : ¬ OnBridge (C.next e) := fun hb => not_onBridge ho.1 (onBridge_flip.2 hb)
    have h₁ := hψm ⟨C.flip (C.glue (C.next e)), 0⟩ ho.2
    have hm : C.boundaryMate (C.flip (C.glue (C.next e))) = C.flip (C.next e) := by
      rw [← key _ hd' ho, boundaryMate_boundaryMate]
    have h₂ := hcg ⟨C.next e, 0⟩ hd' hb
    rw [glueGap_first] at h₂
    rw [mateGap_first, hm, ← hψc _ ho.1, next_flip, ← hcf ⟨C.flip (C.glue (C.next e)), 0⟩,
      flipGap_first, C.flip_flip, ← hcf ⟨C.flip (C.next e), Fin.last _⟩, flipGap_last,
      C.flip_flip] at h₁
    rw [hΨ (d := C.glue e) (x := C.flip (C.glue (C.next e)))
        (Perm.SameCycle.symm ⟨1, by
          rw [zpow_one, ← next_apply]
          exact C.next_glue_next e he⟩) ho.2,
      hΨ (d := C.next e) (x := C.rot (C.next e)) ⟨1, by simp⟩
        (by rw [kind_rot]; exact ho.1)]
    linear_combination h₁ + h₂

open scoped Classical in
/-- Along an edge with ends there is one value, given at each of the two ends. -/
private theorem exists_endValue {c ψ : Place Q.count → ZMod 2}
    (hψm : ∀ x : Place Q.count, C.kind x.1 ≠ .glued →
      ψ x + ψ (Q.mateGap x) = c x + c (Q.mateGap x)) :
    ∃ Δ : Place Q.count → ZMod 2,
      (∀ x y, circleSetoid Q.flipGapPerm Q.gluedGap x y → C.kind y.1 ≠ .glued →
        Δ x = c y + ψ y) ∧
      ∀ x y, circleSetoid Q.flipGapPerm Q.gluedGap x y → ¬ OnBridge x.1 → Δ y = Δ x := by
  let HasEnd : Place Q.count → Prop := fun x =>
    ∃ y, circleSetoid Q.flipGapPerm Q.gluedGap x y ∧ C.kind y.1 ≠ .glued
  let Δ : Place Q.count → ZMod 2 := fun x =>
    if hy : HasEnd x then c hy.choose + ψ hy.choose else 0
  have hΔ : ∀ {x y}, circleSetoid Q.flipGapPerm Q.gluedGap x y → C.kind y.1 ≠ .glued →
      Δ x = c y + ψ y := fun {x y} hxy hy => by
    have he : HasEnd x := ⟨y, hxy, hy⟩
    simp only [Δ, dif_pos he]
    rcases (Q.gapSetoid_iff_mateGap hy he.choose_spec.2).1 (Q.gapSetoid_of_circleSetoid
      (Setoid.trans' _ (Setoid.symm' _ hxy) he.choose_spec.1)) with e | e
    · rw [e]
    · rw [e]
      linear_combination hψm y hy +
        CharTwo.add_self_eq_zero (c (Q.mateGap y)) - CharTwo.add_self_eq_zero (ψ y)
  refine ⟨Δ, fun _ _ => hΔ, fun x y hxy hx => ?_⟩
  simp only [OnBridge, not_forall] at hx
  obtain ⟨e, he, hk⟩ := hx
  obtain ⟨z, hz, hzk⟩ := exists_gapEnd ⟨e, he, hk⟩
  rw [hΔ (Setoid.trans' _ (Setoid.symm' _ hxy) hz) hzk, hΔ hz hzk]

namespace IsSheetHeight

variable (h : Q.IsSheetHeight g)
include h

/-- Seen from the other end, a gap of a bridge above the level is on the other side of the
bottom. -/
private theorem beforeBottom_reverseGap_iff (σ : Perm (Fin C.size))
    (hσ : ∀ d, Q.count (σ d) = Q.count d) {x : Place Q.count}
    (hg : ∀ t, g (Q.reverseGap σ hσ ⟨x.1, t⟩) = g ⟨x.1, t⟩) (hb : OnBridge x.1)
    (hx : 0 < g x) : BeforeBottom g (Q.reverseGap σ hσ x) ↔ ¬ BeforeBottom g x := by
  obtain ⟨d, t⟩ := x
  obtain ⟨i, hi, hv⟩ := h.bridge d hb
  rw [beforeBottom_iff (x := ⟨d, t⟩) hi hv]
  have hne : t.1 ≠ i := fun e => by simp [hv, e] at hx
  simp only [BeforeBottom, reverseGap, not_lt]
  refine ⟨fun ⟨u, hu, hlt⟩ => ?_, fun hle => ⟨⟨Q.count d - i, by rw [hσ]; omega⟩, ?_, ?_⟩⟩
  · have := u.2
    have := hσ d
    rw [show (⟨σ d, u⟩ : Place Q.count) =
        Q.reverseGap σ hσ ⟨d, ⟨Q.count d - u.1, by omega⟩⟩ from
      Place.ext_val rfl (by simp only [reverseGap]; omega), hg, hv,
      abs_eq_zero] at hu
    simp only at hu hlt ⊢
    omega
  · exact (hg ⟨i, show i < Q.count d + 1 by omega⟩).trans (by simp [hv])
  · simp only
    omega

open scoped Classical in
/-- Before the bottom of a bridge the falls to the level are that at its corner. -/
private theorem fallValue_eq_first {j : ℤ} {Γ : Point Q.count → ZMod 2} {x : Place Q.count}
    (hb : OnBridge x.1) (hx : j < g x) (ht : BeforeBottom g x) :
    fallValue g j Γ x = fallValue g j Γ ⟨x.1, 0⟩ := by
  obtain ⟨d, ⟨u, hu⟩⟩ := x
  obtain ⟨i, hi, hv⟩ := h.bridge d hb
  rw [beforeBottom_iff hi hv] at ht
  rw [hv] at hx
  simp only at hx ht
  rw [abs_of_nonpos (by omega)] at hx
  induction u with
  | zero => rfl
  | succ u ih =>
    have hhigh : ∀ v : Fin (Q.count d + 1), v.1 ≤ u + 1 → j < g ⟨d, v⟩ := fun v hv' => by
      rw [hv, abs_of_nonpos (by omega)]
      omega
    have e : succPlace Q.count ⟨d, ⟨u, by omega⟩⟩ = ⟨d, ⟨u + 1, hu⟩⟩ :=
      dif_pos (by simp only; omega)
    refine Eq.trans ?_ (ih (by omega) hb (by omega) (by omega))
    rw [← e]
    exact fallValue_succPlace (hhigh _ (by simp only; omega))
      (e ▸ hhigh _ (by simp only; omega))

open scoped Classical in
/-- Values of the corners and of the edges with ends give values to the gaps, seen alike from both
sides and changed at glued regions by the falls, above the level or off the bridges. -/
private theorem exists_edgeExtension {j : ℤ} (hj : 0 ≤ j) {Γ : Point Q.count → ZMod 2}
    (hΓ : ∀ p, Γ (Q.arc p) = Γ p) (hΓg : ∀ p, Γ (Q.gluePoint p) = Γ p)
    {c ψ : Place Q.count → ZMod 2} (hcf : ∀ x, c (Q.flipGap x) = c x)
    (hcg : ∀ x : Place Q.count, C.kind x.1 = .glued → ¬ OnBridge x.1 →
      c x + c (Q.glueGap x) = fallValue g j Γ x)
    (hψm : ∀ x : Place Q.count, C.kind x.1 ≠ .glued →
      ψ x + ψ (Q.mateGap x) = c x + c (Q.mateGap x))
    {Ψ₀ : Fin C.size → ZMod 2} (hrot : ∀ d, Ψ₀ (C.rot d) = Ψ₀ d)
    (hjump : ∀ d, C.kind d = .glued → Ψ₀ (C.next (C.glue d)) + Ψ₀ d = fallValue g j Γ ⟨d, 0⟩) :
    ∃ Ψ : Place Q.count → ZMod 2,
      (∀ x : Place Q.count, C.kind x.1 ≠ .glued → Ψ x = ψ x) ∧
      (∀ x : Place Q.count, ¬ OnBridge x.1 ∨ j < g x → Ψ (Q.flipGap x) = Ψ x) ∧
      (∀ x : Place Q.count, C.kind x.1 = .glued → ¬ OnBridge x.1 ∨ j < g x →
        Ψ x + Ψ (Q.glueGap x) = fallValue g j Γ x) ∧
      (∀ d, OnBridge d → j < g ⟨d, 0⟩ → Ψ ⟨d, 0⟩ = Ψ₀ d) ∧
      ∀ p : Point Q.count, OnBridge p.1 → j < g p.before → j < g p.place →
        Ψ p.place = Ψ p.before := by
  set κ := fallValue g j Γ
  obtain ⟨Δ, hΔ, hΔcls⟩ := exists_endValue hψm
  let Ψ : Place Q.count → ZMod 2 := fun x =>
    if OnBridge x.1 then (if BeforeBottom g x then Ψ₀ x.1 else Ψ₀ (C.flip x.1)) else c x + Δ x
  refine ⟨Ψ, fun x hx => ?_, fun x hx => ?_, fun x hk hx => ?_, fun d hb hd => ?_,
    fun p hb hp hp' => ?_⟩
  · simp only [Ψ, if_neg (not_onBridge hx), hΔ x x (Setoid.refl' _ x) hx]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · by_cases hb : OnBridge x.1
    · have hx' := hx.resolve_left (not_not.2 hb)
      have hiff : BeforeBottom g (Q.flipGap x) ↔ ¬ BeforeBottom g x :=
        h.beforeBottom_reverseGap_iff C.flip Q.count_flip (fun t => h.flip ⟨x.1, t⟩) hb (by omega)
      simp only [Ψ, fst_flipGap, onBridge_flip, if_pos hb, hiff, C.flip_flip]
      split_ifs <;> rfl
    · simp only [Ψ, fst_flipGap, onBridge_flip, hb, if_false, hcf]
      exact congrArg (c x + ·) (hΔcls x _ (circleSetoid_left Q.flipGapPerm Q.gluedGap x) hb)
  · by_cases hb : OnBridge x.1
    · have hx' := hx.resolve_left (not_not.2 hb)
      have hiff : BeforeBottom g (Q.glueGap x) ↔ ¬ BeforeBottom g x :=
        h.beforeBottom_reverseGap_iff C.glue Q.count_glue (fun t => h.glue ⟨x.1, t⟩ hk) hb
          (by omega)
      have hxg : g (Q.glueGap x) = g x := h.glue x hk
      simp only [Ψ, fst_glueGap, onBridge_glue, if_pos hb, hiff]
      by_cases ht : BeforeBottom g x
      · rw [if_pos ht, if_neg (not_not.2 ht)]
        rw [show κ x = κ ⟨x.1, 0⟩ from h.fallValue_eq_first hb hx' ht, ← hjump x.1 hk, next_apply,
          hrot, add_comm]
      · rw [if_neg ht, if_pos ht]
        have hk' : C.kind (C.glue x.1) = .glued := (C.kind_glue _).trans hk
        rw [show κ x = κ (Q.glueGap x) from (h.fallValue_glueGap hΓ hΓg hk).symm,
          show κ (Q.glueGap x) = κ ⟨C.glue x.1, 0⟩ from
            h.fallValue_eq_first (onBridge_glue.2 hb) (hxg.symm ▸ hx') (hiff.2 ht),
          ← hjump _ hk', C.glue_glue, next_apply, hrot]
    · simp only [Ψ, fst_glueGap, onBridge_glue, hb, if_false]
      have hr : circleSetoid Q.flipGapPerm Q.gluedGap x (Q.glueGap x) := by
        rw [← Q.gluedGap_of_glued hk]
        exact circleSetoid_right _ _ x
      rw [hΔcls x _ hr hb]
      linear_combination hcg x hk hb + CharTwo.add_self_eq_zero (Δ x)
  · obtain ⟨i, hi, hv⟩ := h.bridge d hb
    have ht : BeforeBottom g (⟨d, 0⟩ : Place Q.count) := (beforeBottom_iff hi hv).2 <| by
      simp only [Fin.val_zero]
      rw [hv, Fin.val_zero] at hd
      rcases Nat.eq_zero_or_pos i with rfl | h'
      · simp at hd; omega
      · exact h'
    simp only [Ψ, if_pos hb, if_pos ht]
  · obtain ⟨i, hi, hv⟩ := h.bridge p.1 hb
    have hiff : BeforeBottom g p.place ↔ BeforeBottom g p.before := by
      rw [beforeBottom_iff (x := p.place) hi hv, beforeBottom_iff (x := p.before) hi hv]
      simp only [Point.place, Point.before, hv, Fin.val_succ, Fin.val_castSucc] at hp hp' ⊢
      rcases abs_cases ((p.2.1 : ℤ) - i) with e | e <;>
        rcases abs_cases ((p.2.1 : ℤ) + 1 - i) with e' | e' <;> push_cast at hp' <;> omega
    simp only [Ψ, Point.place, Point.before] at hiff ⊢
    simp only [if_pos hb, hiff]

omit h in
/-- Off the bridges the values at the ends of an edge are those of the corners. -/
private theorem eq_cornerPotential {κ ψ Ψ : Place Q.count → ZMod 2} {Ψ₀ : Fin C.size → ZMod 2}
    (hκc : ∀ d, κ ⟨C.next d, 0⟩ = κ ⟨d, Fin.last _⟩)
    (hψc : ∀ d, C.kind d ≠ .glued → ψ ⟨C.next d, 0⟩ = ψ ⟨d, Fin.last _⟩)
    (hΨ₀ : ∀ d x, C.rot.SameCycle d x → C.kind x ≠ .glued → Ψ₀ d = ψ ⟨x, 0⟩)
    (hrot : ∀ d, Ψ₀ (C.rot d) = Ψ₀ d)
    (hjump : ∀ d, C.kind d = .glued → Ψ₀ (C.next (C.glue d)) + Ψ₀ d = κ ⟨d, 0⟩)
    (hend : ∀ x : Place Q.count, C.kind x.1 ≠ .glued → Ψ x = ψ x)
    (hf : ∀ x : Place Q.count, ¬ OnBridge x.1 → Ψ (Q.flipGap x) = Ψ x)
    (hg : ∀ x : Place Q.count, C.kind x.1 = .glued → ¬ OnBridge x.1 →
      Ψ x + Ψ (Q.glueGap x) = κ x) {d : Fin C.size} (hd : ¬ OnBridge d) :
    Ψ ⟨d, 0⟩ = Ψ₀ d ∧ Ψ ⟨d, Fin.last _⟩ = Ψ₀ (C.next d) := by
  simp only [OnBridge, not_forall] at hd
  obtain ⟨e, hde, he⟩ := hd
  let R : Fin C.size → Prop := fun d => ¬ OnBridge d →
    Ψ ⟨d, 0⟩ = Ψ₀ d ∧ Ψ ⟨d, Fin.last _⟩ = Ψ₀ (C.next d)
  have hfl1 : ∀ d, R d → R (C.flip d) := fun d hR hb' => by
    have hb : ¬ OnBridge d := fun hb => hb' (onBridge_flip.2 hb)
    obtain ⟨p₁, p₂⟩ := hR hb
    have e₁ := hf ⟨d, 0⟩ hb
    have e₂ := hf ⟨d, Fin.last _⟩ hb
    rw [flipGap_first] at e₁
    rw [flipGap_last] at e₂
    refine ⟨?_, ?_⟩
    · rw [e₂, p₂, next_apply, hrot]
    · rw [e₁, p₁, next_flip, hrot]
  have hgl1 : ∀ d, R d → R (C.glue d) := fun d hR hb' => by
    have hb : ¬ OnBridge d := fun hb => hb' (onBridge_glue.2 hb)
    by_cases hk : C.kind d = .glued
    · obtain ⟨p₁, p₂⟩ := hR hb
      have e₁ := hg ⟨d, 0⟩ hk hb
      have e₂ := hg ⟨d, Fin.last _⟩ hk hb
      rw [glueGap_first, p₁] at e₁
      rw [glueGap_last, p₂] at e₂
      have j₁ := hjump d hk
      have j₂ := hjump (C.next d) ((C.kind_next d).trans hk)
      rw [show C.next (C.glue (C.next d)) = C.glue d from C.next_glue_next d hk, hκc] at j₂
      refine ⟨?_, ?_⟩
      · linear_combination e₂ - j₂
      · linear_combination e₁ - j₁
    · rw [C.glue_eq_self hk]
      exact hR hb
  have hR : R d := by
    have := circleSetoid_le (r := Setoid.ker R) (α := C.flip) (τ := C.glue)
      (fun d => propext ⟨hfl1 d, fun h => C.flip_flip d ▸ hfl1 _ h⟩)
      (fun d => propext ⟨hgl1 d, fun h => C.glue_glue d ▸ hgl1 _ h⟩) hde
    refine this.symm ▸ fun _ => ⟨?_, ?_⟩
    · rw [hend ⟨e, 0⟩ he, hΨ₀ e e (.refl _ _) he]
    · rw [hend ⟨e, Fin.last _⟩ he, hΨ₀ _ _ (.refl _ _) ((kind_next_ne_iff e).2 he), hψc e he]
  exact hR fun hb => he (hb e hde)

open scoped Classical in
/-- Off the bridges the values do not change at a point off the level. -/
private theorem edgeValue_place_eq {j : ℤ} {Γ : Point Q.count → ZMod 2}
    (hΓ : ∀ p, Γ (Q.arc p) = Γ p) (hΓg : ∀ p, Γ (Q.gluePoint p) = Γ p)
    {ψ Ψ : Place Q.count → ZMod 2}
    (hψp : ∀ p : Point Q.count, C.kind p.1 ≠ .glued →
      ψ p.place = ψ p.before + if sheetLevel g p = j then Γ p else 0)
    (hend : ∀ x : Place Q.count, C.kind x.1 ≠ .glued → Ψ x = ψ x)
    (hf : ∀ x : Place Q.count, ¬ OnBridge x.1 → Ψ (Q.flipGap x) = Ψ x)
    (hg : ∀ x : Place Q.count, C.kind x.1 = .glued → ¬ OnBridge x.1 →
      Ψ x + Ψ (Q.glueGap x) = fallValue g j Γ x)
    {p : Point Q.count} (hb : ¬ OnBridge p.1) (hlev : sheetLevel g p ≠ j) :
    Ψ p.place = Ψ p.before := by
  let U : Point Q.count → ZMod 2 := fun q =>
    if ¬ OnBridge q.1 ∧ sheetLevel g q ≠ j then Ψ q.before + Ψ q.place else 0
  have hU : ∀ q q', circleSetoid Q.flipPoint Q.gluePoint q q' → U q = U q' := fun q q' hq => by
    refine circleSetoid_le (r := Setoid.ker U) (fun z => ?_) (fun z => ?_) hq
    · show U z = U (Q.flipPoint z)
      simp only [U, fst_flipPoint, onBridge_flip, (h.sheetLevel_eq z).2.1]
      split_ifs with hz
      · have e₁ := hf z.before hz.1
        have e₂ := hf (Q.flipPoint z).before (show ¬ OnBridge (Q.flipPoint z).1 by
          rw [fst_flipPoint, onBridge_flip]; exact hz.1)
        rw [Q.flipGap_before] at e₁ e₂
        rw [Q.flipPoint_flipPoint] at e₂
        rw [e₁, ← e₂, add_comm]
      · rfl
    · show U z = U (Q.gluePoint z)
      by_cases hk : C.kind z.1 = .glued
      · simp only [U, fst_gluePoint, onBridge_glue, (h.sheetLevel_eq z).2.2]
        split_ifs with hz
        · have hk' : C.kind (Q.gluePoint z).1 = .glued := by
            rw [fst_gluePoint, C.kind_glue, hk]
          have e₁ := hg z.before hk hz.1
          have e₂ := hg (Q.gluePoint z).before hk' (show ¬ OnBridge (Q.gluePoint z).1 by
            rw [fst_gluePoint, onBridge_glue]; exact hz.1)
          have e₃ := h.fallValue_glueGap (j := j) hΓ hΓg (x := (Q.gluePoint z).before) hk'
          rw [Q.glueGap_before hk] at e₁
          rw [Q.glueGap_before hk', Q.gluePoint_gluePoint] at e₂ e₃
          have e₄ : fallValue g j Γ z.before + fallValue g j Γ z.place = _ :=
            h.fallValue_add (j := j) hΓ hk
          rw [if_neg hz.2, e₃] at e₄
          linear_combination e₁ - e₂ + e₄ +
            CharTwo.add_self_eq_zero (Ψ z.place - (Ψ (Q.gluePoint z).place)) -
            CharTwo.add_self_eq_zero (fallValue g j Γ (Q.gluePoint z).before)
        · rfl
      · rw [Q.gluePoint_eq_self hk]
  have hb' := hb
  simp only [OnBridge, not_forall] at hb'
  obtain ⟨e', he', hek⟩ := hb'
  obtain ⟨q, rfl, hpq⟩ := Q.exists_point_of_edge he' p rfl
  have hqlev : sheetLevel g q ≠ j := fun e'' => hlev <| by
    rw [← e'']
    exact (circleSetoid_le (r := Setoid.ker (sheetLevel g))
      (fun z => (h.sheetLevel_eq z).2.1.symm) (fun z => (h.sheetLevel_eq z).2.2.symm) hpq)
  have hUp := hU p q hpq
  simp only [U] at hUp
  rw [if_pos ⟨hb, hlev⟩, if_pos ⟨not_onBridge hek, hqlev⟩, hend q.before hek, hend q.place hek,
    hψp q hek, if_neg hqlev, add_zero, CharTwo.add_self_eq_zero] at hUp
  exact (CharTwo.add_eq_zero.1 hUp).symm

open scoped Classical in
/-- **Values above a level.** Values along the edges and in the lakes give values to all gaps above
the level: seen alike from both sides, changed by the falls at glued regions and constant along
rims. -/
theorem exists_edgeValue (hcap : C.IsVertexCapped) (hopen : C.HasOpenSideEdges)
    {j : ℤ} (hj : 0 ≤ j) {Γ : Point Q.count → ZMod 2}
    (hΓ : ∀ p, Γ (Q.arc p) = Γ p) (hΓg : ∀ p, Γ (Q.gluePoint p) = Γ p)
    {c ψ : Place Q.count → ZMod 2} (hcf : ∀ x, c (Q.flipGap x) = c x)
    (hcg : ∀ x : Place Q.count, C.kind x.1 = .glued → c x + c (Q.glueGap x) =
      if ∀ e, circleSetoid C.flip C.glue x.1 e → C.kind e = .glued then 0 else fallValue g j Γ x)
    (hψc : ∀ d, C.kind d ≠ .glued → ψ ⟨C.next d, 0⟩ = ψ ⟨d, Fin.last _⟩)
    (hψp : ∀ p : Point Q.count, C.kind p.1 ≠ .glued →
      ψ p.place = ψ p.before + if sheetLevel g p = j then Γ p else 0)
    (hψm : ∀ x : Place Q.count, C.kind x.1 ≠ .glued →
      ψ x + ψ (Q.mateGap x) = c x + c (Q.mateGap x)) :
    ∃ Ψ : Place Q.count → ZMod 2,
      (∀ x : Place Q.count, C.kind x.1 ≠ .glued → Ψ x = ψ x) ∧
      (∀ x : Place Q.count, j < g x → Ψ (Q.flipGap x) = Ψ x) ∧
      (∀ x : Place Q.count, C.kind x.1 = .glued → j < g x →
        Ψ x + Ψ (Q.glueGap x) = fallValue g j Γ x) ∧
      ∀ x, j < g x → j < g (succPlace Q.count x) → Ψ (succPlace Q.count x) = Ψ x := by
  have hcg' : ∀ x : Place Q.count, C.kind x.1 = .glued → ¬ OnBridge x.1 →
      c x + c (Q.glueGap x) = fallValue g j Γ x := fun x hx hb => (hcg x hx).trans (if_neg hb)
  have hκc : ∀ d, fallValue g j Γ ⟨C.next d, 0⟩ = fallValue g j Γ ⟨d, Fin.last _⟩ :=
    h.fallValue_corner
  obtain ⟨Ψ₀, hΨ₀, hrot, hjump⟩ := exists_cornerPotential hcap hopen hκc hcf hcg' hψc hψm
  obtain ⟨Ψ, hend, hf, hg, hfirst, hstep⟩ :=
    h.exists_edgeExtension hj hΓ hΓg hcf hcg' hψm hrot hjump
  have hzero : ∀ d, j < g ⟨d, 0⟩ → Ψ ⟨d, 0⟩ = Ψ₀ d := fun d hd => by
    by_cases hb : OnBridge d
    · exact hfirst d hb hd
    · exact (eq_cornerPotential hκc hψc hΨ₀ hrot hjump hend (fun x hx => hf x (.inl hx))
        (fun x hk hx => hg x hk (.inl hx)) hb).1
  refine ⟨Ψ, hend, fun x hx => hf x (.inr hx),
    fun x hk hx => hg x hk (.inr hx), fun x hx hs => ?_⟩
  rcases succPlace_eq_corner_or_place x with ⟨hxe, e⟩ | ⟨p, rfl, e⟩
  · rw [e] at hs ⊢
    rw [hzero _ hs, hxe]
    have h₁ : g (Q.flipGap x) = g x := h.flip x
    rw [hxe] at h₁ hx
    have h₂ := hf ⟨x.1, Fin.last _⟩ (.inr hx)
    rw [flipGap_last] at h₁ h₂
    rw [← h₂, hzero _ (h₁.symm ▸ hx), next_apply, hrot]
  · rw [e] at hs ⊢
    by_cases hb : OnBridge p.1
    · exact hstep p hb hx hs
    · refine h.edgeValue_place_eq hΓ hΓg hψp hend (fun x hx => hf x (.inl hx))
        (fun x hk hx => hg x hk (.inl hx)) hb ?_
      have := h.height.step p
      simp only [sheetLevel]
      omega

end IsSheetHeight

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
