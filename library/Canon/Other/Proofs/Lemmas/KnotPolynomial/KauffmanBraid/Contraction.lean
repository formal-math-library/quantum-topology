import Canon.Other.Proofs.Lemmas.Knot.KinkSmoothing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.SmoothedContraction
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanInvariance

/-!
# Comparing contracted diagrams

The code contracted from given runs is unique up to isomorphism. So smoothings made in either
order agree, and a kink of a contracted code is seen in the code that it comes from. A regular
invariant sees a kink as its factor times the smoothing that takes the kink out.
-/

namespace Canon

namespace UnorientedDiagram

variable {D D' D'' : UnorientedDiagram} {e : Fin D'.numCrossings → Fin D.numCrossings}
  {e' : Fin D''.numCrossings → Fin D.numCrossings} {π π' : Fin D.numCrossings → Fin 3}

/-- Only the pairings at the crossings left out matter. -/
theorem IsContraction.congr {t : Fin D'.numCrossings → Fin 4} (h : D.IsContraction D' e t π)
    (hπ : ∀ x ∉ Set.range e, π x = π' x) : D.IsContraction D' e t π' := by
  classical
  have : D.outsidePass e π = D.outsidePass e π' := funext fun x => by
    unfold outsidePass
    split_ifs with hx
    · rfl
    · simp [UnorientedDiagram.resolve, hπ x.1 hx]
  exact ⟨h.injective, this ▸ h.rel, this ▸ h.numFreeCircles⟩

/-- The end of a run from a kept slot is its partner in the contracted code. -/
theorem IsContraction.edge_eq (h : D.IsContraction D' e (fun _ => 0) π)
    {x y : Fin D'.numCrossings × Fin 4} (hne : y ≠ x)
    (hxy : generatedSetoid D.edge (D.outsidePass e π) (Prod.map e id x) (Prod.map e id y)) :
    D'.edge x = y := by
  rw [← turnedSlot_zero, ← turnedSlot_zero] at hxy
  exact ((IsContraction.isStopAt (t := fun _ => 0) (π := π) fun _ _ => rfl).existsUnique_exit
    h.turnedSlot_injective D.edge_edge D.edge_ne (D.resolve_involutive π) (D.resolve_ne π)
    x).unique ⟨D'.edge_ne x, h.rel x⟩ ⟨hne, hxy⟩

/-- The code contracted from given runs is unique up to isomorphism. -/
theorem IsContraction.isIso (h : D.IsContraction D' e (fun _ => 0) π)
    (h' : D.IsContraction D'' e' (fun _ => 0) π) (hr : Set.range e = Set.range e') :
    D'.IsIso D'' := by
  classical
  let φ : Fin D'.numCrossings ≃ Fin D''.numCrossings :=
    ((Equiv.ofInjective e h.injective).trans (Equiv.setCongr hr)).trans
      (Equiv.ofInjective e' h'.injective).symm
  have hφ : ∀ c, e' (φ c) = e c := fun c => by
    simp [φ, Equiv.apply_ofInjective_symm h'.injective]
  have key : ∀ y : Fin D'.numCrossings × Fin 4, Prod.map e' id (φ y.1, y.2) = Prod.map e id y :=
    fun y => Prod.ext (hφ y.1) rfl
  have hpass : D.outsidePass e π = D.outsidePass e' π := funext fun x => by
    have : (∃ c, e c = x.1) ↔ ∃ c, e' c = x.1 := Set.ext_iff.1 hr x.1
    unfold outsidePass
    simp only [this]
  refine ⟨?_, φ, fun _ => false, fun x => ?_⟩
  · rw [h.numFreeCircles, h'.numFreeCircles, hpass]
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
    constructor <;> intro hq y
    · have hy := key (φ.symm y.1, y.2)
      rw [φ.apply_symm_apply] at hy
      rw [turnedSlot_zero, hy, ← turnedSlot_zero]
      exact hq _
    · rw [turnedSlot_zero, ← key y, ← turnedSlot_zero]
      exact hq _
  · simp only [Bool.false_eq_true, if_false, add_zero]
    refine (h'.edge_eq (fun hh => D'.edge_ne x ?_) ?_).symm
    · have h1 := congrArg (Prod.map e' id) hh
      rw [key, key, ← turnedSlot_zero, ← turnedSlot_zero] at h1
      exact h.turnedSlot_injective h1
    · rw [key, key, ← hpass, ← turnedSlot_zero, ← turnedSlot_zero]
      exact h.rel x

/-- A crossing smoothed as the pairing says is a contraction. -/
theorem isContraction_smooth_of_eq {c : Fin D.numCrossings} {b : Bool}
    (hπ : π c = if b then 1 else 0) :
    D.IsContraction (D.smooth c b) (D.unskip c) (fun _ => 0) π :=
  (isContraction_smooth c b).congr fun x hx => by
    have hxc : x = c := by_contra fun h => hx ⟨skipEquiv c ⟨x, h⟩, by simp [unskip]⟩
    rw [hxc, hπ]

/-- Smoothing a kept crossing of a contracted code contracts further. -/
theorem IsContraction.smooth (h : D.IsContraction D' e (fun _ => 0) π)
    {c : Fin D'.numCrossings} {b : Bool} (hπ : π (e c) = if b then 1 else 0) :
    D.IsContraction (D'.smooth c b) (e ∘ D'.unskip c) (fun _ => 0) π :=
  h.trans (isContraction_smooth_of_eq hπ)

theorem range_unskip (c : Fin D.numCrossings) : Set.range (D.unskip c) = {x | x ≠ c} :=
  Set.ext fun x => ⟨fun ⟨d, hd⟩ => hd ▸ ((skipEquiv c).symm d).2,
    fun h => ⟨skipEquiv c ⟨x, h⟩, by simp [unskip]⟩⟩

theorem range_comp_unskip (he : Function.Injective e) (c : Fin D'.numCrossings) :
    Set.range (e ∘ D'.unskip c) = Set.range e \ {e c} := by
  rw [Set.range_comp, range_unskip, ← Set.image_singleton,
    ← Set.image_univ, ← Set.image_sdiff he]
  congr 1
  ext x
  simp

theorem mem_range_unskip {c x : Fin D.numCrossings} :
    x ∈ Set.range (D.unskip c) ↔ (x : ℕ) ≠ c := by
  rw [range_unskip]
  exact not_congr Fin.ext_iff

/-- Smoothings of two contracted codes agree if they leave out the same crossings. -/
theorem IsContraction.isIso_smooth (h : D.IsContraction D' e (fun _ => 0) π)
    (h' : D.IsContraction D'' e' (fun _ => 0) π) {c : Fin D'.numCrossings} {b : Bool}
    {c' : Fin D''.numCrossings} {b' : Bool} (hb : π (e c) = if b then 1 else 0)
    (hb' : π (e' c') = if b' then 1 else 0)
    (hr : Set.range e \ {e c} = Set.range e' \ {e' c'}) :
    (D'.smooth c b).IsIso (D''.smooth c' b') :=
  (h.smooth hb).isIso (h'.smooth hb')
    (((range_comp_unskip h.injective c).trans hr).trans (range_comp_unskip h'.injective c').symm)

/-- A run from a kept slot back to the next slot of its crossing is a kink. -/
theorem IsContraction.isKink (h : D.IsContraction D' e (fun _ => 0) π)
    {c : Fin D'.numCrossings} {s : Fin 4}
    (hs : generatedSetoid D.edge (D.outsidePass e π) (e c, s) (e c, s + 1)) :
    D'.IsKink c s :=
  h.edge_eq (by simp) hs

theorem IsIso.of_addCircle (h : D.addCircle.IsIso D'.addCircle) : D.IsIso D' := by
  obtain ⟨hfree, er⟩ := h
  exact ⟨Nat.succ_injective hfree, er⟩

/-- Erasing a kink gives the smoothing that takes it out. -/
theorem IsKink.exists_isErasure {c : Fin D.numCrossings} {s : Fin 4} (hk : D.IsKink c s)
    (hD : D.IsPlanar) :
    ∃ E g, D.IsErasure {c} E g ∧ E.IsPlanar ∧
      (D.smooth c (decide ((s : ℕ) % 2 = 0))).IsIso E ∧
      (D.smooth c (!decide ((s : ℕ) % 2 = 0))).IsIso E.addCircle := by
  obtain ⟨E, g, hg⟩ := UnorientedDiagram.exists_isErasure D {c}
  have h₁ := hk.smooth_isIso hg (decide ((s : ℕ) % 2 = 0))
  have h₂ := hk.smooth_isIso hg (!decide ((s : ℕ) % 2 = 0))
  rw [if_pos rfl] at h₁
  rw [if_neg (Bool.not_ne_self _)] at h₂
  exact ⟨E, g, hg, h₁.isPlanar_iff.1 (hD.smooth c _), h₁, h₂⟩

end UnorientedDiagram

namespace IsRegularInvariant

open UnorientedDiagram

variable {R : Type*} [CommRing R] {a : Rˣ} {Φ : UnorientedDiagram → R} {D : UnorientedDiagram}

/-- A kink is worth its factor times the smoothing that takes it out. -/
theorem eq_mul_smooth_of_isKink (hΦ : IsRegularInvariant a Φ) (hD : D.IsPlanar)
    {c : Fin D.numCrossings} {s : Fin 4} (hk : D.IsKink c s) :
    Φ D = (if Even (s : ℕ) then (a : R) else (↑a⁻¹ : R)) *
      Φ (D.smooth c (decide ((s : ℕ) % 2 = 0))) := by
  obtain ⟨E, g, hg, hE, h, -⟩ := hk.exists_isErasure hD
  rw [hΦ.curl D E c s g hD hE hk hg, hΦ.eq_of_isIso h]

end IsRegularInvariant

end Canon
