/-
A disc or sphere split in two connected parts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.CutSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.CutSphere

/-!
# A disc or sphere split in two

Cut a disc or a sphere along the sides between a set of flags and the others, both connected and
the others reaching the boundary if there is one. Cutting adds at least half as many as there are
flags of the set at such sides ending on the boundary, and neither part has Euler characteristic
above one. So the set is a disc and has at most two such flags.

## Main results

* `IsBorderedSurface.eulerChar_split`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface FlagMove

variable {Φ : Type*} [Finite Φ] {r₀ r₁ r₂ s₂ : Perm Φ} {H : Set Φ}

section Cut

variable (h : IsBorderedSurface r₀ r₁ r₂) (hin : ∀ x, (r₂ x ∈ H ↔ x ∈ H) → s₂ x = r₂ x)
  (hout : ∀ x, ¬(r₂ x ∈ H ↔ x ∈ H) → s₂ x = x)

omit [Finite Φ] in
include hin hout in
/-- A circle of the cut surface lies in a circle of the surface. -/
private theorem circleSetoid_cut_le : circleSetoid r₁ s₂ ≤ circleSetoid r₁ r₂ :=
  circleSetoid_le (circleSetoid_left r₁ r₂) fun u => by
    by_cases hu : r₂ u ∈ H ↔ u ∈ H
    · rw [hin u hu]
      exact circleSetoid_right r₁ r₂ u
    · rw [hout u hu]

include h hin hout

omit [Finite Φ] in
/-- Cutting along the sides between the two parts gives a bordered surface. -/
private theorem isBorderedSurface_cut (hH₀ : ∀ x, r₀ x ∈ H ↔ x ∈ H) :
    IsBorderedSurface r₀ r₁ s₂ where
  invol₀ := h.invol₀
  invol₁ := h.invol₁
  invol₂ := fun x => by
    by_cases hx : r₂ x ∈ H ↔ x ∈ H
    · rw [hin x hx, hin _ (by rw [h.invol₂]; exact hx.symm), h.invol₂]
    · rw [hout x hx, hout x hx]
  ne₀ := h.ne₀
  ne₁ := h.ne₁
  comm := fun x => by
    have hx' : (r₂ (r₀ x) ∈ H ↔ r₀ x ∈ H) ↔ (r₂ x ∈ H ↔ x ∈ H) := by rw [← h.comm, hH₀, hH₀]
    by_cases hx : r₂ x ∈ H ↔ x ∈ H
    · rw [hin x hx, hin _ (hx'.2 hx), h.comm]
    · rw [hout x hx, hout _ (mt hx'.1 hx)]
  ne₀₂ := fun x e => by
    by_cases hx : r₂ x ∈ H ↔ x ∈ H
    · rw [hin x hx] at e
      exact h.ne₀₂ x e
    · rw [hout x hx] at e
      exact h.ne₀ x e

omit hin hout in
/-- The cut flags come in pairs over the sides between the two parts. -/
private theorem card_cutFlags :
    Nat.card {x // ¬(r₂ x ∈ H ↔ x ∈ H)} = 2 * Nat.card {x // x ∈ H ∧ r₂ x ∉ H} := by
  let M : Set Φ := {x | ¬(r₂ x ∈ H ↔ x ∈ H)}
  let MH := {x // x ∈ H ∧ r₂ x ∉ H}
  have hM₂ : ∀ x, r₂ x ∈ M ↔ x ∈ M := fun x => by
    simp only [M, Set.mem_ofPred_eq, h.invol₂, iff_comm]
  change Nat.card M = 2 * Nat.card MH
  rw [two_mul, ← Nat.card_sum]
  refine (Nat.card_eq_of_bijective (fun u => Sum.elim
    (fun x : MH => (⟨x.1, fun e => x.2.2 (e.2 x.2.1)⟩ : M))
    (fun x : MH => (⟨r₂ x.1, (hM₂ _).2 fun e => x.2.2 (e.2 x.2.1)⟩ : M)) u) ⟨?_, ?_⟩).symm
  · rintro (x | x) (y | y) e <;> replace e := congrArg Subtype.val e <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact absurd (e ▸ x.2.1) y.2.2
    · exact absurd (e.symm ▸ y.2.1) x.2.2
    · exact congrArg Sum.inr (Subtype.ext (r₂.injective e))
  · rintro ⟨x, hx⟩
    by_cases hxH : x ∈ H
    · exact ⟨.inl ⟨x, hxH, fun e => hx (iff_of_true e hxH)⟩, rfl⟩
    · exact ⟨.inr ⟨r₂ x, not_not.1 fun e => hx (iff_of_false e hxH),
        by rwa [h.invol₂]⟩, Subtype.ext (h.invol₂ x)⟩

/-- A circle without fixed flag that meets a cut side holds two flags of the set at such sides, and
these are apart from those on circles with a fixed flag. -/
private theorem two_mul_card_add_le (hH₀ : ∀ x, r₀ x ∈ H ↔ x ∈ H) (hH₁ : ∀ x, r₁ x ∈ H ↔ x ∈ H)
    (hH₂ : ∀ x, s₂ x ∈ H ↔ x ∈ H) :
    2 * Nat.card {q : MeetingClasses r₁ r₂ {x | ¬(r₂ x ∈ H ↔ x ∈ H)} //
        ∀ x, r₂ x = x → Quotient.mk (circleSetoid r₁ r₂) x ≠ q.1} +
      Nat.card {x // x ∈ H ∧ r₂ x ∉ H ∧ ∃ z, r₂ z = z ∧ circleSetoid r₁ r₂ x z} ≤
        Nat.card {x // x ∈ H ∧ r₂ x ∉ H} := by
  have hs := isBorderedSurface_cut h hin hout hH₀
  let I := {q : MeetingClasses r₁ r₂ {x | ¬(r₂ x ∈ H ↔ x ∈ H)} //
    ∀ x, r₂ x = x → Quotient.mk (circleSetoid r₁ r₂) x ≠ q.1}
  let T := {x // x ∈ H ∧ r₂ x ∉ H ∧ ∃ z, r₂ z = z ∧ circleSetoid r₁ r₂ x z}
  let MH := {x // x ∈ H ∧ r₂ x ∉ H}
  change 2 * Nat.card I + Nat.card T ≤ Nat.card MH
  have hrep : ∀ q : I, ∃ x y : MH, x ≠ y ∧
      Quotient.mk (circleSetoid r₁ r₂) x.1 = q.1.1 ∧
        Quotient.mk (circleSetoid r₁ r₂) y.1 = q.1.1 := by
    rintro ⟨⟨q, z, hz, rfl⟩, hq⟩
    obtain ⟨x, hxz⟩ : ∃ x : MH,
        Quotient.mk (circleSetoid r₁ r₂) x.1 = Quotient.mk _ z := by
      by_cases hzH : z ∈ H
      · exact ⟨⟨z, hzH, fun e => hz (iff_of_true e hzH)⟩, rfl⟩
      · exact ⟨⟨r₂ z, not_not.1 fun e => hz (iff_of_false e hzH), by rwa [h.invol₂]⟩,
          Quotient.sound (Setoid.symm' _ (circleSetoid_right r₁ r₂ z))⟩
    obtain ⟨y, ⟨hyx, hy, hxy⟩, -⟩ := existsUnique_other_fixed hs.invol₁ hs.ne₁ hs.invol₂
      (hout x.1 fun e => x.2.2 (e.2 x.2.1))
    have hyz : Quotient.mk (circleSetoid r₁ r₂) y = Quotient.mk _ z :=
      (Quotient.sound (Setoid.symm' _ (circleSetoid_cut_le hin hout hxy))).trans hxz
    have hyH : y ∈ H := (iff_of_eq ((circleSetoid_le (r := Setoid.ker fun u => u ∈ H)
      (fun u => propext (hH₁ u).symm) fun u => propext (hH₂ u).symm) hxy)).1 x.2.1
    have hyo : r₂ y ∉ H := fun e => hq y ((hin y (iff_of_true e hyH)).symm.trans hy) hyz
    exact ⟨x, ⟨y, hyH, hyo⟩, fun e => hyx (congrArg Subtype.val e).symm, hxz, hyz⟩
  choose f g hne hf hg using hrep
  have hT : Nat.card (I ⊕ I) + Nat.card T ≤ Nat.card MH := by
    rw [← Nat.card_sum]
    refine Nat.card_le_card_of_injective
      (Sum.elim (Sum.elim f g) fun x => (⟨x.1, x.2.1, x.2.2.1⟩ : MH)) ?_
    have hqT : ∀ (q : I) (x : T) (u : MH), Quotient.mk (circleSetoid r₁ r₂) u.1 = q.1.1 →
        u.1 ≠ x.1 := by
      intro q x u hu e
      obtain ⟨z, hz, hxz⟩ := x.2.2.2
      exact q.2 z hz ((Quotient.sound (Setoid.symm' _ hxz)).trans (e ▸ hu))
    have heq : ∀ {q r : I} {u : MH}, Quotient.mk (circleSetoid r₁ r₂) u.1 = q.1.1 →
        Quotient.mk (circleSetoid r₁ r₂) u.1 = r.1.1 → q = r := fun h₁ h₂ =>
      Subtype.ext (Subtype.ext (h₁.symm.trans h₂))
    rintro ((q | q) | x) ((r | r) | y) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · rw [heq (hf q) (e ▸ hf r)]
    · exact absurd e ((heq (hf q) (e ▸ hg r)) ▸ hne q)
    · exact absurd (congrArg Subtype.val e) (hqT q y _ (hf q))
    · exact absurd e.symm ((heq (hg q) (e ▸ hf r)).symm ▸ hne q)
    · rw [heq (hg q) (e ▸ hg r)]
    · exact absurd (congrArg Subtype.val e) (hqT q y _ (hg q))
    · exact absurd (congrArg Subtype.val e.symm) (hqT r x _ (hf r))
    · exact absurd (congrArg Subtype.val e.symm) (hqT r x _ (hg r))
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun u : MH => u.1) e))
  rwa [Nat.card_sum, ← two_mul] at hT

omit [Finite Φ] in
/-- If no cut side ends on the boundary, a boundary circle of the rest does not mix flags fixed in
the surface with cut flags. -/
private theorem fixed_iff_of_boundarySetoid (hH₀ : ∀ x, r₀ x ∈ H ↔ x ∈ H)
    (hH₁ : ∀ x, r₁ x ∈ H ↔ x ∈ H) (hH₂ : ∀ x, s₂ x ∈ H ↔ x ∈ H)
    (hne : ∀ x ∈ H, r₂ x ∉ H → ∀ z, r₂ z = z → ¬ circleSetoid r₁ r₂ x z) {u v : (Hᶜ : Set Φ)}
    (huv : Knottedness.boundarySetoid (r₀.subtypePerm (apply_mem_compl_iff hH₀))
      (r₁.subtypePerm (apply_mem_compl_iff hH₁)) (s₂.subtypePerm (apply_mem_compl_iff hH₂)) u v) :
    r₂ u.1 = u.1 ↔ r₂ v.1 = v.1 := by
  induction huv with
  | rel u v huv =>
    obtain ⟨hu, hv, rfl | e⟩ := huv
    · refine ⟨h.fixed_apply₀, fun e => ?_⟩
      have := h.fixed_apply₀ e
      rwa [Perm.subtypePerm_apply, h.invol₀] at this
    · rw [circleSetoid_subtypePerm] at e
      have hside : ∀ w : (Hᶜ : Set Φ), s₂ w.1 = w.1 → r₂ w.1 ≠ w.1 →
          ∀ w' : Φ, circleSetoid r₁ r₂ w.1 w' → r₂ w' ≠ w' := by
        intro w hw hne' w' hww' hw'
        have hwM : ¬(r₂ w.1 ∈ H ↔ w.1 ∈ H) := fun e => hne' ((hin _ e).symm.trans hw)
        refine hne (r₂ w.1) (not_not.1 fun e => hwM (iff_of_false e w.2))
          (by rw [h.invol₂]; exact w.2) w' hw' ?_
        exact Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right r₁ r₂ w.1)) hww'
      exact ⟨fun hu' => by_contra fun hv' =>
          hside v (congrArg Subtype.val hv) hv' u.1
            (Setoid.symm' _ (circleSetoid_cut_le hin hout e)) hu',
        fun hv' => by_contra fun hu' =>
          hside u (congrArg Subtype.val hu) hu' v.1 (circleSetoid_cut_le hin hout e) hv'⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Cut

/-- **A connected part with connected rest of a disc or sphere is a disc**, and at most two of
its flags at the sides to the rest are at points of the boundary. -/
theorem IsBorderedSurface.eulerChar_split (h : IsBorderedSurface r₀ r₁ r₂)
    (hc : IsConnected r₀ r₁ r₂) (hH₀ : ∀ x, r₀ x ∈ H ↔ x ∈ H) (hH₁ : ∀ x, r₁ x ∈ H ↔ x ∈ H)
    (hH₂ : ∀ x, s₂ x ∈ H ↔ x ∈ H) (hin : ∀ x, (r₂ x ∈ H ↔ x ∈ H) → s₂ x = r₂ x)
    (hout : ∀ x, ¬(r₂ x ∈ H ↔ x ∈ H) → s₂ x = x) {x₀ y₀ : Φ} (hx₀ : x₀ ∈ H) (hy₀ : y₀ ∉ H)
    (hjoin : ∀ x y, (x ∈ H ↔ y ∈ H) → flagSetoid r₀ r₁ s₂ x y)
    (hχ : 2 ≤ eulerChar r₀ r₁ r₂ ∨ 1 ≤ eulerChar r₀ r₁ r₂ ∧ ∃ z, r₂ z = z ∧ z ∉ H) :
    eulerChar (r₀.subtypePerm hH₀) (r₁.subtypePerm hH₁) (s₂.subtypePerm hH₂) = 1 ∧
      Nat.card {x // x ∈ H ∧ r₂ x ∉ H ∧ ∃ z, r₂ z = z ∧ circleSetoid r₁ r₂ x z} ≤ 2 := by
  classical
  have := Fintype.ofFinite Φ
  let M : Set Φ := {x | ¬(r₂ x ∈ H ↔ x ∈ H)}
  have hMb : ∀ x ∈ M, r₂ x ≠ x := fun x hx e => hx (by rw [e])
  have hU : ∀ x ∉ M, s₂ x = r₂ x := fun x hx => hin x (not_not.1 hx)
  have hM₂ : ∀ x, r₂ x ∈ M ↔ x ∈ M := fun x => by
    simp only [M, Set.mem_ofPred_eq, h.invol₂, iff_comm]
  have hs := isBorderedSurface_cut h hin hout hH₀
  -- some side is between the two parts
  obtain ⟨m, hm, hmo⟩ : ∃ m, m ∈ H ∧ r₂ m ∉ H := by
    by_contra! hno
    have hH₂' : ∀ x, r₂ x ∈ H ↔ x ∈ H := fun x => ⟨fun e => by
      simpa only [h.invol₂] using hno _ e, hno x⟩
    exact hy₀ ((iff_of_eq ((flagSetoid_le (r := Setoid.ker fun x => x ∈ H)
      (fun x => propext (hH₀ x).symm) (fun x => propext (hH₁ x).symm)
      fun x => propext (hH₂' x).symm) (hc x₀ y₀))).1 hx₀)
  -- each part has Euler characteristic at most one
  have hpart : ∀ (K : Set Φ) (k₀ : ∀ x, r₀ x ∈ K ↔ x ∈ K) (k₁ : ∀ x, r₁ x ∈ K ↔ x ∈ K)
      (k₂ : ∀ x, s₂ x ∈ K ↔ x ∈ K), (∀ x y, x ∈ K → y ∈ K → (x ∈ H ↔ y ∈ H)) →
      ∀ z ∈ K, z ∈ M →
      IsBorderedSurface (r₀.subtypePerm k₀) (r₁.subtypePerm k₁) (s₂.subtypePerm k₂) ∧
      IsConnected (r₀.subtypePerm k₀) (r₁.subtypePerm k₁) (s₂.subtypePerm k₂) ∧
      eulerChar (r₀.subtypePerm k₀) (r₁.subtypePerm k₁) (s₂.subtypePerm k₂) ≤ 1 := by
    intro K k₀ k₁ k₂ hK z hz hzM
    have hb := hs.subtypePerm k₀ k₁ k₂
    have hc' : IsConnected (r₀.subtypePerm k₀) (r₁.subtypePerm k₁) (s₂.subtypePerm k₂) :=
      fun x y => by
        rw [flagSetoid_subtypePerm]
        exact hjoin _ _ (hK _ _ x.2 y.2)
    exact ⟨hb, hc', hb.eulerChar_le_one hc' (φ₀ := ⟨z, hz⟩) (Subtype.ext (hout z hzM))⟩
  have hmM : m ∈ M := fun e => hmo (e.2 hm)
  obtain ⟨-, -, hA⟩ := hpart H hH₀ hH₁ hH₂ (fun x y hx hy => iff_of_true hx hy) m hm hmM
  obtain ⟨hbR, hcR, hR⟩ := hpart Hᶜ (apply_mem_compl_iff hH₀) (apply_mem_compl_iff hH₁)
    (apply_mem_compl_iff hH₂) (fun x y hx hy => iff_of_false hx hy) (r₂ m) hmo ((hM₂ m).2 hmM)
  have hadd := FlagMove.eulerChar_eq_add hH₀ hH₁ hH₂
  -- the change by cutting
  let I := {q : MeetingClasses r₁ r₂ M //
    ∀ x, r₂ x = x → Quotient.mk (circleSetoid r₁ r₂) x ≠ q.1}
  let T := {x // x ∈ H ∧ r₂ x ∉ H ∧ ∃ z, r₂ z = z ∧ circleSetoid r₁ r₂ x z}
  have hV : 2 * numCircles r₁ s₂ + 2 * Nat.card I = 2 * numCircles r₁ r₂ + Nat.card M :=
    numCircles_cut_add_of_fixed h.invol₁ h.ne₁ h.invol₂ hMb hs.invol₂ hout hU
  have hfix : Nat.card {x // s₂ x = x} = Nat.card M + Nat.card {x // r₂ x = x} := by
    rw [← Nat.card_sum]
    refine Nat.card_congr ((Equiv.subtypeEquivRight fun x => ?_).trans (subtypeOrEquiv
      (fun x => x ∈ M) (fun x => r₂ x = x)
      (Pi.disjoint_iff.2 fun x => Prop.disjoint_iff.2 (not_and.2 (hMb x)))))
    by_cases hx : x ∈ M
    · simp [hx, hout x hx]
    · simp [hx, hU x hx]
  have hE := hs.four_mul_numCircles_sides
  have hE' := h.four_mul_numCircles_sides
  rw [hfix] at hE
  have hMH : Nat.card M = 2 * Nat.card {x // x ∈ H ∧ r₂ x ∉ H} := card_cutFlags h
  -- a point inside that the sides meet holds two flags of the set at them
  have hIT : 2 * Nat.card I + Nat.card T ≤ Nat.card {x // x ∈ H ∧ r₂ x ∉ H} :=
    two_mul_card_add_le h hin hout hH₀ hH₁ hH₂
  have hcut : 2 * eulerChar r₀ r₁ r₂ + Nat.card T ≤ 2 * eulerChar r₀ r₁ s₂ := by
    simp only [eulerChar]
    omega
  change _ ∧ Nat.card T ≤ 2
  refine ⟨le_antisymm hA ?_, by omega⟩
  rcases hχ with hχ | ⟨hχ, z, hz, hzH⟩
  · omega
  by_cases hT : Nat.card T = 0
  swap
  · omega
  -- no side between the parts ends on the boundary, so the rest has two boundary circles
  have hne : ∀ x ∈ H, r₂ x ∉ H → ∀ z, r₂ z = z → ¬ circleSetoid r₁ r₂ x z := fun x hx hxo w hw e =>
    (Nat.card_eq_zero.1 hT).elim (fun hE => hE.false ⟨x, hx, hxo, w, hw, e⟩)
      fun hI => hI.not_finite inferInstance
  have hzM : z ∉ M := fun e => hMb z e hz
  by_contra hlt
  have hone : eulerChar (r₀.subtypePerm (apply_mem_compl_iff hH₀))
      (r₁.subtypePerm (apply_mem_compl_iff hH₁)) (s₂.subtypePerm (apply_mem_compl_iff hH₂)) = 1 :=
    by omega
  let a : (Hᶜ : Set Φ) := ⟨z, hzH⟩
  let b : (Hᶜ : Set Φ) := ⟨r₂ m, hmo⟩
  have hab := hbR.boundarySetoid_of_eulerChar_eq_one hcR hone
    (φ₀ := a) (ψ₀ := b) (Subtype.ext ((hU z hzM).trans hz))
    (Subtype.ext (hout _ ((hM₂ m).2 hmM)))
  exact hMb _ ((hM₂ m).2 hmM) ((fixed_iff_of_boundarySetoid h hin hout hH₀ hH₁ hH₂ hne hab).1 hz)

end NormalSurfaces.Knottedness
