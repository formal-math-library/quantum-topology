/-
The lakes of a complex over one region of the complex with plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.BackVertices

/-!
# The lakes over one region

Over a region of the complex with plates lie a kept lake or the lakes of a part in that region.
Off the rims these fill a disc.

## Main definitions

* `PatternedComplex.CollapseSetting.Refinements.belowRegion`.

## Main results

* `PatternedComplex.CollapseSetting.Refinements.euler_over_region`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements

open Equiv StateCircles PlateData

variable {C : PatternedComplex} {D : C.PlateData} {S : C.CollapseSetting D} (R : S.Refinements)

/-- A dart of the region below a dart: itself when it is kept. -/
noncomputable def belowRegion : Fin C.size → Fin (C.plated D).size :=
  S.byPart S.old fun k x => R.face k x

/-- Below a kept dart is itself. -/
theorem belowRegion_of_mem {d : Fin C.size} (hd : d ∈ D.kept) : R.belowRegion d = S.old d :=
  S.byPart_of_mem _ _ hd

/-- Below a dart of a part is its region. -/
theorem belowRegion_emb (k : Fin S.count) (x : Fin (S.part k).size) :
    R.belowRegion (S.emb k x) = R.face k x :=
  S.byPart_emb _ _ k x

/-- Cycles that match on the image of an injective map. -/
private theorem sameCycle_map_iff {α β : Type*} [Finite α] [Finite β] {f : Perm α} {g : Perm β}
    {e : α → β} (he : Function.Injective e) {x : α}
    (h : ∀ n : ℕ, (g ^ n) (e x) = e ((f ^ n) x)) (y : α) :
    g.SameCycle (e x) (e y) ↔ f.SameCycle x y := by
  refine ⟨fun hg => ?_, fun hf => ?_⟩
  · obtain ⟨n, hn⟩ := hg.exists_nat_pow_eq
    exact ⟨(n : ℤ), by rw [zpow_natCast]; exact he ((h n).symm.trans hn)⟩
  · obtain ⟨n, rfl⟩ := hf.exists_nat_pow_eq
    exact ⟨(n : ℤ), by rw [zpow_natCast, h]⟩

/-- Sets that match through an injective map have as many classes and members. -/
private theorem card_of_matching {α β : Type*} {e : α → β} (he : Function.Injective e)
    {p : α → Prop} {q : β → Prop} (hpq : ∀ x, q (e x) ↔ p x)
    (hrange : ∀ y, q y → ∃ x, e x = y) :
    Nat.card {x // p x} = Nat.card {y // q y} ∧
      ∀ (r : Setoid α) (r' : Setoid β), (∀ x y, p x → p y → (r' (e x) (e y) ↔ r x y)) →
        Nat.card (Quotient (r.comap (Subtype.val : {x // p x} → α))) =
          Nat.card (Quotient (r'.comap (Subtype.val : {y // q y} → β))) := by
  let E : {x // p x} ≃ {y // q y} := Equiv.ofBijective (fun x => ⟨e x.1, (hpq x.1).2 x.2⟩)
    ⟨fun x y h => Subtype.ext (he (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx⟩ := hrange y.1 y.2
      exact ⟨⟨x, (hpq x).1 (hx ▸ y.2)⟩, Subtype.ext hx⟩⟩
  exact ⟨Nat.card_congr E,
    fun r r' hr => Nat.card_congr (Quotient.congr E fun x y => (hr x.1 y.1 x.2 y.2).symm)⟩

/-- The lakes over the region of a kept dart are one region with no inner vertices or edges. -/
theorem euler_over_kept_region {d₀ : Fin C.size} (hd₀ : d₀ ∈ D.kept)
    (ha : (C.plated D).kind (S.old d₀) = .lake) :
    2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap (Subtype.val :
        {d // C.kind d = .lake ∧ (C.plated D).SameRegion (S.old d₀) (R.belowRegion d)} →
          Fin C.size))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {d // C.kind d = .lake ∧ (C.plated D).SameRegion (S.old d₀) (R.belowRegion d) ∧
          ∀ n, R.IsHidden ((⇑C.turn)^[n] d)} → Fin C.size))) =
      Nat.card {d // C.kind d = .lake ∧ (C.plated D).SameRegion (S.old d₀) (R.belowRegion d) ∧
        R.IsHidden d} + 2 := by
  have hpow : ∀ n : ℕ, (C.next ^ n) d₀ ∈ D.kept ∧
      S.old ((C.next ^ n) d₀) = ((C.plated D).next ^ n) (S.old d₀) := fun n => by
    induction n with
    | zero => exact ⟨hd₀, rfl⟩
    | succ n ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ← ih.2, S.next_old ih.1]
      exact ⟨D.next_mem ih.1, rfl⟩
  have hone : ∀ d, C.kind d = .lake → (C.plated D).SameRegion (S.old d₀) (R.belowRegion d) →
      d ∈ D.kept ∧ C.next.SameCycle d₀ d := by
    intro d hd h
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq h
    rw [← (hpow n).2] at hn
    rcases lake_cases S hd with hk | ⟨k, x, hx, rfl⟩
    · rw [R.belowRegion_of_mem hk] at hn
      exact ⟨hk, (n : ℤ), by rw [zpow_natCast]; exact S.old_inj (hpow n).1 hk hn⟩
    · rw [R.belowRegion_emb] at hn
      exact absurd (hn ▸ (R.isRefinement k).face_cell x hx.1) (R.not_cell_old k _ (hpow n).1)
  have hne : ∀ d, C.kind d = .lake → (C.plated D).SameRegion (S.old d₀) (R.belowRegion d) →
      ¬ R.IsHidden d := fun d hd h => R.not_isHidden_of_mem (hone d hd h).1
  have h₁ : Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap (Subtype.val :
      {d // C.kind d = .lake ∧ (C.plated D).SameRegion (S.old d₀) (R.belowRegion d)} →
        Fin C.size))) = 1 := by
    refine Nat.card_eq_one_iff_exists.2 ⟨Quotient.mk _ ⟨d₀, ?_, ?_⟩, fun q => ?_⟩
    · rw [← S.kind_old hd₀, ha]
    · rw [R.belowRegion_of_mem hd₀]
      exact Perm.SameCycle.refl _ _
    · induction q using Quotient.ind with
      | _ d => exact Quotient.sound (hone d.1 d.2.1 d.2.2).2.symm
  have h₂ : Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
      {d // C.kind d = .lake ∧ (C.plated D).SameRegion (S.old d₀) (R.belowRegion d) ∧
        ∀ n, R.IsHidden ((⇑C.turn)^[n] d)} → Fin C.size))) = 0 := by
    refine Nat.card_eq_zero.2 (.inl ⟨fun q => ?_⟩)
    obtain ⟨⟨d, hd, hr, hall⟩, -⟩ := Quotient.exists_rep q
    exact hne d hd hr (hall 0)
  have h₃ : Nat.card {d // C.kind d = .lake ∧
      (C.plated D).SameRegion (S.old d₀) (R.belowRegion d) ∧ R.IsHidden d} = 0 :=
    Nat.card_eq_zero.2 (.inl ⟨fun d => hne d.1 d.2.1 d.2.2.1 d.2.2.2⟩)
  rw [h₁, h₂, h₃]

/-- **The lakes over one region fill a disc**: those of a kept region are one, and those of a
region of a plate with the inner vertices are one more than the inner edges. -/
theorem euler_over_region {a : Fin (C.plated D).size} (ha : (C.plated D).kind a = .lake) :
    2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap (Subtype.val :
        {d // C.kind d = .lake ∧ (C.plated D).SameRegion a (R.belowRegion d)} → Fin C.size))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {d // C.kind d = .lake ∧ (C.plated D).SameRegion a (R.belowRegion d) ∧
          ∀ n, R.IsHidden ((⇑C.turn)^[n] d)} → Fin C.size))) =
      Nat.card {d // C.kind d = .lake ∧ (C.plated D).SameRegion a (R.belowRegion d) ∧
        R.IsHidden d} + 2 := by
  by_cases ho : ∃ d ∈ D.kept, S.old d = a
  · obtain ⟨d₀, hd₀, rfl⟩ := ho
    exact R.euler_over_kept_region hd₀ ha
  obtain ⟨k, hc⟩ := R.exists_cell a fun d hd e => ho ⟨d, hd, e⟩
  have hr := R.isRefinement k
  -- the darts over the region are those of the part off its chain
  have hoff : ∀ x, (S.part k).kind x = .lake → (C.plated D).SameRegion a (R.face k x) →
      (S.part k).IsOffChain (S.out k) x := fun x hx h => ⟨hx, fun hq => by
    obtain ⟨-, h₂, h₃⟩ := R.face_quad hq
    rw [← (C.plated D).kind_eq_of_sameRegion (h₂.trans h.symm), ha] at h₃
    exact RegionKind.noConfusion h₃⟩
  have hrange : ∀ d, C.kind d = .lake → (C.plated D).SameRegion a (R.belowRegion d) →
      ∃ x, (S.part k).IsOffChain (S.out k) x ∧ S.emb k x = d := by
    intro d hd h
    rcases lake_cases S hd with hk | ⟨l, x, hx, rfl⟩
    · rw [R.belowRegion_of_mem hk] at h
      exact absurd (hr.cell_of_sameRegion hc h) (R.not_cell_old k d hk)
    · rw [R.belowRegion_emb] at h
      obtain rfl := R.eq_of_cell k l _ (hr.cell_of_sameRegion hc h)
        ((R.isRefinement l).face_cell x hx.1)
      exact ⟨x, hx, rfl⟩
  have hmem : ∀ x, C.kind (S.emb k x) = .lake ∧
      (C.plated D).SameRegion a (R.belowRegion (S.emb k x)) ↔
        (S.part k).kind x = .lake ∧ (C.plated D).SameRegion a (R.face k x) := by
    intro x
    rw [R.belowRegion_emb]
    refine and_congr_left fun h => ⟨fun hx => ?_,
      fun hx => S.kind_emb_of_isOffChain (hoff x hx h)⟩
    obtain ⟨y, hy, e⟩ := hrange _ hx (by rwa [R.belowRegion_emb])
    exact S.emb_injective k e ▸ hy.1
  have hhid : ∀ x, (S.part k).IsOffChain (S.out k) x →
      (R.IsHidden (S.emb k x) ↔ ¬ (S.part k).IsRim (R.cell k) (R.path k) x) := fun x hx =>
    ⟨fun h hrim => R.not_isHidden_emb hrim h, fun h => ⟨k, x, hx, h, rfl⟩⟩
  have hturn : ∀ x, (S.part k).IsOffChain (S.out k) x →
      (∀ n, R.IsHidden ((⇑C.turn)^[n] (S.emb k x))) ∨
        (∀ n, ¬ (S.part k).IsRim (R.cell k) (R.path k) ((⇑(S.part k).turn)^[n] x)) →
      ∀ n, (⇑C.turn)^[n] (S.emb k x) = S.emb k ((⇑(S.part k).turn)^[n] x) ∧
        (S.part k).IsOffChain (S.out k) ((⇑(S.part k).turn)^[n] x) := by
    intro x hx h n
    induction n with
    | zero => exact ⟨rfl, hx⟩
    | succ n ih =>
      obtain ⟨e, ho⟩ := ih
      obtain ⟨e', ho'⟩ := R.turn_hidden ho
        (h.elim (fun h => (hhid _ ho).1 (e ▸ h n)) fun h => h n)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
      exact ⟨e', ho'⟩
  have hnext : ∀ (x : Fin (S.part k).size) (n : ℕ),
      (C.next ^ n) (S.emb k x) = S.emb k (((S.part k).next ^ n) x) := fun x n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, S.emb_next]
  have hinj := S.emb_injective k
  obtain ⟨-, hF⟩ := card_of_matching hinj
    (p := fun x => (S.part k).kind x = .lake ∧ (C.plated D).SameRegion a (R.face k x))
    (q := fun d => C.kind d = .lake ∧ (C.plated D).SameRegion a (R.belowRegion d)) hmem
    fun d hd => (hrange d hd.1 hd.2).imp fun _ => And.right
  obtain ⟨-, hV⟩ := card_of_matching hinj
    (p := fun x => (S.part k).kind x = .lake ∧ (C.plated D).SameRegion a (R.face k x) ∧
      ∀ n, ¬ (S.part k).IsRim (R.cell k) (R.path k) ((⇑(S.part k).turn)^[n] x))
    (q := fun d => C.kind d = .lake ∧ (C.plated D).SameRegion a (R.belowRegion d) ∧
      ∀ n, R.IsHidden ((⇑C.turn)^[n] d))
    (fun x => by
      simp only [← and_assoc, hmem]
      refine and_congr_right fun hx => ⟨fun h n => ?_, fun h n => ?_⟩ <;>
        have ho := hoff x hx.1 hx.2
      · obtain ⟨e, ho'⟩ := hturn x ho (.inl h) n
        exact (hhid _ ho').1 (e ▸ h n)
      · obtain ⟨e, ho'⟩ := hturn x ho (.inr h) n
        exact e.symm ▸ (hhid _ ho').2 (h n))
    fun d hd => (hrange d hd.1 hd.2.1).imp fun _ => And.right
  obtain ⟨hE, -⟩ := card_of_matching hinj
    (p := fun x => (S.part k).kind x = .lake ∧ (C.plated D).SameRegion a (R.face k x) ∧
      ¬ (S.part k).IsRim (R.cell k) (R.path k) x)
    (q := fun d => C.kind d = .lake ∧ (C.plated D).SameRegion a (R.belowRegion d) ∧ R.IsHidden d)
    (fun x => by
      simp only [← and_assoc, hmem]
      exact and_congr_right fun hx => hhid x (hoff x hx.1 hx.2))
    fun d hd => (hrange d hd.1 hd.2.1).imp fun _ => And.right
  have heuler := hr.euler a hc
  rwa [hF _ (Perm.SameCycle.setoid C.next) fun x y _ _ => sameCycle_map_iff hinj (hnext x) y,
    hV _ (Perm.SameCycle.setoid C.turn) fun x y hx _ => sameCycle_map_iff hinj (fun n => by
      rw [Perm.coe_pow, Perm.coe_pow]
      exact (hturn x (hoff x hx.1 hx.2.1) (.inr hx.2.2) n).1) y,
    hE] at heuler

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements
