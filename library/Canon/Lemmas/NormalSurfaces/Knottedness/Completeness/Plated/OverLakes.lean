/-
The lakes of a complex over lakes of the complex with plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.OverRegion

/-!
# The lakes over a set of lakes of the complex with plates

Over a set of whole lakes of the complex with plates lie the kept lakes among them and the lakes of
the parts in their regions. Off the rims these fill one disc for each region, and at the rims they
repeat the edges and vertices below, so the open Euler count of the set is that of the lakes over
it, and the latter are connected when the set is.

## Main definitions

* `PatternedComplex.CollapseSetting.Refinements.overLakes`.

## Main results

* `PatternedComplex.CollapseSetting.Refinements.euler_overLakes_iff`.
* `PatternedComplex.CollapseSetting.Refinements.connected_overLakes`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements

open Equiv StateCircles PlateData

variable {C : PatternedComplex} {D : C.PlateData} {S : C.CollapseSetting D} (R : S.Refinements)

open Classical in
/-- The lakes over a set of lakes of the complex with plates. -/
noncomputable def overLakes (H : Finset (Fin (C.plated D).size)) : Finset (Fin C.size) :=
  Finset.univ.filter fun d => C.kind d = .lake ∧ R.belowRegion d ∈ H

variable {H : Finset (Fin (C.plated D).size)}

/-- The lakes over a set are those above it. -/
theorem mem_overLakes {d : Fin C.size} :
    d ∈ R.overLakes H ↔ C.kind d = .lake ∧ R.belowRegion d ∈ H := by
  simp [overLakes]

/-- A dart off the chain is over the set exactly when its region is in it. -/
theorem emb_mem_overLakes {k : Fin S.count} {x : Fin (S.part k).size}
    (hx : (S.part k).IsOffChain (S.out k) x) :
    S.emb k x ∈ R.overLakes H ↔ R.face k x ∈ H := by
  rw [mem_overLakes, belowRegion_emb, and_iff_right (S.kind_emb_of_isOffChain hx)]

/-- A set whole along rims holds whole regions. -/
private theorem mem_of_sameRegion_of_next {Y : PatternedComplex} {A : Finset (Fin Y.size)}
    (hA : ∀ d ∈ A, Y.next d ∈ A) {a b : Fin Y.size} (h : Y.SameRegion a b) (ha : a ∈ A) :
    b ∈ A := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact ha
  | succ n ih => exact pow_succ' Y.next n ▸ hA _ ih

/-- Along a rim the region below is kept. -/
theorem sameRegion_belowRegion_next {d : Fin C.size} (hd : C.kind d = .lake) :
    (C.plated D).SameRegion (R.belowRegion d) (R.belowRegion (C.next d)) := by
  rcases lake_cases S hd with hk | ⟨k, x, hx, rfl⟩
  · rw [R.belowRegion_of_mem hk, R.belowRegion_of_mem (D.next_mem hk), ← S.next_old hk]
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  · rw [← S.emb_next, R.belowRegion_emb, R.belowRegion_emb]
    exact (R.isRefinement k).face_next x hx.1

/-- Across a hidden dart the region below is kept. -/
theorem sameRegion_belowRegion_boundaryMate {d : Fin C.size} (hh : R.IsHidden d) :
    (C.plated D).SameRegion (R.belowRegion d) (R.belowRegion (C.boundaryMate d)) := by
  obtain ⟨k, x, hx, hr, rfl⟩ := hh
  rw [(R.boundaryMate_of_isHidden hx hr).2.1, R.belowRegion_emb, R.belowRegion_emb]
  exact (R.isRefinement k).face_mate x hx.1 hr

/-- What lies below a dart that is not hidden is in the region below it. -/
theorem sameRegion_below_belowRegion {d : Fin C.size} (hd : C.kind d = .lake)
    (hh : ¬ R.IsHidden d) : (C.plated D).SameRegion (R.below d) (R.belowRegion d) := by
  rcases lake_cases S hd with hk | ⟨k, x, hx, rfl⟩
  · rw [R.below_of_mem hk, R.belowRegion_of_mem hk]
    exact Perm.SameCycle.refl _ _
  · obtain ⟨a, ha, hxa⟩ : (S.part k).IsRim (R.cell k) (R.path k) x :=
      by_contra fun hr => hh ⟨k, x, hx, hr, rfl⟩
    rw [R.below_emb ha hxa, R.belowRegion_emb]
    exact (R.isRefinement k).face_path a ha x hxa

variable (hN : ∀ a ∈ H, (C.plated D).next a ∈ H)
include hN

/-- The lakes over whole lakes are whole. -/
theorem next_mem_overLakes {d : Fin C.size} (hd : d ∈ R.overLakes H) :
    C.next d ∈ R.overLakes H := by
  rw [mem_overLakes] at hd ⊢
  exact ⟨by rw [next_apply, C.kind_next, hd.1],
    mem_of_sameRegion_of_next hN (R.sameRegion_belowRegion_next hd.1) hd.2⟩

/-- A dart that is not hidden is over the set exactly when what is below it is in it. -/
theorem mem_overLakes_iff {d : Fin C.size} (hd : C.kind d = .lake) (hh : ¬ R.IsHidden d) :
    d ∈ R.overLakes H ↔ R.below d ∈ H := by
  rw [mem_overLakes, and_iff_right hd]
  exact ⟨mem_of_sameRegion_of_next hN (R.sameRegion_below_belowRegion hd hh).symm,
    mem_of_sameRegion_of_next hN (R.sameRegion_below_belowRegion hd hh)⟩

/-- Hidden darts over the set have their mates over it. -/
theorem boundaryMate_mem_overLakes {d : Fin C.size} (hh : R.IsHidden d)
    (hd : d ∈ R.overLakes H) : C.boundaryMate d ∈ R.overLakes H := by
  refine R.mem_overLakes.2 ⟨?_, mem_of_sameRegion_of_next hN
    (R.sameRegion_belowRegion_boundaryMate hh) (R.mem_overLakes.1 hd).2⟩
  obtain ⟨k, x, hx, hr, rfl⟩ := hh
  obtain ⟨ho, e, -⟩ := R.boundaryMate_of_isHidden hx hr
  rw [e]
  exact S.kind_emb_of_isOffChain ho

/-- The mate of a dart that is not hidden is over the set exactly when the mate below is in it. -/
theorem boundaryMate_mem_overLakes_iff (hsep : C.HasSeparateCaps) {d : Fin C.size}
    (hd : C.kind d = .lake) (hh : ¬ R.IsHidden d) :
    C.boundaryMate d ∈ R.overLakes H ↔ (C.plated D).boundaryMate (R.below d) ∈ H := by
  obtain ⟨hm, e⟩ := R.below_boundaryMate hd hh
  rw [R.mem_overLakes_iff hN (hsep d hd) hm, e]

omit hN in
/-- A turn lands in a set of whole lakes exactly when the mate is in it. -/
private theorem turn_mem_iff {Y : PatternedComplex} {A : Finset (Fin Y.size)}
    (hA : ∀ d ∈ A, Y.next d ∈ A) (d : Fin Y.size) : Y.turn d ∈ A ↔ Y.boundaryMate d ∈ A := by
  rw [turn_apply]
  refine ⟨mem_of_sameRegion_of_next hA ?_, hA _⟩
  exact Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _)

omit hN in
/-- A vertex inside a set, said round its turns. -/
private theorem forall_turn_iff {Y : PatternedComplex} {A : Finset (Fin Y.size)}
    (hA : ∀ d ∈ A, Y.next d ∈ A) (d : Fin Y.size) :
    (∀ n, (⇑Y.turn)^[n] d ∈ A ∧ Y.boundaryMate ((⇑Y.turn)^[n] d) ∈ A) ↔
      ∀ e, Y.turn.SameCycle d e → e ∈ A := by
  refine ⟨fun h e he => ?_, fun h n => ?_⟩
  · obtain ⟨n, rfl⟩ := he.exists_nat_pow_eq
    rw [Perm.coe_pow]
    exact (h n).1
  · have hn : ∀ m, (⇑Y.turn)^[m] d ∈ A := fun m =>
      h _ ⟨(m : ℤ), by rw [zpow_natCast, Perm.coe_pow]⟩
    exact ⟨hn n, (turn_mem_iff hA _).1 (Function.iterate_succ_apply' Y.turn n d ▸ hn (n + 1))⟩

variable (hH : ∀ a ∈ H, (C.plated D).kind a = .lake) (hsep : C.HasSeparateCaps)

omit hN in
/-- A vertex is inside the lakes over a set when its darts off the hidden ones have their mates
in them. -/
private theorem mem_of_sameCycle_turn {d e : Fin C.size} (hN : ∀ a ∈ H, (C.plated D).next a ∈ H)
    (hd : d ∈ R.overLakes H)
    (h : ∀ f, C.turn.SameCycle d f → ¬ R.IsHidden f → f ∈ R.overLakes H →
      C.boundaryMate f ∈ R.overLakes H)
    (he : C.turn.SameCycle d e) : e ∈ R.overLakes H := by
  obtain ⟨n, rfl⟩ := he.exists_nat_pow_eq
  clear he
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, turn_mem_iff fun _ => R.next_mem_overLakes hN]
    by_cases hh : R.IsHidden ((C.turn ^ n) d)
    · exact R.boundaryMate_mem_overLakes hN hh ih
    · exact h _ ⟨(n : ℤ), by rw [zpow_natCast]⟩ hh ih

include hH hsep

/-- **A head has its vertex inside exactly when the vertex below is inside.** -/
theorem forall_mem_overLakes_iff_of_isHead {d : Fin C.size} (hd : R.IsHead d) :
    (∀ e, C.turn.SameCycle d e → e ∈ R.overLakes H) ↔
      ∀ b, (C.plated D).turn.SameCycle (R.below d) b → b ∈ H := by
  refine ⟨fun h b hb => ?_, fun h e he => ?_⟩
  · obtain ⟨n, rfl⟩ := hb.exists_nat_pow_eq
    clear hb
    induction n with
    | zero =>
      exact (R.mem_overLakes_iff hN hd.1 (hd.not_isHidden R)).1 (h d (.refl _ _))
    | succ n ih =>
      obtain ⟨f, hf, hfb⟩ := R.exists_isHead (hH _ ih)
      have hcy : C.turn.SameCycle d f := (R.sameCycle_below_iff hsep hd hf).2
        (hfb ▸ ⟨(n : ℤ), by rw [zpow_natCast]⟩)
      have hm : C.boundaryMate f ∈ R.overLakes H :=
        (turn_mem_iff (fun _ => R.next_mem_overLakes hN) f).1
          (h _ (Perm.sameCycle_apply_right.2 hcy))
      rw [R.boundaryMate_mem_overLakes_iff hN hsep hf.1 (hf.not_isHidden R), hfb] at hm
      rw [pow_succ', Perm.mul_apply, turn_mem_iff hN]
      exact hm
  · refine R.mem_of_sameCycle_turn hN
      ((R.mem_overLakes_iff hN hd.1 (hd.not_isHidden R)).2 (h _ (.refl _ _))) (fun f hf hh _ => ?_)
      he
    have hfh := hd.of_sameCycle R hsep hf hh
    rw [R.boundaryMate_mem_overLakes_iff hN hsep hfh.1 hh, ← turn_mem_iff hN]
    exact h _ (Perm.sameCycle_apply_right.2 ((R.sameCycle_below_iff hsep hd hfh).1 hf))

omit hH in
/-- **An inner vertex of a path is inside exactly when an edge at it is.** -/
theorem forall_mem_overLakes_iff_of_not_isHead {d : Fin C.size} (hd : C.kind d = .lake)
    (hh : ¬ R.IsHidden d) (hn : ¬ R.IsHead d) :
    (∀ e, C.turn.SameCycle d e → e ∈ R.overLakes H) ↔
      d ∈ R.overLakes H ∧ C.boundaryMate d ∈ R.overLakes H := by
  refine ⟨fun h => ⟨h d (.refl _ _), (turn_mem_iff (fun _ => R.next_mem_overLakes hN) d).1
    (h _ (Perm.sameCycle_apply_right.2 (.refl _ _)))⟩, fun ⟨hdG, hmG⟩ e he => ?_⟩
  obtain ⟨f, -, hfl, hfh, -, hi, -, hall⟩ := R.exists_pair_of_not_isHead hsep hd hh hn
  refine R.mem_of_sameCycle_turn hN hdG (fun g hg hgh _ => ?_) he
  rcases hall g hg hgh with rfl | rfl
  · exact hmG
  · rw [R.boundaryMate_mem_overLakes_iff hN hsep hfl hfh]
    have hdb := R.kind_below hd hh
    have hfb := R.kind_below hfl hfh
    obtain ⟨k, a, ha, l₁, l₂, y, y', hp, rfl, rfl⟩ := hi
    have hflip := ((R.isRefinement k).cell_flip a).2 ha
    have hmem : (S.part k).boundaryMate y ∈ R.path k ((C.plated D).flip a) := by
      rw [(R.isRefinement k).path_flip a ha, hp]
      simp
    have hda := R.below_emb hflip hmem
    have hfa : R.below (S.emb k y') = a := R.below_emb ha (by simp [hp])
    rw [hda] at hdb
    rw [hfa] at hfb
    rw [hfa, boundaryMate_eq_flip (by rw [hfb]; decide) (by rw [hdb]; decide), ← hda]
    exact (R.mem_overLakes_iff hN hd hh).1 hdG

omit hN hH hsep in
/-- The classes with a given value are those of the darts with that value. -/
private theorem card_fibre {α K : Type*} (r : Setoid α) {p q : α → Prop}
    (f : Quotient (r.comap (Subtype.val : {x // p x} → α)) → K) {k : K}
    (hqp : ∀ x, q x → p x) (h : ∀ x : {x // p x}, f (Quotient.mk _ x) = k ↔ q x.1) :
    Nat.card {u // f u = k} =
      Nat.card (Quotient (r.comap (Subtype.val : {x // q x} → α))) := by
  refine (Nat.card_eq_of_bijective (Quotient.lift (fun x : {x // q x} =>
    (⟨Quotient.mk _ ⟨x.1, hqp _ x.2⟩, (h _).2 x.2⟩ : {u // f u = k}))
    fun x y hxy => Subtype.ext (Quotient.sound hxy)) ⟨?_, ?_⟩).symm
  · rintro ⟨x⟩ ⟨y⟩ e
    have e' := Quotient.exact (congrArg Subtype.val e)
    exact Quotient.sound e'
  · rintro ⟨u, hu⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep u
    exact ⟨Quotient.mk _ ⟨x.1, (h x).1 hu⟩, rfl⟩

omit hsep in
open Classical in
/-- The lakes and hidden vertices over the set are, region by region, as many as its lakes and
half of the hidden darts over it. -/
theorem two_mul_card_hidden_overLakes :
    2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap
        (Subtype.val : {d // d ∈ R.overLakes H} → Fin C.size))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {d // d ∈ R.overLakes H ∧ ∀ n, R.IsHidden ((⇑C.turn)^[n] d)} → Fin C.size))) =
      Nat.card {d // d ∈ R.overLakes H ∧ R.IsHidden d} +
        2 * Nat.card (Quotient ((Perm.SameCycle.setoid (C.plated D).next).comap
          (Subtype.val : {a // a ∈ H} → Fin (C.plated D).size))) := by
  set K := Quotient ((Perm.SameCycle.setoid (C.plated D).next).comap
    (Subtype.val : {a // a ∈ H} → Fin (C.plated D).size))
  let : Fintype K := Fintype.ofFinite K
  let key : {d // d ∈ R.overLakes H} → K := fun d =>
    Quotient.mk _ ⟨R.belowRegion d.1, (R.mem_overLakes.1 d.2).2⟩
  have hnext : ∀ d e : {d // d ∈ R.overLakes H}, C.next.SameCycle d.1 e.1 → key d = key e := by
    intro d e hde
    refine Quotient.sound ?_
    obtain ⟨n, hn⟩ := hde.exists_nat_pow_eq
    show (C.plated D).SameRegion (R.belowRegion d.1) (R.belowRegion e.1)
    rw [← hn]
    clear hn hde
    induction n with
    | zero => exact Perm.SameCycle.refl _ _
    | succ n ih =>
      refine ih.trans ?_
      rw [pow_succ', Perm.mul_apply]
      exact R.sameRegion_belowRegion_next ((C.kind_eq_of_sameRegion
        ⟨(n : ℤ), by rw [zpow_natCast]⟩).trans (R.mem_overLakes.1 d.2).1)
  have hturn : ∀ d e : {d // d ∈ R.overLakes H ∧ ∀ n, R.IsHidden ((⇑C.turn)^[n] d)},
      C.turn.SameCycle d.1 e.1 → key ⟨d.1, d.2.1⟩ = key ⟨e.1, e.2.1⟩ := by
    intro d e hde
    refine Quotient.sound ?_
    obtain ⟨n, hn⟩ := hde.exists_nat_pow_eq
    show (C.plated D).SameRegion (R.belowRegion d.1) (R.belowRegion e.1)
    rw [← hn, Perm.coe_pow]
    clear hn hde
    induction n with
    | zero => exact Perm.SameCycle.refl _ _
    | succ n ih =>
      refine ih.trans ?_
      rw [Function.iterate_succ_apply', turn_apply]
      obtain ⟨k, x, hx, hr, e⟩ := d.2.2 n
      refine (R.sameRegion_belowRegion_boundaryMate (d.2.2 n)).trans
        (R.sameRegion_belowRegion_next ?_)
      obtain ⟨ho, em, -⟩ := R.boundaryMate_of_isHidden hx hr
      rw [← e, em]
      exact S.kind_emb_of_isOffChain ho
  let fF : Quotient ((Perm.SameCycle.setoid C.next).comap
      (Subtype.val : {d // d ∈ R.overLakes H} → Fin C.size)) → K :=
    Quotient.lift key hnext
  let fV : Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
      {d // d ∈ R.overLakes H ∧ ∀ n, R.IsHidden ((⇑C.turn)^[n] d)} → Fin C.size)) → K :=
    Quotient.lift (fun d => key ⟨d.1, d.2.1⟩) hturn
  let fE : {d // d ∈ R.overLakes H ∧ R.IsHidden d} → K := fun d => key ⟨d.1, d.2.1⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv fF), ← Nat.card_congr (Equiv.sigmaFiberEquiv fV),
    ← Nat.card_congr (Equiv.sigmaFiberEquiv fE), Nat.card_sigma, Nat.card_sigma, Nat.card_sigma,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.card_eq_fintype_card (α := K),
    Fintype.card, Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.exists_rep q
  have hiff : ∀ (d : Fin C.size) (hd : d ∈ R.overLakes H),
      key ⟨d, hd⟩ = Quotient.mk _ ⟨a, ha⟩ ↔
        (C.plated D).SameRegion a (R.belowRegion d) := fun d hd =>
    ⟨fun h => (Quotient.exact h : (C.plated D).SameRegion (R.belowRegion d) a).symm,
      fun h => Quotient.sound (show (C.plated D).SameRegion _ _ from h.symm)⟩
  have hover : ∀ d, C.kind d = .lake → (C.plated D).SameRegion a (R.belowRegion d) →
      d ∈ R.overLakes H := fun d hd h =>
    R.mem_overLakes.2 ⟨hd, mem_of_sameRegion_of_next hN h ha⟩
  have hlake : ∀ d, d ∈ R.overLakes H → C.kind d = .lake := fun d hd => (R.mem_overLakes.1 hd).1
  rw [card_fibre _ fF (q := fun d => C.kind d = .lake ∧
        (C.plated D).SameRegion a (R.belowRegion d)) (fun d hd => hover d hd.1 hd.2)
      fun d => (hiff d.1 d.2).trans (and_iff_right (hlake _ d.2)).symm,
    card_fibre _ fV (q := fun d => C.kind d = .lake ∧
        (C.plated D).SameRegion a (R.belowRegion d) ∧ ∀ n, R.IsHidden ((⇑C.turn)^[n] d))
      (fun d hd => ⟨hover d hd.1 hd.2.1, hd.2.2⟩)
      fun d => (hiff d.1 d.2.1).trans
        ⟨fun h => ⟨hlake _ d.2.1, h, d.2.2⟩, fun h => h.2.1⟩,
    R.euler_over_region (hH a ha)]
  congr 1
  exact Nat.card_congr
    { toFun := fun d => ⟨⟨d.1, hover d.1 d.2.1 d.2.2.1, d.2.2.2⟩, (hiff _ _).2 d.2.2.1⟩
      invFun := fun d => ⟨d.1.1, hlake _ d.1.2.1, (hiff _ _).1 d.2, d.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open Classical in
/-- The inner edges over the set are the hidden darts, those over the inner edges of the set and
those at inner vertices of paths. -/
theorem card_inner_overLakes :
    Nat.card {d // d ∈ R.overLakes H ∧ C.boundaryMate d ∈ R.overLakes H} =
      Nat.card {d // d ∈ R.overLakes H ∧ R.IsHidden d} +
        Nat.card {a // a ∈ H ∧ (C.plated D).boundaryMate a ∈ H} +
        Nat.card {d // C.kind d = .lake ∧ ¬ R.IsHidden d ∧ ¬ R.IsHead d ∧
          ∀ e, C.turn.SameCycle d e → e ∈ R.overLakes H} := by
  have hhead : Nat.card {a // a ∈ H ∧ (C.plated D).boundaryMate a ∈ H} =
      Nat.card {d // R.IsHead d ∧ d ∈ R.overLakes H ∧ C.boundaryMate d ∈ R.overLakes H} := by
    refine (Nat.card_eq_of_bijective (fun d => ⟨R.below d.1,
      (R.mem_overLakes_iff hN d.2.1.1 (d.2.1.not_isHidden R)).1 d.2.2.1,
      (R.boundaryMate_mem_overLakes_iff hN hsep d.2.1.1 (d.2.1.not_isHidden R)).1 d.2.2.2⟩)
      ⟨fun d e h => Subtype.ext (d.2.1.eq_of_below R e.2.1 (congrArg Subtype.val h)), ?_⟩).symm
    rintro ⟨a, ha, ha'⟩
    obtain ⟨d, hd, rfl⟩ := R.exists_isHead (hH a ha)
    exact ⟨⟨d, hd, (R.mem_overLakes_iff hN hd.1 (hd.not_isHidden R)).2 ha,
      (R.boundaryMate_mem_overLakes_iff hN hsep hd.1 (hd.not_isHidden R)).2 ha'⟩, rfl⟩
  rw [hhead]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : C.kind d = .lake
  swap
  · simp [R.mem_overLakes, IsHead, hd]
  by_cases hh : R.IsHidden d
  · have : ¬ R.IsHead d := fun h => h.not_isHidden R hh
    by_cases hG : d ∈ R.overLakes H
    · simp [hh, hG, this, R.boundaryMate_mem_overLakes hN hh hG]
    · simp [hh, hG, this]
  by_cases hhd : R.IsHead d
  · simp [hh, hhd]
  simp [hd, hh, hhd, R.forall_mem_overLakes_iff_of_not_isHead hN hsep hd hh hhd]

open Classical in
/-- **The open Euler count of the lakes over a set is that of the set.** -/
theorem euler_overLakes_iff :
    2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap
        (Subtype.val : {d // d ∈ R.overLakes H} → Fin C.size))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {d // ∀ n, (⇑C.turn)^[n] d ∈ R.overLakes H ∧
          C.boundaryMate ((⇑C.turn)^[n] d) ∈ R.overLakes H} → Fin C.size))) =
      Nat.card {d // d ∈ R.overLakes H ∧ C.boundaryMate d ∈ R.overLakes H} + 2 ↔
    2 * Nat.card (Quotient ((Perm.SameCycle.setoid (C.plated D).next).comap
        (Subtype.val : {a // a ∈ H} → Fin (C.plated D).size))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid (C.plated D).turn).comap (Subtype.val :
        {a // ∀ n, (⇑(C.plated D).turn)^[n] a ∈ H ∧
          (C.plated D).boundaryMate ((⇑(C.plated D).turn)^[n] a) ∈ H} →
            Fin (C.plated D).size))) =
      Nat.card {a // a ∈ H ∧ (C.plated D).boundaryMate a ∈ H} + 2 := by
  let c : Fin C.size → Bool := fun d => decide (∀ e, C.turn.SameCycle d e → e ∈ R.overLakes H)
  have hc : ∀ d, C.kind d = .lake → c (C.turn d) = c d := fun d _ =>
    decide_eq_decide.2 (forall_congr' fun e => by rw [Perm.sameCycle_apply_left])
  have hG : ∀ d ∈ R.overLakes H, C.next d ∈ R.overLakes H := fun d => R.next_mem_overLakes hN
  have hV := R.two_mul_card_vertices hsep hc
  have hA : Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {d // ∀ n, (⇑C.turn)^[n] d ∈ R.overLakes H ∧
          C.boundaryMate ((⇑C.turn)^[n] d) ∈ R.overLakes H} → Fin C.size))) =
      Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {e // C.kind e = .lake ∧ c e = true} → Fin C.size))) :=
    Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight fun d => by
      rw [forall_turn_iff hG]
      exact ⟨fun h => ⟨(R.mem_overLakes.1 (h d (.refl _ _))).1, decide_eq_true h⟩,
        fun h => of_decide_eq_true h.2⟩) fun _ _ => Iff.rfl)
  have hB : Nat.card (Quotient ((Perm.SameCycle.setoid (C.plated D).turn).comap (Subtype.val :
        {a // ∃ d, R.IsHead d ∧ R.below d = a ∧ c d = true} → Fin (C.plated D).size))) =
      Nat.card (Quotient ((Perm.SameCycle.setoid (C.plated D).turn).comap (Subtype.val :
        {a // ∀ n, (⇑(C.plated D).turn)^[n] a ∈ H ∧
          (C.plated D).boundaryMate ((⇑(C.plated D).turn)^[n] a) ∈ H} →
            Fin (C.plated D).size))) :=
    Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight fun a => by
      rw [forall_turn_iff hN]
      refine ⟨fun ⟨d, hd, e, h⟩ => e ▸ (R.forall_mem_overLakes_iff_of_isHead hN hH hsep hd).1
        (of_decide_eq_true h), fun h => ?_⟩
      obtain ⟨d, hd, rfl⟩ := R.exists_isHead (hH a (h a (.refl _ _)))
      exact ⟨d, hd, rfl,
        decide_eq_true ((R.forall_mem_overLakes_iff_of_isHead hN hH hsep hd).2 h)⟩)
      fun _ _ => Iff.rfl)
  have hC : Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {e // C.kind e = .lake ∧ c e = true ∧ ∀ n, R.IsHidden ((⇑C.turn)^[n] e)} →
          Fin C.size))) =
      Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {d // d ∈ R.overLakes H ∧ ∀ n, R.IsHidden ((⇑C.turn)^[n] d)} → Fin C.size))) :=
    Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight fun d => by
      refine ⟨fun ⟨_, h, hn⟩ => ⟨of_decide_eq_true h d (.refl _ _), hn⟩,
        fun ⟨h, hn⟩ => ⟨(R.mem_overLakes.1 h).1, decide_eq_true fun e he => ?_, hn⟩⟩
      refine R.mem_of_sameCycle_turn hN h (fun f hf hfh _ => absurd ?_ hfh) he
      obtain ⟨n, rfl⟩ := hf.exists_nat_pow_eq
      exact Perm.coe_pow C.turn n ▸ hn n) fun _ _ => Iff.rfl)
  have hE := R.card_inner_overLakes hN hH hsep
  have hF := R.two_mul_card_hidden_overLakes hN hH
  have hI : Nat.card {e // C.kind e = .lake ∧ ¬ R.IsHidden e ∧ ¬ R.IsHead e ∧ c e = true} =
      Nat.card {d // C.kind d = .lake ∧ ¬ R.IsHidden d ∧ ¬ R.IsHead d ∧
        ∀ e, C.turn.SameCycle d e → e ∈ R.overLakes H} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun d => by simp [c])
  rw [← hA, hB, hC, hI] at hV
  omega

omit hH hsep in
/-- Darts over one region are joined in the lakes over the set. -/
private theorem eqvGen_of_sameRegion_belowRegion {x y : Fin C.size} (hx : x ∈ R.overLakes H)
    (hy : y ∈ R.overLakes H)
    (hxy : (C.plated D).SameRegion (R.belowRegion x) (R.belowRegion y)) :
    Relation.EqvGen (fun u v => u ∈ R.overLakes H ∧ v ∈ R.overLakes H ∧
      (v = C.next u ∨ v = C.boundaryMate u)) x y := by
  set r := fun u v => u ∈ R.overLakes H ∧ v ∈ R.overLakes H ∧
    (v = C.next u ∨ v = C.boundaryMate u)
  rcases lake_cases S (R.mem_overLakes.1 hx).1 with hk | ⟨k, u, hu, rfl⟩
  · have hstep : ∀ n : ℕ, (C.next ^ n) x ∈ D.kept ∧ (C.next ^ n) x ∈ R.overLakes H ∧
        S.old ((C.next ^ n) x) = ((C.plated D).next ^ n) (S.old x) ∧
        Relation.EqvGen r x ((C.next ^ n) x) := fun n => by
      induction n with
      | zero => exact ⟨hk, hx, rfl, .refl _⟩
      | succ n ih =>
        obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ← h₃, S.next_old h₁]
        exact ⟨D.next_mem h₁, R.next_mem_overLakes hN h₂, rfl,
          h₄.trans _ _ _ (.rel _ _ ⟨h₂, R.next_mem_overLakes hN h₂, .inl rfl⟩)⟩
    rw [R.belowRegion_of_mem hk] at hxy
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hxy
    obtain ⟨h₁, -, h₃, h₄⟩ := hstep n
    rw [← h₃] at hn
    rcases lake_cases S (R.mem_overLakes.1 hy).1 with hky | ⟨l, v, hv, rfl⟩
    · rw [R.belowRegion_of_mem hky] at hn
      exact S.old_inj h₁ hky hn ▸ h₄
    · rw [R.belowRegion_emb] at hn
      exact absurd (hn ▸ (R.isRefinement l).face_cell v hv.1) (R.not_cell_old l _ h₁)
  rw [R.belowRegion_emb] at hxy
  have hc := (R.isRefinement k).cell_of_sameRegion ((R.isRefinement k).face_cell u hu.1) hxy
  rcases lake_cases S (R.mem_overLakes.1 hy).1 with hky | ⟨l, v, hv, rfl⟩
  · exact absurd (R.belowRegion_of_mem hky ▸ hc) (R.not_cell_old k y hky)
  rw [R.belowRegion_emb] at hc hxy
  obtain rfl := R.eq_of_cell k l _ hc ((R.isRefinement l).face_cell v hv.1)
  have key := Setoid.eqvGen_le (s := Setoid.ker fun z => (S.part k).IsOffChain (S.out k) z ∧
    S.emb k z ∈ R.overLakes H ∧ Relation.EqvGen r (S.emb k u) (S.emb k z)) ?_
    ((R.isRefinement k).face_connected u v hu.1 hv.1 hxy)
  · exact ((Iff.of_eq key).1 ⟨hu, hx, .refl _⟩).2.2
  intro z w hzw
  obtain ⟨hz, hw⟩ := hzw
  refine propext ⟨fun ⟨hoz, hGz, h⟩ => ?_, fun ⟨how, hGw, h⟩ => ?_⟩
  · rcases hw with rfl | ⟨hrim, rfl⟩
    · have hG' := R.next_mem_overLakes hN hGz
      rw [← S.emb_next] at hG'
      exact ⟨⟨by rw [next_apply, (S.part k).kind_next, hz],
        fun hq => hoz.2 ((S.shape k).chain.next_mem_quadDarts_iff.1 hq)⟩, hG',
        h.trans _ _ _ (.rel _ _ ⟨hGz, hG', .inl (S.emb_next k z)⟩)⟩
    · obtain ⟨ho, e, -⟩ := R.boundaryMate_of_isHidden hoz hrim
      have hG' := R.boundaryMate_mem_overLakes hN ⟨k, z, hoz, hrim, rfl⟩ hGz
      rw [e] at hG'
      exact ⟨ho, hG', h.trans _ _ _ (.rel _ _ ⟨hGz, hG', .inr e.symm⟩)⟩
  · rcases hw with rfl | ⟨hrim, rfl⟩
    · have hoz : (S.part k).IsOffChain (S.out k) z :=
        ⟨hz, fun hq => how.2 ((S.shape k).chain.next_mem_quadDarts_iff.2 hq)⟩
      have hG' : S.emb k z ∈ R.overLakes H := (R.emb_mem_overLakes hoz).2
        (mem_of_sameRegion_of_next hN ((R.isRefinement k).face_next z hz).symm
          ((R.emb_mem_overLakes how).1 hGw))
      exact ⟨hoz, hG',
        h.trans _ _ _ (.symm _ _ (.rel _ _ ⟨hG', hGw, .inl (S.emb_next k z)⟩))⟩
    · have hoz : (S.part k).IsOffChain (S.out k) z :=
        ⟨hz, fun hq => hrim (R.face_quad hq).1⟩
      have hG' : S.emb k z ∈ R.overLakes H := (R.emb_mem_overLakes hoz).2
        (mem_of_sameRegion_of_next hN ((R.isRefinement k).face_mate z hz hrim).symm
          ((R.emb_mem_overLakes how).1 hGw))
      exact ⟨hoz, hG', h.trans _ _ _ (.symm _ _ (.rel _ _
        ⟨hG', hGw, .inr (R.boundaryMate_of_isHidden hoz hrim).2.1.symm⟩))⟩

/-- **The lakes over a connected set are connected.** -/
theorem connected_overLakes (hconn : ∀ a ∈ H, ∀ b ∈ H, Relation.EqvGen
      (fun x y => x ∈ H ∧ y ∈ H ∧
        (y = (C.plated D).next x ∨ y = (C.plated D).boundaryMate x)) a b)
    {d e : Fin C.size} (hd : d ∈ R.overLakes H) (he : e ∈ R.overLakes H) :
    Relation.EqvGen (fun x y => x ∈ R.overLakes H ∧ y ∈ R.overLakes H ∧
      (y = C.next x ∨ y = C.boundaryMate x)) d e := by
  set r := fun x y => x ∈ R.overLakes H ∧ y ∈ R.overLakes H ∧
    (y = C.next x ∨ y = C.boundaryMate x)
  have hone : ∀ x ∈ R.overLakes H, ∀ y ∈ R.overLakes H,
      (C.plated D).SameRegion (R.belowRegion x) (R.belowRegion y) → Relation.EqvGen r x y :=
    fun x hx y hy => R.eqvGen_of_sameRegion_belowRegion hN hx hy
  -- one dart over each dart of the set
  let up : Fin (C.plated D).size → Fin C.size := fun a =>
    if ha : a ∈ H then (R.exists_isHead (hH a ha)).choose else d
  have hup : ∀ a ∈ H, R.IsHead (up a) ∧ R.below (up a) = a ∧ up a ∈ R.overLakes H := by
    intro a ha
    obtain ⟨h₁, h₂⟩ := (R.exists_isHead (hH a ha)).choose_spec
    simp only [up, dif_pos ha]
    exact ⟨h₁, h₂, (R.mem_overLakes_iff hN h₁.1 (h₁.not_isHidden R)).2 (h₂.symm ▸ ha)⟩
  have hreg : ∀ a ∈ H, (C.plated D).SameRegion a (R.belowRegion (up a)) := fun a ha => by
    obtain ⟨h₁, h₂, -⟩ := hup a ha
    have := R.sameRegion_below_belowRegion h₁.1 (h₁.not_isHidden R)
    rwa [h₂] at this
  have hstep : ∀ a b, a ∈ H ∧ b ∈ H ∧
      (b = (C.plated D).next a ∨ b = (C.plated D).boundaryMate a) →
      Relation.EqvGen r (up a) (up b) := by
    rintro a b ⟨ha, hb, e | e⟩
    · subst e
      refine hone _ (hup a ha).2.2 _ (hup _ hb).2.2 ((hreg a ha).symm.trans
        (Perm.SameCycle.trans ?_ (hreg _ hb)))
      exact Perm.sameCycle_apply_right.2 (.refl _ _)
    · subst e
      obtain ⟨h₁, h₂, h₃⟩ := hup a ha
      have hmG : C.boundaryMate (up a) ∈ R.overLakes H := by
        rw [R.boundaryMate_mem_overLakes_iff hN hsep h₁.1 (h₁.not_isHidden R), h₂]
        exact hb
      obtain ⟨hmh, hme⟩ := R.below_boundaryMate h₁.1 (h₁.not_isHidden R)
      have h' := R.sameRegion_below_belowRegion (hsep _ h₁.1) hmh
      rw [hme, h₂] at h'
      exact Relation.EqvGen.trans _ _ _ (.rel _ _ ⟨h₃, hmG, .inr rfl⟩)
        (hone _ hmG _ (hup _ hb).2.2 (h'.symm.trans (hreg _ hb)))
  have hd' := (R.mem_overLakes.1 hd).2
  have he' := (R.mem_overLakes.1 he).2
  have hmid : Relation.EqvGen r (up (R.belowRegion d)) (up (R.belowRegion e)) :=
    Setoid.eqvGen_le (s := (Relation.EqvGen.setoid r).comap up) hstep (hconn _ hd' _ he')
  exact ((hone _ hd _ (hup _ hd').2.2 (hreg _ hd')).trans _ _ _ hmid).trans _ _ _
    (hone _ (hup _ he').2.2 _ he (hreg _ he').symm)

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements
