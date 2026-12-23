/-
The faces of a colour of a lifted pattern, region by region.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.BackMarks
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.RefinedCount
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.SideTools

/-!
# Lifted colours over the regions of a plated complex

Over each region of the plated complex the faces of a colour of a lifted pattern, less the
segments and plus the vertices inside, are the faces below. Over a region of a plate this is the
count of its refinement, read in the part that refines it.

## Main results

* `PatternedComplex.CollapseSetting.Refinements.IsLift.two_mul_card_region`: the faces over a
  region.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements

open Equiv Function PlateData


variable {C : PatternedComplex} {D : C.PlateData} {S : C.CollapseSetting D} {R : S.Refinements}
  {P : (C.plated D).Pattern} {hP : Place P.count → ℤ}

namespace IsLift

variable {g : Place P.count → ℤ} {Q : ∀ k, (S.part k).Pattern}
  {H G : ∀ k, Place (Q k).count → ℤ} {T : C.Pattern} (hT : R.IsLift P hP g Q H G T)
  {col : Place T.count → Bool}
include hT

omit hT in
/-- The gaps of a face of a lake are lake gaps over one face. -/
theorem isLiftSteps_of_faceSetoid {x y : Place T.count} (hx : C.kind x.1 = .lake)
    (h : T.faceSetoid x y) : C.kind y.1 = .lake ∧ Relation.EqvGen R.IsLiftStep x y := by
  suffices key : ∀ u v, T.faceSetoid u v → (C.kind u.1 = .lake ↔ C.kind v.1 = .lake) ∧
      (C.kind u.1 = .lake → Relation.EqvGen R.IsLiftStep u v) from
    ⟨(key x y h).1.1 hx, (key x y h).2 hx⟩
  intro u v huv
  induction huv with
  | rel a b hab =>
    refine ⟨?_, fun ha => .rel _ _ ⟨ha, .inl hab⟩⟩
    rw [C.kind_eq_of_sameRegion (IsHeight.sameRegion_of_faceSetoid
      (Relation.EqvGen.rel a b hab : T.faceSetoid a b))]
  | refl => exact ⟨Iff.rfl, fun _ => .refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun hk => (ih.2 (ih.1.2 hk)).symm⟩
  | trans _ _ _ _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hk => (ih.2 hk).trans _ _ _ (ih'.2 (ih.1.1 hk))⟩

/-- Below one face lies one face. -/
theorem faceSetoid_projGap {x y : Place T.count} (hx : C.kind x.1 = .lake)
    (h : T.faceSetoid x y) :
    P.faceSetoid (R.projGap P hP x.1 x.2.1) (R.projGap P hP y.1 y.2.1) :=
  hT.faceSetoid_of_eqvGen (isLiftSteps_of_faceSetoid hx h).2

variable (hsep : C.HasSeparateCaps) (hc : T.IsColouring col)
include hsep hc

open Classical in
/-- In a kept region the faces of a colour are those below. -/
theorem two_mul_card_region_of_mem_kept {d : Fin C.size} (hd : d ∈ D.kept) :
    2 * Nat.card (Quotient (T.faceSetoid.comap (Subtype.val :
        {x : Place T.count // (C.kind x.1 = .lake ∧ col x = true) ∧
          ⟦(R.projGap P hP x.1 x.2.1).1⟧ =
            (⟦S.old d⟧ : Quotient (Perm.SameCycle.setoid (C.plated D).next))} →
              Place T.count))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {e // (C.kind e = .lake ∧ col ⟨e, 0⟩ = true ∧
          ∀ n, R.IsHidden ((⇑C.turn)^[n] e)) ∧
            ⟦(R.projGap P hP e 0).1⟧ =
              (⟦S.old d⟧ : Quotient (Perm.SameCycle.setoid (C.plated D).next))} →
                Fin C.size))) =
      Nat.card {x : Place T.count //
          ((C.kind x.1 = .lake ∧ col x = true) ∧ R.IsHidden x.1) ∧
            ⟦(R.projGap P hP x.1 x.2.1).1⟧ =
              (⟦S.old d⟧ : Quotient (Perm.SameCycle.setoid (C.plated D).next))} +
        2 * Nat.card (Quotient (P.faceSetoid.comap (Subtype.val :
          {z : Place P.count //
            ((C.plated D).kind z.1 = .lake ∧ R.downColour P hP col z = true) ∧ ⟦z.1⟧ =
              (⟦S.old d⟧ : Quotient (Perm.SameCycle.setoid (C.plated D).next))} →
              Place P.count))) := by
  have hkept : ∀ x : Place T.count, C.kind x.1 = .lake →
      (C.plated D).SameRegion (R.projGap P hP x.1 x.2.1).1 (S.old d) → x.1 ∈ D.kept := by
    intro x hx hr
    rcases hT.gap_cases hx with hk | ⟨k, u, hu, hux⟩
    · exact hk
    · exact absurd ((R.isRefinement k).cell_of_sameRegion (hT.sameRegion_projGap hu hux).1 hr)
        (R.not_cell_old k d hd)
  have hhid : ∀ x : Place T.count, C.kind x.1 = .lake → R.IsHidden x.1 →
      ¬ (C.plated D).SameRegion (R.projGap P hP x.1 x.2.1).1 (S.old d) := fun x hx hh hr =>
    R.not_isHidden_of_mem (hkept x hx hr) hh
  have e₁ : Nat.card {x : Place T.count //
      ((C.kind x.1 = .lake ∧ col x = true) ∧ R.IsHidden x.1) ∧
        ⟦(R.projGap P hP x.1 x.2.1).1⟧ =
          (⟦S.old d⟧ : Quotient (Perm.SameCycle.setoid (C.plated D).next))} = 0 :=
    Nat.card_eq_zero.2 (.inl ⟨fun x =>
      hhid x.1 x.2.1.1.1 x.2.1.2 (Quotient.exact x.2.2 : (C.plated D).SameRegion _ _)⟩)
  have e₂ : Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
      {e // (C.kind e = .lake ∧ col ⟨e, 0⟩ = true ∧
        ∀ n, R.IsHidden ((⇑C.turn)^[n] e)) ∧
          ⟦(R.projGap P hP e 0).1⟧ =
            (⟦S.old d⟧ : Quotient (Perm.SameCycle.setoid (C.plated D).next))} →
              Fin C.size))) = 0 := by
    refine Nat.card_eq_zero.2 (.inl ⟨fun q => ?_⟩)
    obtain ⟨e, -⟩ := Quotient.exists_rep q
    exact hhid ⟨e.1, 0⟩ e.2.1.1 (e.2.1.2.2 0) (Quotient.exact e.2.2 : (C.plated D).SameRegion _ _)
  rw [e₁, e₂]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  refine congrArg (2 * ·) (Nat.card_eq_of_bijective (Quotient.map (fun x =>
    ⟨R.projGap P hP x.1.1 x.1.2.1, ⟨hT.kind_projGap x.2.1.1,
      (hT.downColour_projGap hsep hc x.2.1.1).trans x.2.1.2⟩, x.2.2⟩) fun x y h => ?_) ⟨?_, ?_⟩)
  · exact hT.faceSetoid_projGap x.2.1.1 h
  · rintro ⟨x⟩ ⟨y⟩ h
    have h' := Quotient.exact h
    refine Quotient.sound ?_
    have key := Setoid.eqvGen_le (s := Setoid.ker fun w : Place T.count =>
      w.1 ∈ D.kept ∧ T.faceSetoid x.1 w) ?_ (hT.eqvGen_of_faceSetoid x.2.1.1 y.2.1.1 h')
    · exact ((Iff.of_eq key).1 ⟨hkept _ x.2.1.1 (Quotient.exact x.2.2 :
        (C.plated D).SameRegion _ _),
        T.faceSetoid.iseqv.refl _⟩).2
    rintro u v ⟨hu, rfl | ⟨hh, rfl⟩⟩ <;> refine propext ⟨fun hA => ?_, fun hB => ?_⟩
    · exact ⟨(hT.nextGap_projGap hA.1).1,
        T.faceSetoid.iseqv.trans hA.2 (Relation.EqvGen.rel _ _ rfl)⟩
    · refine ⟨?_, T.faceSetoid.iseqv.trans hB.2
        (T.faceSetoid.iseqv.symm (Relation.EqvGen.rel _ _ rfl))⟩
      rcases hT.gap_cases hu with hk | ⟨k, w, hw, hwu⟩
      · exact hk
      · exact absurd hB.1 ((hT.nextGap_emb hwu).1 ▸ S.emb_notMem k _)
    · exact absurd hh (R.not_isHidden_of_mem hA.1)
    · obtain ⟨k, w, hw, hr, e⟩ := hh
      have hm := R.boundaryMate_of_isHidden hw hr
      refine absurd (R.not_isHidden_of_mem hB.1) (not_not_intro ?_)
      rw [Pattern.fst_mateGap, ← e]
      exact hm.2.2
  · rintro ⟨z, ⟨hz, hcz⟩, hr⟩
    obtain ⟨x, hx, -, rfl⟩ := hT.exists_over hz
    exact ⟨⟦⟨x, ⟨hx, (hT.downColour_projGap hsep hc hx).symm.trans hcz⟩, hr⟩⟧, rfl⟩

omit hsep hc in
open Classical in
/-- No face lies over a region that is no lake. -/
private theorem two_mul_card_region_of_not_lake {a : Fin (C.plated D).size}
    {l : Quotient (Perm.SameCycle.setoid (C.plated D).next)} (hla : ⟦a⟧ = l)
    (hal : ¬ (C.plated D).kind a = .lake) :
    2 * Nat.card (Quotient (T.faceSetoid.comap (Subtype.val :
        {x : Place T.count // (C.kind x.1 = .lake ∧ col x = true) ∧
          ⟦(R.projGap P hP x.1 x.2.1).1⟧ = l} → Place T.count))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {e // (C.kind e = .lake ∧ col ⟨e, 0⟩ = true ∧
          ∀ n, R.IsHidden ((⇑C.turn)^[n] e)) ∧ ⟦(R.projGap P hP e 0).1⟧ = l} → Fin C.size))) =
      Nat.card {x : Place T.count //
          ((C.kind x.1 = .lake ∧ col x = true) ∧ R.IsHidden x.1) ∧
            ⟦(R.projGap P hP x.1 x.2.1).1⟧ = l} +
        2 * Nat.card (Quotient (P.faceSetoid.comap (Subtype.val :
          {z : Place P.count //
            ((C.plated D).kind z.1 = .lake ∧ R.downColour P hP col z = true) ∧ ⟦z.1⟧ = l} →
              Place P.count))) := by
  subst hla
  have hreg : ∀ x : Place T.count, C.kind x.1 = .lake →
      ¬ (⟦(R.projGap P hP x.1 x.2.1).1⟧ : Quotient (Perm.SameCycle.setoid (C.plated D).next)) =
        ⟦a⟧ := fun x hx e => hal (by
          rw [(C.plated D).kind_eq_of_sameRegion
            (Quotient.exact e : (C.plated D).SameRegion _ _)]
          exact hT.kind_projGap hx)
  rw [Nat.card_eq_zero.2 (.inl ⟨fun q => ?_⟩), Nat.card_eq_zero.2 (.inl ⟨fun q => ?_⟩),
    Nat.card_eq_zero.2 (.inl ⟨fun x => hreg x.1 x.2.1.1.1 x.2.2⟩),
    Nat.card_eq_zero.2 (.inl ⟨fun q => ?_⟩)]
  · obtain ⟨z, -⟩ := Quotient.exists_rep q
    exact hal (((C.plated D).kind_eq_of_sameRegion
      (Quotient.exact z.2.2 : (C.plated D).SameRegion _ _)).trans z.2.1.1)
  · obtain ⟨e, -⟩ := Quotient.exists_rep q
    exact hreg ⟨e.1, 0⟩ e.2.1.1 e.2.2
  · obtain ⟨x, -⟩ := Quotient.exists_rep q
    exact hreg x.1 x.2.1.1 x.2.2

omit hT hsep hc in
/-- The colour below, on lakes only. -/
private noncomputable def lakeColour (R : S.Refinements) (P : (C.plated D).Pattern)
    (hP : Place P.count → ℤ) (col : Place T.count → Bool) (z : Place P.count) : Bool :=
  decide ((C.plated D).kind z.1 = .lake) && R.downColour P hP col z

/-- The colour below is constant on faces. -/
private theorem lakeColour_eq_of_faceSetoid {x y : Place P.count} (h : P.faceSetoid x y) :
    lakeColour R P hP col x = lakeColour R P hP col y := by
  have hk := (C.plated D).kind_eq_of_sameRegion (IsHeight.sameRegion_of_faceSetoid h)
  by_cases hx : (C.plated D).kind x.1 = .lake
  · obtain ⟨u, hu, -, rfl⟩ := hT.exists_over hx
    obtain ⟨v, hv, -, rfl⟩ := hT.exists_over (z := y) (hk.trans hx)
    simp only [lakeColour, hk, hT.downColour_projGap hsep hc hu, hT.downColour_projGap hsep hc hv,
      hT.col_eq_of_faceSetoid hc hu hv h]
  · simp [lakeColour, hk, hx]

omit hsep hc in
/-- A gap of a part as one of the lifted pattern. -/
private def partGap (k) (u : Place (Q k).count) : Place T.count :=
  ⟨S.emb k u.1, ⟨u.2.1, by rw [hT.glued.count_emb]; exact u.2.2⟩⟩

omit hsep hc in
/-- Different gaps of a part stay different. -/
private theorem partGap_injective (k) : Injective (hT.partGap k) := fun _ _ h =>
  Place.ext_val (S.emb_injective k (congrArg (fun x : Place T.count => x.1) h))
    (congrArg (fun x : Place T.count => x.2.1) h)

omit hsep hc in
/-- The faces of a part are faces of the lifted pattern. -/
private theorem faceSetoid_partGap {k} (u v : Place (Q k).count) :
    T.faceSetoid (hT.partGap k u) (hT.partGap k v) ↔ (Q k).faceSetoid u v := by
  have hpow := pow_apply_of_semiconj (f := (Q k).nextPerm) (g := T.nextPerm) (φ := hT.partGap k)
    fun w => by
      rw [Pattern.nextPerm_apply, Pattern.nextPerm_apply]
      exact (hT.nextGap_emb (show IsPlaceOver (S.emb k) w (hT.partGap k w) from
        ⟨rfl, rfl⟩)).right_unique ⟨rfl, rfl⟩
  rw [T.faceSetoid_eq, (Q k).faceSetoid_eq]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq h
    rw [hpow] at hn
    exact ⟨(n : ℕ), by rw [zpow_natCast]; exact hT.partGap_injective k hn⟩
  · intro h
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq h
    exact ⟨(n : ℕ), by rw [zpow_natCast, hpow, hn]⟩

variable {a : Fin (C.plated D).size} {k} (hck : R.cell k a)
  (hal : (C.plated D).kind a = .lake)

include hal in
/-- A gap of a part over a lake lies off the chain, over that lake, with the colour below. -/
private theorem partGap_spec {u : Place (Q k).count} (hu : (S.part k).kind u.1 = .lake ∧
      (C.plated D).SameRegion a (R.face k u.1)) :
    (S.part k).IsOffChain (S.out k) u.1 ∧ C.kind (hT.partGap k u).1 = .lake ∧
      (C.plated D).SameRegion (R.projGap P hP (hT.partGap k u).1 (hT.partGap k u).2.1).1 a ∧
      lakeColour R P hP col (IsRefinement.refGap P hP (R.cell k) (R.path k) (R.face k) u.1 u.2.1) =
        col (hT.partGap k u) := by
  obtain ⟨hk, hr⟩ := hu
  have hup : IsPlaceOver (S.emb k) u (hT.partGap k u) := ⟨rfl, rfl⟩
  have hoff : (S.part k).IsOffChain (S.out k) u.1 := ⟨hk, fun hq => by
    obtain ⟨-, h₂, h₃⟩ := R.face_quad hq
    rw [← (C.plated D).kind_eq_of_sameRegion (hr.trans h₂.symm), h₃] at hal
    exact RegionKind.noConfusion hal⟩
  have hl : C.kind (hT.partGap k u).1 = .lake := S.kind_emb_of_isOffChain hoff
  have hs := (hT.sameRegion_projGap hoff hup).2
  refine ⟨hoff, hl, (hr.trans hs).symm, ?_⟩
  have h := hT.downColour_projGap hsep hc hl
  have h' := hT.kind_projGap hl
  rw [projGap_emb hup] at h h'
  simp only [lakeColour, h, h', decide_true, Bool.true_and]

omit hsep hc in
include hck in
/-- Over a region of a plate lie gaps of its part only. -/
private theorem exists_partGap {x : Place T.count} (hx : C.kind x.1 = .lake)
    (hr : (C.plated D).SameRegion (R.projGap P hP x.1 x.2.1).1 a) :
    ∃ u, hT.partGap k u = x ∧ (S.part k).kind u.1 = .lake ∧
      (C.plated D).SameRegion a (R.face k u.1) := by
  have hrk := R.isRefinement k
  rcases hT.gap_cases hx with hk | ⟨l, u, hu, hux⟩
  · rw [(projGap_of_mem hT.glued.count_old hk).1] at hr
    exact absurd (hrk.cell_of_sameRegion hck hr.symm) (R.not_cell_old k _ hk)
  obtain ⟨hc', hs⟩ := hT.sameRegion_projGap hu hux
  obtain rfl := R.eq_of_cell k l a hck ((R.isRefinement l).cell_of_sameRegion hc' hr)
  exact ⟨u, IsPlaceOver.right_unique ⟨rfl, rfl⟩ hux, hu.1, (hs.trans hr).symm⟩

omit hT hsep hc in
/-- Round a vertex of a part one stays in the part until a rim is met. -/
private theorem iterate_turn_emb {e : Fin (S.part k).size}
    (he : (S.part k).IsOffChain (S.out k) e) (n : ℕ)
    (hn : ∀ m < n, ¬ (S.part k).IsRim (R.cell k) (R.path k) ((⇑(S.part k).turn)^[m] e)) :
    (S.part k).IsOffChain (S.out k) ((⇑(S.part k).turn)^[n] e) ∧
      (⇑C.turn)^[n] (S.emb k e) = S.emb k ((⇑(S.part k).turn)^[n] e) := by
  induction n with
  | zero => exact ⟨he, rfl⟩
  | succ n ih =>
    obtain ⟨ho', e'⟩ := ih fun m hm => hn m (by omega)
    obtain ⟨e'', ho''⟩ := R.turn_hidden ho' (hn n (by omega))
    rw [iterate_succ_apply', iterate_succ_apply', e']
    exact ⟨ho'', e''⟩

open Classical in
include hck hal in
/-- Over a region of a plate the faces of a colour are those of the part. -/
private theorem card_faces_partGap :
    Nat.card (Quotient (T.faceSetoid.comap (Subtype.val :
      {x : Place T.count // (C.kind x.1 = .lake ∧ col x = true) ∧
        ⟦(R.projGap P hP x.1 x.2.1).1⟧ =
          (⟦a⟧ : Quotient (Perm.SameCycle.setoid (C.plated D).next))} → Place T.count))) =
    Nat.card (Quotient ((Q k).faceSetoid.comap (Subtype.val :
      {u : Place (Q k).count // ((S.part k).kind u.1 = .lake ∧
        (C.plated D).SameRegion a (R.face k u.1)) ∧
        lakeColour R P hP col
          (IsRefinement.refGap P hP (R.cell k) (R.path k) (R.face k) u.1 u.2.1) = true} →
          Place (Q k).count))) := by
  let A := {u : Place (Q k).count // ((S.part k).kind u.1 = .lake ∧
    (C.plated D).SameRegion a (R.face k u.1)) ∧
    lakeColour R P hP col
          (IsRefinement.refGap P hP (R.cell k) (R.path k) (R.face k) u.1 u.2.1) = true}
  let B := {x : Place T.count // (C.kind x.1 = .lake ∧ col x = true) ∧
    ⟦(R.projGap P hP x.1 x.2.1).1⟧ =
      (⟦a⟧ : Quotient (Perm.SameCycle.setoid (C.plated D).next))}
  refine (Nat.card_eq_of_bijective (Quotient.map (fun u : A => (⟨hT.partGap k u.1,
    ⟨(hT.partGap_spec hsep hc hal u.2.1).2.1,
      (hT.partGap_spec hsep hc hal u.2.1).2.2.2.symm.trans u.2.2⟩,
    Quotient.sound (hT.partGap_spec hsep hc hal u.2.1).2.2.1⟩ : B))
      fun u v h => (hT.faceSetoid_partGap _ _).2 h) ⟨?_, ?_⟩).symm
  · rintro ⟨u⟩ ⟨v⟩ h
    have h' := Quotient.exact h
    exact Quotient.sound ((hT.faceSetoid_partGap _ _).1 h')
  · rintro ⟨x, ⟨hx, hcx⟩, hr⟩
    obtain ⟨u, rfl, hu⟩ :=
      hT.exists_partGap hck hx (Quotient.exact hr : (C.plated D).SameRegion _ _)
    exact ⟨⟦⟨u, hu, (hT.partGap_spec hsep hc hal hu).2.2.2.trans hcx⟩⟧, rfl⟩

open Classical in
include hck hal in
/-- Over a region of a plate the hidden gaps of a colour are those of the part off its rims. -/
private theorem card_hidden_partGap :
    Nat.card {x : Place T.count //
      ((C.kind x.1 = .lake ∧ col x = true) ∧ R.IsHidden x.1) ∧
        ⟦(R.projGap P hP x.1 x.2.1).1⟧ =
          (⟦a⟧ : Quotient (Perm.SameCycle.setoid (C.plated D).next))} =
    Nat.card {u : Place (Q k).count // ((S.part k).kind u.1 = .lake ∧
      (C.plated D).SameRegion a (R.face k u.1)) ∧
        ¬ (S.part k).IsRim (R.cell k) (R.path k) u.1 ∧
        lakeColour R P hP col
          (IsRefinement.refGap P hP (R.cell k) (R.path k) (R.face k) u.1 u.2.1) = true} := by
  refine (Nat.card_eq_of_bijective (fun u => ⟨hT.partGap k u.1,
    ⟨⟨(hT.partGap_spec hsep hc hal u.2.1).2.1,
      (hT.partGap_spec hsep hc hal u.2.1).2.2.2.symm.trans u.2.2.2⟩,
      ⟨k, _, (hT.partGap_spec hsep hc hal u.2.1).1, u.2.2.1, rfl⟩⟩,
    Quotient.sound (hT.partGap_spec hsep hc hal u.2.1).2.2.1⟩) ⟨?_, ?_⟩).symm
  · intro u v h
    exact Subtype.ext (hT.partGap_injective k (congrArg Subtype.val h))
  · rintro ⟨x, ⟨⟨hx, hcx⟩, hh⟩, hr⟩
    obtain ⟨u, rfl, hu⟩ :=
      hT.exists_partGap hck hx (Quotient.exact hr : (C.plated D).SameRegion _ _)
    exact ⟨⟨u, hu, fun hrim => R.not_isHidden_emb hrim hh,
      (hT.partGap_spec hsep hc hal hu).2.2.2.trans hcx⟩, rfl⟩

open Classical in
include hck hal in
/-- Over a region of a plate the hidden vertices of a colour are those of the part. -/
private theorem card_turnClasses_partGap :
    Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
      {e // (C.kind e = .lake ∧ col ⟨e, 0⟩ = true ∧
        ∀ n, R.IsHidden ((⇑C.turn)^[n] e)) ∧ ⟦(R.projGap P hP e 0).1⟧ =
        (⟦a⟧ : Quotient (Perm.SameCycle.setoid (C.plated D).next))} → Fin C.size))) =
    Nat.card (Quotient ((Perm.SameCycle.setoid (S.part k).turn).comap (Subtype.val :
      {e // ((S.part k).kind e = .lake ∧ (C.plated D).SameRegion a (R.face k e) ∧
        ∀ n, ¬ (S.part k).IsRim (R.cell k) (R.path k) ((⇑(S.part k).turn)^[n] e)) ∧
        lakeColour R P hP col
          (IsRefinement.refGap P hP (R.cell k) (R.path k) (R.face k) e 0) = true} →
          Fin (S.part k).size))) := by
  have hout : ∀ {e : Fin (S.part k).size}, (S.part k).IsOffChain (S.out k) e →
      (∀ n, ¬ (S.part k).IsRim (R.cell k) (R.path k) ((⇑(S.part k).turn)^[n] e)) → ∀ n,
      R.IsHidden ((⇑C.turn)^[n] (S.emb k e)) ∧
        (⇑C.turn)^[n] (S.emb k e) = S.emb k ((⇑(S.part k).turn)^[n] e) := fun {e} he hn n => by
    obtain ⟨ho', e'⟩ := iterate_turn_emb he n fun m _ => hn m
    exact ⟨⟨k, _, ho', hn n, e'.symm⟩, e'⟩
  refine (Nat.card_eq_of_bijective (Quotient.map (fun e => ⟨S.emb k e.1,
    ⟨(hT.partGap_spec hsep hc hal (u := ⟨e.1, 0⟩) ⟨e.2.1.1, e.2.1.2.1⟩).2.1,
      (hT.partGap_spec hsep hc hal (u := ⟨e.1, 0⟩) ⟨e.2.1.1, e.2.1.2.1⟩).2.2.2.symm.trans e.2.2,
      fun n => (hout (hT.partGap_spec hsep hc hal (u := ⟨e.1, 0⟩)
        ⟨e.2.1.1, e.2.1.2.1⟩).1 e.2.1.2.2 n).1⟩,
    Quotient.sound (hT.partGap_spec hsep hc hal (u := ⟨e.1, 0⟩)
      ⟨e.2.1.1, e.2.1.2.1⟩).2.2.1⟩) fun e f h => ?_) ⟨?_, ?_⟩).symm
  · obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq h
    rw [Perm.coe_pow] at hn
    refine ⟨(n : ℕ), ?_⟩
    rw [zpow_natCast, Perm.coe_pow,
      (hout (hT.partGap_spec hsep hc hal (u := ⟨e.1, 0⟩) ⟨e.2.1.1, e.2.1.2.1⟩).1 e.2.1.2.2 n).2, hn]
  · rintro ⟨e⟩ ⟨f⟩ h
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq (Quotient.exact h)
    rw [Perm.coe_pow, (hout (hT.partGap_spec hsep hc hal (u := ⟨e.1, 0⟩)
        ⟨e.2.1.1, e.2.1.2.1⟩).1 e.2.1.2.2 n).2] at hn
    exact Quotient.sound ⟨(n : ℕ), by
      rw [zpow_natCast, Perm.coe_pow]; exact S.emb_injective k hn⟩
  · rintro ⟨e, ⟨he, hce, hhid⟩, hr⟩
    obtain ⟨u, hu', hu⟩ := hT.exists_partGap hck (x := ⟨e, 0⟩) he
      (Quotient.exact hr : (C.plated D).SameRegion _ _)
    obtain rfl : S.emb k u.1 = e := congrArg (fun x : Place T.count => x.1) hu'
    have hu0 : u = ⟨u.1, 0⟩ := Place.ext_val rfl
      (congrArg (fun x : Place T.count => x.2.1) hu')
    obtain ⟨hoff, -, -, hcol⟩ := hT.partGap_spec hsep hc hal hu
    rw [hu'] at hcol
    have hnr : ∀ n, ¬ (S.part k).IsRim (R.cell k) (R.path k)
        ((⇑(S.part k).turn)^[n] u.1) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hrim
        exact R.not_isHidden_emb hrim ((iterate_turn_emb hoff n ih).2 ▸ hhid n)
    refine ⟨⟦⟨u.1, ⟨hu.1, hu.2, hnr⟩, ?_⟩⟧, rfl⟩
    have e₀ : u.2.1 = 0 := congrArg (fun x : Place (Q k).count => x.2.1) hu0
    exact e₀ ▸ hcol.trans hce

open Classical in
/-- **In each region the faces of a colour**, less the segments and plus the vertices inside,
are those below. -/
theorem two_mul_card_region (l : Quotient (Perm.SameCycle.setoid (C.plated D).next)) :
    2 * Nat.card (Quotient (T.faceSetoid.comap (Subtype.val :
        {x : Place T.count // (C.kind x.1 = .lake ∧ col x = true) ∧
          ⟦(R.projGap P hP x.1 x.2.1).1⟧ = l} → Place T.count))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {e // (C.kind e = .lake ∧ col ⟨e, 0⟩ = true ∧
          ∀ n, R.IsHidden ((⇑C.turn)^[n] e)) ∧ ⟦(R.projGap P hP e 0).1⟧ = l} → Fin C.size))) =
      Nat.card {x : Place T.count //
          ((C.kind x.1 = .lake ∧ col x = true) ∧ R.IsHidden x.1) ∧
            ⟦(R.projGap P hP x.1 x.2.1).1⟧ = l} +
        2 * Nat.card (Quotient (P.faceSetoid.comap (Subtype.val :
          {z : Place P.count //
            ((C.plated D).kind z.1 = .lake ∧ R.downColour P hP col z = true) ∧ ⟦z.1⟧ = l} →
              Place P.count))) := by
  obtain ⟨a, rfl⟩ := l.exists_rep
  by_cases hal : (C.plated D).kind a = .lake
  swap
  · exact hT.two_mul_card_region_of_not_lake rfl hal
  by_cases ho : ∃ d ∈ D.kept, S.old d = a
  · obtain ⟨d, hd, rfl⟩ := ho
    exact hT.two_mul_card_region_of_mem_kept hsep hc hd
  -- the regions of a plate
  obtain ⟨k, hck⟩ := R.exists_cell a fun d hd e => ho ⟨d, hd, e⟩
  have hrk := R.isRefinement k
  have hcl : ∀ x y, P.faceSetoid x y → lakeColour R P hP col x = lakeColour R P hP col y :=
    fun x y h => hT.lakeColour_eq_of_faceSetoid hsep hc h
  have key := hrk.two_mul_card_faces (hT.depth) (hT.pushed k) hck hcl
  rw [hT.card_faces_partGap hsep hc hck hal, hT.card_hidden_partGap hsep hc hck hal,
    hT.card_turnClasses_partGap hsep hc hck hal]
  refine key.trans ?_
  congr 2
  refine Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight fun z => ?_) fun _ _ => Iff.rfl)
  simp only [lakeColour, Bool.and_eq_true, decide_eq_true_iff]
  exact ⟨fun ⟨hr, hk, hz⟩ => ⟨⟨hk, hz⟩, Quotient.sound hr.symm⟩,
    fun ⟨⟨hk, hz⟩, hr⟩ => ⟨(Quotient.exact hr : (C.plated D).SameRegion _ _).symm, hk, hz⟩⟩

end IsLift

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements
