/-
Counting the vertices and faces of the coloured part of a sheet.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.CompressedClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.HalfDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.PartKey
import Canon.Lemmas.NormalSurfaces.Knottedness.EndTest
import Canon.Lemmas.NormalSurfaces.Knottedness.PushedSide
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks

/-!
# The count at the coloured part of a sheet

Let a half of a compressed sheet be coloured by a disc that reaches the boundary of the sheet. The
genus count for the coloured gaps, with a gap on that boundary as its own mate, bounds the
vertices and faces of the colour by its edges. A circle of that boundary free of the disc gives a
cycle of its own, so the colour then lacks one more.

## Main results

* `PatternedComplex.Pattern.IsSheetHalf.vertices_add_faces_lt`: the bound.
-/

namespace NormalSurfaces.Knottedness

open Equiv Function

/-- An involution has half as many cycles as points and fixed points together. -/
theorem two_mul_card_cycles_eq_add_fixed {X : Type*} [Finite X] {f : Perm X}
    (hf : ∀ x, f (f x) = x) :
    2 * Nat.card (Quotient (Perm.SameCycle.setoid f)) = Nat.card X + Nat.card {x // f x = x} := by
  classical
  have hfix : ∀ x, f (f x) = f x ↔ f x = x := fun x => f.injective.eq_iff
  have h1 := two_mul_card_cycles_of_involutive (f := f.subtypePerm (p := fun x => f x ≠ x)
    fun x => not_congr (hfix x)) (fun x => Subtype.ext (hf _)) fun x e =>
      x.2 (congrArg Subtype.val e)
  rw [card_cycles_subtypePerm] at h1
  simp only [ne_eq] at h1
  have h2 : Nat.card (Quotient ((Perm.SameCycle.setoid f).comap
      (Subtype.val : {x // f x = x} → X))) = Nat.card {x // f x = x} :=
    Nat.card_congr
      { toFun := Quotient.lift id fun a b (h : f.SameCycle a.1 b.1) =>
          Subtype.ext ((sameCycle_iff_of_involutive hf).1 h |>.elim Eq.symm
            fun e => (e.trans a.2).symm)
        invFun := Quotient.mk _
        left_inv := fun q => Quotient.inductionOn q fun _ => rfl
        right_inv := fun _ => rfl }
  have hsplit := card_quotient_comap_split (Perm.SameCycle.setoid f) (fun _ : X => True)
    (fun x => f x = x) (fun x => ¬ f x = x) (fun _ _ => Iff.rfl) fun x y _ _ h e => by
      rcases (sameCycle_iff_of_involutive hf).1 h with rfl | rfl
      · exact e
      · exact (hfix x).2 e
  have e₁ : ∀ p : X → Prop, Nat.card (Quotient ((Perm.SameCycle.setoid f).comap
      (Subtype.val : {x // True ∧ p x} → X))) = Nat.card (Quotient
        ((Perm.SameCycle.setoid f).comap (Subtype.val : {x // p x} → X))) := fun p =>
    Nat.card_congr (Quotient.congr
      (Equiv.subtypeEquivRight fun _ => ⟨And.right, fun hp => ⟨trivial, hp⟩⟩) fun _ _ => Iff.rfl)
  rw [e₁, e₁] at hsplit
  have hall : Nat.card (Quotient (Perm.SameCycle.setoid f)) = Nat.card (Quotient
      ((Perm.SameCycle.setoid f).comap (Subtype.val : {_x : X // True} → X))) :=
    Nat.card_congr (Quotient.congr (Equiv.subtypeUnivEquiv fun _ => trivial).symm
      fun _ _ => Iff.rfl)
  have hcard : Nat.card X = Nat.card {x // f x = x} + Nat.card {x // ¬ f x = x} :=
    (Nat.card_congr (Equiv.sumCompl fun x => f x = x).symm).trans Nat.card_sum
  omega

/-- Values that are kept along the steps of a permutation off a set of ends are no more than the
ends and the cycles without one. -/
theorem card_le_card_add_card_pure {A V : Type*} [Finite A] {Corner Outer : A → Prop}
    (w : Perm A) (f : {x // Corner x} → V) (hf : Surjective f)
    (hstep : ∀ x (hx : Corner x), ¬ Outer x → ∃ hy : Corner (w x), f ⟨w x, hy⟩ = f ⟨x, hx⟩) :
    Nat.card V ≤ Nat.card {x // Corner x ∧ Outer x} +
      Nat.card {c : Quotient (Perm.SameCycle.setoid w) //
        ∀ x, ⟦x⟧ = c → Corner x ∧ ¬ Outer x} := by
  classical
  have hrun : ∀ (x : A) (hx : Corner x) (n : ℕ), (∀ m < n, ¬ Outer ((w ^ m) x)) →
      ∃ hy : Corner ((w ^ n) x), f ⟨_, hy⟩ = f ⟨x, hx⟩ := by
    intro x hx n
    induction n with
    | zero => exact fun _ => ⟨hx, rfl⟩
    | succ n ih =>
      intro hn'
      obtain ⟨hy, e⟩ := ih fun m hm => hn' m (by omega)
      obtain ⟨hy', e'⟩ := hstep _ hy (hn' n (by omega))
      simp only [← Perm.mul_apply, ← pow_succ'] at hy' e'
      exact ⟨hy', e'.trans e⟩
  rw [← Nat.card_sum]
  refine Nat.card_le_card_of_surjective
    (Sum.elim (fun x : {x // Corner x ∧ Outer x} => f ⟨x.1, x.2.1⟩)
      fun c : {c : Quotient (Perm.SameCycle.setoid w) // ∀ x, ⟦x⟧ = c → Corner x ∧ ¬ Outer x} =>
        f ⟨c.1.out, (c.2 _ (Quotient.out_eq c.1)).1⟩) fun v => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := hf v
  by_cases hex : ∃ n, Outer ((w ^ n) x)
  · obtain ⟨hy, e⟩ := hrun x hx (Nat.find hex) fun m hm => Nat.find_min hex hm
    exact ⟨.inl ⟨_, hy, Nat.find_spec hex⟩, e⟩
  · push Not at hex
    have hall : ∀ y, w.SameCycle x y → ∃ hy : Corner y, f ⟨y, hy⟩ = f ⟨x, hx⟩ ∧ ¬ Outer y := by
      intro y hy
      obtain ⟨n, rfl⟩ := hy.exists_nat_pow_eq
      obtain ⟨hy, e⟩ := hrun x hx n fun m _ => hex m
      exact ⟨hy, e, hex n⟩
    have hp : ∀ y, ⟦y⟧ = (⟦x⟧ : Quotient (Perm.SameCycle.setoid w)) → Corner y ∧ ¬ Outer y :=
      fun y e => by
        obtain ⟨hy, -, ho⟩ := hall y (Quotient.exact e).symm
        exact ⟨hy, ho⟩
    refine ⟨.inr ⟨⟦x⟧, hp⟩, ?_⟩
    obtain ⟨_, e, -⟩ := hall _
      (Quotient.exact (Quotient.out_eq (⟦x⟧ : Quotient (Perm.SameCycle.setoid w)))).symm
    exact e

/-- When every class of two permutations has one of the ends off the corners, the classes are no
more than those ends and no more than the cycles of the product that leave the corners. -/
theorem card_sup_le_of_reach {A : Type*} [Finite A] (a b : Perm A) {Corner Outer : A → Prop}
    (hreach : ∀ x, ∃ y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y ∧ ¬ Corner y ∧
      Outer y) :
    Nat.card (Quotient (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b)) ≤
        Nat.card {x // ¬ Corner x ∧ Outer x} ∧
      Nat.card (Quotient (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b)) ≤
        Nat.card {c : Quotient (Perm.SameCycle.setoid (a * b)) // ∃ x, ⟦x⟧ = c ∧ ¬ Corner x} := by
  refine ⟨Nat.card_le_card_of_surjective (fun x => ⟦x.1⟧) fun o => ?_,
    Nat.card_le_card_of_surjective (fun c => Quotient.lift (s := Perm.SameCycle.setoid (a * b))
      (fun x => (⟦x⟧ : Quotient (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b)))
      (fun x y e => Quotient.sound
        (Perm.sameCycle_setoid_mul_le a b (show (a * b).SameCycle x y from e))) c.1) fun o => ?_⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep o
    obtain ⟨z, hz, hzc, hzo⟩ := hreach x
    exact ⟨⟨z, hzc, hzo⟩, Quotient.sound (Setoid.symm' _ hz)⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep o
    obtain ⟨y, hy, hyc, -⟩ := hreach x
    exact ⟨⟨⟦y⟧, y, rfl, hyc⟩, Quotient.sound (Setoid.symm' _ hy)⟩

/-- With a cycle of a third kind the cycles of two exclusive kinds are fewer than all. -/
theorem card_pure_add_card_mixed_lt {A : Type*} [Finite A] (w : Perm A) (Corner Outer : A → Prop)
    (hthird : ∃ c : Quotient (Perm.SameCycle.setoid w),
      ¬ (∀ x, ⟦x⟧ = c → Corner x ∧ ¬ Outer x) ∧ ¬ ∃ x, ⟦x⟧ = c ∧ ¬ Corner x) :
    Nat.card {c : Quotient (Perm.SameCycle.setoid w) // ∀ x, ⟦x⟧ = c → Corner x ∧ ¬ Outer x} +
      Nat.card {c : Quotient (Perm.SameCycle.setoid w) // ∃ x, ⟦x⟧ = c ∧ ¬ Corner x} + 1 ≤
      Nat.card (Quotient (Perm.SameCycle.setoid w)) := by
  classical
  obtain ⟨c₀, h₀, h₁⟩ := hthird
  have : Fintype (Quotient (Perm.SameCycle.setoid w)) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun c _ hp hm => by
    obtain ⟨x, rfl, hx⟩ := hm
    exact hx (hp x rfl).1)]
  refine Finset.card_lt_univ_of_notMem (x := c₀) ?_
  simp [h₀, h₁]

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} {S : Finset (Fin C.size)} {D : C.Pattern}
  {M : Finset (Fin (C.cut D).size)}

namespace IsSheetHalf

variable (h : D.IsSheetHalf S M)
include h

/-- The colour is kept along the rims of the pieces. -/
theorem halfColour_nextGap (hS : C.IsPushable S) {x : Place D.count}
    (hx : x.1 ∈ S ∨ (D.nextGap x).1 ∈ S) :
    D.halfColour M (D.nextGap x) = D.halfColour M x := by
  unfold nextGap at hx ⊢
  split
  · next hlt =>
    set q : Point D.count := ⟨x.1, ⟨x.2.1, hlt⟩⟩
    rw [dif_pos hlt] at hx
    have hq : q.1 ∈ S := hx.elim id fun hx => (hS.mem_iff_of_sameRegion (D.sameRegion_arc q)).1 hx
    rw [show x = D.gapBefore q from Place.ext_val rfl rfl, h.halfColour_gapBefore hq,
      h.halfColour_place hS ((hS.mem_iff_of_sameRegion (D.sameRegion_arc q)).2 hq), h.halfSide_arc,
      Bool.not_not]
  · next hlt =>
    rw [h.halfColour_corner]
    exact congrArg _ (Place.ext_val rfl (by simp only [Fin.val_last]; omega))

/-- The colour is kept by the successor along the rims. -/
theorem halfColour_nextPerm_iff (hS : C.IsPushable S) (x : Place D.count) :
    D.halfColour M (D.nextPerm x) = true ↔ D.halfColour M x = true := by
  rw [nextPerm_apply]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rwa [h.halfColour_nextGap hS (.inr (h.mem_of_halfColour e))] at e
  · rw [h.halfColour_nextGap hS (.inl (h.mem_of_halfColour e)), e]

/-- A coloured gap beside a glued region has a mate there that is coloured. -/
theorem halfColour_mateGap_inner (hS : C.IsPushable S) (hb : C.HasSteadyBridges)
    {x : Place D.count} (hc : D.halfColour M x = true) (hf : C.kind (C.flip x.1) = .glued) :
    D.halfColour M (D.mateGap x) = true ∧ C.kind (C.flip (D.mateGap x).1) = .glued := by
  have hx := hS.not_glued _ (h.mem_of_halfColour hc)
  refine ⟨(h.halfColour_mateGap hb hx hf).trans hc, ?_⟩
  rw [fst_mateGap, hb.boundaryMate_eq_flip_glue_flip hx hf, C.flip_flip, C.kind_glue]
  exact hf

/-- Coloured gaps closed along faces and across inner edges are not all first on their edges. -/
theorem exists_mem_val_ne_zero (hL : C.IsLakeSheet S) (hb : C.HasSteadyBridges)
    (q₀ : Point D.count) {K : Place D.count → Prop} (hK : ∀ x, K x → D.halfColour M x = true)
    (hnext : ∀ x, K x → K (D.nextGap x))
    (hmate : ∀ x, K x → C.kind (C.flip x.1) = .glued → K (D.mateGap x))
    {x₀ : Place D.count} (hx₀ : K x₀) : ∃ x, K x ∧ x.2.1 ≠ 0 := by
  classical
  have hS := hL.pushable
  by_contra hno
  push Not at hno
  have hzero : ∀ x, K x → D.count x.1 = 0 := fun x hx => by
    by_contra hne
    by_cases hf : C.kind (C.flip x.1) = .glued
    · have h1 := hno _ (hmate x hx hf)
      rw [val_mateGap, hno x hx, Nat.sub_zero] at h1
      exact hne h1
    · have h1 := hno _ (hnext x hx)
      have hlt : x.2.1 < D.count x.1 := by rw [hno x hx]; omega
      rw [nextGap, dif_pos hlt] at h1
      exact Nat.succ_ne_zero _ h1
  let T : Fin (C.cut D).size → Prop := fun u => ∃ x, K x ∧ u = cutEquiv D (.seg x)
  have hTn : ∀ u, T u → T ((C.cut D).next u) := by
    rintro u ⟨x, hx, rfl⟩
    refine ⟨_, hnext x hx, ?_⟩
    have hlt : ¬ x.2.1 < D.count x.1 := by have := hzero x hx; omega
    rw [cut_next, cutNext, dif_neg hlt, nextGap, dif_neg hlt]
  have hTg : ∀ u, T u → T ((C.cut D).flip ((C.cut D).glue ((C.cut D).flip u))) := by
    rintro u ⟨x, hx, rfl⟩
    rw [cut_flip, cut_glue, cut_flip]
    by_cases hf : C.kind (C.flip x.1) = .glued
    · refine ⟨_, hmate x hx hf, ?_⟩
      simp only [cutFlip, cutGlue, hf, if_true]
      refine congrArg (fun z => cutEquiv D (.seg z)) (Place.ext_val ?_ ?_)
      · rw [fst_mateGap, hb.boundaryMate_eq_flip_glue_flip
          (hS.not_glued _ (h.mem_of_halfColour (hK x hx))) hf]
      · simp only [val_mateGap, D.count_glue, D.count_flip, hzero x hx]
        omega
    · refine ⟨x, hx, ?_⟩
      rw [cutGlue.eq_def]
      simp only [cutFlip, hf, if_false]
      exact congrArg (fun z => cutEquiv D (.seg z))
        (D.reverseGap_reverseGap C.flip_flip D.count_flip x)
  have hTf : ∀ u, T u → (C.cut D).flip u ∉ M := by
    rintro u ⟨x, hx, rfl⟩ hm
    rw [cut_flip] at hm
    exact hL.apart _ (h.mem_of_halfColour (hK x hx))
      (mem_compressedRegions.1 (h.part.subset hm) :)
  have hiff : ∀ u v : {d // d ∈ M}, Relation.EqvGen (fun a b : {d // d ∈ M} =>
      b.1 = (C.cut D).next a.1 ∨ b.1 = (C.cut D).flip a.1 ∨
        b.1 = (C.cut D).flip ((C.cut D).glue ((C.cut D).flip a.1))) u v →
      (T u.1 ↔ T v.1) := by
    intro u v huv
    induction huv with
    | rel u v e =>
      rcases e with e | e | e <;> rw [e] <;> constructor
      · exact hTn _
      · intro hT
        have hpow : ∀ n, T (((C.cut D).next ^ n) ((C.cut D).next u.1)) := fun n => by
          induction n with
          | zero => exact hT
          | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hTn _ ih
        obtain ⟨n, hn'⟩ := ((Perm.SameCycle.refl (C.cut D).next u.1).apply_left).exists_nat_pow_eq
        exact hn' ▸ hpow n
      · exact fun hT => absurd (e ▸ v.2) (hTf _ hT)
      · exact fun hT => absurd (show (C.cut D).flip ((C.cut D).flip u.1) ∈ M by
          rw [(C.cut D).flip_flip]; exact u.2) (hTf _ hT)
      · exact hTg _
      · intro hT
        have := hTg _ hT
        rwa [(C.cut D).flip_flip, (C.cut D).glue_glue, (C.cut D).flip_flip] at this
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨r, hr⟩ : ∃ r, cutEquiv D (.beside r) ∈ M := by
    by_cases hm : cutEquiv D (.beside q₀) ∈ M
    · exact ⟨_, hm⟩
    · exact ⟨_, (h.beside_flip q₀).2 hm⟩
  obtain ⟨x, -, hx⟩ := (hiff ⟨_, of_decide_eq_true (hK x₀ hx₀)⟩ ⟨_, hr⟩ (h.connected _ _)).1
    ⟨x₀, hx₀, rfl⟩
  exact absurd ((cutEquiv D).injective hx) nofun

/-- Coloured gaps closed along faces and across inner edges reach the boundary of a sheet met
there by the disc, if one of them is not first on its edge. -/
theorem exists_mem_kind_flip_ne (hL : C.IsLakeSheet S) (hb : C.HasSteadyBridges) (hD : D.IsDisc)
    {q₀ : Point D.count} (hq₀ : q₀.1 ∈ S) (hq₀' : C.kind (C.flip q₀.1) ≠ .glued)
    {K : Place D.count → Prop} (hK : ∀ x, K x → D.halfColour M x = true)
    (hnext : ∀ x, K x → K (D.nextGap x))
    (hmate : ∀ x, K x → C.kind (C.flip x.1) = .glued → K (D.mateGap x))
    {x : Place D.count} (hx : K x) (hx0 : x.2.1 ≠ 0) :
    ∃ y, K y ∧ y.2.1 ≠ 0 ∧ C.kind (C.flip y.1) ≠ .glued := by
  have hS := hL.pushable
  by_contra hno
  push Not at hno
  obtain ⟨q, hq⟩ : ∃ q : Point D.count, q.place = x :=
    ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero hx0)⟩
  have horb : ∀ n, K ((D.turnPoint ^ n) q).place := by
    intro n
    induction n with
    | zero => exact hq ▸ hx
    | succ n ih =>
      have hin := hno _ ih (Nat.succ_ne_zero _)
      have e := hnext _ (hmate _ ih hin)
      rwa [D.nextGap_mateGap_place (hS.not_glued _ (h.mem_of_halfColour (hK _ ih))),
        ← Perm.mul_apply, ← pow_succ'] at e
  have hin : ∀ n, ((D.turnPoint ^ n) q).1 ∈ S ∧
      C.kind (C.flip ((D.turnPoint ^ n) q).1) = .glued := fun n =>
    ⟨h.mem_of_halfColour (hK _ (horb n)), hno _ (horb n) (Nat.succ_ne_zero _)⟩
  have hql : C.kind q.1 = .lake := hL.kind_eq _ (hin 0).1
  rcases hD.sameCycle_turnPoint_or hql (hL.kind_eq _ hq₀) with hc | hc
  · obtain ⟨n, rfl⟩ := hc.exists_nat_pow_eq
    exact hq₀' (hin n).2
  · have hc' := D.sameCycle_turnPoint_matePoint hc
    rw [D.matePoint_matePoint] at hc'
    obtain ⟨n, hn'⟩ := hc'.exists_nat_pow_eq
    obtain ⟨hS', hf⟩ := hin n
    rw [hn', fst_matePoint] at hS' hf
    have e := hb.boundaryMate_eq_flip_glue_flip (hS.not_glued _ hS') hf
    rw [boundaryMate_boundaryMate] at e
    refine hq₀' ?_
    rw [e, C.flip_flip, C.kind_glue]
    exact hf

omit h in
/-- Round a circle free of points the turn runs at the corners only. -/
theorem corner_pow_of_circle {p : Place D.count → Prop} (w : Perm {x // p x}) {Z : Set (Fin C.size)}
    (hstep : ∀ x : {x // p x}, x.1.2.1 = 0 → ¬ C.kind (C.flip x.1.1) ≠ .glued →
      (w x).1.2.1 = 0 ∧ C.vertexSetoid x.1.1 (w x).1.1)
    (hout : ∀ x : {x // p x}, C.kind (C.flip x.1.1) ≠ .glued → (w x).1 = D.nextGap x.1)
    (hZk : ∀ u ∈ Z, C.kind (C.flip u) ≠ .glued) (hZ0 : ∀ u ∈ Z, D.count u = 0)
    (hZ' : ∀ u ∈ Z, ∀ y : {x // p x}, C.vertexSetoid (C.next u) y.1.1 →
      C.kind (C.flip y.1.1) ≠ .glued → y.1.1 ∈ Z)
    {x : {x // p x}} (hx : x.1.2.1 = 0) (hxZ : x.1.1 ∈ Z) (n : ℕ) : ((w ^ n) x).1.2.1 = 0 := by
  suffices ((w ^ n) x).1.2.1 = 0 ∧ (((w ^ n) x).1.1 ∈ Z ∨
      ∃ v ∈ Z, C.vertexSetoid (C.next v) ((w ^ n) x).1.1) from this.1
  induction n with
  | zero => exact ⟨hx, .inl hxZ⟩
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    generalize (w ^ n) x = y at ih
    obtain ⟨hy, hv⟩ := ih
    by_cases hf : C.kind (C.flip y.1.1) ≠ .glued
    · have hyZ : y.1.1 ∈ Z := hv.elim id fun ⟨v, hvZ, hv⟩ => hZ' v hvZ y hv hf
      have e := hout y hf
      have h0 := hZ0 _ hyZ
      rw [nextGap, dif_neg (by omega)] at e
      refine ⟨congrArg (fun z : Place D.count => z.2.1) e, .inr ⟨y.1.1, hyZ, ?_⟩⟩
      rw [show (w y).1.1 = _ from congrArg Sigma.fst e]
    · obtain ⟨hy', hv'⟩ := hstep y hy hf
      refine ⟨hy', .inr ?_⟩
      rcases hv with hv | ⟨v, hvZ, hv⟩
      · exact absurd (hZk _ hv) hf
      · exact ⟨v, hvZ, Setoid.trans' _ hv hv'⟩

/-- Every orbit of the coloured gaps has one off the corners on the boundary of the sheet. -/
theorem exists_orbit_boundary (hL : C.IsLakeSheet S) (hb : C.HasSteadyBridges) (hD : D.IsDisc)
    {q₀ : Point D.count} (hq₀ : q₀.1 ∈ S) (hq₀' : C.kind (C.flip q₀.1) ≠ .glued)
    {a b : Perm {x : Place D.count // D.halfColour M x = true}}
    (ha : ∀ z, (a z).1 = D.nextGap z.1)
    (hb' : ∀ z, C.kind (C.flip z.1.1) = .glued → (b z).1 = D.mateGap z.1)
    (x : {x : Place D.count // D.halfColour M x = true}) :
    ∃ y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y ∧ ¬ y.1.2.1 = 0 ∧
      C.kind (C.flip y.1.1) ≠ .glued := by
  let J := Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b
  let K : Place D.count → Prop := fun z => ∃ hz : D.halfColour M z = true, J x ⟨z, hz⟩
  have hK : ∀ z, K z → D.halfColour M z = true := fun _ hz => hz.1
  have hnext : ∀ z, K z → K (D.nextGap z) := fun z ⟨hz, hJ⟩ =>
    ⟨ha ⟨z, hz⟩ ▸ (a ⟨z, hz⟩).2, (Subtype.ext (ha ⟨z, hz⟩) : a ⟨z, hz⟩ = ⟨_, _⟩) ▸
      Setoid.trans' _ hJ ((le_sup_left : Perm.SameCycle.setoid a ≤ J) ⟨1, by simp⟩)⟩
  have hmate : ∀ z, K z → C.kind (C.flip z.1) = .glued → K (D.mateGap z) := fun z ⟨hz, hJ⟩ hf =>
    ⟨hb' ⟨z, hz⟩ hf ▸ (b ⟨z, hz⟩).2, (Subtype.ext (hb' ⟨z, hz⟩ hf) : b ⟨z, hz⟩ = ⟨_, _⟩) ▸
      Setoid.trans' _ hJ ((le_sup_right : Perm.SameCycle.setoid b ≤ J) ⟨1, by simp⟩)⟩
  obtain ⟨z, hzK, hz0⟩ := h.exists_mem_val_ne_zero hL hb q₀ hK hnext hmate
    (x₀ := x.1) ⟨x.2, Setoid.refl' _ x⟩
  obtain ⟨y, ⟨hy, hJ⟩, hy0, hf⟩ :=
    h.exists_mem_kind_flip_ne hL hb hD hq₀ hq₀' hK hnext hmate hzK hz0
  exact ⟨⟨y, hy⟩, hJ, hy0, hf⟩

/-- **A circle of the coloured boundary free of the surface lowers the count.** If the disc reaches
the boundary of the sheet and a nonempty set of darts there is coloured, free of points and
followed only by itself, vertices and faces of the colour are fewer than its edges. -/
theorem vertices_add_faces_lt (hL : C.IsLakeSheet S) (hb : C.HasSteadyBridges) (hD : D.IsDisc)
    {q₀ : Point D.count} (hq₀ : q₀.1 ∈ S) (hq₀' : C.kind (C.flip q₀.1) ≠ .glued)
    {Z : Set (Fin C.size)} (hne : Z.Nonempty)
    (hZ : ∀ u ∈ Z, C.kind (C.flip u) ≠ .glued ∧ D.count u = 0 ∧ D.halfColour M ⟨u, 0⟩ = true)
    (hZ' : ∀ u ∈ Z, ∀ v ∈ S, C.vertexSetoid (C.next u) v → C.kind (C.flip v) ≠ .glued → v ∈ Z) :
    4 * (D.halfVertices M + D.halfFaces M) + 4 ≤ 2 * D.halfEdgeEnds M := by
  classical
  have hS := hL.pushable
  let A := {x : Place D.count // D.halfColour M x = true}
  have hAS : ∀ x : A, x.1.1 ∈ S := fun x => h.mem_of_halfColour x.2
  have hn : ∀ x, D.halfColour M (D.nextPerm x) = true ↔ D.halfColour M x = true := fun x =>
    h.halfColour_nextPerm_iff hS x
  set a : Perm A := D.nextPerm.subtypePerm hn
  let b : Perm A := Involutive.toPerm
    (fun x => if hf : C.kind (C.flip x.1.1) = .glued then
      ⟨D.mateGap x.1, (h.halfColour_mateGap_inner hS hb x.2 hf).1⟩ else x) fun x => by
    by_cases hf : C.kind (C.flip x.1.1) = .glued
    · simp only [dif_pos hf, dif_pos (h.halfColour_mateGap_inner hS hb x.2 hf).2]
      exact Subtype.ext (D.mateGap_mateGap x.1)
    · simp [hf]
  have hbb : ∀ x, b (b x) = x := b.symm_apply_apply
  -- the turn
  set w : Perm A := a * b
  have hw_inner : ∀ x : A, C.kind (C.flip x.1.1) = .glued →
      (w x).1 = D.nextGap (D.mateGap x.1) := fun x hf => by
    show D.nextPerm (b x).1 = _
    rw [nextPerm_apply, show (b x).1 = D.mateGap x.1 from congrArg Subtype.val (dif_pos hf)]
  have hw_outer : ∀ x : A, C.kind (C.flip x.1.1) ≠ .glued → (w x).1 = D.nextGap x.1 :=
      fun x hf => by
    show D.nextPerm (b x).1 = _
    rw [nextPerm_apply, show b x = x from dif_neg hf]
  let Corner : A → Prop := fun x => x.1.2.1 = 0
  let Outer : A → Prop := fun x => C.kind (C.flip x.1.1) ≠ .glued
  have hcorner : ∀ x : A, Corner x → x.1 = ⟨x.1.1, 0⟩ := fun x hx => Place.ext_val rfl hx
  have hstep : ∀ x : A, Corner x → ¬ Outer x →
      Corner (w x) ∧ C.vertexSetoid x.1.1 (w x).1.1 := fun x hx ho => by
    have e := hw_inner x (not_not.1 ho)
    rw [hcorner x hx, D.nextGap_mateGap_zero] at e
    refine ⟨congrArg (fun z : Place D.count => z.2.1) e, ?_⟩
    rw [show (w x).1.1 = _ from congrArg Sigma.fst e]
    exact vertexSetoid_next_boundaryMate (hS.not_glued _ (hAS x))
  let J := Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b
  -- every orbit has a point on the boundary of the sheet
  have hreach : ∀ x : A, ∃ y, J x y ∧ ¬ Corner y ∧ Outer y := fun x =>
    h.exists_orbit_boundary hL hb hD hq₀ hq₀' (a := a) (b := b) (fun z => nextPerm_apply _ _)
      (fun z hf => congrArg Subtype.val (dif_pos hf)) x
  -- the sets of cycles
  let Q := Quotient (Perm.SameCycle.setoid w)
  let Pure : Q → Prop := fun c => ∀ x, ⟦x⟧ = c → Corner x ∧ ¬ Outer x
  let Mixed : Q → Prop := fun c => ∃ x, ⟦x⟧ = c ∧ ¬ Corner x
  -- vertices
  let VQ := Quotient (C.vertexSetoid.comap
    (Subtype.val : {d // D.halfColour M ⟨d, 0⟩ = true} → Fin C.size))
  let atCorner : {x : A // Corner x} → VQ := fun x =>
    ⟦⟨x.1.1.1, by rw [← hcorner x.1 x.2]; exact x.1.2⟩⟧
  have hvert : D.halfVertices M ≤ Nat.card {x : A // Corner x ∧ Outer x} +
      Nat.card {c : Q // Pure c} :=
    card_le_card_add_card_pure w atCorner (fun v => by
      obtain ⟨⟨d, hd⟩, rfl⟩ := Quotient.exists_rep v
      exact ⟨⟨⟨⟨d, 0⟩, hd⟩, rfl⟩, rfl⟩) fun x hx ho => by
        obtain ⟨hy, hv⟩ := hstep x hx ho
        exact ⟨hy, Quotient.sound (show C.vertexSetoid _ _ from Setoid.symm' _ hv)⟩
  -- the orbits
  obtain ⟨hk₁, hk₂⟩ : Nat.card (Quotient J) ≤ Nat.card {x : A // ¬ Corner x ∧ Outer x} ∧
      Nat.card (Quotient J) ≤ Nat.card {c : Q // Mixed c} := card_sup_le_of_reach a b hreach
  have hk₀ : 1 ≤ Nat.card (Quotient J) := by
    obtain ⟨u, hu⟩ := hne
    have : Nonempty (Quotient J) := ⟨⟦⟨⟨u, 0⟩, (hZ u hu).2.2⟩⟧⟩
    exact Nat.card_pos
  -- the cycle of the circle
  have hcirc : ∃ c : Q, ¬ Pure c ∧ ¬ Mixed c := by
    obtain ⟨u, hu⟩ := hne
    let x : A := ⟨⟨u, 0⟩, (hZ u hu).2.2⟩
    have hon := corner_pow_of_circle (C := C) (D := D) (Z := Z) w hstep
      hw_outer (fun z hz => (hZ z hz).1) (fun z hz => (hZ z hz).2.1)
      (fun z hz y => hZ' z hz _ (hAS y)) (x := x) rfl hu
    refine ⟨⟦x⟧, fun hp => (hp x rfl).2 (hZ u hu).1, fun ⟨y, e, hy⟩ => hy ?_⟩
    obtain ⟨n, rfl⟩ := (Quotient.exact e : w.SameCycle y x).symm.exists_nat_pow_eq
    exact hon n
  have hQ : Nat.card {c : Q // Pure c} + Nat.card {c : Q // Mixed c} + 1 ≤ Nat.card Q :=
    card_pure_add_card_mixed_lt w Corner Outer hcirc
  -- the count
  obtain ⟨g, hg⟩ := Perm.exists_genus a b
  have hfixed : ∀ x : A, b x = x ↔ Outer x := fun x => by
    refine ⟨fun e hf => ?_, fun hf => dif_neg hf⟩
    have e' := congrArg (fun z : A => z.1.1) e
    rw [show (b x).1.1 = (D.mateGap x.1).1 from congrArg (fun z : A => z.1.1) (dif_pos hf),
      fst_mateGap] at e'
    exact boundaryMate_ne (hS.not_glued _ (hAS x)) e'
  have hE := two_mul_card_cycles_eq_add_fixed hbb
  rw [Nat.card_congr (Equiv.subtypeEquivRight hfixed)] at hE
  have hends : D.halfEdgeEnds M = Nat.card A + Nat.card {x : A // Outer x} := by
    rw [halfEdgeEnds]
    exact congrArg (_ + ·) (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun x : Place D.count => D.halfColour M x = true)
      fun x => C.kind (C.flip x.1) ≠ .glued).symm)
  have hF : D.halfFaces M = Nat.card (Quotient (Perm.SameCycle.setoid a)) := by
    rw [halfFaces, faceSetoid_eq, card_cycles_subtypePerm]
  have hO : Nat.card {x : A // Outer x} = Nat.card {x : A // Corner x ∧ Outer x} +
      Nat.card {x : A // ¬ Corner x ∧ Outer x} :=
    (card_subtype_split Outer Corner).trans (congrArg₂ (· + ·)
      (Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_comm))
      (Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)))
  change Nat.card (Quotient (Perm.SameCycle.setoid a)) + Nat.card (Quotient
    (Perm.SameCycle.setoid b)) + Nat.card Q + 2 * g = Nat.card A + 2 * Nat.card (Quotient J) at hg
  omega

end IsSheetHalf

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
