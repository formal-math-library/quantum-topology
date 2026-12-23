/-
An untouched closed run in a trivial side bounds a disc of untouched faces.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PlanarSubdisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.SideExits
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SideMap

/-!
# Discs bounded by untouched runs

Let a disc cross the marks at most three times, and let untouched edges of its trivial side have
an even number of ends at every vertex without a mark in the side. The marks then join their odd
vertices, so with some untouched marked edges they bound a set of faces away from the disc. A
least disc of faces among them has one of the given edges in its frontier, as no marks make a
circle in the side, and it has one type, if the types of faces change along marks alone.

## Main results

* `PatternedComplex.Pattern.IsColouring.exists_markWeight`: marks that join two vertices.
* `PatternedComplex.Pattern.IsTrivialSide.exists_runWeight`: the run completed by marks.
* `PatternedComplex.Pattern.IsTrivialSide.exists_frontier_mem_run`,
  `PatternedComplex.Pattern.type_of_least`: the frontier and the type of a least disc.
* `PatternedComplex.Pattern.IsTrivialSide.exists_rimDisc`: the least disc.
-/

namespace NormalSurfaces.Knottedness

open Equiv

/-- A set of a finite permutation and its changes: they are even in number round every cycle. -/
theorem even_card_cycle_changes {X : Type*} [Finite X] (f : Perm X) (p : X → Prop) (x : X) :
    Even (Nat.card {y // f.SameCycle x y ∧ ¬ (p y ↔ p (f y))}) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let g : X → ZMod 2 := fun y => if p y then 1 else 0
  have hg : ∀ y, (if p y ↔ p (f y) then (0 : ZMod 2) else 1) = g y + g (f y) := fun y => by
    by_cases h : p y <;> by_cases h' : p (f y) <;>
      simp [g, h, h', CharTwo.add_self_eq_zero]
  let S : Finset X := Finset.univ.filter fun y => f.SameCycle x y
  have hS : ∑ y ∈ S, g (f y) = ∑ y ∈ S, g y :=
    Finset.sum_equiv f (fun y => by simp [S, Perm.sameCycle_apply_right]) fun _ _ => rfl
  have h0 : ∑ y ∈ S, (if p y ↔ p (f y) then (0 : ZMod 2) else 1) = 0 := by
    rw [Finset.sum_congr rfl fun y _ => hg y, Finset.sum_add_distrib, hS,
      CharTwo.add_self_eq_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_one,
    ZMod.natCast_eq_zero_iff_even] at h0
  convert h0 using 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext y
  simp [S]

/-- A set of faces with allowed frontier has a component beside which lies a disc of faces with
allowed frontier. -/
theorem exists_faceDisc_inside {X : Type*} [Fintype X] {a b : Perm X} (hbb : ∀ x, b (b x) = x)
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y)
    {Al : X → Prop} (hAl : ∀ x, Al x → Al (b x)) {K : X → Prop} (hKa : ∀ x, K (a x) ↔ K x)
    (hKf : ∀ x, K x → ¬ K (b x) → Al x) {z x₀ : X} (hKz : ¬ K z) (hx₀ : K x₀) :
    ∃ S : Finset X, (S.Nonempty ∧ (∀ x, a x ∈ S ↔ x ∈ S) ∧ z ∉ S ∧
      (∀ x y, (x ∈ S ↔ y ∈ S) → faceJoinSetoid a b (· ∈ S) x y) ∧
      ∀ x ∈ S, b x ∉ S → Al x) ∧ ((∀ x ∈ S, faceJoinSetoid a b K x₀ x) ∨
        ∀ x ∈ S, ¬ faceJoinSetoid a b K x₀ x) ∧ ∀ x ∈ S, b x ∉ S →
          (faceJoinSetoid a b K x₀ x ↔ ¬ faceJoinSetoid a b K x₀ (b x)) := by
  classical
  have hin : ∀ x, faceJoinSetoid a b K x₀ x → K x := fun x h =>
    (eq_of_faceJoinSetoid (f := K) h fun u hu =>
      ⟨propext (hKa u), fun hu' => propext (hu'.trans hu.symm)⟩).mp hx₀
  have hTa : ∀ x, faceJoinSetoid a b K x₀ (a x) ↔ faceJoinSetoid a b K x₀ x := fun x =>
    have h : faceJoinSetoid a b K x (a x) := Relation.EqvGen.rel _ _ ⟨(hKa x).symm, .inl rfl⟩
    ⟨fun h' => Setoid.trans' _ h' (Setoid.symm' _ h), fun h' => Setoid.trans' _ h' h⟩
  have hmem : ∀ x y, faceJoinSetoid a b K x y →
      (faceJoinSetoid a b K x₀ x ↔ faceJoinSetoid a b K x₀ y) := fun x y h =>
    ⟨fun h' => Setoid.trans' _ h' h, fun h' => Setoid.trans' _ h' (Setoid.symm' _ h)⟩
  have hTT : ∀ x y, faceJoinSetoid a b K x₀ x → faceJoinSetoid a b K x₀ y →
      faceJoinSetoid a b (faceJoinSetoid a b K x₀) x y := by
    intro x y hx hy
    have key : ∀ u v, faceJoinSetoid a b K u v →
        faceJoinSetoid a b (faceJoinSetoid a b K x₀) u v := fun u v h => by
      induction h with
      | rel u v h => exact Relation.EqvGen.rel _ _ ⟨hmem u v (Relation.EqvGen.rel _ _ h), h.2⟩
      | refl => exact Setoid.refl' _ _
      | symm _ _ _ ih => exact Setoid.symm' _ ih
      | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
    exact key x y (Setoid.trans' _ (Setoid.symm' _ hx) hy)
  have hedge : ∀ x, faceJoinSetoid a b K x₀ x → ¬ faceJoinSetoid a b K x₀ (b x) →
      ¬ K (b x) := fun x hx hbx h => hbx (Setoid.trans' _ hx
    (Relation.EqvGen.rel _ _ ⟨iff_of_true (hin x hx) h, .inr rfl⟩))
  obtain ⟨H, hHa, ⟨x₁, hx₁⟩, hHz, hHj, hHf, hside⟩ := exists_faceDisc hbb hconn hTa hTT
    (x₀ := x₀) (Setoid.refl' _ _) (y₀ := z) fun h => hKz (hin z h)
  have hmemS : ∀ x, x ∈ Finset.univ.filter H ↔ H x := fun x => by simp
  refine ⟨Finset.univ.filter H, ⟨⟨x₁, (hmemS _).2 hx₁⟩, fun x => by simpa using hHa x,
    by simpa using hHz, fun x y h => ?_, fun x hx hbx => ?_⟩, ?_, fun x hx hbx => ?_⟩
  · have e : (· ∈ Finset.univ.filter H) = H := funext fun x => propext (hmemS x)
    rw [e]
    exact hHj x y (by simpa only [hmemS] using h)
  · rw [hmemS] at hx hbx
    have h := hHf x hx hbx
    by_cases hxT : faceJoinSetoid a b K x₀ x
    · exact hKf x (hin x hxT) (hedge x hxT (h.1 hxT))
    · have hbT : faceJoinSetoid a b K x₀ (b x) := not_not.1 fun h' => hxT (h.2 h')
      have := hAl _ (hKf _ (hin _ hbT) (hedge _ hbT (by rwa [hbb])))
      rwa [hbb] at this
  · exact hside.imp (fun h x hx => h x ((hmemS x).1 hx)) fun h x hx => h x ((hmemS x).1 hx)
  · rw [hmemS] at hx hbx
    exact hHf x hx hbx

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} {L : C.Pattern} {col : Place L.count → Bool}

/-- **Marks joining two vertices**: marked edges off the surface whose ends are two given tails,
up to pairs at each vertex. -/
theorem IsColouring.exists_markWeight (hc : L.IsColouring col) (hsep : C.HasSeparateCaps)
    {d e : Fin C.size} (h : L.markJoinSetoid col d e) :
    ∃ w : Fin C.size → ZMod 2, (∀ x, w (C.boundaryMate x) = w x) ∧
      (∀ x, w x ≠ 0 → L.IsMarkedTail col x ∧ L.count x = 0) ∧
      ∀ f : Fin C.size → ZMod 2, (∀ x y, C.vertexSetoid x y → f x = f y) →
        ∑ x, f x * w x = f d + f e := by
  classical
  induction h with
  | rel x y h =>
    obtain ⟨hx, -, hv | ⟨h0, rfl⟩⟩ := h
    · exact ⟨0, fun _ => rfl, fun _ hz => absurd rfl hz,
        fun f hf => by simp [hf x y hv, CharTwo.add_self_eq_zero]⟩
    · have hne : C.boundaryMate x ≠ x := boundaryMate_ne (by rw [hx.2.1]; decide)
      let S : Finset (Fin C.size) := {x, C.boundaryMate x}
      refine ⟨fun z => if z ∈ S then 1 else 0, fun z => ?_, fun z hz => ?_, fun f _ => ?_⟩
      · refine if_congr ?_ rfl rfl
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Equiv.apply_eq_iff_eq]
        constructor
        · rintro (h' | h')
          · exact Or.inr (by rw [← h', boundaryMate_boundaryMate])
          · exact Or.inl h'
        · rintro (h' | h')
          · exact Or.inr h'
          · exact Or.inl (by rw [h', boundaryMate_boundaryMate])
      · have hz' : z ∈ S := of_not_not fun h' => hz (if_neg h')
        rcases Finset.mem_insert.1 hz' with rfl | hz'
        · exact ⟨hx, h0⟩
        · rw [Finset.mem_singleton.1 hz', L.count_boundaryMate]
          exact ⟨hc.isMarkedTail_boundaryMate hsep hx h0, h0⟩
      · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, S,
          Finset.sum_pair hne.symm]
  | refl x =>
    exact ⟨0, fun _ => rfl, fun _ hz => absurd rfl hz,
      fun f _ => by simp [CharTwo.add_self_eq_zero]⟩
  | symm x y _ ih =>
    obtain ⟨w, h1, h2, h3⟩ := ih
    exact ⟨w, h1, h2, fun f hf => by rw [h3 f hf, add_comm]⟩
  | trans x y z _ _ ih ih' =>
    obtain ⟨w, h1, h2, h3⟩ := ih
    obtain ⟨w', h1', h2', h3'⟩ := ih'
    refine ⟨w + w', fun u => by simp [h1, h1'], fun u hu => ?_, fun f hf => ?_⟩
    · by_cases hw : w u = 0
      · exact h2' u (by simpa [hw] using hu)
      · exact h2 u hw
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h3 f hf, h3' f hf]
      linear_combination CharTwo.add_self_eq_zero (f y)

open scoped Classical in
/-- **A closed run and marks.** With marks joining its odd vertices a run of edges makes values
on the edges that sum to zero round every vertex. -/
theorem IsTrivialSide.exists_runWeight (ht : L.IsTrivialSide col) (hsep : C.HasSeparateCaps)
    (hclosed : C.HasClosedMarks) (hcr : L.crossings ≤ 3) {R : Finset (Fin C.size)}
    (hR : ∀ d ∈ R, C.kind d = .lake ∧ col ⟨d, 0⟩ = true ∧ L.count d = 0 ∧ C.boundaryMate d ∈ R)
    (hRm : ∀ d ∈ R, C.mark d = false)
    (hodd : ∀ d ∈ R, (∀ e, C.vertexSetoid d e → ¬ L.IsMarkedTail col e) →
      Even (Nat.card {e // e ∈ R ∧ C.vertexSetoid d e})) :
    ∃ w : Fin C.size → ZMod 2, (∀ x, w (C.boundaryMate x) = w x) ∧
      (∀ x, w x ≠ 0 → x ∈ R ∨ L.IsMarkedTail col x ∧ L.count x = 0) ∧
      (∀ x ∈ R, w x = 1) ∧
      ∀ f : Fin C.size → ZMod 2, (∀ x y, C.vertexSetoid x y → f x = f y) →
        ∑ x, f x * w x = 0 := by
  have hc := ht.isColouring
  let one : Fin C.size → ZMod 2 := fun x => if x ∈ R then 1 else 0
  have hone : ∀ x, one (C.boundaryMate x) = one x := fun x =>
    if_congr ⟨fun h => boundaryMate_boundaryMate x ▸ (hR _ h).2.2.2,
      fun h => (hR x h).2.2.2⟩ rfl rfl
  let R' := R.filter fun d => ∃ e, C.vertexSetoid d e ∧ L.IsMarkedTail col e
  let R'' := R.filter fun d => ¬ ∃ e, C.vertexSetoid d e ∧ L.IsMarkedTail col e
  have heven : Even R.card := by
    have h : ∑ x ∈ R, (1 : ZMod 2) = 0 := Finset.sum_involution (fun x _ => C.boundaryMate x)
      (fun _ _ => CharTwo.add_self_eq_zero 1)
      (fun x hx _ => boundaryMate_ne (by rw [(hR x hx).1]; decide))
      (fun x hx => (hR x hx).2.2.2) fun x _ => boundaryMate_boundaryMate x
    rwa [Finset.sum_const, nsmul_one, ZMod.natCast_eq_zero_iff_even] at h
  have hunmarked : ∀ f : Fin C.size → ZMod 2, (∀ x y, C.vertexSetoid x y → f x = f y) →
      ∑ x ∈ R'', f x = 0 := by
    intro f hf
    rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk C.vertexSetoid)
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    refine Finset.sum_eq_zero fun q hq => ?_
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hdR, hdm⟩ := Finset.mem_filter.1 hd
    rw [Finset.sum_congr rfl fun x hx => hf x d (Quotient.exact (Finset.mem_filter.1 hx).2),
      Finset.sum_const, nsmul_eq_mul]
    have h := hodd d hdR fun e he hm => hdm ⟨e, he, hm⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    have e : (R''.filter fun x => Quotient.mk C.vertexSetoid x = Quotient.mk _ d) =
        Finset.univ.filter fun x => x ∈ R ∧ C.vertexSetoid d x := by
      ext x
      simp only [R'', Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.1.1, Setoid.symm' _ (Quotient.exact h.2)⟩, fun h => ⟨⟨h.1, fun ⟨m, hm,
        hm'⟩ => hdm ⟨m, Setoid.trans' _ h.2 hm, hm'⟩⟩, Quotient.sound (Setoid.symm' _ h.2)⟩⟩
    rw [e, ZMod.natCast_eq_zero_iff_even.2 h, zero_mul]
  have hsum : ∀ f : Fin C.size → ZMod 2, ∑ x, f x * one x = ∑ x ∈ R', f x + ∑ x ∈ R'', f x :=
    fun f => by
      rw [Finset.sum_filter_add_sum_filter_not]
      simp [one, Finset.sum_ite_mem]
  rcases R'.eq_empty_or_nonempty with h | ⟨d₀, hd₀⟩
  · refine ⟨one, hone, fun x hx => .inl (of_not_not fun h' => hx (if_neg h')),
      fun x hx => if_pos hx, fun f hf => ?_⟩
    rw [hsum, hunmarked f hf, h, Finset.sum_empty, add_zero]
  obtain ⟨-, m₀, -, hm₀⟩ := Finset.mem_filter.1 hd₀
  have hjoin : ∀ d : R', ∃ w : Fin C.size → ZMod 2, (∀ x, w (C.boundaryMate x) = w x) ∧
      (∀ x, w x ≠ 0 → L.IsMarkedTail col x ∧ L.count x = 0) ∧
      ∀ f : Fin C.size → ZMod 2, (∀ x y, C.vertexSetoid x y → f x = f y) →
        ∑ x, f x * w x = f d.1 + f m₀ := by
    rintro ⟨d, hd⟩
    obtain ⟨-, m, hdm, hm⟩ := Finset.mem_filter.1 hd
    obtain ⟨w, h1, h2, h3⟩ :=
      hc.exists_markWeight hsep (ht.markJoinSetoid_of_crossings hsep hclosed hcr hm hm₀)
    exact ⟨w, h1, h2, fun f hf => by rw [h3 f hf, hf d m hdm]⟩
  choose W hW1 hW2 hW3 using hjoin
  refine ⟨one + ∑ d, W d, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun f hf => ?_⟩
  · simp [hone, hW1]
  · by_cases h : x ∈ R
    · exact .inl h
    · refine .inr ?_
      simp only [Pi.add_apply, one, if_neg h, zero_add, Finset.sum_apply] at hx
      obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact hW2 d x hd
  · simp only [Pi.add_apply, one, if_pos hx, Finset.sum_apply]
    rw [Finset.sum_eq_zero fun d _ => of_not_not fun h => by
      simpa [hRm x hx] using (hW2 d x h).1.1, add_zero]
  · simp only [Pi.add_apply, Finset.sum_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun d _ => hW3 d f hf, hsum, hunmarked f hf,
      add_zero, Finset.sum_add_distrib, Finset.sum_coe_sort R' f, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have h'' : R''.card + R'.card = R.card := by
      rw [add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hR'' : (R''.card : ZMod 2) = 0 := by
      simpa using hunmarked (fun _ => 1) fun _ _ _ => rfl
    have hRc : (R.card : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.2 heven
    rw [← h'', Nat.cast_add, hR'', zero_add] at hRc
    rw [hRc, zero_mul, add_zero, CharTwo.add_self_eq_zero]

variable {a b : Perm {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}}

/-- **Faces cut off along untouched edges are untouched**: they avoid the vertex of the points. -/
theorem eq_zero_of_frontier (ha : ∀ x, (a x).1 = L.nextGap x.1)
    (hb : ∀ x, (b x).1 = L.mateGap x.1)
    (hvert : ∀ x y, x.1.2.1 = 0 →
      ((a * b).SameCycle x y ↔ y.1.2.1 = 0 ∧ C.vertexSetoid x.1.1 y.1.1))
    {z : {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}} (hz : z.1.2.1 ≠ 0)
    (hzcap : ∀ x, x.1.2.1 ≠ 0 → (a * b).SameCycle z x)
    {K : {x : Place L.count // C.kind x.1 = .lake ∧ col x = true} → Prop}
    (hKa : ∀ x, K (a x) ↔ K x) (hKf : ∀ x, K x → ¬ K (b x) → L.count x.1.1 = 0) (hKz : ¬ K z)
    {x : {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}} (hx : K x) :
    x.1.2.1 = 0 ∧ L.count x.1.1 = 0 := by
  have hbb : ∀ x, b (b x) = x := fun x => Subtype.ext <| by rw [hb, hb, L.mateGap_mateGap]
  let X := {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}
  have hstep : ∀ x : X, x.1.2.1 ≠ 0 → (K (b x) ↔ K x) := fun x hx => by
    have hnot : ¬ L.count x.1.1 = 0 := fun h => hx (by have := x.1.2.2; omega)
    refine ⟨fun h => by_contra fun h' => ?_, fun h => by_contra fun h' => hnot (hKf x h h')⟩
    have h0 := hKf (b x) h (by rwa [hbb])
    rw [hb, fst_mateGap, L.count_boundaryMate] at h0
    exact hnot h0
  have hout : ∀ x : X, x.1.2.1 ≠ 0 → ¬ K x := fun x hx => by
    suffices h : ∀ n : ℕ, ¬ K (((a * b) ^ n) z) ∧ (((a * b) ^ n) z).1.2.1 ≠ 0 by
      obtain ⟨n, rfl⟩ := (hzcap x hx).exists_nat_pow_eq
      exact (h n).1
    intro n
    induction n with
    | zero => exact ⟨hKz, hz⟩
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      refine ⟨?_, fun h => ih.2 ?_⟩
      · rw [Perm.mul_apply, hKa, hstep _ ih.2]
        exact ih.1
      · exact ((hvert _ _ h).1 (Perm.SameCycle.symm ⟨1, by simp⟩)).1
  have h0 : x.1.2.1 = 0 := by_contra fun h => hout x h hx
  refine ⟨h0, by_contra fun h => hout (a x) ?_ ((hKa x).2 hx)⟩
  rw [ha, nextGap, dif_pos (by omega)]
  simp [Point.place]

/-- A value on the darts that sums to zero round every vertex does so round the vertices of the
faces. -/
theorem sum_faceWeight_eq_zero
    (hvert : ∀ x y, x.1.2.1 = 0 →
      ((a * b).SameCycle x y ↔ y.1.2.1 = 0 ∧ C.vertexSetoid x.1.1 y.1.1))
    {w : Fin C.size → ZMod 2}
    (hlake : ∀ x, w x ≠ 0 → C.kind x = .lake ∧ col ⟨x, 0⟩ = true ∧ L.count x = 0)
    (hwv : ∀ f : Fin C.size → ZMod 2, (∀ x y, C.vertexSetoid x y → f x = f y) →
      ∑ x, f x * w x = 0)
    {f : {x : Place L.count // C.kind x.1 = .lake ∧ col x = true} → ZMod 2}
    (hf : ∀ x, f ((a * b) x) = f x) :
    ∑ x : {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}, f x * w x.1.1 = 0 := by
  classical
  let X := {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}
  let F : Fin C.size → ZMod 2 := fun d =>
    if h : ∃ x : X, x.1.2.1 = 0 ∧ C.vertexSetoid x.1.1 d then f h.choose else 0
  have hfv : ∀ x y : X, x.1.2.1 = 0 → y.1.2.1 = 0 → C.vertexSetoid x.1.1 y.1.1 → f x = f y :=
    fun x y hx hy h => (Perm.sameCycle_setoid_le_of_step (a * b) (Setoid.ker f)
      (fun u => (hf u).symm) ((hvert x y hx).2 ⟨hy, h⟩) :)
  have hF : ∀ x : X, x.1.2.1 = 0 → F x.1.1 = f x := fun x hx => by
    have h : ∃ y : X, y.1.2.1 = 0 ∧ C.vertexSetoid y.1.1 x.1.1 := ⟨x, hx, Setoid.refl' _ _⟩
    simp only [F, dif_pos h]
    exact hfv _ _ h.choose_spec.1 hx h.choose_spec.2
  refine Eq.trans ?_ (hwv F fun x y h => ?_)
  · refine Finset.sum_bij_ne_zero (fun x _ _ => x.1.1) (fun _ _ _ => Finset.mem_univ _)
      (fun x _ hx y _ hy e => ?_) (fun d _ hd => ?_) fun x _ hx => ?_
    · have h0 : L.count x.1.1 = 0 := (hlake _ (right_ne_zero_of_mul hx)).2.2
      have h0' : L.count y.1.1 = 0 := (hlake _ (right_ne_zero_of_mul hy)).2.2
      exact Subtype.ext (Place.ext_val e (by have := x.1.2.2; have := y.1.2.2; omega))
    · obtain ⟨hk, hcol, h0⟩ := hlake d (right_ne_zero_of_mul hd)
      refine ⟨⟨⟨d, 0⟩, hk, hcol⟩, Finset.mem_univ _, ?_, rfl⟩
      rwa [← hF ⟨⟨d, 0⟩, hk, hcol⟩ rfl]
    · have h0 : L.count x.1.1 = 0 := (hlake _ (right_ne_zero_of_mul hx)).2.2
      rw [hF x (by have := x.1.2.2; omega)]
  · simp only [F]
    by_cases h' : ∃ u : X, u.1.2.1 = 0 ∧ C.vertexSetoid u.1.1 x
    · have h'' : ∃ u : X, u.1.2.1 = 0 ∧ C.vertexSetoid u.1.1 y :=
        h'.imp fun u hu => ⟨hu.1, Setoid.trans' _ hu.2 h⟩
      rw [dif_pos h', dif_pos h'']
      exact hfv _ _ h'.choose_spec.1 h''.choose_spec.1
        (Setoid.trans' _ h'.choose_spec.2 (Setoid.trans' _ h
          (Setoid.symm' _ h''.choose_spec.2)))
    · rw [dif_neg h', dif_neg fun h'' => h' (h''.imp fun u hu =>
        ⟨hu.1, Setoid.trans' _ hu.2 (Setoid.symm' _ h)⟩)]

/-- A least disc of faces with frontier in the run and the marks has frontier in the run, as the
marks make no circle. -/
theorem IsTrivialSide.exists_frontier_mem_run (ht : L.IsTrivialSide col)
    (hb : ∀ x, (b x).1 = L.mateGap x.1)
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y)
    (hvert : ∀ x y, x.1.2.1 = 0 →
      ((a * b).SameCycle x y ↔ y.1.2.1 = 0 ∧ C.vertexSetoid x.1.1 y.1.1))
    {R : Finset (Fin C.size)}
    {S : Finset {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}}
    {z : {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}}
    (hSa : ∀ x, a x ∈ S ↔ x ∈ S) (hSz : z ∉ S)
    (hSaway : ∀ x ∈ S, x.1.2.1 = 0 ∧ L.count x.1.1 = 0)
    (hSne : S.Nonempty)
    (hSf : ∀ x ∈ S, b x ∉ S → L.count x.1.1 = 0 ∧ (C.mark x.1.1 = true ∨ x.1.1 ∈ R)) :
    ∃ x ∈ S, b x ∉ S ∧ x.1.1 ∈ R := by
  classical
  let X := {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}
  have hbb : ∀ x, b (b x) = x := fun x => Subtype.ext <| by rw [hb, hb, L.mateGap_mateGap]
  have hzero : ∀ x : X, x.1.2.1 = 0 → x.1 = ⟨x.1.1, 0⟩ := fun x h => Place.ext_val rfl h
  have hbzero : ∀ x : X, x.1.2.1 = 0 → L.count x.1.1 = 0 →
      (b x).1.2.1 = 0 ∧ (b x).1.1 = C.boundaryMate x.1.1 := fun x _ h' =>
    ⟨by rw [hb, val_mateGap]; omega, by rw [hb, fst_mateGap]⟩
  by_contra hno
  push Not at hno
  let A : Set (Fin C.size) :=
    {d | ∃ x : X, x.1.2.1 = 0 ∧ x.1.1 = d ∧ ¬ (x ∈ S ↔ b x ∈ S)}
  have hA : ∀ x : X, ¬ (x ∈ S ↔ b x ∈ S) → L.count x.1.1 = 0 ∧ C.mark x.1.1 = true := by
    intro x hx
    by_cases hxS : x ∈ S
    · have hbx : b x ∉ S := fun h => hx (iff_of_true hxS h)
      obtain ⟨h0, h | h⟩ := hSf x hxS hbx
      exacts [⟨h0, h⟩, absurd h (hno x hxS hbx)]
    · have hbx : b x ∈ S := of_not_not fun h => hx (iff_of_false hxS h)
      obtain ⟨h0, h⟩ := hSf (b x) hbx (by rwa [hbb])
      obtain h := h.resolve_right (hno _ hbx (by rwa [hbb]))
      have e : (b x).1.1 = C.boundaryMate x.1.1 := by rw [hb, fst_mateGap]
      rw [e, L.count_boundaryMate] at h0
      rw [e, mark_boundaryMate] at h
      exact ⟨h0, h⟩
  have hempty := ht.no_circle A (fun d hd => ?_) fun d hd => ?_
  · obtain ⟨x, hx, hbx⟩ : ∃ x, x ∈ S ∧ b x ∉ S := by
      by_contra h
      push Not at h
      obtain ⟨u, hu⟩ := hSne
      exact hSz ((eq_of_forall_apply hconn (f := (· ∈ S)) (fun v => propext (hSa v))
        (fun v => propext ⟨fun hv => by simpa only [hbb] using h _ hv, h v⟩) u z).mp hu)
    have : x.1.1 ∈ A := ⟨x, (hSaway x hx).1, rfl, fun e => hbx (e.1 hx)⟩
    rw [hempty] at this
    exact this
  · obtain ⟨x, hx, rfl, hxS⟩ := hd
    obtain ⟨h0, hm⟩ := hA x hxS
    obtain ⟨hb0, hb1⟩ := hbzero x hx h0
    refine ⟨⟨hm, x.2.1, ?_⟩, h0, _, ⟨b x, hb0, hb1, fun e => hxS (by rwa [hbb, iff_comm] at e)⟩,
      boundaryMate_ne (by rw [x.2.1]; decide), ?_⟩
    · rw [← hzero x hx]
      exact x.2.2
    · refine Setoid.trans' _ (L.gapSetoid_boundaryMate (by rw [x.2.1]; decide) 0) ?_
      rw [show (⟨C.boundaryMate x.1.1, 0⟩ : Place L.count) =
        ⟨C.boundaryMate x.1.1, ⟨L.count x.1.1 - (0 : Fin (L.count x.1.1 + 1)).1,
          by rw [L.count_boundaryMate]; omega⟩⟩ from Place.ext_val rfl (by simp [h0])]
  · obtain ⟨x, hx, rfl, -⟩ := hd
    refine (congrArg Even ?_).mp (even_card_cycle_changes (a * b) (· ∈ S) x)
    refine Nat.card_eq_of_bijective (fun y => ⟨y.1.1.1,
      ⟨y.1, ((hvert x y.1 hx).1 y.2.1).1, rfl, fun e => y.2.2 ?_⟩,
      ((hvert x y.1 hx).1 y.2.1).2⟩) ⟨fun y y' e => ?_, ?_⟩
    · rw [Perm.mul_apply, hSa]
      exact e
    · refine Subtype.ext (Subtype.ext (Place.ext_val (congrArg Subtype.val e) ?_))
      exact ((hvert x y.1 hx).1 y.2.1).1.trans ((hvert x y'.1 hx).1 y'.2.1).1.symm
    · rintro ⟨e, ⟨y, hy, rfl, hyS⟩, hv⟩
      refine ⟨⟨y, (hvert x y hx).2 ⟨hy, hv⟩, fun h => hyS ?_⟩, rfl⟩
      rwa [Perm.mul_apply, hSa] at h

/-- A least disc of faces has one type, when the types change along the marks alone. -/
theorem type_of_least (ha : ∀ x, (a x).1 = L.nextGap x.1) (hb : ∀ x, (b x).1 = L.mateGap x.1)
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y)
    {S : Finset {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}}
    {z : {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}}
    (hSa : ∀ x, a x ∈ S ↔ x ∈ S) (hSz : z ∉ S)
    (hSaway : ∀ x ∈ S, x.1.2.1 = 0 ∧ L.count x.1.1 = 0)
    (hSj : ∀ x y, (x ∈ S ↔ y ∈ S) → faceJoinSetoid a b (· ∈ S) x y)
    {Al : {x : Place L.count // C.kind x.1 = .lake ∧ col x = true} → Prop}
    (hAl : ∀ x, Al x → Al (b x))
    (hAlmark : ∀ x, L.count x.1.1 = 0 → C.mark x.1.1 = true → Al x)
    (hSf : ∀ x ∈ S, b x ∉ S → Al x)
    (hmin : ∀ S' : Finset {x : Place L.count // C.kind x.1 = .lake ∧ col x = true},
      (S'.Nonempty ∧ (∀ x, a x ∈ S' ↔ x ∈ S') ∧ z ∉ S' ∧
        (∀ x y, (x ∈ S' ↔ y ∈ S') → faceJoinSetoid a b (· ∈ S') x y) ∧
        ∀ x ∈ S', b x ∉ S' → Al x) → S.card ≤ S'.card)
    {T : Fin C.size → Prop} (hT : ∀ d, T (C.next d) ↔ T d)
    (hTmark : ∀ d, C.kind d = .lake → L.count d = 0 → T d → ¬ T (C.boundaryMate d) →
      C.mark d = true)
    {x₀ : {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}} (hx₀ : x₀ ∈ S)
    (hTx₀ : T x₀.1.1) : ∀ x ∈ S, T x.1.1 := by
  classical
  let X := {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}
  have hbb : ∀ x, b (b x) = x := fun x => Subtype.ext <| by rw [hb, hb, L.mateGap_mateGap]
  have hbzero : ∀ x : X, x.1.2.1 = 0 → L.count x.1.1 = 0 →
      (b x).1.2.1 = 0 ∧ (b x).1.1 = C.boundaryMate x.1.1 := fun x _ h' =>
    ⟨by rw [hb, val_mateGap]; omega, by rw [hb, fst_mateGap]⟩
  have hTnext : ∀ x ∈ S, (T (a x).1.1 ↔ T x.1.1) := fun x hx => by
    obtain ⟨h0, hcnt⟩ := hSaway x hx
    rw [ha, nextGap, dif_neg (by omega)]
    exact hT _
  let K : X → Prop := fun x => x ∈ S ∧ T x.1.1
  have hKa : ∀ x, K (a x) ↔ K x := fun x =>
    ⟨fun h => have hx := (hSa x).1 h.1; ⟨hx, (hTnext x hx).1 h.2⟩,
      fun h => ⟨(hSa x).2 h.1, (hTnext x h.1).2 h.2⟩⟩
  have hKz : ¬ K z := fun h => hSz h.1
  obtain ⟨S', hS', hside, hf'⟩ := exists_faceDisc_inside (Al := Al) hbb hconn hAl hKa
    (fun x hx hbx => by
      by_cases hbS : b x ∈ S
      · obtain ⟨h0, hcnt⟩ := hSaway x hx.1
        exact hAlmark x hcnt (hTmark _ x.2.1 hcnt hx.2 fun h => hbx ⟨hbS, by
          rwa [(hbzero x h0 hcnt).2]⟩)
      · exact hSf x hx.1 hbS) hKz (x₀ := x₀) ⟨hx₀, hTx₀⟩
  have hKS : ∀ x, faceJoinSetoid a b K x₀ x → K x := fun x h =>
    (eq_of_faceJoinSetoid (f := K) h fun u hu =>
      ⟨propext (hKa u), fun hu' => propext (hu'.trans hu.symm)⟩).mp ⟨hx₀, hTx₀⟩
  have hsub : S' ⊆ S := fun x hx => by
    by_contra hxS
    have h : (x ∈ S') = (z ∈ S') := eq_of_faceJoinSetoid (f := (· ∈ S'))
      (hSj x z (iff_of_false hxS hSz)) fun u hu => by
        have huS : u ∉ S := fun h => hxS (hu.1 h)
        refine ⟨propext (hS'.2.1 u), fun hbu => ?_⟩
        have hbuS : b u ∉ S := fun h => hxS (hbu.1 h)
        have hout : ∀ v : X, v ∉ S → ¬ faceJoinSetoid a b K x₀ v := fun v hv h =>
          hv (hKS v h).1
        refine propext ⟨fun h => by_contra fun h' => ?_, fun h => by_contra fun h' => ?_⟩
        · have := hf' (b u) h (by rwa [hbb])
          rw [hbb] at this
          exact hout _ hbuS (this.2 (hout _ huS))
        · exact hout _ huS ((hf' u h h').2 (hout _ hbuS))
    exact hS'.2.2.1 (h.mp hx)
  have heq : S' = S :=
    Finset.eq_of_subset_of_card_le hsub (hmin S' hS')
  subst heq
  rcases hside with h | h
  · exact fun x hx => (hKS x (h x hx)).2
  · exact absurd (Setoid.refl' _ x₀) (h x₀ hx₀)

/-- **A disc of untouched faces beside an untouched closed run.** Among the discs of faces away
from the surface with frontier in the run and in the marks, a least one has frontier in the run
and faces of one type. -/
theorem IsTrivialSide.exists_rimDisc (ht : L.IsTrivialSide col) (hsep : C.HasSeparateCaps)
    (hclosed : C.HasClosedMarks) (hcr : L.crossings ≤ 3) (ha : ∀ x, (a x).1 = L.nextGap x.1)
    (hb : ∀ x, (b x).1 = L.mateGap x.1) (hne : ∀ x, b x ≠ x)
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y)
    (hplanar : Nat.card (Quotient (Perm.SameCycle.setoid b)) + 2 ≤
      Nat.card (Quotient (Perm.SameCycle.setoid (a * b))) +
        Nat.card (Quotient (Perm.SameCycle.setoid a)))
    (hvert : ∀ x y, x.1.2.1 = 0 →
      ((a * b).SameCycle x y ↔ y.1.2.1 = 0 ∧ C.vertexSetoid x.1.1 y.1.1))
    (hcap : ∃ z, z.1.2.1 ≠ 0 ∧ ∀ x, x.1.2.1 ≠ 0 → (a * b).SameCycle z x)
    {R : Finset (Fin C.size)}
    (hR : ∀ d ∈ R, C.kind d = .lake ∧ col ⟨d, 0⟩ = true ∧ L.count d = 0 ∧ C.boundaryMate d ∈ R)
    (hRne : R.Nonempty) (hRm : ∀ d ∈ R, C.mark d = false)
    (hodd : ∀ d ∈ R, (∀ e, C.vertexSetoid d e → ¬ L.IsMarkedTail col e) →
      Even (Nat.card {e // e ∈ R ∧ C.vertexSetoid d e}))
    {T : Fin C.size → Prop} (hT : ∀ d, T (C.next d) ↔ T d) (hTR : ∀ d ∈ R, T d)
    (hTmark : ∀ d, C.kind d = .lake → L.count d = 0 → T d → ¬ T (C.boundaryMate d) →
      C.mark d = true) :
    ∃ H : {x : Place L.count // C.kind x.1 = .lake ∧ col x = true} → Prop,
      (∀ x, H (a x) ↔ H x) ∧ (∀ x y, (H x ↔ H y) → faceJoinSetoid a b H x y) ∧
      (∃ y, ¬ H y) ∧ (∀ x, H x → x.1.2.1 = 0 ∧ L.count x.1.1 = 0 ∧ T x.1.1) ∧
      (∀ x, H x → ¬ H (b x) → C.mark x.1.1 = true ∨ x.1.1 ∈ R) ∧
      ∃ x, H x ∧ ¬ H (b x) ∧ x.1.1 ∈ R := by
  classical
  let X := {x : Place L.count // C.kind x.1 = .lake ∧ col x = true}
  have hc := ht.isColouring
  have hbb : ∀ x, b (b x) = x := fun x => Subtype.ext <| by rw [hb, hb, L.mateGap_mateGap]
  -- where the frontier may run
  let Al : X → Prop := fun x =>
    L.count x.1.1 = 0 ∧ (C.mark x.1.1 = true ∨ x.1.1 ∈ R)
  have hAl : ∀ x, Al x → Al (b x) := by
    rintro x ⟨h0, h⟩
    have e : (b x).1.1 = C.boundaryMate x.1.1 := by rw [hb, fst_mateGap]
    refine ⟨by rw [e, L.count_boundaryMate, h0], ?_⟩
    rw [e, mark_boundaryMate]
    exact h.imp id fun h => (hR _ h).2.2.2
  obtain ⟨z, hz, hzcap⟩ := hcap
  obtain ⟨w, hwb, hws, hwR, hwv⟩ := ht.exists_runWeight hsep hclosed hcr hR hRm hodd
  have hlake : ∀ x, w x ≠ 0 → C.kind x = .lake ∧ col ⟨x, 0⟩ = true ∧ L.count x = 0 := fun x hx =>
    (hws x hx).elim (fun h => ⟨(hR x h).1, (hR x h).2.1, (hR x h).2.2.1⟩)
      fun h => ⟨h.1.2.1, h.1.2.2, h.2⟩
  -- the faces on one side
  let W' : X → ZMod 2 := fun x => w x.1.1
  obtain ⟨c, hca, hcw⟩ := exists_faceValue_of_planar hbb hne hconn hplanar (w := W')
    (fun x => by
      simp only [W', show (b x).1.1 = C.boundaryMate x.1.1 by rw [hb, fst_mateGap], hwb])
    fun f hf => sum_faceWeight_eq_zero hvert hlake hwv hf
  -- discs of faces bounded by the run and the marks
  let Fam : Finset X → Prop := fun S => S.Nonempty ∧ (∀ x, a x ∈ S ↔ x ∈ S) ∧ z ∉ S ∧
    (∀ x y, (x ∈ S ↔ y ∈ S) → faceJoinSetoid a b (· ∈ S) x y) ∧
    ∀ x ∈ S, b x ∉ S → Al x
  have hinside := fun (K : X → Prop) (hKa : ∀ x, K (a x) ↔ K x) (hKz : ¬ K z)
      (hKf : ∀ x, K x → ¬ K (b x) → Al x) (x₀ : X) (hx₀ : K x₀) =>
    exists_faceDisc_inside hbb hconn hAl hKa hKf hKz hx₀
  obtain ⟨S₀, hS₀⟩ : ∃ S, Fam S := by
    obtain ⟨d, hd⟩ : ∃ d : Fin C.size, w d ≠ 0 := by
      by_contra h
      push Not at h
      obtain ⟨d, hd⟩ := hRne
      exact one_ne_zero ((hwR d hd).symm.trans (h d))
    obtain ⟨hk, hcol, h0⟩ := hlake d hd
    let x : X := ⟨⟨d, 0⟩, hk, hcol⟩
    have hjump : c x + c (b x) ≠ 0 := by
      rw [← hcw]
      exact hd
    have hTf : ∀ u, ¬ c u = c z → c (b u) = c z → Al u := fun u hu hu' => by
      have hw' : w u.1.1 ≠ 0 := fun e => hu <| by
        have h := hcw u
        simp only [W', e] at h
        rw [CharTwo.add_eq_zero.1 h.symm, hu']
      obtain ⟨hk', -, h0'⟩ := hlake _ hw'
      exact ⟨h0', (hws _ hw').elim .inr fun h => .inl h.1.1⟩
    obtain ⟨x₀, hx₀⟩ : ∃ u, ¬ c u = c z := by
      by_contra h
      push Not at h
      exact hjump (by rw [h x, h (b x), CharTwo.add_self_eq_zero])
    obtain ⟨S, hS, -⟩ := hinside (fun u => ¬ c u = c z) (fun u => by rw [hca]) (by simp)
      (fun u hu hu' => hTf u hu (not_not.1 hu')) x₀ hx₀
    exact ⟨S, hS⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image (Finset.univ.filter Fam) Finset.card
    ⟨S₀, by simpa using hS₀⟩
  obtain ⟨hSne, hSa, hSz, hSj, hSf⟩ := (Finset.mem_filter.1 hS).2
  have hSaway : ∀ x ∈ S, x.1.2.1 = 0 ∧ L.count x.1.1 = 0 := fun x hx =>
    eq_zero_of_frontier ha hb hvert hz hzcap (K := (· ∈ S)) hSa
      (fun u hu hu' => (hSf u hu hu').1) hSz hx
  -- a frontier edge of the run
  obtain ⟨x₀, hx₀, hbx₀, hx₀R⟩ :=
    ht.exists_frontier_mem_run hb hconn hvert hSa hSz hSaway hSne hSf
  -- one type
  have hTtrue := type_of_least ha hb hconn hSa hSz hSaway hSj hAl (fun _ h0 h => ⟨h0, .inl h⟩)
    hSf (fun S' hS' => hmin S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'⟩)) hT hTmark hx₀
    (hTR _ hx₀R)
  exact ⟨(· ∈ S), hSa, hSj, ⟨z, hSz⟩,
    fun x hx => ⟨(hSaway x hx).1, (hSaway x hx).2, hTtrue x hx⟩,
    fun x hx hbx => (hSf x hx hbx).2, x₀, hx₀, hbx₀, hx₀R⟩

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
