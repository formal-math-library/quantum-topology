/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Diagram.TuraevGenus.Bracket
import Canon.Lemmas.Diagram.CableCircles
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.Diagram.RotationDiagram
import Canon.Lemmas.LinkPoly.PeriodicBracket
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# State sums of a free cyclic covering of codes of prime power order

The symmetry of a cyclic covering of order `q` is free when only the multiples of `q` fix a
crossing.  For `q = p ^ e` a state that is not symmetric has an orbit whose size is a positive
power of `p`, so modulo `p` only the states lifted from the quotient count.  If a lifted state has,
modulo `m`, as many circles less one as `q` times the state below has, plus `r`, then the bracket
is `δ ^ r` times the `q`th power of the bracket below modulo `p` and `δ ^ m - 1`.

## Main results

* `StandardForms.PeriodicCongruence.dvd_of_deckCrossing_iterate`: a covering that lies over a
  rotation of order `q` of the diagram is free.
* `StandardForms.PeriodicCongruence.writhe_eq`: the writhe is multiplied by `q`.
* `StandardForms.PeriodicCongruence.sum_state`: an invariant sum over the states modulo `p`.
* `StandardForms.PeriodicCongruence.unitCircleBracket_sub_mul_pow_mem`: the bracket.
* `StandardForms.PeriodicCongruence.jones_sub_mul_pow_mem`: the Jones polynomial.
-/

open Diagram LaurentPolynomial

namespace StandardForms.PeriodicCongruence

/-- Modulo a prime `p`, the sum of an invariant function over a finite type with a permutation of
order dividing a power of `p` is the sum over the fixed points. -/
theorem sum_eq_sum_fixed_of_pow {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    {p e : ℕ} [Fact p.Prime] (hR : (p : R) = 0) {σ : Equiv.Perm α} (hσ : σ ^ p ^ e = 1)
    (f : α → R) (hf : ∀ a, f (σ a) = f a) : ∑ a, f a = ∑ a with σ a = a, f a := by
  classical
  have key : ∀ v : R, ((Finset.card {a | f a = v} : ℕ) : R) =
      (Finset.card {a | f a = v ∧ σ a = a} : ℕ) := by
    intro v
    set τ : Equiv.Perm {a // f a = v} := σ.subtypePerm fun a => by rw [hf] with hτdef
    have hτ : τ ^ p ^ e = 1 := by
      rw [Equiv.Perm.subtypePerm_pow]
      ext a
      simp [hσ]
    have e2 : τ.supportᶜ.card = Finset.card {a | f a = v ∧ σ a = a} := by
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1
      ext a
      simp [hτdef, and_comm]
    have h := Equiv.Perm.card_compl_support_modEq hτ
    rw [Fintype.card_subtype, e2] at h
    rw [← Nat.mod_add_div (Finset.card {a | f a = v}) p,
      ← Nat.mod_add_div (Finset.card {a | f a = v ∧ σ a = a}) p, ← h]
    simp [hR]
  rw [Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ.image f)
      (fun a _ => Finset.mem_image_of_mem f (Finset.mem_univ a)),
    ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ.image f)
      (fun a _ => Finset.mem_image_of_mem f (Finset.mem_univ a))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, Finset.filter_filter,
    Finset.sum_congr rfl (g := fun _ => v) fun a (ha : a ∈ Finset.univ.filter fun a => f a = v) =>
      (Finset.mem_filter.1 ha).2,
    Finset.sum_congr rfl (g := fun _ => v) fun a
      (ha : a ∈ Finset.univ.filter fun a => f a = v ∧ σ a = a) => (Finset.mem_filter.1 ha).2.1,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, key]

variable {D D' : PD} {p e q : ℕ} (C : PD.CyclicCover D D' q)

/-- A covering that lies over a rotation of exact order `q` of a diagram off the origin is free. -/
theorem dvd_of_deckCrossing_iterate {k : ℕ} {E : PlaneDiagram k} {comp : D.Dart → Fin k}
    {par : D.Dart → ℝ} {R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ q) (hR : ∀ x, planeToComplex (R x) = ζ * planeToComplex x)
    (h0 : ∀ i t, E i t ≠ 0)
    (hdeck : ∀ d, R (E (comp ((C.deck d).1, 0)) (par ((C.deck d).1, 0))) =
      E (comp (d.1, 0)) (par (d.1, 0)))
    (c : D.Crossing) (j : ℕ) (h : C.deckCrossing^[j] c = c) : q ∣ j := by
  have key : ∀ j : ℕ, ζ ^ j * planeToComplex
      (E (comp (C.deckCrossing^[j] c, 0)) (par (C.deckCrossing^[j] c, 0))) =
        planeToComplex (E (comp (c, 0)) (par (c, 0))) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ, mul_assoc, ← hR]
      exact (congrArg (fun x => ζ ^ j * planeToComplex x)
        (hdeck (C.deckCrossing^[j] c, 0))).trans ih
  have hne : planeToComplex (E (comp (c, 0)) (par (c, 0))) ≠ 0 := fun e =>
    h0 _ _ (planeToComplex_injective (e.trans (map_zero _).symm))
  have hj := key j
  rw [h] at hj
  exact (hζ.pow_eq_one_iff_dvd j).1 (mul_right_cancel₀ hne (hj.trans (one_mul _).symm))

/-- Every crossing below has `q` crossings above if the symmetry is free. -/
theorem card_crossing_fibre (hq0 : 0 < q) (hfree : ∀ c k, C.deckCrossing^[k] c = c → q ∣ k)
    (c' : D'.Crossing) : (Finset.univ.filter fun c => C.crossing c = c').card = q := by
  obtain ⟨c₀, rfl⟩ := C.crossing_surjective c'
  have hper : Function.IsPeriodicPt C.deckCrossing q c₀ := C.deckCrossing_iterate c₀
  have hm : Function.minimalPeriod C.deckCrossing c₀ = q :=
    Nat.dvd_antisymm hper.minimalPeriod_dvd
      (hfree c₀ _ (Function.isPeriodicPt_minimalPeriod _ _))
  have h : (Finset.univ.filter fun c => C.crossing c = C.crossing c₀) =
      (Finset.range q).image fun k => C.deckCrossing^[k] c₀ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hc
      obtain ⟨k, rfl⟩ := C.exists_crossing_iterate hc.symm
      exact ⟨k % q, Nat.mod_lt _ hq0, hper.iterate_mod_apply k⟩
    · rintro ⟨k, -, rfl⟩
      exact StateCircles.apply_iterate C.crossing_deckCrossing k c₀
  rw [h, Finset.card_image_of_injOn, Finset.card_range]
  exact fun a ha b hb hab => Function.iterate_injOn_Iio_minimalPeriod
    (hm.symm ▸ Finset.mem_range.1 ha) (hm.symm ▸ Finset.mem_range.1 hb) hab

/-- A sum over the crossings of a function read downstairs is `q` times the sum downstairs. -/
theorem sum_crossing (hq0 : 0 < q) (hfree : ∀ c k, C.deckCrossing^[k] c = c → q ∣ k)
    {M : Type*} [AddCommMonoid M] (f : D'.Crossing → M) :
    ∑ c, f (C.crossing c) = q • ∑ c', f c' := by
  rw [← Finset.sum_fiberwise (g := C.crossing), Finset.smul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_congr rfl fun c hc => congrArg f (Finset.mem_filter.1 hc).2, Finset.sum_const,
    card_crossing_fibre C hq0 hfree]

/-- A sum over the darts of a function read downstairs is `q` times the sum downstairs. -/
theorem sum_proj (hq0 : 0 < q) (hfree : ∀ c k, C.deckCrossing^[k] c = c → q ∣ k)
    {M : Type*} [AddCommMonoid M] (f : D'.Dart → M) :
    ∑ d, f (C.proj d) = q • ∑ d', f d' := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← sum_crossing C hq0 hfree fun c' => ∑ i, f (c', i)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl fun i _ => congrArg f (C.proj_eq c i)]
  exact Equiv.sum_comp (Equiv.addLeft (C.proj (c, 0)).2) fun i => f (C.crossing c, i)

/-- Counting crossings above is `q` times counting below. -/
theorem card_filter_crossing (hq0 : 0 < q) (hfree : ∀ c k, C.deckCrossing^[k] c = c → q ∣ k)
    (P : D'.Crossing → Prop) [DecidablePred P] :
    (Finset.univ.filter fun c => P (C.crossing c)).card = q * (Finset.univ.filter P).card := by
  rw [Finset.card_filter, Finset.card_filter,
    sum_crossing C hq0 hfree fun c' => if P c' then 1 else 0, smul_eq_mul]

include C in
/-- The cover has `q` times as many crossings. -/
theorem numCrossings_eq (hq0 : 0 < q) (hfree : ∀ c k, C.deckCrossing^[k] c = c → q ∣ k) :
    D.numCrossings = q * D'.numCrossings := by
  simpa using card_filter_crossing C hq0 hfree fun _ => True

/-- The writhe is multiplied by `q`. -/
theorem writhe_eq (hq0 : 0 < q) (hfree : ∀ c k, C.deckCrossing^[k] c = c → q ∣ k)
    (o : D.Orientation) (o' : D'.Orientation) (ho : ∀ d, o'.out (C.proj d) = o.out d) :
    D.writhe o = q * D'.writhe o' := by
  simp only [PD.writhe, C.sign_eq o o' ho, sum_crossing C hq0 hfree (D'.sign o'), nsmul_eq_mul]

/-- The deck map on crossings is bijective. -/
theorem deckCrossing_bijective (hq0 : 0 < q) : Function.Bijective C.deckCrossing :=
  Finite.injective_iff_bijective.1 fun a c h => by
    obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, (Nat.sub_add_cancel hq0).symm⟩
    have e : ∀ x, C.deckCrossing^[k] (C.deckCrossing x) = x := fun x => by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hk, C.deckCrossing_iterate]
    rw [← e a, ← e c, h]

/-- Moved states have as many circles. -/
theorem numCircles_comp_deckCrossing (hq0 : 0 < q) (s : D.State) :
    D.numCircles (s ∘ C.deckCrossing) = D.numCircles s := by
  have hinj : Function.Injective C.deck := by
    intro a c h
    have e : ∀ x, C.deck^[q - 1] (C.deck x) = x := fun x => by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hq0,
        C.deck_iterate]
    rw [← e a, ← e c, h]
  rw [PD.numCircles_eq, PD.numCircles_eq, StateCircles.numCircles_eq_of_equiv
    (Equiv.ofBijective C.deck (Finite.injective_iff_bijective.1 hinj)) C.deck_edge]
  rintro ⟨c, i⟩
  show C.deck _ = D.smooth s (C.deck _)
  have h : D.isOver (C.deck (c, i)) = D.isOver (c, i) := by
    rw [← C.proj_isOver, C.proj_deck, C.proj_isOver]
  unfold PD.smooth
  rw [h, C.deck_fst, Function.comp_apply]
  split <;> rw [C.deck_eq, C.deck_eq c i]
  · rw [add_assoc]
  · rw [add_sub_assoc]

/-- Moved states have as many crossings of each kind. -/
theorem card_filter_comp_deckCrossing (hq0 : 0 < q) (s : D.State) (b : Bool) :
    (Finset.univ.filter fun c => (s ∘ C.deckCrossing) c = b).card =
      (Finset.univ.filter fun c => s c = b).card :=
  Finset.card_equiv (Equiv.ofBijective _ (deckCrossing_bijective C hq0)) fun c => by simp

/-- In a ring in which `p` vanishes, an invariant function of the states of a covering of order
a power of `p` sums to its sum over the lifted states. -/
theorem sum_state {R : Type*} [CommRing R] (hp : p.Prime) (hq : q = p ^ e) (hR : (p : R) = 0)
    (f : D.State → R) (hf : ∀ s, f (s ∘ C.deckCrossing) = f s) :
    ∑ s, f s = ∑ s', f (s' ∘ C.crossing) := by
  classical
  subst hq
  have : Fact p.Prime := ⟨hp⟩
  let σ := Equiv.ofBijective _ (deckCrossing_bijective C (pow_pos hp.pos e))
  let τ : Equiv.Perm D.State :=
    ⟨fun s => s ∘ σ, fun s => s ∘ σ.symm, fun s => by funext c; simp,
      fun s => by funext c; simp⟩
  have hτk : ∀ k s, (τ ^ k) s = s ∘ C.deckCrossing^[k] := fun k => by
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ]
      rfl
  have hτ : τ ^ p ^ e = 1 := Equiv.ext fun s => (hτk _ s).trans
    (funext fun c => congrArg s (C.deckCrossing_iterate c))
  rw [sum_eq_sum_fixed_of_pow hR hτ f hf]
  symm
  refine Finset.sum_bij (fun s' _ => s' ∘ C.crossing) (fun s' _ => ?_) ?_ (fun s hs => ?_)
    fun _ _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      funext fun c => congrArg s' (C.crossing_deckCrossing c)⟩
  · exact fun a _ b _ hab => C.crossing_surjective.injective_comp_right hab
  · have hs' : ∀ c, s (C.deckCrossing c) = s c := congrFun (Finset.mem_filter.1 hs).2
    refine ⟨fun c' => s (C.crossing_surjective c').choose, Finset.mem_univ _,
      funext fun c => ?_⟩
    obtain ⟨k, hk⟩ := C.exists_crossing_iterate
      (C.crossing_surjective (C.crossing c)).choose_spec.symm
    show s _ = s c
    rw [← hk]
    exact StateCircles.apply_iterate hs' k c

/-- A power of a sum, the exponent a power of a prime that vanishes in the ring. -/
theorem sum_pow_eq {R ι : Type*} [CommRing R] [Fintype ι] (hp : p.Prime) (hR : (p : R) = 0)
    (f : ι → R) (e : ℕ) : (∑ i, f i) ^ p ^ e = ∑ i, f i ^ p ^ e := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  have : Fact p.Prime := ⟨hp⟩
  have := (CharP.charP_iff_prime_eq_zero hp).2 hR
  exact sum_pow_char_pow p e _ f

/-- Where `p` vanishes and `δ ^ m = 1`, the Jones sum of the cover is `δ ^ r` times the `q`th
power of that below. -/
theorem jonesAt_eq_mul_pow {R : Type*} [CommRing R] (hp : p.Prime) (hq : q = p ^ e)
    (hfree : ∀ c k, C.deckCrossing^[k] c = c → q ∣ k) (hR : (p : R) = 0) (x : Rˣ)
    (o : D.Orientation) (o' : D'.Orientation) (ho : ∀ d, o'.out (C.proj d) = o.out d) {m r : ℕ}
    (hδ : (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ m = 1)
    (hm : ∀ s, D.numCircles (s ∘ C.crossing) - 1 ≡ q * (D'.numCircles s - 1) + r [MOD m]) :
    LinkPoly.jonesAt x D o =
      (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ r * LinkPoly.jonesAt x D' o' ^ q := by
  subst hq
  have hq0 := pow_pos hp.pos e
  simp only [LinkPoly.jonesAt, C.sign_eq o o' ho, numCrossings_eq C hq0 hfree,
    card_filter_crossing C hq0 hfree fun c' => D'.sign o' c' = 1,
    card_filter_crossing C hq0 hfree fun c' => D'.sign o' c' = -1, mul_pow, sum_pow_eq hp hR]
  rw [sum_state C hp rfl hR _ fun s => by
    rw [card_filter_comp_deckCrossing C hq0, numCircles_comp_deckCrossing C hq0]]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Function.comp_apply, card_filter_crossing C hq0 hfree fun c' => s c' = true]
  rw [PD.CyclicCover.pow_congr hδ (hm s), pow_add]
  simp only [← pow_mul, mul_comm (p ^ e)]
  ring

/-- In the ideal generated by `p` and `δ ^ m - 1`, `δ = -A ^ 2 - A ^ (-2)`, lies the difference of
the bracket of the cover and `δ ^ r` times the `q`th power of that below. -/
theorem unitCircleBracket_sub_mul_pow_mem (hp : p.Prime) (hq : q = p ^ e)
    (hfree : ∀ c k, C.deckCrossing^[k] c = c → q ∣ k) {m r : ℕ}
    (hm : ∀ s, D.numCircles (s ∘ C.crossing) - 1 ≡ q * (D'.numCircles s - 1) + r [MOD m]) :
    LinkPoly.unitCircleBracket D - (-T 2 - T (-2)) ^ r * LinkPoly.unitCircleBracket D' ^ q ∈
      Ideal.span {(p : ℤ[T;T⁻¹]), (-T 2 - T (-2)) ^ m - 1} := by
  subst hq
  have hq0 := pow_pos hp.pos e
  set I := Ideal.span {(p : ℤ[T;T⁻¹]), (-T 2 - T (-2)) ^ m - 1}
  let π := Ideal.Quotient.mk I
  have hR : (p : ℤ[T;T⁻¹] ⧸ I) = 0 := by
    rw [← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert _ _))
  have hδ : π (-T 2 - T (-2)) ^ m = 1 := by
    rw [← map_pow, ← map_one π]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  rw [← Ideal.Quotient.eq]
  change π _ = π _
  simp only [LinkPoly.unitCircleBracket, map_pow, map_sum, map_mul, sum_pow_eq hp hR]
  rw [sum_state C hp rfl hR _ fun s => by
    rw [card_filter_comp_deckCrossing C hq0, card_filter_comp_deckCrossing C hq0,
      numCircles_comp_deckCrossing C hq0], Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Function.comp_apply, card_filter_crossing C hq0 hfree fun c' => s c' = false,
    card_filter_crossing C hq0 hfree fun c' => s c' = true, mul_pow]
  rw [PD.CyclicCover.pow_congr hδ (hm s), pow_add, ← pow_mul, mul_comm (D'.numCircles s - 1),
    ← map_pow π (T _), T_pow, mul_left_comm (π (-T 2 - T (-2)) ^ r)]
  push_cast
  ring_nf

/-- In the ideal generated by `p` and `δ ^ m - 1`, `δ = -t ^ (1 / 2) - t ^ (-1 / 2)`, lies the
difference of the Jones polynomial of the cover and `δ ^ r` times the `q`th power of that below. -/
theorem jones_sub_mul_pow_mem (hp : p.Prime) (hq : q = p ^ e)
    (hfree : ∀ c k, C.deckCrossing^[k] c = c → q ∣ k)
    (o : D.Orientation) (o' : D'.Orientation) (ho : ∀ d, o'.out (C.proj d) = o.out d) {m r : ℕ}
    (hm : ∀ s, D.numCircles (s ∘ C.crossing) - 1 ≡ q * (D'.numCircles s - 1) + r [MOD m]) :
    LinkPoly.jones D o - (-T 1 - T (-1)) ^ r * LinkPoly.jones D' o' ^ q ∈
      Ideal.span {(p : ℤ[T;T⁻¹]), (-T 1 - T (-1)) ^ m - 1} := by
  set I := Ideal.span {(p : ℤ[T;T⁻¹]), (-T 1 - T (-1)) ^ m - 1}
  let π := Ideal.Quotient.mk I
  have hR : (p : ℤ[T;T⁻¹] ⧸ I) = 0 := by
    rw [← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert _ _))
  set u : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 1).unit
  have h1 : (u : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have h2 : ((u⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [h1, ← T_add]
    exact T_zero
  have hval : -((Units.map (π : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹] ⧸ I) u : (ℤ[T;T⁻¹] ⧸ I)ˣ) : ℤ[T;T⁻¹] ⧸ I) -
      (((Units.map (π : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹] ⧸ I) u)⁻¹ : (ℤ[T;T⁻¹] ⧸ I)ˣ) : ℤ[T;T⁻¹] ⧸ I) =
      π (-T 1 - T (-1)) := by
    rw [← map_inv, Units.coe_map, Units.coe_map, MonoidHom.coe_coe, h1, h2, map_sub, map_neg]
  rw [← Ideal.Quotient.eq]
  change π _ = π _
  rw [map_mul, map_pow, map_pow, ← hval]
  unfold LinkPoly.jones
  rw [LinkPoly.map_jonesAt, LinkPoly.map_jonesAt]
  refine jonesAt_eq_mul_pow C hp hq hfree hR _ o o' ho (m := m) ?_ hm
  rw [hval, ← map_pow, ← map_one π]
  exact Ideal.Quotient.eq.2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

end StandardForms.PeriodicCongruence
