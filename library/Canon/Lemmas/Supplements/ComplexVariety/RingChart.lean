/-
Affine charts from rings of continuous rational functions.
-/
import Canon.Lemmas.Supplements.ComplexVariety.FiniteExtension
import Canon.Lemmas.FurtherNotions.WeightFiltration.Charts.Pair

/-!
# Affine charts from rings of continuous rational functions

A ring of continuous functions on an affine chart that contains the polynomials and consists of
functions that are rational on every irreducible component is finitely generated, and its generators
are the coordinates of an affine chart with the same points.

## Main definitions

* `Supplements.IsFunctionRing f U B`: the functions `B` form such a ring.

## Main results

* `Supplements.IsFunctionRing.isAlgebraicSet_elim`: the image of the chart stays algebraic when
  functions of the ring are added to the coordinates.
* `Supplements.IsFunctionRing.exists_isRegularChart`: the fractions of functions of the ring are
  the regular functions of an affine chart.
-/

open MvPolynomial FurtherNotions Set Topology

namespace Supplements

variable {M : Type} [TopologicalSpace M] {U : Set M} {n : ℕ} {f : M → Fin n → ℂ}

/-- A **ring of continuous rational functions** on a chart with the coordinates `f`: the functions
are continuous and on every component a quotient of two polynomials. -/
structure IsFunctionRing (f : M → Fin n → ℂ) (U : Set M) (B : Set (M → ℂ)) : Prop where
  continuousOn : ∀ b ∈ B, ContinuousOn b U
  exists_quotient : ∀ b ∈ B, ∀ P ∈ (vanishing f U).minimalPrimes,
    ∃ N Q : MvPolynomial (Fin n) ℂ, Q ∉ P ∧
      ∀ y ∈ component f U P, eval (f y) Q * b y = eval (f y) N
  eval_mem : ∀ p : MvPolynomial (Fin n) ℂ, (fun y => eval (f y) p) ∈ B
  add_mem : ∀ b ∈ B, ∀ b' ∈ B, (fun y => b y + b' y) ∈ B
  mul_mem : ∀ b ∈ B, ∀ b' ∈ B, (fun y => b y * b' y) ∈ B

namespace IsFunctionRing

variable {B : Set (M → ℂ)} (hB : IsFunctionRing f U B) {k : ℕ} {g : Fin k → M → ℂ}
  (hg : ∀ j, g j ∈ B)

include hB hg in
/-- Polynomials in the coordinates and in functions of the ring belong to the ring. -/
theorem eval_elim_mem (p : MvPolynomial (Fin n ⊕ Fin k) ℂ) :
    (fun y => eval (Sum.elim (f y) fun j => g j y) p) ∈ B := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hB.eval_mem (C a)
  | add p q hp hq => simpa using hB.add_mem _ hp _ hq
  | mul_X p i hp =>
    rcases i with i | j
    · simpa using hB.mul_mem _ hp _ (hB.eval_mem (X i))
    · simpa using hB.mul_mem _ hp _ (hg j)

include hB hg in
/-- A point at which every polynomial vanishes that vanishes on a component, in the coordinates and
functions of the ring, lies in the image of the component. -/
theorem mem_image_component (hf : IsEmbedding (U.domRestrict f))
    (ha : AffineVariety.IsAlgebraicSet (f '' U)) {P : Ideal (MvPolynomial (Fin n) ℂ)}
    (hP : P ∈ (vanishing f U).minimalPrimes) {w : Fin n ⊕ Fin k → ℂ}
    (hw : ∀ p, (∀ y ∈ component f U P, eval (Sum.elim (f y) fun j => g j y) p = 0) → eval w p = 0) :
    ∃ y ∈ component f U P, (Sum.elim (f y) fun j => g j y) = w := by
  have := hP.1.1
  choose N Q hQ hN using fun j => hB.exists_quotient (g j) (hg j) P hP
  have hQP : ∏ j, Q j ∉ P := fun h => by
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact hQ j hj
  let I : Set (MvPolynomial (Fin n ⊕ Fin k) ℂ) := rename .inl '' P ∪
    range fun j => rename .inl (Q j) * X (.inr j) - rename .inl (N j)
  let D : Set (Fin n ⊕ Fin k → ℂ) :=
    {u | (∀ q ∈ I, eval u q = 0) ∧ ∃ q ∈ ({rename .inl (∏ j, Q j)} : Set _), eval u q ≠ 0}
  have hD {u} (hu : u ∈ D) : ∃ y ∈ component f U P, (Sum.elim (f y) fun j => g j y) = u := by
    obtain ⟨hu, q, rfl, hq⟩ := hu
    obtain ⟨y, hy, hyu⟩ := exists_mem_component_eq ha hP.1.2 (x := u ∘ .inl) fun p hp => by
      rw [← eval_rename]
      exact hu _ (Or.inl ⟨p, hp, rfl⟩)
    refine ⟨y, hy, funext fun s => ?_⟩
    rcases s with i | j
    · exact congrFun hyu i
    · have h := hu _ (Or.inr ⟨j, rfl⟩)
      rw [eval_rename, ← hyu, map_prod, Finset.prod_ne_zero_iff] at hq
      rw [map_sub, map_mul, eval_rename, eval_rename, eval_X, ← hyu, sub_eq_zero, ← hN j y hy] at h
      exact (mul_left_cancel₀ (hq j (Finset.mem_univ j)) h).symm
  have hwD : w ∈ closure D := FurtherTheory.mem_closure_of_forall_eval_eq_zero fun p hp =>
    hw p fun y hy => eq_zero_of_forall_eval_ne_zero hf ha hP
      (hB.continuousOn _ (hB.eval_elim_mem hg p)) hQP (fun y hy hyQ => hp _ (by
        rintro _ (⟨p, hp, rfl⟩ | ⟨j, rfl⟩)
        · rw [eval_rename, Sum.elim_comp_inl, hy.2 p hp]
        · rw [map_sub, map_mul, eval_rename, eval_rename, eval_X, Sum.elim_comp_inl, Sum.elim_inr,
            hN j y hy, sub_self]) ⟨_, rfl, by rwa [eval_rename, Sum.elim_comp_inl]⟩) hy
  obtain ⟨y, hy, hyw⟩ := exists_mem_component_eq ha hP.1.2 (x := w ∘ .inl) fun p hp => by
    rw [← eval_rename]
    exact hw _ fun y hy => by rw [eval_rename, Sum.elim_comp_inl, hy.2 p hp]
  refine ⟨y, hy, funext fun s => ?_⟩
  rcases s with i | j
  · exact congrFun hyw i
  obtain ⟨g', hg', hgg'⟩ := exists_continuousOn_image hf (hB.continuousOn _ (hg j))
  have hc : ContinuousWithinAt (fun u : Fin n ⊕ Fin k → ℂ => g' (u ∘ .inl)) D w := by
    refine ContinuousWithinAt.comp (t := f '' U) (f := fun u : Fin n ⊕ Fin k → ℂ => u ∘ .inl)
      (hg' _ ⟨y, hy.1, hyw⟩) (by fun_prop : Continuous _).continuousWithinAt fun u hu => ?_
    obtain ⟨y, hy, rfl⟩ := hD hu
    exact ⟨y, hy.1, rfl⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 hwD
  have hj : g' (w ∘ .inl) = w (.inr j) := tendsto_nhds_unique hc
    ((continuous_apply (Sum.inr j)).continuousWithinAt.tendsto.congr' (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      obtain ⟨y, hy, rfl⟩ := hD hu
      exact (hgg' y hy.1).symm))
  rw [← hj, ← hyw, hgg' y hy.1, Sum.elim_inr]

include hB hg in
/-- With functions of the ring as further coordinates the image of the chart stays algebraic. -/
theorem isAlgebraicSet_elim (hf : IsEmbedding (U.domRestrict f))
    (ha : AffineVariety.IsAlgebraicSet (f '' U)) :
    AffineVariety.IsAlgebraicSet ((fun y => Sum.elim (f y) fun j => g j y) '' U) := by
  refine isAlgebraicSet_of_separating fun w hw => ?_
  have hfin := (vanishing f U).finite_minimalPrimes_of_isNoetherianRing
  have (P : (vanishing f U).minimalPrimes) : ∃ p : MvPolynomial (Fin n ⊕ Fin k) ℂ, eval w p ≠ 0 ∧
      ∀ y ∈ component f U P, eval (Sum.elim (f y) fun j => g j y) p = 0 := by
    by_contra! h
    obtain ⟨y, hy, hyw⟩ := hB.mem_image_component hg hf ha P.2 fun p hp => by_contra fun h0 => by
      obtain ⟨y, hy, hy0⟩ := h p h0
      exact hy0 (hp y hy)
    exact hw ⟨y, hy.1, hyw⟩
  choose p hpw hp using this
  have := hfin.fintype
  refine ⟨∏ P, p P, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun P _ => hpw P
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨P, hP, hyP⟩ := exists_mem_component (f := f) hy
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨P, hP⟩) (hp ⟨P, hP⟩ y hyP)

include hB in
/-- **Affine charts from function rings**: the fractions of functions of the ring have an affine
chart. -/
theorem exists_isRegularChart (hU : IsOpen U) (hf : IsEmbedding (U.domRestrict f))
    (ha : AffineVariety.IsAlgebraicSet (f '' U)) {R : (M → ℂ) → M → Prop}
    (hR : ∀ x ∈ U, ∀ z, R z x ↔ ∃ b ∈ B, ∃ q ∈ B, q x ≠ 0 ∧ ∀ y ∈ U, q y * z y = b y) :
    ∃ (m : ℕ) (f' : M → Fin m → ℂ), IsRegularChart R U f' := by
  obtain ⟨k, g, hg, hgen⟩ := exists_generators hf ha hB.continuousOn hB.exists_quotient
    (by simpa using hB.eval_mem 0) hB.add_mem fun c b hb => hB.mul_mem _ (hB.eval_mem c) b hb
  have hB' (b) (hb : b ∈ B) : ∃ p : MvPolynomial (Fin n ⊕ Fin k) ℂ, ∀ y ∈ U,
      b y = eval (Sum.elim (f y) fun j => g j y) p := by
    obtain ⟨c, hc⟩ := hgen b hb
    refine ⟨∑ j, rename .inl (c j) * X (.inr j), fun y hy => ?_⟩
    simp [hc y hy, eval_rename]
  refine ⟨_, _, WeightFiltration.isAffineChart_comp_equiv (Fintype.equivFin _).symm hU
    (f := fun y => Sum.elim (f y) fun j => g j y) ?_ (hB.isAlgebraicSet_elim hg hf ha)
    fun x hx z => (hR x hx z).trans ⟨?_, ?_⟩⟩
  · refine IsEmbedding.of_comp (g := fun u : Fin n ⊕ Fin k → ℂ => u ∘ .inl)
      (continuous_pi fun s => ?_) (by fun_prop) hf
    rcases s with i | j
    · exact (continuous_apply i).comp hf.continuous
    · exact continuousOn_iff_continuous_domRestrict.1 (hB.continuousOn _ (hg j))
  · rintro ⟨b, hb, q, hq, hqx, h⟩
    obtain ⟨p, hp⟩ := hB' b hb
    obtain ⟨p', hp'⟩ := hB' q hq
    exact ⟨p, p', hp' x hx ▸ hqx, fun y hy => by rw [← hp y hy, ← hp' y hy, h y hy]⟩
  · rintro ⟨p, q, hq, h⟩
    exact ⟨_, hB.eval_elim_mem hg p, _, hB.eval_elim_mem hg q, hq, h⟩

end IsFunctionRing

end Supplements
