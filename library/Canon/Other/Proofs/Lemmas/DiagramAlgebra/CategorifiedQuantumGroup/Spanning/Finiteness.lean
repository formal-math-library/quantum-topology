import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Closure
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Degree
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Laws
import Mathlib.Data.Set.Finite.List

/-!
# Finitely many diagrams in each degree

For a finite index set the diagrams of one degree between two sequences are spanned, modulo the
relations, by finitely many, and there are none of sufficiently negative degree. From the empty
sequence this follows from the spanning by arc diagrams; in general by bending the bottom up.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation SignedIndex
open GradedTwoQuiver hiding degree source target

variable (R P) [P.IsCyclic] (lam : X)

/-- In each degree the diagrams from `x` to `y` are spanned by finitely many modulo the relations,
and in sufficiently negative degrees all of them lie in the relations. -/
def FinitelySpanned (x y : SignedSequence I) : Prop :=
  (∃ N : ℤ, ∀ n < N,
    (quiver R).homogeneousDiagrams k lam x y n ≤ (presentation R P).relations lam x y) ∧
  ∀ n, ∃ S : Set ((quiver R).DiagramAlgebra k), S.Finite ∧
    (quiver R).homogeneousDiagrams k lam x y n ≤
      Submodule.span k S ⊔ (presentation R P).relations lam x y

variable (k) in
/-- A product of circles. -/
def circleProd (l : List (SignedIndex I × ℕ)) : (quiver R).DiagramAlgebra k :=
  (l.map fun p => circle k R p.1 p.2).prod

/-- The degree of a product of circles. -/
def circleProdDegree (l : List (SignedIndex I × ℕ)) : ℤ :=
  (l.map fun p => circleDegree R lam p.1 p.2).sum

lemma circleProd_mem_homogeneous (l : List (SignedIndex I × ℕ)) :
    circleProd k R l ∈
      (quiver R).homogeneousDiagrams k lam [] [] (circleProdDegree R lam l) := by
  induction l with
  | nil => exact one_mem_homogeneousDiagrams lam []
  | cons p l ih => exact mul_mem_homogeneousDiagrams (circle_mem_homogeneous lam p.1 p.2) ih rfl

omit [P.IsCyclic] in
/-- Products of circles reduce to products of circles of positive degree. -/
lemma circleProd_mem_span (l : List (SignedIndex I × ℕ)) :
    circleProd k R l ∈ Submodule.span k
        (circleProd k R '' {l' | (∀ p ∈ l', 0 < circleDegree R lam p.1 p.2) ∧
          circleProdDegree R lam l' = circleProdDegree R lam l}) ⊔
      (presentation R P).relations lam [] [] := by
  induction l with
  | nil => exact Submodule.mem_sup_left (Submodule.subset_span ⟨[], ⟨by simp, rfl⟩, rfl⟩)
  | cons p l ih =>
    have hl : circleProd k R l ∈ (quiver R).diagrams k [] [] :=
      homogeneousDiagrams_le _ _ _ _ (circleProd_mem_homogeneous R lam l)
    have e : circleProd k R (p :: l) = circle k R p.1 p.2 * circleProd k R l := by
      simp [circleProd]
    have ed : circleProdDegree R lam (p :: l) =
        circleDegree R lam p.1 p.2 + circleProdDegree R lam l := by simp [circleProdDegree]
    rw [e]
    rcases lt_trichotomy (circleDegree R lam p.1 p.2) 0 with h | h | h
    · exact Submodule.mem_sup_right
        (mul_mem_relations_right (circle_mem_relations_of_neg R P lam _ _ h) hl)
    · obtain ⟨c, hc⟩ := circle_congr_algebraMap R P lam _ _ h
      simp only [ed, h, zero_add]
      have h₁ := add_mem (Submodule.mem_sup_right
        (mul_mem_relations_right hc hl)) (Submodule.smul_mem _ c ih)
      simpa [sub_mul, Algebra.smul_def] using h₁
    · let f := LinearMap.mulLeft k (circle k R p.1 p.2)
      have h₁ : f (circleProd k R l) ∈ (Submodule.span k
          (circleProd k R '' {l' | (∀ q ∈ l', 0 < circleDegree R lam q.1 q.2) ∧
            circleProdDegree R lam l' = circleProdDegree R lam l}) ⊔
          (presentation R P).relations lam [] []).map f :=
        Submodule.mem_map_of_mem ih
      rw [Submodule.map_sup, Submodule.map_span] at h₁
      refine SetLike.le_def.1 (sup_le_sup (Submodule.span_mono ?_) ?_) h₁
      · rintro _ ⟨_, ⟨l', ⟨h₂, h₃⟩, rfl⟩, rfl⟩
        refine ⟨p :: l', ⟨?_, ?_⟩, by simp [f, circleProd]⟩
        · simpa [h] using h₂
        · simp only [circleProdDegree] at h₃
          simp [circleProdDegree, h₃]
      · rintro _ ⟨a, ha, rfl⟩
        exact mul_mem_relations_left
          (homogeneousDiagrams_le _ _ _ _ (circle_mem_homogeneous lam p.1 p.2)) ha

lemma length_le_circleProdDegree {l : List (SignedIndex I × ℕ)}
    (h : ∀ p ∈ l, 0 < circleDegree R lam p.1 p.2) :
    (l.length : ℤ) ≤ circleProdDegree R lam l ∧
      ∀ p ∈ l, circleDegree R lam p.1 p.2 ≤ circleProdDegree R lam l := by
  induction l with
  | nil => simp [circleProdDegree]
  | cons p l ih =>
    obtain ⟨h₁, h₂⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    simp only [circleProdDegree, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at *
    refine ⟨by omega, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · omega
    · have := h₂ q hq
      omega

instance [Finite I] : Finite (SignedIndex I) :=
  Finite.of_surjective (fun p : I ⊕ I => p.elim SignedIndex.pos SignedIndex.neg) fun s => by
    cases s with
    | pos i => exact ⟨.inl i, rfl⟩
    | neg i => exact ⟨.inr i, rfl⟩

lemma finite_circleDegree_le [Finite I] (n : ℤ) :
    {p : SignedIndex I × ℕ | circleDegree R lam p.1 p.2 ≤ n}.Finite := by
  classical
  have := Fintype.ofFinite (SignedIndex I)
  refine (Set.finite_univ.prod (Set.finite_Iic (n.natAbs +
    ∑ s : SignedIndex I, (R.coroot s.index lam).natAbs))).subset fun p hp => ⟨trivial, ?_⟩
  have h₁ := Finset.single_le_sum (f := fun s : SignedIndex I => (R.coroot s.index lam).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.1)
  have hd : (1 : ℤ) ≤ 2 * D.d p.1.index := by have := D.d_pos p.1.index; omega
  simp only [Set.mem_Iic]
  by_cases h : (p.2 : ℤ) + 1 - p.1.sign * R.coroot p.1.index lam ≤ 0
  · cases hs : p.1 <;> simp [hs, SignedIndex.sign, SignedIndex.index] at h h₁ ⊢ <;> omega
  · have h₂ : (p.2 : ℤ) + 1 - p.1.sign * R.coroot p.1.index lam ≤ n :=
      le_trans (le_mul_of_one_le_left (by omega) hd) hp
    cases hs : p.1 <;> simp [hs, SignedIndex.sign, SignedIndex.index] at h₂ h₁ ⊢ <;> omega

/-- The diagrams from the empty sequence to itself are spanned by products of circles. -/
lemma diagrams_nil_le :
    (quiver R).diagrams k [] [] ≤
      Submodule.span k (Set.range (circleProd k R)) ⊔ (presentation R P).relations lam [] [] := by
  intro a ha
  obtain ⟨m, hm⟩ := exists_mem_generated R P lam ha
  refine generated_le (fun j g _ hg => ?_) le_sup_right hm
  generalize hz : ([] : SignedSequence I) = z at hg
  cases hg with
  | insert s j' h => simp at hz
  | nil hb =>
    refine Submodule.mem_sup_left ?_
    have hb' : g ∈ Subalgebra.toSubmodule (circles k R) := hb
    rw [circles, Algebra.adjoin_eq_span] at hb'
    refine Submodule.span_mono ?_ hb'
    intro b hb
    obtain ⟨L, hL, rfl⟩ := Submonoid.exists_list_of_mem_closure hb
    clear hb' ha hm hb
    induction L with
    | nil => exact ⟨[], rfl⟩
    | cons b L ih =>
      obtain ⟨p, rfl⟩ := hL b List.mem_cons_self
      obtain ⟨l, hl⟩ := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
      exact ⟨p :: l, by simp [← hl, circleProd]⟩

/-- The closed diagrams of one degree are spanned by the products of circles of positive degree
that have that degree. -/
lemma homogeneousDiagrams_nil_le (n : ℤ) :
    (quiver R).homogeneousDiagrams k lam [] [] n ≤
      Submodule.span k (circleProd k R '' {l | (∀ p ∈ l, 0 < circleDegree R lam p.1 p.2) ∧
        circleProdDegree R lam l = n}) ⊔ (presentation R P).relations lam [] [] := by
  intro a ha
  have h := mem_map_homogeneousPart_sup_relations (S := presentation R P) relation_homogeneous
    (Submodule.span k (Set.range (circleProd k R))) ha
    (diagrams_nil_le R P lam (homogeneousDiagrams_le _ _ _ _ ha))
  refine SetLike.le_def.1 (sup_le ?_ le_sup_right) h
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
  rw [homogeneousPart_of_mem (circleProd_mem_homogeneous R lam l)]
  split
  case isFalse => exact zero_mem _
  case isTrue h => exact h ▸ circleProd_mem_span R P lam l

/-- A closed diagram of degree zero is a scalar modulo the relations. -/
lemma homogeneousDiagrams_nil_zero_le :
    (quiver R).homogeneousDiagrams k lam [] [] 0 ≤
      Submodule.span k {1} ⊔ (presentation R P).relations lam [] [] := by
  refine (homogeneousDiagrams_nil_le R P lam 0).trans
    (sup_le_sup_right (Submodule.span_mono ?_) _)
  rintro _ ⟨l, ⟨h₁, h₂⟩, rfl⟩
  obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by
    have := (length_le_circleProdDegree R lam h₁).1
    omega)
  rfl

/-- Circles give finitely many diagrams in each degree. -/
lemma finitelySpanned_nil [Finite I] : FinitelySpanned R P lam [] [] := by
  have key := homogeneousDiagrams_nil_le R P lam
  refine ⟨⟨0, fun n hn => (key n).trans (sup_le (Submodule.span_le.2 ?_) le_rfl)⟩,
    fun n => ⟨_, ?_, key n⟩⟩
  · rintro _ ⟨l, ⟨h₁, h₂⟩, rfl⟩
    have := (length_le_circleProdDegree R lam h₁).1
    omega
  · refine Set.Finite.image _ ?_
    have := (finite_circleDegree_le (R := R) lam n).to_subtype
    refine ((List.finite_length_le {p : SignedIndex I × ℕ | circleDegree R lam p.1 p.2 ≤ n}
      n.toNat).image fun l => l.map Subtype.val).subset ?_
    rintro l ⟨h₁, h₂⟩
    obtain ⟨h₃, h₄⟩ := length_le_circleProdDegree R lam h₁
    lift l to List {p : SignedIndex I × ℕ | circleDegree R lam p.1 p.2 ≤ n}
      using fun p hp => h₂ ▸ h₄ p hp
    rw [h₂] at h₃
    exact ⟨l, by simp at h₃ ⊢; omega, rfl⟩

/-- The ways to take an arc off a boundary. -/
abbrev ArcPosition (z : SignedSequence I) : Type _ :=
  {d : SignedSequence I × SignedIndex I × SignedSequence I × SignedSequence I //
    d.1 ++ [d.2.1] ++ d.2.2.1 ++ [d.2.1.swap] ++ d.2.2.2 = z}

lemma finite_arcPosition [Finite I] (z : SignedSequence I) : Finite (ArcPosition z) := by
  refine (((List.finite_length_le (SignedIndex I) z.length).prod (Set.finite_univ.prod
    ((List.finite_length_le (SignedIndex I) z.length).prod
      (List.finite_length_le (SignedIndex I) z.length)))).subset ?_).to_subtype
  rintro ⟨u, s, c, e⟩ h
  have := congrArg List.length h
  simp at this ⊢
  omega

/-- Diagrams from the empty sequence to a boundary are spanned by diagrams with an arc on top. -/
lemma diagrams_le_span_arc {z : SignedSequence I} (hz : z ≠ []) :
    (quiver R).diagrams k [] z ≤ Submodule.span k {g | ∃ d : ArcPosition z, ∃ j : ℕ,
        ∃ a ∈ (quiver R).diagrams k [] (d.1.1 ++ d.1.2.2.1 ++ d.1.2.2.2),
          g = a * arc k R d.1.1 d.1.2.1 d.1.2.2.1 d.1.2.2.2 j} ⊔
      (presentation R P).relations lam [] z := by
  intro a ha
  obtain ⟨m, hm⟩ := exists_mem_generated R P lam ha
  refine generated_le (fun i g _ hg => ?_) le_sup_right hm
  cases hg with
  | nil => exact absurd rfl hz
  | @insert u c e n g s j hg =>
    refine Submodule.mem_sup_left (Submodule.subset_span
      ⟨⟨(u, s, c, e), rfl⟩, j, g, ?_, rfl⟩)
    exact crossingLE_le_diagrams (hg.mem_crossingLE (R := R) (P := P) (lam := lam))

omit [P.IsCyclic] in
/-- The diagrams with a given arc on top are finitely spanned in each degree if the diagrams below
it are. -/
lemma exists_arc_finitelySpanned (u : SignedSequence I) (s : SignedIndex I)
    (c e : SignedSequence I) (h : FinitelySpanned R P lam [] (u ++ c ++ e)) :
    ∃ N : ℤ,
      (∀ n < N, ∀ (j : ℕ), ∀ a ∈ (quiver R).diagrams k [] (u ++ c ++ e),
        (quiver R).homogeneousPart k lam n (a * arc k R u s c e j) ∈
          (presentation R P).relations lam [] (u ++ [s] ++ c ++ [s.swap] ++ e)) ∧
      ∀ n, ∃ S : Set ((quiver R).DiagramAlgebra k), S.Finite ∧
        ∀ (j : ℕ), ∀ a ∈ (quiver R).diagrams k [] (u ++ c ++ e),
          (quiver R).homogeneousPart k lam n (a * arc k R u s c e j) ∈
            Submodule.span k S ⊔
              (presentation R P).relations lam [] (u ++ [s] ++ c ++ [s.swap] ++ e) := by
  obtain ⟨⟨N, hN⟩, hS⟩ := h
  choose S hSf hS using hS
  obtain ⟨d, hd⟩ := exists_arc_mem_homogeneous (k := k) (R := R) lam u s c e
  set p : ℤ := D.dot s.index s.index with hp
  have hp1 : 1 ≤ p := by have := D.d_pos s.index; simp [hp]; omega
  have hrel : ∀ (j : ℕ) {r}, r ∈ (presentation R P).relations lam [] (u ++ c ++ e) →
      r * arc k R u s c e j ∈
        (presentation R P).relations lam [] (u ++ [s] ++ c ++ [s.swap] ++ e) :=
    fun j _ hr => mul_mem_relations_right hr (homogeneousDiagrams_le _ _ _ _ (hd j))
  have hlow : ∀ n (j : ℕ), n - (d + j * p) < N →
      ∀ a ∈ (quiver R).diagrams k [] (u ++ c ++ e),
      (quiver R).homogeneousPart k lam n (a * arc k R u s c e j) ∈
        (presentation R P).relations lam [] (u ++ [s] ++ c ++ [s.swap] ++ e) := by
    intro n j hj a ha
    rw [homogeneousPart_mul ha (hd j)]
    exact hrel j (hN _ hj (homogeneousPart_mem ha))
  refine ⟨N + d, fun n hn j => hlow n j ?_, fun n => ?_⟩
  · have : 0 ≤ (j : ℤ) * p := mul_nonneg (Int.natCast_nonneg _) (by omega)
    omega
  refine ⟨⋃ j ∈ Set.Iic (n - d - N).toNat,
      (fun a => a * arc k R u s c e j) '' S (n - (d + (j : ℤ) * p)),
    (Set.finite_Iic _).biUnion fun _ _ => (hSf _).image _, fun j a ha => ?_⟩
  by_cases hj : n - (d + j * p) < N
  · exact Submodule.mem_sup_right (hlow n j hj a ha)
  rw [homogeneousPart_mul ha (hd j)]
  obtain ⟨b, hb, r, hr, e'⟩ :=
    Submodule.mem_sup.1 (hS (n - (d + j * p)) (homogeneousPart_mem (lam := lam) ha))
  rw [← e', add_mul]
  refine Submodule.add_mem_sup ?_ (hrel j hr)
  refine Submodule.span_mono (R := k) ?_ (show b * arc k R u s c e j ∈ Submodule.span k
    (LinearMap.mulRight k (arc k R u s c e j) '' S (n - (d + j * p))) from
      Submodule.span_image (LinearMap.mulRight k (arc k R u s c e j)) ▸ ⟨b, hb, rfl⟩)
  refine Set.subset_biUnion_of_mem (u := fun i : ℕ =>
    (fun a => a * arc k R u s c e i) '' S (n - (d + (i : ℤ) * p))) (show j ∈ Set.Iic _ from ?_)
  have : (j : ℤ) ≤ j * p := le_mul_of_one_le_right (Int.natCast_nonneg _) hp1
  simp only [Set.mem_Iic]
  omega

/-- Finitely many diagrams in each degree from the empty sequence. -/
lemma finitelySpanned_from_nil [Finite I] (z : SignedSequence I) :
    FinitelySpanned R P lam [] z := by
  induction hl : z.length using Nat.strong_induction_on generalizing z with
  | _ L ih =>
    subst hl
    by_cases hz : z = []
    · subst hz
      exact finitelySpanned_nil R P lam
    have := finite_arcPosition z
    have := Fintype.ofFinite (ArcPosition z)
    have hrec : ∀ d : ArcPosition z, _ := fun d =>
      exists_arc_finitelySpanned R P lam d.1.1 d.1.2.1 d.1.2.2.1 d.1.2.2.2
        (ih _ (by have := congrArg List.length d.2; simp at this ⊢; omega) _ rfl)
    choose N hN hS using hrec
    choose S hSf hS using hS
    have key : ∀ {n a}, a ∈ (quiver R).homogeneousDiagrams k lam [] z n →
        ∀ M : Submodule k ((quiver R).DiagramAlgebra k),
        (∀ (d : ArcPosition z) (j : ℕ),
          ∀ b ∈ (quiver R).diagrams k [] (d.1.1 ++ d.1.2.2.1 ++ d.1.2.2.2),
            (quiver R).homogeneousPart k lam n
                (b * arc k R d.1.1 d.1.2.1 d.1.2.2.1 d.1.2.2.2 j) ∈
              M ⊔ (presentation R P).relations lam [] z) →
          a ∈ M ⊔ (presentation R P).relations lam [] z := by
      intro n a ha M hM
      have h := mem_map_homogeneousPart_sup_relations (S := presentation R P) relation_homogeneous
        _ ha (diagrams_le_span_arc R P lam hz (homogeneousDiagrams_le _ _ _ _ ha))
      refine SetLike.le_def.1 (sup_le ?_ le_sup_right) h
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨d, j, b, hb, rfl⟩, rfl⟩
      exact hM d j b hb
    refine ⟨⟨-∑ d : ArcPosition z, ((N d).natAbs : ℤ), fun n hn a ha => ?_⟩,
      fun n => ⟨⋃ d, S d n, Set.finite_iUnion fun d => hSf d n, fun a ha => key ha _ ?_⟩⟩
    · have h := key ha ⊥ fun d j b hb => Submodule.mem_sup_right (by
        have h₁ := Finset.single_le_sum (f := fun d : ArcPosition z => ((N d).natAbs : ℤ))
          (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ d)
        have h₂ := hN d n (by omega) j b hb
        rwa [d.2] at h₂)
      simpa using h
    · intro d j b hb
      have h₁ := hS d n j b hb
      rw [d.2] at h₁
      exact SetLike.le_def.1
        (sup_le_sup_right (Submodule.span_mono (Set.subset_iUnion (fun d => S d n) d)) _) h₁

/-- Finitely many diagrams in each degree between any two sequences. -/
theorem finitelySpanned [Finite I] (x y : SignedSequence I) : FinitelySpanned R P lam x y := by
  set x' := swapReverse x with hx'
  set mu := lam + R.seqWeight x with hmu
  have hw : mu + R.seqWeight x' = lam := by simp [hmu, hx']
  obtain ⟨⟨N, hN⟩, hS⟩ := finitelySpanned_from_nil R P mu (y ++ x')
  obtain ⟨d, hd⟩ := exists_nestedCup_mem_homogeneous (k := k) (R := R) mu x
  let Ψ : (quiver R).DiagramAlgebra k →ₗ[k] (quiver R).DiagramAlgebra k :=
    LinearMap.mulRight k ((quiver R).whisker k y [] (nestedCap k R x')) ∘ₗ
      ((quiver R).whisker k [] x).toLinearMap
  have hcap : (quiver R).whisker k y [] (nestedCap k R x') ∈
      (quiver R).diagrams k (y ++ x' ++ x) y := by
    simpa [hx'] using whisker_mem_diagrams y [] (nestedCap_swapReverse_mem (k := k) x)
  have hrel : ((presentation R P).relations mu [] (y ++ x')).map Ψ ≤
      (presentation R P).relations lam x y := by
    rintro _ ⟨r, hr, rfl⟩
    refine mul_mem_relations_right (y := y ++ x' ++ x) ?_ hcap
    simpa [hmu] using whisker_mem_relations (S := presentation R P) (lam := lam) [] x rfl hr
  have hback : ∀ {a}, a ∈ (quiver R).diagrams k x y →
      (presentation R P).Congr lam x y
        (Ψ (nestedCup k R x * (quiver R).whisker k [] x' a)) a := by
    intro a ha
    have h₁ : (presentation R P).Congr lam (x ++ x' ++ x) y
        ((quiver R).whisker k [] (x' ++ x) a * (quiver R).whisker k y [] (nestedCap k R x'))
        ((quiver R).whisker k x [] (nestedCap k R x') * a) := by
      simpa [whisker_nil, hx'] using slide (S := presentation R P) (lam := lam) (u := []) (m := [])
        (v := []) ha (nestedCap_swapReverse_mem (k := k) x)
    have hcup : (quiver R).whisker k [] x (nestedCup k R x) ∈
        (quiver R).diagrams k x (x ++ x' ++ x) := by
      simpa [hx'] using whisker_mem_diagrams [] x (nestedCup_mem (k := k) x)
    refine (Congr.of_eq ?_).trans ((Congr.mul_left hcup h₁).trans
      ((Congr.of_eq (mul_assoc _ _ _).symm).trans (((zigzag lam x).mul_right ha).trans
        (Congr.of_eq (one_mul a)))))
    simp [Ψ, whisker_whisker, mul_assoc]
  have hΦ : ∀ {n a}, a ∈ (quiver R).homogeneousDiagrams k lam x y n →
      nestedCup k R x * (quiver R).whisker k [] x' a ∈
        (quiver R).homogeneousDiagrams k mu [] (y ++ x') (d + n) := fun {n a} ha => by
    refine mul_mem_homogeneousDiagrams hd ?_ rfl
    simpa using whisker_mem_homogeneousDiagrams (lam := mu) [] x' (by simpa using hw) ha
  refine ⟨⟨N - d, fun n hn a ha => ?_⟩, fun n => ?_⟩
  · have h₁ := hrel ⟨_, hN (d + n) (by omega) (hΦ ha), rfl⟩
    simpa [Congr] using sub_mem h₁ (hback (homogeneousDiagrams_le _ _ _ _ ha))
  · obtain ⟨S, hSf, hS'⟩ := hS (d + n)
    refine ⟨Ψ '' S, hSf.image _, fun a ha => ?_⟩
    have h₁ := Submodule.mem_map_of_mem (f := Ψ) (hS' (hΦ ha))
    rw [Submodule.map_sup, Submodule.map_span] at h₁
    simpa [Congr] using sub_mem (SetLike.le_def.1 (sup_le_sup_left hrel _) h₁)
      (Submodule.mem_sup_right (hback (homogeneousDiagrams_le _ _ _ _ ha)))

end CategorifiedQuantumGroup

end Canon
