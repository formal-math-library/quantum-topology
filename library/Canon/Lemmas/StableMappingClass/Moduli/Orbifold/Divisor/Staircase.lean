/-
The simplex of a triangle and a simplex in their shuffle product which contains a given point.
-/
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Product.Cycle

/-!
# The staircase of a triangle and a simplex

In the shuffle product of a triangle `(a₀, a₁, a₂)` and a simplex `(b₀, …)` the staircase which
runs along the triangle first is the only simplex with the vertex `(a₂, b₀)`, and the others
have no vertex over `b₀` after their first two.

## Main results

* `VertexList.shuffle_eq_stair_add`: the staircase and the others;
* `StableMappingClass.Moduli.eq_zero_on_readList_boundary`: a cochain vanishing over the sides of
  both factors vanishes on the boundary of the simplices read from the shuffle product.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableMappingClass.Moduli

namespace VertexList

open Finsupp

variable {A B : Type*}

/-- The entries of a list in a shuffle product come from the two lists. -/
theorem mem_of_mem_support_shuffle {a : List A} {b : List B} {l : List (A × B)}
    (hl : l ∈ (shuffle a b).support) {p : A × B} (hp : p ∈ l) : p.1 ∈ a ∧ p.2 ∈ b := by
  classical
  induction hn : a.length + b.length using Nat.strong_induction_on generalizing a b l with
  | _ n ih =>
    match a, b with
    | [], b => simp at hl
    | x :: a', [] => simp at hl
    | x :: a', y :: b' =>
      rw [shuffle, consChain, lmapDomain_apply] at hl
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (mapDomain_support hl)
      simp only [List.length_cons] at hn
      rcases List.mem_cons.1 hp with rfl | hp
      · simp
      rcases Finset.mem_union.1 (support_add hl') with h | h
      · rcases Finset.mem_union.1 (support_add h) with h | h
        · have : l' = [] := by
            cases a' <;> cases b' <;> simp [pointTerm] at h
            exact h
          simp [this] at hp
        · obtain ⟨h1, h2⟩ := ih (a'.length + (y :: b').length) (by simp; omega) h hp rfl
          exact ⟨List.mem_cons_of_mem _ h1, h2⟩
      · obtain ⟨h1, h2⟩ := ih ((x :: a').length + b'.length) (by simp; omega)
          (support_smul h) hp rfl
        exact ⟨h1, List.mem_cons_of_mem _ h2⟩

/-- One vertex times a list. -/
theorem shuffle_singleton_left (a : A) (b : B) (b' : List B) :
    shuffle [a] (b :: b') = single ((b :: b').map (a, ·)) 1 := by
  induction b' generalizing b with
  | nil => simp [shuffle, pointTerm, consChain_single]
  | cons x b' ih => simp [shuffle, pointTerm, ih x, consChain_single]

/-- **The staircase.**  Apart from the list which runs along the three vertices first, the lists
of the shuffle product avoid `(a₂, b₀)` and meet `b₀` in their first two entries only. -/
theorem shuffle_eq_stair_add {a₀ a₁ a₂ : A} (h₀ : a₀ ≠ a₂) (h₁ : a₁ ≠ a₂) {b : B} {b' : List B}
    (hb : b ∉ b') :
    ∃ R, shuffle [a₀, a₁, a₂] (b :: b') =
        single ((a₀, b) :: (a₁, b) :: (b :: b').map (a₂, ·)) 1 + R ∧
      ∀ l ∈ R.support, (∀ p ∈ l, p.2 = b → p.1 ≠ a₂) ∧ ∀ p ∈ l.drop 2, p.2 ≠ b := by
  classical
  refine ⟨consChain ℤ (a₀, b) (consChain ℤ (a₁, b) (-shuffle [a₁, a₂] b') +
    shuffle [a₀, a₁, a₂] b'), ?_, ?_⟩
  · rw [shuffle, shuffle, shuffle_singleton_left]
    simp only [pointTerm, List.length_cons, List.length_nil, zero_add, pow_one, neg_smul,
      one_smul, map_add, map_neg, consChain_single]
    norm_num
    abel
  intro l hl
  rw [consChain, lmapDomain_apply] at hl
  obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (mapDomain_support hl)
  rcases Finset.mem_union.1 (support_add hl') with h | h
  · rw [consChain, lmapDomain_apply] at h
    obtain ⟨l'', hl'', rfl⟩ := Finset.mem_image.1 (mapDomain_support h)
    rw [support_neg] at hl''
    have hmem := fun p hp => (mem_of_mem_support_shuffle hl'' (p := p) hp).2
    refine ⟨fun p hp hpb => ?_, fun p hp hpb => hb (hpb ▸ hmem p (by simpa using hp))⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h₀
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h₁
    exact absurd (hpb ▸ hmem p hp) hb
  · have hmem := fun p hp => (mem_of_mem_support_shuffle h (p := p) hp).2
    refine ⟨fun p hp hpb => ?_, fun p hp hpb => hb (hpb ▸ hmem p
      (List.mem_of_mem_drop (by simpa using hp : p ∈ l'.drop 1)))⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h₀
    exact absurd (hpb ▸ hmem p hp) hb

end VertexList

open VertexList

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A simplex read from a list projects into the images of the two simplices. -/
theorem toMap_pairSimplex_reindex {r m n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) (v : Fin (r + 1) → Fin (m + 1) × Fin (n + 1))
    (t : stdSimplex ℝ (Fin (r + 1))) :
    SingularSimplex.toMap (pairSimplex (SingularSimplex.reindex (Prod.fst ∘ v) σ)
        (SingularSimplex.reindex (Prod.snd ∘ v) τ)) t =
      (SingularSimplex.toMap σ (stdSimplex.map (Prod.fst ∘ v) t),
        SingularSimplex.toMap τ (stdSimplex.map (Prod.snd ∘ v) t)) := by
  simp only [pairSimplex, SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
  rfl

/-- A cochain vanishing on a set which contains the products of two simplices of the factors
vanishes on what is read from lists in them. -/
theorem linearCombination_readList_eq_zero {r m n m' n' : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌)
    (f : Fin (m' + 1) → Fin (m + 1)) (g : Fin (n' + 1) → Fin (n + 1)) {C : Set (X × Y)}
    {χ : singularCochain (X × Y) ℂ r} (hC : IsVanishingOn χ C)
    (hmem : ∀ a b, (SingularSimplex.toMap σ (stdSimplex.map f a),
      SingularSimplex.toMap τ (stdSimplex.map g b)) ∈ C)
    (x : List (Fin (m' + 1) × Fin (n' + 1)) →₀ ℤ) :
    Finsupp.linearCombination ℤ χ (readList r (SingularSimplex.reindex f σ)
      (SingularSimplex.reindex g τ) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single l c =>
    by_cases h : l.length = r + 1
    · rw [readList_single _ _ _ _ h, Finsupp.linearCombination_single, hC _ fun t => ?_,
        smul_zero]
      rw [toMap_pairSimplex_reindex]
      simp only [SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
      exact hmem _ _
    · simp [readList, h]

/-- **The boundary of the simplices read from the shuffle product**: of a cochain vanishing over
the sides of the first factor only the part over the faces of the second remains. -/
theorem linearCombination_readList_boundary {r m n : ℕ} (hr : m + n = r + 1)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌)
    {A : Set (X × Y)} {χ : singularCochain (X × Y) ℂ r} (hA : IsVanishingOn χ A)
    (hσ : ∀ w : stdSimplex ℝ (Fin (m + 1)), (∃ i, w i = 0) →
      ∀ y, (SingularSimplex.toMap σ w, y) ∈ A) :
    Finsupp.linearCombination ℤ χ (singularChainBoundary (X × Y) (r + 1)
      (readList (r + 1) σ τ (shuffle (List.finRange (m + 1)) (List.finRange (n + 1))))) =
    (-1 : ℤ) ^ (m + 1 + 1) • Finsupp.linearCombination ℤ χ (readList r σ τ
      (Finsupp.linearCombination ℤ (fun l => shuffle (List.finRange (m + 1)) l)
        (boundaryOfList ℤ (List.finRange (n + 1))))) := by
  classical
  set S := shuffle (List.finRange (m + 1)) (List.finRange (n + 1))
  have hbd : singularChainBoundary (X × Y) (r + 1) (readList (r + 1) σ τ S) =
      readList r σ τ (listBoundary ℤ S) := by
    conv_lhs => rw [← Finsupp.sum_single S, Finsupp.sum, map_sum, map_sum]
    conv_rhs => rw [← Finsupp.sum_single S, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finsupp.smul_single_one l (S l), map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      singularChainBoundary_readList σ τ l
        (by rw [length_of_mem_support_shuffle_finRange hl]; omega),
      listBoundary_single, one_smul]
  have hpoint : pointTerm (List.finRange (m + 1)) (List.finRange (n + 1)) =
      (0 : List (Fin (m + 1) × Fin (n + 1)) →₀ ℤ) := by
    rcases m with _ | m <;> rcases n with _ | n
    · omega
    all_goals simp [List.finRange_succ, pointTerm]
  have hL : Finsupp.linearCombination ℤ χ (readList r σ τ
      (Finsupp.linearCombination ℤ (fun l => shuffle l (List.finRange (n + 1)))
        (boundaryOfList ℤ (List.finRange (m + 1))))) = 0 := by
    rcases m with _ | m
    · simp [List.finRange_succ, boundaryOfList]
    rw [readList_faces_left, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_zsmul, SingularSimplex.δ_eq_reindex, ← SingularSimplex.reindex_id τ,
      linearCombination_readList_eq_zero σ τ _ id hA
        (fun a b => hσ _ ⟨i, SingularKan.map_succAbove_apply_self i a⟩ _), smul_zero]
  rw [hbd, listBoundary_shuffle, hpoint, zero_add, map_add, map_zsmul, map_add, map_zsmul, hL,
    zero_add, List.length_finRange]

/-- A cochain which vanishes over every side of either factor vanishes on the boundary of the
simplices read from the shuffle product. -/
theorem eq_zero_on_readList_boundary {r m n : ℕ} (hr : m + n = r + 1)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌)
    {A : Set (X × Y)} {χ : singularCochain (X × Y) ℂ r} (hA : IsVanishingOn χ A)
    {B : Set (X × Y)} (hB : IsVanishingOn χ B)
    (hσ : ∀ w : stdSimplex ℝ (Fin (m + 1)), (∃ i, w i = 0) →
      ∀ y, (SingularSimplex.toMap σ w, y) ∈ A)
    (hτ : ∀ w : stdSimplex ℝ (Fin (n + 1)), (∃ j, w j = 0) →
      ∀ x, (x, SingularSimplex.toMap τ w) ∈ B) :
    Finsupp.linearCombination ℤ χ (singularChainBoundary (X × Y) (r + 1)
      (readList (r + 1) σ τ (shuffle (List.finRange (m + 1)) (List.finRange (n + 1))))) = 0 := by
  rw [linearCombination_readList_boundary hr σ τ hA hσ]
  rcases n with _ | n
  · simp [List.finRange_succ, boundaryOfList]
  rw [readList_faces_right, map_sum, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
  rw [map_zsmul, SingularSimplex.δ_eq_reindex, ← SingularSimplex.reindex_id σ,
    linearCombination_readList_eq_zero σ τ id _ hB
      (fun a b => hτ _ ⟨j, SingularKan.map_succAbove_apply_self j b⟩ _), smul_zero]

end StableMappingClass.Moduli
