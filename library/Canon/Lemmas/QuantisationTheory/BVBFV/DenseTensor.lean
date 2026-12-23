/-
The states on two complementary unions of components.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Interpolation
import Canon.Lemmas.QuantisationTheory.BVBFV.ProductValue
import Canon.Lemmas.QuantisationTheory.BVBFV.StateMembers
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionRegular
import Canon.Lemmas.FieldTheoryResults.BVBFV.FiniteTensor

/-!
# The states on two complementary unions of components as a tensor product

A formal functional is determined by its values on lists of parts of fields on a clopen set `s`
followed by parts off `s`.  On finitely many lists a generalised inverse of the matrix of these
values writes it as a sum of products, and interpolation makes the factors states.

## Main results

* `QuantisationTheory.BVBFV.Union.mul_fieldParts`: a product on parts.
* `QuantisationTheory.BVBFV.Union.isDenseTensorProduct_supportedStates`: **the states on two
  complementary unions of components**.
-/

open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N} (s : TopologicalSpace.Clopens N)
  {R : Type} [CommRing R] [Algebra ℝ R]

omit [Algebra ℝ R] in
/-- A functional seen on a set kills lists with a field that vanishes there. -/
theorem IsSeenOn.map_eq_zero_of_mem {F : List (boundarySpace n N ι aPart).Point → R} {u : Set N}
    (hF : IsSeenOn F u) (hu : Disjoint u (s : Set N))
    {m : List (boundarySpace n N ι aPart).Point} {x : (boundarySpace n N ι aPart).Point}
    (hx : fieldPart s x ∈ m) : F m = 0 := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
  obtain ⟨⟨_, _, r⟩ | ⟨inA, I, q⟩, α⟩ := x
  · exact r.elim
  · exact hF pre post inA I q _ fun y hy =>
      formPart_apply_of_notMem s _ _ α (Set.disjoint_left.1 hu hy)

omit [Algebra ℝ R] in
/-- **A product on parts is the product of the values.** -/
theorem mul_fieldParts {f g : List (boundarySpace n N ι aPart).Point → R}
    (hf : IsSeenOn f (s : Set N)) (hg : IsSeenOn g (s : Set N)ᶜ)
    (u v : List (boundarySpace n N ι aPart).Point) :
    mul f g (u.map (fieldPart s) ++ v.map (fieldPart sᶜ)) =
      f (u.map (fieldPart s)) * g (v.map (fieldPart sᶜ)) := by
  refine ProductValue.mul_append (fun m ⟨x, hx, hxv⟩ => ?_) fun m ⟨x, hx, hxu⟩ => ?_
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hxv
    refine hf.map_eq_zero_of_mem sᶜ ?_ hx
    rw [TopologicalSpace.Clopens.coe_compl]
    exact disjoint_compl_right
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hxu
    exact hg.map_eq_zero_of_mem s disjoint_compl_left hx

/-- The parts on a set and on its complement determine a formal functional. -/
theorem map_eq_sum_fieldParts {G : List (boundarySpace n N ι aPart).Point → R}
    (hG : G ∈ formalFunctionals (boundarySpace n N ι aPart) R)
    (l : List (boundarySpace n N ι aPart).Point) :
    G l = ((splits R l).map fun p =>
      p.2.2 * G (p.1.map (fieldPart s) ++ p.2.1.map (fieldPart sᶜ))).sum := by
  induction l generalizing G with
  | nil => simp [splits]
  | cons x l ih =>
    have hx : G (x :: l) = G (fieldPart s x :: l) + G (fieldPart sᶜ x :: l) := by
      obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
      · exact r.elim
      · conv_lhs => rw [← formPart_add_compl s _ _ α]
        exact hG.1 [] l (Sum.inr c) _ _
    simp only [splits, sum_map_flatMap_pair]
    rw [hx]
    refine congrArg₂ (· + ·) ((ih (insertion_mem hG (fieldPart s x))).trans rfl) ?_
    refine (ih (insertion_mem hG (fieldPart sᶜ x))).trans
      (congrArg List.sum (List.map_congr_left fun p _ => ?_))
    simp only [insertion, List.map_cons]
    rw [map_moveFront hG (p.1.map (fieldPart s)) (p.2.1.map (fieldPart sᶜ)) (fieldPart sᶜ x),
      listDegree_map_fieldPart, fieldPart_fst]
    linear_combination (-(p.2.2 * G (fieldPart sᶜ x ::
      (p.1.map (fieldPart s) ++ p.2.1.map (fieldPart sᶜ))))) *
        koszulSign_mul_self (R := R) ((boundarySpace n N ι aPart).degree x.1)
          ((boundarySpace n N ι aPart).listDegree p.1)

omit [Algebra ℝ R] in
/-- Taking parts twice is taking them once. -/
theorem map_fieldPart_idem (l : List (boundarySpace n N ι aPart).Point) :
    (l.map (fieldPart s)).map (fieldPart s) = l.map (fieldPart s) := by
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
  · exact r.elim
  · refine congrArg (Sigma.mk (Sum.inr c)) (Subtype.ext (funext fun y => ?_))
    by_cases h : y ∈ (s : Set N)
    · exact formPart_apply_of_mem s _ _ _ h
    · exact (formPart_apply_of_notMem s _ _ _ h).trans (formPart_apply_of_notMem s _ _ _ h).symm

/-- A formal functional between fixed lists is formal and symmetric in the letters. -/
theorem slice_mem {F : List (boundarySpace n N ι aPart).Point → R}
    (hF : F ∈ formalFunctionals (boundarySpace n N ι aPart) R) (hF' : IsLetterSymmetric F)
    (u v : List (boundarySpace n N ι aPart).Point) :
    (fun l => F (u ++ (l ++ v))) ∈ formalFunctionals (boundarySpace n N ι aPart) R ∧
      IsLetterSymmetric fun l => F (u ++ (l ++ v)) := by
  refine ⟨⟨fun pre post i a b => ?_, fun pre post i z a => ?_, fun pre post x y => ?_⟩,
    fun pre post inA w w' a b q α => ?_⟩
  · simpa [List.append_assoc] using hF.1 (u ++ pre) (post ++ v) i a b
  · simpa [List.append_assoc] using hF.2.1 (u ++ pre) (post ++ v) i z a
  · simpa [List.append_assoc] using hF.2.2 (u ++ pre) (post ++ v) x y
  · simpa [List.append_assoc] using hF' (u ++ pre) (post ++ v) inA w w' a b q α

variable [T2Space N] [CompactSpace N]

/-- **The states on two complementary unions of components make all states their completed tensor
product**, and on any finite set of lists the approximation is exact. -/
theorem isDenseTensorProduct_supportedStates [Fintype ι] (hn : 1 ≤ n)
    (oN : Manifold.Orientation (𝓡 n) N) (hA : IsClopen aPart) {s : Set N} (hs : IsClopen s) :
    IsDenseTensorProduct (supportedStates ι Empty aPart Empty.elim oN s)
      (supportedStates ι Empty aPart Empty.elim oN sᶜ)
      (stateSpace ι aPart Empty Empty.elim oN) mul := by
  classical
  obtain ⟨s, rfl⟩ : ∃ t : TopologicalSpace.Clopens N, (t : Set N) = s := ⟨⟨s, hs⟩, rfl⟩
  refine ⟨fun f hf g hg => ⟨mul_mem_stateSpace hn hA hf.1 hg.1, fun f' _ a => ?_, fun g' _ a => ?_⟩,
    fun k f g hf hg hind h0 i => funext fun l => ?_, fun F hF S ε hε => ?_⟩
  · rw [_root_.BVBFV.add_mul', _root_.BVBFV.smul_mul']
  · rw [_root_.BVBFV.mul_add', _root_.BVBFV.mul_smul']
  · have hg' : ∀ j, IsSeenOn (g j) ((sᶜ : TopologicalSpace.Clopens N) : Set N) := fun j => by
      rw [TopologicalSpace.Clopens.coe_compl]
      exact (hg j).2
    have hv : ∑ j, g j (l.map (fieldPart sᶜ)) • f j = 0 := funext fun m => by
      have h := congrFun h0 (m.map (fieldPart s) ++ l.map (fieldPart sᶜ))
      simp only [Finset.sum_apply, mul_fieldParts s (hf _).2 (hg _).2, Pi.zero_apply] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans h
      rw [mul_comm]
      exact congrArg (· * _) (map_fieldPart_eq s (hf j).2 (hf j).1.1 [] m).symm
    refine (map_fieldPart_eq sᶜ (hg' i) (hg i).1.1 [] l).symm.trans ?_
    exact Fintype.linearIndependent_iff.1 hind _ hv i
  obtain ⟨hF₁, hF₂, -⟩ := hF
  let U : Finset (List (boundarySpace n N ι aPart).Point) :=
    S.biUnion fun p => ((splits (LaurentSeries ℂ) p.1).map fun r =>
      r.1.map (fieldPart s)).toFinset
  let V : Finset (List (boundarySpace n N ι aPart).Point) :=
    S.biUnion fun p => ((splits (LaurentSeries ℂ) p.1).map fun r =>
      r.2.1.map (fieldPart sᶜ)).toFinset
  let A : Matrix U V (LaurentSeries ℂ) := Matrix.of fun u v => F (u.1 ++ v.1)
  obtain ⟨C, hC⟩ := exists_generalisedInverse A
  choose ψ hψ hψU using fun v : V => exists_mem_stateSpace_eqOn (oN := oN) hn hA U
    (slice_mem hF₁ hF₂ [] v.1).1 (slice_mem hF₁ hF₂ [] v.1).2
  choose χ hχ hχV using fun u : U => exists_mem_stateSpace_eqOn (oN := oN) hn hA V
    (slice_mem hF₁ hF₂ u.1 []).1 (slice_mem hF₁ hF₂ u.1 []).2
  let e := Fintype.equivFin (V × U)
  let f : V × U → List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ :=
    fun j => C j.1 j.2 • comap (partMap s) (ψ j.1)
  let g : V × U → List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ :=
    fun j => comap (partMap sᶜ) (χ j.2)
  have hf : ∀ j, f j ∈ supportedStates ι Empty aPart Empty.elim oN (s : Set N) := fun j =>
    Submodule.smul_mem _ _ ⟨comap_partMap_mem_stateSpace s hA (hψ j.1),
      isSeenOn_comap_partMap s (hψ j.1).1⟩
  have hg : ∀ j, g j ∈ supportedStates ι Empty aPart Empty.elim oN (s : Set N)ᶜ := fun j => by
    refine ⟨comap_partMap_mem_stateSpace sᶜ hA (hχ j.2), ?_⟩
    rw [← TopologicalSpace.Clopens.coe_compl]
    exact isSeenOn_comap_partMap sᶜ (hχ j.2).1
  refine ⟨_, fun i => f (e.symm i), fun i => g (e.symm i), fun i => hf _, fun i => hg _,
    fun p hp => ?_⟩
  suffices h : F p.1 = (∑ i, mul (f (e.symm i)) (g (e.symm i))) p.1 by
    rw [h, sub_self, norm_zero]
    exact hε
  rw [Finset.sum_apply, Equiv.sum_comp e.symm fun j => mul (f j) (g j) p.1,
    map_eq_sum_fieldParts s hF₁ p.1]
  simp only [fun j => map_eq_sum_fieldParts s (_root_.BVBFV.mul_mem (hf j).1.1 (hg j).1.1) p.1,
    mul_fieldParts s (hf _).2 (hg _).2]
  have swap : ∀ {β : Type} (L : List β) (h : V × U → β → LaurentSeries ℂ),
      ∑ x, (L.map (h x)).sum = (L.map fun r => ∑ x, h x r).sum := fun L h => by
    induction L with
    | nil => simp
    | cons r L ih => simp [Finset.sum_add_distrib, ih]
  rw [swap]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  rw [← Finset.mul_sum]
  refine congrArg (r.2.2 * ·) ?_
  let u : U := ⟨r.1.map (fieldPart s), Finset.mem_biUnion.2
    ⟨p, hp, List.mem_toFinset.2 (List.mem_map.2 ⟨r, hr, rfl⟩)⟩⟩
  let v : V := ⟨r.2.1.map (fieldPart sᶜ), Finset.mem_biUnion.2
    ⟨p, hp, List.mem_toFinset.2 (List.mem_map.2 ⟨r, hr, rfl⟩)⟩⟩
  have h := congrFun (congrFun hC u) v
  simp only [Matrix.mul_apply, A, Matrix.of_apply, Finset.sum_mul] at h
  refine h.symm.trans ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [f, g, Pi.smul_apply, smul_eq_mul, comap_partMap, map_fieldPart_idem]
  rw [hψU k _ u.2, hχV j _ v.2]
  simp only [u, v, List.nil_append, List.append_nil]
  ring

end QuantisationTheory.BVBFV.Union

end
