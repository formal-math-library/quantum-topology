import Canon.Lemmas.WFoam.CappedWeight
import Canon.Lemmas.WFoam.ArrowOnSkeleton
import Canon.WFoam.Expansion

/-!
# Arrow diagrams on one strand placed on the capped strand

Placing an arrow diagram on one strand on the capped strand is a linear map from the algebra of
arrow diagrams on one strand to the space of arrow diagrams on foam skeleta, orientable or
with wens (`WFoamB.ArrowSpace.capPlace`). By the relation CP it kills the multiples of the
single arrow, and for orientable skeleta the weight of arrow diagrams on the capped strand is
the weight of the diagram on the strand with the variable `X 0` set to zero. Since the weight system is an isomorphism from the
algebra of arrow diagrams on one strand onto the polynomials, an element of that algebra whose
weight vanishes at `X 0 = 0` is a multiple of the single arrow. Hence the weight is one to one
on the diagrams placed on the capped strand
(`WFoamB.ArrowSpace.injOn_cappedWeight_range_capPlace`).

The weight of an arrow diagram with `m` arrows on any skeleton of orientable foams is a
polynomial in the variables `X 1, X 2, …` that is homogeneous of degree `m`, the variable
`X i` having degree `i + 1` (`WFoamB.ArrowSpace.cappedWeight_mem_of_mem_part`). These are
steps of Lemma 4.5 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*.
-/

namespace WFoamB

open Diagram

namespace ArrowAlgebra

variable (K : Type*) [Field K]

/-- Two linear maps on the algebra of arrow diagrams on strands that agree on the classes of
the diagrams are equal. -/
theorem linearMap_ext {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    {f g : ArrowAlgebra K n →ₗ[K] V}
    (h : ∀ D : StrandDiagram n, f (of K D) = g (of K D)) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ : ∃ y, mk K n y = x := Ideal.Quotient.mkₐ_surjective K _ x
  induction y using MonoidAlgebra.induction_on with
  | of D => exact h D
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | smul r p hp => rw [map_smul, map_smul, map_smul, hp]

/-- The comparison with arrow diagrams on a long line sends the class of the single arrow on
one strand to the class of the single arrow. -/
theorem toKnot_of_arrow :
    toKnot (of ℚ (StrandDiagram.arrow 0 0)) = WKnot.ArrowSpace.arrowClass := by
  rw [toKnot_of]
  rfl

end ArrowAlgebra

namespace ArrowSpace

open CappedStrand

open WKnot.ArrowSpace (killArrow killArrow_X_zero killArrow_X_succ)

section Place

variable (K : Type*) [Field K] (o : Bool)

/-- The linear map that places arrow diagrams on one strand on the capped strand, for orientable
skeleta (`o = true`) or skeleta with wens (`o = false`): the class of a diagram on one strand
is sent to the class of the diagram on the capped strand with the same word. -/
noncomputable def capPlace : ArrowAlgebra K 1 →ₗ[K] Raw K o :=
  placeMap K o cap (fun _ : Fin 1 => End.tangle 0) (by decide) (by decide)
    fun _ => ⟨(End.tangle 0, [], End.cap 0), List.mem_cons_self, rfl⟩

/-- The class of a diagram on one strand is placed on the capped strand as the class of the
diagram on the capped strand with the same word. -/
theorem capPlace_of (D : StrandDiagram 1) :
    capPlace K o (ArrowAlgebra.of K D) = of K o (cappedWord (D.1 0)) := by
  rw [cappedWord_eq_place]
  change mk K o (Finsupp.mapDomain (StrandDiagram.place cap _)
    (MonoidAlgebra.single D (1 : K)).coeff) = _
  rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
  rfl

/-- The relation CP on the capped strand: the class of a diagram on one strand whose top end
is an arrow head, placed on the capped strand, is zero. -/
theorem of_cappedWord_eq_zero (D : StrandDiagram 1) {u : List (ℕ ⊕ ℕ)} {a : ℕ}
    (h : D.1 0 = u ++ [Sum.inr a]) : of K o (cappedWord (D.1 0)) = 0 := by
  have hv := valid_cappedWord D
  have hmk : (cappedWord (D.1 0)).marks = (D.1 0).map (Sum.elim Mark.over Mark.under) ++ [] :=
    rfl
  have hm : Mark.under a ∈ (cappedWord (D.1 0)).marks := by
    rw [hmk, List.append_nil, h]
    exact List.mem_map.2 ⟨Sum.inr a, List.mem_append_right _ List.mem_cons_self, rfl⟩
  have ha : a < (cappedWord (D.1 0)).chords.length := Valid.chord_lt hv hm rfl
  have hn : NextTo (Mark.under a) (End.cap 0) (cappedWord (D.1 0)) := by
    refine ⟨(End.tangle 0, (D.1 0).map (Sum.elim Mark.over Mark.under), End.cap 0),
      List.mem_cons_self, Or.inr ⟨rfl, ?_⟩⟩
    change ((D.1 0).map (Sum.elim Mark.over Mark.under)).getLast? = _
    rw [h, List.map_append, List.map_cons, List.map_nil, List.getLast?_concat]
    rfl
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.span_le.2 (subset_ideal K o)
    (single_mem_span_of_nextTo_cap K o hv Nat.one_pos ha hn))

/-- Placing on the capped strand kills the multiples of the single arrow: the arrow is put at
the top of the strand, where its head is next to the cap. -/
theorem capPlace_mul_arrow (x : ArrowAlgebra K 1) :
    capPlace K o (x * ArrowAlgebra.of K (StrandDiagram.arrow 0 0)) = 0 := by
  have key : (capPlace K o).comp
      (LinearMap.mulRight K (ArrowAlgebra.of K (StrandDiagram.arrow 0 0))) = 0 := by
    refine ArrowAlgebra.linearMap_ext K fun D => ?_
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, ← ArrowAlgebra.of_mul, capPlace_of,
      LinearMap.zero_apply]
    refine of_cappedWord_eq_zero K o _ (u := D.1 0 ++ [Sum.inl (0 + D.degree)])
      (a := 0 + D.degree) ?_
    change (StrandDiagram.stack D (StrandDiagram.arrow 0 0)).1 0 = _
    rw [StrandDiagram.stack_val, List.append_assoc]
    rfl
  exact DFunLike.congr_fun key x

end Place

/-! ### The weight of the placed diagrams -/

/-- The weight of an arrow diagram on one strand placed on the capped strand is its weight
with the variable `X 0` set to zero. -/
theorem cappedWeight_capPlace (x : ArrowAlgebra ℚ 1) :
    cappedWeight (capPlace ℚ true x) = capWeight x := by
  have key : cappedWeight.comp (capPlace ℚ true) = capWeight.toLinearMap := by
    refine ArrowAlgebra.linearMap_ext ℚ fun D => ?_
    rw [LinearMap.comp_apply, capPlace_of, cappedWeight_of_cappedWord, AlgHom.toLinearMap_apply,
      capWeight_of]
  exact DFunLike.congr_fun key x

/-- An element of the algebra of arrow diagrams on one strand whose weight vanishes at
`X 0 = 0` is a multiple of the single arrow, so it is placed on the capped strand as zero. -/
theorem capPlace_eq_zero_of_capWeight_eq_zero (o : Bool) {x : ArrowAlgebra ℚ 1}
    (h : capWeight x = 0) : capPlace ℚ o x = 0 := by
  obtain ⟨q, hq⟩ := WKnot.ArrowSpace.X_zero_dvd_of_killArrow_eq_zero h
  obtain ⟨y, hy⟩ := WKnot.ArrowSpace.weightSystem_surjective q
  have hx : x = ArrowAlgebra.fromKnot y * ArrowAlgebra.of ℚ (StrandDiagram.arrow 0 0) := by
    apply Function.LeftInverse.injective ArrowAlgebra.fromKnot_toKnot
    apply WKnot.ArrowSpace.weightSystem_injective
    rw [map_mul, map_mul, ArrowAlgebra.toKnot_fromKnot, ArrowAlgebra.toKnot_of_arrow,
      WKnot.ArrowSpace.weightSystem_arrowClass, hy, mul_comm]
    exact hq
  rw [hx, capPlace_mul_arrow]

/-- **The weight is one to one on the arrow diagrams placed on the capped strand.** -/
theorem injOn_cappedWeight_range_capPlace :
    Set.InjOn cappedWeight (LinearMap.range (capPlace ℚ true) : Set (Raw ℚ true)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  rw [cappedWeight_capPlace, cappedWeight_capPlace] at h
  have h0 : capWeight (x - y) = 0 := by rw [map_sub, h, sub_self]
  have h1 := capPlace_eq_zero_of_capWeight_eq_zero true h0
  rw [map_sub, sub_eq_zero] at h1
  exact h1

/-! ### The weights are polynomials in the wheels -/

/-- Setting the variable `X 0` to zero gives a polynomial in the variables `X 1, X 2, …`. -/
theorem killArrow_mem_supported (p : MvPolynomial ℕ ℚ) :
    killArrow p ∈ MvPolynomial.supported ℚ {i : ℕ | i ≠ 0} := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | mul_X p n hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [killArrow_X_zero]
      exact Subalgebra.zero_mem _
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [killArrow_X_succ]
      exact MvPolynomial.X_mem_supported.2 (Nat.succ_ne_zero i)

/-- Setting the variable `X 0` to zero keeps a polynomial homogeneous of the same degree, the
variable `X i` having degree `i + 1`. -/
theorem isWeightedHomogeneous_killArrow {p : MvPolynomial ℕ ℚ} {m : ℕ}
    (hp : MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) p m) :
    MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (killArrow p) m := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    rw [map_zero]
    exact MvPolynomial.isWeightedHomogeneous_zero ℚ _ m
  | add p q hp hq ihp ihq =>
    rw [map_add]
    exact ihp.add ihq
  | monomial d r hr =>
    have h1 : killArrow (MvPolynomial.monomial d r) =
        MvPolynomial.C r * ∏ i ∈ d.support, killArrow (MvPolynomial.X i) ^ d i := by
      rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
      congr 1
      · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      · exact Finset.prod_congr rfl fun i _ => map_pow _ _ _
    have h2 : ∀ i : ℕ, MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1)
        (killArrow (MvPolynomial.X i)) (i + 1) := by
      intro i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [killArrow_X_zero]
        exact MvPolynomial.isWeightedHomogeneous_zero ℚ _ _
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
        rw [killArrow_X_succ]
        exact MvPolynomial.isWeightedHomogeneous_X ℚ _ _
    have h3 := MvPolynomial.IsWeightedHomogeneous.prod d.support
      (fun i => killArrow (MvPolynomial.X i) ^ d i) (fun i => d i • (i + 1))
      (w := fun i : ℕ => i + 1) fun i _ => (h2 i).pow (d i)
    have h4 : ∑ i ∈ d.support, d i • (i + 1) = m := by
      rw [← hr, Finsupp.weight_apply]
      rfl
    rw [h1, ← h4]
    exact h3.C_mul r

/-- The weight, with the variable `X 0` set to zero, of an element of degree `m` of the
algebra of arrow diagrams on one strand is a polynomial in the variables `X 1, X 2, …` that
is homogeneous of degree `m`, the variable `X i` having degree `i + 1`. -/
theorem capWeight_mem {m : ℕ} {x : ArrowAlgebra ℚ 1}
    (hx : x ∈ ArrowAlgebra.degreePart ℚ 1 m) :
    capWeight x ∈ (MvPolynomial.supported ℚ {i : ℕ | i ≠ 0}).toSubmodule ⊓
      MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) m :=
  ⟨killArrow_mem_supported _, isWeightedHomogeneous_killArrow
    (WKnot.ArrowSpace.isWeightedHomogeneous_weightSystem (ArrowAlgebra.toKnot_mem_degreePart hx))⟩

/-- The weight of a valid diagram with `m` arrows is a polynomial in the variables
`X 1, X 2, …` that is homogeneous of degree `m`. -/
theorem cappedWeight_of_mem {d : Diagram Unit} (hd : d.Valid) :
    cappedWeight (of ℚ true d) ∈ (MvPolynomial.supported ℚ {i : ℕ | i ≠ 0}).toSubmodule ⊓
      MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) d.chords.length := by
  unfold cappedWeight
  rw [capMap_of]
  by_cases hC : Capped d
  · obtain ⟨u, hu⟩ := hC.exists_onCap
    rw [capTerm_of_onCap hd hu]
    exact capWeight_mem (Submodule.subset_span ⟨_, degree_ofWord_arrows hd hu, rfl⟩)
  · rw [capTerm_of_not_capped hC]
    exact Submodule.zero_mem _

/-- **The weight of an arrow diagram of degree `m` on a skeleton of orientable foams is a
polynomial in the wheels, homogeneous of degree `m`**: a polynomial in the variables
`X 1, X 2, …` that is homogeneous of degree `m`, the variable `X i` having degree `i + 1`. -/
theorem cappedWeight_mem_of_mem_part (s : oSkeletonSig.Kind) (m : ℕ) {x : Raw ℚ true}
    (hx : x ∈ part ℚ true s m) :
    cappedWeight x ∈ (MvPolynomial.supported ℚ {i : ℕ | i ≠ 0}).toSubmodule ⊓
      MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) m := by
  obtain ⟨y, rfl, hy⟩ := exists_mk_eq_of_mem_part_true ℚ s m hx
  rw [map_mk_eq_sum]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
  have h := cappedWeight_of_mem (hy d hd).1
  rwa [(hy d hd).2.1] at h

end ArrowSpace

end WFoamB
