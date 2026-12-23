/-
Orientations of a finite simplicial complex as simplicial cycles with unit coefficients.
-/
import Canon.AlgebraicTopology.Manifold.RationalHomology
import Canon.Lemmas.SingularHomology.CycleClass

/-!
# Orientations of a finite complex and cycles with coefficients `±1`

For a finite simplicial complex `K` with totally ordered vertices, an orientation in dimension
`n` (`Geometry.SimplicialComplex.CycleOrientation`) is the same thing as a simplicial
`n`-cycle with integer coefficients in which every `n`-simplex has coefficient `1` or `-1`.

## Main results

* `Geometry.SimplicialComplex.signedSum_apply`: the coefficient of a simplex in the sum of the
  oriented simplices is its sign.
* `Geometry.SimplicialComplex.CycleOrientation.ofChain`: the orientation given by a cycle with
  unit coefficients.
* `Geometry.SimplicialComplex.CycleOrientation.chainEquiv`: orientations correspond to cycles
  with unit coefficients.
* `Geometry.SimplicialComplex.CycleOrientation.reverse`: the opposite orientation.
* `Geometry.SimplicialComplex.CycleOrientation.fundamentalClass_eq_cycleClass`,
  `fundamentalClass_reverse`: the fundamental class is the class of the cycle, and the opposite
  orientation has the opposite class.
-/

universe u v

open AlgebraicTopology

namespace Geometry.SimplicialComplex

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}
  [LinearOrder K.vertices] {n : ℕ}

omit [LinearOrder K.vertices] in
/-- A finite set of vertices of `K` is a simplex of the abstract complex of `K` exactly when it
is the set of vertices of a face of `K`. -/
theorem mem_abstractComplex_iff (s : Finset K.vertices) :
    s ∈ K.abstractComplex ↔ s.map (Function.Embedding.subtype _) ∈ K.faces :=
  Iff.rfl

omit [LinearOrder K.vertices] in
/-- A complex with finitely many faces has finitely many `n`-simplices. -/
theorem finite_simplex_abstractComplex (hK : K.faces.Finite) (n : ℕ) :
    Finite (K.abstractComplex.Simplex n) := by
  have := hK.to_subtype
  refine Finite.of_injective
    (fun s : K.abstractComplex.Simplex n => (⟨s.vertices.map (Function.Embedding.subtype _),
      s.mem⟩ : K.faces)) fun s t hst => ?_
  exact AbstractSimplicialComplex.Simplex.ext
    (Finset.map_injective _ (congrArg Subtype.val hst))

omit [LinearOrder K.vertices] in
/-- In a finite complex, the coefficient of an `n`-simplex in the sum of the `n`-simplices
counted with signs is its sign. -/
theorem signedSum_apply (hK : K.faces.Finite) (ε : K.abstractComplex.Simplex n → ℤˣ)
    (s : K.abstractComplex.Simplex n) : K.signedSum n ε s = ε s := by
  have := finite_simplex_abstractComplex hK n
  have := Fintype.ofFinite (K.abstractComplex.Simplex n)
  classical
  rw [signedSum, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finset.sum_eq_single s (fun t _ hts => Finsupp.single_eq_of_ne hts.symm)
      (fun hs => absurd (Finset.mem_univ s) hs), Finsupp.single_eq_same]

/-- An element of the `n`-th term of a chain complex of modules whose image under the
differential to degree `n - 1` vanishes is a cycle. -/
theorem isCycle_of_d_pred_eq_zero {R : Type v} [CommRing R]
    (C : ChainComplex (ModuleCat.{max u v} R) ℕ) (n : ℕ) (x : C.X n)
    (h : (C.d n (n - 1)).hom x = 0) : IsCycle R C n x := by
  have hn : (ComplexShape.down ℕ).next n = n - 1 := by
    cases n with
    | zero => exact ChainComplex.next_nat_zero
    | succ m => exact ChainComplex.next_nat_succ m
  have hd : ∀ j, j = n - 1 → (C.d n j).hom x = 0 := by
    rintro j rfl
    exact h
  exact hd _ hn

namespace CycleOrientation

/-- The coefficient of an `n`-simplex in the cycle of an orientation is its sign. -/
theorem signedSum_sign_apply (o : K.CycleOrientation n) (s : K.abstractComplex.Simplex n) :
    K.signedSum n o.sign s = o.sign s :=
  signedSum_apply o.finite o.sign s

/-- The orientation of a finite complex given by a simplicial `n`-cycle in which every
`n`-simplex has a unit coefficient: the sign of a simplex is its coefficient. -/
noncomputable def ofChain (hK : K.faces.Finite) (c : K.abstractComplex.Simplex n →₀ ℤ)
    (hc : ∀ s, IsUnit (c s))
    (hd : ((K.abstractComplex.simplicialChainComplex ℤ).d n (n - 1)).hom c = 0) :
    K.CycleOrientation n where
  finite := hK
  sign s := (hc s).unit
  d_signedSum := by
    have h : K.signedSum n (fun s => (hc s).unit) = c :=
      Finsupp.ext fun s => (signedSum_apply hK _ s).trans (hc s).unit_spec
    rw [h]
    exact hd

/-- The cycle of the orientation given by a cycle `c` with unit coefficients is `c`. -/
theorem signedSum_ofChain (hK : K.faces.Finite) (c : K.abstractComplex.Simplex n →₀ ℤ)
    (hc : ∀ s, IsUnit (c s))
    (hd : ((K.abstractComplex.simplicialChainComplex ℤ).d n (n - 1)).hom c = 0) :
    K.signedSum n (ofChain hK c hc hd).sign = c :=
  Finsupp.ext fun s => (signedSum_apply hK _ s).trans (hc s).unit_spec

/-- The orientations of a finite complex in dimension `n` correspond to the simplicial
`n`-cycles with integer coefficients in which every `n`-simplex has a unit coefficient. -/
noncomputable def chainEquiv (hK : K.faces.Finite) :
    K.CycleOrientation n ≃ {c : K.abstractComplex.Simplex n →₀ ℤ // (∀ s, IsUnit (c s)) ∧
      ((K.abstractComplex.simplicialChainComplex ℤ).d n (n - 1)).hom c = 0} where
  toFun o := ⟨K.signedSum n o.sign,
    fun s => by rw [o.signedSum_sign_apply]; exact (o.sign s).isUnit, o.d_signedSum⟩
  invFun c := ofChain hK c.1 c.2.1 c.2.2
  left_inv o := CycleOrientation.ext (funext fun s => Units.ext
    ((IsUnit.unit_spec _).trans (o.signedSum_sign_apply s)))
  right_inv c := Subtype.ext (signedSum_ofChain hK c.1 c.2.1 c.2.2)

/-- The opposite orientation: every `n`-simplex gets the other orientation. -/
noncomputable def reverse (o : K.CycleOrientation n) : K.CycleOrientation n where
  finite := o.finite
  sign s := -o.sign s
  d_signedSum := by
    have h : K.signedSum n (fun s => -o.sign s) = -K.signedSum n o.sign :=
      Finsupp.ext fun s => by
        rw [signedSum_apply o.finite, Finsupp.neg_apply, o.signedSum_sign_apply, Units.val_neg]
    rw [h]
    exact (((K.abstractComplex.simplicialChainComplex ℤ).d n (n - 1)).hom.map_neg _).trans
      ((congrArg Neg.neg o.d_signedSum).trans neg_zero)

/-- The cycle of the opposite orientation is the opposite cycle. -/
theorem signedSum_reverse (o : K.CycleOrientation n) :
    K.signedSum n o.reverse.sign = -K.signedSum n o.sign :=
  Finsupp.ext fun s => by
    rw [o.reverse.signedSum_sign_apply, Finsupp.neg_apply, o.signedSum_sign_apply]
    exact Units.val_neg _

/-- The cycle of an orientation is a cycle of the simplicial chain complex. -/
theorem isCycle_signedSum (o : K.CycleOrientation n) :
    IsCycle ℤ (K.abstractComplex.simplicialChainComplex ℤ) n (K.signedSum n o.sign) :=
  o.g_signedSum

/-- The fundamental class of an orientation is the homology class of its cycle. -/
theorem fundamentalClass_eq_cycleClass (o : K.CycleOrientation n) :
    o.fundamentalClass =
      cycleClass ℤ (K.abstractComplex.simplicialChainComplex ℤ) n (K.signedSum n o.sign) :=
  (cycleClass_of_isCycle ℤ n _ o.isCycle_signedSum).symm

/-- The fundamental class of the opposite orientation is the opposite class. -/
theorem fundamentalClass_reverse (o : K.CycleOrientation n) :
    o.reverse.fundamentalClass = -o.fundamentalClass := by
  rw [fundamentalClass_eq_cycleClass, fundamentalClass_eq_cycleClass, signedSum_reverse]
  exact cycleClass_neg ℤ n _ o.isCycle_signedSum

end CycleOrientation

end Geometry.SimplicialComplex
