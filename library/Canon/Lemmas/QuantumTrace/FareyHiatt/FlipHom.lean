import Canon.Lemmas.QuantumTrace.FareyHiatt.Balanced
import Canon.Lemmas.QuantumTrace.FareyHiatt.PentagonLattice
import Canon.Lemmas.QuantumTorus.ScaledFlipRelations
import Canon.Lemmas.QuantumTeichmuller.CoordinateChange

/-!
# Hiatt's coordinate changes for ideal triangulations on the Farey set

Let `T` run through the ideal triangulations on a Farey set, with edges indexed by a finite type,
and let `ω` be a unit of a commutative domain `R`. The quantum torus of the lattice of balanced
weights of `T`, with parameter `ω` and the edge form of `T`, is the balanced part of the
Chekhov–Fock algebra with generators `Z i`, `Z i * Z j = ω ^ (2 * σ i j) • Z j * Z i`; its skew
field of fractions is the square root fraction algebra of `T`. This file constructs Hiatt's
coordinate changes between these skew fields for the diagonal exchanges and the re-indexings,
and proves that they satisfy the relations of the extension theorem for diagonal exchanges, so
that they extend in exactly one way to a family of isomorphisms between the square root fraction
algebras of any two triangulations, compatible with composition.

The coordinate change `hiattFlipHom ω hf` of a diagonal exchange in the edge `i` is the monomial
map of the lattice map of the exchange (the lattice map of Chekhov and Fock restricted to
balanced weights) followed by the mutation in the direction of twice the basis weight of `i`: it
sends the monomial `e x` to `F_s (X i) * e (M x)`, where `X i = e (2 e_i)` is the square of the
generator of `i`, `M` is the lattice map, `F` is the dilogarithm ratio with parameter `ω ^ 4` and
`s` is the half of the edge form of `M x` against the basis weight of `i`. It is a scaled quantum
mutation (`Skein.QuantumTorus.FractionField.IsScaledMutation`) for the scale `4`, and the
relations follow from the relations between scaled quantum mutations.

## Main definitions

* `FareySet.IdealTriangulation.hiattFlipHom`: Hiatt's coordinate change of a diagonal exchange.
* `FareySet.IdealTriangulation.hiattReindexHom`: Hiatt's coordinate change of a re-indexing.

## Main results

* `FareySet.IdealTriangulation.hiattFlipHom_toFractionField_e`: the values on the monomials.
* `FareySet.IdealTriangulation.hiattFlipHom_comp_hiattFlipHom_symm`: the coordinate changes of an
  exchange and of the inverse exchange are inverse to each other.
* `FareySet.IdealTriangulation.hiattFlipHom_comp_comm`: the coordinate changes of exchanges in
  two edges with no corner between them commute.
* `FareySet.IdealTriangulation.hiattReindexHom_comp_hiattFlipHom`: compatibility with
  re-indexing.
* `FareySet.IdealTriangulation.hiattFlipHom_pentagon`,
  `FareySet.IdealTriangulation.hiattFlipHom_pentagon_of_isPentagonOf`: the pentagon relation.
* `FareySet.IdealTriangulation.algFlipRelations_balancedFractionField`: the relations of the
  extension theorem.
* `FareySet.IdealTriangulation.existsUnique_algEquiv_balancedFractionField`: the family of
  Hiatt's coordinate changes exists and is unique.
-/

namespace FareySet

namespace IdealTriangulation

open Skein Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*} [Fintype ι] [DecidableEq ι]

section Lattice

variable {T T' : IdealTriangulation G p cusp ι} {i : ι}

omit [IsFareyAction G C] [DecidableEq ι] in
/-- The restricted edge form is alternating. -/
theorem balancedForm_self (T : IdealTriangulation G p cusp ι) (x : T.balancedExponents) :
    T.balancedForm x x = 0 :=
  T.edgeForm_self _

/-- The lattice map of a diagonal exchange on balanced weights carries the restricted edge form
of the second triangulation to that of the first. -/
theorem IsFlip.balancedForm_balancedFlipMap (hf : T.IsFlip T' i) (x y : T'.balancedExponents) :
    T.balancedForm (hf.balancedFlipMap x) (hf.balancedFlipMap y) = T'.balancedForm x y :=
  hf.edgeForm_flipMap _ _

/-- The lattice map of a diagonal exchange on balanced weights is injective. -/
theorem IsFlip.balancedFlipMap_injective (hf : T.IsFlip T' i) :
    Function.Injective hf.balancedFlipMap := fun _ _ h =>
  Subtype.ext (T.flipMap_injective hf.cornerCount_self (congrArg Subtype.val h))

/-- The lattice map of a diagonal exchange reverses twice the basis weight of the exchanged
edge. -/
theorem IsFlip.balancedFlipMap_flipDirection (hf : T.IsFlip T' i) :
    hf.balancedFlipMap (T'.flipDirection i) = -T.flipDirection i := by
  refine Subtype.ext ?_
  rw [hf.coe_balancedFlipMap, coe_flipDirection, map_nsmul,
    T.flipMap_single_self hf.cornerCount_self, AddSubgroup.coe_neg, coe_flipDirection, smul_neg]

/-- The lattice maps on balanced weights of a diagonal exchange and of the inverse exchange
compose to a transvection along twice the basis weight of the exchanged edge. -/
theorem IsFlip.balancedFlipMap_balancedFlipMap (hf : T.IsFlip T' i) (x : T.balancedExponents) :
    hf.balancedFlipMap (hf.symm.balancedFlipMap x) = x - hf.flipShift x • T.flipDirection i := by
  refine Subtype.ext ?_
  rw [hf.coe_balancedFlipMap, hf.symm.coe_balancedFlipMap, hf.flipMap_flipMap,
    AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, coe_flipDirection, ← hf.two_mul_flipShift,
    mul_comm, mul_smul]
  rfl

omit [IsFareyAction G C] [DecidableEq ι] in
/-- The lattice map of a re-indexing on balanced weights carries the restricted edge form of the
re-indexed triangulation to that of the triangulation. -/
theorem balancedForm_balancedReindexMap (T T' : IdealTriangulation G p cusp ι)
    (α : Equiv.Perm ι) (h : T' = T.reindex α) (x y : T'.balancedExponents) :
    T.balancedForm (T.balancedReindexMap T' α h x) (T.balancedReindexMap T' α h y) =
      T'.balancedForm x y := by
  subst h
  exact T.edgeForm_reindexMap α _ _

omit [IsFareyAction G C] [Fintype ι] [DecidableEq ι] in
/-- The lattice map of a re-indexing on balanced weights is injective. -/
theorem balancedReindexMap_injective (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (h : T' = T.reindex α) : Function.Injective (T.balancedReindexMap T' α h) := fun _ _ h' =>
  Subtype.ext (reindexMap_injective α (congrArg Subtype.val h'))

omit [IsFareyAction G C] [Fintype ι] in
/-- The lattice map of a re-indexing by `α` sends twice the basis weight of the edge `j` to
twice the basis weight of the edge `α j`. -/
theorem balancedReindexMap_flipDirection (T T' : IdealTriangulation G p cusp ι)
    (α : Equiv.Perm ι) (h : T' = T.reindex α) (j : ι) :
    T.balancedReindexMap T' α h (T'.flipDirection j) = T.flipDirection (α j) := by
  refine Subtype.ext ?_
  rw [coe_balancedReindexMap, coe_flipDirection, coe_flipDirection, map_nsmul, reindexMap_single]

end Lattice

section Algebra

variable {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) {T T' : IdealTriangulation G p cusp ι}
  {i : ι}

omit [IsDomain R] in
/-- Twice the basis weight of an edge in which a diagonal exchange is possible, with the half of
the edge form against the basis weight of the edge, is a direction of mutation of the quantum
torus of the balanced weights with parameter `ω`, for the dilogarithm parameter `ω ^ 4`. -/
theorem IsFlip.isDirection_flipDirection (hf : T.IsFlip T' i) :
    DilogTwist.IsDirection ω (ω ^ 4) T.balancedForm (T.flipDirection i) hf.flipShift :=
  FractionField.isDirection_of_form_eq (c := 4) (by norm_num) (zpow_ofNat ω 4).symm
    T.balancedForm_self hf.balancedForm_flipDirection

/-- Hiatt's coordinate change of a diagonal exchange, as a homomorphism of the skew fields of
fractions of the quantum tori of the balanced weights: the monomial map of the lattice map of
the exchange followed by the mutation in the direction of twice the basis weight of the
exchanged edge, with dilogarithm parameter `ω ^ 4`. -/
noncomputable def hiattFlipHom (hf : T.IsFlip T' i) :
    FractionField R ω T'.balancedForm →ₐ[R] FractionField R ω T.balancedForm :=
  ((mutationEquiv (ω ^ 4) (T.flipDirection i) hf.flipShift (hf.isDirection_flipDirection ω)
    (T.balancedHeight i) (T.balancedHeight_flipDirection_pos i)) :
      FractionField R ω T.balancedForm →ₐ[R] FractionField R ω T.balancedForm).comp
    (FractionField.mapLattice hf.balancedFlipMap hf.balancedForm_balancedFlipMap
      hf.balancedFlipMap_injective)

/-- The values of Hiatt's coordinate change of a diagonal exchange in the edge `i` on the
generators: the generator of a balanced weight `x` goes to the dilogarithm ratio with parameter
`ω ^ 4` of the square of the generator of `i`, at the half of the edge form of the image weight
against the basis weight of `i`, times the generator of the image of `x` under the lattice map
of the exchange. -/
theorem hiattFlipHom_toFractionField_e (hf : T.IsFlip T' i) (x : T'.balancedExponents) :
    hiattFlipHom (R := R) ω hf (toFractionField ω T'.balancedForm (e ω T'.balancedForm x)) =
      dilogRatio (ω ^ 4)
          (toFractionField ω T.balancedForm (e ω T.balancedForm (T.flipDirection i)))
          (hf.flipShift (hf.balancedFlipMap x)) *
        toFractionField ω T.balancedForm (e ω T.balancedForm (hf.balancedFlipMap x)) := by
  rw [hiattFlipHom, AlgHom.comp_apply, FractionField.mapLattice_toFractionField_e]
  exact mutationEquiv_e (ω ^ 4) _ _ _ _ _ _

/-- Hiatt's coordinate change of a diagonal exchange is a scaled quantum mutation, for the scale
`4` and the dilogarithm parameter `ω ^ 4`, in the direction of twice the basis weight of the
exchanged edge. -/
theorem isScaledMutation_hiattFlipHom (hf : T.IsFlip T' i) :
    FractionField.IsScaledMutation 4 (ω ^ 4) hf.balancedFlipMap (T.flipDirection i) hf.flipShift
      (hiattFlipHom (R := R) ω hf) :=
  ⟨hf.balancedForm_flipDirection, hiattFlipHom_toFractionField_e ω hf⟩

/-- Hiatt's coordinate changes of a diagonal exchange and of the inverse exchange are inverse to
each other. -/
theorem hiattFlipHom_comp_hiattFlipHom_symm (hf : T.IsFlip T' i) :
    (hiattFlipHom (R := R) ω hf).comp (hiattFlipHom ω hf.symm) =
      AlgHom.id R (FractionField R ω T.balancedForm) :=
  FractionField.IsScaledMutation.comp_eq_id (isScaledMutation_hiattFlipHom ω hf)
    (isScaledMutation_hiattFlipHom ω hf.symm) (by norm_num) (zpow_ofNat ω 4).symm
    T.balancedForm_self hf.balancedForm_balancedFlipMap hf.balancedFlipMap_flipDirection
    hf.balancedFlipMap_balancedFlipMap

end Algebra

section Commute

variable {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) {T : IdealTriangulation G p cusp ι}
  {i : ι}

/-- The half of the edge form against the basis weight of an edge `i`, on twice the basis weight
of an edge `k`, is the entry `σ k i` of the adjacency matrix. -/
theorem IsFlip.flipShift_flipDirection {T' : IdealTriangulation G p cusp ι} (hf : T.IsFlip T' i)
    (k : ι) : hf.flipShift (T.flipDirection k) = T.adjacency k i := by
  have h := hf.two_mul_flipShift (T.flipDirection k)
  rw [coe_flipDirection, map_nsmul, AddMonoidHom.smul_apply, edgeForm_single_single] at h
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h
  omega

/-- The lattice map of a diagonal exchange in the edge `i` on twice the basis weight of another
edge `k`. -/
theorem IsFlip.coe_balancedFlipMap_flipDirection {T' : IdealTriangulation G p cusp ι}
    (hf : T.IsFlip T' i) {k : ι} (hk : k ≠ i) :
    (hf.balancedFlipMap (T'.flipDirection k) : ι → ℤ) =
      2 • Pi.single k 1 + (T.cornerCount i k : ℤ) • (2 • Pi.single i (1 : ℤ)) := by
  rw [hf.coe_balancedFlipMap, coe_flipDirection, map_nsmul, T.flipMap_single_of_ne hk,
    nsmul_add, smul_comm]

/-- **Distant diagonal exchanges commute.** Let `i`, `k` be two edges of `T` with no corner
between them, and let the diagonal exchanges in `i` then `k`, and in `k` then `i`, lead to the
same triangulation. Then the two composites of Hiatt's coordinate changes agree. -/
theorem hiattFlipHom_comp_comm {T₁ T₂ T₁₂ : IdealTriangulation G p cusp ι} {k : ι} (hik : i ≠ k)
    (hf₁ : T.IsFlip T₁ i) (hf₂ : T.IsFlip T₂ k) (hf₁₂ : T₁.IsFlip T₁₂ k)
    (hf₂₁ : T₂.IsFlip T₁₂ i) (h1 : T.cornerCount i k = 0) (h2 : T.cornerCount k i = 0) :
    (hiattFlipHom (R := R) ω hf₁).comp (hiattFlipHom ω hf₁₂) =
      (hiattFlipHom ω hf₂).comp (hiattFlipHom ω hf₂₁) := by
  refine FractionField.IsScaledMutation.comp_comm (isScaledMutation_hiattFlipHom ω hf₁)
    (isScaledMutation_hiattFlipHom ω hf₂) (isScaledMutation_hiattFlipHom ω hf₁₂)
    (isScaledMutation_hiattFlipHom ω hf₂₁) (by norm_num) T.balancedForm_self
    hf₁.balancedForm_balancedFlipMap hf₂.balancedForm_balancedFlipMap ?_ ?_ ?_ ?_
  · refine Subtype.ext ?_
    rw [hf₁.coe_balancedFlipMap_flipDirection (Ne.symm hik), h1, coe_flipDirection,
      Nat.cast_zero, zero_smul, add_zero]
  · refine Subtype.ext ?_
    rw [hf₂.coe_balancedFlipMap_flipDirection hik, h2, coe_flipDirection, Nat.cast_zero,
      zero_smul, add_zero]
  · rw [balancedForm_apply, coe_flipDirection, coe_flipDirection, map_nsmul, map_nsmul,
      AddMonoidHom.smul_apply, edgeForm_single_single, adjacency, h1, h2, Nat.cast_zero,
      sub_zero, smul_zero, smul_zero]
  · intro x
    refine Subtype.ext ?_
    rw [hf₁.coe_balancedFlipMap, hf₁₂.coe_balancedFlipMap, hf₂.coe_balancedFlipMap,
      hf₂₁.coe_balancedFlipMap, hf₁.flipMap_eq_of_eq_zero (Ne.symm hik) h1 h2,
      hf₂.flipMap_eq_of_eq_zero hik h2 h1, T.flipMap_comm hik h1 h2]

end Commute

section Reindex

variable {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)

/-- Hiatt's coordinate change of a re-indexing, for a triangulation `T'` equal to the
re-indexing of `T` by the permutation `α`, as a homomorphism of the skew fields of fractions of
the quantum tori of the balanced weights: the monomial map of the lattice map of the
re-indexing. -/
noncomputable def hiattReindexHom (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (h : T' = T.reindex α) :
    FractionField R ω T'.balancedForm →ₐ[R] FractionField R ω T.balancedForm :=
  FractionField.mapLattice (T.balancedReindexMap T' α h) (T.balancedForm_balancedReindexMap T' α h)
    (T.balancedReindexMap_injective T' α h)

omit [IsFareyAction G C] [DecidableEq ι] in
/-- Hiatt's coordinate change of a re-indexing is monomial along the lattice map of the
re-indexing. -/
theorem isMonomial_hiattReindexHom (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (h : T' = T.reindex α) :
    FractionField.IsMonomial (T.balancedReindexMap T' α h) (hiattReindexHom (R := R) ω T T' α h) :=
  fun x => FractionField.mapLattice_toFractionField_e _ _ _ x

omit [IsFareyAction G C] [DecidableEq ι] in
/-- Hiatt's coordinate change of the re-indexing by the identity is the identity. -/
theorem hiattReindexHom_one (T : IdealTriangulation G p cusp ι) (h : T = T.reindex 1) :
    hiattReindexHom (R := R) ω T T 1 h = AlgHom.id R (FractionField R ω T.balancedForm) := by
  have h1 := isMonomial_hiattReindexHom (R := R) ω T T 1 h
  have e : T.balancedReindexMap T 1 h = AddMonoidHom.id T.balancedExponents :=
    AddMonoidHom.ext fun x => Subtype.ext (by
      rw [coe_balancedReindexMap, reindexMap_one]
      rfl)
  rw [e] at h1
  exact h1.ext FractionField.isMonomial_id

omit [IsFareyAction G C] [DecidableEq ι] in
/-- Hiatt's coordinate changes of re-indexings compose. -/
theorem hiattReindexHom_comp (T T' T'' : IdealTriangulation G p cusp ι) (α β : Equiv.Perm ι)
    (h : T' = T.reindex α) (h' : T'' = T'.reindex β) (h'' : T'' = T.reindex (α * β)) :
    (hiattReindexHom (R := R) ω T T' α h).comp (hiattReindexHom ω T' T'' β h') =
      hiattReindexHom ω T T'' (α * β) h'' := by
  have h1 := (isMonomial_hiattReindexHom (R := R) ω T T' α h).comp
    (isMonomial_hiattReindexHom (R := R) ω T' T'' β h')
  have e : (T.balancedReindexMap T' α h).comp (T'.balancedReindexMap T'' β h') =
      T.balancedReindexMap T'' (α * β) h'' :=
    AddMonoidHom.ext fun x => Subtype.ext (by
      rw [AddMonoidHom.comp_apply, coe_balancedReindexMap, coe_balancedReindexMap,
        coe_balancedReindexMap, reindexMap_mul]
      rfl)
  rw [e] at h1
  exact h1.ext (isMonomial_hiattReindexHom ω T T'' (α * β) h'')

variable {T T' : IdealTriangulation G p cusp ι} {i : ι}

/-- **Re-indexing is compatible with Hiatt's coordinate changes of diagonal exchanges.** -/
theorem hiattReindexHom_comp_hiattFlipHom (hf : T.IsFlip T' i)
    {U U' : IdealTriangulation G p cusp ι} (α : Equiv.Perm ι) (hU : U = T.reindex α)
    (hU' : U' = T'.reindex α) (hf' : U.IsFlip U' (α.symm i)) :
    (hiattReindexHom (R := R) ω T U α hU).comp (hiattFlipHom ω hf') =
      (hiattFlipHom ω hf).comp (hiattReindexHom ω T' U' α hU') := by
  have e1 : (T.balancedReindexMap U α hU).comp hf'.balancedFlipMap =
      hf.balancedFlipMap.comp (T'.balancedReindexMap U' α hU') := by
    refine AddMonoidHom.ext fun x => Subtype.ext ?_
    subst hU
    exact T.reindexMap_flipMap α i _
  have e2 : T.balancedReindexMap U α hU (U.flipDirection (α.symm i)) = T.flipDirection i := by
    rw [balancedReindexMap_flipDirection, Equiv.apply_symm_apply]
  have h1 := FractionField.IsMonomial.comp_isScaledMutation (by norm_num)
    (isMonomial_hiattReindexHom (R := R) ω T U α hU) (T.balancedForm_balancedReindexMap U α hU)
    (isScaledMutation_hiattFlipHom ω hf') (s' := hf.flipShift) (by
      rw [e2]
      exact hf.balancedForm_flipDirection)
  have h2 := FractionField.IsScaledMutation.comp_isMonomial
    (isScaledMutation_hiattFlipHom (R := R) ω hf) (isMonomial_hiattReindexHom ω T' U' α hU')
  rw [e1, e2] at h1
  exact h1.ext h2

end Reindex

section Pentagon

variable {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) {T T' : IdealTriangulation G p cusp ι}
  {i : ι}

/-- The lattice map on balanced weights of a diagonal exchange in the edge `i`, on twice the
basis weight of an edge `k` that has exactly one corner in common with `i`: twice the basis
weight of `i` is added when the half of the edge form against `i` is `-1` there. -/
theorem IsFlip.balancedFlipMap_flipDirection_of_add_eq_one (hf : T.IsFlip T' i) {k : ι}
    (hk : k ≠ i) (hc : T.cornerCount i k + T.cornerCount k i = 1) :
    hf.balancedFlipMap (T'.flipDirection k) =
      T.flipDirection k + if hf.flipShift (T.flipDirection k) = -1 then T.flipDirection i
        else 0 := by
  have h : (T.cornerCount i k = 1 ∧ T.cornerCount k i = 0) ∨
      (T.cornerCount i k = 0 ∧ T.cornerCount k i = 1) := by omega
  refine Subtype.ext ?_
  rw [hf.coe_balancedFlipMap_flipDirection hk, hf.flipShift_flipDirection, adjacency]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, if_pos (by norm_num)]
    simp [coe_flipDirection]
  · rw [h1, h2, if_neg (by norm_num)]
    simp [coe_flipDirection]

/-- **The pentagon relation.** Let `i`, `k` be two edges of `T₀` with exactly one corner between
them. If five diagonal exchanges, alternately in `i` and in `k`, lead from `T₀` to `T₀` with the
indices `i` and `k` exchanged, then the composite of Hiatt's five coordinate changes is the
coordinate change of that re-indexing. -/
theorem hiattFlipHom_pentagon {T₀ T₁ T₂ T₃ T₄ T₅ : IdealTriangulation G p cusp ι} {k : ι}
    (hik : i ≠ k) (hf₀ : T₀.IsFlip T₁ i) (hf₁ : T₁.IsFlip T₂ k) (hf₂ : T₂.IsFlip T₃ i)
    (hf₃ : T₃.IsFlip T₄ k) (hf₄ : T₄.IsFlip T₅ i) (hT₅ : T₅ = T₀.reindex (Equiv.swap i k))
    (hc : T₀.cornerCount i k + T₀.cornerCount k i = 1) :
    (hiattFlipHom (R := R) ω hf₀).comp ((hiattFlipHom ω hf₁).comp ((hiattFlipHom ω hf₂).comp
      ((hiattFlipHom ω hf₃).comp (hiattFlipHom ω hf₄)))) =
        hiattReindexHom ω T₀ T₅ (Equiv.swap i k) hT₅ := by
  have c₁ := hf₀.cornerCount_add_cornerCount hc
  have c₂ := hf₁.cornerCount_add_cornerCount c₁
  have c₃ := hf₂.cornerCount_add_cornerCount c₂
  have c₄ := hf₃.cornerCount_add_cornerCount c₃
  have hab : hf₀.flipShift (T₀.flipDirection k) = 1 ∨
      hf₀.flipShift (T₀.flipDirection k) = -1 := by
    rw [hf₀.flipShift_flipDirection, adjacency]
    omega
  have hab' : T₀.edgeForm (Pi.single i 1) (Pi.single k 1) = 1 ∨
      T₀.edgeForm (Pi.single i 1) (Pi.single k 1) = -1 := by
    rw [edgeForm_single_single, adjacency]
    omega
  have hPa : reindexMap (Equiv.swap i k) (Pi.single i 1) = Pi.single k (1 : ℤ) := by
    rw [reindexMap_single, Equiv.swap_apply_left]
  have hPb : reindexMap (Equiv.swap i k) (Pi.single k 1) = Pi.single i (1 : ℤ) := by
    rw [reindexMap_single, Equiv.swap_apply_right]
  have hPx : ∀ x : ι → ℤ, ∃ m n : ℤ, reindexMap (Equiv.swap i k) x =
      x + m • Pi.single i (1 : ℤ) + n • Pi.single k (1 : ℤ) := by
    intro x
    refine ⟨x k - x i, x i - x k, ?_⟩
    ext j
    rw [reindexMap_apply, Equiv.symm_swap]
    by_cases hji : j = i
    · subst hji
      simp [Pi.single_eq_of_ne hik]
    · by_cases hjk : j = k
      · subst hjk
        simp [Pi.single_eq_of_ne (Ne.symm hik)]
      · simp [Equiv.swap_apply_of_ne_of_ne hji hjk, Pi.single_eq_of_ne hji,
          Pi.single_eq_of_ne hjk]
  have hPiso : ∀ x y : ι → ℤ, T₀.edgeForm (reindexMap (Equiv.swap i k) x)
      (reindexMap (Equiv.swap i k) y) = T₅.edgeForm x y := by
    intro x y
    rw [hT₅]
    exact T₀.edgeForm_reindexMap (Equiv.swap i k) x y
  have hP := FractionField.IsScaledMutation.pentagon
    (P := T₀.balancedReindexMap T₅ (Equiv.swap i k) hT₅)
    (isScaledMutation_hiattFlipHom (R := R) ω hf₀) (isScaledMutation_hiattFlipHom ω hf₁)
    (isScaledMutation_hiattFlipHom ω hf₂) (isScaledMutation_hiattFlipHom ω hf₃)
    (isScaledMutation_hiattFlipHom ω hf₄) (by norm_num) (zpow_ofNat ω 4).symm
    T₀.balancedForm_self hf₀.balancedForm_balancedFlipMap hf₁.balancedForm_balancedFlipMap
    hf₂.balancedForm_balancedFlipMap hf₃.balancedForm_balancedFlipMap
    hf₄.balancedForm_balancedFlipMap hf₀.balancedFlipMap_flipDirection
    hf₁.balancedFlipMap_flipDirection hf₂.balancedFlipMap_flipDirection
    hf₃.balancedFlipMap_flipDirection hf₄.balancedFlipMap_flipDirection
    (hf₀.balancedFlipMap_flipDirection_of_add_eq_one (Ne.symm hik) hc)
    (hf₁.balancedFlipMap_flipDirection_of_add_eq_one hik c₁)
    (hf₂.balancedFlipMap_flipDirection_of_add_eq_one (Ne.symm hik) c₂)
    (hf₃.balancedFlipMap_flipDirection_of_add_eq_one hik c₃)
    (hf₄.balancedFlipMap_flipDirection_of_add_eq_one (Ne.symm hik) c₄) hab ?_ ?_
    (T₀.balancedForm_balancedReindexMap T₅ (Equiv.swap i k) hT₅) ?_
  · exact hP.ext (isMonomial_hiattReindexHom ω T₀ T₅ (Equiv.swap i k) hT₅)
  · rw [balancedReindexMap_flipDirection, Equiv.swap_apply_right]
  · rw [balancedReindexMap_flipDirection, Equiv.swap_apply_left]
  · intro y hya hyb
    refine Subtype.ext ?_
    have hyk : T₅.edgeForm (y : ι → ℤ) (Pi.single k 1) = 0 := by
      rw [balancedForm_apply, coe_flipDirection, map_nsmul] at hya
      simpa using hya
    have hyi : T₅.edgeForm (y : ι → ℤ) (Pi.single i 1) = 0 := by
      rw [balancedForm_apply, coe_flipDirection, map_nsmul] at hyb
      simpa using hyb
    exact FractionField.IsPentagonStep.comp_eq_of_orthogonal T₀.edgeForm_self
      (hf₀.isPentagonStep (Ne.symm hik) hc) (hf₁.isPentagonStep hik c₁)
      (hf₂.isPentagonStep (Ne.symm hik) c₂) (hf₃.isPentagonStep hik c₃)
      (hf₄.isPentagonStep (Ne.symm hik) c₄) hab' hPa hPb hPx hPiso hyi hyk

/-- **The pentagon relation around a pentagon.** Let the edges `i` and `k` of `T` be the two
diagonals from one vertex of a pentagon. Exchanging `k` then `i` leads to a triangulation `P`,
and exchanging `i`, then `k`, then `i` leads to `P` with the indices `i` and `k` exchanged; the
two composites of Hiatt's coordinate changes agree, up to the coordinate change of that
re-indexing. -/
theorem hiattFlipHom_pentagon_of_isPentagonOf {T₁ T₂ T₂₁ P P' : IdealTriangulation G p cusp ι}
    {k : ι} {p₁ p₂ p₃ p₄ p₅ : C} (hik : k ≠ i) (hp : T.IsPentagonOf i k p₁ p₂ p₃ p₄ p₅)
    (h₁ : T.IsFlip T₁ k) (h₂ : T.IsFlip T₂ i) (h₁₂ : T₁.IsFlip P i) (h₂₁ : T₂.IsFlip T₂₁ k)
    (hP' : P' = P.reindex (Equiv.swap i k)) (h₃ : T₂₁.IsFlip P' i) :
    (hiattFlipHom (R := R) ω h₁).comp
        ((hiattFlipHom ω h₁₂).comp (hiattReindexHom ω P P' (Equiv.swap i k) hP')) =
      (hiattFlipHom ω h₂).comp ((hiattFlipHom ω h₂₁).comp (hiattFlipHom ω h₃)) := by
  have hcT := hp.cornerCount_add_cornerCount
  rw [add_comm] at hcT
  have hcT₁ := h₁.cornerCount_add_cornerCount hcT
  have hcP := h₁₂.cornerCount_add_cornerCount hcT₁
  rw [add_comm] at hcP
  have pent := hiattFlipHom_pentagon (R := R) ω (Ne.symm hik) h₁₂.symm h₁.symm h₂ h₂₁ h₃ hP' hcP
  rw [← pent, ← AlgHom.comp_assoc (hiattFlipHom ω h₁₂), hiattFlipHom_comp_hiattFlipHom_symm,
    AlgHom.id_comp, ← AlgHom.comp_assoc, hiattFlipHom_comp_hiattFlipHom_symm, AlgHom.id_comp]

end Pentagon

section Family

variable {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)

/-- **The relations between Hiatt's coordinate changes.** Hiatt's coordinate changes of the
diagonal exchanges and of the re-indexings, between the skew fields of fractions of the quantum
tori of the balanced weights of the ideal triangulations, satisfy the relations of the extension
theorem. -/
theorem algFlipRelations_balancedFractionField :
    AlgFlipRelations R
      (fun T : IdealTriangulation G p cusp ι => FractionField R ω T.balancedForm)
      (fun _ _ _ h => hiattFlipHom ω h) (hiattReindexHom ω) where
  reindex_one T h := hiattReindexHom_one ω T h
  reindex_comp T T' T'' α β h h' h'' := hiattReindexHom_comp ω T T' T'' α β h h' h''
  flip_symm _ _ _ h _ := hiattFlipHom_comp_hiattFlipHom_symm ω h
  flip_reindex _ _ _ _ _ α h hU hU' h' := hiattReindexHom_comp_hiattFlipHom ω h α hU hU' h'
  flip_distant _ _ _ _ _ _ h₁ h₂ h₁₂ h₂₁ hki hd :=
    hiattFlipHom_comp_comm ω hki h₁ h₂ h₁₂ h₂₁ hd.cornerCount_eq_zero.2 hd.cornerCount_eq_zero.1
  flip_pentagon _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₁₂ h₂₁ hU h₃ hki hp :=
    hiattFlipHom_pentagon_of_isPentagonOf ω hki hp h₁ h₂ h₁₂ h₂₁ hU h₃

/-- **The family of Hiatt's coordinate changes.** The skew fields of fractions of the quantum
tori of the balanced weights of the ideal triangulations of a surface are related by exactly one
family of isomorphisms of algebras `Φ T T'`, from the algebra of `T'` to the algebra of `T`, that
is compatible with composition, is Hiatt's coordinate change of the exchange when `T'` is
obtained from `T` by a diagonal exchange, and is the coordinate change of the re-indexing when
`T'` is a re-indexing of `T`. -/
theorem existsUnique_algEquiv_balancedFractionField :
    ∃! Φ : ∀ T T' : IdealTriangulation G p cusp ι,
        FractionField R ω T'.balancedForm ≃ₐ[R] FractionField R ω T.balancedForm,
      (∀ (T T' T'' : IdealTriangulation G p cusp ι) (x : FractionField R ω T''.balancedForm),
        Φ T T' (Φ T' T'' x) = Φ T T'' x) ∧
      (∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i)
        (x : FractionField R ω T'.balancedForm), Φ T T' x = hiattFlipHom ω h x) ∧
      ∀ (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : T' = T.reindex α)
        (x : FractionField R ω T'.balancedForm), Φ T T' x = hiattReindexHom ω T T' α h x :=
  (algFlipRelations_balancedFractionField (G := G) (p := p) (cusp := cusp) (ι := ι) (R := R)
    ω).existsUnique_family

end Family

end IdealTriangulation

end FareySet
