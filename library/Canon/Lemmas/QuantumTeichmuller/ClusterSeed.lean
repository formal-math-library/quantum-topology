import Canon.QuantumTeichmuller.ClusterSeed
import Canon.Cluster.ExchangeMatrix
import Canon.Cluster.QuantumXMutation
import Canon.Lemmas.Cluster.SeedCoordinates
import Canon.Lemmas.QuantumTeichmuller.InnerGenerators
import Canon.Lemmas.QuantumTorus.InverseParameter
import Canon.Lemmas.QuantumTorus.OrderedMonomials
import Mathlib.LinearAlgebra.StdBasis

/-!
# The cluster seed of an ideal triangulation and the Chekhov–Fock algebra

The quantum torus of the cluster seed of an ideal triangulation `T`, with parameter `q`, is the
Chekhov–Fock algebra on the inner edges of `T` with parameter `q⁻¹`: the exchange matrix is the
opposite of the adjacency matrix. This file identifies their skew fields of fractions, shows that
a diagonal exchange in an edge that is a side of no self-folded triangle, before or after, mutates
the exchange matrix, and turns the formula of Chekhov and Fock for the coordinate change of such
a diagonal exchange into the quantum mutation formula of Fock and Goncharov.

## Main definitions and results

* `FareySet.IdealTriangulation.exchangeForm_apply`: the form of the seed is the opposite of the
  edge form on the inner edges.
* `FareySet.IdealTriangulation.seedEquiv`: the identification of the skew fields of fractions.
* `FareySet.IdealTriangulation.IsFlip.label_ne_of_forall_isSelfFoldedTriangle`: without
  self-folded triangles along the exchanged edge, no two adjacent sides of the square of a
  diagonal exchange are the same edge.
* `FareySet.IdealTriangulation.IsFlip.exchangeMatrix_eq`: the exchange matrix is mutated.
* `FareySet.IdealTriangulation.isSeedCoordinates_xGen`: the cluster coordinates of the inner
  edges are the cluster coordinates of a seed with the exchange matrix of the triangulation,
  restricted to the inner edges, and multipliers `1`.
* `FareySet.IdealTriangulation.isQuantumXMutation_of_flip`: the formula of Chekhov and Fock gives
  the quantum mutation of cluster coordinates.
* `FareySet.IdealTriangulation.isCoordinateChange_of_innerFlipHom`: a family compatible with
  composition that restricts the coordinate changes of the diagonal exchanges is a family of
  Chekhov–Fock coordinate changes.
* `FareySet.IdealTriangulation.IsCoordinateChange.apply_of_forall_isSelfFoldedTriangle`: on a
  diagonal exchange without self-folded triangles such a family is given by the formula of
  Chekhov and Fock in the adjacency numbers alone.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

section SelfFolded

variable {T T' : IdealTriangulation G p cusp ι} {i : ι} {v₁ v₂ v₃ v₄ : C}

/-- If the edge `i` is a side of no self-folded triangle before or after a diagonal exchange in
`i`, then no two adjacent sides of the square in which the exchange takes place are lifts of the
same edge. -/
theorem IsFlip.label_ne_of_forall_isSelfFoldedTriangle [IsFareyAction G C] (hf : T.IsFlip T' i)
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i)
    (h : ∀ a b c : C, T.IsSelfFoldedTriangle a b c →
      T.label s(a, b) ≠ some i ∧ T.label s(b, c) ≠ some i ∧ T.label s(c, a) ≠ some i)
    (h' : ∀ a b c : C, T'.IsSelfFoldedTriangle a b c →
      T'.label s(a, b) ≠ some i ∧ T'.label s(b, c) ≠ some i ∧ T'.label s(c, a) ≠ some i) :
    T.label s(v₁, v₂) ≠ T.label s(v₂, v₃) ∧ T.label s(v₂, v₃) ≠ T.label s(v₃, v₄) ∧
      T.label s(v₃, v₄) ≠ T.label s(v₄, v₁) ∧ T.label s(v₄, v₁) ≠ T.label s(v₁, v₂) := by
  obtain ⟨s1, s2, s3, s4⟩ := hf.label_side_ne hq hi
  obtain ⟨q1, q2, e1', e2', e3', e4', e5'⟩ := hf.isLiftedSquare hq hi
  have hd := hf.label_diagonal hq hi
  obtain ⟨p1, p2, e1, e2, e3, e4, e5⟩ := hq
  have l12 := hf.label_eq_of_label_ne e1 s1
  have l23 := hf.label_eq_of_label_ne e2 s2
  have l34 := hf.label_eq_of_label_ne e3 s3
  have l41 := hf.label_eq_of_label_ne e4 s4
  have e5s : T.IsEdge s(v₄, v₂) := by rwa [Sym2.eq_swap]
  have his : T.label s(v₄, v₂) = some i := by rwa [Sym2.eq_swap]
  have e5s' : T'.IsEdge s(v₁, v₃) := by rwa [Sym2.eq_swap]
  have hds : T'.label s(v₃, v₁) = some i := by rwa [Sym2.eq_swap]
  exact ⟨fun h12 =>
      (h' v₁ v₂ v₃ ⟨p1, e4', e1', e5', Or.inl (by rw [l12, l23, h12])⟩).2.2 hds,
    fun h23 => (h v₂ v₃ v₄ ⟨q1, e2, e3, e5s, Or.inl h23⟩).2.2 his,
    fun h34 => (h' v₃ v₄ v₁ ⟨p2, e2', e3', e5s', Or.inl (by rw [l34, l41, h34])⟩).2.2 hd,
    fun h41 => (h v₄ v₁ v₂ ⟨q2, e4, e1, e5, Or.inl h41⟩).2.2 hi⟩

end SelfFolded

section Mutation

variable {T T' : IdealTriangulation G p cusp ι} {i : ι}

/-- The integer identity behind the mutation of the exchange matrix. -/
theorem mutation_aux {x z : ℤ} {cj ck : ℕ} (h1 : 0 ≤ x → cj = 0) (h2 : x < 0 → x = -(cj : ℤ))
    (h3 : 0 ≤ z → ck = 0) (h4 : z < 0 → z = -(ck : ℤ)) :
    (cj : ℤ) * z - ck * x = (|x| * z - x * |z|) / 2 := by
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 z with hz | hz
  · rw [h1 hx, h3 hz, abs_of_nonneg hx, abs_of_nonneg hz]
    have e : x * z - x * z = 2 * 0 := by ring
    rw [e, Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast
    ring
  · have hk : (ck : ℤ) = -z := by rw [h4 hz, neg_neg]
    rw [h1 hx, hk, abs_of_nonneg hx, abs_of_neg hz]
    have e : x * z - x * -z = 2 * (x * z) := by ring
    rw [e, Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast
    ring
  · have hj : (cj : ℤ) = -x := by rw [h2 hx, neg_neg]
    rw [hj, h3 hz, abs_of_neg hx, abs_of_nonneg hz]
    have e : -x * z - x * z = 2 * (-x * z) := by ring
    rw [e, Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast
    ring
  · have hj : (cj : ℤ) = -x := by rw [h2 hx, neg_neg]
    have hk : (ck : ℤ) = -z := by rw [h4 hz, neg_neg]
    rw [hj, hk, abs_of_neg hx, abs_of_neg hz]
    have e : -x * z - x * -z = 2 * 0 := by ring
    rw [e, Int.mul_ediv_cancel_left _ (by norm_num)]
    ring

/-- A diagonal exchange in an edge `i` that is a side of no self-folded triangle, before or
after, mutates the exchange matrix of the seed in the direction `i`. -/
theorem IsFlip.exchangeMatrix_eq [IsFareyAction G C] [DecidableEq ι] (hf : T.IsFlip T' i)
    (h : ∀ a b c : C, T.IsSelfFoldedTriangle a b c →
      T.label s(a, b) ≠ some i ∧ T.label s(b, c) ≠ some i ∧ T.label s(c, a) ≠ some i)
    (h' : ∀ a b c : C, T'.IsSelfFoldedTriangle a b c →
      T'.label s(a, b) ≠ some i ∧ T'.label s(b, c) ≠ some i ∧ T'.label s(c, a) ≠ some i) :
    T'.exchangeMatrix = Cluster.matrixMutation id T.exchangeMatrix i := by
  classical
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ v₂ v₄ =>
    obtain ⟨v₁, v₃, hq, -, -⟩ := hf.exists_isLiftedSquare hs
    obtain ⟨h12, h23, h34, h41⟩ := hf.label_ne_of_forall_isSelfFoldedTriangle hq hs h h'
    have hc := fun l => hq.cornerCount_of_adjacent_ne hs h12 h23 h34 h41 l
    have hin : ∀ l, T'.IsInnerEdge l ↔ T.IsInnerEdge l := fun l => (hf.isInnerEdge_iff l).symm
    have hi : T.IsInnerEdge i := hf.isInnerEdge
    ext j k
    simp only [exchangeMatrix, Cluster.matrixMutation, Matrix.of_apply, id, hin]
    by_cases hji : j = i
    · rw [if_pos (Or.inl hji)]
      by_cases hk : T.IsInnerEdge j ∧ T.IsInnerEdge k
      · have e : T'.adjacency i k = -T.adjacency i k := by
          rw [T'.adjacency_antisymm i k, hf.adjacency_right k, neg_neg]
          exact T.adjacency_antisymm k i
        rw [if_pos hk, if_pos hk, hji, e]
      · rw [if_neg hk, if_neg hk, neg_zero]
    · by_cases hki : k = i
      · rw [if_pos (Or.inr hki)]
        by_cases hk : T.IsInnerEdge j ∧ T.IsInnerEdge k
        · rw [if_pos hk, if_pos hk, hki, hf.adjacency_right]
        · rw [if_neg hk, if_neg hk, neg_zero]
      · rw [if_neg (not_or.mpr ⟨hji, hki⟩)]
        by_cases hj : T.IsInnerEdge j
        · by_cases hk : T.IsInnerEdge k
          · rw [if_pos ⟨hj, hk⟩, if_pos ⟨hj, hk⟩, if_pos ⟨hj, hi⟩, if_pos ⟨hi, hk⟩,
              hf.adjacency_of_ne hji hki, T.adjacency_antisymm i k, neg_neg, abs_neg]
            have key := mutation_aux (hc j).1 (hc j).2 (hc k).1 (hc k).2
            have e : |T.adjacency j i| * T.adjacency k i + -T.adjacency j i * |T.adjacency k i| =
                |T.adjacency j i| * T.adjacency k i - T.adjacency j i * |T.adjacency k i| := by
              ring
            rw [e, ← key]
            ring
          · simp [hk]
        · simp [hj]

end Mutation

section Seed

open Skein Skein.QuantumTorus

variable [Fintype ι] (T : IdealTriangulation G p cusp ι)

/-- The form of the cluster seed of a triangulation is the opposite of its edge form on the
inner edges. -/
theorem exchangeForm_apply (a b : {i : ι // T.IsInnerEdge i} → ℤ) :
    T.exchangeForm a b = -T.edgeFormInner a b := by
  classical
  rw [edgeFormInner_apply, edgeForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change T.exchangeMatrix i j * (T.innerExtend a i * T.innerExtend b j) = _
  by_cases hi : T.IsInnerEdge i
  · by_cases hj : T.IsInnerEdge j
    · simp only [exchangeMatrix, Matrix.of_apply, if_pos (And.intro hi hj)]
      ring
    · rw [innerExtend_apply_of_not T b hj]
      ring
  · rw [innerExtend_apply_of_not T a hi]
    ring

/-- The form of the cluster seed of a triangulation is alternating. -/
theorem exchangeForm_self (a : {i : ι // T.IsInnerEdge i} → ℤ) : T.exchangeForm a a = 0 := by
  rw [exchangeForm_apply, edgeFormInner_apply, edgeForm_self, neg_zero]

/-- The form of the cluster seed of a triangulation on the basis weights of two inner edges is
the entry of the exchange matrix. -/
theorem exchangeForm_single_single [DecidableEq ι] {i j : ι} (hi : T.IsInnerEdge i)
    (hj : T.IsInnerEdge j) :
    T.exchangeForm (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1)
      (Pi.single (⟨j, hj⟩ : {i : ι // T.IsInnerEdge i}) 1) = T.exchangeMatrix i j := by
  classical
  rw [exchangeForm_apply, edgeFormInner_apply, innerExtend_single, innerExtend_single,
    edgeForm_single_single]
  simp only [exchangeMatrix, Matrix.of_apply, if_pos (And.intro hi hj)]

variable {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- The identification of the skew field of fractions of the quantum torus of the cluster seed
of a triangulation, with parameter `q`, with the fraction algebra of its Chekhov–Fock algebra on
the inner edges, with parameter `q⁻¹`. -/
noncomputable def seedEquiv : FractionField R q T.exchangeForm ≃ₐ[R] T.InnerFractionAlgebra R q⁻¹ :=
  FractionField.invParamEquiv (ω := T.exchangeForm) (ω' := T.edgeFormInner)
    (fun a b => by rw [exchangeForm_apply, neg_neg])

/-- The cluster coordinate of an inner edge is the generator of the quantum torus of the seed
attached to the basis weight of that edge. -/
theorem xGen_of_isInnerEdge [DecidableEq ι] {i : ι} (hi : T.IsInnerEdge i) :
    T.xGen q i = toFractionField (R := R) q T.exchangeForm
      (e q T.exchangeForm (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1)) :=
  dif_pos hi

/-- The cluster coordinate of a boundary edge is `1`. -/
theorem xGen_of_not_isInnerEdge [DecidableEq ι] {i : ι} (hi : ¬ T.IsInnerEdge i) :
    T.xGen (R := R) q i = 1 :=
  dif_neg hi

/-- The identification sends the cluster coordinate of an inner edge to the generator of that
edge. -/
theorem seedEquiv_xGen [DecidableEq ι] (i : ι) (hi : T.IsInnerEdge i) :
    T.seedEquiv q (T.xGen q i) = T.innerFractionGen q⁻¹ i hi := by
  rw [xGen_of_isInnerEdge T q hi]
  exact FractionField.invParamEquiv_toFractionField_e _ _

end Seed

section Coordinates

open Skein Skein.QuantumTorus

variable [Fintype ι] [DecidableEq ι] (T : IdealTriangulation G p cusp ι) {R : Type*} [CommRing R]
  [IsDomain R] (q : Rˣ)

omit [Fintype ι] [DecidableEq ι] in
/-- The exchange matrix of a triangulation is antisymmetric. -/
theorem exchangeMatrix_antisymm (i j : ι) : T.exchangeMatrix i j = -T.exchangeMatrix j i := by
  classical
  simp only [exchangeMatrix, Matrix.of_apply]
  by_cases h : T.IsInnerEdge i ∧ T.IsInnerEdge j
  · rw [if_pos h, if_pos h.symm, T.adjacency_antisymm i j]
  · rw [if_neg h, if_neg fun h' => h h'.symm, neg_zero]

/-- The cluster coordinates of a triangulation are not zero. -/
theorem xGen_ne_zero (i : ι) : T.xGen (R := R) q i ≠ 0 := by
  by_cases hi : T.IsInnerEdge i
  · rw [xGen_of_isInnerEdge T q hi]
    exact toFractionField_ne_zero (e_ne_zero _)
  · rw [xGen_of_not_isInnerEdge T q hi]
    exact one_ne_zero

/-- The cluster coordinates of a triangulation commute up to the powers of `q` given by the
exchange matrix. -/
theorem xGen_mul_xGen (i j : ι) :
    T.xGen q i * T.xGen q j =
      ((q ^ (2 * T.exchangeMatrix i j) : Rˣ) : R) • (T.xGen q j * T.xGen q i) := by
  by_cases hi : T.IsInnerEdge i
  · by_cases hj : T.IsInnerEdge j
    · have h : T.exchangeMatrix i j - T.exchangeMatrix j i = 2 * T.exchangeMatrix i j := by
        rw [exchangeMatrix_antisymm T j i]
        ring
      rw [xGen_of_isInnerEdge T q hi, xGen_of_isInnerEdge T q hj, ← h,
        ← exchangeForm_single_single T hi hj, ← exchangeForm_single_single T hj hi]
      have key := congrArg (toFractionField (R := R) q T.exchangeForm)
        (e_mul_e_comm (R := R) (q := q) (ω := T.exchangeForm)
          (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1) (Pi.single ⟨j, hj⟩ 1))
      rw [map_mul, map_smul, map_mul] at key
      exact key
    · have h0 : T.exchangeMatrix i j = 0 := by
        simp only [exchangeMatrix, Matrix.of_apply, if_neg (fun hc : _ ∧ _ => hj hc.2)]
      rw [xGen_of_not_isInnerEdge T q hj, h0, mul_zero, zpow_zero, Units.val_one, one_smul,
        mul_one, one_mul]
  · have h0 : T.exchangeMatrix i j = 0 := by
      simp only [exchangeMatrix, Matrix.of_apply, if_neg (fun hc : _ ∧ _ => hi hc.1)]
    rw [xGen_of_not_isInnerEdge T q hi, h0, mul_zero, zpow_zero, Units.val_one, one_smul,
      mul_one, one_mul]

/-- A subalgebra of the skew field of fractions of the quantum torus of the seed that contains
the cluster coordinates of the inner edges and is closed under inverses is the whole skew
field. -/
theorem eq_top_of_xGen_mem (S : Subalgebra R (FractionField R q T.exchangeForm))
    (h : ∀ i : ι, T.IsInnerEdge i → T.xGen q i ∈ S) (hinv : ∀ x ∈ S, x⁻¹ ∈ S) : S = ⊤ := by
  classical
  have hP : ∀ P : Skein.QuantumTorus R q T.exchangeForm,
      (toFractionField q T.exchangeForm P : FractionField R q T.exchangeForm) ∈ S := by
    refine FractionField.toFractionField_mem_of_closure (q := q) (ω := T.exchangeForm) S
      (Set.range fun i : {i : ι // T.IsInnerEdge i} => (Pi.single i 1 : _ → ℤ)) ?_ ?_
    · rw [eq_top_iff]
      intro a _
      have ha : a = ∑ i, a i • (Pi.single i 1 : {i : ι // T.IsInnerEdge i} → ℤ) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [ha]
      exact AddSubgroup.sum_mem _ fun i _ =>
        AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
    · rintro _ ⟨⟨i, hi⟩, rfl⟩
      have h1 := h i hi
      have h2 := hinv _ h1
      rw [xGen_of_isInnerEdge T q hi] at h1 h2
      refine ⟨h1, ?_⟩
      have h3 := FractionField.inv_toFractionField_e (R := R) (q := q) (ω := T.exchangeForm)
        (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1)
      rw [exchangeForm_self, zpow_zero, Units.val_one, one_smul] at h3
      rw [← h3]
      exact h2
  rw [eq_top_iff]
  intro x _
  obtain ⟨P, Q, -, rfl⟩ := FractionField.exists_eq_inv_mul (q := q) (ω := T.exchangeForm) x
  exact S.mul_mem (hinv _ (hP Q)) (hP P)

/-- The ordered Laurent monomials in the cluster coordinates of the inner edges of a
triangulation, for any enumeration of the inner edges, are linearly independent. -/
theorem linearIndependent_prod_xGen_zpow (l : List {h : ι // T.IsInnerEdge h}) (hl : l.Nodup)
    (hmem : ∀ h, h ∈ l) :
    LinearIndependent R fun a : {h : ι // T.IsInnerEdge h} → ℤ =>
      (l.map fun h : {h : ι // T.IsInnerEdge h} => T.xGen (R := R) q h ^ a h).prod := by
  have h := FractionField.linearIndependent_prod_zpow (R := R) (q := q) (ω := T.exchangeForm)
    (fun i => T.exchangeForm_self _) l hl hmem
  have hx : ∀ h : {h : ι // T.IsInnerEdge h}, T.xGen (R := R) q h =
      toFractionField q T.exchangeForm (e q T.exchangeForm (Pi.single h 1)) := fun h =>
    xGen_of_isInnerEdge T q h.2
  simp only [hx]
  exact h

/-- The cluster coordinates of the inner edges of a triangulation are the cluster coordinates of
a seed with multipliers `1` whose exchange matrix is that of the triangulation, restricted to
the inner edges: the lattice of the seed is the group of integer weights on the inner edges with
the exchange form, its basis consists of the basis weights of the inner edges, on which the form
takes the entries of the exchange matrix, and the cluster coordinate of an inner edge is the
generator of its basis weight. The inner edges may be given by any predicate equivalent to being
an inner edge. -/
theorem isSeedCoordinates_xGen {p : ι → Prop} (hp : ∀ h, p h ↔ T.IsInnerEdge h) :
    Cluster.IsSeedCoordinates q 1 (T.exchangeMatrix.submatrix Subtype.val Subtype.val)
      (fun h : {h : ι // p h} => T.xGen (R := R) q h) := by
  obtain rfl : p = T.IsInnerEdge := funext fun h => propext (hp h)
  refine ⟨inferInstance, Pi.basisFun ℤ {h : ι // T.IsInnerEdge h}, fun a b => ?_, fun a => ?_⟩
  · rw [Pi.basisFun_apply, Pi.basisFun_apply, Pi.one_apply, Nat.cast_one, mul_one,
      exchangeForm_single_single T a.2 b.2, Matrix.submatrix_apply]
  · rw [Pi.basisFun_apply]
    exact xGen_of_isInnerEdge T q a.2

end Coordinates

section XMutation

open Skein Skein.QuantumTorus

variable [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)
  {T T' : IdealTriangulation G p cusp ι} {i : ι}

/-- **The formula of Chekhov and Fock is the quantum mutation of Fock and Goncharov.** Let `T`
and `T'` have the same inner edges, among them `i`, let the exchange matrix of `T'` be the
mutation of that of `T` in the direction `i`, and let `Θ` be an isomorphism between the
fraction algebras of their Chekhov–Fock algebras on the inner edges with parameter `q⁻¹` that is
given on the generators by the formula of Chekhov and Fock for a diagonal exchange in `i`. Under
the identification of these algebras with the skew fields of fractions of the quantum tori of
the cluster seeds with parameter `q`, the isomorphism `Θ` is the quantum mutation of cluster
coordinates in the direction `i`. -/
theorem isQuantumXMutation_of_flip (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i)
    (hin : ∀ h, T'.IsInnerEdge h ↔ T.IsInnerEdge h)
    (hε : T'.exchangeMatrix = Cluster.matrixMutation id T.exchangeMatrix i)
    (Θ : T'.InnerFractionAlgebra R q⁻¹ ≃ₐ[R] T.InnerFractionAlgebra R q⁻¹)
    (hΘi : Θ (T'.innerFractionGen q⁻¹ i hi') = (T.innerFractionGen q⁻¹ i hi)⁻¹)
    (hΘ : ∀ (h : ι) (hh : T.IsInnerEdge h) (hh' : T'.IsInnerEdge h), h ≠ i →
      (0 ≤ T.adjacency h i → Θ (T'.innerFractionGen q⁻¹ h hh') =
        ((List.range (T.adjacency h i).toNat).map
          fun k : ℕ => 1 + ((q⁻¹ : Rˣ) : R) ^ (2 * k + 1) • T.innerFractionGen q⁻¹ i hi).prod *
            T.innerFractionGen q⁻¹ h hh) ∧
      (T.adjacency h i < 0 → Θ (T'.innerFractionGen q⁻¹ h hh') =
        (((List.range (-T.adjacency h i).toNat).map
          fun k : ℕ => 1 + ((q⁻¹ : Rˣ) : R) ^ (2 * k + 1) •
            (T.innerFractionGen q⁻¹ i hi)⁻¹).prod)⁻¹ * T.innerFractionGen q⁻¹ h hh)) :
    Cluster.IsQuantumXMutation 1 q 1 (T.exchangeMatrix.submatrix Subtype.val Subtype.val) ⟨i, hi⟩
      q (fun h : {h : ι // T.IsInnerEdge h} => T.xGen q h)
      (fun h : {h : ι // T.IsInnerEdge h} => T'.xGen q h)
      ((T'.seedEquiv q).trans (Θ.trans (T.seedEquiv q).symm)) := by
  have hJ : ∀ (h : ι) (hh : T.IsInnerEdge h),
      (T.seedEquiv q).symm (T.innerFractionGen q⁻¹ h hh) = T.xGen q h := by
    intro h hh
    rw [AlgEquiv.symm_apply_eq, seedEquiv_xGen]
  have hmut : Cluster.matrixMutation id (T.exchangeMatrix.submatrix Subtype.val Subtype.val)
      (⟨i, hi⟩ : {h : ι // T.IsInnerEdge h}) =
        T'.exchangeMatrix.submatrix Subtype.val Subtype.val := by
    rw [hε]
    ext a b
    simp only [Cluster.matrixMutation, Matrix.of_apply, Matrix.submatrix_apply, id,
      Subtype.ext_iff]
  refine Cluster.isQuantumXMutation_one_left_iff.2 ⟨fun _ => Nat.one_pos, pow_one q, fun a b => ?_,
    isSeedCoordinates_xGen T q fun _ => Iff.rfl,
    hmut ▸ isSeedCoordinates_xGen T' q fun h => (hin h).symm, ?_, ?_⟩
  · rw [Pi.one_apply, Pi.one_apply, Nat.cast_one, mul_one, mul_one]
    exact T.exchangeMatrix_antisymm a b
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, seedEquiv_xGen T' q i hi', hΘi, map_inv₀, hJ]
  · rintro ⟨h, hh⟩ hne
    have hhi : h ≠ i := fun hc => hne (Subtype.ext hc)
    rw [Matrix.submatrix_apply]
    have hh' : T'.IsInnerEdge h := (hin h).mpr hh
    have hε : T.exchangeMatrix h i = -T.adjacency h i := by
      simp only [exchangeMatrix, Matrix.of_apply, if_pos (And.intro hh hi)]
    have hμ : ((T'.seedEquiv q).trans (Θ.trans (T.seedEquiv q).symm)) (T'.xGen q h) =
        (T.seedEquiv q).symm (Θ (T'.innerFractionGen q⁻¹ h hh')) := by
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, seedEquiv_xGen T' q h hh']
    have hform : T.exchangeForm (Pi.single (⟨h, hh⟩ : {i : ι // T.IsInnerEdge i}) 1)
        (Pi.single (⟨i, hi⟩ : {i : ι // T.IsInnerEdge i}) 1) = -T.adjacency h i := by
      rw [exchangeForm_single_single, hε]
    have key1 : ∀ n : ℕ, T.adjacency h i = n →
        (T.seedEquiv q).symm (Θ (T'.innerFractionGen q⁻¹ h hh')) = T.xGen q h *
          ((List.range n).map fun a : ℕ => 1 + (q : R) ^ (2 * a + 1) • T.xGen q i).prod := by
      intro n hn
      have h1 := (hΘ h hh hh' hhi).1 (by rw [hn]; exact Int.natCast_nonneg n)
      rw [hn, Int.toNat_natCast, ← dilogPoly_eq_prod_range] at h1
      rw [h1, map_mul, hJ, ← dilogPoly_eq_prod_range]
      have h2 := map_dilogPoly
        ((T.seedEquiv q).symm :
          T.InnerFractionAlgebra R q⁻¹ →ₐ[R] FractionField R q T.exchangeForm) q⁻¹
        (T.innerFractionGen q⁻¹ i hi) n
      rw [AlgEquiv.coe_toAlgHom, hJ] at h2
      rw [h2, xGen_of_isInnerEdge T q hh, xGen_of_isInnerEdge T q hi]
      exact (FractionField.toFractionField_e_mul_dilogPoly T.exchangeForm_self _ _ n
        (by rw [hform, hn])).symm
    have key2 : ∀ n : ℕ, T.adjacency h i = -(n : ℤ) →
        (T.seedEquiv q).symm (Θ (T'.innerFractionGen q⁻¹ h hh')) = T.xGen q h *
          (((List.range n).map
            fun a : ℕ => 1 + (q : R) ^ (2 * a + 1) • (T.xGen q i)⁻¹).prod)⁻¹ := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [key1 0 (by simpa using hn)]
        simp
      · have hneg : T.adjacency h i < 0 := by
          rw [hn]
          have : (0 : ℤ) < n := by exact_mod_cast hpos
          linarith
        have h1 := (hΘ h hh hh' hhi).2 hneg
        rw [hn, neg_neg, Int.toNat_natCast, ← dilogPoly_eq_prod_range] at h1
        rw [h1, map_mul, map_inv₀, hJ, ← dilogPoly_eq_prod_range]
        have h2 := map_dilogPoly
          ((T.seedEquiv q).symm :
            T.InnerFractionAlgebra R q⁻¹ →ₐ[R] FractionField R q T.exchangeForm) q⁻¹
          (T.innerFractionGen q⁻¹ i hi)⁻¹ n
        rw [AlgEquiv.coe_toAlgHom, map_inv₀, hJ] at h2
        rw [h2, xGen_of_isInnerEdge T q hh, xGen_of_isInnerEdge T q hi]
        refine FractionField.dilogPoly_inv_mul_toFractionField_e T.exchangeForm_self _ ?_ n
          (by rw [hform, hn, neg_neg])
        intro h0
        have h3 := congrFun h0 ⟨i, hi⟩
        rw [Pi.single_eq_same] at h3
        exact one_ne_zero h3
    rw [hμ, hε]
    constructor
    · intro hle
      refine key1 _ ?_
      omega
    · intro hge
      refine key2 _ ?_
      omega

end XMutation

section CoordinateChange

open Skein Skein.QuantumTorus

variable [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] (κ : Rˣ)

/-- The coordinate change of a re-indexing on the inner edges sends the generator of the edge
`i` of the re-indexed triangulation to the generator of the edge `α i` of the triangulation. -/
theorem innerReindexHom_innerFractionGen (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (i : ι) (hi : T.IsInnerEdge (α i)) (hi' : (T.reindex α).IsInnerEdge i) :
    innerReindexHom κ T α ((T.reindex α).innerFractionGen (R := R) κ i hi') =
      T.innerFractionGen κ (α i) hi := by
  have e1 := innerHom_innerReindexHom κ T α ((T.reindex α).innerFractionGen (R := R) κ i hi')
  have e2 := innerHom_innerFractionGen (R := R) κ (T.reindex α) i hi'
  have e3 := innerHom_innerFractionGen (R := R) κ T (α i) hi
  have e4 : reindexHom κ T α ((T.reindex α).fractionGen (R := R) κ i) =
      T.fractionGen κ (α i) :=
    (isMonomial_reindexHom κ T α (Pi.single i 1)).trans (by rw [reindexMap_single]; rfl)
  exact innerHom_injective κ T (e1.trans ((congrArg _ e2).trans (e4.trans e3.symm)))

/-- A family of isomorphisms between the fraction algebras on the inner edges that is compatible
with composition and restricts the coordinate changes of the diagonal exchanges and of the
re-indexings is a family of Chekhov–Fock coordinate changes. -/
theorem isCoordinateChange_of_innerFlipHom [IsFareyAction G C]
    (Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ)
    (hcomp : ∀ (T T' T'' : IdealTriangulation G p cusp ι) (x : T''.InnerFractionAlgebra R κ),
      Θ T T' (Θ T' T'' x) = Θ T T'' x)
    (hflip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i)
      (x : T'.InnerFractionAlgebra R κ), Θ T T' x = innerFlipHom κ h x)
    (hre : ∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
      (x : (T.reindex α).InnerFractionAlgebra R κ),
      Θ T (T.reindex α) x = innerReindexHom κ T α x) :
    IsCoordinateChange κ Θ := by
  refine ⟨fun T x => (Θ T T).injective (hcomp T T T x),
    fun T T' T'' x => (hcomp T T' T'' x).symm,
    fun T α i hi hi' => (hre T α _).trans (innerReindexHom_innerFractionGen κ T α i hi hi'),
    ?_⟩
  intro T T' i hi hi' hf
  obtain ⟨h1, h2⟩ := innerFlipHom_innerFractionGen (R := R) κ hf hi hi'
  refine ⟨(hflip T T' i hf _).trans h1, fun h hh hh' hne => ?_⟩
  obtain ⟨a, b, c, d⟩ := h2 h hh hh' hne
  exact ⟨fun h0 => (hflip T T' i hf _).trans (a h0), fun h0 => (hflip T T' i hf _).trans (b h0),
    fun h0 hc => (hflip T T' i hf _).trans (c h0 hc),
    fun h0 hc => (hflip T T' i hf _).trans (d h0 hc)⟩

variable {κ} in
/-- For a diagonal exchange in an edge `i` that is a side of no self-folded triangle, before or
after, a family of Chekhov–Fock coordinate changes is given on the generators by the formula of
Chekhov and Fock in the adjacency numbers alone: no two adjacent sides of the square are lifts
of the same edge, so the case of a factor `Y i` does not occur. -/
theorem IsCoordinateChange.apply_of_forall_isSelfFoldedTriangle [IsFareyAction G C]
    {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}
    (hΘ : IsCoordinateChange κ Θ) {T T' : IdealTriangulation G p cusp ι} {i : ι}
    (hi : T.IsInnerEdge i) (hi' : T'.IsInnerEdge i) (hf : T.IsFlip T' i)
    (hs : ∀ a b c : C, T.IsSelfFoldedTriangle a b c →
      T.label s(a, b) ≠ some i ∧ T.label s(b, c) ≠ some i ∧ T.label s(c, a) ≠ some i)
    (hs' : ∀ a b c : C, T'.IsSelfFoldedTriangle a b c →
      T'.label s(a, b) ≠ some i ∧ T'.label s(b, c) ≠ some i ∧ T'.label s(c, a) ≠ some i) :
    Θ T T' (T'.innerFractionGen κ i hi') = (T.innerFractionGen κ i hi)⁻¹ ∧
    ∀ (h : ι) (hh : T.IsInnerEdge h) (hh' : T'.IsInnerEdge h), h ≠ i →
      (0 ≤ T.adjacency h i → Θ T T' (T'.innerFractionGen κ h hh') =
        ((List.range (T.adjacency h i).toNat).map
          fun k : ℕ => 1 + (κ : R) ^ (2 * k + 1) • T.innerFractionGen κ i hi).prod *
            T.innerFractionGen κ h hh) ∧
      (T.adjacency h i < 0 → Θ T T' (T'.innerFractionGen κ h hh') =
        (((List.range (-T.adjacency h i).toNat).map
          fun k : ℕ => 1 + (κ : R) ^ (2 * k + 1) • (T.innerFractionGen κ i hi)⁻¹).prod)⁻¹ *
            T.innerFractionGen κ h hh) := by
  obtain ⟨h1, h2⟩ := hΘ.2.2.2 T T' i hi hi' hf
  refine ⟨h1, fun h hh hh' hne => ⟨fun h0 => ?_, (h2 h hh hh' hne).2.1⟩⟩
  rcases h0.lt_or_eq with hpos | hz
  · exact (h2 h hh hh' hne).1 hpos
  · obtain ⟨s, hs0⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ v₂ v₄ =>
      obtain ⟨v₁, v₃, hq, -, -⟩ := hf.exists_isLiftedSquare hs0
      obtain ⟨h12, h23, h34, h41⟩ := hf.label_ne_of_forall_isSelfFoldedTriangle hq hs0 hs hs'
      have hc := (hq.cornerCount_of_adjacent_ne hs0 h12 h23 h34 h41 h).1 h0
      rw [← hz, Int.toNat_zero, List.range_zero, List.map_nil, List.prod_nil, one_mul]
      exact (h2 h hh hh' hne).2.2.1 hz.symm hc

end CoordinateChange

end IdealTriangulation

end FareySet
