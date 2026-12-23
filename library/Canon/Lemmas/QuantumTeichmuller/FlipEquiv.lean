import Canon.QuantumTeichmuller.ChekhovFock
import Canon.Lemmas.FareySet.FlipAdjacency
import Canon.Lemmas.QuantumTorus.FlipRelations
import Canon.Lemmas.QuantumTorus.MutationFractionField
import Canon.Lemmas.QuantumTorus.FractionFieldRestrict

/-!
# The coordinate change of a diagonal exchange

Let two ideal triangulations `T`, `T'` on a Farey set, with edges indexed by a finite type, differ
by a diagonal exchange in the edge `i`. This file constructs the coordinate change of Chekhov and
Fock between the skew fields of fractions of their Chekhov–Fock algebras and proves the relations
between these maps.

The lattice map `T.flipMap i` of the exchange fixes the weights of the edges other than `i` and
sends the weight `x i` to `- x i + ∑ h, a i h * x h`, where `a i h = T.cornerCount i h`. By the
mutation rule of the adjacency matrices it carries the edge form of `T'` to the edge form of `T`.
The coordinate change `flipHom q hf` is the monomial map of `T.flipMap i` followed by the quantum
mutation in the direction of the basis weight of `i`: it sends the monomial `e x` to
`F_(σ (M x) i) (X i) * e (M x)` with `M = T.flipMap i`.

## Main definitions

* `FareySet.IdealTriangulation.flipMap`: the lattice map of a diagonal exchange.
* `FareySet.IdealTriangulation.flipHom`, `FareySet.IdealTriangulation.flipEquiv`: the coordinate
  change of a diagonal exchange.

## Main results

* `FareySet.IdealTriangulation.IsFlip.edgeForm_flipMap`: the lattice map is an isometry.
* `FareySet.IdealTriangulation.isMutation_flipHom`: the formula for the coordinate change.
* `FareySet.IdealTriangulation.flipHom_comp_flipHom_symm`: the coordinate changes of an exchange
  and of the inverse exchange are inverse to each other.
* `FareySet.IdealTriangulation.flipHom_comp_comm`: the coordinate changes of exchanges in two
  edges with no corner between them commute.
* `FareySet.IdealTriangulation.reindexHom`, `FareySet.IdealTriangulation.reindexEquiv`: the
  coordinate change of a re-indexing, and `FareySet.IdealTriangulation.reindexHom_comp_flipHom`:
  its compatibility with diagonal exchanges.
* `FareySet.IdealTriangulation.flipHom_pentagon`,
  `FareySet.IdealTriangulation.flipHom_pentagon_of_isPentagonOf`: the pentagon relation.
* `FareySet.IdealTriangulation.flipHom_single_self`,
  `FareySet.IdealTriangulation.flipHom_single_of_ne`: the images of the generators.
* `FareySet.IdealTriangulation.flipAlgEquiv_fractionGen_of_adjacent_ne`: the formula of Chekhov
  and Fock for a diagonal exchange in a square no two adjacent sides of which coincide.
* `FareySet.IdealTriangulation.sidesFormulas_flipAlgEquiv`: the formulas of Bonahon and Liu for a
  diagonal exchange, according to the sides of the square that coincide.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*}

section Form

variable (T : IdealTriangulation G p cusp ι)

omit [IsFareyAction G C] in
/-- The adjacency matrix is antisymmetric. -/
theorem adjacency_antisymm (i j : ι) : T.adjacency i j = -T.adjacency j i := by
  unfold adjacency
  ring

variable [Fintype ι]

omit [IsFareyAction G C] in
/-- The edge form is the double sum of the entries of the adjacency matrix against the
weights. -/
theorem edgeForm_apply (a b : ι → ℤ) :
    T.edgeForm a b = ∑ i, ∑ j, T.adjacency i j * (a i * b j) :=
  rfl

omit [IsFareyAction G C] in
/-- The edge form is alternating. -/
theorem edgeForm_self (x : ι → ℤ) : T.edgeForm x x = 0 := by
  have h : T.edgeForm x x = -T.edgeForm x x := by
    rw [edgeForm_apply, ← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [T.adjacency_antisymm j i]
    ring
  omega

variable [DecidableEq ι]

omit [IsFareyAction G C] in
/-- The edge form against the basis weight of an edge on the right. -/
theorem edgeForm_single_right (x : ι → ℤ) (i : ι) :
    T.edgeForm x (Pi.single i 1) = ∑ h, T.adjacency h i * x h := by
  rw [edgeForm_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [IsFareyAction G C] in
/-- The edge form on the basis weights of two edges is the entry of the adjacency matrix. -/
theorem edgeForm_single_single (i j : ι) :
    T.edgeForm (Pi.single i 1) (Pi.single j 1) = T.adjacency i j := by
  rw [edgeForm_single_right, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro h _ hh
    rw [Pi.single_eq_of_ne hh, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The lattice map of a diagonal exchange in the edge `i`: it fixes the weights of the edges
other than `i` and replaces the weight `x i` by `- x i + ∑ h, a i h * x h`, where `a i h` is the
number of corners that start with the edge `i` and end with the edge `h`. -/
noncomputable def flipMap (i : ι) : (ι → ℤ) →+ (ι → ℤ) :=
  AddMonoidHom.mk'
    (fun x => x + (∑ h, (T.cornerCount i h : ℤ) * x h - 2 * x i) • Pi.single i (1 : ℤ))
    (fun x y => by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      ring)

omit [IsFareyAction G C] in
/-- The definition of the lattice map of a diagonal exchange. -/
theorem flipMap_apply (i : ι) (x : ι → ℤ) :
    T.flipMap i x = x + (∑ h, (T.cornerCount i h : ℤ) * x h - 2 * x i) • Pi.single i (1 : ℤ) :=
  rfl

omit [IsFareyAction G C] in
/-- The lattice map of a diagonal exchange moves every weight by a multiple of the basis weight
of the exchanged edge. -/
theorem exists_flipMap_eq (i : ι) (x : ι → ℤ) :
    ∃ n : ℤ, T.flipMap i x = x + n • Pi.single i (1 : ℤ) :=
  ⟨_, T.flipMap_apply i x⟩

omit [IsFareyAction G C] in
/-- The lattice map of a diagonal exchange does not change the weights of the other edges. -/
theorem flipMap_apply_of_ne {i j : ι} (hj : j ≠ i) (x : ι → ℤ) : T.flipMap i x j = x j := by
  rw [flipMap_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, add_zero]

omit [IsFareyAction G C] in
/-- The new weight of the exchanged edge. -/
theorem flipMap_apply_self (i : ι) (x : ι → ℤ) :
    T.flipMap i x i = ∑ h, (T.cornerCount i h : ℤ) * x h - x i := by
  rw [flipMap_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  ring

omit [IsFareyAction G C] in
/-- The lattice map of a diagonal exchange on the basis weight of another edge. -/
theorem flipMap_single_of_ne {i k : ι} (hk : k ≠ i) :
    T.flipMap i (Pi.single k 1) =
      Pi.single k 1 + (T.cornerCount i k : ℤ) • Pi.single i (1 : ℤ) := by
  rw [flipMap_apply, Pi.single_eq_of_ne hk.symm, mul_zero, sub_zero, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, mul_one]
  · intro h _ hh
    rw [Pi.single_eq_of_ne hh, mul_zero]
  · intro hk'
    exact absurd (Finset.mem_univ k) hk'

omit [IsFareyAction G C] in
/-- The lattice map of a diagonal exchange reverses the basis weight of the exchanged edge,
when no corner lies between two lifts of that edge. -/
theorem flipMap_single_self {i : ι} (h0 : T.cornerCount i i = 0) :
    T.flipMap i (Pi.single i 1) = -Pi.single i (1 : ℤ) := by
  rw [flipMap_apply, Finset.sum_eq_single i]
  · rw [h0, Pi.single_eq_same]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    push_cast
    ring
  · intro h _ hh
    rw [Pi.single_eq_of_ne hh, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [IsFareyAction G C] in
/-- The lattice map of a diagonal exchange is an involution, when no corner lies between two
lifts of the exchanged edge. -/
theorem flipMap_flipMap_self {i : ι} (h0 : T.cornerCount i i = 0) (x : ι → ℤ) :
    T.flipMap i (T.flipMap i x) = x := by
  ext j
  by_cases hj : j = i
  · subst hj
    rw [flipMap_apply_self, flipMap_apply_self]
    have h : ∑ h, (T.cornerCount j h : ℤ) * T.flipMap j x h =
        ∑ h, (T.cornerCount j h : ℤ) * x h := by
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hh : h = j
      · subst hh
        rw [h0]
        simp
      · rw [T.flipMap_apply_of_ne hh]
    rw [h]
    ring
  · rw [T.flipMap_apply_of_ne hj, T.flipMap_apply_of_ne hj]

omit [IsFareyAction G C] in
/-- The lattice map of a diagonal exchange is injective, when no corner lies between two lifts
of the exchanged edge. -/
theorem flipMap_injective {i : ι} (h0 : T.cornerCount i i = 0) :
    Function.Injective (T.flipMap i) :=
  Function.LeftInverse.injective (T.flipMap_flipMap_self h0)

end Form

section Flip

variable [Fintype ι] [DecidableEq ι] {T T' : IdealTriangulation G p cusp ι} {i : ι}

omit [Fintype ι] [DecidableEq ι] in
/-- No corner lies between two lifts of an edge in which a diagonal exchange is possible. -/
theorem IsFlip.cornerCount_self (hf : T.IsFlip T' i) : T.cornerCount i i = 0 := by
  classical
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, hq', hi, hi', ⟨ha, hb, hc, hd⟩, -⟩ := hf.exists_square
  obtain ⟨n1, -, n3, -⟩ := hf.label_side_ne hq hi
  have hia : i ≠ a := by
    rintro rfl
    exact n1 ha
  have hic : i ≠ c := by
    rintro rfl
    exact n3 hc
  rw [hq.cornerCount_left hi ha hc, if_neg hia, if_neg hic]

/-- The lattice map of a diagonal exchange carries the edge form of the second triangulation to
the edge form of the first. -/
theorem IsFlip.edgeForm_flipMap (hf : T.IsFlip T' i) (x y : ι → ℤ) :
    T.edgeForm (T.flipMap i x) (T.flipMap i y) = T'.edgeForm x y := by
  have key : (T.edgeForm.comp (T.flipMap i)).compl₂ (T.flipMap i) = T'.edgeForm := by
    ext h k
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.coe_single]
    have h0 := hf.cornerCount_self
    by_cases hh : h = i <;> by_cases hk : k = i
    · subst hh hk
      rw [T.flipMap_single_self h0, edgeForm_self, edgeForm_self]
    · subst hh
      rw [T.flipMap_single_self h0, T.flipMap_single_of_ne hk, map_neg, AddMonoidHom.neg_apply,
        map_add, map_zsmul, edgeForm_self, edgeForm_single_single, edgeForm_single_single,
        T'.adjacency_antisymm, hf.adjacency_right, T.adjacency_antisymm k h]
      simp
    · subst hk
      rw [T.flipMap_single_self h0, T.flipMap_single_of_ne hh, map_neg, map_add,
        AddMonoidHom.add_apply, map_zsmul, AddMonoidHom.smul_apply, edgeForm_self,
        edgeForm_single_single, edgeForm_single_single, hf.adjacency_right]
      simp
    · rw [T.flipMap_single_of_ne hh, T.flipMap_single_of_ne hk, map_add, map_add,
        AddMonoidHom.add_apply, AddMonoidHom.add_apply, map_zsmul, map_zsmul, map_zsmul,
        AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, edgeForm_self,
        edgeForm_single_single, edgeForm_single_single, edgeForm_single_single,
        edgeForm_single_single, hf.adjacency_of_ne hh hk, T.adjacency_antisymm i k]
      simp only [smul_eq_mul]
      ring
  have h2 := DFunLike.congr_fun (DFunLike.congr_fun key x) y
  simpa using h2

/-- The lattice maps of a diagonal exchange and of the inverse exchange compose to a
transvection along the basis weight of the exchanged edge. -/
theorem IsFlip.flipMap_flipMap (hf : T.IsFlip T' i) (x : ι → ℤ) :
    T.flipMap i (T'.flipMap i x) =
      x - T.edgeForm x (Pi.single i 1) • Pi.single i (1 : ℤ) := by
  ext j
  by_cases hj : j = i
  · subst hj
    have h0 := hf.cornerCount_self
    have h : ∑ h, (T.cornerCount j h : ℤ) * T'.flipMap j x h =
        ∑ h, (T.cornerCount j h : ℤ) * x h := by
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hh : h = j
      · subst hh
        rw [h0]
        simp
      · rw [T'.flipMap_apply_of_ne hh]
    have h2 : ∑ h, (T'.cornerCount j h : ℤ) * x h = ∑ h, (T.cornerCount h j : ℤ) * x h := by
      simp only [hf.cornerCount_left]
    rw [flipMap_apply_self, flipMap_apply_self, h, h2, edgeForm_single_right]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, adjacency,
      sub_mul, Finset.sum_sub_distrib]
    ring
  · rw [T.flipMap_apply_of_ne hj, T'.flipMap_apply_of_ne hj]
    simp [Pi.single_eq_of_ne hj]

end Flip

section Algebra

open Skein Skein.QuantumTorus

variable [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

omit [DecidableEq ι] [IsFareyAction G C] in
/-- The edge form is antisymmetric. -/
theorem edgeForm_antisymm (T : IdealTriangulation G p cusp ι) (x y : ι → ℤ) :
    T.edgeForm x y = -T.edgeForm y x :=
  form_antisymm T.edgeForm_self x y

omit [IsDomain R] [IsFareyAction G C] in
/-- The basis weight of an edge, with the edge form against it, is a direction for the quantum
mutations of the Chekhov–Fock algebra. -/
theorem isDirection_single (T : IdealTriangulation G p cusp ι) (i : ι) :
    DilogTwist.IsDirection q q T.edgeForm (Pi.single i 1) (T.edgeForm.flip (Pi.single i 1)) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [AddMonoidHom.flip_apply, edgeForm_self]
  · rw [AddMonoidHom.flip_apply, T.edgeForm_antisymm (Pi.single i 1) k]
    congr 1
    ring

variable {T T' : IdealTriangulation G p cusp ι} {i : ι}

/-- The coordinate change of a diagonal exchange, as a homomorphism of the skew fields of
fractions of the Chekhov–Fock algebras: the monomial map of the lattice map of the exchange
followed by the quantum mutation in the direction of the exchanged edge. -/
noncomputable def flipHom (hf : T.IsFlip T' i) :
    FractionField R q T'.edgeForm →ₐ[R] FractionField R q T.edgeForm :=
  ((mutationEquiv q (Pi.single i 1) (T.edgeForm.flip (Pi.single i 1)) (T.isDirection_single q i)
    (Pi.evalAddMonoidHom (fun _ : ι => ℤ) i) (by simp)) :
      FractionField R q T.edgeForm →ₐ[R] FractionField R q T.edgeForm).comp
    (FractionField.mapLattice (T.flipMap i) hf.edgeForm_flipMap
      (T.flipMap_injective hf.cornerCount_self))

/-- The coordinate change of a diagonal exchange is a quantum mutation in the direction of the
exchanged edge, with the lattice map of the exchange as monomial part. -/
theorem isMutation_flipHom (hf : T.IsFlip T' i) :
    FractionField.IsMutation (T.flipMap i) (Pi.single i 1) (flipHom (R := R) q hf) := by
  intro x
  rw [flipHom, AlgHom.comp_apply, FractionField.mapLattice_toFractionField_e]
  exact mutationEquiv_e q _ _ _ _ _ _

/-- The coordinate changes of a diagonal exchange and of the inverse exchange are inverse to
each other. -/
theorem flipHom_comp_flipHom_symm (hf : T.IsFlip T' i) :
    (flipHom (R := R) q hf).comp (flipHom q hf.symm) =
      AlgHom.id R (FractionField R q T.edgeForm) :=
  FractionField.IsMutation.comp_eq_id (isMutation_flipHom q hf) (isMutation_flipHom q hf.symm)
    T.edgeForm_self hf.edgeForm_flipMap (T.flipMap_single_self hf.cornerCount_self)
    hf.flipMap_flipMap

/-- The coordinate change of a diagonal exchange, as an isomorphism of the skew fields of
fractions of the Chekhov–Fock algebras. -/
noncomputable def flipEquiv (hf : T.IsFlip T' i) :
    FractionField R q T'.edgeForm ≃ₐ[R] FractionField R q T.edgeForm :=
  AlgEquiv.ofAlgHom (flipHom q hf) (flipHom q hf.symm) (flipHom_comp_flipHom_symm q hf)
    (flipHom_comp_flipHom_symm q hf.symm)

end Algebra

section Commute

variable [Fintype ι] [DecidableEq ι]

omit [IsFareyAction G C] in
/-- The lattice maps of the diagonal exchanges in two edges with no corner between them
commute. -/
theorem flipMap_comm (T : IdealTriangulation G p cusp ι) {i k : ι} (hik : i ≠ k)
    (h1 : T.cornerCount i k = 0) (h2 : T.cornerCount k i = 0) (x : ι → ℤ) :
    T.flipMap i (T.flipMap k x) = T.flipMap k (T.flipMap i x) := by
  have key : ∀ (i k : ι), i ≠ k → T.cornerCount i k = 0 → ∀ x : ι → ℤ,
      T.flipMap i (T.flipMap k x) i = T.flipMap i x i := by
    intro i k hik h1 x
    rw [flipMap_apply_self, flipMap_apply_self, T.flipMap_apply_of_ne hik]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : h = k
    · subst hh
      rw [h1]
      simp
    · rw [T.flipMap_apply_of_ne hh]
  ext j
  by_cases hji : j = i
  · subst hji
    rw [key j k hik h1, T.flipMap_apply_of_ne hik]
  · by_cases hjk : j = k
    · subst hjk
      rw [key j i (Ne.symm hik) h2, T.flipMap_apply_of_ne hji]
    · rw [T.flipMap_apply_of_ne hji, T.flipMap_apply_of_ne hjk, T.flipMap_apply_of_ne hjk,
        T.flipMap_apply_of_ne hji]

variable {T T' : IdealTriangulation G p cusp ι} {i : ι}

omit [Fintype ι] [DecidableEq ι] in
/-- A diagonal exchange in the edge `i` does not change the numbers of corners that start with
an edge `k` having no corner in common with `i`. -/
theorem IsFlip.cornerCount_eq_of_eq_zero (hf : T.IsFlip T' i) {k : ι} (hk : k ≠ i)
    (h1 : T.cornerCount i k = 0) (h2 : T.cornerCount k i = 0) (h : ι) :
    T'.cornerCount k h = T.cornerCount k h := by
  classical
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, hq', hi, hi', ⟨ha, hb, hc, hd⟩, ⟨ha', hb', hc', hd'⟩⟩ :=
    hf.exists_square
  rw [hq.cornerCount_left hi ha hc] at h1
  rw [hq.cornerCount_right hi hb hd] at h2
  have hka : k ≠ a := by
    rintro rfl
    simp at h1
  have hkc : k ≠ c := by
    rintro rfl
    simp at h1
  have hkb : k ≠ b := by
    rintro rfl
    simp at h2
  have hkd : k ≠ d := by
    rintro rfl
    simp at h2
  by_cases hh : h = i
  · subst hh
    rw [hf.cornerCount_right, hq.cornerCount_left hi ha hc, hq.cornerCount_right hi hb hd,
      if_neg hka, if_neg hkc, if_neg hkb, if_neg hkd]
  · rw [hq'.cornerCount_eq_add hi' hb' hc' hd' ha' k h, hq.cornerCount_eq_add hi ha hb hc hd k h,
      hf.outerCornerSet_eq hk hh, if_neg hka, if_neg hkc, if_neg hkb, if_neg hkd, zero_mul,
      zero_mul, zero_mul, zero_mul]

/-- A diagonal exchange in the edge `i` does not change the lattice map of the diagonal exchange
in an edge `k` having no corner in common with `i`. -/
theorem IsFlip.flipMap_eq_of_eq_zero (hf : T.IsFlip T' i) {k : ι} (hk : k ≠ i)
    (h1 : T.cornerCount i k = 0) (h2 : T.cornerCount k i = 0) :
    T'.flipMap k = T.flipMap k := by
  refine AddMonoidHom.ext fun x => ?_
  rw [flipMap_apply, flipMap_apply]
  simp only [hf.cornerCount_eq_of_eq_zero hk h1 h2]

open Skein Skein.QuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- **Distant diagonal exchanges commute.** Let `i`, `k` be two edges of `T` with no corner
between them, and let the diagonal exchanges in `i` then `k`, and in `k` then `i`, lead to the
same triangulation. Then the two composites of coordinate changes agree. -/
theorem flipHom_comp_comm {T₁ T₂ T₁₂ : IdealTriangulation G p cusp ι} {k : ι} (hik : i ≠ k)
    (hf₁ : T.IsFlip T₁ i) (hf₂ : T.IsFlip T₂ k) (hf₁₂ : T₁.IsFlip T₁₂ k)
    (hf₂₁ : T₂.IsFlip T₁₂ i) (h1 : T.cornerCount i k = 0) (h2 : T.cornerCount k i = 0) :
    (flipHom (R := R) q hf₁).comp (flipHom q hf₁₂) =
      (flipHom q hf₂).comp (flipHom q hf₂₁) := by
  refine FractionField.IsMutation.comp_comm (isMutation_flipHom q hf₁) (isMutation_flipHom q hf₂)
    (isMutation_flipHom q hf₁₂) (isMutation_flipHom q hf₂₁) T.edgeForm_self hf₁.edgeForm_flipMap
    hf₂.edgeForm_flipMap ?_ ?_ ?_ ?_
  · rw [T.flipMap_single_of_ne (Ne.symm hik), h1]
    simp
  · rw [T.flipMap_single_of_ne hik, h2]
    simp
  · rw [edgeForm_single_single, adjacency, h1, h2]
    simp
  · intro x
    rw [hf₁.flipMap_eq_of_eq_zero (Ne.symm hik) h1 h2, hf₂.flipMap_eq_of_eq_zero hik h2 h1,
      T.flipMap_comm hik h1 h2]

end Commute

section Reindex

/-- The lattice map of a re-indexing by the permutation `α`: the weight of the edge `α h` in the
image is the weight of the edge `h`. -/
def reindexMap (α : Equiv.Perm ι) : (ι → ℤ) →+ (ι → ℤ) :=
  AddMonoidHom.mk' (fun x => x ∘ α.symm) (fun _ _ => rfl)

/-- The definition of the lattice map of a re-indexing. -/
theorem reindexMap_apply (α : Equiv.Perm ι) (x : ι → ℤ) (j : ι) :
    reindexMap α x j = x (α.symm j) :=
  rfl

/-- The lattice map of a re-indexing is injective. -/
theorem reindexMap_injective (α : Equiv.Perm ι) : Function.Injective (reindexMap α) := by
  intro x y h
  ext j
  have h2 := congrFun h (α j)
  rwa [reindexMap_apply, reindexMap_apply, Equiv.symm_apply_apply] at h2

variable [DecidableEq ι]

/-- The lattice map of a re-indexing sends the basis weight of the edge `h` to that of `α h`. -/
theorem reindexMap_single (α : Equiv.Perm ι) (h : ι) :
    reindexMap α (Pi.single h 1) = Pi.single (α h) (1 : ℤ) := by
  ext j
  rw [reindexMap_apply, Pi.single_apply, Pi.single_apply]
  simp only [Equiv.symm_apply_eq]

variable [Fintype ι]

omit [DecidableEq ι] [IsFareyAction G C] in
/-- The lattice map of a re-indexing carries the edge form of the re-indexed triangulation to
the edge form of the triangulation. -/
theorem edgeForm_reindexMap (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (x y : ι → ℤ) :
    T.edgeForm (reindexMap α x) (reindexMap α y) = (T.reindex α).edgeForm x y := by
  rw [edgeForm_apply, edgeForm_apply]
  simp only [adjacency_reindex, reindexMap_apply]
  rw [← Equiv.sum_comp α]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Equiv.sum_comp α]
  simp only [Equiv.symm_apply_apply]

omit [IsFareyAction G C] in
/-- The lattice maps of a diagonal exchange and of a re-indexing commute. -/
theorem reindexMap_flipMap (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (i : ι)
    (x : ι → ℤ) :
    reindexMap α ((T.reindex α).flipMap (α.symm i) x) = T.flipMap i (reindexMap α x) := by
  ext j
  rw [reindexMap_apply]
  by_cases hj : j = i
  · subst hj
    have h1 : ∑ h, (T.cornerCount j h : ℤ) * x (α.symm h) =
        ∑ h, (T.cornerCount j (α h) : ℤ) * x h := by
      rw [← Equiv.sum_comp α]
      simp only [Equiv.symm_apply_apply]
    rw [flipMap_apply_self, flipMap_apply_self]
    simp only [cornerCount_reindex, reindexMap_apply, Equiv.apply_symm_apply]
    rw [h1]
  · have hj' : α.symm j ≠ α.symm i := fun h => hj (α.symm.injective h)
    rw [flipMap_apply_of_ne _ hj', flipMap_apply_of_ne _ hj, reindexMap_apply]

open Skein Skein.QuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- The coordinate change of a re-indexing, as a homomorphism of the skew fields of fractions of
the Chekhov–Fock algebras: the monomial map sending the generator of the edge `h` of the
re-indexed triangulation to the generator of the edge `α h`. -/
noncomputable def reindexHom (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) :
    FractionField R q (T.reindex α).edgeForm →ₐ[R] FractionField R q T.edgeForm :=
  FractionField.mapLattice (reindexMap α) (T.edgeForm_reindexMap α) (reindexMap_injective α)

omit [DecidableEq ι] [IsFareyAction G C] in
/-- The coordinate change of a re-indexing is monomial along the lattice map of the
re-indexing. -/
theorem isMonomial_reindexHom (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) :
    FractionField.IsMonomial (reindexMap α) (reindexHom (R := R) q T α) :=
  fun x => FractionField.mapLattice_toFractionField_e _ _ _ x

omit [DecidableEq ι] [IsFareyAction G C] in
/-- The lattice map of the inverse re-indexing carries the edge form of the triangulation to
the edge form of the re-indexed triangulation. -/
theorem edgeForm_reindex_reindexMap_symm (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (x y : ι → ℤ) :
    (T.reindex α).edgeForm (reindexMap α.symm x) (reindexMap α.symm y) = T.edgeForm x y := by
  rw [← T.edgeForm_reindexMap α]
  congr 2 <;>
  · ext j
    rw [reindexMap_apply, reindexMap_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- The coordinate change of a re-indexing, as an isomorphism of the skew fields of fractions of
the Chekhov–Fock algebras. -/
noncomputable def reindexEquiv (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) :
    FractionField R q (T.reindex α).edgeForm ≃ₐ[R] FractionField R q T.edgeForm :=
  AlgEquiv.ofAlgHom (reindexHom q T α)
    (FractionField.mapLattice (reindexMap α.symm) (T.edgeForm_reindex_reindexMap_symm α)
      (reindexMap_injective α.symm))
    (FractionField.algHom_ext_e' fun x => by
      rw [AlgHom.comp_apply, FractionField.mapLattice_toFractionField_e, reindexHom,
        FractionField.mapLattice_toFractionField_e, AlgHom.id_apply]
      congr 2
      ext j
      rw [reindexMap_apply, reindexMap_apply, Equiv.symm_symm, Equiv.apply_symm_apply])
    (FractionField.algHom_ext_e' fun x => by
      rw [AlgHom.comp_apply, reindexHom, FractionField.mapLattice_toFractionField_e,
        FractionField.mapLattice_toFractionField_e, AlgHom.id_apply]
      congr 2
      ext j
      rw [reindexMap_apply, reindexMap_apply, Equiv.symm_symm, Equiv.symm_apply_apply])

variable {T T' : IdealTriangulation G p cusp ι} {i : ι}

/-- **Re-indexing is compatible with the coordinate changes of diagonal exchanges.** -/
theorem reindexHom_comp_flipHom (hf : T.IsFlip T' i) (α : Equiv.Perm ι) :
    (reindexHom (R := R) q T α).comp (flipHom q (hf.reindex α)) =
      (flipHom q hf).comp (reindexHom q T' α) := by
  have h1 := FractionField.IsMonomial.comp_isMutation (isMonomial_reindexHom (R := R) q T α)
    (T.edgeForm_reindexMap α) (isMutation_flipHom q (hf.reindex α))
  have h2 := FractionField.IsMutation.comp_isMonomial (isMutation_flipHom (R := R) q hf)
    (isMonomial_reindexHom q T' α)
  have e1 : (reindexMap α).comp ((T.reindex α).flipMap (α.symm i)) =
      (T.flipMap i).comp (reindexMap α) :=
    AddMonoidHom.ext (T.reindexMap_flipMap α i)
  have e2 : reindexMap α (Pi.single (α.symm i) 1) = Pi.single i (1 : ℤ) := by
    rw [reindexMap_single, Equiv.apply_symm_apply]
  rw [e1, e2] at h1
  exact h1.ext h2

omit [Fintype ι] [DecidableEq ι] in
/-- If exactly one corner lies between the edges `i` and `k`, the same holds after a diagonal
exchange in `i`. -/
theorem IsFlip.cornerCount_add_cornerCount (hf : T.IsFlip T' i) {k : ι}
    (hc : T.cornerCount i k + T.cornerCount k i = 1) :
    T'.cornerCount k i + T'.cornerCount i k = 1 := by
  rw [hf.cornerCount_right, hf.cornerCount_left]
  exact hc

/-- The lattice map of a diagonal exchange in the edge `i` is a step of the pentagon with
respect to an edge `k` that has exactly one corner in common with `i`. -/
theorem IsFlip.isPentagonStep (hf : T.IsFlip T' i) {k : ι} (hk : k ≠ i)
    (hc : T.cornerCount i k + T.cornerCount k i = 1) :
    FractionField.IsPentagonStep T.edgeForm T'.edgeForm (T.flipMap i) (Pi.single i 1)
      (Pi.single k 1) := by
  refine ⟨hf.edgeForm_flipMap, T.flipMap_single_self hf.cornerCount_self, ?_,
    T.exists_flipMap_eq i⟩
  rw [T.flipMap_single_of_ne hk, edgeForm_single_single, adjacency]
  have h : (T.cornerCount i k = 1 ∧ T.cornerCount k i = 0) ∨
      (T.cornerCount i k = 0 ∧ T.cornerCount k i = 1) := by omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- **The pentagon relation.** Let `i`, `k` be two edges of `T₀` with exactly one corner between
them. If five diagonal exchanges, alternately in `i` and in `k`, lead from `T₀` to `T₀` with the
indices `i` and `k` exchanged, then the composite of the five coordinate changes is the
coordinate change of that re-indexing. -/
theorem flipHom_pentagon {T₀ T₁ T₂ T₃ T₄ : IdealTriangulation G p cusp ι} {k : ι} (hik : i ≠ k)
    (hf₀ : T₀.IsFlip T₁ i) (hf₁ : T₁.IsFlip T₂ k) (hf₂ : T₂.IsFlip T₃ i) (hf₃ : T₃.IsFlip T₄ k)
    (hf₄ : T₄.IsFlip (T₀.reindex (Equiv.swap i k)) i)
    (hc : T₀.cornerCount i k + T₀.cornerCount k i = 1) :
    (flipHom (R := R) q hf₀).comp ((flipHom q hf₁).comp ((flipHom q hf₂).comp
      ((flipHom q hf₃).comp (flipHom q hf₄)))) = reindexHom q T₀ (Equiv.swap i k) := by
  have c₁ := hf₀.cornerCount_add_cornerCount hc
  have c₂ := hf₁.cornerCount_add_cornerCount c₁
  have c₃ := hf₂.cornerCount_add_cornerCount c₂
  have c₄ := hf₃.cornerCount_add_cornerCount c₃
  have hab : T₀.edgeForm (Pi.single i 1) (Pi.single k 1) = 1 ∨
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
  have hP := FractionField.IsMutation.pentagon (isMutation_flipHom (R := R) q hf₀)
    (isMutation_flipHom q hf₁) (isMutation_flipHom q hf₂) (isMutation_flipHom q hf₃)
    (isMutation_flipHom q hf₄) T₀.edgeForm_self (hf₀.isPentagonStep (Ne.symm hik) hc)
    (hf₁.isPentagonStep hik c₁) (hf₂.isPentagonStep (Ne.symm hik) c₂)
    (hf₃.isPentagonStep hik c₃) (hf₄.isPentagonStep (Ne.symm hik) c₄) hab hPa hPb hPx
    (T₀.edgeForm_reindexMap (Equiv.swap i k))
  exact hP.ext (isMonomial_reindexHom q T₀ (Equiv.swap i k))

omit [Fintype ι] [DecidableEq ι] in
/-- In a pentagon cut by two diagonals from one vertex, lifts of the edges `i` and `k`, exactly
one corner lies between the edges `i` and `k`. -/
theorem IsPentagonOf.cornerCount_add_cornerCount {k : ι} {p₁ p₂ p₃ p₄ p₅ : C}
    (hp : T.IsPentagonOf i k p₁ p₂ p₃ p₄ p₅) : T.cornerCount i k + T.cornerCount k i = 1 := by
  classical
  obtain ⟨⟨h123, h134, h145, e12, e23, e34, e45, e51, e13, e14⟩, hlab, hside⟩ := hp
  obtain ⟨n12, n23, n34, n45, n51⟩ := hside k (Or.inr rfl)
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p₁
  have b2 := hbot p₂
  have b3 := hbot p₃
  have b4 := hbot p₄
  have b5 := hbot p₅
  have e41 : T.IsEdge s(p₄, p₁) := by rwa [Sym2.eq_swap]
  rcases hlab with ⟨hi, hk⟩ | ⟨hk, hi⟩
  · have hq : T.IsLiftedSquare p₄ p₁ p₂ p₃ := by
      refine ⟨?_, ?_, e41, e12, e23, e34, e13⟩
      · simp only [hL] at *
        grind
      · simp only [hL] at *
        grind
    have ha : T.label s(p₄, p₁) = some k := by rw [Sym2.eq_swap]; exact hk
    obtain ⟨b, hb⟩ := T.isEdge_iff_exists.mp e12
    obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp e23
    obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp e34
    have hkb : k ≠ b := by rintro rfl; exact n12 hb
    have hkc : k ≠ c := by rintro rfl; exact n23 hc
    have hkd : k ≠ d := by rintro rfl; exact n34 hd
    rw [hq.cornerCount_left hi ha hc, hq.cornerCount_right hi hb hd, if_pos rfl, if_neg hkc,
      if_neg hkb, if_neg hkd]
  · have hq : T.IsLiftedSquare p₅ p₁ p₃ p₄ := by
      refine ⟨?_, ?_, e51, e13, e34, e45, e14⟩
      · simp only [hL] at *
        grind
      · simp only [hL] at *
        grind
    obtain ⟨a, ha⟩ := T.isEdge_iff_exists.mp e51
    obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp e34
    obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp e45
    have hka : k ≠ a := by rintro rfl; exact n51 ha
    have hkc : k ≠ c := by rintro rfl; exact n34 hc
    have hkd : k ≠ d := by rintro rfl; exact n45 hd
    rw [hq.cornerCount_left hi ha hc, hq.cornerCount_right hi hk hd, if_neg hka, if_neg hkc,
      if_pos rfl, if_neg hkd]

/-- **The pentagon relation around a pentagon.** Let the edges `i` and `k` of `T` be the two
diagonals from one vertex of a pentagon. Exchanging `k` then `i` leads to a triangulation `P`,
and exchanging `i`, then `k`, then `i` leads to `P` with the indices `i` and `k` exchanged; the
two composites of coordinate changes agree, up to the coordinate change of that re-indexing. -/
theorem flipHom_pentagon_of_isPentagonOf {T₁ T₂ T₂₁ P : IdealTriangulation G p cusp ι} {k : ι}
    {p₁ p₂ p₃ p₄ p₅ : C} (hik : k ≠ i) (hp : T.IsPentagonOf i k p₁ p₂ p₃ p₄ p₅)
    (h₁ : T.IsFlip T₁ k) (h₂ : T.IsFlip T₂ i) (h₁₂ : T₁.IsFlip P i) (h₂₁ : T₂.IsFlip T₂₁ k)
    (h₃ : T₂₁.IsFlip (P.reindex (Equiv.swap i k)) i) :
    (flipHom (R := R) q h₁).comp ((flipHom q h₁₂).comp (reindexHom q P (Equiv.swap i k))) =
      (flipHom q h₂).comp ((flipHom q h₂₁).comp (flipHom q h₃)) := by
  have hcT := hp.cornerCount_add_cornerCount
  rw [add_comm] at hcT
  have hcT₁ := h₁.cornerCount_add_cornerCount hcT
  have hcP := h₁₂.cornerCount_add_cornerCount hcT₁
  rw [add_comm] at hcP
  have pent := flipHom_pentagon (R := R) q (Ne.symm hik) h₁₂.symm h₁.symm h₂ h₂₁ h₃ hcP
  rw [← pent, ← AlgHom.comp_assoc (flipHom q h₁₂), flipHom_comp_flipHom_symm, AlgHom.id_comp,
    ← AlgHom.comp_assoc, flipHom_comp_flipHom_symm, AlgHom.id_comp]

end Reindex

section Formulas

open Skein Skein.QuantumTorus

variable [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)
  {T T' : IdealTriangulation G p cusp ι} {i : ι}

/-- The coordinate change of a diagonal exchange in the edge `i` sends the generator of the new
edge `i` to the inverse of the generator of the old one. -/
theorem flipHom_single_self (hf : T.IsFlip T' i) :
    flipHom (R := R) q hf (toFractionField q T'.edgeForm (e q T'.edgeForm (Pi.single i 1))) =
      (toFractionField q T.edgeForm (e q T.edgeForm (Pi.single i 1)))⁻¹ := by
  rw [isMutation_flipHom q hf (Pi.single i 1), T.flipMap_single_self hf.cornerCount_self, map_neg,
    AddMonoidHom.neg_apply, edgeForm_self, neg_zero, dilogRatio_zero, one_mul]
  exact (FractionField.isTwisted_toFractionField_e (R := R) q T.edgeForm).map_neg
    T.edgeForm_self (Pi.single i 1)

/-- The coordinate change of a diagonal exchange in the edge `i` on the generator of another edge
`h`: the dilogarithm ratio of index `σ h i` at the generator of `i`, times the monomial with
weight `1` on `h` and `a i h` on `i`. -/
theorem flipHom_single_of_ne (hf : T.IsFlip T' i) {h : ι} (hh : h ≠ i) :
    flipHom (R := R) q hf (toFractionField q T'.edgeForm (e q T'.edgeForm (Pi.single h 1))) =
      dilogRatio q (toFractionField q T.edgeForm (e q T.edgeForm (Pi.single i 1)))
          (T.adjacency h i) *
        toFractionField q T.edgeForm (e q T.edgeForm
          (Pi.single h 1 + (T.cornerCount i h : ℤ) • Pi.single i (1 : ℤ))) := by
  rw [isMutation_flipHom q hf (Pi.single h 1), T.flipMap_single_of_ne hh, map_add,
    AddMonoidHom.add_apply, map_zsmul, AddMonoidHom.smul_apply, edgeForm_self, smul_zero,
    add_zero, edgeForm_single_single]

/-- The coordinate change of a diagonal exchange in the edge `i` on the generator of another edge
`h` with `σ h i ≥ 0` and no corner from `i` to `h`: the generator is multiplied on the left by
`(1 + q X i) (1 + q ^ 3 X i) ⋯ (1 + q ^ (2 s - 1) X i)`, `s = σ h i`. -/
theorem flipHom_single_of_nonneg (hf : T.IsFlip T' i) {h : ι} (hh : h ≠ i)
    (hc : T.cornerCount i h = 0) (hs : 0 ≤ T.adjacency h i) :
    flipHom (R := R) q hf (toFractionField q T'.edgeForm (e q T'.edgeForm (Pi.single h 1))) =
      ((List.range (T.adjacency h i).toNat).map fun k : ℕ =>
        1 + (q : R) ^ (2 * k + 1) •
          toFractionField q T.edgeForm (e q T.edgeForm (Pi.single i 1))).prod *
        toFractionField q T.edgeForm (e q T.edgeForm (Pi.single h 1)) := by
  rw [flipHom_single_of_ne q hf hh, hc, Nat.cast_zero, zero_smul, add_zero, dilogRatio,
    if_pos hs, dilogPoly_eq_prod_range (D := FractionField R q T.edgeForm)]

/-- The coordinate change of a diagonal exchange in the edge `i` on the generator of another edge
`h` with `σ h i = - a i h`: the generator is multiplied on the left by the inverse of
`(1 + q (X i)⁻¹) (1 + q ^ 3 (X i)⁻¹) ⋯ (1 + q ^ (2 n - 1) (X i)⁻¹)`, `n = a i h`. -/
theorem flipHom_single_of_neg (hf : T.IsFlip T' i) {h : ι} (hh : h ≠ i)
    (hc : T.adjacency h i = -(T.cornerCount i h : ℤ)) :
    flipHom (R := R) q hf (toFractionField q T'.edgeForm (e q T'.edgeForm (Pi.single h 1))) =
      (((List.range (T.cornerCount i h)).map fun k : ℕ =>
        1 + (q : R) ^ (2 * k + 1) •
          (toFractionField q T.edgeForm (e q T.edgeForm (Pi.single i 1)))⁻¹).prod)⁻¹ *
        toFractionField q T.edgeForm (e q T.edgeForm (Pi.single h 1)) := by
  have h1 : T.edgeForm (Pi.single i 1) (Pi.single h 1) = (T.cornerCount i h : ℤ) := by
    rw [edgeForm_single_single, T.adjacency_antisymm, hc, neg_neg]
  rw [flipHom_single_of_ne q hf hh, hc, natCast_zsmul,
    FractionField.dilogRatio_neg_mul_toFractionField_e T.edgeForm_self _ _ _ h1,
    dilogPoly_eq_prod_range (D := FractionField R q T.edgeForm)]

omit [Fintype ι] [DecidableEq ι] in
/-- In a square no two adjacent sides of which are lifts of the same edge, the number `a i h` of
corners from the diagonal `i` to another edge `h` is determined by the entry `σ h i` of the
adjacency matrix: it is `0` when `σ h i ≥ 0` and `- σ h i` when `σ h i < 0`. -/
theorem IsLiftedSquare.cornerCount_of_adjacent_ne {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i)
    (h12 : T.label s(v₁, v₂) ≠ T.label s(v₂, v₃)) (h23 : T.label s(v₂, v₃) ≠ T.label s(v₃, v₄))
    (h34 : T.label s(v₃, v₄) ≠ T.label s(v₄, v₁)) (h41 : T.label s(v₄, v₁) ≠ T.label s(v₁, v₂))
    (h : ι) :
    (0 ≤ T.adjacency h i → T.cornerCount i h = 0) ∧
      (T.adjacency h i < 0 → T.adjacency h i = -(T.cornerCount i h : ℤ)) := by
  classical
  obtain ⟨a, ha⟩ := T.isEdge_iff_exists.mp hq.2.2.1
  obtain ⟨b, hb⟩ := T.isEdge_iff_exists.mp hq.2.2.2.1
  obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.1
  obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.1
  have hab : a ≠ b := fun hab => h12 (by rw [ha, hb, hab])
  have hbc : b ≠ c := fun hbc => h23 (by rw [hb, hc, hbc])
  have hcd : c ≠ d := fun hcd => h34 (by rw [hc, hd, hcd])
  have hda : d ≠ a := fun hda => h41 (by rw [hd, ha, hda])
  unfold adjacency
  rw [hq.cornerCount_left hi ha hc h, hq.cornerCount_right hi hb hd h]
  by_cases e1 : h = a <;> by_cases e2 : h = b <;> by_cases e3 : h = c <;> by_cases e4 : h = d <;>
    simp_all

/-- The coordinate change of a diagonal exchange in the edge `i`, as an isomorphism of the
fraction algebras of the Chekhov–Fock algebras. -/
noncomputable def flipAlgEquiv (hf : T.IsFlip T' i) :
    T'.FractionAlgebra R q ≃ₐ[R] T.FractionAlgebra R q :=
  flipEquiv q hf

/-- The coordinate change of a diagonal exchange in the edge `i` sends the generator `X i` to
`(X i)⁻¹`. -/
theorem flipAlgEquiv_fractionGen_self (hf : T.IsFlip T' i) :
    flipAlgEquiv (R := R) q hf (T'.fractionGen q i) = (T.fractionGen q i)⁻¹ :=
  flipHom_single_self q hf

/-- **The formula of Chekhov and Fock for a diagonal exchange.** Let `T'` be obtained from `T`
by a diagonal exchange in the edge `i`, inside a square `v₁ v₂ v₃ v₄` with diagonal `v₂ v₄` no
two adjacent sides of which are lifts of the same edge. The coordinate change sends `X i` to
`(X i)⁻¹` and, for every other edge `h`, with `s = σ h i`, it sends `X h` to
`(1 + q X i) (1 + q ^ 3 X i) ⋯ (1 + q ^ (2 s - 1) X i) X h` if `s ≥ 0` and to
`((1 + q (X i)⁻¹) (1 + q ^ 3 (X i)⁻¹) ⋯ (1 + q ^ (2 |s| - 1) (X i)⁻¹))⁻¹ X h` if `s < 0`. -/
theorem flipAlgEquiv_fractionGen_of_adjacent_ne (hf : T.IsFlip T' i) {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i)
    (h12 : T.label s(v₁, v₂) ≠ T.label s(v₂, v₃)) (h23 : T.label s(v₂, v₃) ≠ T.label s(v₃, v₄))
    (h34 : T.label s(v₃, v₄) ≠ T.label s(v₄, v₁))
    (h41 : T.label s(v₄, v₁) ≠ T.label s(v₁, v₂)) :
    flipAlgEquiv (R := R) q hf (T'.fractionGen q i) = (T.fractionGen q i)⁻¹ ∧
      ∀ h : ι, h ≠ i →
        (0 ≤ T.adjacency h i → flipAlgEquiv q hf (T'.fractionGen q h) =
          ((List.range (T.adjacency h i).toNat).map
            fun k : ℕ => 1 + (q : R) ^ (2 * k + 1) • T.fractionGen q i).prod *
              T.fractionGen q h) ∧
        (T.adjacency h i < 0 → flipAlgEquiv q hf (T'.fractionGen q h) =
          (((List.range (-T.adjacency h i).toNat).map
            fun k : ℕ => 1 + (q : R) ^ (2 * k + 1) • (T.fractionGen q i)⁻¹).prod)⁻¹ *
              T.fractionGen q h) := by
  refine ⟨flipAlgEquiv_fractionGen_self q hf, fun h hh => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · have hc := (hq.cornerCount_of_adjacent_ne hi h12 h23 h34 h41 h).1 hs
    exact flipHom_single_of_nonneg q hf hh hc hs
  · have hc := (hq.cornerCount_of_adjacent_ne hi h12 h23 h34 h41 h).2 hs
    have e : (-T.adjacency h i).toNat = T.cornerCount i h := by
      rw [hc, neg_neg, Int.toNat_natCast]
    rw [e]
    exact flipHom_single_of_neg q hf hh hc

/-- The coordinate change fixes the generator of an edge `h` with `σ h i = 0` and no corner from
`i` to `h`. -/
theorem flipAlgEquiv_fractionGen_zero (hf : T.IsFlip T' i) {h : ι} (hh : h ≠ i)
    (hs : T.adjacency h i = 0) (hc : T.cornerCount i h = 0) :
    flipAlgEquiv (R := R) q hf (T'.fractionGen q h) = T.fractionGen q h := by
  have h1 := flipHom_single_of_nonneg (R := R) q hf hh hc hs.ge
  rw [hs, Int.toNat_zero, List.range_zero, List.map_nil, List.prod_nil, one_mul] at h1
  exact h1

/-- The coordinate change multiplies the generator of an edge `h` with `σ h i = 1` and no corner
from `i` to `h` by `1 + q X i`. -/
theorem flipAlgEquiv_fractionGen_one (hf : T.IsFlip T' i) {h : ι} (hh : h ≠ i)
    (hs : T.adjacency h i = 1) (hc : T.cornerCount i h = 0) :
    flipAlgEquiv (R := R) q hf (T'.fractionGen q h) =
      (1 + (q : R) • T.fractionGen q i) * T.fractionGen q h := by
  have h1 := flipHom_single_of_nonneg (R := R) q hf hh hc (by rw [hs]; exact zero_le_one)
  rw [hs, Int.toNat_one, List.range_one, List.map_singleton, List.prod_singleton, Nat.mul_zero,
    zero_add, pow_one] at h1
  exact h1

/-- The coordinate change multiplies the generator of an edge `h` with `σ h i = 2` and no corner
from `i` to `h` by `(1 + q X i) (1 + q ^ 3 X i)`. -/
theorem flipAlgEquiv_fractionGen_two (hf : T.IsFlip T' i) {h : ι} (hh : h ≠ i)
    (hs : T.adjacency h i = 2) (hc : T.cornerCount i h = 0) :
    flipAlgEquiv (R := R) q hf (T'.fractionGen q h) =
      (1 + (q : R) • T.fractionGen q i) * (1 + (q : R) ^ 3 • T.fractionGen q i) *
        T.fractionGen q h := by
  have h1 := flipHom_single_of_nonneg (R := R) q hf hh hc (by rw [hs]; exact zero_le_two)
  have e : (2 : ℤ).toNat = 2 := rfl
  rw [hs, e, List.range_succ, List.range_one, List.map_append, List.map_singleton,
    List.map_singleton, List.prod_append, List.prod_singleton, List.prod_singleton, Nat.mul_zero,
    zero_add, pow_one] at h1
  exact h1

/-- The coordinate change multiplies the generator of an edge `h` with `σ h i = -1` and one
corner from `i` to `h` by the inverse of `1 + q (X i)⁻¹`. -/
theorem flipAlgEquiv_fractionGen_neg_one (hf : T.IsFlip T' i) {h : ι} (hh : h ≠ i)
    (hs : T.adjacency h i = -1) (hc : T.cornerCount i h = 1) :
    flipAlgEquiv (R := R) q hf (T'.fractionGen q h) =
      (1 + (q : R) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q h := by
  have h1 := flipHom_single_of_neg (R := R) q hf hh (by rw [hs, hc]; rfl)
  rw [hc, List.range_one, List.map_singleton, List.prod_singleton, Nat.mul_zero, zero_add,
    pow_one] at h1
  exact h1

/-- The coordinate change multiplies the generator of an edge `h` with `σ h i = -2` and two
corners from `i` to `h` by the inverses of `1 + q (X i)⁻¹` and `1 + q ^ 3 (X i)⁻¹`. -/
theorem flipAlgEquiv_fractionGen_neg_two (hf : T.IsFlip T' i) {h : ι} (hh : h ≠ i)
    (hs : T.adjacency h i = -2) (hc : T.cornerCount i h = 2) :
    flipAlgEquiv (R := R) q hf (T'.fractionGen q h) =
      (1 + (q : R) • (T.fractionGen q i)⁻¹)⁻¹ * (1 + (q : R) ^ 3 • (T.fractionGen q i)⁻¹)⁻¹ *
        T.fractionGen q h := by
  have h1 := flipHom_single_of_neg (R := R) q hf hh (by rw [hs, hc]; rfl)
  rw [hc, List.range_succ, List.range_one, List.map_append, List.map_singleton,
    List.map_singleton, List.prod_append, List.prod_singleton, List.prod_singleton, Nat.mul_zero,
    zero_add, pow_one] at h1
  have hcomm : Commute (1 + (q : R) • (toFractionField q T.edgeForm
      (e q T.edgeForm (Pi.single i 1)))⁻¹) (1 + (q : R) ^ (2 * 1 + 1) • (toFractionField q
        T.edgeForm (e q T.edgeForm (Pi.single i 1)))⁻¹) :=
    (Commute.one_left _).add_left
      (((Commute.one_right _).add_right ((Commute.refl _).smul_right _)).smul_left _)
  have hcomm' := (hcomm.inv_left₀).inv_right₀
  rw [mul_inv_rev, ← hcomm'.eq] at h1
  exact h1

/-- The coordinate change multiplies the generator of an edge `h` with `σ h i = 0` and one corner
from `i` to `h` by `X i`. -/
theorem flipAlgEquiv_fractionGen_mul (hf : T.IsFlip T' i) {h : ι} (hh : h ≠ i)
    (hs : T.adjacency h i = 0) (hc : T.cornerCount i h = 1) :
    flipAlgEquiv (R := R) q hf (T'.fractionGen q h) = T.fractionGen q i * T.fractionGen q h := by
  have h1 := flipHom_single_of_ne (R := R) q hf hh
  have h2 := (FractionField.isTwisted_toFractionField_e (R := R) q T.edgeForm).map_add
    (Pi.single i 1) (Pi.single h 1)
  rw [edgeForm_single_single, T.adjacency_antisymm, hs, neg_zero, neg_zero, zpow_zero,
    Units.val_one, one_smul] at h2
  rw [hs, dilogRatio_zero, one_mul, hc, Nat.cast_one, one_smul, add_comm, h2] at h1
  exact h1

/-- The formulas of Bonahon and Liu for a map `Ψ` from the fraction algebra of `T'` to that of
`T`, with respect to an edge `i` and four edges `j`, `k`, `l`, `m`: the map fixes `X h` for `h`
not among `i`, `j`, `k`, `l`, `m`, sends `X i` to `(X i)⁻¹`, and is given on the other generators
by the formulas of the five cases: `j`, `k`, `l`, `m` distinct; `j = l` and `k ≠ m`; `j = k` and
`l ≠ m`; `j = l` and `k = m`; `j = k` and `l = m`. -/
def SidesFormulas (T T' : IdealTriangulation G p cusp ι) (i j k l m : ι)
    (Ψ : T'.FractionAlgebra R q → T.FractionAlgebra R q) : Prop :=
  (∀ h : ι, h ≠ i → h ≠ j → h ≠ k → h ≠ l → h ≠ m → Ψ (T'.fractionGen q h) = T.fractionGen q h) ∧
    Ψ (T'.fractionGen q i) = (T.fractionGen q i)⁻¹ ∧
    (j ≠ k → j ≠ l → j ≠ m → k ≠ l → k ≠ m → l ≠ m →
      Ψ (T'.fractionGen q j) = (1 + (q : R) • T.fractionGen q i) * T.fractionGen q j ∧
      Ψ (T'.fractionGen q k) = (1 + (q : R) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q k ∧
      Ψ (T'.fractionGen q l) = (1 + (q : R) • T.fractionGen q i) * T.fractionGen q l ∧
      Ψ (T'.fractionGen q m) = (1 + (q : R) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q m) ∧
    (j = l → k ≠ m →
      Ψ (T'.fractionGen q j) =
        (1 + (q : R) • T.fractionGen q i) * (1 + (q : R) ^ 3 • T.fractionGen q i) *
          T.fractionGen q j ∧
      Ψ (T'.fractionGen q k) = (1 + (q : R) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q k ∧
      Ψ (T'.fractionGen q m) = (1 + (q : R) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q m) ∧
    (j = k → l ≠ m →
      Ψ (T'.fractionGen q j) = T.fractionGen q i * T.fractionGen q j ∧
      Ψ (T'.fractionGen q l) = (1 + (q : R) • T.fractionGen q i) * T.fractionGen q l ∧
      Ψ (T'.fractionGen q m) = (1 + (q : R) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q m) ∧
    (j = l → k = m →
      Ψ (T'.fractionGen q j) =
        (1 + (q : R) • T.fractionGen q i) * (1 + (q : R) ^ 3 • T.fractionGen q i) *
          T.fractionGen q j ∧
      Ψ (T'.fractionGen q k) =
        (1 + (q : R) • (T.fractionGen q i)⁻¹)⁻¹ * (1 + (q : R) ^ 3 • (T.fractionGen q i)⁻¹)⁻¹ *
          T.fractionGen q k) ∧
    (j = k → l = m →
      Ψ (T'.fractionGen q j) = T.fractionGen q i * T.fractionGen q j ∧
      Ψ (T'.fractionGen q l) = T.fractionGen q i * T.fractionGen q l)

/-- **The formulas of Bonahon and Liu for a diagonal exchange.** Let `T'` be obtained from `T`
by a diagonal exchange in the edge `i`, inside the square `v₁ v₂ v₃ v₄` with diagonal `v₂ v₄`,
whose sides `v₂ v₃`, `v₁ v₂`, `v₄ v₁`, `v₃ v₄` are lifts of the edges `j`, `k`, `l`, `m`. The
coordinate change fixes `X h` for `h` not among `i`, `j`, `k`, `l`, `m`, sends `X i` to
`(X i)⁻¹`, and is given on the other generators by the formulas of the five cases. -/
theorem sidesFormulas_flipAlgEquiv (hf : T.IsFlip T' i) {v₁ v₂ v₃ v₄ : C} {j k l m : ι}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i)
    (hj : T.label s(v₂, v₃) = some j) (hk : T.label s(v₁, v₂) = some k)
    (hl : T.label s(v₄, v₁) = some l) (hm : T.label s(v₃, v₄) = some m) :
    SidesFormulas (R := R) q T T' i j k l m (flipAlgEquiv q hf) := by
  unfold SidesFormulas
  have hσ : ∀ h : ι, T.adjacency h i =
      ((if h = j then 1 else 0) + (if h = l then 1 else 0) : ℤ) -
        ((if h = k then 1 else 0) + (if h = m then 1 else 0)) := by
    intro h
    unfold adjacency
    rw [hq.cornerCount_right hi hj hl h, hq.cornerCount_left hi hk hm h]
    push_cast
    rfl
  have hc : ∀ h : ι, T.cornerCount i h = (if h = k then 1 else 0) + (if h = m then 1 else 0) :=
    fun h => hq.cornerCount_left hi hk hm h
  obtain ⟨nk, nj, nm, nl⟩ := hf.label_side_ne hq hi
  have hki : k ≠ i := fun h => nk (h ▸ hk)
  have hji : j ≠ i := fun h => nj (h ▸ hj)
  have hmi : m ≠ i := fun h => nm (h ▸ hm)
  have hli : l ≠ i := fun h => nl (h ▸ hl)
  obtain ⟨t1, t2, t3, t4⟩ := hf.not_three_sides hq hi hk hj hm hl
  refine ⟨fun h hhi hhj hhk hhl hhm => ?_, flipAlgEquiv_fractionGen_self q hf, ?_, ?_, ?_, ?_, ?_⟩
  · exact flipAlgEquiv_fractionGen_zero q hf hhi (by rw [hσ]; simp [hhj, hhk, hhl, hhm])
      (by rw [hc]; simp [hhk, hhm])
  · intro hjk hjl hjm hkl hkm hlm
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact flipAlgEquiv_fractionGen_one q hf hji (by rw [hσ]; simp [hjk, hjl, hjm])
        (by rw [hc]; simp [hjk, hjm])
    · exact flipAlgEquiv_fractionGen_neg_one q hf hki
        (by rw [hσ]; simp [Ne.symm hjk, hkl, hkm]) (by rw [hc]; simp [hkm])
    · exact flipAlgEquiv_fractionGen_one q hf hli
        (by rw [hσ]; simp [Ne.symm hjl, Ne.symm hkl, hlm]) (by rw [hc]; simp [Ne.symm hkl, hlm])
    · exact flipAlgEquiv_fractionGen_neg_one q hf hmi
        (by rw [hσ]; simp [Ne.symm hjm, Ne.symm hkm, Ne.symm hlm])
        (by rw [hc]; simp [Ne.symm hkm])
  · rintro rfl hkm
    have hjk : j ≠ k := fun h => t2 ⟨h.symm, rfl⟩
    have hjm : j ≠ m := fun h => t4 ⟨h.symm, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · exact flipAlgEquiv_fractionGen_two q hf hji (by rw [hσ]; simp [hjk, hjm])
        (by rw [hc]; simp [hjk, hjm])
    · exact flipAlgEquiv_fractionGen_neg_one q hf hki
        (by rw [hσ]; simp [Ne.symm hjk, hkm]) (by rw [hc]; simp [hkm])
    · exact flipAlgEquiv_fractionGen_neg_one q hf hmi
        (by rw [hσ]; simp [Ne.symm hjm, Ne.symm hkm]) (by rw [hc]; simp [Ne.symm hkm])
  · rintro rfl hlm
    have hjm : j ≠ m := fun h => t1 ⟨rfl, h⟩
    have hjl : j ≠ l := fun h => t2 ⟨rfl, h⟩
    refine ⟨?_, ?_, ?_⟩
    · exact flipAlgEquiv_fractionGen_mul q hf hji (by rw [hσ]; simp [hjl, hjm])
        (by rw [hc]; simp [hjm])
    · exact flipAlgEquiv_fractionGen_one q hf hli
        (by rw [hσ]; simp [Ne.symm hjl, hlm]) (by rw [hc]; simp [Ne.symm hjl, hlm])
    · exact flipAlgEquiv_fractionGen_neg_one q hf hmi
        (by rw [hσ]; simp [Ne.symm hjm, Ne.symm hlm]) (by rw [hc]; simp [Ne.symm hjm])
  · rintro rfl rfl
    have hjk : j ≠ k := fun h => t2 ⟨h.symm, rfl⟩
    refine ⟨?_, ?_⟩
    · exact flipAlgEquiv_fractionGen_two q hf hji (by rw [hσ]; simp [hjk])
        (by rw [hc]; simp [hjk])
    · exact flipAlgEquiv_fractionGen_neg_two q hf hki (by rw [hσ]; simp [Ne.symm hjk])
        (by rw [hc]; simp)
  · rintro rfl rfl
    have hjl : j ≠ l := fun h => t2 ⟨rfl, h⟩
    refine ⟨?_, ?_⟩
    · exact flipAlgEquiv_fractionGen_mul q hf hji (by rw [hσ]; simp [hjl])
        (by rw [hc]; simp [hjl])
    · exact flipAlgEquiv_fractionGen_mul q hf hli (by rw [hσ]; simp [Ne.symm hjl])
        (by rw [hc]; simp [Ne.symm hjl])

end Formulas

end IdealTriangulation

end FareySet
