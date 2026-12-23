/-
Lifted simplices of the universal covering of a triangulated space as chains of tuples.
-/
import Canon.Lemmas.Triangulation.UniversalChains.Alternating
import Canon.Lemmas.Triangulation.TwistedBoundary
import Canon.Lemmas.Triangulation.TwistedCellular
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The chains of the universal covering as chains of tuples of lifted vertices

A lift of a vertex `v` of a triangulated space to the universal covering is a pair of `v` and a
class `g` of loops at the base point: the class of `g` followed by the chosen path to `v`.  A
simplex lifted through such a point over its least vertex gives a tuple of lifted vertices.  The
chains of the universal covering, columns over the integral group ring, are compared with the
chains of tuples of lifted vertices by these tuples in one direction and, in the other, by
orientation: a tuple of the vertices of a lifted simplex in any order gives the simplex with the
sign of the order, every other tuple gives zero.

* `TriangulationB.augmentation`: the augmentation of the group ring.
* `TriangulationB.universalBoundary`: the boundary over the group ring.
* `TriangulationB.orientTuples`: the orientation.
* `TriangulationB.orientTuples_bdry`: it is a chain map on compatible tuples.
* `TriangulationB.orientTuples_eq_single`: tuples over one simplex give a multiple of it.
* `TriangulationB.exists_of_coeff_orientTuples_ne_zero`: where the coefficients come from.
* `TriangulationB.universalBoundary_mul`: the boundary squares to zero.
-/

open TupleComplex Finsupp

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- The augmentation of the integral group ring of the fundamental group. -/
noncomputable def augmentation (x₀ : X) : MonoidAlgebra ℤ (FundamentalGroup X x₀) →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ (FundamentalGroup X x₀) 1).toRingHom

/-- The augmentation of a multiple of a loop class. -/
@[simp] theorem augmentation_single (g : FundamentalGroup X x₀) (a : ℤ) :
    augmentation x₀ (MonoidAlgebra.single g a) = a := by
  simp [augmentation, MonoidAlgebra.lift_single]

/-- The boundary of the simplicial chains of the universal covering in the bases of lifted
simplices, over the group ring of the fundamental group; rows are targets. -/
noncomputable def universalBoundary (n : ℕ) :
    Matrix (T.Simplex n) (T.Simplex (n + 1)) (MonoidAlgebra ℤ (FundamentalGroup X x₀)) :=
  Matrix.of fun p q => ∑ i : Fin (n + 2), if q.face i = p then
    MonoidAlgebra.single (T.edgeLoop γ (q.vertex 0) (p.vertex 0)) ((-1 : ℤ) ^ (i : ℕ)) else 0

/-- The lift of a simplex through the point `g` over its least vertex, as a tuple of lifted
vertices. -/
noncomputable def liftTuple {n : ℕ} (s : T.Simplex n) (g : FundamentalGroup X x₀) :
    Fin (n + 1) → Fin T.numVertices × FundamentalGroup X x₀ :=
  fun j => (s.vertex j, T.edgeLoop γ (s.vertex 0) (s.vertex j) * g)

/-- A tuple of lifted vertices is compatible if its vertices lie in one face and the loops
follow the edges. -/
def IsCompatible {k : ℕ} (w : Fin k → Fin T.numVertices × FundamentalGroup X x₀) : Prop :=
  (∃ f ∈ T.faces, ∀ i, (w i).1 ∈ f) ∧ ∀ i j, (w j).2 = T.edgeLoop γ (w i).1 (w j).1 * (w i).2

variable {T γ}

/-- Reindexing keeps compatibility. -/
theorem IsCompatible.comp {k l : ℕ} {w : Fin k → Fin T.numVertices × FundamentalGroup X x₀}
    (hw : T.IsCompatible γ w) (f : Fin l → Fin k) : T.IsCompatible γ (w ∘ f) :=
  ⟨hw.1.imp fun _ hs => ⟨hs.1, fun i => hs.2 (f i)⟩, fun i j => hw.2 (f i) (f j)⟩

/-- In a compatible tuple, equal vertices have equal lifts. -/
theorem IsCompatible.eq_of_fst_eq {k : ℕ}
    {w : Fin k → Fin T.numVertices × FundamentalGroup X x₀} (hw : T.IsCompatible γ w) {i j : Fin k}
    (h : (w i).1 = (w j).1) : w i = w j :=
  Prod.ext h (by rw [hw.2 i j, h, T.edgeLoop_self γ, one_mul])

/-- Lifted simplices are compatible. -/
theorem isCompatible_liftTuple {n : ℕ} (s : T.Simplex n) (g : FundamentalGroup X x₀) :
    T.IsCompatible γ (T.liftTuple γ s g) :=
  ⟨⟨s.1, s.2.1, fun i => s.vertex_mem i⟩, fun i j => by
    simp only [liftTuple]
    rw [← mul_assoc, T.edgeLoop_mul γ s.2.1 (s.vertex_mem 0) (s.vertex_mem i) (s.vertex_mem j)]⟩

/-- A face of a lifted simplex is a lifted face. -/
theorem liftTuple_comp_succAbove {n : ℕ} (s : T.Simplex (n + 1)) (g : FundamentalGroup X x₀)
    (i : Fin (n + 2)) : T.liftTuple γ s g ∘ i.succAbove =
      T.liftTuple γ (s.face i) (T.edgeLoop γ (s.vertex 0) ((s.face i).vertex 0) * g) := by
  funext j
  simp only [liftTuple, Function.comp_apply, s.face_vertex]
  rw [← mul_assoc, T.edgeLoop_mul γ s.2.1 (s.vertex_mem 0) (s.vertex_mem _) (s.vertex_mem _)]

/-- A lifted simplex with ordered vertices determines the simplex, the lift and the order. -/
theorem liftTuple_comp_inj {n : ℕ} {s s' : T.Simplex n} {g g' : FundamentalGroup X x₀}
    {σ σ' : Equiv.Perm (Fin (n + 1))}
    (h : T.liftTuple γ s g ∘ σ = T.liftTuple γ s' g' ∘ σ') : s = s' ∧ g = g' ∧ σ = σ' := by
  classical
  have hv : ⇑s.vertex ∘ σ = ⇑s'.vertex ∘ σ' := funext fun j => congrArg Prod.fst (congrFun h j)
  obtain rfl : s = s' := by
    have hr := congrArg Set.range hv
    rw [Set.range_comp, Set.range_comp, σ.surjective.range_eq, σ'.surjective.range_eq,
      Set.image_univ, Set.image_univ] at hr
    have h1 : Set.range s.vertex = (s.1 : Set _) := Finset.range_orderEmbOfFin _ _
    have h2 : Set.range s'.vertex = (s'.1 : Set _) := Finset.range_orderEmbOfFin _ _
    rw [h1, h2] at hr
    exact Subtype.ext (Finset.coe_injective hr)
  obtain rfl : σ = σ' := Equiv.ext fun j => s.vertex.injective (congrFun hv j)
  refine ⟨rfl, ?_, rfl⟩
  have h0 := congrArg Prod.snd (congrFun h (σ.symm 0))
  simpa [liftTuple, T.edgeLoop_self γ] using h0

/-- A compatible tuple of distinct vertices is a lifted simplex in some order. -/
theorem IsCompatible.exists_eq_liftTuple {n : ℕ}
    {w : Fin (n + 1) → Fin T.numVertices × FundamentalGroup X x₀} (hw : T.IsCompatible γ w)
    (hinj : Function.Injective fun i => (w i).1) :
    ∃ (s : T.Simplex n) (g : FundamentalGroup X x₀) (σ : Equiv.Perm (Fin (n + 1))),
      w = T.liftTuple γ s g ∘ σ := by
  classical
  obtain ⟨f, hf, hwf⟩ := hw.1
  let s : T.Simplex n := ⟨Finset.univ.image fun i => (w i).1,
    T.down_closed f hf _ (Finset.image_subset_iff.2 fun i _ => hwf i)
      (Finset.univ_nonempty.image _), by rw [Finset.card_image_of_injective _ hinj]; simp⟩
  let τ : Fin (n + 1) → Fin (n + 1) := fun i =>
    (s.1.orderIsoOfFin s.2.2).symm ⟨(w i).1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hτ : ∀ i, s.vertex (τ i) = (w i).1 := fun i =>
    congrArg Subtype.val ((s.1.orderIsoOfFin s.2.2).apply_symm_apply _)
  have hbij : Function.Bijective τ := Finite.injective_iff_bijective.1 fun i j h => by
    apply hinj
    change (w i).1 = (w j).1
    rw [← hτ i, ← hτ j, h]
  obtain ⟨i₀, hi₀⟩ := hbij.2 0
  refine ⟨s, (w i₀).2, Equiv.ofBijective τ hbij, funext fun i => Prod.ext (hτ i).symm ?_⟩
  simp only [liftTuple, Function.comp_apply, Equiv.ofBijective_apply, hτ]
  rw [hw.2 i₀ i, ← hi₀, hτ]

variable (T γ)

open Classical in
/-- The oriented lifted simplex of a tuple of lifted vertices, zero if there is none. -/
noncomputable def orientTuple {n : ℕ}
    (w : Fin (n + 1) → Fin T.numVertices × FundamentalGroup X x₀) :
    T.Simplex n → MonoidAlgebra ℤ (FundamentalGroup X x₀) :=
  if h : ∃ p : (T.Simplex n × FundamentalGroup X x₀) × Equiv.Perm (Fin (n + 1)),
      w = T.liftTuple γ p.1.1 p.1.2 ∘ p.2 then
    (Equiv.Perm.sign h.choose.2 : ℤ) •
      Pi.single h.choose.1.1 (MonoidAlgebra.single h.choose.1.2 (1 : ℤ))
  else 0

/-- The orientation of chains of tuples of lifted vertices: a chain of lifted simplices. -/
noncomputable def orientTuples (n : ℕ) :
    Chain (Fin T.numVertices × FundamentalGroup X x₀) (n + 1) →ₗ[ℤ]
      (T.Simplex n → MonoidAlgebra ℤ (FundamentalGroup X x₀)) :=
  Finsupp.linearCombination ℤ (T.orientTuple γ)

/-- The orientation of a lifted simplex in any order. -/
theorem orientTuples_liftTuple_comp {n : ℕ} (s : T.Simplex n) (g : FundamentalGroup X x₀)
    (σ : Equiv.Perm (Fin (n + 1))) [DecidableEq (T.Simplex n)] :
    T.orientTuples γ n (single (T.liftTuple γ s g ∘ σ) 1) =
      (Equiv.Perm.sign σ : ℤ) • Pi.single s (MonoidAlgebra.single g (1 : ℤ)) := by
  classical
  have h : ∃ p : (T.Simplex n × FundamentalGroup X x₀) × Equiv.Perm (Fin (n + 1)),
      T.liftTuple γ s g ∘ σ = T.liftTuple γ p.1.1 p.1.2 ∘ p.2 := ⟨((s, g), σ), rfl⟩
  rw [orientTuples, linearCombination_single, one_smul, orientTuple, dif_pos h]
  obtain ⟨h1, h2, h3⟩ := liftTuple_comp_inj h.choose_spec
  rw [← h1, ← h2, ← h3]
  congr 2
  exact Subsingleton.elim _ _

/-- The orientation of a lifted simplex. -/
theorem orientTuples_liftTuple {n : ℕ} (s : T.Simplex n) (g : FundamentalGroup X x₀)
    [DecidableEq (T.Simplex n)] :
    T.orientTuples γ n (single (T.liftTuple γ s g) 1) =
      Pi.single s (MonoidAlgebra.single g (1 : ℤ)) := by
  have h := T.orientTuples_liftTuple_comp γ s g 1
  rw [Equiv.Perm.sign_one, Units.val_one, one_smul] at h
  exact h

/-- Orientation is alternating. -/
theorem isAlternating_orientTuples (n : ℕ) : IsAlternating (T.orientTuples γ n) := by
  classical
  intro w σ
  by_cases h : ∃ p : (T.Simplex n × FundamentalGroup X x₀) × Equiv.Perm (Fin (n + 1)),
      w = T.liftTuple γ p.1.1 p.1.2 ∘ p.2
  · obtain ⟨⟨⟨s, g⟩, τ⟩, rfl⟩ := h
    rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, T.orientTuples_liftTuple_comp,
      T.orientTuples_liftTuple_comp, Equiv.Perm.sign_mul, smul_smul, Units.val_mul, mul_comm]
  · have h' : ¬∃ p : (T.Simplex n × FundamentalGroup X x₀) × Equiv.Perm (Fin (n + 1)),
        w ∘ σ = T.liftTuple γ p.1.1 p.1.2 ∘ p.2 := fun ⟨⟨p, τ⟩, hp⟩ => h ⟨(p, τ * σ⁻¹), by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ← hp, Function.comp_assoc,
        ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one, Function.comp_id]⟩
    simp only [orientTuples, linearCombination_single, orientTuple, dif_neg h,
      dif_neg h', smul_zero]

omit T γ in
/-- Chains of lifted simplices have no element of order two. -/
theorem eq_zero_of_eq_neg {ι : Type*} (a : ι → MonoidAlgebra ℤ (FundamentalGroup X x₀))
    (h : a = -a) : a = 0 := by
  funext i
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  have h1 := congrArg (fun y => y.coeff g) (congrFun h i)
  simp at h1
  simpa using eq_zero_of_neg_eq h1.symm

/-- The boundary of a lifted simplex, column by column. -/
theorem universalBoundary_mulVec_single {n : ℕ} [DecidableEq (T.Simplex n)]
    [DecidableEq (T.Simplex (n + 1))] (s : T.Simplex (n + 1)) (g : FundamentalGroup X x₀) :
    (T.universalBoundary γ n).mulVec (Pi.single s (MonoidAlgebra.single g (1 : ℤ))) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Pi.single (s.face i)
        (MonoidAlgebra.single (T.edgeLoop γ (s.vertex 0) ((s.face i).vertex 0) * g) (1 : ℤ)) := by
  funext p
  rw [Finset.sum_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single s
    (fun q _ hq => by rw [Pi.single_eq_of_ne hq, mul_zero])
    (fun h => absurd (Finset.mem_univ s) h), Pi.single_eq_same, universalBoundary,
    Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply]
  by_cases hi : s.face i = p
  · subst hi
    rw [if_pos rfl, Pi.single_eq_same, MonoidAlgebra.single_mul_single, mul_one,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  · rw [if_neg hi, zero_mul, Pi.single_eq_of_ne (Ne.symm hi), smul_zero]

/-- **Orientation commutes with the boundary** on a compatible tuple. -/
theorem orientTuples_bdry_single {n : ℕ}
    (w : Fin (n + 2) → Fin T.numVertices × FundamentalGroup X x₀) (hw : T.IsCompatible γ w) :
    T.orientTuples γ n (bdry _ (n + 1) (single w 1)) =
      (T.universalBoundary γ n).mulVec (T.orientTuples γ (n + 1) (single w 1)) := by
  classical
  have hL := (T.isAlternating_orientTuples γ n).comp_bdry
  by_cases hinj : Function.Injective fun i => (w i).1
  · obtain ⟨s, g, σ, rfl⟩ := hw.exists_eq_liftTuple hinj
    refine (hL _ σ).trans ?_
    rw [T.orientTuples_liftTuple_comp, Matrix.mulVec_smul]
    congr 1
    rw [LinearMap.comp_apply, bdry_single, map_sum, universalBoundary_mulVec_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, liftTuple_comp_succAbove, orientTuples_liftTuple]
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    have h := hw.eq_of_fst_eq hij
    rw [show T.orientTuples γ n (bdry _ (n + 1) (single w 1)) = 0 from
        hL.apply_eq_zero eq_zero_of_eq_neg hne h,
      (T.isAlternating_orientTuples γ (n + 1)).apply_eq_zero eq_zero_of_eq_neg hne h,
      Matrix.mulVec_zero]

/-- Orientation commutes with the boundary on chains of compatible tuples. -/
theorem orientTuples_bdry {n : ℕ}
    (c : Chain (Fin T.numVertices × FundamentalGroup X x₀) (n + 2))
    (hc : ∀ w ∈ c.support, T.IsCompatible γ w) :
    T.orientTuples γ n (bdry _ (n + 1) c) =
      (T.universalBoundary γ n).mulVec (T.orientTuples γ (n + 1) c) := by
  classical
  conv_lhs => rw [← Finsupp.sum_single c]
  conv_rhs => rw [← Finsupp.sum_single c]
  simp only [Finsupp.sum, map_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← smul_single_one w, map_smul, map_smul, map_smul, Matrix.mulVec_smul,
    T.orientTuples_bdry_single γ w (hc w hw)]

/-- Tuples of lifts of the vertices of a simplex give a multiple of that simplex. -/
theorem orientTuples_eq_single {n : ℕ} [DecidableEq (T.Simplex n)] (s : T.Simplex n)
    (c : Chain (Fin T.numVertices × FundamentalGroup X x₀) (n + 1))
    (hc : ∀ w ∈ c.support, ∀ l, (w l).1 ∈ s.1) :
    T.orientTuples γ n c = Pi.single s (T.orientTuples γ n c s) := by
  funext q
  rcases eq_or_ne q s with rfl | hq
  · rw [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne hq, ← Finsupp.sum_single c, Finsupp.sum, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [← smul_single_one, map_smul, Pi.smul_apply]
  by_cases h : ∃ p : (T.Simplex n × FundamentalGroup X x₀) × Equiv.Perm (Fin (n + 1)),
      w = T.liftTuple γ p.1.1 p.1.2 ∘ p.2
  · obtain ⟨⟨⟨q', g⟩, σ⟩, rfl⟩ := h
    rw [orientTuples_liftTuple_comp, Pi.smul_apply]
    have hne : q ≠ q' := by
      rintro rfl
      refine hq (Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_)
        (s.2.2.le.trans q.2.2.ge)))
      obtain ⟨k, rfl⟩ : v ∈ Set.range q.vertex := by
        rw [show Set.range q.vertex = (q.1 : Set _) from Finset.range_orderEmbOfFin _ _]
        exact hv
      simpa [liftTuple] using hc _ hw (σ.symm k)
    rw [Pi.single_eq_of_ne hne, smul_zero, smul_zero]
  · simp only [orientTuples, linearCombination_single, orientTuple, dif_neg h, smul_zero,
      Pi.zero_apply]

/-- A lifted simplex with a non-zero coefficient in the orientation of a chain of tuples has its
vertices among those of a tuple of the chain. -/
theorem exists_of_coeff_orientTuples_ne_zero {n : ℕ}
    {c : Chain (Fin T.numVertices × FundamentalGroup X x₀) (n + 1)} {s : T.Simplex n}
    {g : FundamentalGroup X x₀} (h : (T.orientTuples γ n c s).coeff g ≠ 0) :
    ∃ w ∈ c.support, ∀ i, ∃ l, w l = T.liftTuple γ s g i := by
  classical
  by_contra! hne
  refine h ?_
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, Finset.sum_apply, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [← smul_single_one, map_smul, Pi.smul_apply]
  by_cases hp : ∃ p : (T.Simplex n × FundamentalGroup X x₀) × Equiv.Perm (Fin (n + 1)),
      w = T.liftTuple γ p.1.1 p.1.2 ∘ p.2
  · obtain ⟨⟨⟨q, g'⟩, σ⟩, rfl⟩ := hp
    rw [orientTuples_liftTuple_comp, Pi.smul_apply]
    obtain ⟨i, hi⟩ := hne _ hw
    have hqg : q ≠ s ∨ g' ≠ g := by
      by_contra! hcon
      exact hi (σ.symm i) (by simp [hcon.1, hcon.2])
    rcases hqg with hq | hg
    · simp [Pi.single_eq_of_ne (Ne.symm hq)]
    · by_cases hq : q = s
      · subst hq
        simp [Finsupp.single_eq_of_ne (Ne.symm hg)]
      · simp [Pi.single_eq_of_ne (Ne.symm hq)]
  · simp only [orientTuples, linearCombination_single, orientTuple, dif_neg hp, smul_zero,
      Pi.zero_apply, MonoidAlgebra.coeff_zero, Finsupp.coe_zero]

/-- The boundary is injective on the multiples of one lifted simplex. -/
theorem eq_of_mulVec_single_eq {n : ℕ} [DecidableEq (T.Simplex (n + 1))] (s : T.Simplex (n + 1))
    {a b : MonoidAlgebra ℤ (FundamentalGroup X x₀)}
    (h : (T.universalBoundary γ n).mulVec (Pi.single s a) =
      (T.universalBoundary γ n).mulVec (Pi.single s b)) : a = b := by
  classical
  have hcol : ∀ b, (T.universalBoundary γ n).mulVec (Pi.single s b) (s.face 0) =
      MonoidAlgebra.single (T.edgeLoop γ (s.vertex 0) ((s.face 0).vertex 0)) (1 : ℤ) * b := by
    intro b
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single s
      (fun q _ hq => by rw [Pi.single_eq_of_ne hq, mul_zero])
      (fun h => absurd (Finset.mem_univ s) h), Pi.single_eq_same]
    congr 1
    rw [universalBoundary, Matrix.of_apply, Finset.sum_eq_single 0
      (fun i _ hi => if_neg fun h => hi (s.vertex.injective
        ((Finset.erase_inj _ (s.vertex_mem i)).1 (congrArg Subtype.val h))))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, Fin.val_zero, pow_zero]
  have h0 := congrFun h (s.face 0)
  rw [hcol, hcol] at h0
  have h1 := congrArg (MonoidAlgebra.single
    (T.edgeLoop γ (s.vertex 0) ((s.face 0).vertex 0))⁻¹ (1 : ℤ) * ·) h0
  rw [← mul_assoc, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
    ← MonoidAlgebra.one_def, one_mul, ← mul_assoc, MonoidAlgebra.single_mul_single,
    inv_mul_cancel, one_mul, ← MonoidAlgebra.one_def, one_mul] at h1
  exact h1

/-- Chains of lifted simplices are integral combinations of lifted simplices. -/
theorem eq_sum_smul_single {n : ℕ} [DecidableEq (T.Simplex n)]
    (x : T.Simplex n → MonoidAlgebra ℤ (FundamentalGroup X x₀)) :
    x = ∑ s, ∑ g ∈ (x s).coeff.support, (x s).coeff g •
      (Pi.single s (MonoidAlgebra.single g (1 : ℤ)) :
        T.Simplex n → MonoidAlgebra ℤ (FundamentalGroup X x₀)) := by
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single q (fun s _ hs => Finset.sum_eq_zero fun g _ => by
      rw [Pi.single_eq_of_ne (Ne.symm hs), smul_zero])
    (fun h => absurd (Finset.mem_univ q) h)]
  simp only [Pi.single_eq_same, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  exact (MonoidAlgebra.sum_coeff_single (x q)).symm

/-- The columns of the first boundary have augmentation zero. -/
theorem augmentation_universalBoundary (q : T.Simplex 1) :
    ∑ p, augmentation x₀ (T.universalBoundary γ 0 p q) = 0 := by
  classical
  simp only [universalBoundary, Matrix.of_apply, map_sum, apply_ite (augmentation x₀),
    augmentation_single, map_zero]
  rw [Finset.sum_comm]
  simp [Fin.sum_univ_two]

/-- The orientation of a chain of vertices keeps the augmentation. -/
theorem sum_augmentation_orientTuples (c : Chain (Fin T.numVertices × FundamentalGroup X x₀) 1) :
    ∑ p, augmentation x₀ (T.orientTuples γ 0 c p) = bdry _ 0 c Fin.elim0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [Finset.sum_add_distrib, ha, hb]
  | single w a =>
    obtain ⟨s, g, σ, rfl⟩ := IsCompatible.exists_eq_liftTuple (T := T) (γ := γ) (w := w)
      ⟨⟨{(w 0).1}, T.singleton_mem _, fun i => by
        rw [show i = 0 from Fin.fin_one_eq_zero i]; exact Finset.mem_singleton_self _⟩,
        fun i j => by
          rw [show i = j from (Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm,
            T.edgeLoop_self γ, one_mul]⟩
      (fun i j _ => (Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm)
    rw [show σ = 1 from Equiv.ext fun i => Fin.fin_one_eq_zero (σ i) |>.trans
      (Fin.fin_one_eq_zero i).symm, Equiv.Perm.coe_one, Function.comp_id, ← smul_single_one,
      map_smul, map_smul, orientTuples_liftTuple, bdry_single]
    simp [Pi.single_apply, apply_ite (augmentation x₀), Subsingleton.elim _ (Fin.elim0 : Fin 0 → _)]

/-- The boundary over the group ring squares to zero. -/
theorem universalBoundary_mul (n : ℕ) :
    T.universalBoundary γ n * T.universalBoundary γ (n + 1) = 0 := by
  classical
  refine Matrix.ext fun p s => ?_
  have h : (T.universalBoundary γ n).mulVec ((T.universalBoundary γ (n + 1)).mulVec
      (Pi.single s (MonoidAlgebra.single 1 (1 : ℤ)))) = 0 := by
    have hb := T.orientTuples_bdry_single γ _ (isCompatible_liftTuple (γ := γ) s 1)
    rw [T.orientTuples_liftTuple γ s 1] at hb
    rw [← hb, ← T.orientTuples_bdry γ _ fun w hw => ?_, bdry_bdry, map_zero]
    rw [bdry_single] at hw
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hw)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hi))]
    exact (isCompatible_liftTuple s 1).comp _
  rw [Matrix.mulVec_mulVec] at h
  have h' := congrFun h p
  rw [← MonoidAlgebra.one_def, Matrix.mulVec_single_one] at h'
  exact h'

end TriangulationB
