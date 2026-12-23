import Canon.Lemmas.FareySet.Polygon
import Canon.Lemmas.QuantumTeichmuller.InnerLaurent
import Canon.Lemmas.QuantumTeichmuller.Polygon
import Canon.Lemmas.QuantumTeichmuller.QuantumTeichmullerSpace
import Canon.Lemmas.QuantumTeichmuller.Shadow.CentralScalar
import Canon.QuantumTeichmuller.PolynomialCore

/-!
# Functions on the quantum moduli space of the pentagon

A triangulation whose two inner edges form a seed of type `A₂` has five functions that every flip
permutes, the solutions of the recursion `z (n + 1) z (n - 1) = 1 + κ z n` of period five.  All of
them are Laurent polynomials in the coordinates of every triangulation.
-/

open FareySet FareySet.IdealTriangulation Skein Skein.QuantumTorus

noncomputable section

namespace Published5

section Algebra

variable {R K : Type*} [CommRing R] [DivisionRing K] [Algebra R K]

/-- The five functions of a seed of type `A₂` with the coordinates `x⁻¹` and `y`. -/
def pentagonFunctions (κ : R) (x y : K) : Set K :=
  {x, y, (1 + κ • y) * x⁻¹, (1 + κ • ((1 + κ • y) * x⁻¹)) * y⁻¹, y⁻¹ * (1 + κ • x)}

variable {κ : Rˣ} {x y : K}

theorem pentagonFunctions_relations (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y * x = (κ : R) • (κ : R) • (x * y)) :
    1 + (κ : R) • ((1 + (κ : R) • ((1 + (κ : R) • y) * x⁻¹)) * y⁻¹) =
      y⁻¹ * (1 + (κ : R) • x) * ((1 + (κ : R) • y) * x⁻¹) ∧
    1 + (κ : R) • (y⁻¹ * (1 + (κ : R) • x)) =
      x * ((1 + (κ : R) • ((1 + (κ : R) • y) * x⁻¹)) * y⁻¹) := by
  have h2 : x⁻¹ * y = (κ : R) • (κ : R) • (y * x⁻¹) := by
    rw [inv_mul_eq_iff_eq_mul₀ hx, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← smul_mul_assoc,
      ← smul_mul_assoc, eq_mul_inv_iff_mul_eq₀ hx, h]
  have h1 : y⁻¹ * x⁻¹ = (κ : R) • (κ : R) • (x⁻¹ * y⁻¹) := by
    rw [inv_mul_eq_iff_eq_mul₀ hy, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← smul_mul_assoc,
      ← smul_mul_assoc, eq_mul_inv_iff_mul_eq₀ hy, h2]
  have h3 : x * y⁻¹ = (κ : R) • (κ : R) • (y⁻¹ * x) := by
    rw [eq_comm, ← mul_smul_comm, ← mul_smul_comm, inv_mul_eq_iff_eq_mul₀ hy, ← mul_assoc,
      eq_mul_inv_iff_mul_eq₀ hy, smul_mul_assoc, smul_mul_assoc, h]
  have h4 : (κ : R) • (κ : R) • (y * x⁻¹ * y⁻¹) = x⁻¹ := by
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← h2, mul_inv_cancel_right₀ hy]
  have h5 : (κ : R) • (κ : R) • (y⁻¹ * x * (y * x⁻¹)) = 1 := by
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← h3, mul_assoc, inv_mul_cancel_left₀ hy,
      mul_inv_cancel₀ hx]
  constructor
  · simp only [add_mul, mul_add, smul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    rw [← h1, h4, h5, mul_inv_cancel_right₀ hx, inv_mul_cancel_left₀ hy]
    abel
  · simp only [add_mul, mul_add, smul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    rw [← h3, mul_inv_cancel_left₀ hx, ← mul_smul_comm, ← mul_smul_comm, h4, mul_inv_cancel₀ hx]
    abel

/-- The functions of the seed after a flip of the second diagonal. -/
theorem pentagonFunctions_subset (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y * x = (κ : R) • (κ : R) • (x * y)) (h' : (1 + (κ : R) • y) * x⁻¹ ≠ 0) :
    pentagonFunctions (κ : R) y ((1 + (κ : R) • y) * x⁻¹) ⊆ pentagonFunctions (κ : R) x y := by
  obtain ⟨h1, -⟩ := pentagonFunctions_relations hx hy h
  rintro _ (rfl | rfl | rfl | rfl | rfl)
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · refine .inr (.inr (.inr (.inr ?_)))
    rw [h1, mul_inv_cancel_right₀ h']
    rfl
  · refine .inl ?_
    rw [inv_mul_eq_iff_eq_mul₀ h', inv_mul_cancel_right₀ hx]

/-- The functions of the seed after a flip of the first diagonal. -/
theorem pentagonFunctions_subset' (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y * x = (κ : R) • (κ : R) • (x * y)) (h' : y⁻¹ * (1 + (κ : R) • x) ≠ 0) :
    pentagonFunctions (κ : R) (y⁻¹ * (1 + (κ : R) • x)) x ⊆ pentagonFunctions (κ : R) x y := by
  obtain ⟨-, h2⟩ := pentagonFunctions_relations hx hy h
  have h3 : (1 + (κ : R) • x) * (y⁻¹ * (1 + (κ : R) • x))⁻¹ = y := by
    rw [mul_inv_eq_iff_eq_mul₀ h', mul_inv_cancel_left₀ hy]
  rintro _ (rfl | rfl | rfl | rfl | rfl)
  · exact .inr (.inr (.inr (.inr rfl)))
  · exact .inl rfl
  · exact .inr (.inl h3)
  · rw [h3]
    exact .inr (.inr (.inl rfl))
  · refine .inr (.inr (.inr (.inl ?_)))
    rw [h2, inv_mul_cancel_left₀ hx]

/-- Homomorphisms carry the functions of a seed to those of the images. -/
theorem map_pentagonFunctions {K' : Type*} [DivisionRing K'] [Algebra R K'] (f : K →ₐ[R] K') {a : K}
    (ha : a ∈ pentagonFunctions (κ : R) x y) :
    f a ∈ pentagonFunctions (κ : R) (f x) (f y) := by
  obtain rfl | rfl | rfl | rfl | rfl := ha <;> simp [pentagonFunctions]

end Algebra

/-- Different scalars have different multiples of a fraction. -/
theorem eq_of_smul_eq {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ]
    [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ} {r s : R} {z : FractionField R q ω} (hz : z ≠ 0)
    (h : r • z = s • z) : r = s := by
  have h1 : toFractionField q ω (r • 1) = toFractionField q ω (s • 1) := by
    rw [map_smul, map_smul, map_one]
    exact mul_right_cancel₀ hz (by rw [smul_mul_assoc, smul_mul_assoc, one_mul, h])
  have h2 := toFractionField_injective h1
  rw [← e_zero, ← basis_apply] at h2
  simpa using congrArg (fun x => (basis q ω).repr x 0) h2

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [IsDomain R]
  {κ : Rˣ} [DecidableEq ι]

/-- The triangulation `T` has exactly two inner edges, which form a seed of type `A₂`, and `x` is
one of the five functions. -/
def IsPentagonFunction (T : IdealTriangulation G p cusp ι)
    (x : quantumTeichmullerSpace G p cusp ι κ) : Prop :=
  ∃ (i j : ι) (hi : T.IsInnerEdge i) (hj : T.IsInnerEdge j), (∀ k, T.IsInnerEdge k → k = i ∨ k = j) ∧
    T.adjacency i j = 1 ∧ x.1 T ∈
      pentagonFunctions (κ : R) (T.innerFractionGen κ i hi)⁻¹ (T.innerFractionGen κ j hj)

/-- It is a Laurent polynomial in the coordinates of `T`. -/
theorem IsPentagonFunction.mem_polynomialCore {T : IdealTriangulation G p cusp ι}
    {x : quantumTeichmullerSpace G p cusp ι κ} (hx : IsPentagonFunction T x) :
    x ∈ polynomialCore G p cusp ι κ T := by
  obtain ⟨i, j, hi, hj, -, -, hx⟩ := hx
  change x.1 T ∈ (toFractionField κ T.edgeFormInner).range
  have h1 := innerFractionGen_mem_range (R := R) κ T i hi
  have h2 := inv_innerFractionGen_mem_range (R := R) κ T i hi
  have h3 := innerFractionGen_mem_range (R := R) κ T j hj
  have h4 := inv_innerFractionGen_mem_range (R := R) κ T j hj
  let P := (toFractionField κ T.edgeFormInner).range
  obtain hx | hx | hx | hx | hx := hx
  all_goals rw [hx]
  · exact h2
  · exact h3
  · rw [inv_inv]
    exact P.mul_mem (P.add_mem P.one_mem (P.smul_mem h3 _)) h1
  · rw [inv_inv]
    exact P.mul_mem (P.add_mem P.one_mem (P.smul_mem
      (P.mul_mem (P.add_mem P.one_mem (P.smul_mem h3 _)) h1) _)) h4
  · exact P.mul_mem h4 (P.add_mem P.one_mem (P.smul_mem h2 _))

/-- It is also one of the five functions of the triangulation after a flip. -/
theorem IsPentagonFunction.flip [IsFareyAction G C] {T T' : IdealTriangulation G p cusp ι} {k : ι} (hf : T.IsFlip T' k)
    {x : quantumTeichmullerSpace G p cusp ι κ} (hx : IsPentagonFunction T x) :
    IsPentagonFunction T' x := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  obtain ⟨i, j, hi, hj, hij, h1, hx⟩ := hx
  have hi' := (hf.isInnerEdge_iff i).1 hi
  have hj' := (hf.isInnerEdge_iff j).1 hj
  have hne : i ≠ j := by
    rintro rfl
    simp [adjacency] at h1
  have hadj : T'.adjacency j i = 1 := by
    obtain rfl | rfl := hij k hf.isInnerEdge
    · rw [hf.adjacency_right, T.adjacency_antisymm, h1, neg_neg]
    · rw [T'.adjacency_antisymm, hf.adjacency_right, h1, neg_neg]
  refine ⟨j, i, hj', hi', fun k hk => (hij k ((hf.isInnerEdge_iff k).2 hk)).symm, hadj, ?_⟩
  have h2 : Θ T' T (x.1 T) ∈ pentagonFunctions (κ : R)
      (Θ T' T (T.innerFractionGen κ i hi))⁻¹ (Θ T' T (T.innerFractionGen κ j hj)) := by
    have := map_pentagonFunctions (κ := κ)
      (Θ T' T : T.InnerFractionAlgebra R κ →ₐ[R] T'.InnerFractionAlgebra R κ) hx
    rwa [map_inv₀] at this
  rw [← quantumTeichmullerSpace.apply_eq hΘ x T' T] at h2
  have hi0 := innerFractionGen_ne_zero (R := R) κ T' i hi'
  have hj0 := innerFractionGen_ne_zero (R := R) κ T' j hj'
  have h3 : T'.innerFractionGen κ i hi' * (T'.innerFractionGen κ j hj')⁻¹ =
      (κ : R) • (κ : R) • ((T'.innerFractionGen κ j hj')⁻¹ * T'.innerFractionGen κ i hi') := by
    have h := innerFractionGen_mul_comm (R := R) κ T' j i hj' hi'
    rw [mul_inv_eq_iff_eq_mul₀ hj0, smul_mul_assoc, smul_mul_assoc, mul_assoc, ← mul_smul_comm,
      ← mul_smul_comm, eq_inv_mul_iff_mul_eq₀ hj0, h, hadj, smul_smul]
    congr 1
    simp [pow_two, zpow_ofNat]
  have hz {l} (hl : T.IsInnerEdge l) : Θ T' T (T.innerFractionGen κ l hl) ≠ 0 :=
    (map_ne_zero_iff _ (Θ T' T).injective).2 (innerFractionGen_ne_zero κ T l hl)
  have hzi := hz hi
  have hzj := hz hj
  obtain rfl | rfl := hij k hf.isInnerEdge
  · have key := ((hΘ.2.2.2 T' T k hi' hi hf.symm).2 j hj' hj hne.symm).1
      (hadj.symm ▸ zero_lt_one)
    simp only [hadj, Int.toNat_one, List.range_one, List.map_singleton, List.prod_singleton,
      mul_zero, zero_add, pow_one] at key
    rw [key, ← inv_inv (T'.innerFractionGen κ j hj')] at h2 hzj
    rw [(hΘ.2.2.2 T' T k hi' hi hf.symm).1, inv_inv] at h2
    exact pentagonFunctions_subset (inv_ne_zero hj0) hi0 h3 hzj h2
  · have hadj' : T'.adjacency i k = -1 := by rw [T'.adjacency_antisymm, hadj]
    have key := ((hΘ.2.2.2 T' T k hj' hj hf.symm).2 i hi' hi hne).2.1 (hadj'.symm ▸ by decide)
    simp only [hadj', neg_neg, Int.toNat_one, List.range_one, List.map_singleton,
      List.prod_singleton, mul_zero, zero_add, pow_one] at key
    rw [key] at h2 hzi
    rw [(hΘ.2.2.2 T' T k hj' hj hf.symm).1] at h2
    have hzi' := inv_ne_zero hzi
    rw [mul_inv_rev, inv_inv] at h2 hzi'
    exact pentagonFunctions_subset' (inv_ne_zero hj0) hi0 h3 hzi' h2

/-- Laurent polynomials in the coordinates of a triangulation do not depend on its indices. -/
theorem mem_polynomialCore_of_reindex {T : IdealTriangulation G p cusp ι} (α : Equiv.Perm ι)
    {x : quantumTeichmullerSpace G p cusp ι κ}
    (hx : x ∈ polynomialCore G p cusp ι κ (T.reindex α)) : x ∈ polynomialCore G p cusp ι κ T := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  let g : T.InnerChekhovFock R κ →ₐ[R] T.InnerFractionAlgebra R κ :=
    toFractionField κ T.edgeFormInner
  let f : (T.reindex α).InnerChekhovFock R κ →ₐ[R] T.InnerFractionAlgebra R κ :=
    (Θ T (T.reindex α) : (T.reindex α).InnerFractionAlgebra R κ →ₐ[R] _).comp
      (toFractionField κ (T.reindex α).edgeFormInner)
  have hf : ∀ a, f a ∈ g.range := fun a => by
    refine Submodule.span_induction (p := fun a _ => f a ∈ g.range) ?_ ?_ ?_ ?_
      (span_e.ge (Submodule.mem_top (x := a)))
    · rintro _ ⟨k, rfl⟩
      refine ⟨e κ T.edgeFormInner fun j => (T.reindex α).innerExtend k (α.symm j.1),
        (hΘ.map_monomial_of_reindex T α fun h => ?_).symm⟩
      by_cases hh : T.IsInnerEdge (α h)
      · rw [innerExtend_apply _ _ _ hh, Equiv.symm_apply_apply]
      · rw [innerExtend_apply_of_not _ _ hh, innerExtend_apply_of_not _ _
          fun h' => hh ((isInnerEdge_reindex_iff T α h).1 h')]
    · rw [map_zero]; exact zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]; exact add_mem ha hb
    · intro r a _ ha
      rw [map_smul]; exact g.range.smul_mem ha r
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hf a
  exact ⟨b, hb.trans ((congrArg (Θ T (T.reindex α)) ha).trans
    (quantumTeichmullerSpace.apply_eq hΘ x T (T.reindex α)).symm)⟩

/-- The five functions are Laurent polynomials in the coordinates of every triangulation. -/
theorem IsPentagonFunction.mem_polynomialCore' {T : IdealTriangulation G p cusp ι}
    {x : quantumTeichmullerSpace G p cusp ι κ} (hx : IsPentagonFunction T x)
    (U : IdealTriangulation G p cusp ι) : x ∈ polynomialCore G p cusp ι κ U := by
  have := T.isFareyAction
  obtain ⟨α, hα⟩ := exists_reflTransGen_isFlip T U
  refine mem_polynomialCore_of_reindex α (IsPentagonFunction.mem_polynomialCore ?_)
  generalize U.reindex α = V at hα
  induction hα with
  | refl => exact hx
  | tail _ h ih => exact ih.flip h.choose_spec

section Pentagon

open FareySet.Polygon

variable (κ) in
/-- On the pentagon the inverse of the coordinate of the diagonal `02` and the coordinate of the
diagonal `03` are Laurent polynomials in the coordinates of every triangulation. -/
theorem exists_pentagon (h5 : (pentagon 0 true).IsInnerEdge 5)
    (h6 : (pentagon 0 true).IsInnerEdge 6) :
    ∃ x y : quantumTeichmullerSpace (⊥ : Subgroup (Equiv.Perm (Fin 5)))
        (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7))
        (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (Fin 7) κ,
      x.1 (pentagon 0 true) = ((pentagon 0 true).innerFractionGen κ 5 h5)⁻¹ ∧
      y.1 (pentagon 0 true) = (pentagon 0 true).innerFractionGen κ 6 h6 ∧
      ∀ U, x ∈ polynomialCore _ _ _ (Fin 7) κ U ∧ y ∈ polynomialCore _ _ _ (Fin 7) κ U := by
  obtain ⟨x, hx, -⟩ := quantumTeichmullerSpace.existsUnique_apply_eq κ (pentagon 0 true)
    ((pentagon 0 true).innerFractionGen κ 5 h5)⁻¹
  obtain ⟨y, hy, -⟩ := quantumTeichmullerSpace.existsUnique_apply_eq κ (pentagon 0 true)
    ((pentagon 0 true).innerFractionGen κ 6 h6)
  have h56 : (pentagon 0 true).adjacency 5 6 = 1 := pentagon_adjacency 5 6
  have key {z : quantumTeichmullerSpace _ _ _ (Fin 7) κ} (hz : z.1 (pentagon 0 true) ∈
      pentagonFunctions (κ : R) ((pentagon 0 true).innerFractionGen κ 5 h5)⁻¹
        ((pentagon 0 true).innerFractionGen κ 6 h6)) : IsPentagonFunction (pentagon 0 true) z :=
    ⟨5, 6, h5, h6, fun k => (pentagon_forall_exists_sbtw_iff k).1, h56, hz⟩
  exact ⟨x, y, hx, hy, fun U => ⟨(key (.inl hx)).mem_polynomialCore' U,
    (key (.inr (.inl hy))).mem_polynomialCore' U⟩⟩

/-- These two functions commute up to the square of the parameter, and up to no other scalar. -/
theorem pentagon_smul_mul_eq_iff {h5 : (pentagon 0 true).IsInnerEdge 5}
    {h6 : (pentagon 0 true).IsInnerEdge 6} {x y : quantumTeichmullerSpace
      (⊥ : Subgroup (Equiv.Perm (Fin 5)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (Fin 7) κ}
    (hx : x.1 (pentagon 0 true) = ((pentagon 0 true).innerFractionGen κ 5 h5)⁻¹)
    (hy : y.1 (pentagon 0 true) = (pentagon 0 true).innerFractionGen κ 6 h6) (r : R) :
    r • (x * y) = y * x ↔ r = (κ : R) ^ 2 := by
  have h5' := innerFractionGen_ne_zero (R := R) κ (pentagon 0 true) 5 h5
  have h6' := innerFractionGen_ne_zero (R := R) κ (pentagon 0 true) 6 h6
  have h56 : (pentagon 0 true).adjacency 5 6 = 1 := pentagon_adjacency 5 6
  have h1 : (κ : R) ^ 2 • (x.1 (pentagon 0 true) * y.1 (pentagon 0 true)) =
      y.1 (pentagon 0 true) * x.1 (pentagon 0 true) := by
    rw [hx, hy, eq_mul_inv_iff_mul_eq₀ h5', ← mul_smul_comm, mul_assoc, inv_mul_eq_iff_eq_mul₀ h5',
      innerFractionGen_mul_comm (R := R) κ (pentagon 0 true) 5 6 h5 h6, h56, smul_mul_assoc, mul_one,
      zpow_ofNat, Units.val_pow_eq_pow_val]
  have h0 : x.1 (pentagon 0 true) * y.1 (pentagon 0 true) ≠ 0 := by
    rw [hx, hy]
    exact mul_ne_zero (inv_ne_zero h5') h6'
  have h2 : r • (x * y) = y * x ↔ r • (x.1 (pentagon 0 true) * y.1 (pentagon 0 true)) =
      y.1 (pentagon 0 true) * x.1 (pentagon 0 true) :=
    ⟨fun h => congrFun (congrArg Subtype.val h) _,
      fun h => quantumTeichmullerSpace.ext_of_apply_eq (pentagon 0 true) h⟩
  exact h2.trans ⟨fun h => eq_of_smul_eq h0 (h.trans h1.symm), fun h => h ▸ h1⟩

end Pentagon

end Published5
