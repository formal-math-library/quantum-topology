/-
The curves of the cone of a pants pattern are smooth multicurves of the closed surface.
-/
import Canon.Lemmas.Skein.ClosedDomain.ConeCommute
import Canon.Lemmas.Skein.ClosedDomain.ConeMinimal
import Canon.Lemmas.Skein.ClosedDomain.ConeSub
import Canon.Lemmas.Skein.ClosedDomain.ConeTaut
import Canon.Lemmas.Skein.MulticurveBasis

/-!
# The cone of a pants pattern consists of multicurves

Let `T` be a triangulation of an oriented surface `S` by a pants pattern `Q` and `lam` its
restriction to the complement `U` of the vertices, a smooth ideal triangulation.  A subset of
`U` in normal position whose edge numbers lie in the cone of `Q`
(`Surface.PantsPattern.coneVectors`) is a smooth multicurve of `S`: none of its curves bounds a
disc of `S`.

On the triangular cone this is
`Surface.IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_of_triangularCone`.  The
general case follows in the skein algebra of `S` over the integers at `A = 1`.  A curve of the
subset which bounded a disc would be in normal position by itself, with nonzero edge numbers
`k'` in the cone, and its class would be a multiple of the unit.  Its product with the class of
a curve with the edge numbers `N • ω`, for the multiplier `ω` of the pattern and `N` large, is
then a multiple of that class; but the product is also an invertible multiple of the class of a
curve with the edge numbers `N • ω + k'`, up to classes of multicurves with smaller edge
numbers.  Both `N • ω` and `N • ω + k'` lie in the triangular cone, where the edge numbers have
the least degree in their isotopy class, so the class with the edge numbers `N • ω + k'` is a
basis element different from all the others in this relation.

## Main statements

* `Surface.IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_of_coneVectors`: a
  subset in normal position with edge numbers in the cone is a smooth multicurve of the closed
  surface.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Sum Skein

namespace Surface

namespace IdealTriangulation

variable {P Γ : Type*} [Finite P] [Finite Γ] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
  [BoundarylessManifold (𝓡∂ 2) S] {U : Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)} {Q : PantsPattern P Γ}
  {V : Set S}

/-- **The curves of the cone are smooth multicurves of the closed surface.**  Let `T` be a
triangulation of the connected oriented surface `S` without boundary by a pants pattern `Q`,
such that every pants curve has a non-zero value under integers on the curves which add up to
zero around every pair of pants, and let `lam` be its restriction to the complement `U` of the
vertices, a smooth ideal triangulation.  A subset of `U` in normal position whose edge numbers
lie in the cone of `Q` is a smooth multicurve of `S`: none of its curves bounds a disc of
`S`. -/
theorem IsNormalCurve.isSmoothMulticurve_image_val_of_coneVectors [ConnectedSpace S]
    {o : Manifold.Orientation (𝓡∂ 2) S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side)
    (hω : ∀ i, ∃ v : Γ → ℤ, v i ≠ 0 ∧
      ∀ p, v (Q.curve p 0) + v (Q.curve p 1) + v (Q.curve p 2) = 0)
    {C : Set U} {k : Γ ⊕ P × Fin 3 × Bool → ℤ} (hC : lam.IsNormalCurve C k)
    (hk : k ∈ Q.coneVectors) : IsSmoothMulticurve (Subtype.val '' C : Set S) := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype Γ
  have hside : lam.side = Q.side := hST.side_eq.trans hQ
  have hC₀ := hC
  obtain ⟨n, γ, hγ, rfl, -⟩ := hC
  have hγS : IsCurveSystem fun i t => (γ i t : S) := hγ.toIsCurveSystem.coe_opens
  rw [image_val_iUnion_range]
  refine ⟨n, fun j => range fun t => (γ j t : S),
    fun j => ⟨hγS.isSmoothSimpleClosedCurve j, fun hb => ?_⟩, hγS.pairwise_disjoint_range, rfl⟩
  -- the curve `γ j` alone is in normal position, with nonzero edge numbers in the cone
  have hsys : lam.IsNormalSystem fun _ : Fin 1 => γ j :=
    hγ.comp_injective (ι := fun _ : Fin 1 => j) fun a b _ => Subsingleton.elim a b
  have hC' : lam.IsNormalCurve (⋃ _ : Fin 1, range (γ j))
      fun e => (((⋃ _ : Fin 1, range (γ j)) ∩ lam.edgeSet e).ncard : ℤ) :=
    ⟨1, fun _ => γ j, hsys, rfl, fun e => rfl⟩
  have hsub : (⋃ _ : Fin 1, range (γ j)) ⊆ ⋃ i, range (γ i) :=
    iUnion_subset fun _ => subset_iUnion (fun i => range (γ i)) j
  generalize hk'def : (fun e => (((⋃ _ : Fin 1, range (γ j)) ∩ lam.edgeSet e).ncard : ℤ)) = k'
    at hC'
  have hk'cone : k' ∈ Q.coneVectors :=
    hC₀.mem_coneVectors_of_subset hST.isSmooth hside hk hC' hsub
  have hk'0 : 0 ≤ k' := by
    rw [← hk'def]
    exact fun e => Int.natCast_nonneg _
  have hk'ne : k' ≠ 0 := by
    obtain ⟨t, e, hte⟩ := hγ.exists_mem_edgeSet j
    intro h0
    have h1 := congrFun h0 e
    rw [← hk'def] at h1
    have hfin : ((⋃ _ : Fin 1, range (γ j)) ∩ lam.edgeSet e).Finite :=
      (finite_iUnion_range_inter_iUnion_edgeSet hsys.toIsCurveSystem
        hsys.isEdgeTransverse).subset
        (inter_subset_inter_right _ (subset_iUnion (fun e => lam.edgeSet e) e))
    have h1' : ((((⋃ _ : Fin 1, range (γ j)) ∩ lam.edgeSet e).ncard : ℕ) : ℤ) = 0 := h1
    have h2 : ((⋃ _ : Fin 1, range (γ j)) ∩ lam.edgeSet e).ncard = 0 := by exact_mod_cast h1'
    rw [ncard_eq_zero hfin] at h2
    exact (h2 ▸ (⟨mem_iUnion.2 ⟨0, mem_range_self t⟩, hte⟩ :
      γ j t ∈ (⋃ _ : Fin 1, range (γ j)) ∩ lam.edgeSet e) : γ j t ∈ (∅ : Set U))
  -- its class in the skein algebra of `S` is a multiple of the unit
  have hcl : curveClass o ℤ ((1 : ℤˣ)⁻¹ ^ 2) (Subtype.val '' ⋃ _ : Fin 1, range (γ j) : Set S) =
      -((((((1 : ℤˣ)⁻¹ ^ 2 : ℤˣ) : ℤ) * (((1 : ℤˣ)⁻¹ ^ 2 : ℤˣ) : ℤ) +
          ((((1 : ℤˣ)⁻¹ ^ 2)⁻¹ : ℤˣ) : ℤ) * ((((1 : ℤˣ)⁻¹ ^ 2)⁻¹ : ℤˣ) : ℤ)) •
        (1 : SkeinModule (thickenedOrientation o) ℤ ((1 : ℤˣ)⁻¹ ^ 2)))) := by
    rw [image_val_iUnion_range, iUnion_const]
    exact curveClass_of_boundsSmoothDisk o ℤ _ hb
  -- the multiplier carries the curve into the triangular cone
  obtain ⟨N₀, hN₀⟩ := Q.exists_nsmul_omegaVector_add_mem hk'cone
  obtain ⟨N₁, hN₁⟩ := Q.exists_nsmul_omegaVector_add_mem
    (g := 0) ⟨0, fun f i => by simp, fun p i => rfl⟩
  have hM1 : max N₀ N₁ • Q.omegaVector + k' ∈ Q.triangularConeVectors :=
    hN₀ _ (le_max_left _ _)
  have hM0 : max N₀ N₁ • Q.omegaVector ∈ Q.triangularConeVectors := by
    have h := hN₁ _ (le_max_right N₀ N₁)
    rwa [add_zero] at h
  generalize max N₀ N₁ • Q.omegaVector = kN at hM1 hM0
  obtain ⟨xN, hxN, -⟩ := hM0.1
  obtain ⟨CN, hCN⟩ := IdealTriangulation.exists_isNormalCurve_of_cornerNumbers hST.isSmooth
    (k := kN) xN fun f i => by
      rw [hside]
      exact hxN f i
  -- the product of the two classes
  obtain ⟨C'', a, hC'', ha, hmem, -⟩ :=
    exists_curveClass_image_val_mul_sub_smul_mem_span_and_swap (R := ℤ) 1 o lam hST.isSmooth
      hCN hC'
  have hmcN : IsSmoothMulticurve (Subtype.val '' CN : Set S) :=
    hCN.isSmoothMulticurve_image_val_of_triangularCone hST hQ hM0
  have hmc'' : IsSmoothMulticurve (Subtype.val '' C'' : Set S) :=
    hC''.isSmoothMulticurve_image_val_of_triangularCone hST hQ hM1
  -- the least degree of an isotopy class
  have hmin : ∀ (D : Set U) (m : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve D m →
      SmoothIsotopic (Subtype.val '' C'' : Set S) (Subtype.val '' D) →
      PantsPattern.coneDegree (kN + k') ≤ PantsPattern.coneDegree m := by
    intro D m hD hiso
    obtain ⟨h1, h2⟩ := hC''.apply_inl_le_and_sum_le_of_triangularCone hST hQ hω hM1 hD hiso
    have hnn : ∀ c, 0 ≤ (kN + k') (inl c) := fun c => (hM1.2.1 c).le
    have hs : ∑ c, (kN + k') (inl c) ≤ ∑ c, m (inl c) := Finset.sum_le_sum fun c _ => h1 c
    have hs0 : 0 ≤ ∑ c, (kN + k') (inl c) := Finset.sum_nonneg fun c _ => hnn c
    rw [PantsPattern.coneDegree, PantsPattern.coneDegree, Prod.Lex.toLex_le_toLex]
    by_cases h5 : ∑ c, (kN + k') (inl c) = ∑ c, m (inl c)
    · right
      refine ⟨by rw [h5], ?_⟩
      have h6 : ∀ c, (kN + k') (inl c) = m (inl c) := by
        have := (Finset.sum_eq_sum_iff_of_le fun c _ => h1 c).1 h5
        exact fun c => this c (Finset.mem_univ c)
      have h7 := h2 h6
      change (∑ e, (kN + k') e).toNat ≤ (∑ e, m e).toNat
      omega
    · left
      change (∑ c, (kN + k') (inl c)).toNat < (∑ c, m (inl c)).toNat
      omega
  have hnonneg : ∀ (D : Set U) (m : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve D m →
      0 ≤ m := by
    rintro D m ⟨n', γ', -, -, hm⟩ e
    rw [hm e]
    exact Int.natCast_nonneg _
  -- the coordinates in the basis of the isotopy classes of multicurves
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o ℤ ((1 : ℤˣ)⁻¹ ^ 2)
  have hbmk : ∀ (D : Set S) (hD : IsSmoothMulticurve D),
      b (SmoothMulticurveClass.mk D hD) = curveClass o ℤ ((1 : ℤˣ)⁻¹ ^ 2) D := fun D hD =>
    hb _ _ ⟨hD, rfl⟩
  have hlow : ∀ x ∈ Submodule.span ℤ {z | ∃ (D : Set U) (m : Γ ⊕ P × Fin 3 × Bool → ℤ),
      lam.IsNormalCurve D m ∧ m < kN + k' ∧ IsSmoothMulticurve (Subtype.val '' D : Set S) ∧
      z = curveClass o ℤ ((1 : ℤˣ)⁻¹ ^ 2) (Subtype.val '' D)},
      b.repr x (SmoothMulticurveClass.mk _ hmc'') = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨D, m, hD, hm, hmcD, rfl⟩ := hz
      rw [← hbmk _ hmcD, b.repr_self, Finsupp.single_apply, if_neg]
      intro heq
      have hiso : SmoothIsotopic (Subtype.val '' D : Set S) (Subtype.val '' C'') :=
        (SmoothMulticurveClass.mk_eq_mk_iff hmcD hmc'').1 heq
      exact absurd (hmin D m hD hiso.symm)
        (not_le.2 (PantsPattern.coneDegree_lt (hnonneg D m hD) hm))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, Finsupp.smul_apply, hx, smul_zero]
  have hne : SmoothMulticurveClass.mk _ hmcN ≠ SmoothMulticurveClass.mk _ hmc'' := by
    intro heq
    have hiso : SmoothIsotopic (Subtype.val '' CN : Set S) (Subtype.val '' C'') :=
      (SmoothMulticurveClass.mk_eq_mk_iff hmcN hmc'').1 heq
    exact absurd (hmin CN kN hCN hiso.symm)
      (not_le.2 (PantsPattern.coneDegree_lt (hnonneg CN kN hCN)
        (lt_add_of_pos_right kN (lt_of_le_of_ne hk'0 (Ne.symm hk'ne)))))
  have h1 := hlow _ hmem
  rw [hcl, mul_neg, mul_smul_comm, mul_one, ← hbmk _ hmcN, ← hbmk _ hmc'', map_sub, map_neg,
    map_smul, map_smul, b.repr_self, b.repr_self, Finsupp.sub_apply, Finsupp.neg_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply,
    if_neg hne, if_pos rfl, smul_zero, neg_zero, zero_sub, neg_eq_zero, smul_eq_mul,
    mul_one] at h1
  exact ha.ne_zero h1

end IdealTriangulation

end Surface
