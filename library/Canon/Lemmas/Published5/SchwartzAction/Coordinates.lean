import Canon.Lemmas.FareySet.SurfaceFeed
import Canon.Lemmas.QuantumTorus.XMutation
import Canon.Lemmas.QuantumTeichmuller.ClusterSeed
import Canon.Lemmas.QuantumTeichmuller.MappingClassAction
import Canon.QuantumTeichmuller.MappingClassAction

/-!
# Chekhov–Fock coordinates and quantum mutations

The coordinate `Y i` of an edge of an ideal triangulation is the inverse of the cluster coordinate
`X i` of a seed whose exchange matrix is the adjacency matrix. In the coordinates `X i` the
coordinate change of Chekhov and Fock across a flip is the quantum mutation, as long as there are no
self-folded triangles. The coordinates `Y i` exist for the inner edges only, the coordinates `X i`
for all edges, so this is an embedding of algebras. Changes of indices and mapping classes permute
the coordinates.

## Main definitions

* `Published5.SchwartzAction.inverseHom`: a Laurent polynomial in the coordinates `Y i`, written in
  the coordinates `X i`.

## Main results

* `Published5.SchwartzAction.exists_isQuantumXMutation_inverseHom`: a flip.
* `Published5.SchwartzAction.repr_inverseHom_reindex`: a change of indices.
* `Published5.SchwartzAction.repr_inverseHom_map`: a mapping class.
-/

open FareySet FareySet.IdealTriangulation Skein Skein.QuantumTorus
open Skein.QuantumTorus.FractionField Cluster

noncomputable section

namespace Published5.SchwartzAction

section Mutation

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {ι : Type*} [Finite ι] [DecidableEq ι]
  {ω ω' : (ι → ℤ) →+ (ι → ℤ) →+ ℤ} {ε : Matrix ι ι ℤ}

/-- If the matrix of the form `ω'` is the mutation of the skew-symmetric matrix `ε` of the form `ω`
in the direction `k`, then there is a quantum mutation between the skew fields of fractions of the
two quantum tori. -/
theorem exists_isQuantumXMutation (hε : ∀ i j, ε i j = -ε j i)
    (hω : ∀ i j, ω (Pi.single i 1) (Pi.single j 1) = ε i j) {k : ι}
    (hω' : ∀ i j, ω' (Pi.single i 1) (Pi.single j 1) = matrixMutation id ε k i j) :
    ∃ μ : FractionField R q ω' ≃ₐ[R] FractionField R q ω,
      IsQuantumXMutation 1 q (fun _ => 1) ε k q
        (fun i => toFractionField q ω (e q ω (Pi.single i 1)))
        (fun i => toFractionField q ω' (e q ω' (Pi.single i 1))) μ := by
  set b := Pi.basisFun ℤ ι with hb
  have hε' : ∀ i j, ε i j * ((1 : ℕ) : ℤ) = -(ε j i * ((1 : ℕ) : ℤ)) := by simpa using hε
  have hbω : ∀ i j, ω (b i) (b j) * ((1 : ℕ) : ℤ) = ((1 : ℕ) • ε) i j := by simpa [hb] using hω
  have hr : ∀ m n : ℕ, m * 1 = n * 1 → q ^ m = q ^ n := by
    intro m n h
    rw [mul_one, mul_one] at h
    rw [h]
  let P : (ι → ℤ) ≃+ (ι → ℤ) := (b.equiv (mutatedBasis b ε k) (Equiv.refl ι)).toAddEquiv
  have hPb (i : ι) : P (b i) = mutatedBasis b ε k i := b.equiv_apply i _ _
  have hP₀ (i j : ι) : ω (P (b i)) (P (b j)) = ω' (b i) (b j) := by
    have h := form_mutatedBasis_nsmul (d := fun _ => 1) (fun _ => one_pos) hε' b hbω k i j
    rw [hPb, hPb, hb, Pi.basisFun_apply, Pi.basisFun_apply, hω', ← hb]
    simpa using h
  have hP₁ (x : ι → ℤ) (j : ι) : ω (P x) (P (b j)) = ω' x (b j) := DFunLike.congr_fun
    (b.ext (f₁ := ((ω.flip (P (b j))).comp P.toAddMonoidHom).toIntLinearMap)
      (f₂ := (ω'.flip (b j)).toIntLinearMap) fun i => hP₀ i j) x
  have hP (x y : ι → ℤ) : ω (P x) (P y) = ω' x y := DFunLike.congr_fun
    (b.ext (f₁ := ((ω (P x)).comp P.toAddMonoidHom).toIntLinearMap)
      (f₂ := (ω' x).toIntLinearMap) (hP₁ x)) y
  have hdir := isDirection_column (R := R) (k := k) (d := fun _ => 1) one_pos (fun _ => one_pos) hr
    hε' b hbω
  have hℓ : 0 < (b.coord k).toAddMonoidHom (b k) := by simp
  have h := isQuantumXMutation_of_isometry (d := fun _ => 1) (qk := q) one_pos (fun _ => one_pos) hr
    hε' b hbω P hP
    (μ := (monomialEquiv (R := R) (q := q) P hP).trans
      (QuantumTorus.mutationEquiv q (b k) _ hdir _ hℓ).symm) fun x => by
    rw [AlgEquiv.trans_apply, monomialEquiv_e]
    exact mutationEquiv_symm_e (b k) hdir _ hℓ (b.ne_zero k) (P x)
  have hs : ∀ i, P.symm (mutatedBasis b ε k i) = Pi.single i 1 := fun i => by
    rw [← hPb, P.symm_apply_apply, hb, Pi.basisFun_apply]
  simp only [hs] at h
  exact ⟨_, by simpa only [hb, Pi.basisFun_apply] using h⟩

end Mutation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- No three cusps span a self-folded triangle of a non-degenerate triangulation. -/
theorem not_isSelfFoldedTriangle {T : IdealTriangulation G p cusp ι} (hT : T.IsNondegenerate)
    (a b c : C) : ¬ T.IsSelfFoldedTriangle a b c := by
  rintro ⟨h, hab, hbc, hca, h1 | h1 | h1⟩
  · obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp hbc
    exact hT i ⟨(b, c, a), h.cyclic_left, hi, by rw [Sym2.eq_swap, h1, hi], hca⟩
  · obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp hca
    exact hT i ⟨(c, a, b), h.cyclic_right, hi, by rw [Sym2.eq_swap, h1, hi], hab⟩
  · obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp hab
    exact hT i ⟨(a, b, c), h, hi, by rw [Sym2.eq_swap, h1, hi], hbc⟩

variable [Fintype ι] {R : Type*} [CommRing R]

/-- The Laurent polynomial in the inverses `X i` of the coordinates `Y i` of the inner edges, as a
Laurent polynomial on all the edges: the monomial `Y ^ k` is `X ^ (-k)`. -/
def inverseHom (q : Rˣ) (T : IdealTriangulation G p cusp ι) :
    T.InnerChekhovFock R q →ₐ[R] T.ChekhovFock R q :=
  QuantumTorus.map (-T.innerExtend) fun a b => by
    rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, map_neg, map_neg, AddMonoidHom.neg_apply,
      neg_neg, edgeFormInner_apply]

/-- The map `inverseHom` on a monomial. -/
theorem inverseHom_e (q : Rˣ) (T : IdealTriangulation G p cusp ι)
    (a : {i // T.IsInnerEdge i} → ℤ) :
    inverseHom q T (e q _ a) = e q _ (-T.innerExtend a) :=
  map_e _ _ a

/-- A Laurent polynomial in the coordinates `Y i` is determined by its expression in the coordinates
`X i`. -/
theorem inverseHom_injective (q : Rˣ) (T : IdealTriangulation G p cusp ι) :
    Function.Injective (inverseHom q T) :=
  QuantumTorus.map_injective _ _ fun _ _ h => T.innerExtend_injective (neg_injective h)

variable [IsDomain R] {q : Rˣ}

/-- The extension of `inverseHom` to the skew fields of fractions. -/
def inverseFractionHom (q : Rˣ) (T : IdealTriangulation G p cusp ι) :
    T.InnerFractionAlgebra R q →ₐ[R] FractionField R q T.edgeForm :=
  FractionField.map (inverseHom q T) (inverseHom_injective q T)

/-- The map `inverseFractionHom` on a Laurent polynomial. -/
theorem inverseFractionHom_toFractionField (T : IdealTriangulation G p cusp ι)
    (a : T.InnerChekhovFock R q) :
    inverseFractionHom q T (toFractionField q _ a) = toFractionField q _ (inverseHom q T a) :=
  map_toFractionField _ _ a

variable [DecidableEq ι]

/-- The map `inverseFractionHom` sends `Y i` to the inverse of `X i`. -/
theorem inverseFractionHom_innerFractionGen (T : IdealTriangulation G p cusp ι) {i : ι}
    (hi : T.IsInnerEdge i) :
    inverseFractionHom q T (T.innerFractionGen q i hi) =
      (toFractionField (R := R) q T.edgeForm (e q _ (Pi.single i 1)))⁻¹ := by
  rw [innerFractionGen, InnerChekhovFock.gen, inverseFractionHom_toFractionField, inverseHom_e,
    innerExtend_single,
    (isTwisted_toFractionField_e (R := R) q T.edgeForm).map_neg T.edgeForm_self]

/-- **A flip is a quantum mutation.** Let `T'` be a flip of `T` at the edge `k`, both without
self-folded triangles, and let the Chekhov–Fock coordinate change send the Laurent polynomial `a'`
to the Laurent polynomial `a`. In the inverse coordinates a quantum mutation in the direction `k`,
for the adjacency matrix of `T`, sends `a'` to `a`. -/
theorem exists_isQuantumXMutation_inverseHom {T T' : IdealTriangulation G p cusp ι}
    (hT : T.IsNondegenerate) (hT' : T'.IsNondegenerate) {k : ι} (hk : T.IsFlip T' k)
    {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R q ≃ₐ[R] T.InnerFractionAlgebra R q} (hΘ : IsCoordinateChange q Θ)
    {a : T.InnerChekhovFock R q} {a' : T'.InnerChekhovFock R q}
    (h : Θ T T' (toFractionField q _ a') = toFractionField q _ a) :
    ∃ μ : FractionField R q T'.edgeForm ≃ₐ[R] FractionField R q T.edgeForm,
      IsQuantumXMutation 1 q (fun _ => 1) (Matrix.of T.adjacency) k q
        (fun i => toFractionField q _ (e q _ (Pi.single i 1)))
        (fun i => toFractionField q _ (e q _ (Pi.single i 1))) μ ∧
      μ (toFractionField q _ (inverseHom q T' a')) = toFractionField q _ (inverseHom q T a) := by
  have := T.isFareyAction
  have hσ : T'.adjacency = matrixMutation id (Matrix.of T.adjacency) k := by
    have e₁ : T.signedAdjacency = Matrix.of T.adjacency := Matrix.ext fun i j =>
      hT.signedAdjacency_apply i j
    ext i j
    rw [← e₁, ← hk.signedAdjacency_eq, hT'.signedAdjacency_apply]
  obtain ⟨μ, hμ⟩ := exists_isQuantumXMutation (R := R) (q := q) (ω := T.edgeForm)
    (ω' := T'.edgeForm) (ε := Matrix.of T.adjacency) (k := k) (fun i j => T.adjacency_antisymm i j)
    (fun i j => T.edgeForm_single_single i j)
    fun i j => (T'.edgeForm_single_single i j).trans (by rw [hσ])
  refine ⟨μ, hμ, ?_⟩
  obtain ⟨-, -, -, -, -, -, hμk, hμi⟩ := hμ
  have hk₁ := hk.isInnerEdge
  have hk₂ := (hk.isInnerEdge_iff k).1 hk₁
  obtain ⟨hΘk, hΘi⟩ := hΘ.apply_of_forall_isSelfFoldedTriangle hk₁ hk₂ hk
    (fun a b c h => absurd h (not_isSelfFoldedTriangle hT a b c))
    fun a b c h => absurd h (not_isSelfFoldedTriangle hT' a b c)
  have hJ : (μ : _ →ₐ[R] _).comp (inverseFractionHom q T') =
      (inverseFractionHom q T).comp (Θ T T' : _ →ₐ[R] _) := by
    refine algHom_ext_innerFractionGen fun i hi' => ?_
    have hi := (hk.isInnerEdge_iff i).2 hi'
    change μ (inverseFractionHom q T' _) = inverseFractionHom q T (Θ T T' _)
    rw [inverseFractionHom_innerFractionGen, map_inv₀]
    rcases eq_or_ne i k with rfl | hik
    · rw [hμk, hΘk, map_inv₀, inverseFractionHom_innerFractionGen]
    · rcases le_or_gt 0 (T.adjacency i k) with h0 | h0
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
        rw [(hΘi i hi hi' hik).1 h0, (hμi i hik).2 h0, mul_inv_rev, inv_inv, map_mul, map_list_prod,
          inverseFractionHom_innerFractionGen, Matrix.of_apply, hn, Int.toNat_natCast,
          Int.natAbs_natCast, List.map_map]
        simp only [Function.comp_def, map_add, map_one, map_smul,
          inverseFractionHom_innerFractionGen]
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h0.le)
        rw [(hΘi i hi hi' hik).2 h0, (hμi i hik).1 h0.le, mul_inv_rev, map_mul, map_inv₀,
          map_list_prod, inverseFractionHom_innerFractionGen, Matrix.of_apply, ← Int.natAbs_neg, hn,
          Int.toNat_natCast, Int.natAbs_natCast, List.map_map]
        simp only [Function.comp_def, map_add, map_one, map_smul, map_inv₀, inv_inv,
          inverseFractionHom_innerFractionGen]
  have key : μ (inverseFractionHom q T' (toFractionField q _ a')) =
      inverseFractionHom q T (Θ T T' (toFractionField q _ a')) :=
    DFunLike.congr_fun hJ (toFractionField q _ a')
  rwa [h, inverseFractionHom_toFractionField, inverseFractionHom_toFractionField] at key

/-- Let `B` send the coordinate `Y i` of `T'` to the coordinate `Y (σ i)` of `T`, for a permutation
`σ` of the indices that matches the edge forms. If `B` sends the Laurent polynomial `a'` to the
Laurent polynomial `a`, then the coefficient of `X ^ (m ∘ σ)` in `a'` is that of `X ^ m` in `a`. -/
theorem repr_inverseHom_eq {T T' : IdealTriangulation G p cusp ι} {σ : Equiv.Perm ι}
    (hσ : ∀ x y, T.edgeForm (reindexMap σ x) (reindexMap σ y) = T'.edgeForm x y)
    (hin : ∀ i, T'.IsInnerEdge i → T.IsInnerEdge (σ i))
    {B : T'.InnerFractionAlgebra R q →ₐ[R] T.InnerFractionAlgebra R q}
    (hB : ∀ i (hi' : T'.IsInnerEdge i),
      B (T'.innerFractionGen q i hi') = T.innerFractionGen q (σ i) (hin i hi'))
    {a : T.InnerChekhovFock R q} {a' : T'.InnerChekhovFock R q}
    (h : B (toFractionField q _ a') = toFractionField q _ a) (m : ι → ℤ) :
    (basis q _).repr (inverseHom q T' a') (m ∘ σ) = (basis q _).repr (inverseHom q T a) m := by
  have := T.isFareyAction
  have hJ : (FractionField.mapLattice (reindexMap σ) hσ (reindexMap_injective σ)).comp
      (inverseFractionHom q T') = (inverseFractionHom q T).comp B := by
    refine algHom_ext_innerFractionGen fun i hi' => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hB, inverseFractionHom_innerFractionGen,
      inverseFractionHom_innerFractionGen, map_inv₀, mapLattice_toFractionField_e,
      reindexMap_single]
  have key : inverseHom q T a = QuantumTorus.map (reindexMap σ) hσ (inverseHom q T' a') := by
    refine toFractionField_injective ?_
    have h1 : FractionField.mapLattice (reindexMap σ) hσ (reindexMap_injective σ)
        (inverseFractionHom q T' (toFractionField q _ a')) =
          inverseFractionHom q T (B (toFractionField q _ a')) :=
      DFunLike.congr_fun hJ (toFractionField q _ a')
    rw [h, inverseFractionHom_toFractionField, inverseFractionHom_toFractionField] at h1
    exact h1.symm.trans (map_toFractionField _ _ _)
  have hm : reindexMap σ (m ∘ σ) = m := funext fun j => by simp [reindexMap_apply]
  rw [key, coeff_eq_repr, coeff_eq_repr, coeff_map]
  conv_rhs => rw [← hm]
  exact (Finsupp.mapDomain_apply (reindexMap_injective σ) _ _).symm

/-- **A change of indices permutes the coordinates.** Let `T'` be the triangulation `T` with the
edge `σ i` as its edge `i`, and let the Chekhov–Fock coordinate change send the Laurent polynomial
`a'` to the Laurent polynomial `a`. In the inverse coordinates the coefficient of `X ^ (m ∘ σ)` in
`a'` is that of `X ^ m` in `a`. -/
theorem repr_inverseHom_reindex {T T' : IdealTriangulation G p cusp ι} {σ : Equiv.Perm ι}
    (hT : T' = T.reindex σ) {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R q ≃ₐ[R] T.InnerFractionAlgebra R q} (hΘ : IsCoordinateChange q Θ)
    {a : T.InnerChekhovFock R q} {a' : T'.InnerChekhovFock R q}
    (h : Θ T T' (toFractionField q _ a') = toFractionField q _ a) (m : ι → ℤ) :
    (basis q _).repr (inverseHom q T' a') (m ∘ σ) = (basis q _).repr (inverseHom q T a) m := by
  subst hT
  exact repr_inverseHom_eq (B := (Θ T (T.reindex σ) : _ →ₐ[R] _)) (T.edgeForm_reindexMap σ)
    (fun i => (T.isInnerEdge_reindex_iff σ i).1) (fun i hi' => hΘ.2.2.1 T σ i _ hi') h m

/-- **A mapping class permutes the coordinates.** Let `T'` be the image of `T` under the symmetry
`Φ`, with the image of the edge `σ i` as its edge `i`. If the element `A` of the quantum Teichmüller
space is the Laurent polynomial `a` in the coordinates of `T`, and its image under the mapping class
of `Φ` is the Laurent polynomial `a'` in those of `T'`, then in the inverse coordinates the
coefficient of `X ^ (m ∘ σ)` in `a'` is that of `X ^ m` in `a`. -/
theorem repr_inverseHom_map {T T' : IdealTriangulation G p cusp ι} {σ : Equiv.Perm ι}
    {Φ : orderNormalizer G C} (hT : T' = (T.map Φ).reindex σ)
    {Ψ : quantumTeichmullerSpace G p cusp ι q ≃ₐ[R] quantumTeichmullerSpace G p cusp ι q}
    (hΨ : IsMappingClassAction q Φ Ψ) {A : quantumTeichmullerSpace G p cusp ι q}
    {a : T.InnerChekhovFock R q} {a' : T'.InnerChekhovFock R q}
    (ha : toFractionField q _ a = A.1 T) (ha' : toFractionField q _ a' = (Ψ A).1 T')
    (m : ι → ℤ) :
    (basis q _).repr (inverseHom q T' a') (m ∘ σ) = (basis q _).repr (inverseHom q T a) m := by
  subst hT
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R q
  obtain ⟨D, hD, hΨ⟩ := hΨ
  have hin : ∀ i, ((T.map Φ).reindex σ).IsInnerEdge i → (T.map Φ).IsInnerEdge (σ i) := fun i =>
    ((T.map Φ).isInnerEdge_reindex_iff σ i).1
  refine repr_inverseHom_eq
    (B := ((Θ (T.map Φ) ((T.map Φ).reindex σ)).trans (D T).symm : _ →ₐ[R] _)) (fun x y => ?_)
    (fun i hi => (isInnerEdge_smul_iff Φ T _).1 (hin i hi)) (fun i hi' => ?_) ?_ m
  · rw [← (T.map Φ).edgeForm_reindexMap σ]
    exact congrArg (fun f : (ι → ℤ) →+ (ι → ℤ) →+ ℤ => f _ _) (edgeForm_smul Φ T).symm
  · refine ((D T).symm_apply_eq).2 ?_
    rw [hD _ _ _ (hin i hi')]
    exact hΘ.2.2.1 (T.map Φ) σ i _ hi'
  · refine ((D T).symm_apply_eq).2 ?_
    rw [ha, ← hΨ, ha']
    exact (quantumTeichmullerSpace.apply_eq hΘ (Ψ A) _ _).symm

end Published5.SchwartzAction
