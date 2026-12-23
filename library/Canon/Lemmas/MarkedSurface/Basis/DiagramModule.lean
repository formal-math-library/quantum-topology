/-
The module of diagrams of a marked surface, and the product that the union of diagrams induces
on it.
-/
import Canon.Lemmas.MarkedSurface.Basis.LocalRelations

/-!
# The module of diagrams of a marked surface

The module of diagrams of a marked surface `(S, M)` is the free abelian group on the curve
diagrams modulo the local relations: ambient isotopy, the resolution of a crossing (C), the
removal of a loop that bounds a disc with no marked point (U) or with one marked point (P), and
the vanishing of diagrams with a monogon (M).  No product of diagrams enters its definition.

The skein algebra `MarkedSurface.SkeinAlgebra M` is presented as a commutative ring, with the rule
that the class of a transverse union is the product of the classes.  For every marked surface
this file shows that the rule adds no relation: as an abelian group the skein algebra is the module
of diagrams.  So the union of diagrams induces a product on the module of diagrams (Thurston, *A
positive basis for surface skein algebras*, Proposition 3.4).  No marked surface is excluded, and
no orientation is needed.

## Main definitions

* `MarkedSurface.localRelations M`: the subgroup spanned by the local relations.
* `MarkedSurface.DiagramModule M`: the module of diagrams.
* `MarkedSurface.DiagramModule.mk K`: the class of the diagram `K`.

## Main statements

* `MarkedSurface.SkeinAlgebra.linearCombination_eq_zero_iff`: an integral combination of diagrams
  vanishes in the skein algebra exactly when it is a combination of local relations.
* `MarkedSurface.SkeinAlgebra.exists_linearEquiv`: the skein algebra is the module of diagrams.
* `MarkedSurface.DiagramModule.exists_mul`: the product of diagrams by transverse union.
-/

open Set
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- The subgroup of the free abelian group on the curve diagrams that is spanned by the local
relations: the differences of ambient isotopic diagrams, and the differences of the two sides of
the reductions (C), (U), (P) and (M). -/
noncomputable def localRelations (M : Set S) : Submodule ℤ (Diagram M →₀ ℤ) :=
  Submodule.span ℤ
    ({f | ∃ K K' : Diagram M, AmbientIsotopic M K K' ∧
        f = Finsupp.single K 1 - Finsupp.single K' 1} ∪
      {f | ∃ (K K₁ K₂ : Diagram M) (p : S), IsResolution M K p K₁ K₂ ∧
        f = Finsupp.single K 1 - Finsupp.single K₁ 1 - Finsupp.single K₂ 1} ∪
      {f | ∃ K K' : Diagram M, IsLoopRemoval M K K' ∅ ∧
        f = Finsupp.single K 1 + Finsupp.single K' 2} ∪
      {f | ∃ (K K' : Diagram M) (p : S), IsLoopRemoval M K K' {p} ∧
        f = Finsupp.single K 1 - Finsupp.single K' 2} ∪
      {f | ∃ K : Diagram M, HasMonogon M K ∧ f = Finsupp.single K 1})

/-- The module of diagrams of the marked surface `(S, M)`: the free abelian group on the curve
diagrams modulo the local relations. -/
abbrev DiagramModule (M : Set S) : Type _ :=
  (Diagram M →₀ ℤ) ⧸ localRelations M

/-- The class of a diagram in the module of diagrams. -/
noncomputable def DiagramModule.mk (K : Diagram M) : DiagramModule M :=
  Submodule.Quotient.mk (Finsupp.single K 1)

/-- Ambient isotopic diagrams have the same class in the module of diagrams. -/
theorem DiagramModule.mk_eq_mk {K K' : Diagram M} (h : AmbientIsotopic M (K : Set S) K') :
    DiagramModule.mk K = DiagramModule.mk K' :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span
    (Or.inl (Or.inl (Or.inl (Or.inl ⟨K, K', h, rfl⟩)))))

/-- Two linear maps on the module of diagrams that agree on the classes of the diagrams are
equal. -/
theorem DiagramModule.linearMap_ext {A : Type*} [AddCommGroup A] {f g : DiagramModule M →ₗ[ℤ] A}
    (h : ∀ K, f (DiagramModule.mk K) = g (DiagramModule.mk K)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun K => LinearMap.ext_ring (h K))

/-- The classes in the module of diagrams obey the local relations. -/
theorem DiagramModule.exists_obeysLocalRelations (M : Set S) :
    ∃ v : Set S → DiagramModule M, ObeysLocalRelations M v ∧
      ∀ K : Diagram M, v K = DiagramModule.mk K := by
  classical
  set v : Set S → DiagramModule M := fun K =>
    if h : IsCurveDiagram M K then DiagramModule.mk ⟨K, h⟩ else 0 with hv'
  have hv : ∀ K (h : IsCurveDiagram M K), v K = DiagramModule.mk ⟨K, h⟩ := fun K h => dif_pos h
  have hsmul : ∀ (n : ℤ) (K : Diagram M),
      n • DiagramModule.mk K = Submodule.Quotient.mk (Finsupp.single K n) := fun n K => by
    rw [DiagramModule.mk, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨v, ⟨fun K K' hK hK' h => ?_, fun K K₁ K₂ p hK hK₁ hK₂ h => ?_, fun K K' hK hK' h => ?_,
    fun K K' p hK hK' h => ?_, fun K hK h => ?_⟩, fun K => hv K K.2⟩
  · rw [hv K hK, hv K' hK']
    exact DiagramModule.mk_eq_mk h
  · rw [hv K hK, hv K₁ hK₁, hv K₂ hK₂]
    refine (Submodule.Quotient.eq _).2 ?_
    rw [← sub_sub]
    exact Submodule.subset_span
      (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨K, hK⟩, ⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩, p, h, rfl⟩))))
  · rw [hv K hK, hv K' hK', hsmul, Finsupp.single_neg]
    refine (Submodule.Quotient.eq _).2 ?_
    rw [sub_neg_eq_add]
    exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨⟨K, hK⟩, ⟨K', hK'⟩, h, rfl⟩)))
  · rw [hv K hK, hv K' hK', hsmul]
    exact (Submodule.Quotient.eq _).2
      (Submodule.subset_span (Or.inl (Or.inr ⟨⟨K, hK⟩, ⟨K', hK'⟩, p, h, rfl⟩)))
  · rw [hv K hK]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span (Or.inr ⟨⟨K, hK⟩, h, rfl⟩))

/-- The local relations hold in the skein algebra. -/
theorem SkeinAlgebra.linearCombination_eq_zero {z : Diagram M →₀ ℤ} (hz : z ∈ localRelations M) :
    Finsupp.linearCombination ℤ (fun K : Diagram M => SkeinAlgebra.mk M K) z = 0 := by
  have h : localRelations M ≤
      (Finsupp.linearCombination ℤ fun K : Diagram M => SkeinAlgebra.mk M K).ker := by
    refine Submodule.span_le.2 ?_
    rintro f ((((⟨K, K', h, rfl⟩ | ⟨K, K₁, K₂, p, h, rfl⟩) | ⟨K, K', h, rfl⟩) |
      ⟨K, K', p, h, rfl⟩) | ⟨K, h, rfl⟩)
    · simp [mk_eq_of_ambientIsotopic K.2 K'.2 h]
    · simp [mk_eq_add_of_isResolution K.2 K₁.2 K₂.2 h]
    · simp [mk_eq_neg_two_mul_of_isLoopRemoval K.2 K'.2 h]
    · simp [mk_eq_two_mul_of_isLoopRemoval K.2 K'.2 h]
    · simp [mk_eq_zero_of_hasMonogon K.2 h]
  exact h hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [T2Space S] [SecondCountableTopology S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- **The product adds no relation.**  An integral combination of diagrams on a marked surface
vanishes in the skein algebra exactly when it is a combination of the local relations:
ambient isotopy and the reductions (C), (U), (P), (M). -/
theorem SkeinAlgebra.linearCombination_eq_zero_iff (hSM : IsMarkedSurface I S M)
    (z : Diagram M →₀ ℤ) :
    Finsupp.linearCombination ℤ (fun K : Diagram M => SkeinAlgebra.mk M K) z = 0 ↔
      z ∈ localRelations M := by
  refine ⟨fun h => ?_, SkeinAlgebra.linearCombination_eq_zero⟩
  obtain ⟨v, hv, hvK⟩ := DiagramModule.exists_obeysLocalRelations M
  obtain ⟨f, hf⟩ := hv.exists_addMonoidHom hSM
  have key : f.toIntLinearMap.comp
      (Finsupp.linearCombination ℤ fun K : Diagram M => SkeinAlgebra.mk M K) =
        (localRelations M).mkQ := by
    refine Finsupp.lhom_ext' fun K => LinearMap.ext_ring ?_
    change f (Finsupp.linearCombination ℤ (fun K : Diagram M => SkeinAlgebra.mk M K)
      (Finsupp.single K 1)) = DiagramModule.mk K
    rw [Finsupp.linearCombination_single, one_smul, hf K K.2, hvK]
  have h1 : f (Finsupp.linearCombination ℤ (fun K : Diagram M => SkeinAlgebra.mk M K) z) =
      Submodule.Quotient.mk z := LinearMap.congr_fun key z
  rw [h, map_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero _).1 h1.symm

/-- **The skein algebra is the module of diagrams.**  On a marked surface the skein algebra
is, as an abelian group, the free abelian group on the curve diagrams modulo the local
relations. -/
theorem SkeinAlgebra.exists_linearEquiv (hSM : IsMarkedSurface I S M) :
    ∃ e : DiagramModule M ≃ₗ[ℤ] SkeinAlgebra M,
      ∀ K : Diagram M, e (DiagramModule.mk K) = SkeinAlgebra.mk M K := by
  have hker : localRelations M =
      (Finsupp.linearCombination ℤ fun K : Diagram M => SkeinAlgebra.mk M K).ker :=
    Submodule.ext fun z => (SkeinAlgebra.linearCombination_eq_zero_iff hSM z).symm
  have hsurj : Function.Surjective
      (Finsupp.linearCombination ℤ fun K : Diagram M => SkeinAlgebra.mk M K) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, eq_top_iff,
      ← SkeinAlgebra.span_range_mk fun K L hK hL => by
        obtain ⟨L', hLL', hKL'⟩ := exists_ambientIsotopic_inGeneralPosition hSM.finite hK hL
        exact ⟨L', hLL', hKL'.1, hKL'.2⟩, Submodule.span_le]
    rintro _ ⟨K, rfl⟩
    by_cases hK : IsCurveDiagram M K
    · exact Submodule.subset_span ⟨⟨K, hK⟩, rfl⟩
    · rw [SkeinAlgebra.mk_of_not_isCurveDiagram hK]
      exact zero_mem _
  refine ⟨(Submodule.quotEquivOfEq _ _ hker).trans
    (LinearMap.quotKerEquivOfSurjective _ hsurj), fun K => ?_⟩
  change Finsupp.linearCombination ℤ (fun K : Diagram M => SkeinAlgebra.mk M K)
    (Finsupp.single K 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- **The union of diagrams induces a product** (Thurston, Proposition 3.4).  On the module of
diagrams of a marked surface there is exactly one bilinear product for which the product of the
classes of two transverse diagrams is the class of their union.  It is commutative and associative,
the class of the empty diagram is its unit, and the skein algebra is the ring that it defines. -/
theorem DiagramModule.exists_mul (hSM : IsMarkedSurface I S M) :
    ∃ μ : DiagramModule M →ₗ[ℤ] DiagramModule M →ₗ[ℤ] DiagramModule M,
      (∀ ν : DiagramModule M →ₗ[ℤ] DiagramModule M →ₗ[ℤ] DiagramModule M,
        (∀ K L J : Diagram M, Transverse M K L → (J : Set S) = (K : Set S) ∪ L →
          ν (DiagramModule.mk K) (DiagramModule.mk L) = DiagramModule.mk J) ↔ ν = μ) ∧
      (∀ x y, μ x y = μ y x) ∧ (∀ x y z, μ (μ x y) z = μ x (μ y z)) ∧
      (∀ x, μ (DiagramModule.mk ⟨∅, isCurveDiagram_empty M⟩) x = x) ∧
      ∃ e : DiagramModule M ≃ₗ[ℤ] SkeinAlgebra M,
        (∀ K, e (DiagramModule.mk K) = SkeinAlgebra.mk M K) ∧ ∀ x y, e (μ x y) = e x * e y := by
  obtain ⟨e, he⟩ := SkeinAlgebra.exists_linearEquiv hSM
  have he' : ∀ K : Diagram M, e.symm (SkeinAlgebra.mk M K) = DiagramModule.mk K := fun K => by
    rw [← he, e.symm_apply_apply]
  refine ⟨((LinearMap.mul ℤ (SkeinAlgebra M)).compl₁₂ e.toLinearMap e.toLinearMap).compr₂
    e.symm.toLinearMap, fun ν => ⟨fun hν => ?_, ?_⟩, fun x y => ?_, fun x y z => ?_, fun x => ?_,
    e, he, fun x y => e.apply_symm_apply _⟩
  · -- a product with this rule is determined, since diagrams can be made transverse
    refine DiagramModule.linearMap_ext fun K => DiagramModule.linearMap_ext fun L => ?_
    obtain ⟨L', hLL', hKL'⟩ := exists_ambientIsotopic_inGeneralPosition hSM.finite K.2 L.2
    have hL' : IsCurveDiagram M L' := hLL'.isCurveDiagram L.2
    have h1 : DiagramModule.mk L = DiagramModule.mk ⟨L', hL'⟩ := DiagramModule.mk_eq_mk hLL'
    change ν (DiagramModule.mk K) (DiagramModule.mk L) =
      e.symm (e (DiagramModule.mk K) * e (DiagramModule.mk L))
    rw [h1, hν K ⟨L', hL'⟩ ⟨K ∪ L', hKL'.2⟩ hKL'.1 rfl, he, he,
      ← SkeinAlgebra.mk_union_of_transverse K.2 hL' hKL'.2 hKL'.1]
    exact (he' ⟨K ∪ L', hKL'.2⟩).symm
  · rintro rfl K L J hKL hJ
    change e.symm (e _ * e _) = _
    rw [he, he, ← SkeinAlgebra.mk_union_of_transverse K.2 L.2 (hJ ▸ J.2) hKL, ← hJ, he']
  · change e.symm (e x * e y) = e.symm (e y * e x)
    rw [mul_comm]
  · change e.symm (e (e.symm (e x * e y)) * e z) = e.symm (e x * e (e.symm (e y * e z)))
    rw [e.apply_symm_apply, e.apply_symm_apply, mul_assoc]
  · change e.symm (e _ * e x) = x
    rw [he, SkeinAlgebra.mk_empty, one_mul, e.symm_apply_apply]

end MarkedSurface
