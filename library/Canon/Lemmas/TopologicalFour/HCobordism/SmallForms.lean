import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.SignaturePoint
import Canon.Lemmas.AlgebraicTopology.CapClass

/-!
# Intersection forms in dimension zero and on the empty manifold

The intersection forms of the two oriented points and of empty manifolds, as examples for the
comparison of intersection forms.

## Main results

* `TopologicalFour.HCobordism.exists_pointForm`: the positive point has an intersection form,
  `point_apply_self`: its values on the diagonal are squares, `1` among them.
* `TopologicalFour.HCobordism.isHomologyIntersectionForm_neg`: reversing the orientation negates
  the form.
* `TopologicalFour.HCobordism.isHomologyIntersectionForm_zero_of_isEmpty`: an empty manifold of
  dimension `2k` has the zero form.
-/

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace TopologicalFour.HCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {k : ℕ}

/-- Reversing the orientation negates the intersection form. -/
theorem isHomologyIntersectionForm_neg
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))}
    (h : Manifold.IsHomologyIntersectionForm o Q) :
    Manifold.IsHomologyIntersectionForm (-o) (-Q) := by
  obtain ⟨⟨μ, hμ, hsurj⟩, hQ⟩ := h
  have hcap : ∀ (ν : singularChain M (k + k)) (α : singularCochain M ℤ k) x,
      Manifold.IsHomologyIntersectionForm.IsCapClass ν α x →
        Manifold.IsHomologyIntersectionForm.IsCapClass (-ν) (-α) x := by
    rintro ν α x ⟨c, hc, hev⟩
    refine ⟨c, hc, fun φ => (hev φ).trans ?_⟩
    simp [map_neg, Finsupp.linearCombination_apply, Finsupp.sum]
  refine ⟨⟨-μ, hμ.neg, fun x => ?_⟩, fun ν α β x y hν hx hy => ?_⟩
  · obtain ⟨α, hα⟩ := hsurj x
    exact ⟨-α, hcap _ _ _ hα⟩
  · have hν' : Manifold.IsFundamentalCycle o (-ν) :=
      (Manifold.Orientation.neg_neg o) ▸ hν.neg
    rw [LinearMap.neg_apply, LinearMap.neg_apply,
      hQ (-ν) (-α) (-β) x y hν' (hcap _ _ _ hx) (hcap _ _ _ hy), Submodule.coe_neg,
      Submodule.coe_neg]
    simp [map_neg]

/-- The least open set is empty. -/
theorem isEmpty_bot {X : Type*} [TopologicalSpace X] :
    IsEmpty (⊥ : TopologicalSpace.Opens X) :=
  ⟨fun x => x.2⟩

/-- The orientation of an empty manifold. -/
def emptyOrientation [IsEmpty M] : Manifold.Orientation I M :=
  ⟨isEmptyElim, isEmptyElim⟩

/-- An empty manifold of dimension `2k` has the zero intersection form. -/
theorem isHomologyIntersectionForm_zero_of_isEmpty [IsEmpty M] (hn : finrank ℝ E = k + k) :
    Manifold.IsHomologyIntersectionForm o (0 : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) := by
  have hs : ∀ n, IsEmpty ((TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌) := fun n =>
    ⟨fun s => isEmptyElim (α := M) (SingularSimplex.toMap s stdSimplex.barycenter)⟩
  have hc : ∀ (n : ℕ) (c : singularChain M n), c = 0 := fun n c =>
    Finsupp.ext fun s => ((hs n).false s).elim
  refine ⟨⟨0, ⟨hn, by rw [map_zero]; exact zero_mem _, isEmptyElim⟩, fun x => ?_⟩,
    fun μ α β x y _ _ _ => by rw [hc _ μ, map_zero]; rfl⟩
  obtain ⟨c, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (singularChainComplexB ℤ M) k x
  refine ⟨0, c, rfl, fun φ => ?_⟩
  rw [map_zero, ← (singularChainLinearEquivFinsupp ℤ M k).symm_apply_apply
    (((singularChainComplexB ℤ M).iCycles k).hom c), singularChainEval_symm_apply,
    hc k (singularChainLinearEquivFinsupp ℤ M k (((singularChainComplexB ℤ M).iCycles k).hom c)),
    map_zero]

/-- The homology of an empty manifold vanishes. -/
theorem eq_zero_of_isEmpty [IsEmpty M] {n : ℕ}
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) : x = 0 := by
  obtain ⟨c, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (singularChainComplexB ℤ M) n x
  have hs : IsEmpty ((TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌) :=
    ⟨fun s => isEmptyElim (α := M) (SingularSimplex.toMap s stdSimplex.barycenter)⟩
  have h : c = 0 := by
    apply (ModuleCat.mono_iff_injective ((singularChainComplexB ℤ M).iCycles n)).1 inferInstance
    apply (singularChainLinearEquivFinsupp ℤ M n).injective
    exact Finsupp.ext fun s => (hs.false s).elim
  rw [h]
  exact map_zero _

/-- The point, as Euclidean space of dimension zero. -/
abbrev Point := EuclideanSpace ℝ (Fin 0)

/-- The empty basis of the point. -/
def pointBasis : Basis (Fin (finrank ℝ Point)) ℝ Point :=
  (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)

/-- The positive orientation of the point. -/
def pointOrientation : Manifold.Orientation (𝓡 0) Point :=
  Manifold.Orientation.ofModel (𝓡 0) pointBasis.orientation

/-- The one singular simplex of dimension zero of the point. -/
def pointSimplex : (TopCat.toSSet.obj (TopCat.of Point)) _⦋0⦌ :=
  SingularSimplex.vertexAt 0

/-- The point with coefficient `1` is the only fundamental cycle of the positive point. -/
theorem isFundamentalCycle_point_iff (z : singularChain Point 0) :
    Manifold.IsFundamentalCycle pointOrientation z ↔ z = Finsupp.single pointSimplex 1 := by
  have h1 : Manifold.IsFundamentalCycle pointOrientation (Finsupp.single pointSimplex 1) :=
    Manifold.isFundamentalCycle_single_of_subsingleton pointBasis pointSimplex
  refine ⟨fun h => ?_, fun h => h ▸ h1⟩
  have : CompactSpace Point := Subsingleton.compactSpace
  obtain ⟨w, hw⟩ := h1.exists_boundary_eq_sub h
  have hzero : singularChainBoundary Point (0 + 1) = 0 := by
    have := TopCat.subsingleton_toSSet_obj (X := Point) (op ⦋0⦌)
    refine Finsupp.lhom_ext fun s r => ?_
    have hδ : (TopCat.toSSet.obj (TopCat.of Point)).δ (1 : Fin 2) s =
        (TopCat.toSSet.obj (TopCat.of Point)).δ (0 : Fin 2) s := Subsingleton.elim _ _
    simp [singularChainBoundary, Fin.sum_univ_two, hδ]
  rw [hzero, LinearMap.zero_apply] at hw
  exact sub_eq_zero.1 hw.symm

/-- On the point every cochain of degree zero is a cocycle relative to the empty boundary. -/
theorem mem_relativeCocycles_point (φ : singularCochain Point ℤ 0) :
    φ ∈ relativeCocycles ℤ Point ℤ ((𝓡 0).boundary Point) 0 := by
  refine ⟨LinearMap.mem_ker.2 ((singularCochainMap_restrict_eq_zero_iff ℤ).2 fun σ hσ => ?_),
    LinearMap.mem_ker.2 (funext fun e => ?_)⟩
  · have h := hσ stdSimplex.barycenter
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
    exact absurd h (Set.notMem_empty _)
  · have := TopCat.subsingleton_toSSet_obj (X := Point) (op ⦋0⦌)
    rw [singularCoboundary_zero_apply,
      Subsingleton.elim ((TopCat.toSSet.obj (TopCat.of Point)).δ (0 : Fin 2) e)
        ((TopCat.toSSet.obj (TopCat.of Point)).δ (1 : Fin 2) e)]
    simp

/-- The cup product of two cochains of degree zero of the point is the product of the values. -/
theorem cup_point (φ ψ : singularCochain Point ℤ 0) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 0 0 φ ψ)
      (Finsupp.single pointSimplex 1 : singularChain Point (0 + 0)) =
      φ pointSimplex * ψ pointSimplex := by
  have := TopCat.subsingleton_toSSet_obj (X := Point) (op ⦋0⦌)
  rw [Finsupp.linearCombination_single, one_smul, cochainCup_apply,
    Subsingleton.elim ((TopCat.toSSet.obj (TopCat.of Point)).map (frontFace 0 (0 + 0)).op
      pointSimplex) pointSimplex,
    Subsingleton.elim ((TopCat.toSSet.obj (TopCat.of Point)).map (backFace 0 (0 + 0)).op
      pointSimplex) pointSimplex]
  rfl

/-- **The form of a point.**  The point with its positive orientation has an intersection form on
its zeroth homology. -/
theorem exists_pointForm :
    ∃ Q, Manifold.IsHomologyIntersectionForm pointOrientation (k := 0) Q := by
  have hμ : Manifold.IsFundamentalCycle pointOrientation (n := 0 + 0)
      (Finsupp.single pointSimplex 1) := (isFundamentalCycle_point_iff _).2 rfl
  refine (Manifold.existsUnique_isHomologyIntersectionForm (fun μ μ' h h' => ?_) hμ
    fun x => ?_).exists
  · have h1 := (isFundamentalCycle_point_iff μ).1 h
    have h2 := (isFundamentalCycle_point_iff μ').1 h'
    exact ⟨0, zero_mem _, 0, by rw [map_zero, h1, h2]; simp⟩
  obtain ⟨c, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (singularChainComplexB ℤ Point) 0 x
  let z := singularChainLinearEquivFinsupp ℤ Point 0
    (((singularChainComplexB ℤ Point).iCycles 0).hom c)
  refine ⟨⟨fun _ => z pointSimplex, mem_relativeCocycles_point _⟩, c, rfl, fun φ => ?_⟩
  have := TopCat.subsingleton_toSSet_obj (X := Point) (op ⦋0⦌)
  have hz : z = Finsupp.single pointSimplex (z pointSimplex) :=
    Finsupp.ext fun s => by rw [Subsingleton.elim s pointSimplex, Finsupp.single_eq_same]
  rw [cup_point, ← (singularChainLinearEquivFinsupp ℤ Point 0).symm_apply_apply
    (((singularChainComplexB ℤ Point).iCycles 0).hom c), singularChainEval_symm_apply]
  change Finsupp.linearCombination ℤ φ z = _
  rw [hz, Finsupp.linearCombination_single, smul_eq_mul, mul_comm, ← hz]

/-- Every intersection form of the positive point has squares on the diagonal, `1` among
them. -/
theorem point_apply_self {Q}
    (h : Manifold.IsHomologyIntersectionForm pointOrientation (k := 0) Q) :
    (∀ x, 0 ≤ Q x x) ∧ ∃ x, Q x x = 1 := by
  obtain ⟨⟨μ, hμ, hsurj⟩, hval⟩ := h
  have hμ' := (isFundamentalCycle_point_iff μ).1 hμ
  subst hμ'
  constructor
  · intro x
    obtain ⟨α, hα⟩ := hsurj x
    rw [hval _ α α x x hμ hα hα, cup_point]
    exact mul_self_nonneg _
  · let α : relativeCocycles ℤ Point ℤ ((𝓡 0).boundary Point) 0 :=
      ⟨fun _ => 1, mem_relativeCocycles_point _⟩
    obtain ⟨x, hx⟩ := Manifold.IsHomologyIntersectionForm.exists_isCapClass α.2 hμ.2.1
    exact ⟨x, by rw [hval _ α α x x hμ hx hx, cup_point]; rfl⟩

end TopologicalFour.HCobordism

end
