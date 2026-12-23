/-
Orthonormal resolutions of the identity in a pivotal fusion category.
-/
import Canon.Lemmas.StringNet.LoopAlgebra
import Canon.Lemmas.Semisimple.MorphismFormula
import Canon.Lemmas.Semisimple.SplitDimension
import Canon.Lemmas.Semisimple.SplitProj

/-!
# Orthonormal resolutions of the identity in a pivotal fusion category

For an object `X` of a fusion category over an algebraically closed field `k` and a class `m`
of simple objects, the space of morphisms `m ⟶ X` has a basis `inc m a` of inclusions of
summands, with projections `prj m a : X ⟶ m`, such that `inc m a ≫ prj m b` is the identity of
`m` for `a = b` and zero otherwise, and the composites `prj m a ≫ inc m a`, over all `m` and
`a`, add up to the identity of `X` (`StringNet.exists_inc_prj`).  In a pivotal fusion category
the projections, divided by the dimension of `m`, form the family dual to the inclusions for the
trace pairing (`StringNet.isDualPair_incl_proj`).

The file also gives the dimension of an object as the sum of the dimensions of the simple
objects weighted by their multiplicities (`StringNet.scalarDim_eq_sum_finrank_mul`).
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple TensorCat StateSum TensorNetwork

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]

/-- In a pivotal fusion category, the dimension of an object is the sum over the classes `a` of
simple objects of the multiplicity of `a` in the object, the dimension of the space of
morphisms from `a` to it, times the dimension of `a`. -/
theorem scalarDim_eq_sum_finrank_mul [Fintype (SimpleClass C)] (X : C) :
    PivotalCategoryB.scalarDim k X = ∑ a : SimpleClass C,
      (Module.finrank k (a.out ⟶ X) : k) * PivotalCategoryB.scalarDim k a.out := by
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  obtain ⟨D⟩ := nonempty_decomposition_out k X
  rw [scalarDim_eq_sum_mul_finrank]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [D.finrank_hom_comm (k := k) SimpleClass.homOrthogonal_out
    (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
    SimpleClass.id_out_ne_zero a, mul_comm]

/-- In a pivotal fusion category, the inclusions of the summands of class `m` of a decomposition
of `X` and the projections to them, divided by the dimension of `m`, are dual families for the
trace pairing of the morphisms `m ⟶ X` with the morphisms `X ⟶ m`. -/
theorem isDualPair_incl_proj [DecidableEq (SimpleClass C)] {X : C}
    (D : Decomposition (fun a : SimpleClass C => a.out) X) (m : SimpleClass C) :
    IsDualPair (tracePairing (scalarTraceForm k) m.out X) (D.incl m)
      (fun t => (PivotalCategoryB.scalarDim k m.out)⁻¹ • D.proj m t) := by
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have hd : PivotalCategoryB.scalarDim k m.out ≠ 0 :=
    scalarDim_ne_zero_of_simple k inferInstance m.out
  have hs : ∀ (a : SimpleClass C) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out :=
    fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  have htr : ∀ c : k, scalarTraceForm k m.out (c • 𝟙 m.out) =
      c * PivotalCategoryB.scalarDim k m.out := fun c => by
    rw [map_smul, scalarTraceForm_id k hunit, smul_eq_mul]
  refine ⟨fun f => ?_, fun g => ?_⟩
  · obtain ⟨c, rfl⟩ := D.exists_eq_sum_smul_incl SimpleClass.homOrthogonal_out hs f
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    have h1 : (∑ s, c s • D.incl m s) ≫ D.proj m t = c t • 𝟙 m.out :=
      D.inclCombination_comp_proj m c t
    rw [tracePairing_apply, Linear.comp_smul, h1, map_smul, htr, smul_eq_mul, mul_comm,
      mul_assoc, mul_inv_cancel₀ hd, mul_one]
  · obtain ⟨c, rfl⟩ := D.exists_eq_sum_smul_proj SimpleClass.homOrthogonal_out hs g
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : D.incl m t ≫ ∑ s, c s • D.proj m s = c t • 𝟙 m.out :=
      D.incl_comp_projCombination m c t
    rw [tracePairing_apply, h1, htr, smul_smul, mul_assoc, mul_inv_cancel₀ hd, mul_one]

/-- **Orthonormal resolution of the identity.**  For every object `X` of a pivotal fusion
category there are, for each class `m` of simple objects, families `inc m` of morphisms
`m ⟶ X` and `prj m` of morphisms `X ⟶ m`, indexed by `Fin (dim Hom(m, X))`, such that
`inc m a ≫ prj m b` is the identity of `m` for `a = b` and zero otherwise, the composites
`prj m a ≫ inc m a` add up to the identity of `X`, and `inc m` and `prj m` divided by the
dimension of `m` are dual families for the trace pairing. -/
theorem exists_inc_prj [Fintype (SimpleClass C)] (X : C) :
    ∃ (inc : ∀ m : SimpleClass C, Fin (Module.finrank k (m.out ⟶ X)) → (m.out ⟶ X))
      (prj : ∀ m : SimpleClass C, Fin (Module.finrank k (m.out ⟶ X)) → (X ⟶ m.out)),
      (∀ m a b, inc m a ≫ prj m b = if a = b then 𝟙 m.out else 0) ∧
      ∑ m, ∑ a, prj m a ≫ inc m a = 𝟙 X ∧
      ∀ m, IsDualPair (tracePairing (scalarTraceForm k) m.out X) (inc m)
        (fun a => (PivotalCategoryB.scalarDim k m.out)⁻¹ • prj m a) := by
  classical
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  obtain ⟨D⟩ := nonempty_decomposition_out k X
  have hcard : ∀ m : SimpleClass C, Module.finrank k (m.out ⟶ X) =
      Fintype.card {j : Fin D.n // D.idx j = m} := fun m =>
    D.finrank_hom (k := k) SimpleClass.homOrthogonal_out
      (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
      SimpleClass.id_out_ne_zero m
  let e : ∀ m : SimpleClass C,
      Fin (Module.finrank k (m.out ⟶ X)) ≃ {j : Fin D.n // D.idx j = m} :=
    fun m => (finCongr (hcard m)).trans (Fintype.equivFin _).symm
  refine ⟨fun m a => D.incl m (e m a), fun m a => D.proj m (e m a), fun m a b => ?_, ?_,
    fun m => ?_⟩
  · rw [D.incl_proj]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  · rw [← D.sum_proj_incl]
    exact Finset.sum_congr rfl fun m _ =>
      Equiv.sum_comp (e m) fun t => D.proj m t ≫ D.incl m t
  · obtain ⟨h1, h2⟩ := isDualPair_incl_proj k D m
    refine ⟨fun f => ?_, fun g => ?_⟩
    · refine Eq.trans ?_ (h1 f)
      exact Equiv.sum_comp (e m) fun t =>
        tracePairing (scalarTraceForm k) m.out X f
          ((PivotalCategoryB.scalarDim k m.out)⁻¹ • D.proj m t) • D.incl m t
    · refine Eq.trans ?_ (h2 g)
      exact Equiv.sum_comp (e m) fun t =>
        tracePairing (scalarTraceForm k) m.out X (D.incl m t) g •
          (PivotalCategoryB.scalarDim k m.out)⁻¹ • D.proj m t

end StringNet
