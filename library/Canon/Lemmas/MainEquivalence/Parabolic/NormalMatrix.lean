import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.MainEquivalence.Reduction.NormalBundle
import Canon.Lemmas.SatakeTheory.Parabolic.Filtration
import Canon.Lemmas.SatakeTheory.Parabolic.LieAlgebra

/-!
# The normal bundle of an attractor

Let `P` be the attractor of a one-parameter group `l` of automorphisms of an affine group `G`, with
the subgroup `M` of fixed points. The Lie algebra of `G` has a basis of tangent vectors that are
homogeneous for the torus; those of negative degree are a basis of `Lie G / Lie P`. The matrix of
this representation is triangular for the degrees, with the matrix of `M` on the diagonal.

## Main definitions

* `SatakeTheory.Parabolic.normalComatrix`: the matrix of `Lie G / Lie P`.

## Main results

* `SatakeTheory.Parabolic.exists_homogeneous_basis`: the basis.
* `SatakeTheory.Parabolic.isNormalMatrix_of_hopfIdeal`: normal bundles of closed subgroups.
* `SatakeTheory.Parabolic.isNormalMatrix_normalComatrix`: the normal bundle.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra LanglandsSpectral
open scoped TensorProduct

namespace SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [AddCommGroup X] (T : CharacterAction k H X) (l : X →+ ℤ)

/-- The tangent vector `ξ` is homogeneous of degree `x`: it vanishes on the functions of all other
degrees. -/
def IsHomogeneous (ξ : PointDerivation k H) (x : X) : Prop :=
  ∀ y, y ≠ x → ∀ a ∈ T.grading y, PointDerivation.toForm k H ξ a = 0

/-- The Lie algebra has a basis of homogeneous tangent vectors. -/
theorem exists_homogeneous_basis : ∃ (n : ℕ) (b : Module.Basis (Fin n) k (PointDerivation k H))
    (x : Fin n → X), ∀ j, IsHomogeneous T (b j) (x j) := by
  classical
  let s : Set (PointDerivation k H) := {ξ | ∃ x, IsHomogeneous T ξ x}
  have hs : ⊤ ≤ Submodule.span k s := by
    refine not_lt_top_iff.1 (fun h ↦ ?_) |>.ge
    obtain ⟨f, hf, hsf⟩ := (Submodule.span k s).exists_le_ker_of_lt_top h
    obtain ⟨a, ha⟩ := PointDerivation.exists_toForm_eq f
    refine hf (LinearMap.ext fun ξ ↦ ?_)
    rw [← ha, ← T.sum_coaction a, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hx : IsHomogeneous T (derivationPart T (· = x) ξ) x := fun y hy b hb ↦ by
      rw [toForm_derivationPart T _ ξ hb, if_neg hy]
    have h0 : PointDerivation.toForm k H (derivationPart T (· = x) ξ) a = 0 :=
      (ha _).trans (hsf (Submodule.subset_span ⟨x, hx⟩))
    rw [← T.sum_coaction a, Finsupp.sum, map_sum, Finset.sum_eq_single x (fun y _ hy ↦ by
      rw [toForm_derivationPart T _ ξ (T.coeff_coaction_mem a y), if_neg hy]) fun h ↦ by
      rw [Finsupp.notMem_support_iff.1 h, map_zero],
      toForm_derivationPart T _ ξ (T.coeff_coaction_mem a x), if_pos rfl] at h0
    exact h0
  let b := Module.Basis.ofSpan hs
  have := Module.Finite.finite_basis b
  have hb (i) : b i ∈ s := Module.Basis.ofSpan_subset hs ⟨i, rfl⟩
  choose x hx using hb
  exact ⟨_, b.reindex (Finite.equivFin _), x ∘ (Finite.equivFin _).symm, fun j ↦ by
    rw [Module.Basis.reindex_apply]
    exact hx _⟩

variable {T} {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {x : Fin n → X}
  (hb : ∀ j, IsHomogeneous T (b j) (x j)) {c : Fin n → Fin n → H}
  (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j)
include hb hc

/-- The coefficients of the adjoint representation in a homogeneous basis are homogeneous. -/
theorem mem_grading_sub (i j : Fin n) : c i j ∈ T.grading (x i - x j) := by
  classical
  obtain ⟨a, ha⟩ := exists_dual_elements_fin b
  let f := (T.coaction (a i)).coeff (x i)
  have hf (m : Fin n) : PointDerivation.toForm k H (b m) f = if m = i then 1 else 0 := by
    by_cases hm : x m = x i
    · rw [← ha m i, ← T.sum_coaction (a i), Finsupp.sum, map_sum,
        Finset.sum_eq_single (x i) (fun y _ hy ↦ hb m y (by rwa [hm]) _ (T.coeff_coaction_mem _ y))
          fun h ↦ by rw [Finsupp.notMem_support_iff.1 h, map_zero]]
    · rw [hb m (x i) (Ne.symm hm) f (T.coeff_coaction_mem _ _),
        if_neg (by rintro rfl; exact hm rfl)]
  have h := conjugatedForm_basis b hc j f
  simp only [hf, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [← h, conjugatedForm_apply, conjugationAlgHom_eq_conjugationCoaction]
  have hm := conjugationCoaction_mem T (T.coeff_coaction_mem (a i) (x i))
  change TensorProduct.lid k H ((PointDerivation.toForm k H (b j)).rTensor H
    (conjugationCoaction k H ((T.coaction (a i)).coeff (x i)))) ∈ _
  generalize conjugationCoaction k H ((T.coaction (a i)).coeff (x i)) = z at hm
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, w, hvw, d, hd, e, he, rfl⟩ := hz
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    by_cases hv : v = x j
    · subst hv
      rw [← hvw, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ he
    · rw [hb j v hv d hd, zero_smul]
      exact zero_mem _
  | zero => simp
  | add z z' _ _ hz hz' => rw [map_add, map_add]; exact add_mem hz hz'
  | smul r z _ hz => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hz

omit [AddCommGroup X] hb in
/-- A Hopf ideal `I` has the normal bundle of the basis vectors `s` if the other ones vanish on `I`
and its subgroup keeps their span. -/
theorem isNormalMatrix_of_hopfIdeal {I : Ideal H} [I.IsHopfIdeal k]
    (hcm : FDComod.IsComatrix (k := k) c) {m : ℕ} {s : Fin m → Fin n} (hs : Function.Injective s)
    (h : ∀ i ∉ Set.range s, ∀ j, Ideal.Quotient.mk I (antipode k (c (s j) i)) = 0)
    (hI : ∀ i ∉ Set.range s, ∀ f ∈ I, PointDerivation.toForm k H (b i) f = 0) :
    IsNormalMatrix (Bialgebra.Quotient.mkBialgHom (R := k) I) b c
      (fun i j ↦ Ideal.Quotient.mk I (antipode k (c (s j) (s i))))
      (Matrix.of fun i j ↦ if i = s j then 1 else 0) where
  adjointCoact_basis := hc
  isComatrix := hcm.transpose_antipode
  isComatrix_normal := by
    have hd := hcm.transpose_antipode
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · refine (CoalgHomClass.map_comp_comul_apply (Bialgebra.Quotient.mkBialgHom (R := k) I)
        _).symm.trans ?_
      rw [hd.1, map_sum]
      refine (Fintype.sum_of_injective s hs _ _ (fun a ha ↦ ?_) fun a ↦ rfl).symm
      rw [TensorProduct.map_tmul]
      exact (congrArg _ (h a ha j)).trans (TensorProduct.tmul_zero _ _)
    · refine (CoalgHomClass.counit_comp_apply (Bialgebra.Quotient.mkBialgHom (R := k) I) _).trans ?_
      rw [hd.2]
      simp [hs.eq_iff]
  isIntertwiner i j := by
    simp only [Matrix.of_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    by_cases hi : i ∈ Set.range s
    · obtain ⟨a, rfl⟩ := hi
      simp only [hs.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rfl
    · rw [Finset.sum_eq_zero fun a _ ↦ if_neg fun h ↦ hi ⟨a, h.symm⟩]
      exact h i hi j
  exists_mul_eq_one := ⟨Matrix.of fun i j ↦ if j = s i then 1 else 0, Matrix.ext fun i j ↦ by
    simp [Matrix.mul_apply, Matrix.one_apply, hs.eq_iff, eq_comm]⟩
  exists_eq_mulVec f hf := by
    refine ⟨fun j ↦ PointDerivation.toForm k H (b (s j)) f, funext fun i ↦ ?_⟩
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul]
    by_cases hi : i ∈ Set.range s
    · obtain ⟨a, rfl⟩ := hi
      simp [hs.eq_iff]
    · rw [Finset.sum_eq_zero fun a _ ↦ if_neg fun h ↦ hi ⟨a, h.symm⟩]
      exact hI i hi f (Ideal.Quotient.eq_zero_iff_mem.1 hf)

omit hb hc in
/-- The matrix of `Lie G / Lie P` for the homogeneous tangent vectors of negative degree. -/
def normalComatrix (T : CharacterAction k H X) (l : X →+ ℤ) (c : Fin n → Fin n → H) {m : ℕ}
    (s : Fin m → Fin n) (i j : Fin m) : H ⧸ attractorIdeal T l :=
  Ideal.Quotient.mk _ (antipode k (c (s j) (s i)))

/-- The coefficients of the adjoint representation of the attractor are triangular. -/
theorem mk_antipode_eq_zero {i j : Fin n} (hij : l (x j) < l (x i)) :
    Ideal.Quotient.mk (attractorIdeal T l) (antipode k (c j i)) = 0 :=
  mk_eq_zero_of_neg T l (antipode_mem_grading T (mem_grading_sub hb hc j i)) (by
    rw [map_sub]
    omega)

/-- **The normal bundle of an attractor** has the matrix of the homogeneous tangent vectors of
negative degree. -/
theorem isNormalMatrix_normalComatrix (hcm : FDComod.IsComatrix (k := k) c) {m : ℕ}
    {s : Fin m → Fin n} (hs : Function.Injective s) (hr : ∀ i, i ∈ Set.range s ↔ l (x i) < 0) :
    IsNormalMatrix (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l)) b c
      (normalComatrix T l c s) (Matrix.of fun i j ↦ if i = s j then 1 else 0) :=
  isNormalMatrix_of_hopfIdeal hc hcm hs
    (fun i hi j ↦ mk_antipode_eq_zero l hb hc (by
      have hi' : ¬ l (x i) < 0 := fun h ↦ hi ((hr i).2 h)
      have hj : l (x (s j)) < 0 := (hr _).1 ⟨j, rfl⟩
      omega))
    fun i hi f hf ↦ (mem_idealLie_attractorIdeal T l).2 (fun y hy a ha ↦ hb i y
      (by rintro rfl; exact hi ((hr i).2 hy)) a ha) f hf

end SatakeTheory.Parabolic

end
