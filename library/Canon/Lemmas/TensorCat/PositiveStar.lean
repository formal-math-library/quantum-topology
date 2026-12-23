/-
A positive conjugate-linear involution on a semisimple category with a positive trace.
-/
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.TensorCat.FreeMod.Spherical
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Positive involutions from positive traces

Let every object of a `ℂ`-linear category be a finite direct sum of members of a Hom-orthogonal
family with scalar endomorphisms, and let `tr` be a cyclic family of linear forms on the
endomorphisms that is positive on the identities of the members.  A morphism then is a family of
matrices, one for each member, and the conjugate transposes give a conjugate-linear involution
`⋆` reversing composition for which `(f, h) ↦ tr (f ≫ h⋆)` is Hermitian and positive
definite.

## Main results

* `CategoryTheory.Semisimple.exists_positiveStar`: the involution and its forms.
* `TensorCat.IsPositiveTwist.exists_positiveStar`: the case of the trace of a positive ribbon
  structure.
-/

open scoped ComplexConjugate

universe w v u

namespace CategoryTheory.Semisimple

namespace Decomposition

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {I : Type w} [DecidableEq I] {X : I → C} {Z W V : C}
  (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))

/-- The matrix of a morphism between decomposed objects at the summands of type `i`. -/
noncomputable def block (D : Decomposition X Z) (D' : Decomposition X W) (f : Z ⟶ W) (i : I) :
    Matrix {j : Fin D'.n // D'.idx j = i} {j : Fin D.n // D.idx j = i} k :=
  fun t s => scalar hs i (D.incl i s ≫ f ≫ D'.proj i t)

/-- The morphism between decomposed objects with given matrices. -/
noncomputable def ofBlock [Fintype I] (D : Decomposition X Z) (D' : Decomposition X W)
    (M : ∀ i, Matrix {j : Fin D'.n // D'.idx j = i} {j : Fin D.n // D.idx j = i} k) : Z ⟶ W :=
  ∑ i, ∑ s, ∑ t, M i t s • (D.proj i s ≫ D'.incl i t)

variable (D : Decomposition X Z) (D' : Decomposition X W) (D'' : Decomposition X V)

/-- A morphism out of `X i` is the combination of the inclusions given by its scalars. -/
theorem sum_scalar_smul_incl (o : HomOrthogonal X) (i : I) (g : X i ⟶ Z) :
    ∑ t, scalar hs i (g ≫ D.proj i t) • D.incl i t = g := by
  conv_rhs => rw [← D.sum_comp_proj_comp_incl o i g]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [← scalar_smul_id hs i (g ≫ D.proj i t)]
  rw [Linear.smul_comp, Category.id_comp]

/-- A morphism is determined by its matrices. -/
theorem ofBlock_block [Fintype I] (o : HomOrthogonal X) (f : Z ⟶ W) :
    ofBlock D D' (block hs D D' f) = f := by
  conv_rhs => rw [← Category.id_comp f, ← D.sum_proj_incl]
  rw [ofBlock, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs =>
    rw [Category.assoc, ← D'.sum_scalar_smul_incl hs o i (D.incl i s ≫ f), Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Linear.comp_smul, block, Category.assoc]

/-- The matrices of the morphism with given matrices. -/
theorem block_ofBlock [Fintype I] (o : HomOrthogonal X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (M : ∀ i, Matrix {j : Fin D'.n // D'.idx j = i} {j : Fin D.n // D.idx j = i} k) :
    block hs D D' (ofBlock D D' M) = M := by
  funext i
  ext t s
  refine scalar_eq hs (h0 i) ?_
  simp only [ofBlock, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul, Category.assoc]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single s, Finset.sum_eq_single t]
  · rw [← Category.assoc (D.incl i s), D.incl_proj, D'.incl_proj, if_pos rfl, if_pos rfl,
      Category.id_comp]
  · intro t' _ ht
    rw [D'.incl_proj, if_neg ht]
    simp
  · simp
  · intro s' _ hs'
    refine Finset.sum_eq_zero fun t' _ => ?_
    rw [← Category.assoc (D.incl i s), D.incl_proj, if_neg (Ne.symm hs')]
    simp
  · simp
  · intro i' _ hi
    refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun t' _ => ?_
    rw [← Category.assoc (D.incl i s), o.eq_zero (Ne.symm hi) (D.incl i s ≫ D.proj i' s')]
    simp
  · simp

/-- The matrices of a composite are the products of the matrices. -/
theorem block_comp (o : HomOrthogonal X) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (f : Z ⟶ W) (g : W ⟶ V)
    (i : I) : block hs D D'' (f ≫ g) i = block hs D' D'' g i * block hs D D' f i := by
  ext t s
  refine scalar_eq hs (h0 i) ?_
  conv_lhs =>
    rw [← Category.assoc, ← Category.assoc,
      ← D'.sum_scalar_smul_incl hs o i (D.incl i s ≫ f)]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, Matrix.mul_apply, block,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_comm, mul_smul, scalar_smul_id]

omit [DecidableEq I] in
/-- The matrices are additive. -/
theorem block_add (h0 : ∀ i, 𝟙 (X i) ≠ 0) (f g : Z ⟶ W) :
    block hs D D' (f + g) = block hs D D' f + block hs D D' g := by
  funext i
  ext t s
  simp [block, scalar_add hs (h0 i)]

omit [DecidableEq I] in
/-- The matrices are homogeneous. -/
theorem block_smul (h0 : ∀ i, 𝟙 (X i) ≠ 0) (c : k) (f : Z ⟶ W) :
    block hs D D' (c • f) = c • block hs D D' f := by
  funext i
  ext t s
  simp [block, scalar_smul hs (h0 i)]

end Decomposition

open Matrix Decomposition in
/-- **Positive involutions from positive traces.** In a `ℂ`-linear category in which every object
is a finite direct sum of members of a Hom-orthogonal family `X` with scalar endomorphisms, a
cyclic family of linear forms `tr` that is positive on the identities of the members has a
conjugate-linear involution `st` reversing composition whose forms `tr (f ≫ st h)` are Hermitian
and positive definite. -/
theorem exists_positiveStar {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    {I : Type w} [Fintype I] {X : I → C} (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : ℂ, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hdec : ∀ Z, Nonempty (Decomposition X Z)) (tr : ∀ A : C, (A ⟶ A) →ₗ[ℂ] ℂ)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hpos : ∀ i, ∃ r : ℝ, 0 < r ∧ tr (X i) (𝟙 (X i)) = r) :
    ∃ st : ∀ ⦃Z W : C⦄, (Z ⟶ W) →ₛₗ[starRingEnd ℂ] (W ⟶ Z),
      (∀ ⦃Z W : C⦄ (f : Z ⟶ W), st (st f) = f) ∧
      (∀ ⦃Z W V : C⦄ (f : Z ⟶ W) (g : W ⟶ V), st (f ≫ g) = st g ≫ st f) ∧
      (∀ ⦃Z W : C⦄ (f h : Z ⟶ W), conj (tr Z (f ≫ st h)) = tr Z (h ≫ st f)) ∧
      ∀ ⦃Z W : C⦄ (f : Z ⟶ W),
        f ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr Z (f ≫ st f) = r := by
  classical
  choose r hr htr using hpos
  let D : ∀ Z, Decomposition X Z := fun Z => (hdec Z).some
  have ext' : ∀ {Z W : C} {f g : Z ⟶ W},
      block hs (D Z) (D W) f = block hs (D Z) (D W) g → f = g := fun {Z W f g} h => by
    rw [← ofBlock_block hs (D Z) (D W) o f, h, ofBlock_block hs (D Z) (D W) o g]
  let st : ∀ ⦃Z W : C⦄, (Z ⟶ W) →ₛₗ[starRingEnd ℂ] (W ⟶ Z) := fun Z W =>
    { toFun := fun f => ofBlock (D W) (D Z) fun i => (block hs (D Z) (D W) f i)ᴴ
      map_add' := fun f g => ext' (by
        simp only [block_add _ _ _ h0, block_ofBlock _ _ _ o h0]
        funext i
        simp)
      map_smul' := fun c f => ext' (by
        simp only [block_smul _ _ _ h0, block_ofBlock _ _ _ o h0]
        funext i
        simp [Matrix.conjTranspose_smul]) }
  have hst : ∀ {Z W : C} (f : Z ⟶ W) (i : I),
      block hs (D W) (D Z) (st f) i = (block hs (D Z) (D W) f i)ᴴ := fun {Z W} f i =>
    congrFun (block_ofBlock hs (D W) (D Z) o h0 _) i
  have htrace : ∀ {Z W : C} (f h : Z ⟶ W), tr Z (f ≫ st h) = ∑ i, (r i : ℂ) *
      Matrix.trace ((block hs (D Z) (D W) h i)ᴴ * block hs (D Z) (D W) f i) := by
    intro Z W f h
    rw [(D Z).trace_eq_sum_trace_rightComp o hs h0 tr hcyc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [htr, (D Z).trace_rightComp o hs h0, ← hst h i, ← block_comp hs (D Z) (D W) (D Z) o h0]
    rfl
  refine ⟨st, fun Z W f => ext' (funext fun i => ?_),
    fun Z W V f g => ext' (funext fun i => ?_), fun Z W f h => ?_, fun Z W f hf => ?_⟩
  · rw [hst, hst, conjTranspose_conjTranspose]
  · rw [hst, block_comp hs (D V) (D W) (D Z) o h0, block_comp hs (D Z) (D W) (D V) o h0, hst,
      hst, conjTranspose_mul]
  · rw [htrace, htrace, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Complex.conj_ofReal, starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose]
  · let q : I → ℝ := fun i => ∑ t, ∑ s, Complex.normSq (block hs (D Z) (D W) f i t s)
    have hq : ∀ i,
        Matrix.trace ((block hs (D Z) (D W) f i)ᴴ * block hs (D Z) (D W) f i) = q i := by
      intro i
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, q]
      rw [Finset.sum_comm]
      simp [Complex.normSq_eq_conj_mul_self]
    refine ⟨∑ i, r i * q i, Finset.sum_pos' (fun i _ => mul_nonneg (hr i).le
      (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun s _ => Complex.normSq_nonneg _)) ?_, ?_⟩
    · by_contra hne
      push Not at hne
      refine hf (ext' (funext fun i => ?_))
      have h1 : q i = 0 := le_antisymm
        (nonpos_of_mul_nonpos_right (hne i (Finset.mem_univ i)) (hr i))
        (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun s _ => Complex.normSq_nonneg _)
      ext t s
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
        Finset.sum_nonneg fun s _ => Complex.normSq_nonneg _).1 h1 t (Finset.mem_univ t)
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
        Complex.normSq_nonneg _).1 h2 s (Finset.mem_univ s)
      rw [Complex.normSq_eq_zero.1 h3]
      simp [block, scalar_zero hs (h0 i)]
    · rw [htrace, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hq, Complex.ofReal_mul]

end CategoryTheory.Semisimple

namespace TensorCat

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory

/-- A positive ribbon structure on a fusion category over `ℂ` has a conjugate-linear involution
reversing composition whose forms `Tr (f ≫ h⋆)` are Hermitian and positive definite. -/
theorem IsPositiveTwist.exists_positiveStar {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsPositiveTwist (RingHom.id ℂ) θ) :
    ∃ st : ∀ ⦃X Y : C⦄, (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X),
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y), st (st f) = f) ∧
      (∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), st (f ≫ g) = st g ≫ st f) ∧
      (∀ ⦃X Y : C⦄ (f g : X ⟶ Y), conj (endScalar ℂ (ribbonTrace θ (f ≫ st g))) =
        endScalar ℂ (ribbonTrace θ (g ≫ st f))) ∧
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ≠ 0 →
        ∃ r : ℝ, 0 < r ∧ endScalar ℂ (ribbonTrace θ (f ≫ st f)) = r := by
  have hF : IsFusion ℂ C := h.1.1
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨tr, htr, hcyc, -, -, -⟩ := exists_cyclicTrace_of_isPremodular ℂ θ h.1
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := C)
  obtain ⟨st, h1, h2, h3, h4⟩ := CategoryTheory.Semisimple.exists_positiveStar
    (X := fun c : SimpleClass C => c.out) SimpleClass.homOrthogonal_out
    (fun c f => (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ c.out) f).imp
      fun _ e => e.symm)
    SimpleClass.id_out_ne_zero (nonempty_decomposition_out ℂ) tr hcyc
    (fun c => by simpa [htr, ribbonScalarDim, ribbonDim] using h.2 c)
  exact ⟨st, h1, h2, fun X Y f g => by simpa only [htr] using h3 f g,
    fun X Y f hf => by simpa only [htr] using h4 f hf⟩

end TensorCat
