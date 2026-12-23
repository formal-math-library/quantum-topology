import Canon.CategoryTheory.Monoidal.Fusion.Integral
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.Grothendieck.SimpleClassBasis
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# The two Frobenius–Perron dimensions agree in a fusion category

The library has two descriptions of the Frobenius–Perron dimension of an object `X` of a
monoidal linear category:

* `CategoryTheory.MonoidalCategory.frobeniusPerronDim k X`, the largest non-negative real
  eigenvalue of the matrix whose entry at two classes `Z`, `Y` of simple objects is the
  multiplicity of `Z` in `X ⊗ Y`, and
* `TensorCat.FPdim X`, the largest non-negative real eigenvalue of left multiplication by the
  class of `X` on the Grothendieck ring.

In a fusion category over an algebraically closed field they are the same number
(`TensorCat.frobeniusPerronDim_eq_FPdim`), and so are the two Frobenius–Perron dimensions of
the category (`TensorCat.frobeniusPerronDimCat_eq_FPdimCat`).  On the way:

* `Matrix.perronRoot_eq_of_pos_left_eigenvector`: the Perron root of a square matrix with
  non-negative entries which has a left eigenvector with positive entries is the eigenvalue
  of that eigenvector;
* `TensorCat.SimpleClass.exists_equiv_simpleClass`: the two types of isomorphism classes of
  simple objects are in bijection, compatibly with the chosen representatives;
* `TensorCat.multiplicity_eq_finrank`: the multiplicity of a simple object `Z` in `W` is the
  dimension of `Hom(Z, W)`;
* `TensorCat.FPdim_eq_sum_finrank_mul`: `FPdim W = ∑ a, dim Hom(a, W) * FPdim a`, the sum over
  the classes of simple objects;
* `TensorCat.isPointed_iff_isPointed`: the two notions of a pointed category agree.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

namespace Matrix

/-- The Perron root of a real square matrix `A` with non-negative entries which has a left
eigenvector `p` with positive entries, `∑ i, p i * A i j = r * p j`, is the eigenvalue `r`. -/
theorem perronRoot_eq_of_pos_left_eigenvector {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (p : ι → ℝ) (hp : ∀ i, 0 < p i) (r : ℝ)
    (h : ∀ j, ∑ i, p i * A i j = r * p j) : A.perronRoot = r := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr : 0 ≤ r := by
    have h0 : 0 ≤ r * p i₀ :=
      h i₀ ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hA i i₀)
    exact nonneg_of_mul_nonneg_left h0 (hp i₀)
  have hdet : (A - r • (1 : Matrix ι ι ℝ)).det = 0 := by
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨p, fun h0 => (hp i₀).ne' (congrFun h0 i₀), ?_⟩
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one]
    funext j
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero]
    exact h j
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨hr, v, hv, fun i => ?_⟩
    rw [finsum_eq_sum_of_fintype]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hAv
    have hi := congrFun hAv i
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hi
    exact hi
  · rintro s ⟨hs0, u, hu, hs⟩
    have key : s * ∑ i, p i * |u i| ≤ r * ∑ i, p i * |u i| := by
      calc s * ∑ i, p i * |u i| = ∑ i, p i * |∑ j, A i j * u j| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi := hs i
            rw [finsum_eq_sum_of_fintype] at hi
            rw [hi, abs_mul, abs_of_nonneg hs0]
            ring
        _ ≤ ∑ i, p i * ∑ j, A i j * |u j| := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i).le
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (hA i j)]
        _ = ∑ j, (∑ i, p i * A i j) * |u j| := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        _ = r * ∑ j, p j * |u j| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [h j]
            ring
    have hpos : 0 < ∑ i, p i * |u i| := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i).le (abs_nonneg _))
        ⟨i, Finset.mem_univ i, mul_pos (hp i) (abs_pos.mpr hi)⟩
    exact le_of_mul_le_mul_right key hpos

end Matrix

namespace TensorCat

section Classes

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The two types of isomorphism classes of simple objects, the classes of objects whose
representative is simple and the quotient of the simple objects, are in bijection, and the
chosen representatives of two classes which correspond are isomorphic. -/
theorem SimpleClass.exists_equiv_simpleClass :
    ∃ e : CategoryTheory.SimpleClass C ≃ SimpleClass C,
      ∀ i : CategoryTheory.SimpleClass C, Nonempty ((e i).out ≅ i.1.out) := by
  have hout : ∀ X : C, Nonempty ((Quotient.mk (isIsomorphicSetoid C) X).out ≅ X) := fun X =>
    Quotient.mk_out (s := isIsomorphicSetoid C) X
  have hs : ∀ a : SimpleClass C, Simple (Quotient.mk (isIsomorphicSetoid C) a.out).out :=
    fun a => Simple.of_iso (hout a.out).some
  refine ⟨⟨fun i => @SimpleClass.mk C _ _ i.1.out i.2,
    fun a => ⟨Quotient.mk (isIsomorphicSetoid C) a.out, hs a⟩, fun i => ?_, fun a => ?_⟩,
    fun i => ?_⟩
  · have := i.2
    refine Subtype.ext ?_
    calc Quotient.mk (isIsomorphicSetoid C) (SimpleClass.mk i.1.out).out
        = Quotient.mk (isIsomorphicSetoid C) i.1.out :=
          Quotient.sound (SimpleClass.nonempty_out_mk_iso i.1.out)
      _ = i.1 := Quotient.out_eq _
  · have := hs a
    change SimpleClass.mk (Quotient.mk (isIsomorphicSetoid C) a.out).out = a
    conv_rhs => rw [← SimpleClass.mk_out a]
    exact (SimpleClass.mk_eq_mk_iff _ _).mpr (hout a.out)
  · have := i.2
    exact SimpleClass.nonempty_out_mk_iso i.1.out

end Classes

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- In a fusion category over an algebraically closed field, the multiplicity of a simple
object `Z` in an object `W`, the quotient of the dimension of `Hom(Z, W)` by that of `End Z`,
is the dimension of `Hom(Z, W)`. -/
theorem multiplicity_eq_finrank (Z W : C) [Simple Z] :
    Linear.multiplicity k Z W = finrank k (Z ⟶ W) := by
  have h1 : finrank k (Z ⟶ Z) = 1 :=
    (finrank_eq_one_iff_of_nonzero' (𝟙 Z) (id_nonzero Z)).mpr fun f => by
      obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k Z inferInstance f
      exact ⟨c, hc.symm⟩
  rw [Linear.multiplicity, h1, Nat.div_one]

/-- In a fusion category over an algebraically closed field, the Frobenius–Perron dimension
of an object `W` is the sum over the classes `a` of simple objects of
`dim Hom(a, W) * FPdim a`. -/
theorem FPdim_eq_sum_finrank_mul [Fintype (SimpleClass C)] (W : C) :
    FPdim W = ∑ a : SimpleClass C, (finrank k (a.out ⟶ W) : ℝ) * FPdim a.out := by
  obtain ⟨χ, hχ⟩ := FrobeniusPerron.exists_ringHom_eq_FPdim k (C := C)
  rw [← hχ W, GrothendieckRing.mk_eq_sum_finrank_smul k W, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul, hχ, zsmul_eq_mul, Int.cast_natCast]

/-- **The two Frobenius–Perron dimensions of an object agree.** In a fusion category over an
algebraically closed field, the largest non-negative eigenvalue of the matrix of the
multiplicities of the simple objects in the products `X ⊗ Y`, with `Y` simple, is the
Frobenius–Perron dimension of `X` read off from the Grothendieck ring. -/
theorem frobeniusPerronDim_eq_FPdim (X : C) :
    MonoidalCategory.frobeniusPerronDim k X = FPdim X := by
  classical
  obtain ⟨e, he⟩ := SimpleClass.exists_equiv_simpleClass (C := C)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  have : Fintype (CategoryTheory.SimpleClass C) := Fintype.ofEquiv _ e.symm
  have : Nonempty (CategoryTheory.SimpleClass C) := ⟨e.symm (SimpleClass.unit k C)⟩
  refine Matrix.perronRoot_eq_of_pos_left_eigenvector _ (fun _ _ => Nat.cast_nonneg _)
    (fun i => FPdim i.1.out) (fun i => ?_) _ (fun j => ?_)
  · have := i.2
    exact lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k _ (Simple.not_isZero _))
  · rw [← FrobeniusPerron.FPdim_tensor k, FPdim_eq_sum_finrank_mul k (X ⊗ j.1.out),
      ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := i.2
    obtain ⟨f⟩ := he i
    rw [multiplicity_eq_finrank, FrobeniusPerron.FPdim_eq_of_iso f,
      (Linear.homCongr k f (Iso.refl _)).finrank_eq, mul_comm]

/-- **The two Frobenius–Perron dimensions of a fusion category agree**: over an
algebraically closed field, the sums of the squares of the two Frobenius–Perron dimensions
of the simple objects, over the two types of classes of simple objects, are equal. -/
theorem frobeniusPerronDimCat_eq_FPdimCat :
    MonoidalCategory.frobeniusPerronDimCat k C = FPdimCat k C := by
  obtain ⟨e, he⟩ := SimpleClass.exists_equiv_simpleClass (C := C)
  rw [MonoidalCategory.frobeniusPerronDimCat, FPdimCat,
    ← finsum_comp_equiv e (f := fun a : SimpleClass C => FPdim a.out ^ 2)]
  refine finsum_congr fun i => ?_
  obtain ⟨f⟩ := he i
  rw [frobeniusPerronDim_eq_FPdim, FrobeniusPerron.FPdim_eq_of_iso f]

end Fusion

section Pointed

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The two notions of a pointed category agree: every simple object has an inverse for the
tensor product up to isomorphism exactly when every simple object has a right dual with
invertible evaluation and coevaluation. -/
theorem isPointed_iff_isPointed : MonoidalCategory.IsPointed C ↔ IsPointed C :=
  forall₂_congr fun X _ => (exists_exactPairing_isIso_iff X).symm

end Pointed

end TensorCat
