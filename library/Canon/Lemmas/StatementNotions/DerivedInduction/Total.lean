/-
The total complex of a bicomplex of modules, on elements.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.TotalComplex

/-!
# The total complex of a bicomplex of modules

## Main definitions

* `StatementNotions.DerivedInduction.tot K`: the total complex of `K`.
* `StatementNotions.DerivedInduction.part K q s n`: the inclusion of the part of bidegree `(q, s)`.
-/

open CategoryTheory

universe u

noncomputable section

namespace StatementNotions.DerivedInduction

variable {R : Type u} [CommRing R] (K : ChainComplex (ChainComplex (ModuleCat.{u} R) ℕ) ℕ)

/-- The total complex of a bicomplex in non-negative degrees. -/
def tot : ChainComplex (ModuleCat.{u} R) ℕ :=
  HomologicalComplex₂.total K (ComplexShape.down ℕ)

/-- The inclusion of the part of bidegree `(q, s)`, zero outside the degree `q + s`. -/
def part (q s n : ℕ) : (K.X q).X s →ₗ[R] (tot K).X n :=
  (HomologicalComplex₂.ιTotalOrZero K (ComplexShape.down ℕ) q s n).hom

theorem part_eq_zero {q s n : ℕ} (h : q + s ≠ n) : part K q s n = 0 :=
  congrArg ModuleCat.Hom.hom (HomologicalComplex₂.ιTotalOrZero_eq_zero K _ q s n h)

variable {K}

/-- Linear maps out of the total complex agree if they do on each part. -/
theorem tot_ext {n : ℕ} {A : Type u} [AddCommGroup A] [Module R A] {f g : (tot K).X n →ₗ[R] A}
    (h : ∀ q s, q + s = n → ∀ y, f (part K q s n y) = g (part K q s n y)) : f = g := by
  have key : ModuleCat.ofHom f = ModuleCat.ofHom g :=
    HomologicalComplex₂.total.hom_ext _ fun q s hq => ModuleCat.hom_ext (LinearMap.ext fun y => by
      have := h q s hq y
      unfold part at this
      rw [HomologicalComplex₂.ιTotalOrZero_eq K (ComplexShape.down ℕ) q s n hq] at this
      exact this)
  exact congrArg ModuleCat.Hom.hom key

/-- The linear map out of the total complex with given parts. -/
def totLift {n : ℕ} {A : Type u} [AddCommGroup A] [Module R A]
    (f : ∀ q s, (K.X q).X s →ₗ[R] A) : (tot K).X n →ₗ[R] A :=
  (HomologicalComplex₂.totalDesc K (c₁₂ := ComplexShape.down ℕ) (A := ModuleCat.of R A)
    fun q s _ => ModuleCat.ofHom (f q s)).hom

theorem totLift_part {n : ℕ} {A : Type u} [AddCommGroup A] [Module R A]
    (f : ∀ q s, (K.X q).X s →ₗ[R] A) {q s : ℕ} (h : q + s = n) (y : (K.X q).X s) :
    totLift f (part K q s n y) = f q s y := by
  unfold part
  rw [HomologicalComplex₂.ιTotalOrZero_eq K (ComplexShape.down ℕ) q s n h]
  exact congr(ModuleCat.Hom.hom $(HomologicalComplex₂.ι_totalDesc K (c₁₂ := ComplexShape.down ℕ)
    (A := ModuleCat.of R A) (fun q s _ => ModuleCat.ofHom (f q s)) q s h) y)

/-- The differential of the total complex on one part. -/
theorem d_part {q s n : ℕ} (h : q + s = n) (y : (K.X q).X s) :
    ((tot K).d n (n - 1)).hom (part K q s n y) =
      part K (q - 1) s (n - 1) (((K.d q (q - 1)).f s).hom y) +
        (-1 : R) ^ q • part K q (s - 1) (n - 1) (((K.X q).d s (s - 1)).hom y) := by
  rcases n with _ | n
  · obtain ⟨rfl, rfl⟩ : q = 0 ∧ s = 0 := by omega
    rw [(tot K).shape 0 (0 - 1) (by simp), (K.X 0).shape 0 (0 - 1) (by simp),
      K.shape 0 (0 - 1) (by simp)]
    exact ((congrArg₂ (· + ·) (map_zero _) ((congrArg _ (map_zero _)).trans (smul_zero _))).trans
      (add_zero _)).symm
  have e := HomologicalComplex₂.ιTotalOrZero_eq K (ComplexShape.down ℕ) q s (n + 1) h
  have key : HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) q s (n + 1) h ≫
      (tot K).d (n + 1) n =
      (K.d q (q - 1)).f s ≫
          HomologicalComplex₂.ιTotalOrZero K (ComplexShape.down ℕ) (q - 1) s n +
        ((-1 : ℤ) ^ q) • ((K.X q).d s (s - 1) ≫
          HomologicalComplex₂.ιTotalOrZero K (ComplexShape.down ℕ) q (s - 1) n) := by
    refine (Preadditive.comp_add _ _ _ _ (HomologicalComplex₂.D₁ K (ComplexShape.down ℕ) (n + 1) n)
      (HomologicalComplex₂.D₂ K (ComplexShape.down ℕ) (n + 1) n)).trans ?_
    rw [HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
    congr 1
    · rcases q with _ | q
      · rw [HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), K.shape 0 (0 - 1) (by simp)]
        simp
      · rw [HomologicalComplex₂.d₁_eq' _ _ (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl)]
        exact one_smul _ _
    · rcases s with _ | s
      · rw [HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), (K.X q).shape 0 (0 - 1) (by simp)]
        simp
      · rw [HomologicalComplex₂.d₂_eq' _ _ _ (show (ComplexShape.down ℕ).Rel (s + 1) s from rfl)]
        show ((-1 : ℤˣ) ^ q) • _ = _
        rw [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        rfl
  unfold part
  rw [e]
  refine congr(ModuleCat.Hom.hom $key y).trans ?_
  rw [ModuleCat.hom_add, ModuleCat.hom_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
    ← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

variable {K' : ChainComplex (ChainComplex (ModuleCat.{u} R) ℕ) ℕ} (f : K ⟶ K')

/-- The map of total complexes of a map of bicomplexes. -/
def mapTot : tot K ⟶ tot K' :=
  HomologicalComplex₂.total.map f _

theorem mapTot_part (q s n : ℕ) (y : (K.X q).X s) :
    ((mapTot f).f n).hom (part K q s n y) = part K' q s n (((f.f q).f s).hom y) :=
  congr(ModuleCat.Hom.hom $(HomologicalComplex₂.ιTotalOrZero_map _ _ f (ComplexShape.down ℕ) q s n)
    y)

end StatementNotions.DerivedInduction
