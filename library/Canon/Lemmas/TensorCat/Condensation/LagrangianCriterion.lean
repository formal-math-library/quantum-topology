/-
The global dimension of local modules and the criterion for a Lagrangian algebra.
-/
import Canon.Lemmas.TensorCat.Condensation.CentreDecomposition
import Canon.Lemmas.TensorCat.DeligneGlobalDim
import Canon.Lemmas.TensorCat.GlobalDimCenter
import Canon.Lemmas.TensorCat.GlobalDimOne
import Canon.Lemmas.TensorCat.RightModBridge.Equivalence

/-!
# Lagrangian algebras and the global dimension of the local modules

Let `A` be a condensable algebra of a non-degenerate braided fusion category `C` over an
algebraically closed field of characteristic zero, and let `dim A = dim C / dim C_A`.

* `TensorCat.globalDim_mul_localMod_eq_sq`: `dim C * dim C_A^loc = (dim C_A)²`, from the
  decomposition of the centre of `C_A` (Davydov–Müger–Nikshych–Ostrik, Corollary 3.32, with
  global dimensions).
* `TensorCat.globalDim_localMod_eq_div_sq`: `dim C_A^loc = dim C / (dim A)²`.
* `TensorCat.sq_div_eq_globalDim_iff_isBraidedEquivalent`: `(dim A)² = dim C` exactly when the
  local modules are braided equivalent to vector spaces.
* `TensorCat.sq_div_eq_globalDim_iff_forall_iso_biproduct`: and exactly when every local module is
  a finite direct sum of copies of `A`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

/-- The global dimension of a fusion category over an algebraically closed field of characteristic
zero is not zero. -/
theorem globalDim_ne_zero_of_charZero (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [IsFusion k C] : globalDim k C ≠ 0 := fun h => by
  obtain ⟨r, hr, hr'⟩ := isTotallyPositive_globalDim k C 0
    (by rw [h, minpoly.zero, Polynomial.aeval_X])
  rw [eq_comm, Complex.ofReal_eq_zero] at hr'
  exact hr.ne' hr'

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C]
  {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

section Dimension

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] [Linear k C] [MonoidalLinear k C]
  [IsFusion k C] [RightRigidCategory (RightMod A)] [RightRigidCategory (LocalMod A)]

/-- For a condensable algebra `A` of a non-degenerate braided fusion category `C`, the global
dimension of `C` times that of the local modules is the square of that of all right modules. -/
theorem globalDim_mul_localMod_eq_sq (hC : HasTrivialMugerCenter C) (hA : IsCondensable k A) :
    globalDim k C * globalDim k (LocalMod A) = globalDim k (RightMod A) ^ 2 := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  have hR : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  have : IsFusion k (LocalMod A) := LocalMod.isFusion_of_isNondegenerate k hC hA
  have hZ : IsFusion k (DrinfeldCenter (RightMod A)) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  let _ : RigidCategory (DrinfeldCenter (RightMod A)) :=
    IsMultitensor.rigidCategory k (DrinfeldCenter (RightMod A))
  obtain ⟨T, hTm, hT, -⟩ := exists_centreDecomposition_of_isTensorEquivalent k A hC hA
    (RightMod.isTensorEquivalent_projMod k A hA.2.1) (DrinfeldCenter.isInherited k (RightMod A))
  rw [← globalDim_drinfeldCenter_eq_sq k (RightMod A),
    globalDim_eq_mul_of_isDeligneProduct hT]

/-- The global dimension of the local modules is `dim C / (dim A)²`, where
`dim A = dim C / dim C_A`. -/
theorem globalDim_localMod_eq_div_sq (hC : HasTrivialMugerCenter C) (hA : IsCondensable k A) :
    globalDim k (LocalMod A) =
      globalDim k C / (globalDim k C / globalDim k (RightMod A)) ^ 2 := by
  have hR : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  have h0 := globalDim_ne_zero_of_charZero k C
  have h1 := globalDim_ne_zero_of_charZero k (RightMod A)
  field_simp
  linear_combination globalDim_mul_localMod_eq_sq k hC hA

/-- `(dim A)² = dim C` exactly when the local modules have global dimension `1`. -/
theorem sq_div_eq_globalDim_iff (hC : HasTrivialMugerCenter C) (hA : IsCondensable k A) :
    (globalDim k C / globalDim k (RightMod A)) ^ 2 = globalDim k C ↔
      globalDim k (LocalMod A) = 1 := by
  have hR : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  have h0 := globalDim_ne_zero_of_charZero k C
  have h1 := globalDim_ne_zero_of_charZero k (RightMod A)
  rw [globalDim_localMod_eq_div_sq k hC hA,
    div_eq_one_iff_eq (pow_ne_zero 2 (div_ne_zero h0 h1)), eq_comm]

/-- `(dim A)² = dim C` exactly when every simple local module is isomorphic to `A`. -/
theorem sq_div_eq_globalDim_iff_forall_iso_unit (hC : HasTrivialMugerCenter C)
    (hA : IsCondensable k A) :
    (globalDim k C / globalDim k (RightMod A)) ^ 2 = globalDim k C ↔
      ∀ M : LocalMod A, Simple M → Nonempty (M ≅ 𝟙_ (LocalMod A)) := by
  have : IsFusion k (LocalMod A) := LocalMod.isFusion_of_isNondegenerate k hC hA
  rw [sq_div_eq_globalDim_iff k hC hA, globalDim_eq_one_iff_forall_iso_unit k]

/-- `(dim A)² = dim C` exactly when every local module is a finite direct sum of copies of
`A`. -/
theorem sq_div_eq_globalDim_iff_forall_iso_biproduct (hC : HasTrivialMugerCenter C)
    (hA : IsCondensable k A) :
    (globalDim k C / globalDim k (RightMod A)) ^ 2 = globalDim k C ↔
      ∀ M : LocalMod A, ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ (LocalMod A)),
        Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt) := by
  have hL : IsFusion k (LocalMod A) := LocalMod.isFusion_of_isNondegenerate k hC hA
  rw [sq_div_eq_globalDim_iff_forall_iso_unit k hC hA]
  constructor
  · intro h M
    obtain ⟨n, S, b, hS, ⟨hb⟩, hφ⟩ := exists_bicone_simple k M
    have e : ∀ j, S j ≅ 𝟙_ (LocalMod A) := fun j => (h (S j) (hS j)).some
    refine ⟨n, ⟨b.pt, fun j => b.π j ≫ (e j).hom, fun j => (e j).inv ≫ b.ι j, fun i j => ?_⟩,
      ⟨isBilimitOfTotal _ ?_⟩, hφ⟩
    · by_cases hij : i = j
      · subst hij
        simp
      · rw [dif_neg hij]
        simp [reassoc_of% (bicone_ι_π_ne b hij)]
    · simpa using IsBilimit.total hb
  · intro h M hM
    obtain ⟨n, b, ⟨hb⟩, ⟨φ⟩⟩ := h M
    by_contra hne
    apply id_nonzero M
    have hz : ∀ j, φ.hom ≫ b.π j = 0 := fun j => by
      by_contra hj
      have : Simple (𝟙_ (LocalMod A)) := IsFusion.simple_unit k (LocalMod A)
      have := IsLocallyFinite.hasKernels k (LocalMod A)
      have := isIso_of_hom_simple hj
      exact hne ⟨asIso (φ.hom ≫ b.π j)⟩
    calc 𝟙 M = φ.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ φ.inv := by rw [IsBilimit.total hb]; simp
      _ = 0 := by simp [Preadditive.sum_comp, Preadditive.comp_sum, reassoc_of% hz]

end Dimension

section Vec

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] [Linear k C] [MonoidalLinear k C]
  [IsFusion k C] [RightRigidCategory (RightMod A)] [RightRigidCategory (LocalMod A)]

/-- `(dim A)² = dim C` exactly when the local modules are braided equivalent to the category of
finite-dimensional vector spaces. -/
theorem sq_div_eq_globalDim_iff_isBraidedEquivalent (hC : HasTrivialMugerCenter C)
    (hA : IsCondensable k A) :
    (globalDim k C / globalDim k (RightMod A)) ^ 2 = globalDim k C ↔
      IsBraidedEquivalent k (LocalMod A) (FGModuleCat.{v} k) := by
  have : IsFusion k (LocalMod A) := LocalMod.isFusion_of_isNondegenerate k hC hA
  rw [sq_div_eq_globalDim_iff k hC hA, isBraidedEquivalent_fgModuleCat_iff_globalDim_eq_one k]

end Vec

end TensorCat
