/-
The elements along slopes in the skein algebra of the torus under mapping classes.
-/
import Canon.Homfly.TorusSkein
import Canon.Lemmas.EllipticHall.Lattice
import Canon.Lemmas.Homfly.FramedSkein.CoreBand
import Canon.Lemmas.Homfly.FramedSkein.ShearIsotopy
import Canon.Lemmas.Homfly.FramedSkein.StackedSlopes
import Canon.Lemmas.SkeinStructure.Interface.SlopePowerSum
import Canon.Lemmas.SkeinStructure.Interface.TorusMaps
import Canon.Lemmas.SkeinStructure.SlopeRelations.PowerSumTwo

/-!
# Mapping classes and the elements `P_x`

A matrix of `SL₂(ℤ)` acts on the skein algebra of the thickened torus by an algebra automorphism,
and carries the element `P_x` to `P_(γ x)`; the column vector `γ x` is `EllipticHall.moveVec γ x`.

## Main definitions

* `SkeinStructure.mappingClassAlgEquiv a z δ γ`: the automorphism induced by `γ`.

## Main statements

* `SkeinStructure.exists_specialLinearGroup_firstColumn`: every primitive vector is `γ (1, 0)`.
* `SkeinStructure.existsUnique_isSlopePowerSum`: a non-zero vector has exactly one `P_x`.
* `SkeinStructure.isSlopePowerSum_eq_slopeBand`: for primitive `x` it is the curve of class `x`.
* `SkeinStructure.mappingClassAlgEquiv_slopePowerSum`: the automorphism takes `P_x` to `P_(γ x)`.
-/

noncomputable section

namespace SkeinStructure

open scoped Manifold ContDiff
open Matrix Homfly Homfly.TorusAlgebra Homfly.TorusPlacement Skein
open Braid Braid.ClosedBraid
open EllipticHall (moveVec)

/-- Two vectors of determinant `1` are the images of the axes under one matrix. -/
theorem exists_specialLinearGroup_columns {x y : ℤ × ℤ} (h : x.1 * y.2 - x.2 * y.1 = 1) :
    ∃ γ : SpecialLinearGroup (Fin 2) ℤ, moveVec γ (1, 0) = x ∧ moveVec γ (0, 1) = y := by
  refine ⟨⟨!![x.1, y.1; x.2, y.2], ?_⟩, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]; linear_combination h
  all_goals simp [moveVec]

/-- Every primitive vector is the image of the first axis under a matrix. -/
theorem exists_specialLinearGroup_firstColumn {x : ℤ × ℤ} (h : IsCoprime x.1 x.2) :
    ∃ γ : SpecialLinearGroup (Fin 2) ℤ, moveVec γ (1, 0) = x := by
  obtain ⟨u, w, huw⟩ := h
  obtain ⟨γ, hγ, -⟩ :=
    exists_specialLinearGroup_columns (x := x) (y := (-w, u)) (by linear_combination huw)
  exact ⟨γ, hγ⟩

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The thickened monomial maps compose as matrices. -/
theorem thickMatrix_mul (γ γ' : SpecialLinearGroup (Fin 2) ℤ) (p : (Circle × Circle) × ℝ) :
    thickMatrix (γ * γ') p = thickMatrix γ (thickMatrix γ' p) := by
  simp only [thickMatrix_eq, map_mul]
  rfl

/-- The identity matrix induces the identity of the skein. -/
theorem mappingClassMap_one (x : FramedSkeinAlgebra Surface.torusOrientation a z δ) :
    mappingClassMap a z δ 1 x = x := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext (g := LinearMap.id) fun n b hb => ?_) x
  rw [mappingClassMap_mk, LinearMap.id_apply]
  congr 1
  funext i p
  simp [thickMatrix]

/-- A product of matrices induces the composite. -/
theorem mappingClassMap_mul (γ γ' : SpecialLinearGroup (Fin 2) ℤ)
    (x : FramedSkeinAlgebra Surface.torusOrientation a z δ) :
    mappingClassMap a z δ (γ * γ') x = mappingClassMap a z δ γ (mappingClassMap a z δ γ' x) := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext
    (g := (mappingClassMap a z δ γ).comp (mappingClassMap a z δ γ')) fun n b hb => ?_) x
  rw [LinearMap.comp_apply, mappingClassMap_mk, mappingClassMap_mk, mappingClassMap_mk]
  congr 1
  funext i p
  exact thickMatrix_mul γ γ' _

/-- A matrix carries the stack of two links to the stack of their images. -/
theorem mappingClassMap_stacking (γ : SpecialLinearGroup (Fin 2) ℤ)
    (x y : FramedSkeinAlgebra Surface.torusOrientation a z δ) :
    mappingClassMap a z δ γ (x * y) =
      mappingClassMap a z δ γ x * mappingClassMap a z δ γ y := by
  have h : (LinearMap.llcomp R _ _ _ (mappingClassMap a z δ γ)).comp
      (FramedSkeinAlgebra.mul Surface.torusOrientation a z δ) =
      ((FramedSkeinAlgebra.mul Surface.torusOrientation a z δ).compl₂
        (mappingClassMap a z δ γ)).comp (mappingClassMap a z δ γ) := by
    refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun n' b' hb' => ?_
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.compl₂_apply,
      FramedSkeinAlgebra.mul_mk, mappingClassMap_mk]
    refine FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_)
    funext q
    induction i using Fin.addCases <;> simp [thickMatrix]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- A matrix fixes the empty link, the unit of the algebra. -/
theorem mappingClassMap_empty (γ : SpecialLinearGroup (Fin 2) ℤ) :
    mappingClassMap a z δ γ (1 : FramedSkeinAlgebra Surface.torusOrientation a z δ) = 1 :=
  (mappingClassMap_mk a z δ γ Fin.elim0 (IsBandFamily.of_fin_zero _)).trans
    (FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0))

/-- A matrix carries the decorated curve of `γ'` to that of `γ γ'`. -/
theorem mappingClassMap_decorate (γ γ' : SpecialLinearGroup (Fin 2) ℤ)
    (x : FramedSkeinAlgebra Skein.annulusOrientation a z δ) :
    mappingClassMap a z δ γ (decorate a z δ γ' x) = decorate a z δ (γ * γ') x := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext
    (f := (mappingClassMap a z δ γ).comp (decorate a z δ γ')) fun n b hb => ?_) x
  rw [LinearMap.comp_apply, decorate_mk, decorate_mk, mappingClassMap_mk]
  congr 1
  funext i p
  exact (thickMatrix_mul γ γ' _).symm

/-- Decoration depends on the class `γ (1, 0)` of the curve alone. -/
theorem decorate_eq_of_firstColumn {γ γ' : SpecialLinearGroup (Fin 2) ℤ}
    (h₀ : γ' 0 0 = γ 0 0) (h₁ : γ' 1 0 = γ 1 0)
    (x : FramedSkeinAlgebra Skein.annulusOrientation a z δ) :
    decorate a z δ γ x = decorate a z δ γ' x := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext fun n b hb => ?_) x
  rw [decorate_mk, decorate_mk]
  exact FramedSkein.mk_congr _ a z δ (mk_slopeEmbedding_eq h₀ h₁ hb)

/-- The core decorated along `γ (1, 0)` is the vertical band over that curve. -/
theorem decorate_core_eq_slopeBand (γ : SpecialLinearGroup (Fin 2) ℤ)
    (hγ : IsCoprime (γ 0 0) (γ 1 0)) :
    decorate a z δ γ (FramedAnnulus.closure a z δ ([] : List (Fin (1 - 1) × Bool))) =
      FramedSkein.mk _ a z δ (slopeBand (γ 0 0) (γ 1 0)) (isBandFamily_slopeBand hγ) := by
  have hn : numCycles (strandPerm ([] : List (Fin (1 - 1) × Bool))) = 1 := by decide
  have hb := FramedAnnulus.isBandFamily_braidBands ([] : List (Fin (1 - 1) × Bool))
  rw [FramedAnnulus.closure,
    FramedSkein.mk_congr _ a z δ (hb' := isBandFamily_coreTurn 1 hb) (mk_coreTurn_eq hb),
    decorate_mk]
  refine FramedSkein.mk_congr _ a z δ
    (OrientedLinkClass.mk_eq_of_reindex _ _ (finCongr hn) fun i => ?_)
  funext p
  have hm : Function.minimalPeriod (strandPerm ([] : List (Fin (1 - 1) × Bool)))
      (cycleMin (strandPerm ([] : List (Fin (1 - 1) × Bool))) i) = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)
  simp [coreTurn_one, slopeEmbedding, thickMatrix, axisAnnulus, FramedAnnulus.braidBands,
    ClosedBraidBand.band, ClosedBraidBand.angle, hm, strandPos, strand, pagePos, slopeBand,
    Torus.slopeParam, ← Circle.exp_intCast_mul, mul_comm, mul_left_comm]
  constructor <;> congr 1 <;> ring

/-- The automorphism of the skein algebra of the thickened torus induced by a matrix. -/
def mappingClassAlgEquiv (γ : SpecialLinearGroup (Fin 2) ℤ) :
    FramedSkeinAlgebra Surface.torusOrientation a z δ ≃ₐ[R]
      FramedSkeinAlgebra Surface.torusOrientation a z δ :=
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap (mappingClassMap a z δ γ) (mappingClassMap a z δ γ⁻¹)
      (LinearMap.ext fun x => by
        rw [LinearMap.comp_apply, ← mappingClassMap_mul, mul_inv_cancel, mappingClassMap_one,
          LinearMap.id_apply])
      (LinearMap.ext fun x => by
        rw [LinearMap.comp_apply, ← mappingClassMap_mul, inv_mul_cancel, mappingClassMap_one,
          LinearMap.id_apply]))
    (mappingClassMap_empty a z δ γ) (mappingClassMap_stacking a z δ γ)

/-- The linear map beneath the automorphism is the map of skeins. -/
theorem mappingClassAlgEquiv_toLinearMap (γ : SpecialLinearGroup (Fin 2) ℤ) :
    (mappingClassAlgEquiv a z δ γ).toLinearMap = mappingClassMap a z δ γ :=
  rfl

variable {K : Type*} [Field K] (v s : Kˣ)

/-- A vector has at most one element `P_x`. -/
theorem isSlopePowerSum_unique {x : ℤ × ℤ} {P Q : TorusAlgebra v s}
    (hP : IsSlopePowerSum v s x P) (hQ : IsSlopePowerSum v s x Q) : P = Q := by
  obtain ⟨γ, k, hk, rfl, rfl⟩ := exists_decorate_of_isSlopePowerSum hP
  obtain ⟨γ', k', hk', hx, rfl⟩ := exists_decorate_of_isSlopePowerSum hQ
  obtain ⟨h₀, h₁⟩ := Prod.mk.injEq .. ▸ hx
  have hkk : k = k' := by rw [← gcd_mul_firstColumn γ k, ← gcd_mul_firstColumn γ' k', h₀, h₁]
  subst hkk
  have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  exact decorate_eq_of_firstColumn _ _ _ (mul_left_cancel₀ hk0 h₀).symm
    (mul_left_cancel₀ hk0 h₁).symm _

/-- A non-zero vector has exactly one element `P_x` where `s^(2 j) ≠ 1` up to its multiplicity. -/
theorem existsUnique_isSlopePowerSum {x : ℤ × ℤ} (hx : x ≠ 0)
    (hs : ∀ j : ℕ, 0 < j → j ≤ Int.gcd x.1 x.2 → (s : K) ^ (2 * j) ≠ 1) :
    ∃! P : TorusAlgebra v s, IsSlopePowerSum v s x P := by
  have hd : 0 < Int.gcd x.1 x.2 :=
    Int.gcd_pos_iff.2 (not_and_or.1 fun h => hx (Prod.ext h.1 h.2))
  obtain ⟨a, b, hab, ha, hb⟩ := Int.exists_gcd_one hd
  obtain ⟨γ, hγ⟩ := exists_specialLinearGroup_firstColumn (x := (a, b))
    (Int.isCoprime_iff_gcd_eq_one.2 hab)
  simp only [moveVec, mul_one, mul_zero, add_zero, Prod.mk.injEq] at hγ
  have hP : IsSlopePowerSum v s x
      (decorate _ _ _ γ (FramedAnnulus.powerSum v s (Int.gcd x.1 x.2))) := by
    refine isSlopePowerSum_decorate v s γ hd ?_ hs
    rw [hγ.1, hγ.2]
    exact Prod.ext (ha.trans (mul_comm _ _)) (hb.trans (mul_comm _ _))
  exact ⟨_, hP, fun _ hQ => isSlopePowerSum_unique v s hQ hP⟩

/-- For a primitive vector `x` the element `P_x` is the curve of class `x`, framed by the
torus. -/
theorem isSlopePowerSum_eq_slopeBand {p q : ℤ} (hpq : IsCoprime p q) {P : TorusAlgebra v s}
    (h : IsSlopePowerSum v s (p, q) P) :
    P = FramedSkein.mk _ _ _ _ (slopeBand p q) (isBandFamily_slopeBand hpq) := by
  obtain ⟨γ, hγ⟩ := exists_specialLinearGroup_firstColumn (x := (p, q)) hpq
  simp only [moveVec, mul_one, mul_zero, add_zero, Prod.mk.injEq] at hγ
  obtain ⟨rfl, rfl⟩ := hγ
  have hex : IsSlopePowerSum v s (γ 0 0, γ 1 0)
      (decorate _ _ _ γ (FramedAnnulus.powerSum v s 1)) :=
    isSlopePowerSum_decorate v s γ one_pos (by simp)
      (fun j hj hj' => h.1 j hj (by rwa [Int.isCoprime_iff_gcd_eq_one.1 hpq]))
  rw [isSlopePowerSum_unique v s h hex, powerSum_one]
  exact decorate_core_eq_slopeBand _ _ _ γ hpq

/-- A matrix carries `P_x` to `P_(γ x)`. -/
theorem isSlopePowerSum_map {x : ℤ × ℤ} {P : TorusAlgebra v s} (h : IsSlopePowerSum v s x P)
    (γ : SpecialLinearGroup (Fin 2) ℤ) :
    IsSlopePowerSum v s (moveVec γ x) (mappingClassMap _ _ _ γ P) := by
  have hs := h.1
  obtain ⟨γ', k, hk, rfl, rfl⟩ := exists_decorate_of_isSlopePowerSum h
  rw [gcd_mul_firstColumn] at hs
  rw [mappingClassMap_decorate]
  refine isSlopePowerSum_decorate v s (γ * γ') hk ?_ hs
  simp only [moveVec, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Prod.mk.injEq]
  constructor <;> ring

/-- The automorphism of a matrix takes `P_x` to `P_(γ x)`. -/
theorem mappingClassAlgEquiv_slopePowerSum {x : ℤ × ℤ} {P : TorusAlgebra v s}
    (h : IsSlopePowerSum v s x P) (γ : SpecialLinearGroup (Fin 2) ℤ) :
    IsSlopePowerSum v s (moveVec γ x) (mappingClassAlgEquiv _ _ _ γ P) :=
  isSlopePowerSum_map v s h γ

end SkeinStructure
