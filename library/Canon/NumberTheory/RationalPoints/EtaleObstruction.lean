import Canon.NumberTheory.RationalPoints.Descent
import Canon.NumberTheory.RationalPoints.BrauerManin
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite


universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite NumberField
  MvPolynomial
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry.Scheme

local notation "𝒮[" R ", " A "]" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

set_option quotPrecheck false in
local notation "σ[" R ", " A ", " B ", " φ "]" => Over.homMk (U := 𝒮[R, B]) (V := 𝒮[R, A])
  (Spec.map (CommRingCat.ofHom (φ : A →+* B)))
  (by simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

section Twist

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : Over S}

structure RightTorsor.Twist (Z : RightTorsor G X) (T : RightTorsor G (Over.mk (𝟙 S))) where
  obj : Over S
  proj : obj ⟶ X
  univ : obj ⊗ T.obj ⟶ Z.obj
  univ_proj : univ ≫ Z.proj = fst _ _ ≫ proj
  univ_act {V : Over S} (v : V ⟶ obj) (t : V ⟶ T.obj) (a : V ⟶ G) :
    lift (lift v t ≫ univ) a ≫ RightActObj.act = lift v (lift t a ≫ RightActObj.act) ≫ univ
  existsUnique_lift {W : Over S} (w : W ⟶ X) (φ : W ⊗ T.obj ⟶ Z.obj)
    (hφ : φ ≫ Z.proj = fst _ _ ≫ w)
    (hφa : ∀ {V : Over S} (v : V ⟶ W) (t : V ⟶ T.obj) (a : V ⟶ G),
      lift (lift v t ≫ φ) a ≫ RightActObj.act = lift v (lift t a ≫ RightActObj.act) ≫ φ) :
    ∃! y : W ⟶ obj, y ≫ proj = w ∧ lift (fst _ _ ≫ y) (snd _ _) ≫ univ = φ

end Twist

section Obstruction

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

structure PGLStructure (n : ℕ) (H : Grp (Over (Spec (.of K)))) where
  pointsEquiv (R : Type) [CommRing R] [Algebra K R] :
    (𝒮[K, R] ⟶ H.X) ≃* (Matrix (Fin n) (Fin n) R ≃ₐ[R] Matrix (Fin n) (Fin n) R)
  pointsEquiv_natural {R R' : Type} [CommRing R] [Algebra K R] [CommRing R'] [Algebra K R']
    (φ : R →ₐ[K] R') (p : 𝒮[K, R] ⟶ H.X) (M : Matrix (Fin n) (Fin n) R) :
    pointsEquiv R' (σ[K, R, R', φ] ≫ p) (M.map φ) = (pointsEquiv R p M).map φ

end Obstruction

section Curves

structure SmoothCompletion (k : Type u) [Field k] (U : Over (Spec (.of k))) where
  obj : Over (Spec (.of k))
  incl : U ⟶ obj
  isOpenImmersion : IsOpenImmersion incl.left
  isDominant : IsDominant incl.left
  isProper : IsProper obj.hom
  smooth : Smooth obj.hom


namespace PoonenGenusTwoExample

abbrev CoordRingU : Type :=
  MvPolynomial (Fin 2) ℚ ⧸
    Ideal.span ({X 1 ^ 2 - (X 0 ^ 2 + 1) * (X 0 ^ 4 + 1)} : Set (MvPolynomial (Fin 2) ℚ))

abbrev CurveX : Type 1 :=
  SmoothCompletion ℚ 𝒮[ℚ, CoordRingU]

abbrev CoordRingZ (c : ℚˣ) : Type :=
  MvPolynomial (Fin 4) ℚ ⧸ Ideal.span ({X 1 ^ 2 - (X 0 ^ 2 + 1) * (X 0 ^ 4 + 1),
    C (c : ℚ) * X 2 ^ 2 - (X 0 ^ 4 + 1), X 3 * (X 0 ^ 4 + 1) - 1} : Set (MvPolynomial (Fin 4) ℚ))

def coverHom (c : ℚˣ) : CoordRingU →ₐ[ℚ] CoordRingZ c :=
  Ideal.Quotient.liftₐ _ (aeval ![Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 1)])
    fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      have h : (Ideal.Quotient.mk _ (X 1 ^ 2 - (X 0 ^ 2 + 1) * (X 0 ^ 4 + 1)) :
          CoordRingZ c) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
      rw [map_mul]
      exact (congrArg _ (by
        simpa only [map_sub, map_mul, map_add, map_pow, map_one, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one] using h)).trans (mul_zero _)

structure CurveZ (c : ℚˣ) (X : SmoothCompletion ℚ 𝒮[ℚ, CoordRingU]) extends
    SmoothCompletion ℚ 𝒮[ℚ, CoordRingZ c] where
  cover : obj ⟶ X.obj
  incl_cover : incl ≫ cover = σ[ℚ, CoordRingU, CoordRingZ c, coverHom c] ≫ X.incl

abbrev CoordRingY (c : ℚˣ) : Type :=
  MvPolynomial (Fin 2) ℚ ⧸
    Ideal.span ({C (c : ℚ) * X 1 ^ 2 - (X 0 ^ 4 + 1)} : Set (MvPolynomial (Fin 2) ℚ))

def quotHom (c : ℚˣ) : CoordRingY c →ₐ[ℚ] CoordRingZ c :=
  Ideal.Quotient.liftₐ _ (aeval ![Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 2)])
    fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      have h : (Ideal.Quotient.mk _ (C (c : ℚ) * X 2 ^ 2 - (X 0 ^ 4 + 1)) :
          CoordRingZ c) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
      rw [map_mul]
      exact (congrArg _ (by
        simpa only [map_sub, map_mul, map_add, map_pow, map_one, aeval_X, aeval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, ← Ideal.Quotient.mk_algebraMap,
          MvPolynomial.algebraMap_eq] using h)).trans (mul_zero _)

structure CurveZ.CurveY {c : ℚˣ} {X : SmoothCompletion ℚ 𝒮[ℚ, CoordRingU]}
    (Z : CurveZ c X) extends
    SmoothCompletion ℚ 𝒮[ℚ, CoordRingY c] where
  quot : Z.obj ⟶ obj
  incl_quot : Z.incl ≫ quot = σ[ℚ, CoordRingY c, CoordRingZ c, quotHom c] ≫ incl

end PoonenGenusTwoExample

end Curves

end AlgebraicGeometry.Scheme

end
