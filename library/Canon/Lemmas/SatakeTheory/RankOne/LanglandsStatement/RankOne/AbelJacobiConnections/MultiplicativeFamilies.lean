import Canon.ClassicalLanglands.AbelianVariety.Dual
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Jacobian.UniversalClass

/-!
# Multiplicative families of line bundles on the Jacobian are determined on the curve

Let `J` be the Jacobian of a pointed curve `(X, x)` with dual `(D, Q)` and an Abel–Jacobi map `f`
that identifies `D` with `J`.  A family of line bundles on `J` over `S` whose inverse image under
addition is the exterior product with itself has fibres in `Pic⁰` and is trivial along the origin,
so it comes from `Q` by a point of `D`, and that point is fixed by the restriction to the curve.

See more: Milne, *Jacobian varieties*, Section 6.

## Main results

* `ClassicalLanglands.lineClass_eq_of_multiplicative`: the family is the inverse image of `Q`.
-/

noncomputable section

universe u

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory MonoidalCategory
  CartesianMonoidalCategory MonObj
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.LineClass (along mk_eq_mk_iff mk_eq_one_iff along_along along_mul
  along_one)
open scoped MonObj

namespace SatakeTheory.RankOne.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {S : Over (Spec (CommRingCat.of k))} {c : (A ⊗ S).left.LineClass}

/-- A multiplicative family is trivial along the origin. -/
theorem along_sectionAlong_one_of_multiplicative
    (hm : along (μ[A] ▷ S) c = along (fst A A ▷ S) c * along (snd A A ▷ S) c) :
    along (sectionAlong η[A] S) c = 1 := by
  let e : S ⟶ (A ⊗ A) ⊗ S := lift (lift (toUnit S ≫ η[A]) (toUnit S ≫ η[A])) (𝟙 S)
  have h := congrArg (along e) hm
  have hone : toUnit S ≫ η[A] = (1 : S ⟶ A) := Hom.one_def.symm
  have hμ : e ≫ μ[A] ▷ S = sectionAlong η[A] S := by
    rw [lift_whiskerRight]
    congr 1
    rw [← Hom.mul_def, hone, _root_.mul_one]
  have h₁ : e ≫ fst A A ▷ S = sectionAlong η[A] S := by
    rw [lift_whiskerRight, lift_fst]; rfl
  have h₂ : e ≫ snd A A ▷ S = sectionAlong η[A] S := by
    rw [lift_whiskerRight, lift_snd]; rfl
  rw [along_mul, along_along, along_along, along_along, hμ, h₁, h₂] at h
  exact left_eq_mul.1 h

/-- A multiplicative family has fibres in `Pic⁰`. -/
theorem hasPicZeroFibres_of_multiplicative {N : (A ⊗ S).left.Modules} (hN : N.IsInvertible)
    (hm : along (μ[A] ▷ S) (LineClass.mk N hN) =
      along (fst A A ▷ S) (LineClass.mk N hN) * along (snd A A ▷ S) (LineClass.mk N hN)) :
    HasPicZeroFibres N := by
  intro K _ b s
  have h := congrArg (along ((A ⊗ A) ◁ s)) hm
  have e : ∀ g : A ⊗ A ⟶ A, ((A ⊗ A) ◁ s) ≫ g ▷ S = g ▷ Over.mk b ≫ A ◁ s := fun g =>
    whisker_exchange g s
  simp only [along_mul, along_along, e] at h
  rw [← along_along, ← along_along, ← along_along] at h
  exact ⟨hN.pullback _, mk_eq_mk_iff.1 h⟩

variable [IsAlgClosed k] {X J D : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj J] [IsAbelianVariety J]
  {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} {f : X ⟶ J}
  (r : (picardDegreeFunctor x 0).RepresentableBy J) {U : RigidifiedLineBundle x J}
  (hU : (r.homEquiv (𝟙 J)).1 = Quotient.mk'' U)

include r hU in
/-- **A multiplicative family of line bundles on the Jacobian is the inverse image of the
Poincaré bundle by the point that its restriction to the curve determines.** -/
theorem lineClass_eq_of_multiplicative {Q : RigidifiedLineBundle η[J] D}
    (hQ : IsDualAbelianVariety J D Q) (φ : D ≅ J)
    (hφ : ∀ (T : Over (Spec (CommRingCat.of k))) (a : T ⟶ D),
      Nonempty ((Scheme.Modules.pullback (X ◁ (a ≫ φ.hom)).left).obj U.bundle.1 ≅
        (Scheme.Modules.pullback (f ▷ T).left).obj
          ((Scheme.Modules.pullback (J ◁ a).left).obj Q.bundle.1)))
    {c : (J ⊗ S).left.LineClass}
    (hm : along (μ[J] ▷ S) c = along (fst J J ▷ S) c * along (snd J J ▷ S) c) (π : S ⟶ D)
    (hX : along (f ▷ S) c =
      along (f ▷ S) (along (J ◁ π) (LineClass.mk Q.bundle.1 Q.bundle.2))) :
    c = along (J ◁ π) (LineClass.mk Q.bundle.1 Q.bundle.2) := by
  obtain ⟨N, hN, rfl⟩ := LineClass.mk_surjective c
  obtain ⟨ρ⟩ := mk_eq_one_iff.1 (along_sectionAlong_one_of_multiplicative hm)
  obtain ⟨y, ⟨i, -⟩, -⟩ := hQ.universal S ⟨⟨N, hN⟩, ρ⟩ (hasPicZeroFibres_of_multiplicative hN hm)
  have hy : LineClass.mk N hN = along (J ◁ y) (LineClass.mk Q.bundle.1 Q.bundle.2) :=
    mk_eq_mk_iff.2 ⟨i.symm⟩
  have key : ∀ a : S ⟶ D, along (X ◁ (a ≫ φ.hom)) (LineClass.mk U.bundle.1 U.bundle.2) =
      along (f ▷ S) (along (J ◁ a) (LineClass.mk Q.bundle.1 Q.bundle.2)) := fun a =>
    mk_eq_mk_iff.2 (hφ S a)
  obtain rfl : y = π := by
    refine (cancel_mono φ.hom).1
      (UniversalClass.injective_along r hU (surjective_app_snd_left x) ?_)
    change along _ _ = along _ _
    rw [key, key, ← hy, hX]
  exact hy

end SatakeTheory.RankOne.ClassicalLanglands

end
