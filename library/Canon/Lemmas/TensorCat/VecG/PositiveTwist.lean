/-
A positive twist of graded vector spaces that is not isomorphic to a unitary functor.
-/
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Lemmas.TensorCat.Unitary
import Canon.Lemmas.TensorCat.VecG.TensoratorCochain
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.TensorCat.UnitaryModule
import Mathlib.Analysis.Complex.Exponential
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Positive monoidal auto-equivalences that are not unitary

For a commutative group `G` and a 2-cocycle `ψ` with values in `ℂˣ`, the identity functor of
`Vec_G` with the scalar `ψ a b` on `δ_a ⊗ δ_b` as tensorator is a monoidal auto-equivalence.
If it is monoidally isomorphic to a unitary monoidal functor, then the absolute value of `ψ`
is symmetric (`TensorCat.VecG.norm_symm_of_iso_isUnitaryMonoidalFunctor`).  For `G = ℤ × ℤ`
the cocycle `exp (a₁ b₂)` is positive and is not symmetric, so its twist is a positive
monoidal auto-equivalence of a semisimple C*-tensor category with infinitely many simple
objects that is not isomorphic to a unitary one
(`TensorCat.VecG.not_iso_isUnitaryMonoidalFunctor_latticeTwist`).
-/

universe v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open DaggerCategory groupCohomology

variable {G : Type v}

section Norm

variable [CommGroup G] {ω : mulCocycles₃ G ℂˣ} (ψ : G → G → ℂˣ)
  (h : ∀ a b c, ω.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c)

/-- The isomorphism `δ_a ⊗ δ_b ≅ δ_{ab}` with scalar one. -/
private def lineMul (a b : G) :
    single ℂ ω a ⊗ single ℂ ω b ≅ single ℂ ω (a * b) :=
  monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) (fun _ => 1)

/-- The entry of a morphism between the lines of the same degree. -/
private def lineScalar {a : G}
    (f : (relabel ω).obj (single ℂ ω a) ⟶ (relabel ω).obj (single ℂ ω a)) : ℂ :=
  mat f PUnit.unit PUnit.unit

/-- An automorphism of a line has a non-zero entry. -/
private theorem entry_ne_zero {a : G} (f : single ℂ ω a ⟶ single ℂ ω a) (hf : IsIso f) :
    mat f PUnit.unit PUnit.unit ≠ 0 := by
  intro h0
  have h1 := mat_comp_of_forall_eq f (inv f) PUnit.unit PUnit.unit PUnit.unit
    (fun x => by cases x; rfl)
  rw [IsIso.hom_inv_id, mat_id_apply_self, h0, zero_mul] at h1
  exact one_ne_zero h1

/-- If the twist of `Vec_G` by a 2-cochain is monoidally isomorphic to a unitary monoidal
functor, then the absolute values of the cochain are symmetric. -/
theorem norm_symm_of_iso_isUnitaryMonoidalFunctor (G' : VecG ℂ ω ⥤ VecG ℂ ω) [G'.Monoidal]
    (hG : IsUnitaryMonoidalFunctor G') (e : relabel ω ≅ G')
    (he : letI := relabelMonoidal ψ h; NatTrans.IsMonoidal e.hom) (a b : G) :
    ‖(ψ a b : ℂ)‖ = ‖(ψ b a : ℂ)‖ := by
  let := relabelMonoidal ψ h
  let R : ∀ X : VecG ℂ ω, (relabel ω).obj X ⟶ (relabel ω).obj X :=
    fun X => e.hom.app X ≫ dagger (e.hom.app X)
  let r : G → ℂ := fun c => lineScalar (R (single ℂ ω c))
  have hr : ∀ c, r c ≠ 0 := by
    intro c
    have : IsIso (dagger (e.hom.app (single ℂ ω c))) :=
      (daggerIso (e.app (single ℂ ω c))).isIso_hom
    have hi : IsIso (R (single ℂ ω c)) := IsIso.comp_isIso
    exact entry_ne_zero (a := c) _ hi
  have key : ∀ c d, (ψ c d : ℂ) * r (c * d) * star (ψ c d : ℂ) = r c * r d := by
    intro c d
    let X := single ℂ ω c
    let Y := single ℂ ω d
    let u2 : PUnit.{1} × PUnit.{1} := (PUnit.unit, PUnit.unit)
    -- monoidality of the isomorphism
    have h1 : Functor.LaxMonoidal.μ (relabel ω) X Y ≫ R (X ⊗ Y) ≫
        dagger (Functor.LaxMonoidal.μ (relabel ω) X Y) = R X ⊗ₘ R Y := by
      have ht := NatTrans.IsMonoidal.tensor (τ := e.hom) X Y
      calc Functor.LaxMonoidal.μ (relabel ω) X Y ≫ R (X ⊗ Y) ≫
            dagger (Functor.LaxMonoidal.μ (relabel ω) X Y)
          = (Functor.LaxMonoidal.μ (relabel ω) X Y ≫ e.hom.app (X ⊗ Y)) ≫
              dagger (Functor.LaxMonoidal.μ (relabel ω) X Y ≫ e.hom.app (X ⊗ Y)) := by
            rw [dagger_comp]
            simp only [R, Category.assoc]
        _ = R X ⊗ₘ R Y := by
            rw [ht, dagger_comp, hG.2.1, Category.assoc, Functor.Monoidal.μ_δ_assoc]
            change _ ≫ adjoint _ = _
            rw [adjoint_tensorHom, tensorHom_comp_tensorHom]
            rfl
    -- naturality at `δ_c ⊗ δ_d ≅ δ_{cd}`
    have h2 : (relabel ω).map (lineMul c d).hom ≫ R (single ℂ ω (c * d)) ≫
        dagger ((relabel ω).map (lineMul c d).hom) = R (X ⊗ Y) := by
      have hσ : dagger (lineMul (ω := ω) c d).hom = (lineMul (ω := ω) c d).inv := by
        change adjoint (lineMul (ω := ω) c d).hom = (lineMul (ω := ω) c d).inv
        apply hom_ext
        intro i j
        change star (mat (lineMul (ω := ω) c d).hom j i) = mat (lineMul (ω := ω) c d).inv i j
        obtain ⟨⟨⟩, ⟨⟩⟩ := j
        cases i
        change star (if PUnit.unit.{1} = PUnit.unit then ((1 : ℂˣ) : ℂ) else 0) =
          if (PUnit.unit.{1}, PUnit.unit.{1}) = (PUnit.unit, PUnit.unit) then
            (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) else 0
        simp
      calc (relabel ω).map (lineMul c d).hom ≫ R (single ℂ ω (c * d)) ≫
            dagger ((relabel ω).map (lineMul c d).hom)
          = ((relabel ω).map (lineMul c d).hom ≫ e.hom.app (single ℂ ω (c * d))) ≫
              dagger ((relabel ω).map (lineMul c d).hom ≫ e.hom.app (single ℂ ω (c * d))) := by
            rw [dagger_comp]
            simp only [R, Category.assoc]
        _ = R (X ⊗ Y) := by
            rw [e.hom.naturality, dagger_comp, ← hG.1, hσ, Category.assoc,
              ← G'.map_comp_assoc, Iso.hom_inv_id, G'.map_id, Category.id_comp]
    let μF := Functor.LaxMonoidal.μ (relabel ω) X Y
    let σF := (relabel ω).map (lineMul (ω := ω) c d).hom
    have e1 : mat (μF ≫ R (X ⊗ Y) ≫ dagger μF) u2 u2 =
        (ψ c d : ℂ) * (mat (R (X ⊗ Y)) u2 u2 * star (ψ c d : ℂ)) := by
      have hμ : mat μF u2 u2 = (ψ c d : ℂ) := by
        change mat (tensorator ψ X Y).hom u2 u2 = _
        rw [tensorator_hom, mat_mono_apply]
        exact if_pos rfl
      refine (mat_comp_of_forall_eq μF (R (X ⊗ Y) ≫ dagger μF) u2 u2 u2 (fun x => by cases x; rfl)).trans ?_
      refine congrArg₂ (· * ·) hμ ?_
      refine (mat_comp_of_forall_eq (R (X ⊗ Y)) (dagger μF) u2 u2 u2 (fun x => by cases x; rfl)).trans ?_
      refine congrArg (_ * ·) ?_
      exact (mat_adjoint_apply μF u2 u2).trans (congrArg star hμ)
    have e2 : mat (σF ≫ R (single ℂ ω (c * d)) ≫ dagger σF) u2 u2 = r (c * d) := by
      have hσ : mat σF u2 PUnit.unit = 1 := by
        change mat (lineMul (ω := ω) c d).hom u2 PUnit.unit = 1
        change (if PUnit.unit.{1} = PUnit.unit then ((1 : ℂˣ) : ℂ) else 0) = 1
        simp
      refine (mat_comp_of_forall_eq σF (R (single ℂ ω (c * d)) ≫ dagger σF) u2 u2 PUnit.unit (fun x => by cases x; rfl)).trans ?_
      rw [hσ, one_mul]
      refine (mat_comp_of_forall_eq (R (single ℂ ω (c * d))) (dagger σF) PUnit.unit u2 PUnit.unit
        (fun x => by cases x; rfl)).trans ?_
      refine (congrArg (_ * ·) ((mat_adjoint_apply σF _ _).trans (congrArg star hσ))).trans ?_
      rw [star_one, mul_one]
      rfl
    have e3 : mat (R X ⊗ₘ R Y) u2 u2 = r c * r d := mat_tensorHom_apply _ _ _ _
    rw [← e3, ← h1, e1, ← h2, e2, mul_assoc]
  have hab := key a b
  have hba := key b a
  rw [mul_comm b a, mul_comm (r b) (r a), ← hab] at hba
  have h4 : (ψ b a : ℂ) * star (ψ b a : ℂ) = (ψ a b : ℂ) * star (ψ a b : ℂ) := by
    apply mul_right_cancel₀ (hr (a * b))
    calc (ψ b a : ℂ) * star (ψ b a : ℂ) * r (a * b)
        = (ψ b a : ℂ) * r (a * b) * star (ψ b a : ℂ) := mul_right_comm _ _ _
      _ = (ψ a b : ℂ) * r (a * b) * star (ψ a b : ℂ) := hba
      _ = _ := (mul_right_comm _ _ _)
  have h5 := congrArg (fun z : ℂ => ‖z‖) h4
  simp only [norm_mul, norm_star] at h5
  nlinarith [norm_nonneg (ψ a b : ℂ), norm_nonneg (ψ b a : ℂ)]

end Norm

section Lattice

/-- The positive 2-cocycle `exp (a₁ b₂)` on the lattice `ℤ × ℤ`. -/
noncomputable def latticeTwist (a b : Multiplicative (ℤ × ℤ)) : ℂˣ :=
  Units.mk0 (Real.exp ((a.toAdd.1 : ℝ) * (b.toAdd.2 : ℝ)) : ℂ)
    (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

/-- The lattice twist is a 2-cocycle. -/
theorem latticeTwist_cocycle (a b c : Multiplicative (ℤ × ℤ)) :
    (1 : mulCocycles₃ (Multiplicative (ℤ × ℤ)) ℂˣ).1 a b c * latticeTwist b c *
        latticeTwist a (b * c) =
      (1 : mulCocycles₃ (Multiplicative (ℤ × ℤ)) ℂˣ).1 a b c * latticeTwist a b *
        latticeTwist (a * b) c := by
  apply Units.ext
  simp only [latticeTwist, Units.val_mul, Units.val_mk0, mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, toAdd_mul, Prod.fst_add, Prod.snd_add, Int.cast_add]
  congr 3
  ring

/-- The twist of the category of `ℤ × ℤ`-graded vector spaces by `exp (a₁ b₂)` is not
monoidally isomorphic to any unitary monoidal functor. -/
theorem not_iso_isUnitaryMonoidalFunctor_latticeTwist
    (G' : VecG ℂ (1 : mulCocycles₃ (Multiplicative (ℤ × ℤ)) ℂˣ) ⥤
      VecG ℂ (1 : mulCocycles₃ (Multiplicative (ℤ × ℤ)) ℂˣ)) [G'.Monoidal]
    (hG : IsUnitaryMonoidalFunctor G') (e : relabel 1 ≅ G') :
    letI := relabelMonoidal latticeTwist latticeTwist_cocycle
    ¬ NatTrans.IsMonoidal e.hom := by
  intro he
  have h := norm_symm_of_iso_isUnitaryMonoidalFunctor latticeTwist latticeTwist_cocycle G' hG e
    he (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1))
  simp only [latticeTwist, Units.val_mk0, Complex.norm_real, toAdd_ofAdd,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_eq_exp] at h
  norm_num at h

end Lattice

end VecG

end TensorCat
