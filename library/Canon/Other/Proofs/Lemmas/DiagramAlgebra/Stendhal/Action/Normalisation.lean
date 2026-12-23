import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Projective
import Canon.Other.Proofs.DiagramAlgebra.Stendhal.RightStrand
import Canon.Other.Proofs.Lemmas.Category.GradedModule.Shift
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Adjunction
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Shifts
import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Normalising an action on the modules over `T^lam`

Suppose that a representation of the categorified quantum group is identified, content by content,
with the finite dimensional graded modules over `T^lam(ν)`, so that shifts are shifts and `E i` is
restriction along a black strand. Shifting the identification at `ν` by a potential makes `F i`
left adjoint to restriction and `E i` the restriction shifted by `d i * (1 - ⟨h i, wt ν⟩)`.

## Main statements

* `Canon.TensorProductAlgebra.exists_normalisation`: the normalised identification.
-/

noncomputable section

open CategoryTheory

namespace Canon.TensorProductAlgebra

universe u v w

open GradedLeftModule SignedIndex
open Stendhal.Components (loopIndex exists_shiftPotential)

variable {I : Type u} {X : Type w} [AddCommGroup X] {D : CartanDatum I} {R : RootDatum D X}
  {k : Type v} [Field k] {P : KLRParameters D k} {ℓ : ℕ} {lam : Fin ℓ → I → ℕ}

variable (P lam) in
/-- Restriction along a black strand added at the right. -/
abbrev restrictAt (ν : I →₀ ℕ) (i : I) :=
  finiteRestrictFunctor.{max u v} (𝒜 := degreePiece P lam ν)
    (ℬ := degreePiece P lam (ν + Finsupp.single i 1)) (addStrand ν P lam i)
    fun _ _ h => addStrand_mem_degreePiece ν P lam i h

variable (ρ : TwoPresentation.Representation.{max u v, max (u + 1) (v + 1)}
    (CategorifiedQuantumGroup.presentation R P))
  {wt : (I →₀ ℕ) → X}

/-- The shift 1-arrow of a weight. -/
abbrev shiftArrow (x : X) (n : ℤ) :
    (CategorifiedQuantumGroup.presentation R P).ShiftedPath x x :=
  ⟨[], add_zero _, n⟩

/-- An identification shifted at each content by a potential turns the action into induction and
shifted restriction. -/
theorem exists_normalisation (hcoroot : ∀ ν i, R.coroot i (wt ν) = loopIndex D lam ν i)
    (hwt : ∀ ν i, wt (ν + Finsupp.single i 1) = wt ν - R.root i)
    (Φ : ∀ ν, ρ.obj ⟨wt ν⟩ ≌ (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory)
    (hlinear : ∀ ν, (Φ ν).functor.Additive ∧ Functor.Linear k (Φ ν).functor)
    (hshift : ∀ ν (n : ℤ), Nonempty ((Φ ν).inverse ⋙
      ρ.functor (shiftArrow (R := R) (P := P) (wt ν) n) ⋙ (Φ ν).functor ≅ finiteShiftFunctor n))
    (hE : ∀ ν i (g : (CategorifiedQuantumGroup.presentation R P).ShiftedPath
        (wt (ν + Finsupp.single i 1)) (wt ν)),
      g.path = [pos i] → g.shift = 0 →
        Nonempty ((Φ (ν + Finsupp.single i 1)).inverse ⋙ ρ.functor g ⋙ (Φ ν).functor ≅
          restrictAt P lam ν i)) :
    ∃ Θ : ∀ ν, ρ.obj ⟨wt ν⟩ ≌ (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory,
      (∀ ν, (Θ ν).functor.Additive ∧ Functor.Linear k (Θ ν).functor) ∧
      (∀ ν (n : ℤ), Nonempty ((Θ ν).inverse ⋙
        ρ.functor (shiftArrow (R := R) (P := P) (wt ν) n) ⋙ (Θ ν).functor ≅
          finiteShiftFunctor n)) ∧
      (∀ ν i (f : (CategorifiedQuantumGroup.presentation R P).ShiftedPath (wt ν)
          (wt (ν + Finsupp.single i 1))),
        f.path = [neg i] → f.shift = 0 →
          Nonempty ((Θ ν).inverse ⋙ ρ.functor f ⋙ (Θ (ν + Finsupp.single i 1)).functor ⊣
            restrictAt P lam ν i)) ∧
      ∀ ν i (g : (CategorifiedQuantumGroup.presentation R P).ShiftedPath
          (wt (ν + Finsupp.single i 1)) (wt ν)),
        g.path = [pos i] → g.shift = 0 →
          Nonempty ((Θ (ν + Finsupp.single i 1)).inverse ⋙ ρ.functor g ⋙ (Θ ν).functor ≅
            restrictAt P lam ν i ⋙ finiteShiftFunctor (D.d i * (1 - loopIndex D lam ν i))) ∧
          ∃ R' : (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory ⥤
              (finiteDimensional.{max u v}
                (degreePiece P lam (ν + Finsupp.single i 1))).FullSubcategory,
            Nonempty ((Θ (ν + Finsupp.single i 1)).inverse ⋙ ρ.functor g ⋙ (Θ ν).functor ⊣ R') ∧
              R'.PreservesEpimorphisms := by
  obtain ⟨pot, hpot⟩ := exists_shiftPotential D lam fun i => -(D.d i : ℤ)
  let Θ := fun ν => (Φ ν).trans (finiteShiftEquivalence.{max u v} (pot ν))
  -- `E i` with any shift, in the shifted identification
  have key : ∀ ν i (g : (CategorifiedQuantumGroup.presentation R P).ShiftedPath
      (wt (ν + Finsupp.single i 1)) (wt ν)), g.path = [pos i] →
      Nonempty ((Θ (ν + Finsupp.single i 1)).inverse ⋙ ρ.functor g ⋙ (Θ ν).functor ≅
        restrictAt P lam ν i ⋙
          finiteShiftFunctor (-pot (ν + Finsupp.single i 1) + g.shift + pot ν)) := by
    intro ν i g hg
    obtain ⟨e₀⟩ := hE ν i ⟨g.path, g.weight_eq, 0⟩ hg rfl
    obtain ⟨eS⟩ := hshift ν g.shift
    have hgs : (shiftArrow (R := R) (P := P) (wt ν) g.shift).hcomp
        ⟨g.path, g.weight_eq, 0⟩ = g :=
      TwoPresentation.ShiftedPath.ext' rfl (add_zero _)
    let e₁ : ρ.functor g ≅
        ρ.functor ⟨g.path, g.weight_eq, 0⟩ ⋙ (Φ ν).functor ⋙ (Φ ν).inverse ⋙
          ρ.functor (shiftArrow (R := R) (P := P) (wt ν) g.shift) :=
      eqToIso (congrArg ρ.functor hgs.symm) ≪≫ ρ.functorHcompIso _ _ ≪≫
        Functor.isoWhiskerLeft _ ((Functor.leftUnitor _).symm ≪≫
          Functor.isoWhiskerRight (Φ ν).unitIso _)
    let e₂ : (Φ (ν + Finsupp.single i 1)).inverse ⋙ ρ.functor g ⋙ (Φ ν).functor ≅
        restrictAt P lam ν i ⋙ finiteShiftFunctor g.shift :=
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight e₁ _) ≪≫
        NatIso.hcomp e₀ eS
    exact ⟨shiftConjugateRestrictIso _ e₂ _ _⟩
  refine ⟨Θ, fun ν => ?_, fun ν n => ?_, fun ν i f hf hf0 => ?_, fun ν i g hg hg0 => ?_⟩
  · obtain ⟨_, _⟩ := hlinear ν
    exact ⟨inferInstanceAs ((Φ ν).functor ⋙ finiteShiftFunctor _).Additive,
      inferInstanceAs (Functor.Linear k ((Φ ν).functor ⋙ finiteShiftFunctor _))⟩
  · obtain ⟨eS⟩ := hshift ν n
    exact ⟨Functor.isoWhiskerLeft (finiteShiftFunctor (-pot ν))
        (Functor.isoWhiskerRight eS (finiteShiftFunctor (pot ν)) ≪≫ finiteShiftAdd _ _) ≪≫
      finiteShiftAdd _ _ ≪≫ finiteShiftCongr (by abel)⟩
  · let g : (CategorifiedQuantumGroup.presentation R P).ShiftedPath
        (wt (ν + Finsupp.single i 1)) (wt ν) :=
      ⟨[pos i], by simp [hwt], D.d i * (loopIndex D lam ν i - 1)⟩
    obtain ⟨e⟩ := key ν i g rfl
    have hadj := CategorifiedQuantumGroup.lowerAdjunction ρ f g hf rfl
      (by rw [hf0, zero_add, hcoroot])
    exact ⟨((Θ ν).symm.toAdjunction.comp
      (hadj.comp (Θ (ν + Finsupp.single i 1)).toAdjunction)).ofNatIsoRight
        (Functor.associator _ _ _ ≪≫ e ≪≫ Functor.isoWhiskerLeft _ (finiteShiftCongr (by
          show _ + D.d i * (loopIndex D lam ν i - 1) + _ = (0 : ℤ)
          linear_combination -(hpot ν i)) ≪≫ finiteShiftZero) ≪≫ Functor.rightUnitor _)⟩
  · obtain ⟨e⟩ := key ν i g hg
    let f : (CategorifiedQuantumGroup.presentation R P).ShiftedPath (wt ν)
        (wt (ν + Finsupp.single i 1)) :=
      ⟨[neg i], by simp [hwt, sub_eq_add_neg],
        D.d i * (1 - loopIndex D lam ν i)⟩
    let g' : (CategorifiedQuantumGroup.presentation R P).ShiftedPath
        (wt (ν + Finsupp.single i 1)) (wt ν) :=
      ⟨[pos i], g.weight_eq ▸ congrArg _ (congrArg _ hg.symm),
        D.d i * (loopIndex D lam ν i - 1) - f.shift⟩
    have hadj := CategorifiedQuantumGroup.raiseAdjunction ρ g f hg rfl
      (by rw [hg0, zero_add, hcoroot])
    have hadj' := CategorifiedQuantumGroup.lowerAdjunction ρ f g' rfl rfl
      (by rw [hcoroot, add_sub_cancel])
    refine ⟨⟨e ≪≫ Functor.isoWhiskerLeft _ (finiteShiftCongr (by
      rw [hg0]
      linear_combination -(hpot ν i)))⟩, _,
      ⟨((Θ (ν + Finsupp.single i 1)).symm.toAdjunction.comp
        (hadj.comp (Θ ν).toAdjunction)).ofNatIsoRight (Functor.associator _ _ _)⟩,
      ?_⟩
    exact Functor.preservesEpimorphisms_of_adjunction
      (((Θ ν).symm.toAdjunction.comp
        (hadj'.comp (Θ (ν + Finsupp.single i 1)).toAdjunction)))

end Canon.TensorProductAlgebra

end
