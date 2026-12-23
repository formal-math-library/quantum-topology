import Canon.Lemmas.MainEquivalence.Deformations.Proofs.LeibnizAlong
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.FirstPullbacks

/-!
# The Leibniz rule for operators over one label

Two sheaves for one label act on a sheaf on local systems.  A map between their values is an
operator over one point of the curve.  At the first of several points, it acts together with the
maps that other sheaves have with coefficients there: their sum is a map between the values of the
products.

## Main results

* `SatakeTheory.MainEquivalence.exists_leibniz_firstOperator`
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori DerivedGeometry.Prestack
open Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra additiveColours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- **The Leibniz rule at the first of several points**, for the operator over one point that is
given by a map between two values. -/
theorem exists_leibniz_firstOperator {C : sheafColours (spreadPrestack X W (Labels.{u} 0))}
    {Y : sheafColours (localSystems X W)}
    {F K K' : sheafColours (localSystemsWithTuples X W (Labels.{u} 0))}
    (hF : F = (colourPullback (forgetTuple X W (Labels.{u} 0))).obj Y)
    (α : (colourPullback (restrictToTuple X W (Labels.{u} 0))).obj ((colourPullback
      (spreadDiagonal X W fun i : Labels.{u} 0 => (⟨id i.down⟩ : Labels.{u} 0))).obj (𝟙_ _)) ⊗ F ≅
        K)
    (α' : (colourPullback (restrictToTuple X W (Labels.{u} 0))).obj ((colourPullback
      (spreadDiagonal X W fun i : Labels.{u} 0 => (⟨id i.down⟩ : Labels.{u} 0))).obj C) ⊗ F ≅ K')
    (κ : K ⟶ K') :
    ∃ β : (colourPullback (forgetTuple X W PUnit)).obj Y ⟶
        (colourPullback (forgetTuple X W PUnit)).obj Y ⊗ (atOnePoint X W).obj C,
      ∀ {m : ℕ} {V : sheafColours (spreadPrestack X W (Labels.{u} m))}
        {d : (afterLabel X W m).obj V ⟶
          (afterLabel X W m).obj V ⊗ (atLabel (⟨0⟩ : Labels.{u} (m + 1))).obj C}
        {G N N' : sheafColours (localSystemsWithTuples X W (Labels.{u} (m + 1)))} (a a')
        (f : G = (colourPullback (tupleChange X W fun _ : Labels.{u} 0 =>
          (⟨0⟩ : Labels.{u} (m + 1)))).obj F)
        (γ : (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).obj
            ((afterLabel X W m).obj V) ⊗ (colourPullback (tupleChange X W _)).obj K ≅ N)
        (γ' : (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).obj
            ((afterLabel X W m).obj V) ⊗ (colourPullback (tupleChange X W _)).obj K' ≅ N')
        {g d₁ : N ⟶ N'}
        (_ : γ.hom ≫ g = _ ◁ (colourPullback (tupleChange X W _)).map κ ≫ γ'.hom)
        (_ : ((α_ _ _ _).hom ≫ _ ◁ (valueAt _ a f α).hom ≫ γ.hom) ≫ d₁ =
          (μ _ _ _ ≫ (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).map
              (_ ◁ η (atLabel (⟨0⟩ : Labels.{u} (m + 1))) ≫ (ρ_ _).hom ≫ d) ≫ δ _ _ _) ▷ _ ≫
            (α_ _ _ _).hom ≫ _ ◁ (valueAt _ a' f α').hom ≫ γ'.hom),
        ∃ (p : (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).obj
              ((afterLabel X W m).obj V) ⊗
                (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).obj Y ≅ N) (q : N' ≅ _),
          leibniz (𝟙 _) ((colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).map d ≫
            δ _ _ _) (𝟙 _) (firstOperator m β) = p.hom ≫ (g + d₁) ≫ q.hom := by
  let I := colourPullback (spreadDiagonal X W fun i : Labels.{u} 0 => (⟨id i.down⟩ : Labels.{u} 0))
  let R := colourPullback (restrictToTuple X W (Labels.{u} 0))
  have hI : spreadDiagonal X W (fun i : Labels.{u} 0 => (⟨id i.down⟩ : Labels.{u} 0)) = 𝟙 _ :=
    spreadDiagonal_id (X := X) W
  have hN : R.obj (I.obj C) = R.obj C :=
    colourPullback_obj_comp ((congrArg (_ ≫ ·) hI).trans (Category.comp_id _)) C
  obtain ⟨β, hβ⟩ := exists_firstOperator_eq hF hN (valueOperator (ε R ≫ R.map (ε I)) α.hom κ α')
  refine ⟨β, fun {m V d G N N'} a a' f γ γ' g d₁ hg hd => ?_⟩
  obtain rfl : G = (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).obj Y :=
    f.trans ((congrArg _ hF).trans (colourPullback_obj_comp (tupleChange_forgetTuple X W _) Y))
  have e : (tupleChange X W fun _ : Labels.{u} 0 => (⟨0⟩ : Labels.{u} (m + 1))) ≫
      restrictToTuple X W (Labels.{u} 0) ≫
        (spreadDiagonal X W fun i : Labels.{u} 0 => (⟨id i.down⟩ : Labels.{u} 0)) =
      restrictToTuple X W (Labels.{u} (m + 1)) ≫ spreadDiagonal X W fun _ => ⟨0⟩ :=
    (congrArg (_ ≫ _ ≫ ·) hI).trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
      (restrictToTuple_spreadDiagonal X W _).symm)
  have : MonoidalPreadditive (sheafColours (localSystemsWithTuples X W (Labels.{u} (m + 1)))) :=
    monoidalPreadditive_colours _
  rw [hβ m f.symm a'.symm]
  exact exists_leibniz_valueAt ((areIdentified_colourPullback₃ e).trans
    (areIdentified_colourPullback rfl).symm) α α' κ a a' f γ γ' hg hd

end SatakeTheory.MainEquivalence
