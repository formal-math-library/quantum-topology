import Canon.Lemmas.MainEquivalence.Commutators.Proofs.FirstOperators

/-!
# Operators over one label, at the first of several points

A map with coefficients over local systems with a tuple of one label gives a map with coefficients
over local systems with one point of the curve.  The latter, seen at the first of several points, is
the inverse image of the former.

## Main results

* `SatakeTheory.MainEquivalence.exists_firstOperator_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori DerivedGeometry.Prestack
open Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

section

variable {K C D : Type*} [Category* K] [Category* C] [Category* D] [MonoidalCategory K]
  [MonoidalCategory C] [MonoidalCategory D]

/-- Operators along functors that are identified. -/
theorem AreIdentified.map_operator {P Q : K ⥤ D} [P.Monoidal] [Q.Monoidal]
    (h : AreIdentified P Q) {F N : K} (γ : F ⟶ F ⊗ N) {A A' B : D} (a : A = P.obj F)
    (b : P.obj F = A') (c : P.obj N = B) (a' : A = Q.obj F) (b' : Q.obj F = A')
    (c' : Q.obj N = B) :
    eqToHom a ≫ P.map γ ≫ δ P F N ≫ (eqToHom b ⊗ₘ eqToHom c) =
      eqToHom a' ≫ Q.map γ ≫ δ Q F N ≫ (eqToHom b' ⊗ₘ eqToHom c') := by
  obtain ⟨e, _, he⟩ := h
  have h₁ (M : K) {B : D} (p : P.obj M = B) (q : Q.obj M = B) :
      eqToHom p = e.hom.app M ≫ eqToHom q := by
    obtain ⟨_, h⟩ := he M
    rw [h, eqToHom_trans]
  have h₂ : δ P F N ≫ (e.hom.app F ⊗ₘ e.hom.app N) = e.hom.app (F ⊗ N) ≫ δ Q F N := by
    rw [← cancel_epi (μ P F N), Functor.Monoidal.μ_δ_assoc,
      reassoc_of% (NatTrans.IsMonoidal.tensor (τ := e.hom) F N), Functor.Monoidal.μ_δ,
      Category.comp_id]
  have h₃ : eqToHom a ≫ e.hom.app F = eqToHom a' := by
    obtain ⟨_, h⟩ := he F
    rw [h, eqToHom_trans]
  rw [h₁ F b b', h₁ N c c', ← tensorHom_comp_tensorHom, reassoc_of% h₂, e.hom.naturality_assoc,
    reassoc_of% h₃]

/-- An operator, along one functor and then along another one. -/
theorem map_map_operator (P : K ⥤ C) (G : C ⥤ D) [P.Monoidal] [G.Monoidal] {F N : K}
    (γ : F ⟶ F ⊗ N) {A B : C} (a : A = P.obj F) (c : P.obj N = B) {A' B' : D} (a' : A' = G.obj A)
    (b' : G.obj A = A') (c' : G.obj B = B') :
    eqToHom a' ≫ withCoefficients G (eqToHom a ≫ P.map γ ≫ δ P F N ≫ (eqToHom a.symm ⊗ₘ eqToHom c))
        (eqToHom c') ≫ eqToHom b' ▷ B' =
      eqToHom (a'.trans (congrArg G.obj a)) ≫ (P ⋙ G).map γ ≫ δ (P ⋙ G) F N ≫
        (eqToHom ((congrArg G.obj a.symm).trans b') ⊗ₘ eqToHom ((congrArg G.obj c).trans c')) := by
  subst a c b' c'
  simp [withCoefficients]

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- **Operators over one label** are operators over one point; at the first of several points these
are the inverse images of the former. -/
theorem exists_firstOperator_eq {C : sheafColours (spreadPrestack X W (Labels.{u} 0))}
    {Y : sheafColours (localSystems X W)}
    {F N : sheafColours (localSystemsWithTuples X W (Labels.{u} 0))}
    (hF : F = (colourPullback (forgetTuple X W (Labels.{u} 0))).obj Y)
    (hN : N = (colourPullback (restrictToTuple X W (Labels.{u} 0))).obj C) (γ : F ⟶ F ⊗ N) :
    ∃ β : (colourPullback (forgetTuple X W PUnit)).obj Y ⟶
        (colourPullback (forgetTuple X W PUnit)).obj Y ⊗ (atOnePoint X W).obj C,
      ∀ (m : ℕ) (eF : (colourPullback (tupleChange X W fun _ : Labels.{u} 0 =>
          (⟨0⟩ : Labels.{u} (m + 1)))).obj F =
            (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).obj Y)
        (eN : (colourPullback (tupleChange X W fun _ : Labels.{u} 0 =>
          (⟨0⟩ : Labels.{u} (m + 1)))).obj N =
            (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).obj
              ((atLabel (⟨0⟩ : Labels.{u} (m + 1))).obj C)),
        firstOperator m β = eqToHom eF.symm ≫ (colourPullback (tupleChange X W _)).map γ ≫
          δ _ _ _ ≫ (eqToHom eF ⊗ₘ eqToHom eN) := by
  subst hF hN
  let P := colourPullback (tupleChange X W fun _ : Labels.{u} 0 => PUnit.unit.{u + 1})
  have a : (colourPullback (forgetTuple X W PUnit)).obj Y =
      P.obj ((colourPullback (forgetTuple X W (Labels.{u} 0))).obj Y) :=
    (colourPullback_obj_comp (tupleChange_forgetTuple X W _) Y).symm
  have c : P.obj ((colourPullback (restrictToTuple X W (Labels.{u} 0))).obj C) =
      (atOnePoint X W).obj C :=
    colourPullback_obj_comp (restrictToTuple_spreadDiagonal X W _).symm C
  refine ⟨eqToHom a ≫ P.map γ ≫ δ P _ _ ≫ (eqToHom a.symm ⊗ₘ eqToHom c), fun m eF eN => ?_⟩
  refine (map_map_operator P (colourPullback (firstLabel X W m)) γ a c _ _ _).trans ?_
  refine AreIdentified.map_operator (areIdentified_colourPullback ?_) γ _ _ _ _ _ _
  exact (tupleChange_comp X W _ _).symm

end SatakeTheory.MainEquivalence
