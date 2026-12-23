import Canon.Lemmas.Port.Manifold.ConnectedComponents
import Canon.Lemmas.Port.TQFT.Bordism.Ends
import Canon.Lemmas.Port.Notions.Manifold.Morse
import Canon.Lemmas.Port.Notions.TQFT.Bordism
import Canon.Lemmas.Port.Notions.TQFT.LabelledTensor
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Canon.Lemmas.Port.Notions.Category.Frobenius.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Canon.Lemmas.Port.Manifold.Disc.Morse
import Mathlib.Algebra.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Canon.Lemmas.Port.Notions.TQFT.Disc
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.TensorPower.Basic
import Canon.Lemmas.Port.Manifold.Disc
import Canon.Lemmas.Port.TQFT.Surface.CommutativityPants
import Canon.Lemmas.Port.TQFT.Surface.EndComponents
import Canon.Lemmas.Port.TQFT.Surface.ModelShape
import Canon.Lemmas.Port.TQFT.Surface.Straighten
import Canon.Lemmas.Port.TQFT.Surface.PantsEuler
import Canon.Lemmas.Port.TQFT.Surface.EulerChar
import Canon.Lemmas.Port.TQFT.Surface.ComponentData
import Canon.Lemmas.Port.TQFT.Surface.SpiderState

/-!
# The normal form of connected closed surfaces in the category of bordisms

Given that a bordism with one critical point is a model beside cylinders and that the models
satisfy the laws of a commutative Frobenius object, every connected bordism between empty
manifolds is, in `Bord 1`, the disc, then handles, then the disc. So two of them with the same
Euler characteristic are equivalent.

## Main definitions

* `closedSurfaceHom n`: the closed surface of genus `n` in `Bord 1`.

## Main results

* `eq_id_or_closedSurfaceHom`: closed morphisms;
* `exists_homMk_eq_closedSurfaceHom`: connected closed surfaces;
* `Bordism.isEquivalent_of_hasEulerChar`: the Euler characteristic decides the class.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped MonObj ComonObj

noncomputable section

namespace Port.TQFT

/-- The disc followed by `n` handles, each a coproduct and a product. -/
def handlesHom : ℕ → (𝟙_ (Bord 1) ⟶ Bord.circle)
  | 0 => discFromHom
  | n + 1 => handlesHom n ≫ pantsComulHom ≫ pantsMulHom

/-- The closed surface of genus `n` as a morphism. -/
def closedSurfaceHom (n : ℕ) : 𝟙_ (Bord 1) ⟶ 𝟙_ (Bord 1) :=
  handlesHom n ≫ discToHom

/-- The Euler characteristic of a composite along closed one-manifolds is the sum of those of its
parts. -/
theorem hasEulerChar_comp {X Y Z : ClosedOrientedManifold 1} (W : Bordism X Y) (V : Bordism Y Z)
    {a b : ℤ} (ha : HasEulerChar W.carrier a) (hb : HasEulerChar V.carrier b) :
    HasEulerChar (W.comp V).carrier (a + b) :=
  (hasEulerChar_comp_clopen W V isClopen_univ (ha.of_homeomorph (Homeomorph.Set.univ _).symm)
    (hb.of_homeomorph (Homeomorph.Set.univ _).symm)).of_homeomorph (Homeomorph.Set.univ _)

/-- The closed surface of genus `n` has Euler characteristic `2 - 2 n` and is not empty. -/
theorem exists_bordism_closedSurfaceHom (n : ℕ) :
    ∃ N : Bordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1),
      Bord.homMk (X := 𝟙_ (Bord 1)) (Y := 𝟙_ (Bord 1)) N = closedSurfaceHom n ∧
        Nonempty N.carrier ∧ HasEulerChar N.carrier (2 - 2 * (n : ℤ)) := by
  have h : ∀ n, ∃ W : Bordism (ClosedOrientedManifold.empty 1) circle,
      Bord.homMk (X := 𝟙_ (Bord 1)) (Y := Bord.circle) W = handlesHom n ∧ Nonempty W.carrier ∧
        HasEulerChar W.carrier (1 - 2 * (n : ℤ)) := by
    intro n
    induction n with
    | zero =>
      exact ⟨discFrom, rfl, ⟨discFrom.outCollar ((1 : Circle), 0)⟩, by
        rw [show 1 - 2 * ((0 : ℕ) : ℤ) = 1 by simp]; exact hasEulerChar_disc⟩
    | succ n ih =>
      obtain ⟨W, hW, ⟨w⟩, hχ⟩ := ih
      refine ⟨W.comp (pantsComul.comp pantsMul), by rw [handlesHom, ← hW]; rfl,
        ⟨(W.gluing _).inl w⟩, ?_⟩
      rw [show 1 - 2 * ((n + 1 : ℕ) : ℤ) = 1 - 2 * (n : ℤ) + (-1 + -1) by push_cast; ring]
      exact hasEulerChar_comp _ _ hχ
        (hasEulerChar_comp _ _ hasEulerChar_pantsComul hasEulerChar_pantsMul)
  obtain ⟨W, hW, ⟨w⟩, hχ⟩ := h n
  refine ⟨W.comp discTo, by rw [closedSurfaceHom, ← hW]; rfl, ⟨(W.gluing _).inl w⟩, ?_⟩
  rw [show 2 - 2 * (n : ℤ) = 1 - 2 * (n : ℤ) + 1 by ring]
  exact hasEulerChar_comp _ _ hχ hasEulerChar_disc

variable (hmodel : ∀ {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
    {z : W.carrier}, IsStandardMorse W f → {w | IsCriticalPoint (collarModel 1) f w} = {z} →
      IsModelHom (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W))
  (hassoc : (pantsMulHom ▷ Bord.circle) ≫ pantsMulHom =
    (α_ Bord.circle Bord.circle Bord.circle).hom ≫ (Bord.circle ◁ pantsMulHom) ≫ pantsMulHom)
  (hunit : (Bord.circle ◁ discFromHom) ≫ pantsMulHom = (ρ_ Bord.circle).hom)
  (hcoassoc : pantsComulHom ≫ (pantsComulHom ▷ Bord.circle) ≫
    (α_ Bord.circle Bord.circle Bord.circle).hom = pantsComulHom ≫ (Bord.circle ◁ pantsComulHom))
  (hcounit : pantsComulHom ≫ (Bord.circle ◁ discToHom) = (ρ_ Bord.circle).inv)
  (hfrob : (Bord.circle ◁ pantsComulHom) ≫ (α_ Bord.circle Bord.circle Bord.circle).inv ≫
    (pantsMulHom ▷ Bord.circle) = pantsMulHom ≫ pantsComulHom)
  (hfrob' : (pantsComulHom ▷ Bord.circle) ≫ (α_ Bord.circle Bord.circle Bord.circle).hom ≫
    (Bord.circle ◁ pantsMulHom) = pantsMulHom ≫ pantsComulHom)

include hmodel hassoc hunit hcoassoc hcounit hfrob hfrob'

/-- A morphism from the empty manifold to itself is the identity or begins with a closed surface
of some genus. -/
theorem eq_id_or_closedSurfaceHom (φ : 𝟙_ (Bord 1) ⟶ 𝟙_ (Bord 1)) :
    φ = 𝟙 _ ∨ ∃ (n : ℕ) (ψ : 𝟙_ (Bord 1) ⟶ 𝟙_ (Bord 1)), φ = closedSurfaceHom n ≫ ψ := by
  have hm : (β_ Bord.circle Bord.circle).hom ≫ pantsMulHom = pantsMulHom :=
    braiding_comp_pantsMul
  have hd : pantsComulHom ≫ (β_ Bord.circle Bord.circle).hom = pantsComulHom :=
    pantsComul_comp_braiding
  let mS : MonObj Bord.circle :=
    { one := discFromHom
      mul := pantsMulHom
      one_mul := by
        rw [← hm, BraidedCategory.braiding_naturality_left_assoc, hunit, braiding_rightUnitor]
      mul_one := hunit
      mul_assoc := hassoc }
  let cS : ComonObj Bord.circle :=
    { counit := discToHom
      comul := pantsComulHom
      counit_comul := by
        rw [← hd, Category.assoc, ← BraidedCategory.braiding_naturality_right, reassoc_of% hcounit,
          rightUnitor_inv_braiding]
      comul_counit := hcounit
      comul_assoc := hcoassoc.symm }
  have : IsFrobeniusObj (X := Bord.circle) := ⟨hfrob, hfrob'⟩
  have : IsCommComonObj Bord.circle := ⟨hd⟩
  have all : ∀ {X Y : Bord 1} (χ : X ⟶ Y), PreservesNormal χ := fun χ => by
    refine hom_induction_models hmodel (motive := fun χ => PreservesNormal χ)
      (fun χ₁ χ₂ h₁ h₂ W s hs => ?_) (fun {X Y X' Y'} χ₁ χ₂ h₁ h₂ W s hs => ?_)
      (fun σ hσ W s hs => hs.comp (IsDiffeoHom.whiskerRight ⟨σ, hσ, rfl⟩ W))
      preservesNormal_mul preservesNormal_comul preservesNormal_counit preservesNormal_one χ
    · rw [comp_whiskerRight, ← Category.assoc]
      exact h₂ _ (h₁ s hs)
    · have e : s ≫ (χ₁ ⊗ₘ χ₂) ▷ W = ((((((s ≫ (α_ X X' W).hom) ≫ χ₁ ▷ (X' ⊗ W)) ≫
          (β_ Y (X' ⊗ W)).hom) ≫ (α_ X' W Y).hom) ≫ χ₂ ▷ (W ⊗ Y)) ≫
            ((α_ Y' W Y).inv ≫ (β_ (Y' ⊗ W) Y).hom ≫ (α_ Y Y' W).inv)) := by
        calc s ≫ (χ₁ ⊗ₘ χ₂) ▷ W
            = s ≫ (α_ X X' W).hom ≫ χ₁ ▷ (X' ⊗ W) ≫ Y ◁ (χ₂ ▷ W) ≫ (α_ Y Y' W).inv := by
              simp [tensorHom_def]
          _ = s ≫ (α_ X X' W).hom ≫ χ₁ ▷ (X' ⊗ W) ≫
              ((β_ Y (X' ⊗ W)).hom ≫ (χ₂ ▷ W) ▷ Y ≫ (β_ (Y' ⊗ W) Y).hom) ≫ (α_ Y Y' W).inv := by
              rw [← BraidedCategory.braiding_naturality_right_assoc, SymmetricCategory.symmetry,
                Category.comp_id]
          _ = _ := by simp
      rw [e]
      exact (h₂ _ (((h₁ _ (hs.comp (IsDiffeoHom.associator_hom _ _ _))).comp
        (IsDiffeoHom.braiding_hom _ _)).comp (IsDiffeoHom.associator_hom _ _ _))).comp
          ((IsDiffeoHom.associator_inv _ _ _).comp
            ((IsDiffeoHom.braiding_hom _ _).comp (IsDiffeoHom.associator_inv _ _ _)))
  have h0 : componentCount (𝟙_ (Bord 1) ⊗ 𝟙_ (Bord 1)).manifold.carrier = 0 :=
    (componentCount_tensor _ _).trans (congrArg₂ (· + ·) componentCount_empty componentCount_empty)
  obtain ⟨e, he, h⟩ :=
    ((all φ) (λ_ (𝟙_ (Bord 1))).inv (.unit (IsDiffeoHom.leftUnitor_inv _))).closed h0
  obtain rfl : e = (λ_ (𝟙_ (Bord 1))).inv :=
    he.eq_of_componentCount_le_one (IsDiffeoHom.leftUnitor_inv _) (h0.le.trans zero_le_one)
  have hφ : (λ_ (𝟙_ (Bord 1))).inv ≫ φ ▷ 𝟙_ (Bord 1) = φ ≫ (λ_ (𝟙_ (Bord 1))).inv := by
    simp [unitors_inv_equal]
  rw [hφ] at h
  have hg : ∀ n, genusState Bord.circle n = handlesHom n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [genusState, handlesHom, ih]; rfl
  rcases h with h | ⟨n, ψ, h⟩
  · exact .inl ((cancel_mono _).1 (h.trans (Category.id_comp _).symm))
  · refine .inr ⟨n, ψ, (cancel_mono (λ_ (𝟙_ (Bord 1))).inv).1 ?_⟩
    rw [h, hg]
    simp only [closedSurfaceHom, Category.assoc]
    rfl

/-- A connected closed surface is, in `Bord 1`, the closed surface of some genus. -/
theorem exists_homMk_eq_closedSurfaceHom
    (W : Bordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
    [ConnectedSpace W.carrier] :
    ∃ n, Bord.homMk (X := 𝟙_ (Bord 1)) (Y := 𝟙_ (Bord 1)) W = closedSurfaceHom n := by
  rcases eq_id_or_closedSurfaceHom hmodel hassoc hunit hcoassoc hcounit hfrob hfrob'
    (Bord.homMk (X := 𝟙_ (Bord 1)) (Y := 𝟙_ (Bord 1)) W) with h | ⟨n, ψ, h⟩
  · obtain ⟨Φ, -⟩ := Bord.homMk_eq_iff.1 (h.trans rfl)
    obtain ⟨w⟩ : Nonempty W.carrier := inferInstance
    exact isEmptyElim (α := (Bord.emptyCylinder 1).carrier) (Φ w)
  obtain ⟨N, hN, ⟨x⟩, -⟩ := exists_bordism_closedSurfaceHom n
  obtain ⟨V, rfl⟩ := Bord.homMk_surjective ψ
  rw [← hN] at h
  obtain ⟨Φ, -⟩ := Bord.homMk_eq_iff.1 (h.trans (Bord.homMk_comp _ _))
  refine ⟨n, ?_⟩
  rw [h, ← hN]
  have : Subsingleton (ConnectedComponents (N.comp V).carrier) :=
    (Labelling.componentsEquiv Φ.toHomeomorph).symm.subsingleton
  have : IsEmpty V.carrier := ⟨fun v => absurd
    (N.compComponent_minimal V (fun z => z.isLeft = true)
      (fun s => ((ConnectedComponents.surjective_coe s).elim fun y _ => isEmptyElim
        (α := (ClosedOrientedManifold.empty 1).carrier) y))
      (z := .inl (ConnectedComponents.mk x)) (z' := .inr (ConnectedComponents.mk v))
      (Subsingleton.elim _ _) rfl) Bool.false_ne_true⟩
  rw [show Bord.homMk V = 𝟙 (𝟙_ (Bord 1)) from Bord.homMk_sound ?_, Category.comp_id]
  exact ⟨⟨@Equiv.equivOfIsEmpty _ _ _ (inferInstanceAs (IsEmpty (Bord.emptyCylinder 1).carrier)),
      fun v => isEmptyElim v,
      fun v => isEmptyElim (α := (Bord.emptyCylinder 1).carrier) v⟩,
    fun v => isEmptyElim v, fun v => isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) v,
    fun v => isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) v⟩

/-- Connected closed surfaces with the same Euler characteristic are equivalent bordisms. -/
theorem _root_.Port.Bordism.isEquivalent_of_hasEulerChar
    {W W' : Bordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)}
    [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier] {χ : ℤ}
    (h : HasEulerChar W.carrier χ) (h' : HasEulerChar W'.carrier χ) : W.IsEquivalent W' := by
  obtain ⟨n, hn⟩ := exists_homMk_eq_closedSurfaceHom hmodel hassoc hunit hcoassoc hcounit hfrob
    hfrob' W
  obtain ⟨n', hn'⟩ := exists_homMk_eq_closedSurfaceHom hmodel hassoc hunit hcoassoc hcounit hfrob
    hfrob' W'
  have key : ∀ (U : Bordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) m,
      Bord.homMk (X := 𝟙_ (Bord 1)) (Y := 𝟙_ (Bord 1)) U = closedSurfaceHom m →
        HasEulerChar U.carrier χ → χ = 2 - 2 * (m : ℤ) := fun U m hU hχ => by
    obtain ⟨N, hN, -, hNχ⟩ := exists_bordism_closedSurfaceHom m
    obtain ⟨Φ, -⟩ := Bord.homMk_eq_iff.1 (hU.trans hN.symm)
    exact hχ.unique (hNχ.of_homeomorph Φ.toHomeomorph.symm)
  have : n = n' := by
    have := key W n hn h
    have := key W' n' hn' h'
    omega
  subst this
  exact Bord.homMk_eq_iff.1 (hn.trans hn'.symm)

end Port.TQFT
