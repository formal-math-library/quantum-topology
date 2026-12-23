import Canon.Lemmas.ClassicalLanglands.KFlatUnit
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Approximation.FinitePresentation
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# K-flat complexes with zero differential

A complex with zero differential and projective terms is K-projective, hence K-flat.  So a
complex with zero differential whose terms have projective sections over affine opens is a K-flat
complex of quasi-coherent sheaves; this gives complexes with prescribed cohomology sheaves.

## Main results

* `AlgebraicGeometry.Scheme.isKFlatQuasicoherent_of_d_eq_zero`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits Opposite HomologicalComplex

noncomputable section

namespace SatakeTheory.RankOne.CochainComplex

variable {C : Type*} [Category C] [Abelian C]

/-- A complex with zero differential and projective terms is K-projective. -/
theorem isKProjective_of_d_eq_zero (K : CochainComplex C ℤ) (hd : ∀ i j, K.d i j = 0)
    [∀ n, Projective (K.X n)] : K.IsKProjective where
  nonempty_homotopy_zero {L} f hL := by
    have key : ∀ i j, (ComplexShape.up ℤ).Rel j i →
        ∃ h : K.X i ⟶ L.X j, h ≫ L.d j i = f.f i := fun i j r => by
      have hex := (L.exactAt_iff' j i (i + 1) (by simp at r; simp; omega) (by simp)).1 (hL i)
      have hf : f.f i ≫ L.d i (i + 1) = 0 := by rw [f.comm, hd, zero_comp]
      exact ⟨hex.liftFromProjective (f.f i) hf, hex.liftFromProjective_comp _ _⟩
    choose h hh using key
    refine ⟨(Homotopy.ofEq ?_).trans (Homotopy.nullHomotopy' h)⟩
    ext i
    rw [Homotopy.nullHomotopicMap'_f (k₂ := i - 1) (k₀ := i + 1) (by simp) (by simp), hd,
      zero_comp, zero_add, hh]

end SatakeTheory.RankOne.CochainComplex

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- A complex with zero differential, quasi-coherent terms and projective sections over affine
opens is a K-flat complex of quasi-coherent sheaves. -/
theorem isKFlatQuasicoherent_of_d_eq_zero {K : CochainComplex X.Modules ℤ}
    (hq : ∀ n, (K.X n).IsQuasicoherent) (hd : ∀ i j, K.d i j = 0)
    (hp : ∀ U : X.Opens, IsAffineOpen U → ∀ n, Module.Projective Γ(X, U) Γ(K.X n, U)) :
    isKFlatQuasicoherent X K := by
  refine ⟨hq, fun U hU => ?_⟩
  have : ∀ n, Projective ((sectionsComplex K U).X n) := fun n =>
    (IsProjective.iff_projective (R := Γ(X, U)) Γ(K.X n, U)).1 (hp U hU n)
  have := CochainComplex.isKProjective_of_d_eq_zero (sectionsComplex K U) fun i j =>
    (congrArg (Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation _ (op U)).map
      (hd i j)).trans (Functor.map_zero _ _ _)
  exact CochainComplex.isKFlat_of_isKProjective _

/-- The sections of a zero sheaf are a projective module. -/
theorem projective_sections_of_isZero {M : X.Modules} (h : IsZero M) (U : X.Opens) :
    Module.Projective Γ(X, U) Γ(M, U) := by
  have : Subsingleton Γ(M, U) := ⟨fun s t =>
    (congrArg (fun φ : M ⟶ M => Modules.Hom.app φ U s) (h.eq_of_src (𝟙 M) 0)).trans
      (congrArg (fun φ : M ⟶ M => Modules.Hom.app φ U t) (h.eq_of_src (𝟙 M) 0)).symm⟩
  infer_instance

/-- Projectivity of sections passes to isomorphic sheaves. -/
theorem projective_sections_of_iso {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    [Module.Projective Γ(X, U) Γ(M, U)] : Module.Projective Γ(X, U) Γ(N, U) := by
  let f := Modules.Hom.appLinearMap e.hom U
  let g := Modules.Hom.appLinearMap e.inv U
  refine Module.Projective.of_split g f (LinearMap.ext fun x => ?_)
  exact congrArg (fun φ : N ⟶ N => Modules.Hom.app φ U x) e.inv_hom_id

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
