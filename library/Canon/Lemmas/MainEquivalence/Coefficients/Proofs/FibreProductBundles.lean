import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.Torsors.FibreProductTypes
import Canon.Lemmas.MainEquivalence.Torsors.SplitHomomorphisms

/-!
# Integrals over the bundles for a fibre product of groups

Let `B` be the fibre product of `P` and `B'` over `M`, and `W` a bundle for `B'`.  Integrals over
the bundles for `B` over `W` are integrals over the bundles for `P` over the bundle for `M` induced
from `W`, as these bundles are the same.

## Main results

* `MainEquivalence.exists_untwisted_of_isPullback`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement DerivedGeometry
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

namespace MainEquivalence

/-- An equivalence over the algebras keeps free atlases. -/
theorem IsFreeAtlas.map_of_isEquivalence {k : Type u} [CommRing k] {E E' : Type*} [Category* E]
    [Category* E'] {p : E ⥤ CommAlgCat.{u} k} {p' : E' ⥤ CommAlgCat.{u} k} {F : E ⥤ E'}
    [F.IsEquivalence] (e : F ⋙ p' ≅ p) {b : E} (hb : IsFreeAtlas p b) :
    IsFreeAtlas p' (F.obj b) := fun a => by
  obtain ⟨c, hc, n, x, hx⟩ := hb (F.objPreimage a)
  let i := F.objObjPreimageIso a
  have hc' : IsColimit (BinaryCofan.mk (F.map c.inl) (F.map c.inr)) :=
    mapIsColimitOfPreservesOfIsColimit F c.inl c.inr (hc.ofIsoColimit (isoBinaryCofanMk c))
  have h : p'.map i.hom ≫ p'.map (i.inv ≫ F.map c.inl) = p'.map (F.map c.inl) :=
    (p'.map_comp _ _).symm.trans (congrArg p'.map (i.hom_inv_id_assoc _))
  exact ⟨_, BinaryCofan.isColimitCompLeftIso _ i.inv hc', n, _,
    hx.of_iso ((e.app _).symm ≪≫ p'.mapIso i) (e.app _).symm ((Category.assoc _ _ _).trans
      ((congrArg (e.inv.app _ ≫ ·) h).trans (e.inv.naturality c.inl).symm))⟩

/-- An isomorphism is an affine space of dimension zero. -/
theorem _root_.BunUnipotent.isFreeExtension_of_isIso {k : Type u} [CommRing k]
    {A B : CommAlgCat.{u} k} (m : A ⟶ B) [IsIso m] :
    BunUnipotent.IsFreeExtension m (Fin.elim0 : Fin 0 → B) := fun _ i _ =>
  ⟨inv m ≫ i, ⟨IsIso.hom_inv_id_assoc m i, fun t => t.elim0⟩,
    fun _ ⟨hg, _⟩ => (IsIso.eq_inv_comp m).2 hg⟩

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X B B' P M G : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj B'] [GrpObj P] [GrpObj M]
  [GrpObj G] {ρ : B ⟶ B'} [IsMonHom ρ] [IsAffineHom B'.hom] [Flat B'.hom]
  [LocallyOfFinitePresentation B'.hom] [IsAffineHom P.hom] [Flat P.hom]
  [LocallyOfFinitePresentation P.hom] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {j : B ⟶ G} [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {L : StackLine (bunStack X G)}

/-- **Integrals over the bundles for a fibre product of groups** `B` over a bundle for `B'` are
integrals over the bundles for `P` over the induced bundle. -/
theorem exists_untwisted_of_isPullback {a : B ⟶ P} {π₁ : P ⟶ M} {i : B' ⟶ M} {j₁ : P ⟶ G}
    [IsMonHom a] [IsMonHom π₁] [IsMonHom i] [IsMonHom j₁] (hj : a ≫ j₁ = j)
    (hP : IsPullback a ρ π₁ i) {σ : M ⟶ P} (hσ : σ ≫ π₁ = 𝟙 M) {W : BunPoint X B'}
    [Algebra.Smooth k W.algebra] {p : BundlesOfType X ρ W ⥤ (squareRootGerbe L).obj}
    (κ : p ⋙ (squareRootGerbeProj L).toFunctor ≅ StructuredArrow.proj _ _ ⋙ inducedFunctor X j) :
    ∃ (p₁ : BundlesOfType X π₁ ((inducedFunctor X i).obj W) ⥤ (squareRootGerbe L).obj)
      (κ₁ : p₁ ⋙ (squareRootGerbeProj L).toFunctor ≅
        StructuredArrow.proj _ _ ⋙ inducedFunctor X j₁),
      ∀ (E : BundlesOfType X ρ W) [Algebra.Smooth k ((squareRootGerbe L).p.obj
          ((CoefficientDatum.untwisted W p κ).point.obj E))],
        IsFreeAtlas (BundlesOfType.toAlgebra X ρ W) E →
        ∃ (E₁ : BundlesOfType X π₁ ((inducedFunctor X i).obj W))
          (_ : Algebra.Smooth k (CoefficientDatum.untwisted _ p₁ κ₁).type.algebra)
          (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj
            ((CoefficientDatum.untwisted _ p₁ κ₁).point.obj E₁))),
          IsFreeAtlas (BundlesOfType.toAlgebra X π₁ _) E₁ ∧ Nonempty (p₁.obj E₁ ≅ p.obj E) ∧
          Nonempty ((CoefficientDatum.untwisted W p κ).coefficient E ≅
            (CoefficientDatum.untwisted _ p₁ κ₁).coefficient E₁) := by
  have := flat_of_section hσ
  have := locallyOfFinitePresentation_left π₁
  have : Surjective (σ.left ≫ π₁.left) := by
    rw [← Over.comp_left, hσ]
    exact inferInstanceAs (Surjective (𝟙 M.left))
  have : Surjective π₁.left := .of_comp σ.left π₁.left
  obtain ⟨β, b, hβ⟩ := exists_inducedSquare X hP.w
  have := isEquivalence_fibreProductTypes hP hβ W
  let Φ := (fibreProductTypes β W).asEquivalence
  have hθ (E : BunPoint X B) : IsIso ((inducedSteps X hj).app E) := isIso_of_map _ (by
    rw [map_inducedSteps]
    exact inferInstanceAs (IsIso (𝟙 E.algebra)))
  have : IsIso (inducedSteps X hj) := NatIso.isIso_of_isIso_app _
  let κ₁ : (Φ.inverse ⋙ p) ⋙ (squareRootGerbeProj L).toFunctor ≅
      StructuredArrow.proj _ _ ⋙ inducedFunctor X j₁ :=
    Functor.isoWhiskerLeft Φ.inverse (κ ≪≫ Functor.isoWhiskerLeft (StructuredArrow.proj _ _)
      (asIso (inducedSteps X hj)).symm) ≪≫
      Functor.isoWhiskerRight Φ.counitIso (StructuredArrow.proj _ _ ⋙ inducedFunctor X j₁)
  refine ⟨Φ.inverse ⋙ p, κ₁, fun E _ hE => ?_⟩
  let E₁ := (fibreProductTypes β W).obj E
  let Z := Φ.inverse.obj E₁
  let z : E ≅ Z := Φ.unitIso.app E
  have hZ : Algebra.Smooth k ((squareRootGerbe L).p.obj (p.obj Z)) :=
    .of_equiv (CommAlgCat.algEquivOfIso ((squareRootGerbe L).p.mapIso (p.mapIso z)))
  refine ⟨E₁, inferInstanceAs (Algebra.Smooth k W.algebra), hZ,
    hE.map_of_isEquivalence (F := fibreProductTypes β W) (p' := BundlesOfType.toAlgebra X π₁ _)
      (Iso.refl _), ⟨(p.mapIso z).symm⟩, ?_⟩
  obtain ⟨e⟩ := CoefficientDatum.nonempty_coefficient_iso_of_isFreeExtension
    (D := .untwisted W p κ) z.hom (BunUnipotent.isFreeExtension_of_isIso _)
  have h₁ : E₁.hom.map ≫ (κ₁.inv.app E₁).map = Z.hom.map ≫ (κ.inv.app Z).map := by
    have h₂ : E₁.hom.map ≫ (Φ.counitIso.inv.app E₁).right.map =
        𝟙 _ ≫ Z.hom.map ≫ (β.hom.app Z.right).map :=
      congrArg BunPoint.Hom.map (StructuredArrow.w (Φ.counitIso.inv.app E₁))
    have h₃ : (κ₁.inv.app E₁).map = (Φ.counitIso.inv.app E₁).right.map ≫
      ((inducedSteps X hj).app Z.right).map ≫ (κ.inv.app Z).map := rfl
    rw [(hβ _).1, Category.id_comp] at h₂
    rw [map_inducedSteps] at h₃
    rw [h₃]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg₂ (· ≫ ·) (h₂.trans (Category.comp_id _)) (Category.id_comp _))
  exact ⟨e ≪≫ Functor.isoWhiskerLeft (ofHalfTwisted L) (eqToIso
    (congrArg₂ (Joint.coefficient (p.obj Z))
      (congrArg CommAlgCat.Hom.hom h₁.symm) ((map_zero _).trans (map_zero _).symm)))⟩

end MainEquivalence

end
