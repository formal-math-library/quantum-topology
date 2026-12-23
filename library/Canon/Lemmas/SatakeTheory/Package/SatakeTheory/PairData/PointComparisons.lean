import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProjectionProductUnits
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothPoint

/-!
# Inverse images along projections as products with the functions of the point

Inverse image along a projection of a product of smooth spaces is the external product with the
inverse image of the functions of the point, and carries a section `n` to `1 ⊠ n`.

## Main results

* `SatakeTheory.exists_pointUnit_comparisons`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake SmoothSpace

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] sectionsAlgebra smooth_prod

variable {k : Type u} [Field k] [CharZero k] (P Q : SmoothSpace k)

/-- The comparison along the second projection for a module isomorphic to the functions. -/
private theorem exists_snd_comparison {M : P.Modules} (φ : structureModule P.toOver ≅ M)
    {e : DSections M ⊤} (he : φ.hom.val.app (op ⊤) (oneSection P.toOver ⊤) = e) :
    ∃ lam : modulePullback (prod.snd : P.toOver ⨯ Q.toOver ⟶ Q.toOver) ≅
        (externalProduct P.toOver Q.toOver).obj M,
      ∀ (N : Q.Modules) (V : Q.toOver.left.Opens) (n : DSections N V),
        Carries (prod.snd : P.toOver ⨯ Q.toOver ⟶ Q.toOver) (lam.hom.app N) n
          ((externalPairing P.toOver Q.toOver M N).app ⊤ V e n) := by
  subst he
  exact exists_sndProductIso P.toOver Q.toOver φ

/-- The comparison along the first projection for a module isomorphic to the functions. -/
private theorem exists_fst_comparison {N : Q.Modules} (φ : structureModule Q.toOver ≅ N)
    {e : DSections N ⊤} (he : φ.hom.val.app (op ⊤) (oneSection Q.toOver ⊤) = e) :
    ∃ kap : modulePullback (prod.fst : P.toOver ⨯ Q.toOver ⟶ P.toOver) ≅
        (externalProduct P.toOver Q.toOver).flip.obj N,
      ∀ (M : P.Modules) (U : P.toOver.left.Opens) (m : DSections M U),
        Carries (prod.fst : P.toOver ⨯ Q.toOver ⟶ P.toOver) (kap.hom.app M) m
          ((externalPairing P.toOver Q.toOver M N).app U ⊤ m e) := by
  subst he
  exact exists_fstProductIso P.toOver Q.toOver φ

/-- **The comparisons along both projections for the functions of the point.** -/
theorem exists_pointUnit_comparisons :
    ∃ (lam : modulePullback (prod.snd : P.toOver ⨯ Q.toOver ⟶ Q.toOver) ≅
        (externalProduct P.toOver Q.toOver).obj
          ((modulePullback (toPoint P).map).obj (pointModule k)))
      (kap : modulePullback (prod.fst : P.toOver ⨯ Q.toOver ⟶ P.toOver) ≅
        (externalProduct P.toOver Q.toOver).flip.obj
          ((modulePullback (toPoint Q).map).obj (pointModule k))),
      (∀ (N : Q.Modules) (V : Q.toOver.left.Opens) (n : DSections N V),
        Carries (prod.snd : P.toOver ⨯ Q.toOver ⟶ Q.toOver) (lam.hom.app N) n
          ((externalPairing P.toOver Q.toOver _ N).app ⊤ V
            (transferUnitOn (toPoint P).map (pointModule k) le_rfl
              (oneSection (point k).toOver ⊤)) n)) ∧
      ∀ (M : P.Modules) (U : P.toOver.left.Opens) (m : DSections M U),
        Carries (prod.fst : P.toOver ⨯ Q.toOver ⟶ P.toOver) (kap.hom.app M) m
          ((externalPairing P.toOver Q.toOver M _).app U ⊤ m
            (transferUnitOn (toPoint Q).map (pointModule k) le_rfl
              (oneSection (point k).toOver ⊤))) :=
  have h₁ := exists_snd_comparison P Q (M := (modulePullback (toPoint P).map).obj (pointModule k))
    (transferPullbackEvalIso (toPoint P).map).symm
    (transferPullbackEvalIso_inv_one (toPoint P).map (W := ⊤) (V := ⊤) le_rfl)
  have h₂ := exists_fst_comparison P Q (N := (modulePullback (toPoint Q).map).obj (pointModule k))
    (transferPullbackEvalIso (toPoint Q).map).symm
    (transferPullbackEvalIso_inv_one (toPoint Q).map (W := ⊤) (V := ⊤) le_rfl)
  ⟨h₁.choose, h₂.choose, h₁.choose_spec, h₂.choose_spec⟩

end SatakePackage.SatakeTheory

end
