import Canon.Lemmas.MainEquivalence.Push.DivisorSteps

/-!
# The lines of a constant type

Bundles for a torus on a curve whose constant families are isomorphic have isomorphic lines.

## Main result

* `MainEquivalence.nonempty_associatedBundle_iso_of_constantType`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsTheory.BunPicard
open AlgebraicGeometry.Scheme (LineClass)
open SatakeTheory.Tori (lineClassAlong mk_characterLine_of_mapOver)

namespace MainEquivalence

/-- Bundles for a torus whose constant families are isomorphic have isomorphic lines. -/
theorem nonempty_associatedBundle_iso_of_constantType {k H Λ : Type u} [Field k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {X : Over (Spec (CommRingCat.of k))} {P : BorelTorus k H Λ}
    {F F' : SchemeTorsor P.torusGroup X} (e : constantType F ≅ constantType F') (χ : Λ) :
    Nonempty (F'.associatedBundle (FDComod.character k χ) ≅
      F.associatedBundle (FDComod.character k χ)) := by
  let e₀ : X ⟶ X ⊗ (algSpec (.of k)).obj (op (.of k k)) :=
    lift (𝟙 X) ((isTerminalAlgSpec (A := .of k k) Function.bijective_id).from X)
  have he : e₀ ≫ fst _ _ = 𝟙 X := lift_fst _ _
  have h := congrArg (LineClass.along e₀)
    (mk_characterLine_of_mapOver (inducedMapOver (characterMap k χ) e.hom.torsor))
  have h₁ (F₁ : SchemeTorsor P.torusGroup X)
      {f : X ⟶ X ⊗ (algSpec (.of k)).obj (op (.of k k))} (hf : f ≫ fst _ _ = 𝟙 X) :
      LineClass.along f (lineClassAlong (characterMap k χ) (constantType F₁).torsor) =
        lineClassAlong (characterMap k χ) F₁ :=
    (along_lineClassAlong_pullback_fst F₁).trans (by rw [hf]; exact LineClass.pullback_id _)
  have h₂ : lineClassAlong (characterMap k χ) F' = lineClassAlong (characterMap k χ) F :=
    (h₁ F' he).symm.trans (h.trans ((LineClass.along_along _ _ _).trans
      (h₁ F (by rw [Category.assoc, whiskerLeft_fst, he]))))
  exact ⟨(nonempty_characterLine_iso F' χ).some.symm ≪≫ (LineClass.mk_eq_mk_iff.1 h₂).some ≪≫
    (nonempty_characterLine_iso F χ).some⟩

end MainEquivalence

end
