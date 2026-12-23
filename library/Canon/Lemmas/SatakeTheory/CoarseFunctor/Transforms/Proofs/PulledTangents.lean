import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.InvariantCovectors

/-!
# Covectors of inverse images on affine schemes

A covector of a crystal on an affine scheme pulls back to a covector of the inverse image of the
crystal along a smooth map, with the values on the images of tangent vectors.

## Main result

* `SatakeTheory.Transforms.exists_isAlgebraCovector_pull`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- Isomorphic crystals have the same covectors. -/
theorem IsAlgebraCovector.of_actionIso {A K : CommAlgCat.{u} k} {B : Type u} [CommRing B]
    [Algebra k B] [IsNoetherianRing B] {M N : Crystals (schemePoints (testScheme A))}
    {α : B →ₐ[k] End M} {β : B →ₐ[k] End N} {φ : A ⟶ K} {ξ : Covector (algPoint φ)}
    (hξ : IsAlgebraCovector α ξ) (h : ActionIso α β) : IsAlgebraCovector β ξ := by
  obtain ⟨hK, hK', χ, hχ⟩ := hξ
  have : IsDomain ((schemePoints (testScheme A)).p.obj (algPoint φ)) := hK.isDomain
  exact ⟨hK, hK', χ, h.isCharacteristic_iff.1 hχ⟩

/-- **Covectors of inverse images** along smooth maps of affine schemes: a covector of a crystal
pulls back. -/
theorem exists_isAlgebraCovector_pull {A Q K : CommAlgCat.{u} k} (hQ : Algebra.Smooth k Q)
    {q : A ⟶ Q} (hq : q.hom.toRingHom.Smooth) {B : Type u} [CommRing B] [Algebra k B]
    [IsNoetherianRing B]
    {M : Crystals (schemePoints (testScheme A))} {α : B →ₐ[k] End M} {φ : A ⟶ K} {ψ : Q ⟶ K}
    (hψ : q ≫ ψ = φ) {ξ : Covector (algPoint φ)} (hξ : IsAlgebraCovector α ξ) :
    ∃ ξ' : Covector (algPoint ψ),
      IsAlgebraCovector (mapAction (Crystals.pull (schemeMap (testHom q))) α) ξ' ∧
        ∀ (d : Q ⟶ dual K) (hd : d ≫ dualπ K = ψ) (d' : A ⟶ dual K) (hd' : d' ≫ dualπ K = φ),
          q ≫ d = d' → tangentValue ξ' d hd = tangentValue ξ d' hd' := by
  have key {y : testScheme K ⟶ testScheme A} (hy : testHom ψ ≫ testHom q = y)
      {ξ : Covector (X := schemePoints (testScheme A)) ⟨K, y⟩}
      (hξ : MainEquivalence.IsCovectorOf
        (mapAction (Crystals.toStable (schemePoints (testScheme A))) α) ξ) :
      ∃ ξ' : Covector (algPoint ψ),
        IsAlgebraCovector (mapAction (Crystals.pull (schemeMap (testHom q))) α) ξ' ∧
          ∀ (D : tangentVectors ψ.hom)
            (g : (algPoint (𝟙 A) : (schemePoints (testScheme A)).obj) ⟶ ⟨K, y⟩)
            (E : tangentVectors ((schemePoints (testScheme A)).p.map g).hom),
            (∀ a : A, E.1 a = D.1 (q.hom a)) →
              ξ'.toFun (w := algPoint (𝟙 Q)) ⟨ψ, (PuncturedDiscData.testHom_comp (𝟙 Q) ψ).symm.trans
                (congrArg testHom (Category.id_comp ψ))⟩ D = ξ.toFun g E := by
    subst hy
    let X := schemePoints (testScheme Q)
    let Y := schemePoints (testScheme A)
    let F := schemeMap (testHom q)
    let x : X.obj := algPoint ψ
    have hS : AlgebraicGeometry.Smooth (testScheme Q).hom := (smooth_iff_algSpec _).1 ‹_›
    obtain ⟨hK, hK', χ, hξ⟩ := hξ
    have hx : IsField (X.p.obj x) := hK
    have := hx.isDomain
    have : IsDomain (Y.p.obj (F.obj x)) := hx.isDomain
    have h₁ : Crystals.IsCharacteristic (x := x) (mapAction (Crystals.pull F) α) χ
        (Covector.pullback F (x := x) ξ) :=
      (isCharacteristic_pullback_iff (isFormallySmooth_schemeMap hq)
        (hasFibreProducts_schemePoints _) (hasFibreProducts_schemePoints _) hx
        (hasChartAt_schemePoints hx)).2 hξ
    refine ⟨Covector.pullback F (x := x) ξ, ⟨hK, hK', χ, h₁⟩, fun D g E hE => ?_⟩
    let q' : (algPoint (𝟙 Q) : X.obj) ⟶ x := ⟨ψ, (PuncturedDiscData.testHom_comp (𝟙 Q) ψ).symm.trans
      (congrArg testHom (Category.id_comp ψ))⟩
    have hu : testHom q ≫ testHom (𝟙 A) = testHom (𝟙 Q) ≫ testHom q := by
      rw [← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp, Category.comp_id,
        Category.id_comp]
    let b : (algPoint (𝟙 A) : Y.obj) ⟶ F.obj (algPoint (𝟙 Q)) := ⟨q, hu⟩
    have hg : b ≫ F.map q' = g := by
      have h₂ : testHom (q ≫ ψ) = testHom (𝟙 A ≫ g.1) := (PuncturedDiscData.testHom_comp q ψ).trans
        (g.2.symm.trans (PuncturedDiscData.testHom_comp (𝟙 A) g.1).symm)
      exact CategoryOfElements.ext _ _ _ ((congrArg Quiver.Hom.unop
        ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective h₂)).trans
          (Category.id_comp _))
    subst hg
    exact Covector.toFun_pullback F q' b ξ D E hE
  obtain ⟨ξ', h₁, h₂⟩ :=
    key ((PuncturedDiscData.testHom_comp q ψ).symm.trans (congrArg testHom hψ)) hξ
  let g : (algPoint (𝟙 A) : (schemePoints (testScheme A)).obj) ⟶ algPoint φ :=
    ⟨φ, (PuncturedDiscData.testHom_comp (𝟙 A) φ).symm.trans (congrArg testHom (Category.id_comp φ))⟩
  exact ⟨ξ', h₁, fun d hd d' hd' h => h₂ (dualTangent d hd) g (dualTangent (q := φ) d' hd') fun a =>
    congrArg (fun f => (f.hom a).snd) h.symm⟩

end SatakeTheory.Transforms

end
