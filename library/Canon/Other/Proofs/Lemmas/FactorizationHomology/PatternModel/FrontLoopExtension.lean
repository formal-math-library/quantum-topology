import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscConnectivity
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.Crossings
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Pattern.LoopOperation

/-!
# Transformations of cocones on the surface of a gluing pattern from one disc

The motions of the standard families of discs on the surface of a gluing pattern are generated,
through their shadows, by straight motions, half turns, turns of one disc and crossings of bands. A
transformation at the front disc which commutes with the loops of two discs round the handles thus
commutes with all of them, and extends to the cocones.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main results

* `Canon.GluingPattern.exists_transformation_of_frontLoop`
* `Canon.GluingPattern.exists_hom_of_frontLoop`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe w v u uE uM

open ModuleCocone (standard)

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]

namespace DiscCocone

variable {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {σ σ' : DiscCocone k A E o}
  {e₁ : DiscEmbeddings o 1} {η : σ.oneDisc e₁ ⟶ σ'.oneDisc e₁}
  {p : standard e₁ 2 ⟶ standard e₁ 2}

/-- A transformation at one disc which commutes with the action of a motion of two discs commutes,
extended to the standard pair, with the motion. -/
theorem map_comp_standardExtension_two
    (h : ∀ x y, η.app (x ⊗ y) ≫ σ'.loopMap p x y = σ.loopMap p x y ≫ η.app (x ⊗ y)) :
    (σ.value 2).map p ≫ standardExtension σ σ' η 2 =
      standardExtension σ σ' η 2 ≫ (σ'.value 2).map p := by
  have hat (x y : A) : σ.pairLoopAt p x y ≫ η.app (x ⊗ (y ⊗ 𝟙_ A)) =
      η.app (x ⊗ (y ⊗ 𝟙_ A)) ≫ σ'.pairLoopAt p x y := by
    have e (τ : DiscCocone k A E o) (q : standard e₁ 2 ⟶ standard e₁ 2) :
        τ.pairLoopAt q x y = (τ.oneDisc e₁).map (x ◁ (ρ_ y).hom) ≫ τ.loopMap q x y ≫
          (τ.oneDisc e₁).map (x ◁ (ρ_ y).inv) := by
      simp only [loopMap, Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp]
      simp
    rw [e σ p, e σ' p]
    simp only [Category.assoc, η.naturality]
    rw [← reassoc_of% h x y, η.naturality_assoc]
  have hpair : σ.pairLoop p ≫ Functor.whiskerLeft (DiscTuple.tensor A 2) η =
      Functor.whiskerLeft (DiscTuple.tensor A 2) η ≫ σ'.pairLoop p := by
    refine NatTrans.ext (funext fun X => ?_)
    rw [show X = ![X 0, X 1] from funext fun i => by fin_cases i <;> rfl]
    exact hat _ _
  simp only [pairLoop, Category.assoc, Iso.inv_comp_eq] at hpair
  simp only [standardExtension, Category.assoc]
  rw [reassoc_of% hpair]
  simp

end DiscCocone

namespace GluingPattern

open DiscCocone (comparablePaths standardExtension)

variable {n : ℕ} {P : GluingPattern n} {σ σ' : DiscCocone k A E P.orientation}

variable (P) in
/-- Families of discs on the surface form path connected spaces. -/
theorem pathConnectedSpace_discEmbeddings_pattern :
    ∀ r, PathConnectedSpace (DiscEmbeddings P.orientation r) := fun r =>
  pathConnectedSpace_discEmbeddings (Set.eq_univ_of_forall P.mem_manifoldInterior) P.orientation r

/-- Commuting with the loops round the handles is commuting with every motion of a standard
family to itself. -/
theorem map_comp_standardExtension_of_frontLoop
    {η : σ.oneDisc P.frontDisc ⟶ σ'.oneDisc P.frontDisc}
    (h : ∀ a x y, η.app (x ⊗ y) ≫ σ'.loopMap (P.discFrontLoop a) x y =
      σ.loopMap (P.discFrontLoop a) x y ≫ η.app (x ⊗ y))
    (r : ℕ) (p : standard P.frontDisc r ⟶ standard P.frontDisc r) :
    (σ.value r).map p ≫ standardExtension σ σ' η r =
      standardExtension σ σ' η r ≫ (σ'.value r).map p := by
  have hloop (a : Fin n) : comparablePaths (comparison η) 2 (P.discFrontLoop a) := by
    show _ ≫ comparison η 2 (standard P.frontDisc 2) =
      comparison η 2 (standard P.frontDisc 2) ≫ _
    rw [comparison_standard]
    exact DiscCocone.map_comp_standardExtension_two (h a)
  have hall {c c' : P.PointFamily r} (γ : Path c c') : HoldsAlong (preserved η r) γ :=
    holdsAlong_of_generators (fun f hf => preserved_inv f hf) preserved_canonicalPath
      preserved_halfTurn (fun a j ν hv => preserved_crossingPath (hloop a) hv)
      preserved_framingTurn γ
  obtain ⟨γ, hγ⟩ : ∃ γ : Path (P.shadow r (standard P.frontDisc r).as)
      (P.shadow r (standard P.frontDisc r).as), pathHom γ = shadowClass p :=
    Quotient.exists_rep (shadowClass p)
  have hp := hall γ p rfl rfl (by
    rw [straightHom_self]
    exact hγ.symm.trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
  show _ = _
  rw [← comparison_standard η r]
  exact hp

/-- A transformation at the front disc which commutes with the loops round the handles extends to
the cocones. -/
theorem exists_transformation_of_frontLoop (η : σ.oneDisc P.frontDisc ⟶ σ'.oneDisc P.frontDisc)
    (h : ∀ a x y, η.app (x ⊗ y) ≫ σ'.loopMap (P.discFrontLoop a) x y =
      σ.loopMap (P.discFrontLoop a) x y ≫ η.app (x ⊗ y)) :
    ∃ t : σ.Transformation σ', t.atOneDisc P.frontDisc = η :=
  have := P.pathConnectedSpace_discEmbeddings_pattern
  DiscCocone.exists_transformation_of_oneDisc (map_comp_standardExtension_of_frontLoop h)

/-- An isomorphism at the front disc which commutes with the loops round the handles extends to
an isomorphism of the cocones. -/
theorem exists_hom_of_frontLoop (ζ : σ.oneDisc P.frontDisc ≅ σ'.oneDisc P.frontDisc)
    (h : ∀ a x y, ζ.hom.app (x ⊗ y) ≫ σ'.loopMap (P.discFrontLoop a) x y =
      σ.loopMap (P.discFrontLoop a) x y ≫ ζ.hom.app (x ⊗ y)) :
    ∃ f : σ.Hom σ', f.toTransformation.atOneDisc P.frontDisc = ζ.hom :=
  have := P.pathConnectedSpace_discEmbeddings_pattern
  DiscCocone.nonempty_hom_of_oneDisc ζ (map_comp_standardExtension_of_frontLoop h)

end GluingPattern

end Canon

end
