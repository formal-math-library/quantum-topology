import Canon.Lemmas.LanglandsStatement.Whittaker.SectionAtlas
import Canon.Lemmas.SatakeTheory.TorusTorsors.TwistExistence
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Sections of the lines of twists

Twists by antidominant divisors have no more sections of the lines of the positive roots.

## Main result

* `LanglandsStatement.CharacterPair.IsTwist.finrank_sections_le`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra Module
open AlgebraicGeometry.SplitTorus CurveBridge

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) {L L' : X.Modules}

/-- A map of lines is injective on sections if it is not zero at some section. -/
theorem injective_sectionsFunctor_map (hL : HasLineFrames L) (hL' : HasFrames L') {φ : L ⟶ L'}
    {U : X.Opens} [Nonempty U] {s : Γ(L, U)} (hs : φ.app U s ≠ 0) :
    Function.Injective ((Scheme.Modules.sectionsFunctor f).map φ) := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have := isSimpleModule_iff_finrank_eq_one.2 hL.finrank_eq_one
  refine (injective_iff_map_eq_zero ((Scheme.Modules.sectionsFunctor f).map φ).hom).2
    fun (x : Γ(L, ⊤)) (hx : φ.app ⊤ x = 0) => show x = 0 from toFibre_injective hL.hasFrames ⊤
      (LinearMap.injective_of_ne_zero (f := fibreMap φ) (fun h => hs ?_) ?_)
  · refine toFibre_injective hL' U ?_
    rw [← fibreMap_toFibre, h, map_zero, LinearMap.zero_apply]
  · rw [fibreMap_toFibre, hx, map_zero, map_zero, map_zero]

end ClassicalLanglands.CurveBridge

namespace LanglandsStatement.CharacterPair

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {w w' : CharacterPair P X}

/-- **Twists by antidominant divisors** have no more sections of the lines of the positive roots. -/
theorem IsTwist.finrank_sections_le {D : (testScheme (.of k k) ⟶ X) →₀ (Λ →+ ℤ)}
    (hD : ∀ p, P.IsDominant (D p)) (h : w.IsTwist w' (-D)) {β : Λ} (hβ : β ∈ P.positiveRoots) :
    finrank k ((Scheme.Modules.sectionsFunctor X.hom).obj
        (w'.torsor.associatedBundle (FDComod.character k β))) ≤
      finrank k ((Scheme.Modules.sectionsFunctor X.hom).obj
        (w.torsor.associatedBundle (FDComod.character k β))) := by
  have := StatementNotions.isIntegral_of_curve X.hom
  have := StatementNotions.isLocallyNoetherian_of_curve X.hom
  obtain ⟨U, _, σ, hσ, σ', hσ', -, h⟩ := h
  have hs' := isTrivializingSection_sectionFrame w'.torsor hσ' β
  obtain ⟨φ, hφ⟩ := exists_hom_app_eq X.hom (hasLineFrames_associatedBundle w'.torsor β)
    (hasLineFrames_associatedBundle w.torsor β) (isTrivializingSection_ne_zero hs')
    (s' := sectionFrame w.torsor hσ β) fun _ x hx => by
      obtain ⟨p, hp⟩ := (curvePointEquiv X).surjective ⟨x, hx⟩
      obtain rfl : p.left (IsLocalRing.closedPoint k) = x := congrArg Subtype.val hp
      have h1 : 0 ≤ D p β := hD p β hβ
      rw [h β p, Finsupp.neg_apply, AddMonoidHom.neg_apply]
      omega
  obtain ⟨U₀, U₁, c, hc⟩ := BunUnipotent.TwoCharts.exists_sectionCharts w.torsor
  have := (hc β).1
  have := (hc β).2.2.some.finiteDimensional
  exact LinearMap.finrank_le_finrank_of_injective (injective_sectionsFunctor_map X.hom
    (hasLineFrames_associatedBundle w'.torsor β)
      (hasLineFrames_associatedBundle w.torsor β).hasFrames
      (hφ ▸ isTrivializingSection_ne_zero (isTrivializingSection_sectionFrame w.torsor hσ β)))

end LanglandsStatement.CharacterPair

end
