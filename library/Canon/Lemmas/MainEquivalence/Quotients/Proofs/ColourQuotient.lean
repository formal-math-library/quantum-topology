import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActedSheaves
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.DescendedArrows
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphMaps

/-!
# Invariant arrows from a sheaf that descends

Let a scheme be finite over another one with a finite group acting, such that the geometric points
over one of the quotient are an orbit.  Let a sheaf with an action, in the monoidal category of
sheaves on the de Rham prestack, come from a crystal on the quotient, compatibly with the actions.
Invariant maps from it to inverse images of crystals are those of crystals on the quotient.

## Main definitions and results

* `SatakeTheory.MainEquivalence.quotientArrows`: the action on arrows to crystals from the quotient.
* `SatakeTheory.MainEquivalence.existsUnique_comp_colourPullback_map_eq`: invariant arrows.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite LanglandsTheory LanglandsSpectral
open DerivedGeometry.Prestack (schemeDeRham sheafPullback)

namespace SatakeTheory.MainEquivalence

section Transfer

variable {A C C' H : Type*} [Category* A] [Category* C] [Category* C'] [Group H] {P : H → C ⥤ C}
  {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {P' : H → C' ⥤ C'} {hP' : ∀ σ τ, P' τ ⋙ P' σ = P' (σ * τ)}
  {s : A ⥤ C} (hs : ∀ σ, s ⋙ P σ = s) {s' : A ⥤ C'} (hs' : ∀ σ, s' ⋙ P' σ = s') {θ : C ⥤ C'}
  [θ.Full] [θ.Faithful] (h : s ⋙ θ = s') (hθ : ∀ σ, P σ ⋙ θ = θ ⋙ P' σ)

include h hθ in
/-- Invariant arrows from an object that descends, read in another category. -/
theorem ActedObject.existsUnique_comp_map_eq {N N' : A}
    (key : ∀ {φ : s.obj N ⟶ s.obj N'}, ((ofFixed (hP := hP) hs N).onArrows hs).IsInvariant φ →
      ∃! ψ, s.map ψ = φ) {c : ActedObject P' hP'} {e : c.obj ⟶ s'.obj N} [IsIso e]
    (he : (c.onArrows hs').IsInvariant e) {φ : c.obj ⟶ s'.obj N'}
    (hφ : (c.onArrows hs').IsInvariant φ) : ∃! ψ : N ⟶ N', e ≫ s'.map ψ = φ := by
  subst h
  have h₁ := ActedObject.isInvariant_of_comp hs' he (φ := inv e ≫ φ)
    (by rwa [IsIso.hom_inv_id_assoc])
  obtain ⟨φ', hφ'⟩ := θ.map_surjective (X := s.obj N) (Y := s.obj N') (inv e ≫ φ)
  obtain ⟨ψ, hψ, hψ'⟩ := key (φ := φ') fun σ => θ.map_injective (by
    have h₂ := Functor.congr_hom (hθ σ) φ'
    have h₃ := h₁ σ
    simp only [Functor.comp_obj, Functor.comp_map, onArrows, ofFixed, restrictArrow, ← hφ']
      at h₂ h₃ ⊢
    simp only [Functor.map_comp, eqToHom_map, eqToIso.hom, h₂] at h₃ ⊢
    simpa using h₃)
  have h₄ (χ : N ⟶ N') : e ≫ (s ⋙ θ).map χ = φ ↔ s.map χ = φ' := by
    rw [← IsIso.eq_inv_comp, ← hφ']
    exact θ.map_injective.eq_iff
  exact ⟨ψ, (h₄ ψ).2 hψ, fun χ hχ => hψ' χ ((h₄ χ).1 hχ)⟩

end Transfer

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback of sheaves, read in the monoidal categories. -/
theorem sheafPullback_comp_toSheafColours {Y Z : Prestack k} (φ : Y ⟶ Z) :
    sheafPullback φ ⋙ toSheafColours Y = toSheafColours Z ⋙ colourPullback φ :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (colourPullback_map_toSheafColours φ f).symm

variable {T S : Over (Spec (CommRingCat.of k))} {q : T ⟶ S}
  {G : Type*} [Group G] {a : G → (T ⟶ T)} (haq : ∀ w, a w ≫ q = q)

/-- The action of a group on arrows from a sheaf to crystals from a quotient. -/
abbrev quotientArrows {hs : ∀ v w, (schemeDeRham k).map (a v) ≫ (schemeDeRham k).map (a w) =
      (schemeDeRham k).map (a (v * w))}
    (M : ActedSheaf (s := fun w => (schemeDeRham k).map (a w)) hs) :
    ArrowAction (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map q)) M.obj G :=
  M.onArrows fun w => congrArg (toSheafColours _ ⋙ ·) (colourPullback_of_comp
    (((schemeDeRham k).map_comp _ _).symm.trans (congrArg _ (haq w))))

/-- **Invariant arrows from a sheaf that descends** along a quotient by a finite group. -/
theorem existsUnique_comp_colourPullback_map_eq [IsFinite q.left] (hS : IsSeparatedFiniteType S)
    [Finite G] (ha : ∀ v w, a v ≫ a w = a (v * w))
    (hq : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ S),
        ∃ x, x ≫ q = y ∧ ∀ x', x' ≫ q = y → ∃ w, x ≫ a w = x')
    {M : ActedSheaf (s := fun w => (schemeDeRham k).map (a w)) fun v w =>
      ((schemeDeRham k).map_comp _ _).symm.trans (congrArg _ (ha v w))} {N N' : SchemeCrystals S}
    {e : M.obj ⟶ (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map q)).obj N} [IsIso e]
    (he : (quotientArrows haq M).IsInvariant e)
    {φ : M.obj ⟶ (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map q)).obj N'}
    (hφ : (quotientArrows haq M).IsInvariant φ) :
    ∃! ψ : N ⟶ N', e ≫ (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map q)).map ψ = φ := by
  let θ : SchemeCrystals T ⥤ sheafColours ((schemeDeRham k).obj T) := toSheafColours _
  have : θ.IsEquivalence := isEquivalence_toSheafColours ((schemeDeRham k).obj T)
  exact ActedObject.existsUnique_comp_map_eq (θ := θ) (fun w => schemeInverse_of_comp (haq w)) _
    (sheafPullback_comp_toSheafColours ((schemeDeRham k).map q))
    (fun w => sheafPullback_comp_toSheafColours ((schemeDeRham k).map (a w)))
    (existsUnique_schemeInverse_map_eq hS ha haq hq) he hφ

end SatakeTheory.MainEquivalence
