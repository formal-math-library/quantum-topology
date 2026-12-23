import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence

/-!
# Fully faithful morphisms of prestacks in groupoids

A morphism of prestacks in groupoids is fully faithful when it is so over each algebra.  If it
reaches every point too, it has an inverse over the algebras, up to isomorphism.

## Main results

* `SatakeTheory.bijective_map_of_fibres`: full faithfulness.
* `SatakeTheory.exists_inverse`: inverses.
-/

universe u

open CategoryTheory DerivedGeometry
open LanglandsTheory.BunPicard (ReachesPoints isIso_of_isHomLift_id)

namespace SatakeTheory

variable {k : Type u} [CommRing k] {P Q : ClassicalPrestack k}
  {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}

/-- **A morphism of prestacks in groupoids is fully faithful** when it is so over each algebra. -/
theorem bijective_map_of_fibres (h : ∀ {b b' : P.obj} (φ : F.obj b ⟶ F.obj b')
      (e : Q.p.obj (F.obj b) = Q.p.obj (F.obj b')), Q.p.map φ = eqToHom e →
        ∃! ψ : b ⟶ b', F.map ψ = φ) (b b' : P.obj) :
    Function.Bijective (F.map : (b ⟶ b') → (F.obj b ⟶ F.obj b')) := by
  have hF : ∀ {a a' : P.obj} (χ : a ⟶ a'), Q.p.map (F.map χ) =
      eqToHom (F.w_obj a) ≫ P.p.map χ ≫ eqToHom (F.w_obj a').symm := fun χ =>
    CategoryTheory.Functor.congr_hom F.w χ
  have key : ∀ g : F.obj b ⟶ F.obj b', ∃! χ : b ⟶ b', F.map χ = g := fun g => by
    let α : P.p.obj b ⟶ P.p.obj b' :=
      eqToHom (F.w_obj b).symm ≫ Q.p.map g ≫ eqToHom (F.w_obj b')
    obtain ⟨c, μ, hμ⟩ := P.exists_lift b α
    have hc : P.p.obj c = P.p.obj b' := IsHomLift.codomain_eq P.p α μ
    have hμ' : P.p.map μ = α ≫ eqToHom hc.symm := by simpa using IsHomLift.fac' P.p α μ
    have hc' : Q.p.obj (F.obj c) = Q.p.obj (F.obj b') :=
      (F.w_obj c).trans (hc.trans (F.w_obj b').symm)
    obtain ⟨φ, ⟨hφ, hφ'⟩, hφu⟩ := Q.existsUnique_factor (F.map μ) g (eqToHom hc') (by
      rw [hF, hμ']
      simp [α])
    obtain ⟨ψ, hψ, hψu⟩ := h φ hc' hφ
    refine ⟨μ ≫ ψ, (F.map_comp μ ψ).trans (hψ ▸ hφ'), fun χ hχ => ?_⟩
    obtain ⟨ψ', ⟨hψ', rfl⟩, -⟩ := P.existsUnique_factor μ χ (eqToHom hc) (by
      have := (hF χ).symm.trans (congrArg Q.p.map hχ)
      rw [hμ']
      simp [α, ← this])
    exact congrArg (μ ≫ ·) (hψu ψ' (hφu _ ⟨by
      rw [hF, hψ']
      simp, (F.map_comp μ ψ').symm.trans hχ⟩))
  exact ⟨fun χ χ' e => (key (F.map χ')).unique e rfl, fun g => (key g).exists⟩

/-- **A fully faithful morphism of prestacks in groupoids that reaches every point has an
inverse.** -/
theorem exists_inverse [F.toFunctor.Full] [F.toFunctor.Faithful] (hF : ReachesPoints F) :
    ∃ G : Q.toBasedCategory ⥤ᵇ P.toBasedCategory, G.toFunctor.Full ∧ G.toFunctor.Faithful ∧
      Nonempty (G.comp F ⟶ BasedFunctor.id _) := by
  choose x φ hφ using hF
  have hi : ∀ y, IsIso (φ y) := fun y => isIso_of_isHomLift_id Q (φ y) (R := Q.p.obj y)
  have hx : ∀ y, P.p.obj (x y) = Q.p.obj y := fun y =>
    (F.w_obj (x y)).symm.trans (IsHomLift.domain_eq Q.p (𝟙 (Q.p.obj y)) (φ y))
  let G : Q.obj ⥤ P.obj :=
    { obj := x
      map {y y'} f := F.toFunctor.preimage (φ y ≫ f ≫ inv (φ y'))
      map_id y := F.toFunctor.map_injective (by simp)
      map_comp f g := F.toFunctor.map_injective (by simp) }
  have hG : ∀ {y y'} (f : y ⟶ y'), F.map (G.map f) = φ y ≫ f ≫ inv (φ y') := fun f =>
    F.toFunctor.map_preimage _
  have hp : ∀ y, Q.p.map (φ y) = eqToHom (IsHomLift.domain_eq Q.p (𝟙 (Q.p.obj y)) (φ y)) :=
    fun y => (IsHomLift.fac' Q.p (𝟙 (Q.p.obj y)) (φ y)).trans (by simp)
  have hw : G ⋙ P.p = Q.p := CategoryTheory.Functor.ext hx fun y y' f => by
    have h : P.p.map (G.map f) = eqToHom (F.w_obj (x y)).symm ≫ Q.p.map (F.map (G.map f)) ≫
        eqToHom (F.w_obj (x y')) := CategoryTheory.Functor.congr_hom F.w.symm (G.map f)
    refine h.trans ?_
    rw [hG, Functor.map_comp, Functor.map_comp, Functor.map_inv]
    simp [hp]
  refine ⟨{ toFunctor := G, w := hw }, ⟨fun {y y'} g => ⟨inv (φ y) ≫ F.map g ≫ φ y',
    F.toFunctor.map_injective ((hG _).trans (by simp))⟩⟩, ⟨fun {y y' f g} h => ?_⟩,
      ⟨{ app := φ, naturality _ _ f := ?_, isHomLift' := hφ }⟩⟩
  · have h' := (hG f).symm.trans ((congrArg F.map h).trans (hG g))
    exact (cancel_mono _).1 ((cancel_epi _).1 h')
  · change F.map (G.map f) ≫ φ _ = φ _ ≫ f
    rw [hG]
    simp

end SatakeTheory
