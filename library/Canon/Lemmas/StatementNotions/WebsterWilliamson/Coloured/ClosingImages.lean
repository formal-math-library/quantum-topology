import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingOpen

/-!
# Direct images on the part where characters agree

Direct images for the common zeros of coordinates are compatible with the inverse images to the part
of a quotient stack where two families of characters agree.

## Main results

* `WebsterWilliamson.QuotientStack.classMap_image`
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge

noncomputable section

namespace WebsterWilliamson.QuotientStack

/-- A square of functors and isomorphisms with a common map. -/
theorem exists_iso_square {A B A₁ B₁ : Type*} [Category* A] [Category* B] [Category* A₁]
    [Category* B₁] {V : A ⥤ B} {J : A ⥤ A₁} {I : A₁ ⥤ B₁} {J₀ : B ⥤ B₁} {G : A ⥤ B₁}
    (α : J ⋙ I ≅ G) (β : V ⋙ J₀ ≅ G) {X R : A} {X' R' : B} {X₁ : A₁} {X₁' : B₁} {v : X ⟶ R}
    {v₀ : X' ⟶ R'} {t : X' ⟶ V.obj X} [IsIso t] {ρ : V.obj R ⟶ R'} {σ : J.obj R ⟶ X₁}
    {σ₀ : J₀.obj R' ⟶ X₁'} {τ : G.obj R ⟶ X₁'} {e₁ : I.obj X₁ ≅ X₁'} {g : J.obj X ≅ X₁}
    {g₀ : J₀.obj X' ≅ X₁'} (ht : t ≫ V.map v ≫ ρ = v₀) (hg : g.hom = J.map v ≫ σ)
    (hg₀ : g₀.hom = J₀.map v₀ ≫ σ₀) (hσ : I.map σ ≫ e₁.hom = α.hom.app R ≫ τ)
    (hσ₀ : J₀.map ρ ≫ σ₀ = β.hom.app R ≫ τ) : ∃ f : G.obj X ≅ X₁',
      I.map g.hom ≫ e₁.hom = α.hom.app X ≫ f.hom ∧
        J₀.map (asIso t).symm.hom ≫ g₀.hom = β.hom.app X ≫ f.hom := by
  refine ⟨(α.app X).symm ≪≫ I.mapIso g ≪≫ e₁, by simp, ?_⟩
  have h₁ : α.inv.app X ≫ I.map g.hom ≫ e₁.hom = G.map v ≫ τ := by
    have := α.hom.naturality v
    rw [hg, I.map_comp, Category.assoc, hσ]
    simp only [Functor.comp_map] at this
    rw [reassoc_of% this, α.inv_hom_id_app_assoc]
  have h₂ : (asIso t).symm.hom ≫ v₀ = V.map v ≫ ρ := by
    rw [← ht]
    exact (asIso t).inv_hom_id_assoc _
  have h₃ := β.hom.naturality v
  simp only [Functor.comp_map] at h₃
  rw [hg₀, ← J₀.map_comp_assoc, h₂, J₀.map_comp_assoc, hσ₀, reassoc_of% h₃, ← h₁]
  rfl

open Charts

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {S U : QuotientStack k} {N : ℕ}

variable (F ℓ) in
/-- The restrictions of the regular sheaves to the zeros of coordinates, for an inverse image. -/
def zeroCubeMapIso {S' : QuotientStack k} {θ : Fin N → Character S} {θ' : Fin N → Character S'}
    {ψ : Map S S'} (hψ : ψ.IsSmooth) {hθ : ∀ i, (θ' i).pullback ψ = θ i}
    (hΨ : (lineSum.map ψ hθ).IsSmooth) : zeroCube F ℓ θ ≅ zeroCube F ℓ θ' ⋙ inverseImage hΨ ℤ_[ℓ] :=
  have (I : Finset (Fin N)) : IsIso ((zeroCubeHom F ℓ hψ hΨ).app I) :=
    lineSum.isIso_zerosHom _ _ _ _ _ I
  have := NatIso.isIso_of_isIso_app (zeroCubeHom F ℓ hψ hΨ)
  asIso (zeroCubeHom F ℓ hψ hΨ)

variable {φ : Map U S} {χ χ' : Fin N → Character S} (h : φ.IsClosing χ χ') {O : OpenPart U}
  {P : OpenPart S} {φ₀ : Map (Weil.openSubstack O) (Weil.openSubstack P)}
  {χ₀ χ₀' : Fin N → Character (Weil.openSubstack P)} (h₀ : φ₀.IsClosing χ₀ χ₀')
  (hc : P.inclusion.comp φ₀ = φ.comp O.inclusion)
  {hθ : ∀ s, (χ s / χ' s).pullback P.inclusion = χ₀ s / χ₀' s}
  (hΨ : (lineSum.map P.inclusion hθ).IsSmooth)

include hc in
theorem exists_cyclesIso_square (hψ : (h.toLineSum.comp O.inclusion).IsSmooth) :
    ∃ f : (inverseImage hψ ℤ_[ℓ]).obj (cubeCycles (zeroCube F ℓ fun s ↦ χ s / χ' s)) ≅
        regularSheaf (Weil.openSubstack O) F ℓ,
      (inverseImage O.isSmooth_inclusion ℤ_[ℓ]).map (h.cyclesIso F ℓ).hom ≫
        (regularIso F O.isSmooth_inclusion ℓ).hom =
          (Classes.compIso F ℓ @O.isSmooth_inclusion @h.isSmooth_toLineSum @hψ rfl).hom.app _ ≫
            f.hom ∧
      (inverseImage h₀.isSmooth_toLineSum ℤ_[ℓ]).map
        (asIso (functorCyclesMap (inverseImage hΨ ℤ_[ℓ])
          (vertexMap _ (zeroCubeMapIso F ℓ P.isSmooth_inclusion hΨ).hom) (0 : ℕ))).symm.hom ≫
            (h₀.cyclesIso F ℓ).hom =
          (Classes.compIso F ℓ @h₀.isSmooth_toLineSum @hΨ @hψ
            (h₀.map_comp_toLineSum h hc.symm hθ)).hom.app _ ≫ f.hom := by
  have hj : h.toLineSum.IsSmooth := h.isSmooth_toLineSum
  have hj₀ : h₀.toLineSum.IsSmooth := h₀.isSmooth_toLineSum
  exact exists_iso_square (Classes.compIso F ℓ @O.isSmooth_inclusion @hj @hψ rfl)
    (Classes.compIso F ℓ @hj₀ @hΨ @hψ (h₀.map_comp_toLineSum h hc.symm hθ))
    (functorCyclesMap_comp_zeroCubeIso P.isSmooth_inclusion hΨ) h.cyclesIso_hom h₀.cyclesIso_hom
    (ChernClasses.map_regularIso_compIso @hj @O.isSmooth_inclusion @hψ rfl)
    (ChernClasses.map_regularIso_compIso @hΨ @hj₀ @hψ (h₀.map_comp_toLineSum h hc.symm hθ))

variable [IsAlgClosed F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {m : ℕ} (D : P.Coordinates m) (D' : O.Coordinates m)
  {β : Map D'.base D.base} (hβ : β.IsSmooth) {hw : ∀ i, (D.weight i).pullback β = D'.weight i}
  (hD : (lineSum.map β hw).comp D'.map = D.map.comp φ)

include hc hβ hD in
/-- The direct image on the part where characters agree. -/
theorem classMap_image {b : ℤ} {ε n p : ℕ} (hp : n + m = p) (hb : b + n + m = b + p)
    (hn : 2 * n + ε + 2 * m = 2 * p + ε)
    (w : Ext (C := Sheaf (etaleTopology (lineSum fun s ↦ χ₀ s / χ₀' s) F) (ModuleCat.{0} ℤ_[ℓ]))
      (cubeCycles (zeroCube F ℓ fun s ↦ χ₀ s / χ₀' s)) (constantSheaf F ℓ ∅ (b + n)) (2 * n + ε)) :
    h.classMap F ℓ b ε p ((extLift ℤ_[ℓ] (inverseImage hΨ ℤ_[ℓ]) (asIso (functorCyclesMap
      (inverseImage hΨ ℤ_[ℓ]) (vertexMap _ (zeroCubeMapIso F ℓ P.isSmooth_inclusion hΨ).hom)
        (0 : ℕ))).symm (constantIso F hΨ ℓ (b + n)) (constantRestriction F ℓ (Set.empty_subset _) _)
          (lineSum.bijective_mapExtAddHom_map hΨ
            (D.comp (lineSum.isAffineBundle_projection _).isSmooth).containsZeros _ _) _ w).comp
              (c.zerosClass (D.comp (lineSum.isAffineBundle_projection _).isSmooth) hb) hn) =
      c.gysinPiece D' b ε hp (h₀.classMap F ℓ b ε n w) := by
  have hj : h.toLineSum.IsSmooth := h.isSmooth_toLineSum
  have hj₀ : h₀.toLineSum.IsSmooth := h₀.isSmooth_toLineSum
  have hψ : (h.toLineSum.comp O.inclusion).IsSmooth := hj.comp O.isSmooth_inclusion
  let D₁ := D.comp (lineSum.isAffineBundle_projection fun s ↦ χ s / χ' s).isSmooth
  have hD₁ : (lineSum.map β hw).comp D'.map = D₁.map.comp h.toLineSum := hD
  obtain ⟨f, hf, hf'⟩ := exists_cyclesIso_square h h₀ hc hΨ hψ (F := F) (ℓ := ℓ)
  refine (extMap_comp ℤ_[ℓ] (inverseImage hj ℤ_[ℓ])
    (locusIso F ℓ hj (ChernClasses.isPreimage_zeros D₁ D' hw hD₁) (b + n)) _ _ _ hn).trans ?_
  exact congrArg₂ (Ext.comp · · hn) (extMap_extLift_locus @hΨ @O.isSmooth_inclusion @hj @hj₀
    (ChernClasses.isPreimage_zeros D₁ D' hw hD₁) @hψ rfl (h₀.map_comp_toLineSum h hc.symm hθ) hf hf'
      _ (D'.containsZeros.bijective_mapExtAddHom _ _) w)
    (c.locusTwistMap_zerosClass D₁ D' hj hβ hw hD₁ hb)

end WebsterWilliamson.QuotientStack
