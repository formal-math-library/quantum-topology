import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.MainEquivalence.Chart.TorusFrame
import Canon.Lemmas.MainEquivalence.Groups.IsogenyCoweights
import Canon.Lemmas.SatakeTheory.TorusTorsors.Unique
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.Lemmas.StatementNotions.InducedBundle.AssociatedBundle

/-!
# Maps of torus bundles along an isogeny

An isogeny of pinned groups gives a map of their tori.  The torus bundle `ρ(ω)` of the second group
is the push-out of that of the first one, so there is an equivariant map between them, which takes
frames to frames.

## Main definitions

* `MainEquivalence.VacuumUnique.TorusBundleMap`: equivariant maps of torus bundles.
* `MainEquivalence.VacuumUnique.TorusBundleMap.frame`: the image of a frame.

## Main results

* `MainEquivalence.VacuumUnique.nonempty_torusBundleMap_of_sums`: the bundles `ρ(ω)`.
* `MainEquivalence.VacuumUnique.nonempty_torusBundleMap`: isogenous groups.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement LanglandsTheory.BunPicard

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] {X₁ X₂ : Type u} [AddCommGroup X₁] [AddCommGroup X₂]

variable (k) in
/-- The map of tori of a map of characters. -/
abbrev torusMap (f : X₂ →+ X₁) :
    (Spec (.of (AddMonoidAlgebra k X₁))).asOver (Spec (CommRingCat.of k)) ⟶
      (Spec (.of (AddMonoidAlgebra k X₂))).asOver (Spec (CommRingCat.of k)) :=
  algHomEquivSpec (AddMonoidAlgebra.mapDomainBialgHom k f :
    AddMonoidAlgebra k X₂ →ₐ[k] AddMonoidAlgebra k X₁)

variable (k) in
/-- The restriction of a character along a map of tori. -/
theorem restrict_character (f : X₂ →+ X₁) (χ : X₂) : (FDComod.character k χ).restrict
    (AddMonoidAlgebra.mapDomainBialgHom k f).toCoalgHom = FDComod.character k (f χ) := by
  have h : (AddMonoidAlgebra.mapDomainBialgHom k f).toCoalgHom.toLinearMap.lTensor k ∘ₗ
        (TensorProduct.mk k k (AddMonoidAlgebra k X₂)).flip (AddMonoidAlgebra.single χ 1) =
      (TensorProduct.mk k k (AddMonoidAlgebra k X₁)).flip (AddMonoidAlgebra.single (f χ) 1) :=
    LinearMap.ext_ring
      (congrArg ((1 : k) ⊗ₜ[k] ·) (AddMonoidAlgebra.mapDomainBialgHom_single _ _ _))
  simp only [FDComod.restrict, FDComod.character]
  congr 2

variable (k) in
/-- The image of a point of a torus along a map of tori. -/
theorem lift_comp_mapDomainBialgHom {A : Type*} [CommRing A] [Algebra k A] (f : X₂ →+ X₁)
    (t : Multiplicative X₁ →* A) : (AddMonoidAlgebra.lift k A X₁ t).comp
      (AddMonoidAlgebra.mapDomainBialgHom k f : AddMonoidAlgebra k X₂ →ₐ[k] AddMonoidAlgebra k X₁) =
        AddMonoidAlgebra.lift k A X₂ (t.comp f.toMultiplicative) :=
  (AddMonoidAlgebra.lift k _ X₂).symm.injective (MonoidHom.ext fun x => by simp)

variable [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}
  {F₁ : SchemeTorsor P₁.toBorelTorus.torusGroup X} {F₂ : SchemeTorsor P₂.toBorelTorus.torusGroup X}

/-- An equivariant map of torus bundles along a map of tori. -/
structure TorusBundleMap (f : X₂ →+ X₁) (F₁ : SchemeTorsor P₁.toBorelTorus.torusGroup X)
    (F₂ : SchemeTorsor P₂.toBorelTorus.torusGroup X) where
  /-- The map. -/
  hom : F₁.tot ⟶ F₂.tot
  hom_proj : hom ≫ F₂.proj = F₁.proj
  act_hom : F₁.act ≫ hom = lift (fst _ _ ≫ hom) (snd _ _ ≫ torusMap k f) ≫ F₂.act

/-- **The bundles `ρ(ω)`** have an equivariant map between them along a map of tori that respects
the sums of the positive coroots. -/
theorem nonempty_torusBundleMap_of_sums [IsLocallyNoetherian X.left]
    (hs : ∀ χ, ∑ᶠ l ∈ P₁.positiveCoroots, l (f χ) = ∑ᶠ l ∈ P₂.positiveCoroots, l χ)
    {θ : X.left.Modules} (hF₁ : IsRhoTorsor P₁.toBorelTorus θ F₁)
    (hF₂ : IsRhoTorsor P₂.toBorelTorus θ F₂) : Nonempty (TorusBundleMap f F₁ F₂) := by
  let E : SchemeTorsor P₂.toBorelTorus.torusGroup X := inducedAlong (torusMap k f) F₁
  have hE : IsRhoTorsor P₂.toBorelTorus θ E := fun χ => by
    obtain ⟨i⟩ := StatementNotions.nonempty_associatedBundle_inducedAlong
      (AddMonoidAlgebra.mapDomainBialgHom k f) F₁ (FDComod.character k χ)
    rw [restrict_character] at i
    obtain ⟨j⟩ := hF₁ (f χ)
    exact ⟨i ≪≫ j ≪≫ eqToIso (congrArg _ (hs χ))⟩
  obtain ⟨e⟩ := hE.nonempty_iso hF₂
  refine ⟨⟨toInducedAlong (torusMap k f) F₁ ≫ e.hom.hom, ?_, ?_⟩⟩
  · rw [Category.assoc]
    exact (congrArg (_ ≫ ·) e.hom.hom_proj).trans (toInducedAlong_proj _ _)
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e.hom.hom) (act_toInducedAlong (torusMap k f) F₁)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.hom.act_hom).trans ?_)
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]

/-- **The bundles `ρ(ω)` of isogenous groups** have an equivariant map between them. -/
theorem nonempty_torusBundleMap [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
    [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
    [IsLocallyNoetherian X.left] (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (h : IsIsogeny P₁ P₂ φ f) {θ : X.left.Modules} (hF₁ : IsRhoTorsor P₁.toBorelTorus θ F₁)
    (hF₂ : IsRhoTorsor P₂.toBorelTorus θ F₂) : Nonempty (TorusBundleMap f F₁ F₂) :=
  nonempty_torusBundleMap_of_sums (fun χ => by
    rw [← h.image_positiveCoroots h₁ h₂, finsum_mem_image h.injective_comp.injOn]
    rfl) hF₁ hF₂

variable [IsSmoothProjectiveCurve X.hom]

/-- The image of a frame. -/
abbrev TorusBundleMap.frame (q : TorusBundleMap f F₁ F₂) (w : TorusFrame F₁) : TorusFrame F₂ where
  cover := w.cover
  sect₀ := w.sect₀ ≫ q.hom
  sect₁ := w.sect₁ ≫ q.hom
  point := w.point.comp f.toMultiplicative
  sect₀_proj := by rw [Category.assoc, q.hom_proj, w.sect₀_proj]
  sect₁_proj := by rw [Category.assoc, q.hom_proj, w.sect₁_proj]
  transition := by
    rw [← lift_comp_mapDomainBialgHom, algHomEquivSpec_comp, ← Category.assoc, w.transition,
      Category.assoc, q.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc]

end MainEquivalence.VacuumUnique

end
