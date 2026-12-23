import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterMultiple
import Canon.Lemmas.MainEquivalence.VacuumCharacter.ClassesOfForms
import Canon.Lemmas.MainEquivalence.VacuumCharacter.CoordinatePoints

/-!
# Characters of `Bun_N` from linear forms

Let the torus bundle `F` have sections on two affine charts that meet in a third, and let linear
forms of the functions on the overlap be given, one for each simple root, that vanish exactly on the
Čech differences of the line of the root. There is a character of `Bun_N` whose value at a point is
the sum of the forms of the coordinates of its transition.

## Main results

* `LanglandsStatement.IsSimpleRootCoordinate.exists_extension_of_linearForm`: one simple root.
* `LanglandsStatement.exists_isRootCharacter_of_linearForms`: the character.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra HopfAlgebra.BorelTorus BunUnipotent
open BunUnipotent.Cospan PositiveGradedBialgebra
open AlgebraicGeometry.Scheme.Modules (sectionRes structureModule)

namespace LanglandsStatement

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hH : IsReductive k H) {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R}
  {a₁ : R₁ ⟶ R} (c : TwoCharts Λ X F R₀ R₁ R a₀ a₁)

include hH hr

/-- **The extension of one simple root** with a given linear form on the overlap of two charts. -/
theorem IsSimpleRootCoordinate.exists_extension_of_linearForm {α : Λ} {ξ a : H ⧸ P.borel}
    (h : IsSimpleRootCoordinate P α ξ a) {l : R →ₗ[k] k} (hl₀ : l ≠ 0)
    (hl : ∀ z, l z = 0 ↔ ∃ o₀ o₁, z = a₀ o₀ - c.point (Multiplicative.ofAdd α) * a₁ o₁) :
    ∃ (s : ∀ A : BunUnipotentPoint P.toBorelTorus X F, A.borel.algebra) (W : X.left.Modules)
      (i : F.associatedBundle (FDComod.character k α) ⟶ W) (π : W ⟶ structureModule X.left)
      (hi : i ≫ π = 0), (ShortComplex.mk i π hi).ShortExact ∧
        IsEmpty {σ : structureModule X.left ⟶ W // σ ≫ π = 𝟙 (structureModule X.left)} ∧
        (∀ A, IsExtensionMultiple A ξ a i π (s A)) ∧
        (∀ ⦃A A' : BunUnipotentPoint P.toBorelTorus X F⦄ (m : A ⟶ A'),
          m.borel.map.hom (s A) = s A') ∧
        ∀ (A : BunUnipotentPoint P.toBorelTorus X F)
          (e₀ : (c.frame A.borel.algebra).piece₀ ⟶ A.borel.torsor.tot)
          (e₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot)
          (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A.borel.algebra)),
          (c.frame A.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
            P.radicalInclusion A.borel.torsor A.toFixed e₀ e₁ (radicalPoint _ g) →
          s A = TensorProduct.lid k A.borel.algebra
            (l.rTensor A.borel.algebra (pointHom g (P.radicalRestriction a))) := by
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain rfl := h.character_eq hH hinj hr
  have := c.isOpenPair.left
  have := c.isOpenPair.right
  have : IsAffine (affineBase R₀).left := inferInstanceAs (IsAffine (Spec _))
  have : IsAffine (affineBase R₁).left := inferInstanceAs (IsAffine (Spec _))
  have : X.left.IsSeparated := ⟨by rw [← terminal.comp_from X.hom]; infer_instance⟩
  have h₀ : IsAffineOpen c.chart₀.left.opensRange := isAffineOpen_opensRange _
  have h₁ : IsAffineOpen c.chart₁.left.opensRange := isAffineOpen_opensRange _
  have hcov : c.chart₀.left.opensRange ⊔ c.chart₁.left.opensRange = ⊤ :=
    top_le_iff.1 fun x _ => c.isOpenPair.covers x
  have hex {R' : CommAlgCat.{u} k} (j : affineBase R' ⟶ X) [IsOpenImmersion j.left]
      (t : affineBase R' ⟶ F.tot) (ht : t ≫ F.proj = j) :
      ∃ σ : openOver j.left.opensRange ⟶ F.tot, σ ≫ F.proj = openι j.left.opensRange := by
    let ρ : openOver j.left.opensRange ⟶ affineBase R' :=
      Over.homMk (IsOpenImmersion.lift j.left j.left.opensRange.ι
        (by rw [Scheme.Opens.range_ι]; exact le_rfl)) (by
        rw [← Over.w j, ← Category.assoc, IsOpenImmersion.lift_fac]
        rfl)
    exact ⟨ρ ≫ t, by
      rw [Category.assoc, ht]
      exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
  obtain ⟨σ₀, hσ₀⟩ := hex c.chart₀ c.sect₀ c.sect₀_proj
  obtain ⟨σ₁, hσ₁⟩ := hex c.chart₁ c.sect₁ c.sect₁_proj
  obtain ⟨ℓ', hsmul, hsurj, hker⟩ := exists_functional_of_linearForm c hl₀ hl
    (Scheme.Hom.coe_opensRange c.chart₀.left) (Scheme.Hom.coe_opensRange c.chart₁.left)
  obtain ⟨c₀, hc₀, s, hs, hnat⟩ := exists_hasClass_of_functional hH hr h.comul_coordinate h₀ h₁
    (h₀.inf h₁) hσ₀ hσ₁ hsmul hsurj hker
  have hne (p q) : sectionRes _ inf_le_left p - sectionRes _ inf_le_right q ≠ c₀ := fun h =>
    one_ne_zero (hc₀.symm.trans ((hker _).2 ⟨p, q, h⟩))
  obtain ⟨l', hl₀', hl', hs'⟩ := h.exists_linearForm c
    (Scheme.Modules.cocycleExtension_shortExact _ c₀ hcov)
    (Scheme.Modules.isEmpty_cocycleExtension_splitting _ c₀ hne)
    (fun A => (hs A).isExtensionMultiple A (s A) hinj hr hcov) hH hr
  obtain ⟨z₀, hz₀⟩ := DFunLike.ne_iff.1 hl₀'
  have hu : l = (l z₀ / l' z₀) • l' := LinearMap.ext fun z => by
    have e : l' (z - (l' z / l' z₀) • z₀) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hz₀, sub_self]
    have e' := (hl _).2 ((hl' _).1 e)
    rw [map_sub, map_smul, sub_eq_zero] at e'
    rw [e', LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hu₀ : l z₀ / l' z₀ ≠ 0 := fun h => hl₀ (by rw [hu, h, zero_smul])
  refine ⟨fun A => (l z₀ / l' z₀) • s A, _, _, _, Scheme.Modules.cocycleExtensionι_π _ _ _ _,
    Scheme.Modules.cocycleExtension_shortExact _ _ hcov,
    Scheme.Modules.isEmpty_cocycleExtension_splitting _ _ ?_,
    fun A => ((hs A).smul hu₀).isExtensionMultiple A _ hinj hr hcov, fun A A' m => ?_,
    fun A e₀ e₁ g ht => ?_⟩
  · intro p q h'
    have := (hsmul (l z₀ / l' z₀)⁻¹ c₀).symm.trans ((hker _).2 ⟨p, q, h'⟩)
    rw [hc₀, mul_one] at this
    exact inv_ne_zero hu₀ this
  · rw [map_smul, hnat m]
  · change (l z₀ / l' z₀) • s A = _
    rw [hs' A e₀ e₁ g ht, ← map_smul, ← LinearMap.smul_apply, ← LinearMap.rTensor_smul, ← hu]

/-- **Linear forms on the overlap give a character of `Bun_N`**: forms that vanish exactly on the
Čech differences of the lines of the simple roots, if these are isomorphic to the canonical
bundle. -/
theorem exists_isRootCharacter_of_linearForms
    (hF : ∀ α ∈ P.simpleRoots,
      Nonempty (F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle X.hom))
    {ξ a : P.simpleRoots → H ⧸ P.borel}
    (ha : ∀ α, IsSimpleRootCoordinate P α.1 (ξ α) (a α)) (l : P.simpleRoots → R →ₗ[k] k)
    (hl₀ : ∀ α, l α ≠ 0)
    (hl : ∀ α z, l α z = 0 ↔ ∃ o₀ o₁, z = a₀ o₀ - c.point (Multiplicative.ofAdd α.1) * a₁ o₁) :
    ∃ χ, IsRootCharacter P F χ ∧ ∀ (A : BunUnipotentPoint P.toBorelTorus X F)
      (e₀ : (c.frame A.borel.algebra).piece₀ ⟶ A.borel.torsor.tot)
      (e₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot)
      (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A.borel.algebra)),
      (c.frame A.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
        P.radicalInclusion A.borel.torsor A.toFixed e₀ e₁ (radicalPoint _ g) →
      lineValue χ A = ∑ᶠ α : P.simpleRoots, TensorProduct.lid k A.borel.algebra
        ((l α).rTensor A.borel.algebra (pointHom g (P.radicalRestriction (a α)))) := by
  choose s W i π hi he hn hclass hnat hform using
    fun α => (ha α).exists_extension_of_linearForm hH hr c (hl₀ α) (hl α)
  have : Finite P.simpleRoots := (P.finite_positiveRoots.subset P.simpleRoots_subset).to_subtype
  let := Fintype.ofFinite P.simpleRoots
  let χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory :=
    { obj := fun A : BunUnipotentPoint P.toBorelTorus X F =>
        DerivedGeometry.ClassicalPrestack.affineLine.point k A.borel.algebra
          (∑ᶠ α : P.simpleRoots, s α A)
      map := fun {A A'} m => CategoryOfElements.homMk _ _ m.borel.map (by
        change m.borel.map.hom (∑ᶠ α : P.simpleRoots, s α A) = ∑ᶠ α : P.simpleRoots, s α A'
        rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
        exact Finset.sum_congr rfl fun α _ => hnat α m)
      map_id := fun _ => CategoryOfElements.ext _ _ _ rfl
      map_comp := fun _ _ => CategoryOfElements.ext _ _ _ rfl
      w := rfl }
  exact ⟨χ, isRootCharacter_of_isExtensionMultiple hH hF (fun α => ⟨ξ α, a α, W α, i α, π α,
      hi α, ha α, he α, hn α, hclass α⟩) fun A => rfl,
    fun A e₀ e₁ g ht => finsum_congr fun α => hform α A e₀ e₁ g ht⟩

end LanglandsStatement
