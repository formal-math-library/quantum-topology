import Canon.Lemmas.SatakeTheory.Existence.FinalSources

/-!
# Transport of final arrows from universal arrows between their sources

Let a functor over a base keep strongly cocartesian arrows, and let final arrows from its values
exist to all objects.  They are transported along an arrow of the base as soon as arrows over it
between sources of final arrows are strongly cocartesian when they lie under strongly cocartesian
arrows.

## Main results

* `SatakeTheory.IsFinalFrom.bijective`: all arrows to the target factor uniquely.
* `SatakeTheory.transportsFinal_of_isStronglyCocartesian`: the transport of final arrows.
-/

open CategoryTheory Functor InfinityCat

namespace SatakeTheory

variable {𝒴 ℳ 𝒮 : Type*} [Category* 𝒴] [Category* ℳ] [Category* 𝒮] {Q : 𝒴 ⥤ 𝒮} {M : ℳ ⥤ 𝒮}
  {F : 𝒴 ⥤ ℳ} {r s : 𝒮} {f : r ⟶ s} (hF : F ⋙ M = Q)
  (hk : ∀ ⦃r s : 𝒮⦄ (f : r ⟶ s) a, KeepsAt Q M F f a) (hQ : HasLifts Q)

include hF in
/-- A final arrow after an isomorphism over the identity is final. -/
theorem IsFinalFrom.map_comp {a b : 𝒴} {y : ℳ} {c : F.obj a ⟶ y} (hc : IsFinalFrom Q M F s c)
    (i : b ≅ a) [hi : Q.IsHomLift (𝟙 s) i.hom] : IsFinalFrom Q M F s (F.map i.hom ≫ c) := by
  subst hF
  have := hc.isHomLift
  have := isHomLift_map_of_comp F M (𝟙 s) i.hom
  refine ⟨by simpa using (inferInstance : M.IsHomLift (𝟙 s ≫ 𝟙 s) (F.map i.hom ≫ c)),
    fun x d hd => ?_⟩
  obtain ⟨ψ, ⟨hψ, hψd⟩, hu⟩ := hc.existsUnique d hd
  refine ⟨ψ ≫ i.inv, ⟨?_, ?_⟩, fun χ ⟨hχ, hχd⟩ => ?_⟩
  · simpa using (inferInstance : (F ⋙ M).IsHomLift (𝟙 s ≫ 𝟙 s) (ψ ≫ i.inv))
  · rw [← F.map_comp_assoc, Category.assoc, i.inv_hom_id, Category.comp_id, hψd]
  · rw [Iso.eq_comp_inv]
    refine hu _ ⟨?_, by rw [F.map_comp, Category.assoc, hχd]⟩
    simpa using (inferInstance : (F ⋙ M).IsHomLift (𝟙 s ≫ 𝟙 s) (χ ≫ i.hom))

include hF hk hQ

/-- All arrows from values of the functor to the target of a final arrow factor uniquely. -/
theorem IsFinalFrom.bijective {a : 𝒴} {y : ℳ} {c : F.obj a ⟶ y} (hc : IsFinalFrom Q M F s c)
    (b : 𝒴) : Function.Bijective fun t : b ⟶ a => F.map t ≫ c := by
  have hs := hc.isHomLift
  obtain rfl := IsHomLift.codomain_eq M (𝟙 s) c
  have key : ∀ d : F.obj b ⟶ y, ∃! t : b ⟶ a, F.map t ≫ c = d := fun d => by
    obtain ⟨t, ⟨-, ht⟩, hu⟩ := hc.existsUnique_over hF hk hQ (f := M.map d) d
    refine ⟨t, ht, fun t' ht' => hu t' ⟨?_, ht'⟩⟩
    subst hF ht'
    refine IsHomLift.of_fac' (F ⋙ M) _ t' rfl (IsHomLift.domain_eq M (𝟙 (M.obj y)) c) ?_
    rw [M.map_comp, IsHomLift.fac' M (𝟙 (M.obj y)) c]
    simp
  exact Function.bijective_iff_existsUnique _ |>.2 key

/-- **Final arrows are transported** along arrows over which the arrows between their sources are
universal with those between their targets. -/
theorem transportsFinal_of_isStronglyCocartesian
    (hfin : ∀ y, ∃ (a : 𝒴) (c : F.obj a ⟶ y), IsFinalFrom Q M F (M.obj y) c)
    (h : ∀ ⦃a a' : 𝒴⦄ ⦃y y' : ℳ⦄ (γ : a ⟶ a') (δ : y ⟶ y') (c : F.obj a ⟶ y) (c' : F.obj a' ⟶ y'),
      Q.IsHomLift f γ → M.IsStronglyCocartesian f δ → IsFinalFrom Q M F r c →
        IsFinalFrom Q M F s c' → F.map γ ≫ c' = c ≫ δ → Q.IsStronglyCocartesian f γ) :
    TransportsFinal Q M F f := by
  intro a a' y y' γ δ c c' hγ hδ hc hc' e
  obtain rfl := IsHomLift.codomain_eq M f δ
  obtain ⟨a₁, c₁, hc₁⟩ := hfin y'
  have := hc.isHomLift
  have := hc₁.isHomLift
  have : M.IsHomLift f (c ≫ δ) := by
    simpa using (inferInstance : M.IsHomLift (𝟙 r ≫ f) (c ≫ δ))
  obtain ⟨ε, ⟨hε, hεc⟩, -⟩ := hc₁.existsUnique_over hF hk hQ (f := f) (c ≫ δ)
  have hε' := h ε δ c c₁ hε hδ hc hc₁ hεc
  let i := IsCocartesian.codomainUniqueUpToIso Q f γ ε
  have hi : Q.IsHomLift (𝟙 (M.obj y')) i.hom :=
    inferInstanceAs (Q.IsHomLift (𝟙 (M.obj y')) (IsCocartesian.map Q f γ ε))
  have hγi : γ ≫ i.hom = ε := IsCocartesian.fac Q f γ ε
  have hFγ := hk f a γ hγ
  have hFi : M.IsHomLift (𝟙 _) (F.map i.hom ≫ c₁) := (hc₁.map_comp hF i).isHomLift
  have : c' = F.map i.hom ≫ c₁ := by
    refine IsStronglyCocartesian.ext M f (F.map γ) (𝟙 _) ?_
    rw [e, ← hεc, ← hγi, F.map_comp, Category.assoc]
  exact this ▸ hc₁.map_comp hF i

end SatakeTheory
