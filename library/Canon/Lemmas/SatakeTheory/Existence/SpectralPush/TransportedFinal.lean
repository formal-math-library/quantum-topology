import Canon.Lemmas.CategoryTheory.FiberedCategory.UniversalAlongAdjunction
import Canon.Lemmas.SatakeTheory.Existence.FinalSources
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.ColocalArrows

/-!
# Final arrows and transport on fibres

Final arrows over one object are the universal arrows of the functor between the fibres, in any
models of these.  They are transported along an arrow of the base when transport carries universal
arrows to colocal ones and the functor is fully faithful on the fibres over the end of this arrow.

## Main results

* `SatakeTheory.isFinalFrom_iff_of_isFibreModel`: final arrows in models of the fibres.
* `SatakeTheory.transportsFinal_of_isColocal`: transport of final arrows.
-/

open CategoryTheory Functor

namespace SatakeTheory

/-- Isomorphisms over an identity come from a model of the fibre. -/
theorem exists_iso_of_isFibreModel {𝒮 𝒳 A : Type*} [Category* 𝒮] [Category* 𝒳] [Category* A]
    {π : 𝒳 ⥤ 𝒮} {R : 𝒮} {ι : A ⥤ 𝒳} (h : π.IsFibreModel R ι) {x y : A} (e : ι.obj x ≅ ι.obj y)
    (he : π.IsHomLift (𝟙 R) e.hom) : ∃ i : x ≅ y, ι.map i.hom = e.hom := by
  obtain ⟨f, hf⟩ := h.exists_map_eq e.hom he
  obtain ⟨g, hg⟩ := h.exists_map_eq e.inv inferInstance
  exact ⟨⟨f, g, h.map_injective (by simp [hf, hg]), h.map_injective (by simp [hf, hg])⟩, hf⟩

variable {𝒴 ℳ 𝒮 : Type*} [Category* 𝒴] [Category* ℳ] [Category* 𝒮] {Q : 𝒴 ⥤ 𝒮} {M : ℳ ⥤ 𝒮}
  {F : 𝒴 ⥤ ℳ} {r s : 𝒮} {f : r ⟶ s} {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B]
  [Category* B']

/-- **Final arrows in a model of the fibre** are the universal ones. -/
theorem isFinalFrom_iff_of_isFibreModel {ιA : A ⥤ 𝒴} (hA : Q.IsFibreModel r ιA) {ιB : B ⥤ ℳ}
    (hB : M.IsFibreModel r ιB) (hFM : F ⋙ M = Q) {Φ : A ⥤ B} (α : ιA ⋙ F ≅ Φ ⋙ ιB)
    (hα : ∀ a, M.IsHomLift (𝟙 r) (α.hom.app a)) {a : A} {y : B} (c : Φ.obj a ⟶ y) :
    IsFinalFrom Q M F r (α.hom.app a ≫ ιB.map c) ↔
      ∀ b, Function.Bijective fun ψ : b ⟶ a => Φ.map ψ ≫ c := by
  have key : ∀ {b : A} (ψ : b ⟶ a), F.map (ιA.map ψ) ≫ α.hom.app a ≫ ιB.map c =
      α.hom.app b ≫ ιB.map (Φ.map ψ ≫ c) := fun ψ => by
    rw [← Category.assoc, ιB.map_comp, ← Category.assoc]
    exact congrArg (· ≫ _) (α.hom.naturality ψ)
  have hl : ∀ {b : A} (d : Φ.obj b ⟶ y), M.IsHomLift (𝟙 r) (α.hom.app b ≫ ιB.map d) := fun {b} d =>
    have := hα b
    have := hB.isHomLift d
    isHomLift_id_comp _ _
  refine ⟨fun h b => ⟨fun ψ ψ' e => hA.map_injective ?_, fun d => ?_⟩, fun h => ⟨hl c, ?_⟩⟩
  · refine (h.existsUnique _ (hl (Φ.map ψ' ≫ c))).unique ⟨hA.isHomLift ψ, ?_⟩
      ⟨hA.isHomLift ψ', key ψ'⟩
    rw [key]
    exact congrArg (_ ≫ ιB.map ·) e
  · obtain ⟨ψ, ⟨hψ, e⟩, -⟩ := h.existsUnique _ (hl d)
    obtain ⟨ψ, rfl⟩ := hA.exists_map_eq ψ hψ
    exact ⟨ψ, hB.map_injective ((cancel_epi (α.hom.app b)).1 ((key ψ).symm.trans e))⟩
  · intro b d hd
    obtain ⟨b, rfl⟩ := hA.exists_obj_eq b (by
      rw [← hFM]
      exact IsHomLift.domain_eq M (𝟙 r) d)
    have := hα b
    have : M.IsHomLift (𝟙 r) (α.app b).hom := this
    obtain ⟨d', hd'⟩ := hB.exists_map_eq ((α.app b).inv ≫ d) (isHomLift_id_comp _ _)
    have hd₁ : α.hom.app b ≫ ιB.map d' = d := by
      rw [hd']
      exact (α.app b).hom_inv_id_assoc d
    obtain ⟨ψ, hψ⟩ := (h b).2 d'
    refine ⟨ιA.map ψ, ⟨hA.isHomLift ψ, ?_⟩, fun χ ⟨hχ, hχd⟩ => ?_⟩
    · rw [key, ← hd₁]
      exact congrArg (_ ≫ ιB.map ·) hψ
    · obtain ⟨χ, rfl⟩ := hA.exists_map_eq χ hχ
      refine congrArg ιA.map ((h b).1 (hB.map_injective ((cancel_epi (α.hom.app b)).1 ?_)))
      rw [key, ← hd₁] at hχd
      exact hχd.trans (congrArg (_ ≫ ιB.map ·) hψ.symm)

/-- **Final arrows are transported** along an arrow of the base if, on fibres, transport carries
universal arrows to colocal ones. -/
theorem transportsFinal_of_isColocal (hFM : F ⋙ M = Q) {ιA : A ⥤ 𝒴} (hA : Q.IsFibreModel r ιA)
    {ιA' : A' ⥤ 𝒴} (hA' : Q.IsFibreModel s ιA') {ιB : B ⥤ ℳ} (hB : M.IsFibreModel r ιB)
    {ιB' : B' ⥤ ℳ} (hB' : M.IsFibreModel s ιB') {Φ : A ⥤ B} {Φ' : A' ⥤ B'} (h₁ : Φ'.Full)
    (h₂ : Φ'.Faithful) (α : ιA ⋙ F ≅ Φ ⋙ ιB) (hα : ∀ a, M.IsHomLift (𝟙 r) (α.hom.app a))
    (α' : ιA' ⋙ F ≅ Φ' ⋙ ιB') (hα' : ∀ a, M.IsHomLift (𝟙 s) (α'.hom.app a)) {T : B ⥤ B'}
    (τ : ∀ y, ιB.obj y ⟶ ιB'.obj (T.obj y)) (hτ : ∀ y, M.IsStronglyCocartesian f (τ y))
    (hnat : ∀ {y y' : B} (m : y ⟶ y'), ιB.map m ≫ τ y' = τ y ≫ ιB'.map (T.map m))
    (hF : ∀ {a a' : 𝒴} (γ : a ⟶ a'), Q.IsStronglyCocartesian f γ →
      M.IsStronglyCocartesian f (F.map γ))
    (h : ∀ ⦃a y⦄ (c : Φ.obj a ⟶ y), (∀ b, Function.Bijective fun ψ : b ⟶ a => Φ.map ψ ≫ c) →
      IsColocal Φ' (T.map c)) : TransportsFinal Q M F f := by
  intro a a' y y' γ δ c c' hγ hδ hc hc' hsq
  obtain ⟨a, rfl⟩ := hA.exists_obj_eq a (IsHomLift.domain_eq Q f γ)
  obtain ⟨a', rfl⟩ := hA'.exists_obj_eq a' (IsHomLift.codomain_eq Q f γ)
  obtain ⟨y, rfl⟩ := hB.exists_obj_eq y (IsHomLift.domain_eq M f δ)
  obtain ⟨y', rfl⟩ := hB'.exists_obj_eq y' (IsHomLift.codomain_eq M f δ)
  have hαa : M.IsHomLift (𝟙 r) (α.app a).hom := hα a
  have hαa' : M.IsHomLift (𝟙 s) (α'.app a').hom := hα' a'
  have := hc.isHomLift
  obtain ⟨c₀, hc₀⟩ := hB.exists_map_eq ((α.app a).inv ≫ c) (isHomLift_id_comp _ _)
  obtain ⟨c₀', hc₀'⟩ := hB'.exists_map_eq ((α'.app a').inv ≫ c') (isHomLift_id_comp _ _)
  have e : α.hom.app a ≫ ιB.map c₀ = c := by
    rw [hc₀]
    exact (α.app a).hom_inv_id_assoc c
  have e' : α'.hom.app a' ≫ ιB'.map c₀' = c' := by
    rw [hc₀']
    exact (α'.app a').hom_inv_id_assoc c'
  rw [← e] at hc
  rw [← e']
  have hu := h c₀ ((isFinalFrom_iff_of_isFibreModel hA hB hFM α hα c₀).1 hc)
  refine (isFinalFrom_iff_of_isFibreModel hA' hB' hFM α' hα' c₀').2
    (IsColocal.bijective_map_comp ?_)
  have hFγ := hF γ hγ
  have hθ : M.IsStronglyCocartesian f ((α.app a).inv ≫ F.map γ ≫ (α'.app a').hom) := by
    simpa using (inferInstance : M.IsStronglyCocartesian (𝟙 _ ≫ f ≫ 𝟙 _)
      ((α.app a).inv ≫ F.map γ ≫ (α'.app a').hom))
  have := hτ y
  have := hτ (Φ.obj a)
  obtain ⟨v, hv, hvδ⟩ := exists_iso_of_isStronglyCocartesian (π := M) (f := f) (τ y) δ
  obtain ⟨u, hu', huθ⟩ := exists_iso_of_isStronglyCocartesian (π := M) (f := f) (τ (Φ.obj a))
    ((α.app a).inv ≫ F.map γ ≫ (α'.app a').hom)
  obtain ⟨v, hv₀⟩ := exists_iso_of_isFibreModel hB' v hv
  obtain ⟨u, hu₀⟩ := exists_iso_of_isFibreModel hB' u hu'
  have key : T.map c₀ ≫ v.hom = u.hom ≫ c₀' := by
    refine hB'.map_injective ?_
    have := hB'.isHomLift (T.map c₀ ≫ v.hom)
    have := hB'.isHomLift (u.hom ≫ c₀')
    refine IsStronglyCocartesian.ext M f (τ (Φ.obj a)) (𝟙 s) ?_
    rw [ιB'.map_comp, ιB'.map_comp, ← Category.assoc, ← hnat, Category.assoc, hv₀, hvδ, hu₀,
      ← Category.assoc, huθ, hc₀, hc₀', Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, hsq]
  exact hu.of_iso u.symm v.symm (by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, key])

end SatakeTheory
