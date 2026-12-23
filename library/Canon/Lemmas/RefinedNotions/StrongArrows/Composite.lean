import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.KanExtension
import Canon.Lemmas.RefinedNotions.StrongArrows.Compatible

/-!
# Composite algebras from their values

An algebra of shape `I` is composite if the cocones at the morphisms from the corolla to `I` factor
through colimit cocones in the fibre over the corolla.  So if a family of maps over the base detects
coCartesian edges and these colimits, an algebra is composite if and only if all its images are.

## Main results

* `RefinedNotions.isComposite_iff_forall`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat
open ComparisonTheorems.CompositeAlgebra

namespace RefinedNotions

variable {n : ℕ} {C D : SSet.{u}} {p : C ⟶ NDelta.{u} n} {q : D ⟶ NDelta.{u} n}
  {I : Fin n → SimplexCategory} {ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I}

/-- All factorisations of the cocones of a composite algebra are colimits. -/
theorem isColimitCocone_of_isComposite {M : NDelta.over.{u} I ⟶ C} (hM : DeltaAlg.IsComposite p I M)
    {h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u})}
    {x : (deltaUnderlying n p : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (H : FactorsThrough p (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M) h) : IsColimitCocone h x := by
  have hc := hM.1.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  obtain ⟨F, hF⟩ := exists_isConeAt hM.2.2.1.1 ξ
  obtain ⟨ε, hε⟩ := hF.exists_iso
  have hw := (isComposite_iff hM.1 hM.2.1 hM.2.2.1).1 hM ξ F hF
  have H' := H.whiskerRight ε.hom
  rw [← hε] at H'
  have hx' : ι₁ ≫ ε.hom ▷ Δ[1] ≫ h = SSet.const x := by
    rw [ι₁_comp_assoc, hx, comp_const]
  have := ((H'.isWeakDeltaOperadicColimit_iff hx' (H'.app_coneVertex hx' (ε.inv.app _
    (nerveEquiv.symm (op (DeltaN.ActCell.padded ξ)))))).1 hw).iso_comp ε.symm
  rwa [Iso.symm_hom, ← comp_whiskerRight_assoc, ε.inv_hom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp] at this

/-- The cocones of a map over the base factor through the fibre over the corolla. -/
theorem exists_factorsThrough (hp : IsCoCartesianFibration p) {M : NDelta.over.{u} I ⟶ C}
    (hM : M ≫ p = NDelta.overProj I) (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) :
    ∃ (h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u}))
      (x : (deltaUnderlying n p : SSet.{u}) _⦋0⦌), ι₁ ≫ h = SSet.const x ∧
        FactorsThrough p (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M) h := by
  obtain ⟨F, hF⟩ := exists_isConeAt hM ξ
  obtain ⟨ε, hε⟩ := hF.exists_iso
  obtain ⟨G, h, h₁, h₂, h₀, hx⟩ := exists_activeFactorisation hp
    (x := ⟨_, hF.app_coneVertex_mem hM⟩) (g := Limits.pushout.inl _ _ ≫ F ≫ (activePart p).ι) (by
      rw [reassoc_of% ι₁_inl, const_comp]
      rfl) fun k => isActiveEdge_app (Limits.pushout.inl _ _ ≫ F) _
  have H : FactorsThrough p (Limits.pushout.inl _ _ ≫ F ≫ (activePart p).ι) h := ⟨G, h₁, h₂, h₀⟩
  refine ⟨ε.inv ▷ Δ[1] ≫ h, _, by rw [ι₁_comp_assoc, hx]; exact comp_const _ _, ?_⟩
  have H' := H.whiskerRight ε.inv
  rwa [hε, ← comp_whiskerRight_assoc, ε.inv_hom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp] at H'

variable {ι : Type*} {G : ι → (C ⟶ D)} (hG : ∀ v, G v ≫ q = p)
  (hGc : ∀ v (e : C _⦋1⦌), IsCoCartesianEdge p e → IsCoCartesianEdge q ((G v).app _ e))

include hGc in
/-- The images of a factorisation of a cocone factor the images of the cocone. -/
theorem factorsThrough_comp {K : SSet.{u}} {g : K ⊗ Δ[1] ⟶ C}
    {h : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u})} (H : FactorsThrough p g h) (v : ι) :
    FactorsThrough q (g ≫ G v) (h ≫ fibreMap (G v) (hG v) _) := by
  obtain ⟨k, rfl, hk, h₀⟩ := H
  refine ⟨k ≫ G v, (Category.assoc _ _ _).symm, fun x => ?_, ?_⟩
  · have e : SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫
        K ◁ stdSimplex.δ 2 ≫ k ≫ G v) = (G v).app _ (SSet.yonedaEquiv
          (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ 2 ≫ k)) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc]
    obtain ⟨h₁, h₂⟩ := hk x
    rw [← hG v] at h₂
    exact e ▸ ⟨hGc v _ h₁, h₂⟩
  · rw [← Category.assoc, h₀, Category.assoc, Category.assoc]
    exact congrArg (h ≫ ·) (Subcomplex.lift_ι _ _).symm

include hGc in
/-- Let a family of maps over the base keep and detect coCartesian edges, and detect colimits.  An
algebra is composite if and only if all its images are. -/
theorem isComposite_iff_forall [Nonempty ι] (hp : IsDeltaMonoidal n p) (hq : IsDeltaMonoidal n q)
    (hp' : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (hq' : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal q k r → HasGoodRelativeTensorProducts r)
    (hGd : ∀ e : C _⦋1⦌, (∀ v, IsCoCartesianEdge q ((G v).app _ e)) → IsCoCartesianEdge p e)
    (hcol : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, DetectsColimits (nerve (DeltaN.ActCell ξ)ᵒᵖ)
      fun v => fibreMap (G v) (hG v) (NDelta.corolla n))
    (M : NDelta.over.{u} I ⟶ C) :
    DeltaAlg.IsComposite p I M ↔ ∀ v, DeltaAlg.IsComposite q I (M ≫ G v) := by
  refine ⟨fun hM v => ⟨hq, hq', ⟨?_, fun e he hi => hGc v _ (hM.2.2.1.2 e he hi)⟩, fun ξ => ?_⟩,
    fun hM => ?_⟩
  · rw [Category.assoc, hG, hM.2.2.1.1]
  · obtain ⟨k, h, x, h₁, h₂, h₀, hx⟩ := hM.2.2.2 ξ
    obtain ⟨k', h₁', h₂', h₀'⟩ := factorsThrough_comp hG hGc ⟨k, h₁, h₂, h₀⟩ v
    exact ⟨k', _, _, h₁'.trans (Category.assoc _ _ _), h₂', h₀', (hcol ξ h x hx.choose).1 hx v⟩
  · have hMp : M ≫ p = NDelta.overProj I := by
      obtain ⟨v⟩ := ‹Nonempty ι›
      rw [← hG v, ← Category.assoc, (hM v).2.2.1.1]
    refine ⟨hp, hp', ⟨hMp, fun e he hi => hGd _ fun v => (hM v).2.2.1.2 e he hi⟩, fun ξ => ?_⟩
    obtain ⟨h, x, hx, H⟩ := exists_factorsThrough hp.isCoCartesianFibration hMp ξ
    have hh : IsColimitCocone h x := (hcol ξ h x hx).2 fun v =>
      isColimitCocone_of_isComposite (hM v) (ι₁_comp_comp_eq_const _ hx) (by
        rw [← Category.assoc]
        exact factorsThrough_comp hG hGc H v)
    obtain ⟨k, h₁, h₂, h₀⟩ := H
    exact ⟨k, h, x, h₁, h₂, h₀, hh⟩

end RefinedNotions
