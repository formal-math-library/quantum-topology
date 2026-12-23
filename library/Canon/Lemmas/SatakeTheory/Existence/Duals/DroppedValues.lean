import Canon.Lemmas.SatakeTheory.Existence.Duals.FullFunctor

/-!
# Values that transport drops

Let transport of an object over a colour with an added value be the object, when a step is attached
to the colour.  Then attaching the value gives the object back, naturally for the maps over the
colour.

## Main results

* `SatakeTheory.OneLabelFunctor.exists_dropValue_of_arrows`: universal arrows that drop a value.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} (F : OneLabelFunctor C P) (hP : HasTuples P)
  {X : FactorisationOperad.{w}} {κ : addStep X ⟶ X} {𝒜 : Type u₃} [Category.{v₃} 𝒜] {V : C}

/-- **Values that universal arrows drop** may be dropped naturally. -/
theorem exists_dropValue_of_arrows {Φ G : 𝒜 ⥤ 𝒳} (p m : Φ ⟶ G)
    (q : Φ ⟶ (Functor.const 𝒜).obj (F.toFunctor.obj V))
    (hp : ∀ A, P.IsStronglyCocartesian (forgetStep X) (p.app A))
    (hm : ∀ A, P.IsStronglyCocartesian κ (m.app A))
    (hq : ∀ A, P.IsStronglyCocartesian (addedStep X) (q.app A))
    (hG : ∀ {A A' : 𝒜} (f : G.obj A ⟶ G.obj A'), P.IsHomLift (𝟙 X) f → ∃ φ, G.map φ = f)
    {𝒬 : ObjectProperty 𝒳} (h𝒬 : ∀ N : 𝒳, P.obj N = X → 𝒬 N →
      ∃ (A : 𝒜) (ν : N ≅ G.obj A), P.IsHomLift (𝟙 X) ν.hom) :
    ∃ u : ∀ N : 𝒳, P.obj N = X → 𝒬 N → (F.add hP N V ⟶ N),
      (∀ N hN h, P.IsStronglyCocartesian κ (u N hN h)) ∧
        ∀ N N' hN hN' h h' (f : N ⟶ N'), P.IsHomLift (𝟙 X) f →
          F.addMap hP f (𝟙 V) ≫ u N' hN' h' = u N hN h ≫ f := by
  choose A ν hν using h𝒬
  -- the object with the added value
  have key (N hN h) : ∃ i : F.add hP N V ⟶ Φ.obj (A N hN h),
      P.IsStronglyCocartesian (𝟙 (addStep X)) i ∧ i ≫ p.app _ = F.base hP N V ≫ (ν N hN h).hom ∧
        i ≫ q.app _ = F.added hP N V := by
    have := hν N hN h
    have h₁ := isStronglyCocartesian_comp (F.isStronglyCocartesian_base hP (V := V) hN)
      (.of_isIso P (𝟙 X) (ν N hN h).hom)
      ((Category.id_comp (forgetStep X)).trans (Category.comp_id _).symm)
    have h₂ : P.IsStronglyCocartesian (𝟙 (addStep X) ≫ addedStep X) (F.added hP N V) :=
      (Category.id_comp (addedStep X)).symm ▸ F.isStronglyCocartesian_added hP (V := V) hN
    obtain ⟨i, ⟨hi, e, e'⟩, -⟩ := hP.existsUnique_added (hp _) (hq _) h₁.toIsHomLift h₂.toIsHomLift
    exact ⟨i, hP.isStronglyCocartesian_added (hp _) (hq _) hi (e ▸ h₁) (e' ▸ h₂), e, e'⟩
  choose i hi hip hiq using key
  refine ⟨fun N hN h => i N hN h ≫ m.app _ ≫ (ν N hN h).inv, fun N hN h => ?_,
    fun N N' hN hN' h h' f hf => ?_⟩
  · have := hν N hN h
    exact isStronglyCocartesian_comp (hi N hN h) (isStronglyCocartesian_comp (hm _)
      (.of_isIso P (𝟙 X) (ν N hN h).inv) (Category.comp_id κ).symm) (Category.id_comp κ).symm
  · have := hν N hN h
    have := hν N' hN' h'
    obtain ⟨φ, hφ⟩ := hG ((ν N hN h).inv ≫ f ≫ (ν N' hN' h').hom) inferInstance
    have hφ' : (ν N hN h).hom ≫ G.map φ = f ≫ (ν N' hN' h').hom :=
      (congrArg ((ν N hN h).hom ≫ ·) hφ).trans (Iso.hom_inv_id_assoc _ _)
    have e : F.addMap hP f (𝟙 V) ≫ i N' hN' h' = i N hN h ≫ Φ.map φ := by
      refine hP.added_ext (hp _) (hq _) ?_ ?_
      · rw [Category.assoc, Category.assoc, hip, addMap_base_assoc, p.naturality,
          reassoc_of% hip, hφ']
      · have hqn : Φ.map φ ≫ q.app (A N' hN' h') = q.app (A N hN h) :=
          (q.naturality φ).trans (Category.comp_id _)
        rw [Category.assoc, Category.assoc, hiq, addMap_added, F.toFunctor.map_id, Category.comp_id,
          hqn, hiq]
    have h₀ : G.map φ ≫ (ν N' hN' h').inv = (ν N hN h).inv ≫ f := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact hφ
    rw [reassoc_of% e, m.naturality_assoc, h₀]
    simp only [Category.assoc]

end SatakeTheory.OneLabelFunctor

end
