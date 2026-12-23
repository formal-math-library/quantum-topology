import Canon.Lemmas.SatakeTheory.Unique.RegularSums

/-!
# The cone of all maps from the values of a one-label functor

A section with exterior products as values has a product on its value at one label.  So the maps
over one label from the values of a one-label functor to this value are multiplicative: they are a
cone in one way.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.mapsTo`: the maps to an object over one label.
* `SatakeTheory.IsExteriorSection.exists_isCone`: they are multiplicative.
-/

universe w v u v₁ u₁ t

open CategoryTheory MonoidalCategory Opposite InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u} [Category.{v} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} (F : OneLabelFunctor C P)

/-- The maps over one label from the values of a one-label functor to an object. -/
@[reducible] def OneLabelFunctor.mapsTo (K : P.Fiber (steps 1)) : Cᵒᵖ ⥤ Type v :=
  F.toFiber.op ⋙ yoneda.obj K

variable {F} {H : FactorisationOperad.{w} ⥤ 𝒳}

/-- The value of a section at one label, as an object over one label. -/
@[reducible] def IsExteriorSection.single (hH : IsExteriorSection P H) : P.Fiber (steps 1) :=
  ⟨H.obj (steps 1), have := hH.isHomLift_map (𝟙 (steps 1))
    IsHomLift.domain_eq P (𝟙 (steps 1)) (H.map (𝟙 (steps 1)))⟩

/-- **All maps from the values of a one-label functor** to the value of a section at one label are
multiplicative. -/
theorem IsExteriorSection.exists_isCone (hH : IsExteriorSection P H) (hP : HasTuples P)
    {D : Cᵒᵖ ⥤ Type t} (θ : ∀ V : C, D.obj (op V) ≃ (F.mapsTo hH.single).obj (op V))
    (hθ : ∀ {V W : C} (f : V ⟶ W) (ξ : D.obj (op W)),
      θ V (D.map f.op ξ) = (F.mapsTo hH.single).map f.op (θ W ξ)) :
    ∃ m : ∀ {V W : C}, D.obj (op V) → D.obj (op W) → D.obj (op (V ⊗ W)),
      F.IsCone m H fun {V} ξ => (θ V ξ).1 := by
  let κ {V : C} (ξ : D.obj (op V)) : F.toFunctor.obj V ⟶ H.obj (steps 1) := (θ V ξ).1
  have hκ : ∀ {V : C} (ξ : D.obj (op V)), P.IsHomLift (𝟙 (steps 1)) (κ ξ) := fun ξ => (θ _ ξ).2
  have key : ∀ {V W : C} (ξ : D.obj (op V)) (η : D.obj (op W)), ∃ ζ : D.obj (op (V ⊗ W)),
      ∀ s : F.pair V W ⟶ H.obj (steps 2), P.IsHomLift (𝟙 (steps 2)) s →
        s ≫ H.map (singleStep 0) = F.fst V W ≫ κ ξ →
          s ≫ H.map (singleStep 1) = F.snd V W ≫ κ η →
            s ≫ H.map convolvePair = F.mul V W ≫ κ ζ := fun {V W} ξ η => by
    have hl₀ : P.IsHomLift (singleStep 0) (F.fst V W) :=
      firstSteps_one ▸ (F.isStronglyCocartesian_fst V W).toIsHomLift
    have hl₁ : P.IsHomLift (singleStep 1) (F.snd V W) :=
      lastSteps_one ▸ (F.isStronglyCocartesian_snd V W).toIsHomLift
    obtain ⟨t, ⟨ht, -⟩, hu⟩ := hH.existsUnique_steps hP.hasMembers (𝟙 (steps 2))
      (IsHomLift.domain_eq P (singleStep 0) (F.fst V W))
      (Fin.cons (F.fst V W ≫ κ ξ) (Fin.cons (F.snd V W ≫ κ η) finZeroElim))
      (Fin.forall_fin_two.2 ⟨inferInstanceAs (P.IsHomLift (𝟙 _ ≫ singleStep 0) (F.fst V W ≫ κ ξ)),
        inferInstanceAs (P.IsHomLift (𝟙 _ ≫ singleStep 1) (F.snd V W ≫ κ η))⟩)
    obtain ⟨x, hx, e⟩ := exists_fac (g := 𝟙 (steps 1)) (F.isStronglyCocartesian_mul V W)
      (isHomLift_comp ht (hH.isHomLift_map convolvePair) (Category.id_comp _).symm)
        (Category.comp_id _).symm
    refine ⟨(θ _).symm ⟨x, hx⟩, fun s hs h₀ h₁ => ?_⟩
    obtain rfl := hu s ⟨hs, Fin.forall_fin_two.2 ⟨h₀, h₁⟩⟩
    exact e.symm.trans (congrArg (fun y => F.mul V W ≫ Subtype.val y)
      ((θ (V ⊗ W)).apply_symm_apply ⟨x, hx⟩).symm)
  choose m hm using @key
  exact ⟨m, hκ, fun f ξ => (congrArg Subtype.val (hθ f ξ)).symm,
    fun ξ η s hs h₀ h₁ => hm ξ η s hs h₀ h₁⟩

end SatakeTheory
