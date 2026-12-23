/-
The exchange of two excitations from the centre fixes their braiding.
-/
import Canon.Lemmas.StringNet.BulkFusion.CenterFusion
import Canon.Lemmas.StringNet.BulkFusion.Representing

/-!
# The exchange of two excitations fixes a morphism

The exchange of bulk excitations is read on joined states; those that end at the unit label
suffice.

* `StringNet.BulkFusion.hom_ext_of_fusion`: a morphism out of a fused excitation is fixed by its
  values on joined states that end at the unit label.
* `StringNet.BulkFusion.hom_ext_of_exchange`: so it is by its values on joined states with any
  labels.
* `StringNet.BulkFusion.centerExchange_iff`: in the Drinfeld centre a morphism carries the joined
  states to the exchanged ones exactly when it is the braiding.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace StringNet.BulkFusion

attribute [local instance] twoSidedLeftAction

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFiniteAbelian k C] [IsSemisimple C]

/-- A morphism of excitations is fixed by the states that end at the unit label. -/
theorem hom_ext_unit {E E' : BoundaryExcitation k (C × Cᴹᵒᵖ) C} {η η' : E ⟶ E'}
    (h : ∀ a e, η.app a (𝟙_ C) e = η'.app a (𝟙_ C) e) : η = η' := by
  obtain ⟨S⟩ := nonempty_state E
  refine BoundaryExcitation.Hom.ext (funext₂ fun a b => LinearMap.ext fun e => ?_)
  obtain ⟨g, rfl⟩ := (S.bijective_mapLeft_left a b).2 e
  simp only [State.left]
  rw [η.mapLeft_app, η'.mapLeft_app, η.mapRight_app, η'.mapRight_app, stripLeft_app,
    stripLeft_app, h]

/-- A morphism out of a fused excitation is fixed by its values on the joined states that end at
the unit label, the first excitation following the second pulled from the left. -/
theorem hom_ext_of_fusion {E E' E'' E₁ : BoundaryExcitation k (C × Cᴹᵒᵖ) C}
    (P : BoundaryExcitation.Fusion E E' E'') {η η' : E'' ⟶ E₁}
    (h : ∀ (p q : C) (e : E.obj p (𝟙_ C)) (e' : E'.obj q (𝟙_ C)),
      η.app (p ⊗ q) (𝟙_ C) (P.pairing (p ⊗ q) p (𝟙_ C) e
          (E'.mapRight _ (ρ_ p).hom (stripLeft E' p q (𝟙_ C) e'))) =
        η'.app (p ⊗ q) (𝟙_ C) (P.pairing (p ⊗ q) p (𝟙_ C) e
          (E'.mapRight _ (ρ_ p).hom (stripLeft E' p q (𝟙_ C) e')))) : η = η' := by
  obtain ⟨S⟩ := nonempty_state E'
  refine hom_ext_unit fun a => LinearMap.congr_fun ?_
  obtain ⟨φ, -, hφ⟩ := P.universal a (𝟙_ C) (E₁.obj a (𝟙_ C))
    (fun b => (P.pairing a b (𝟙_ C)).compr₂ (η.app a (𝟙_ C))) fun b b' f e e' =>
      congrArg (η.app a (𝟙_ C)) (P.balanced a (𝟙_ C) f e e')
  refine (hφ _ fun _ _ _ => rfl).trans (hφ _ fun b e e' => ?_).symm
  obtain ⟨g, rfl⟩ := (S.bijective_mapLeft_left a b).2 e'
  change η'.app a _ (P.pairing a b _ e (E'.mapLeft b g (S.left b))) =
    η.app a _ (P.pairing a b _ e (E'.mapLeft b g (S.left b)))
  rw [P.pairing_mapLeft, η.mapLeft_app, η'.mapLeft_app]
  exact congrArg _ (h b S.label e S.state).symm

/-- A morphism out of a fused excitation is fixed by its values on joined states: each of the
two pulled around the other, the first from the right and the second from the left. -/
theorem hom_ext_of_exchange {E E' E'' E₁ : BoundaryExcitation k (C × Cᴹᵒᵖ) C}
    (P : BoundaryExcitation.Fusion E E' E'') {η η' : E'' ⟶ E₁}
    (h : ∀ (p u q v : C) (e : E.obj p u) (e' : E'.obj q v),
      η.app (p ⊗ q) (u ⊗ v) (P.pairing (p ⊗ q) (p ⊗ v) (u ⊗ v) (stripRight E v p u e)
          (stripLeft E' p q v e')) =
        η'.app (p ⊗ q) (u ⊗ v) (P.pairing (p ⊗ q) (p ⊗ v) (u ⊗ v) (stripRight E v p u e)
          (stripLeft E' p q v e'))) : η = η' := by
  refine hom_ext_of_fusion P fun p q e e' => ?_
  have key := congrArg (E₁.mapRight (p ⊗ q) (ρ_ (𝟙_ C)).hom) (h p (𝟙_ C) q (𝟙_ C) e e')
  rw [stripRight_unit, ← E.mapRight_mapLeft, P.pairing_mapRight, ← P.balanced, η.mapRight_app, η'.mapRight_app,
    ← E₁.mapRight_comp, ← E₁.mapRight_comp, Iso.inv_hom_id, E₁.mapRight_id,
    E₁.mapRight_id] at key
  exact key

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- In the Drinfeld centre a morphism satisfies the exchange law of two objects exactly when it is
their braiding. -/
theorem centerExchange_iff (F G : DrinfeldCenter C) (t : F ⊗ G ⟶ G ⊗ F) :
    (∀ (p u q v : C) (e : (centerExcitation F k).obj p u) (e' : (centerExcitation G k).obj q v),
      ((centerExcitationFunctor C k).map t).app (p ⊗ q) (u ⊗ v)
          ((centerFusion k F G).pairing (p ⊗ q) (p ⊗ v) (u ⊗ v)
            (stripRight (centerExcitation F k) v p u e)
            (stripLeft (centerExcitation G k) p q v e')) =
        (centerFusion k G F).pairing (p ⊗ q) (u ⊗ q) (u ⊗ v)
          (stripLeft (centerExcitation G k) u q v e')
          (stripRight (centerExcitation F k) q p u e)) ↔ t = (β_ F G).hom := by
  refine ⟨fun h => (centerExcitationFunctor C k).map_injective (hom_ext_of_exchange
    (centerFusion k F G) fun p u q v e e' => (h p u q v e e').trans
      (centerFusion_braiding k F G p u q v e e').symm), ?_⟩
  rintro rfl p u q v e e'
  exact centerFusion_braiding k F G p u q v e e'

end StringNet.BulkFusion
