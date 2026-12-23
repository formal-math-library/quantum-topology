/-
The scalars of a 1-morphism of the centre between objects with one summand each.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.TensorCells

/-!
# One summand each

A 1-morphism of the centre between half-braided objects with one summand each and with one basis
vector makes the functions `C` of the two objects differ by a coboundary.

## Main results

* `FarTopology.Fusion.Detection.exists_potential_of_hom`: the coboundary.
-/

universe u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.Detection

open HigherFusion HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω}

omit [Group G] in
/-- Equal scaled relabellings have equal weights at the summands their source starts at. -/
theorem weight_eq_of_eq {X Y : GradedTwoVect k G} {f g : X ⟶ Y} {η θ : f ⟶ g} {w w' : X.ι → k}
    (h : η = θ) (hη : ScalesBy η w) (hθ : ScalesBy θ w') (hf : Function.Surjective f.src)
    (x : X.ι) (hx : w x ≠ 0) : w x = w' x := by
  subst h
  obtain ⟨b, rfl⟩ := hf x
  exact ScalesBy.weight_eq hη hθ b hx

variable {a a' : GradedTwoVect k G} {h : TwoHalfBraiding (monoidal ω hω) a}
  {h' : TwoHalfBraiding (monoidal ω hω) a'}

/-- **A 1-morphism of the centre between objects with one summand each** makes their functions
`C` differ by a coboundary. -/
theorem exists_potential_of_hom {i : a.ι} {j : a'.ι} (hi : ∀ l, l = i) (hj : ∀ l, l = j)
    (f : TwoHalfBraiding.Hom h h') (hf : Function.Bijective f.hom.src) :
    ∃ φ : G → k, (∀ g, φ g ≠ 0) ∧ ∀ g g', TwistedCentre.coeff h' g g' j * (φ g * φ g') =
      φ (g * g') * TwistedCentre.coeff h g g' i := by
  let γ : ∀ X : GradedTwoVect k G,
      (tensorAssociator k G).tensorHom f.hom (𝟙 X) ≫ TwistedCentre.appHom h' X ≅
        TwistedCentre.appHom h X ≫ (tensorAssociator k G).tensorHom (𝟙 X) f.hom := f.cell
  have hb : ∀ X, ∃ w : ((tensorAssociator k G).tensorObj a X).ι → k,
      (∀ p, w p ≠ 0) ∧ ScalesBy (γ X).hom w := fun X => by
    have hs := bijective_src_comp (f := (tensorAssociator k G).tensorHom f.hom (𝟙 X))
      (hf.prodMap Function.bijective_id) (TwistedCentre.bijective_app h' X).1
    obtain ⟨w, hw, hw₀⟩ := exists_scalesBy (γ X) hs.1 (bijective_src_comp
      (TwistedCentre.bijective_app h X).1 (Function.bijective_id.prodMap hf)).1
    exact ⟨w, fun q => (hs.2 q).elim fun b hb => hb ▸ hw₀ b, hw⟩
  choose w hw₀ hw using hb
  refine ⟨fun g => w (point g) (i, ()), fun g => hw₀ _ _, fun g g' => ?_⟩
  have hm : Moves f.hom fun _ => j := fun b => hj _
  have hnat : ∀ (X : GradedTwoVect k G) (z : X.ι), w X (i, z) = w (point (X.deg z)) (i, ()) *
      (TwistedCentre.summandScalar h' X j z / TwistedCentre.summandScalar h X i z) := fun X z => by
    have hg : Moves (single (pointPlace z (rfl : X.deg z = X.deg z))) fun _ => z := fun _ => rfl
    have hn : (tensorAssociator k G).tensorHom (𝟙 a) (single (pointPlace z rfl)) ◁ (γ X).hom ≫
          (pasteNat (TwistedCentre.appSquare h (single (pointPlace z rfl)))
            ((tensorAssociator k G).tensorInterchange (single (pointPlace z rfl)) f.hom)).hom =
        (pasteNat ((tensorAssociator k G).tensorInterchange f.hom
            (single (pointPlace z rfl))).symm
          (TwistedCentre.appSquare h' (single (pointPlace z rfl)))).hom ≫
        (γ (point (X.deg z))).hom ▷
          (tensorAssociator k G).tensorHom (single (pointPlace z rfl)) (𝟙 a') :=
      f.natural (single (pointPlace z rfl))
    simp only [pasteNat, TensorAssociator.tensorInterchange, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom] at hn
    have hW := weight_eq_of_eq hn
      (by
        repeat' with_reducible first
          | exact hw _
          | apply ScalesBy.comp
          | apply ScalesBy.whiskerRight
          | apply ScalesBy.whiskerLeft
          | apply ScalesBy.of_isPlain
        all_goals first
          | exact (moves_id _).tensorHom hg rfl
          | exact moves_appHom h _
          | exact TwistedCentre.scalesBy_square h hg)
      (by
        repeat' with_reducible first
          | exact hw _
          | apply ScalesBy.comp
          | apply ScalesBy.whiskerRight
          | apply ScalesBy.whiskerLeft
          | apply ScalesBy.of_isPlain
        all_goals first
          | exact hm.tensorHom (moves_id _) rfl
          | exact TwistedCentre.scalesBy_square h' hg)
    have hs : Function.Bijective (single (pointPlace z (rfl : X.deg z = X.deg z))).src :=
      ⟨fun _ _ _ => rfl, fun u => ⟨(), rfl⟩⟩
    have e := hW ((bijective_src_comp (Function.bijective_id.prodMap hs) (bijective_src_comp
      (hf.prodMap Function.bijective_id) (TwistedCentre.bijective_app h' X).1)).2) (i, ())
    simp only [one_mul, mul_one, TwistedCentre.summandScalar_point, div_one, Prod.map] at e
    have hne := TwistedCentre.summandScalar_ne_zero h X i z
    specialize e (mul_ne_zero (hw₀ _ _) hne)
    field_simp
    linear_combination e
  have hmon : (tensorAssociator k G).tensorHom
          ((tensorAssociator k G).tensorHom f.hom (𝟙 (point g))) (𝟙 (point g')) ◁
          (TwistedCentre.appMon h' (point g) (point g')).hom ≫
        (pasteNat ((tensorAssociator k G).tensorNat (γ (point g)) (idNat (𝟙 (point g'))))
          (pasteNat ((tensorAssociator k G).assocNat (𝟙 (point g)) f.hom (𝟙 (point g')))
            ((tensorAssociator k G).tensorNat (idNat (𝟙 (point g))) (γ (point g'))))).hom =
      (pasteNat ((tensorAssociator k G).assocNat f.hom (𝟙 (point g)) (𝟙 (point g')))
          (pasteNat (cellAtTensor γ (point g) (point g'))
            ((tensorAssociator k G).assocNat (𝟙 (point g)) (𝟙 (point g')) f.hom))).hom ≫
        (TwistedCentre.appMon h (point g) (point g')).hom ▷
          (tensorAssociator k G).tensorHom (𝟙 (point g))
            ((tensorAssociator k G).tensorHom (𝟙 (point g')) f.hom) :=
    f.monoidal (point g) (point g')
  simp only [pasteNat, cellAtTensor, TensorAssociator.tensorNat, idNat, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom] at hmon
  have hW := weight_eq_of_eq hmon
    (by
      repeat' with_reducible first
        | exact hw _
        | exact TwistedCentre.scalesBy_mon _ _ _
        | apply ScalesBy.comp
        | apply ScalesBy.whiskerRight
        | apply ScalesBy.whiskerLeft
        | apply ScalesBy.tensor₂
        | apply ScalesBy.of_isPlain
      repeat' with_reducible first
        | exact moves_id _
        | apply moves_assocApp
        | apply moves_assocInvApp
        | apply Moves.tensorHom
        | apply Moves.comp
      all_goals first
        | exact hm
        | exact moves_appHom h _
        | exact rfl
        | exact TwistedCentre.scalesBy_mon h' _ _)
    (by
      repeat' with_reducible first
        | exact hw _
        | exact TwistedCentre.scalesBy_mon _ _ _
        | apply ScalesBy.comp
        | apply ScalesBy.whiskerRight
        | apply ScalesBy.whiskerLeft
        | apply ScalesBy.tensor₂
        | apply ScalesBy.of_isPlain
      repeat' with_reducible first
        | exact moves_id _
        | apply moves_assocApp
        | apply moves_assocInvApp
        | apply Moves.tensorHom
        | apply Moves.comp
      all_goals first
        | exact hm
        | exact moves_appHom h _
        | exact rfl
        | exact TwistedCentre.scalesBy_mon h _ _)
  have hj' : TwistedCentre.perm h' g j = j := hj _
  have hi' : TwistedCentre.perm h g i = i := hi _
  have e := hW ((bijective_src_comp ((hf.prodMap Function.bijective_id).prodMap
    Function.bijective_id) (bijective_src_comp Function.bijective_id (bijective_src_comp
      (TwistedCentre.bijective_app h' _).1 Function.bijective_id))).2) ((i, ()), ())
  simp only [one_mul, mul_one, Prod.map] at e
  change TwistedCentre.monScalar h' (point g) (point g') ((j, ()), ()) *
        (w (point g) (i, ()) * w (point g') (TwistedCentre.perm h g i, ())) ≠ 0 →
      TwistedCentre.monScalar h' (point g) (point g') ((j, ()), ()) *
        (w (point g) (i, ()) * w (point g') (TwistedCentre.perm h g i, ())) =
      w ((tensorAssociator k G).tensorObj (point g) (point g')) (i, ((), ())) *
        TwistedCentre.monScalar h (point g) (point g') ((i, ()), ()) at e
  rw [hi'] at e
  replace e := (e (mul_ne_zero (TwistedCentre.monScalar_ne_zero _ _ _ _)
    (mul_ne_zero (hw₀ _ _) (hw₀ _ _)))).trans (congrArg
      (· * TwistedCentre.monScalar h (point g) (point g') ((i, ()), ()))
      (hnat ((tensorAssociator k G).tensorObj (point g) (point g')) ((), ())))
  change _ * (_ * _) = w (point (g * g')) (i, ()) * _ * _ at e
  rw [TwistedCentre.coeff, TwistedCentre.coeff]
  have := TwistedCentre.summandScalar_ne_zero h'
    ((tensorAssociator k G).tensorObj (point g) (point g')) j ((), ())
  have := TwistedCentre.summandScalar_ne_zero h
    ((tensorAssociator k G).tensorObj (point g) (point g')) i ((), ())
  field_simp at e ⊢
  linear_combination e

end FarTopology.Fusion.Detection

end
