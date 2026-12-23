/-
Trivialised double half-braidings with an invisible image respect tensor products.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Factors
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Squares
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.TensorCells

/-!
# Trivialisations at an invisible summand respect tensor products

Let the image of `y` have a single summand, of an invisible degree `x`, whose function `C`, times
the mirror, is the coboundary of a function `φ`. Trivialisations of the double half-braidings
with all images that scale by weights and summand scalars over `φ` agree at a tensor product with
the composite of those at its factors.

## Main results

* `FarTopology.Fusion.Detection.exists_tensorCell_eq_factorsCell`: the compatibility.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.Detection

open HigherFusion HigherFusion.GradedTwoVect

section Scalars

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω}

omit [Group G] in
/-- An endomorphism with one basis vector at each summand, ending where it starts, is trivialised
by any nonzero scalars. -/
theorem exists_trivialisation_scalesBy {X : GradedTwoVect k G} {f : X ⟶ X}
    (hf : Function.Bijective f.src) (hm : Moves f fun i => i) (w : X.ι → kˣ) :
    ∃ T : f ≅ 𝟙 X, ScalesBy T.hom fun i => (w i : k) :=
  ⟨monoIso (g := 𝟙 X) (Equiv.ofBijective _ hf) (fun b => w (f.src b)) (fun _ => rfl)
      fun b => (hm b).symm,
    Equiv.ofBijective _ hf, fun _ => rfl, fun b => (hm b).symm, rfl⟩

variable {a b c : GradedTwoVect k G}

/-- A component fixing all summands exchanges the factors. -/
theorem moves_appHom_swap (h : TwoHalfBraiding (monoidal ω hω) a) {d : GradedTwoVect k G}
    (hp : ∀ i z, TwistedCentre.perm h (d.deg z) i = i) :
    Moves (TwistedCentre.appHom h d) fun p => (p.2, p.1) :=
  TwistedCentre.moves_app h d (funext fun p => Prod.ext rfl (hp p.1 p.2).symm)

variable (h : TwoHalfBraiding (monoidal ω hω) a) (m : TwoHalfBraiding (monoidal ω hω) b)
  (n : TwoHalfBraiding (monoidal ω hω) c)

/-- The hexagonator of two half-braidings relabels. -/
theorem scalesBy_hexagonCell (hm : ∀ j i, TwistedCentre.perm m (a.deg i) j = j)
    (hn : ∀ r i, TwistedCentre.perm n (a.deg i) r = r) :
    ScalesBy (hexagonCell (S := tensorAssociator k G) (TwistedCentre.appHom m)
      (TwistedCentre.appHom n) a).hom fun _ => 1 := by
  simp only [hexagonCell, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  unfold tensorFamily
  apply ScalesBy.congr
  repeat' with_reducible first
    | apply ScalesBy.comp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.of_isPlain
  repeat' with_reducible first
    | apply moves_assocApp
    | apply moves_assocInvApp
    | exact moves_id _
    | apply Moves.tensorHom
    | apply Moves.comp
  any_goals exact moves_appHom_swap m fun j i => hm j i
  any_goals exact moves_appHom_swap n fun r i => hn r i
  all_goals first | exact rfl | skip
  intro p
  simp only [mul_one]

/-- A double passage decomposed into factors scales by the monoidality scalar and theirs. -/
theorem scalesBy_factorsCell (hh : ∀ i g, TwistedCentre.perm h g i = i)
    (hm : ∀ j i, TwistedCentre.perm m (a.deg i) j = j)
    (hn : ∀ r i, TwistedCentre.perm n (a.deg i) r = r)
    {tb : TwistedCentre.appHom h b ≫ TwistedCentre.appHom m a ≅ 𝟙 _}
    {tc : TwistedCentre.appHom h c ≫ TwistedCentre.appHom n a ≅ 𝟙 _}
    {wb : a.ι × b.ι → k} {wc : a.ι × c.ι → k} (hb : ScalesBy tb.hom wb)
    (hc : ScalesBy tc.hom wc) :
    ScalesBy (Descent.factorsCell (S := tensorAssociator k G) (TwistedCentre.appMon h b c)
      (hexagonCell (TwistedCentre.appHom m) (TwistedCentre.appHom n) a) tb tc) fun p =>
      TwistedCentre.monScalar h b c p * (wc (p.1.1, p.2) * wb p.1) := by
  simp only [Descent.factorsCell, Descent.leftComp_eq,
    Descent.rightComp_eq, Iso.trans_inv, Iso.symm_inv]
  apply ScalesBy.congr
  repeat' with_reducible first
    | exact hb
    | exact hc
    | exact TwistedCentre.scalesBy_mon h b c
    | exact scalesBy_hexagonCell m n hm hn
    | apply ScalesBy.bicategoricalComp
    | apply ScalesBy.comp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.tensor₂
    | apply ScalesBy.of_isPlain
  any_goals exact TwistedCentre.scalesBy_mon h b c
  any_goals exact (ScalesBy.of_isPlain (𝟙 (𝟙 b))).tensor₂ hc
  any_goals exact hb.tensor₂ (ScalesBy.of_isPlain (𝟙 (𝟙 c)))
  all_goals first | infer_instance | skip
  repeat' with_reducible first
    | apply moves_assocApp
    | apply moves_assocInvApp
    | exact moves_id _
    | apply Moves.tensorHom
    | apply Moves.comp
  any_goals exact moves_appHom_swap h fun i z => hh i _
  all_goals first | exact rfl | skip
  rintro ⟨⟨i, j⟩, r⟩
  simp only [one_mul, mul_one]
  rfl

/-- A trivialisation tensored with associators scales by the same scalar. -/
theorem scalesBy_tensorCell {bP : (tensorAssociator k G).tensorObj a
      ((tensorAssociator k G).tensorObj b c) ⟶
        (tensorAssociator k G).tensorObj ((tensorAssociator k G).tensorObj b c) a}
    {bP' : (tensorAssociator k G).tensorObj ((tensorAssociator k G).tensorObj b c) a ⟶
      (tensorAssociator k G).tensorObj a ((tensorAssociator k G).tensorObj b c)}
    {T : bP ≫ bP' ≅ 𝟙 _} {wT : a.ι × b.ι × c.ι → k} (hT : ScalesBy T.hom wT) :
    ScalesBy (Descent.tensorCell (tensorAssociator k G) a b c T) fun p =>
      wT (p.1.1, p.1.2, p.2) := by
  simp only [Descent.tensorCell]
  apply ScalesBy.congr
  repeat' with_reducible first
    | apply ScalesBy.bicategoricalComp
    | apply ScalesBy.comp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.of_isPlain
  all_goals first | exact hT | infer_instance | skip
  repeat' with_reducible first
    | apply moves_assocApp
    | apply moves_assocInvApp
    | exact moves_id _
    | apply Moves.tensorHom
    | apply Moves.comp
  all_goals first | exact rfl | skip
  rintro ⟨⟨i, j⟩, r⟩
  simp only [one_mul, mul_one]
  rfl

end Scalars

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω)} {x : G} (hx : IsInvisible K x)
  (hdom : ∀ ⦃b b' : Z⦄ (t : K.obj b ⟶ K.obj b'),
    ∃ (f : b ⟶ b') (e : t ⟶ K.map f) (p : K.map f ⟶ t), e ≫ p = 𝟙 t)
  (hcov : ∀ g : G, ∃ (d : Z) (i : (K.obj d).ι), (K.obj d).deg i = g)

/-- **Trivialisations at an invisible summand respect tensor products.** -/
theorem exists_tensorCell_eq_factorsCell (y : Z) (i₀ : (K.obj y).ι) (huniq : ∀ i, i = i₀)
    (hdeg : (K.obj y).deg i₀ = x) {φ : G → k} (hφ₀ : ∀ g, φ g ≠ 0)
    (hφ : ∀ g g', TwistedCentre.coeff (K.halfBraiding y) g g' i₀ * mirror hx hdom hcov g g' *
      φ (g * g') = φ g * φ g')
    (t : ∀ d, (K.halfBraiding y).app (K.obj d) ≫ (K.halfBraiding d).app (K.obj y) ≅ 𝟙 _)
    (ht : ∀ d, ScalesBy (t d).hom fun p => weight hx hdom hcov d p.2 *
      TwistedCentre.summandScalar (K.halfBraiding y) (K.obj d) i₀ p.2 *
      TwistedCentre.summandScalar (K.halfBraiding d) (K.obj y) p.2 i₀ /
        φ ((K.obj d).deg p.2)) (d e : Z) :
    ∃ T : (K.halfBraiding y).app ((monoidal ω hω).tensorObj (K.obj d) (K.obj e)) ≫
        tensorFamily (K.halfBraiding d).app (K.halfBraiding e).app (K.obj y) ≅ 𝟙 _,
      LegsComm (Bicategory.sqVPaste
          ((K.halfBraiding y).squares
            ((Descent.hom K).χApp d e)).symm
          (K.tensorLift d e (K.obj y)).symm) (Bicategory.unitSquare _) T.hom
          (t (MZ.tensorObj d e)).hom ∧
        Descent.tensorCell (monoidal ω hω).toTensorAssociator (K.obj y) (K.obj d) (K.obj e) T =
          Descent.factorsCell ((K.halfBraiding y).monoidality (K.obj d) (K.obj e))
            (hexagonCell (K.halfBraiding d).app (K.halfBraiding e).app (K.obj y))
            (t d) (t e) := by
  let h := K.halfBraiding y
  let S := tensorAssociator k G
  let a := K.obj y
  let P := S.tensorObj (K.obj d) (K.obj e)
  let Wd := weight hx hdom hcov d
  let We := weight hx hdom hcov e
  let Sd := fun j => TwistedCentre.summandScalar (K.halfBraiding d) a j i₀
  let Se := fun r => TwistedCentre.summandScalar (K.halfBraiding e) a r i₀
  let wT : a.ι × (K.obj d).ι × (K.obj e).ι → k := fun p =>
    TwistedCentre.summandScalar h P i₀ p.2 * (Wd p.2.1 * We p.2.2) * (Sd p.2.1 * Se p.2.2) /
      (mirror hx hdom hcov ((K.obj d).deg p.2.1) ((K.obj e).deg p.2.2) *
        φ ((K.obj d).deg p.2.1 * (K.obj e).deg p.2.2))
  have hwT : ∀ p, wT p ≠ 0 := fun p => div_ne_zero
    (mul_ne_zero (mul_ne_zero (TwistedCentre.summandScalar_ne_zero _ _ _ _)
      (mul_ne_zero (weight_ne_zero hx hdom hcov _ _) (weight_ne_zero hx hdom hcov _ _)))
      (mul_ne_zero (TwistedCentre.summandScalar_ne_zero _ _ _ _)
        (TwistedCentre.summandScalar_ne_zero _ _ _ _)))
    (mul_ne_zero (mirror_ne_zero hx hdom hcov _ _) (hφ₀ _))
  have hh : ∀ i g, TwistedCentre.perm h g i = i := fun i g => (huniq _).trans (huniq i).symm
  have hp : ∀ (b : Z) j i, TwistedCentre.perm (K.halfBraiding b) (a.deg i) j = j := fun b j i => by
    rw [huniq i, hdeg]
    exact hx.perm_eq b j
  have hbij : Function.Bijective (TwistedCentre.appHom h P ≫
      tensorFamily (TwistedCentre.appHom (K.halfBraiding d))
        (TwistedCentre.appHom (K.halfBraiding e)) a).src :=
    bijective_src_comp (TwistedCentre.bijective_app h P).1 (bijective_pairFamily d e a)
  have hmove : Moves (TwistedCentre.appHom h P ≫
      tensorFamily (TwistedCentre.appHom (K.halfBraiding d))
        (TwistedCentre.appHom (K.halfBraiding e)) a) fun p => p := by
    intro v
    obtain ⟨ψ, hψ, hψ'⟩ : ∃ ψ, Moves (tensorFamily (TwistedCentre.appHom (K.halfBraiding d))
        (TwistedCentre.appHom (K.halfBraiding e)) a) ψ ∧ ∀ p, ψ p = (p.2, p.1) := by
      apply Exists.intro
      constructor
      unfold tensorFamily
      repeat' with_reducible first
        | apply moves_assocApp
        | apply moves_assocInvApp
        | exact moves_id _
        | apply Moves.tensorHom
        | apply Moves.comp
      any_goals exact moves_appHom_swap (K.halfBraiding d) fun j i => hp d j i
      any_goals exact moves_appHom_swap (K.halfBraiding e) fun j i => hp e j i
      all_goals first | exact rfl | skip
      intro p
      rfl
    exact ((moves_appHom_swap h fun i z => hh i _).comp hψ v).trans (hψ' _)
  obtain ⟨T, hT⟩ := exists_trivialisation_scalesBy hbij hmove fun p => Units.mk0 (wT p) (hwT p)
  refine ⟨T, ?_, ?_⟩
  · have hsq := (TwistedCentre.scalesBy_square h (moves_chiHom (K := K) d e)).inv
    have hlift := (scalesBy_tensorLift_single hx i₀ huniq hdeg d e).inv
    change LegsComm (Bicategory.sqVPaste (TwistedCentre.appSquare h (chiHom K d e)).symm
      (K.tensorLift d e a).symm) (Bicategory.unitSquare _) T.hom (t (MZ.tensorObj d e)).hom
    unfold LegsComm
    simp only [Bicategory.sqVPaste, Bicategory.unitSquare, Iso.trans_hom, Iso.symm_hom]
    apply ScalesBy.eq
    rotate_left
    · repeat' first
        | exact hT
        | exact @ScalesBy.of_isPlain _ _ _ _ _ _ _ _ (isPlain_associator _ _ _)
        | exact @ScalesBy.of_isPlain _ _ _ _ _ _ _ _
            (@isPlain_inv _ _ _ _ _ _ _ _ (isPlain_associator _ _ _))
        | exact @ScalesBy.of_isPlain _ _ _ _ _ _ _ _ (isPlain_leftUnitor _)
        | exact ScalesBy.inv (@ScalesBy.of_isPlain _ _ _ _ _ _ _ _ (isPlain_rightUnitor _))
        | apply ScalesBy.comp
        | apply ScalesBy.whiskerRight
    · repeat' first
        | exact ht _
        | exact hsq
        | exact hlift
        | exact @ScalesBy.of_isPlain _ _ _ _ _ _ _ _ (isPlain_associator _ _ _)
        | exact @ScalesBy.of_isPlain _ _ _ _ _ _ _ _
            (@isPlain_inv _ _ _ _ _ _ _ _ (isPlain_associator _ _ _))
        | exact @ScalesBy.of_isPlain _ _ _ _ _ _ _ _ (isPlain_leftUnitor _)
        | exact ScalesBy.inv (@ScalesBy.of_isPlain _ _ _ _ _ _ _ _ (isPlain_rightUnitor _))
        | apply ScalesBy.comp
        | apply ScalesBy.whiskerRight
        | apply ScalesBy.whiskerLeft
        | apply ScalesBy.of_isPlain
      repeat' first
        | exact moves_id _
        | exact moves_chiHom d e
        | exact moves_appHom_swap h fun i z => hh i _
        | apply Moves.tensorHom
        | apply Moves.comp
      all_goals exact rfl
    · rintro ⟨i, j, r⟩
      obtain rfl := huniq i
      simp only [Units.val_mk0, inv_one, one_mul, mul_one, Prod.map]
      have hdegχ : (K.obj (MZ.tensorObj d e)).deg ((chiHom K d e).tgt (pairVector K d e (j, r))) =
          (K.obj d).deg j * (K.obj e).deg r :=
        ((chiHom K d e).deg_tgt _).trans
          (congrArg ((tensorAssociator k G).tensorObj (K.obj d) (K.obj e)).deg
            (src_pairVector (K := K) d e (j, r)))
      rw [hdegχ, liftScalar_eq hx hdom hcov, src_pairVector]
      have h₁ := weight_ne_zero hx hdom hcov (MZ.tensorObj d e)
        ((chiHom K d e).tgt (pairVector K d e (j, r)))
      have h₂ := weight_ne_zero hx hdom hcov d j
      have h₃ := weight_ne_zero hx hdom hcov e r
      have h₄ := TwistedCentre.summandScalar_ne_zero h (K.obj (MZ.tensorObj d e)) i
        ((chiHom K d e).tgt (pairVector K d e (j, r)))
      have h₅ := TwistedCentre.summandScalar_ne_zero (K.halfBraiding (MZ.tensorObj d e)) (K.obj y)
        ((chiHom K d e).tgt (pairVector K d e (j, r))) i
      have h₆ := TwistedCentre.summandScalar_ne_zero (K.halfBraiding d) (K.obj y) j i
      have h₇ := TwistedCentre.summandScalar_ne_zero (K.halfBraiding e) (K.obj y) r i
      have h₈ := hφ₀ ((K.obj d).deg j * (K.obj e).deg r)
      have h₉ := mirror_ne_zero hx hdom hcov ((K.obj d).deg j) ((K.obj e).deg r)
      simp only [wT, Wd, We, Sd, Se]
      field_simp
      ring
    · exact injective_src_comp (TwistedCentre.injective_src_tensor Function.injective_id
        (bijective_chiHom K d e).1) Function.injective_id
  · have hfac := scalesBy_factorsCell h (K.halfBraiding d) (K.halfBraiding e) hh (hp d) (hp e)
      (ht d) (ht e)
    refine ScalesBy.eq Function.injective_id (scalesBy_tensorCell hT) hfac ?_
    rintro ⟨⟨i, j⟩, r⟩
    obtain rfl := huniq i
    dsimp only
    erw [TwistedCentre.monScalar_eq, hh]
    have h₁ := TwistedCentre.summandScalar_ne_zero h (K.obj d) i j
    have h₂ := TwistedCentre.summandScalar_ne_zero h (K.obj e) i r
    have h₃ := mirror_ne_zero hx hdom hcov ((K.obj d).deg j) ((K.obj e).deg r)
    have h₄ := hφ₀ ((K.obj d).deg j * (K.obj e).deg r)
    have h₅ := hφ₀ ((K.obj d).deg j)
    have h₆ := hφ₀ ((K.obj e).deg r)
    have hφ' := hφ ((K.obj d).deg j) ((K.obj e).deg r)
    simp only [Units.val_mk0, wT, Wd, We, Sd, Se]
    field_simp
    linear_combination (-(TwistedCentre.summandScalar h P i (j, r) * weight hx hdom hcov d j *
      weight hx hdom hcov e r * TwistedCentre.summandScalar (K.halfBraiding d) a j i *
      TwistedCentre.summandScalar (K.halfBraiding e) a r i *
      TwistedCentre.summandScalar h (K.obj d) i j *
      TwistedCentre.summandScalar h (K.obj e) i r)) * hφ'

end FarTopology.Fusion.Detection

end
