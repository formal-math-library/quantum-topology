/-
The cells over tensor comparisons at an object with one invisible summand.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.Mirror

/-!
# Cells over tensor comparisons at one invisible summand

At an object with a single summand, of an invisible degree, the cell of a central homomorphism
over a tensor comparison scales by the scalar at the point times a ratio of summand scalars.

## Main results

* `FarTopology.Fusion.Detection.scalesBy_tensorLift_single`: the scalars.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.Detection

open HigherFusion HigherFusion.GradedTwoVect

section Monomial

variable {k : Type z} [Field k] {G : Type} {X Y : GradedTwoVect k G} {f g : X ⟶ Y}

/-- An isomorphism of 1-morphisms with at most one basis vector at each summand only relabels and
scales, by nonzero scalars. -/
theorem exists_scalesBy (φ : f ≅ g) (hf : Function.Injective f.src)
    (hg : Function.Injective g.src) :
    ∃ w : X.ι → k, ScalesBy φ.hom w ∧ ∀ b, w (f.src b) ≠ 0 := by
  choose c hc using exists_ends φ
  choose d hd using exists_ends φ.symm
  let e : f.basis ≃ g.basis :=
    ⟨c, d, fun b => hf ((hd _).1.trans (hc b).1), fun b => hg ((hc _).1.trans (hd b).1)⟩
  obtain ⟨w, hw⟩ : ∃ w : X.ι → k, ∀ b, w (f.src b) = φ.hom.mat b (e b) := by
    refine ⟨fun i => if hi : ∃ b, f.src b = i then φ.hom.mat hi.choose (e hi.choose) else 1,
      fun b => ?_⟩
    have hi : ∃ b', f.src b' = f.src b := ⟨b, rfl⟩
    simp only [dif_pos hi]
    rw [hf hi.choose_spec]
  have heq : φ.hom = monoHom e (fun b => w (f.src b)) (fun b => (hc b).1) fun b => (hc b).2 :=
    hom₂_ext fun b b' => by
      change φ.hom.mat b b' = ite _ _ _
      split_ifs with hb
      · rw [hw, ← hb]
      · exact φ.hom.mat_eq_zero _ _ fun he => hb (hg ((hc b).1.trans he.1))
  exact ⟨w, ⟨e, _, _, heq⟩, coeff_ne_zero φ heq⟩

end Monomial

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω)} {x : G} (hx : IsInvisible K x)

variable (K) in
/-- The vector of the comparison of a tensor product at a pair of summands. -/
def pairVector (d e : Z) (z : (K.obj d).ι × (K.obj e).ι) : (chiHom K d e).basis :=
  (Equiv.ofBijective _ (bijective_chiHom K d e)).symm z

/-- The vector of a pair starts there. -/
theorem src_pairVector (d e : Z) (z : (K.obj d).ι × (K.obj e).ι) :
    (chiHom K d e).src (pairVector K d e z) = z :=
  (Equiv.ofBijective _ (bijective_chiHom K d e)).apply_symm_apply z

/-- The vector of the start of a vector. -/
theorem pairVector_src (d e : Z) (v : (chiHom K d e).basis) :
    pairVector K d e ((chiHom K d e).src v) = v :=
  (Equiv.ofBijective _ (bijective_chiHom K d e)).symm_apply_apply v

/-- The comparison moves summands. -/
theorem moves_chiHom (d e : Z) :
    Moves (chiHom K d e) fun z => (chiHom K d e).tgt (pairVector K d e z) :=
  fun v => congrArg _ (pairVector_src d e v).symm

/-- A composite half-braiding of images has one basis vector from each summand. -/
theorem bijective_pairFamily (d e : Z) (a : GradedTwoVect k G) :
    Function.Bijective (tensorFamily (TwistedCentre.appHom (K.halfBraiding d))
      (TwistedCentre.appHom (K.halfBraiding e)) a).src :=
  bijective_src_comp Function.bijective_id (bijective_src_comp
    (Function.bijective_id.prodMap (TwistedCentre.bijective_app (K.halfBraiding e) a).1)
    (bijective_src_comp Function.bijective_id (bijective_src_comp
      ((TwistedCentre.bijective_app (K.halfBraiding d) a).1.prodMap Function.bijective_id)
      Function.bijective_id)))

/-- The square of a composite half-braiding scales by the product of the ratios of its factors. -/
theorem scalesBy_tensorFamilySquares {a c y y' : GradedTwoVect k G}
    (h : TwoHalfBraiding (monoidal ω hω) a) (m : TwoHalfBraiding (monoidal ω hω) c)
    {g : y ⟶ y'} {φ : y.ι → y'.ι} (hg : Moves g φ) :
    ScalesBy (tensorFamilySquares (S := tensorAssociator k G) (h := TwistedCentre.appHom h)
      (k := TwistedCentre.appHom m) (fun g => TwistedCentre.appSquare h g)
      (fun g => TwistedCentre.appSquare m g) g).hom fun p =>
      TwistedCentre.summandScalar m y' p.1.2 (φ p.2) /
          TwistedCentre.summandScalar m y p.1.2 p.2 *
        (TwistedCentre.summandScalar h y' p.1.1 (φ (p.2)) /
          TwistedCentre.summandScalar h y p.1.1 p.2) := by
  unfold tensorFamilySquares tensorFamily
  simp only [pasteNat, TensorAssociator.tensorNat, idNat, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom]
  apply ScalesBy.congr
  repeat' first
    | exact TwistedCentre.scalesBy_square m hg
    | exact TwistedCentre.scalesBy_square h hg
    | apply ScalesBy.comp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.tensor₂
    | apply ScalesBy.of_isPlain
  repeat' first
    | apply moves_assocApp
    | apply moves_assocInvApp
    | exact moves_id _
    | exact hg
    | apply Moves.tensorHom
    | apply Moves.comp
  all_goals first | exact rfl | exact moves_appHom _ _ | skip
  rintro ⟨⟨i, j⟩, r⟩
  simp only [one_mul, mul_one]
  rfl

include hx in
/-- The cell over a comparison at the point scales by the scalar over the comparison. -/
theorem scalesBy_tensorLift_point (d e : Z) :
    ScalesBy (K.tensorLift d e (point x)).hom fun p =>
      liftScalar hx d e (pairVector K d e p.1) := by
  obtain ⟨hs, ht, h⟩ := hom_eq_monoHom (fixes_pair hx d e) (fixes_image hx _)
    (cellMat_tensorLift hx d e)
  refine ⟨_, hs, ht, h.trans (monoHom_congr (fun _ => rfl) fun p => ?_)⟩
  exact congrArg (liftScalar hx d e) (pairVector_src d e p.fst.1).symm

include hx in
/-- **The cell over a comparison at an object with one invisible summand.** -/
theorem scalesBy_tensorLift_single {a : GradedTwoVect k G} (i₀ : a.ι) (huniq : ∀ i, i = i₀)
    (hdeg : a.deg i₀ = x) (d e : Z) :
    ScalesBy (K.tensorLift d e a).hom fun p =>
      liftScalar hx d e (pairVector K d e p.1) *
          TwistedCentre.summandScalar (K.halfBraiding (MZ.tensorObj d e)) a
            ((chiHom K d e).tgt (pairVector K d e p.1)) p.2 /
        (TwistedCentre.summandScalar (K.halfBraiding d) a p.1.1 p.2 *
          TwistedCentre.summandScalar (K.halfBraiding e) a p.1.2 p.2) := by
  let g : point x ⟶ a := single (pointPlace i₀ hdeg)
  have hgm : Moves g fun _ => i₀ := fun _ => rfl
  have hgb : Function.Bijective g.src := ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩
  obtain ⟨w, hw, hw0⟩ := exists_scalesBy (K.tensorLift d e a)
    (injective_src_comp (TwistedCentre.injective_src_tensor (bijective_chiHom K d e).1
      Function.injective_id) (TwistedCentre.bijective_app (K.halfBraiding _) a).1.1)
    (injective_src_comp (bijective_pairFamily d e a).1
      (TwistedCentre.injective_src_tensor Function.injective_id (bijective_chiHom K d e).1))
  have hbij : Function.Bijective ((tensorAssociator k G).tensorHom (chiHom K d e) (𝟙 a) ≫
      TwistedCentre.appHom (K.halfBraiding (MZ.tensorObj d e)) a).src :=
    bijective_src_comp ((bijective_chiHom K d e).prodMap Function.bijective_id)
      (TwistedCentre.bijective_app (K.halfBraiding _) a).1
  refine hw.congr fun p => ?_
  obtain ⟨z, i⟩ := p
  rw [huniq i]
  have hnat := K.tensorLift_natural d e g
  change (tensorAssociator k G).tensorHom (𝟙 _) g ◁ (K.tensorLift d e a).hom ≫
      (pasteNat (tensorFamilySquares (S := tensorAssociator k G)
        (h := TwistedCentre.appHom (K.halfBraiding d))
        (k := TwistedCentre.appHom (K.halfBraiding e))
        (fun g => TwistedCentre.appSquare (K.halfBraiding d) g)
        (fun g => TwistedCentre.appSquare (K.halfBraiding e) g) g)
        ((tensorAssociator k G).tensorInterchange g (chiHom K d e))).hom =
    (pasteNat ((tensorAssociator k G).tensorInterchange (chiHom K d e) g).symm
        (TwistedCentre.appSquare (K.halfBraiding (MZ.tensorObj d e)) g)).hom ≫
      (K.tensorLift d e (point x)).hom ▷ (tensorAssociator k G).tensorHom g (𝟙 _) at hnat
  have hA : ScalesBy ((tensorAssociator k G).tensorHom (𝟙 _) g ◁ (K.tensorLift d e a).hom ≫
      (pasteNat (tensorFamilySquares (S := tensorAssociator k G)
        (h := TwistedCentre.appHom (K.halfBraiding d))
        (k := TwistedCentre.appHom (K.halfBraiding e))
        (fun g => TwistedCentre.appSquare (K.halfBraiding d) g)
        (fun g => TwistedCentre.appSquare (K.halfBraiding e) g) g)
        ((tensorAssociator k G).tensorInterchange g (chiHom K d e))).hom) fun q =>
      w (q.1, i₀) * (TwistedCentre.summandScalar (K.halfBraiding e) a q.1.2 i₀ *
        TwistedCentre.summandScalar (K.halfBraiding d) a q.1.1 i₀) := by
    simp only [pasteNat, TensorAssociator.tensorInterchange, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom]
    apply ScalesBy.congr
    repeat' first
      | apply ScalesBy.tensor₂
      | exact scalesBy_tensorFamilySquares (K.halfBraiding d) (K.halfBraiding e) hgm
      | exact hw
      | apply ScalesBy.comp
      | apply ScalesBy.whiskerRight
      | apply ScalesBy.whiskerLeft
      | exact @ScalesBy.of_isPlain _ _ _ _ _ _ _ _
          (@isPlain_inv _ _ _ _ _ _ _ _ (isPlain_associator _ _ _))
      | exact @ScalesBy.of_isPlain _ _ _ _ _ _ _ _ (isPlain_associator _ _ _)
      | exact @ScalesBy.of_isPlain _ _ _ _ _ _ _ _ (isPlain_tensorator _ _ _ _)
      | exact @ScalesBy.of_isPlain _ _ _ _ _ _ _ _
          (@isPlain_inv _ _ _ _ _ _ _ _ (isPlain_tensorator _ _ _ _))
      | apply ScalesBy.of_isPlain
    repeat' first
      | apply moves_assocApp
      | apply moves_assocInvApp
      | exact moves_id _
      | exact hgm
      | exact moves_chiHom d e
      | apply Moves.tensorHom
      | apply Moves.comp
    all_goals first | exact rfl | exact moves_appHom _ _ | skip
    rintro ⟨⟨j, r⟩, u⟩
    simp only [one_mul, mul_one]
    change w ((j, r), i₀) * (TwistedCentre.summandScalar (K.halfBraiding e) a r i₀ /
        TwistedCentre.summandScalar (K.halfBraiding e) (point x) r () *
      (TwistedCentre.summandScalar (K.halfBraiding d) a j i₀ /
        TwistedCentre.summandScalar (K.halfBraiding d) (point x) j ())) = _
    simp only [TwistedCentre.summandScalar_point, div_one]
  have hB : ScalesBy ((pasteNat ((tensorAssociator k G).tensorInterchange (chiHom K d e) g).symm
        (TwistedCentre.appSquare (K.halfBraiding (MZ.tensorObj d e)) g)).hom ≫
      (K.tensorLift d e (point x)).hom ▷ (tensorAssociator k G).tensorHom g (𝟙 _)) fun q =>
      TwistedCentre.summandScalar (K.halfBraiding (MZ.tensorObj d e)) a
          ((chiHom K d e).tgt (pairVector K d e q.1)) i₀ *
        liftScalar hx d e (pairVector K d e q.1) := by
    simp only [pasteNat, TensorAssociator.tensorInterchange, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    apply ScalesBy.congr
    repeat' first
      | exact TwistedCentre.scalesBy_square (K.halfBraiding (MZ.tensorObj d e)) hgm
      | exact scalesBy_tensorLift_point hx d e
      | apply ScalesBy.comp
      | apply ScalesBy.whiskerRight
      | apply ScalesBy.whiskerLeft
      | apply ScalesBy.of_isPlain
    repeat' first
      | exact moves_id _
      | exact moves_chiHom d e
      | exact hgm
      | apply Moves.tensorHom
      | apply Moves.comp
    all_goals first | exact rfl | skip
    rintro ⟨q, u⟩
    simp only [one_mul, mul_one]
    change TwistedCentre.summandScalar (K.halfBraiding (MZ.tensorObj d e)) a
        ((chiHom K d e).tgt (pairVector K d e q)) i₀ /
      TwistedCentre.summandScalar (K.halfBraiding (MZ.tensorObj d e)) (point x) _ () * _ = _
    rw [TwistedCentre.summandScalar_point, div_one]
  rw [hnat] at hA
  obtain ⟨b, hb⟩ := hbij.2 (z, i₀)
  obtain ⟨v, hv⟩ := hgb.2 ()
  have hz : w (z, i₀) ≠ 0 := hb ▸ hw0 b
  have hm := ScalesBy.weight_eq hA hB (Meet.mk (z, v) b hb.symm) (mul_ne_zero hz
    (mul_ne_zero (TwistedCentre.summandScalar_ne_zero _ _ _ _)
      (TwistedCentre.summandScalar_ne_zero _ _ _ _)))
  change w (z, i₀) * (TwistedCentre.summandScalar (K.halfBraiding e) a z.2 i₀ *
      TwistedCentre.summandScalar (K.halfBraiding d) a z.1 i₀) =
    TwistedCentre.summandScalar (K.halfBraiding (MZ.tensorObj d e)) a
      ((chiHom K d e).tgt (pairVector K d e z)) i₀ * liftScalar hx d e (pairVector K d e z) at hm
  rw [eq_div_iff (mul_ne_zero (TwistedCentre.summandScalar_ne_zero _ _ _ _)
    (TwistedCentre.summandScalar_ne_zero _ _ _ _))]
  linear_combination hm

end FarTopology.Fusion.Detection

end
