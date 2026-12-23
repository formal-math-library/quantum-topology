/-
Cells of images at an image with one summand in an invisible degree.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.Transparent

/-!
# The cell of an image at a transparent image

Let `K y` have one summand, in an invisible degree. The cell of a 1-morphism at `K y` relabels
the bases, scaled by the cell at the point and the ratio of the half-braidings at the two ends.

## Main results

* `FarTopology.Fusion.Detection.cell_hom_eq`.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.Detection

open HigherFusion HigherFusion.GradedTwoVect

/-- The entries of a square with two relabelling sides. -/
theorem mat_of_comp_eq {k : Type z} [Field k] {G : Type} {X Y : GradedTwoVect k G}
    {f g f' g' : X ⟶ Y} {η : f ⟶ g} {θ : f' ⟶ g'} {e : g.basis ≃ g'.basis}
    {c : g.basis → k}
    {e' : f.basis ≃ f'.basis} {c' : f.basis → k} {hs ht hs' ht'}
    (h : η ≫ monoHom e c hs ht = monoHom e' c' hs' ht' ≫ θ) (p : f.basis) (r : g.basis) :
    η.mat p r * c r = c' p * θ.mat (e' p) (e r) := by
  have := congrArg (fun m => Hom₂.mat m p (e r)) h
  simpa only [comp_monoHom_mat, monoHom_comp_mat, Equiv.symm_apply_apply] using this

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω)} {x : G} (hx : IsInvisible K x)
  {y : Z} {i₀ : (K.obj y).ι} (huniq : ∀ l, l = i₀) (hdeg : (K.obj y).deg i₀ = x)

/-- The entries of the cell of an image at the point. -/
theorem mat_image (hx : IsInvisible K x) {d d' : Z} (f : d ⟶ d')
    (p : ((tensorAssociator k G).tensorHom (K.map f) (𝟙 (point x)) ≫
      TwistedCentre.appHom (K.halfBraiding d') (point x)).basis)
    (q : (TwistedCentre.appHom (K.halfBraiding d) (point x) ≫
      (tensorAssociator k G).tensorHom (𝟙 (point x)) (K.map f)).basis) :
    (K.cell f (point x)).hom.mat p q =
      if srcEquiv (fixes_image hx d') (K.map f) p = tgtEquiv (fixes_image hx d) (K.map f) q then
        cellScalar hx f (srcEquiv (fixes_image hx d') (K.map f) p) else 0 := by
  rw [← cellMat_image hx f, cellMat, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The bases of the two sides of the cell of an image at the transparent image. -/
def imageEquiv (hx : IsInvisible K x) (huniq : ∀ l, l = i₀) (hdeg : (K.obj y).deg i₀ = x)
    {d d' : Z} (f : d ⟶ d') :
    ((tensorAssociator k G).tensorHom (K.map f) (𝟙 (K.obj y)) ≫
        TwistedCentre.appHom (K.halfBraiding d') (K.obj y)).basis ≃
      (TwistedCentre.appHom (K.halfBraiding d) (K.obj y) ≫
        (tensorAssociator k G).tensorHom (𝟙 (K.obj y)) (K.map f)).basis where
  toFun p := Meet.mk ((TwistedCentre.appEquiv (K.halfBraiding d) (K.obj y)).symm
      ((K.map f).src p.fst.1, i₀)) (i₀, p.fst.1)
    ((TwistedCentre.tgt_appEquiv_symm (K.halfBraiding d) (K.obj y) _).trans
      (Prod.ext rfl (by rw [hdeg, hx.perm_eq]; rfl)))
  invFun q := Meet.mk (q.snd.2, i₀)
    ((TwistedCentre.appEquiv (K.halfBraiding d') (K.obj y)).symm ((K.map f).tgt q.snd.2, i₀))
    (TwistedCentre.src_appEquiv_symm (K.halfBraiding d') (K.obj y) _).symm
  left_inv p := Meet.ext (Prod.ext rfl (huniq _).symm)
    ((TwistedCentre.appEquiv (K.halfBraiding d') (K.obj y)).symm_apply_eq.2
      ((show ((K.map f).tgt p.fst.1, i₀) = ((K.map f).tgt p.fst.1, p.fst.2) from
        Prod.ext rfl (huniq _).symm).trans p.meet))
  right_inv q := by
    refine Meet.ext ((TwistedCentre.appEquiv (K.halfBraiding d) (K.obj y)).symm_apply_eq.2 ?_)
      (Prod.ext (huniq _).symm rfl)
    have hm := q.meet
    rw [TwistedCentre.app_tgt] at hm
    refine Prod.ext ?_ (huniq _).symm
    change (K.map f).src q.snd.2 = ((TwistedCentre.appHom _ _).src q.fst).1
    refine (congrArg Prod.snd hm).symm.trans ?_
    rw [huniq ((TwistedCentre.appHom _ _).src q.fst).2, hdeg, hx.perm_eq]

include hx huniq hdeg in
/-- The cell of an image at the transparent image. -/
theorem cell_hom_eq {d d' : Z} (f : d ⟶ d') :
    ∃ hs ht, (K.cell f (K.obj y)).hom = monoHom
      (f := (tensorAssociator k G).tensorHom (K.map f) (𝟙 (K.obj y)) ≫
        TwistedCentre.appHom (K.halfBraiding d') (K.obj y))
      (g := TwistedCentre.appHom (K.halfBraiding d) (K.obj y) ≫
        (tensorAssociator k G).tensorHom (𝟙 (K.obj y)) (K.map f))
      (imageEquiv hx huniq hdeg f)
      (fun p => cellScalar hx f p.fst.1 *
        (TwistedCentre.summandScalar (K.halfBraiding d') (K.obj y) ((K.map f).tgt p.fst.1) i₀ /
          TwistedCentre.summandScalar (K.halfBraiding d) (K.obj y) ((K.map f).src p.fst.1) i₀))
      hs ht := by
  let P : point x ⟶ K.obj y := single (pointPlace i₀ hdeg)
  have hn : (tensorAssociator k G).tensorHom (𝟙 (K.obj d)) P ◁
        (K.cell f (K.obj y)).hom ≫
      (pasteNat (TwistedCentre.appSquare (K.halfBraiding d) P)
        ((tensorAssociator k G).tensorInterchange P (K.map f))).hom =
      (pasteNat ((tensorAssociator k G).tensorInterchange (K.map f) P).symm
          (TwistedCentre.appSquare (K.halfBraiding d') P)).hom ≫
        (K.cell f (point x)).hom ▷ (tensorAssociator k G).tensorHom P (𝟙 (K.obj d')) :=
    K.cell_natural f P
  simp only [pasteNat, TensorAssociator.tensorInterchange, TwistedCentre.squares_eq,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorHomIso_hom, tensorHomIso_inv, tensorator_eq, monoIso_hom,
    monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq, whiskerLeft_monoHom,
    monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp] at hn
  refine ⟨fun p => ?_, fun p => ?_, hom₂_ext fun p q => ?_⟩
  · exact (TwistedCentre.src_appEquiv_symm (K.halfBraiding d) (K.obj y) _).trans
      (Prod.ext rfl (huniq _).symm)
  · change (i₀, (K.map f).tgt p.fst.1) = (TwistedCentre.appHom _ _).tgt p.snd
    rw [TwistedCentre.app_tgt, ← p.meet]
    refine Prod.ext (huniq _).symm ?_
    change _ = TwistedCentre.perm (K.halfBraiding d') ((K.obj y).deg p.fst.2) _
    rw [huniq p.fst.2, hdeg, hx.perm_eq]
    rfl
  · obtain ⟨⟨⟨b, l⟩, v⟩, hv⟩ := p
    obtain rfl := huniq l
    let p₀ : ((tensorAssociator k G).tensorHom (K.map f) (𝟙 (K.obj y)) ≫
        TwistedCentre.appHom (K.halfBraiding d') (K.obj y)).basis := Meet.mk (b, l) v hv
    change Hom₂.mat (K.cell f (K.obj y)).hom p₀ q = _
    by_cases hq : (TwistedCentre.appHom (K.halfBraiding d) (K.obj y)).src q.fst =
        ((K.map f).src b, l)
    · let p₁ : ((tensorAssociator k G).tensorHom (𝟙 (K.obj d)) P ≫
          (tensorAssociator k G).tensorHom (K.map f) (𝟙 (K.obj y)) ≫
          TwistedCentre.appHom (K.halfBraiding d') (K.obj y)).basis :=
        Meet.mk ((K.map f).src b, ()) p₀ rfl
      let r : ((tensorAssociator k G).tensorHom (𝟙 (K.obj d)) P ≫
          TwistedCentre.appHom (K.halfBraiding d) (K.obj y) ≫
          (tensorAssociator k G).tensorHom (𝟙 (K.obj y)) (K.map f)).basis :=
        Meet.mk ((K.map f).src b, ()) q hq.symm
      have h := mat_of_comp_eq hn p₁ r
      erw [whiskerLeft_mat, whiskerRight_mat, mat_image hx] at h
      simp only [inv_one, Units.val_one, one_mul, mul_one] at h
      rw [if_pos (show p₁.fst = r.fst from rfl)] at h
      change Hom₂.mat (K.cell f (K.obj y)).hom p₀ q *
          TwistedCentre.squareScalar (K.halfBraiding d) ((K.map f).src b) (place P ()) =
        TwistedCentre.squareScalar (K.halfBraiding d') ((K.map f).tgt b) (place P ()) *
          @ite k (((), TwistedCentre.perm (K.halfBraiding d') x ((K.map f).tgt b)) =
              ((), (K.map f).tgt q.snd.2)) (Classical.propDecidable _)
            (@ite k (b = q.snd.2) (Classical.propDecidable _) (cellScalar hx f b) 0) 0 at h
      rw [TwistedCentre.squareScalar_eq, TwistedCentre.squareScalar_eq] at h
      change _ * (TwistedCentre.summandScalar (K.halfBraiding d) (K.obj y) _ l /
          TwistedCentre.summandScalar (K.halfBraiding d) (point x) _ ()) =
        TwistedCentre.summandScalar (K.halfBraiding d') (K.obj y) _ l /
          TwistedCentre.summandScalar (K.halfBraiding d') (point x) _ () * _ at h
      rw [TwistedCentre.summandScalar_point, TwistedCentre.summandScalar_point, div_one,
        div_one] at h
      have := TwistedCentre.summandScalar_ne_zero (K.halfBraiding d) (K.obj y) ((K.map f).src b) l
      change _ = ite (imageEquiv hx huniq hdeg f p₀ = q) _ _
      by_cases hb : b = q.snd.2
      · have hr : ((imageEquiv hx huniq hdeg f).symm q) = p₀ :=
          Meet.ext (Prod.ext hb.symm rfl)
            ((TwistedCentre.appEquiv _ _).symm_apply_eq.2 (Eq.trans (by rw [hb]; rfl) hv))
        rw [if_pos ((imageEquiv hx huniq hdeg f).eq_symm_apply.1 hr.symm)]
        rw [if_pos hb, if_pos
          (show ((), TwistedCentre.perm (K.halfBraiding d') x ((K.map f).tgt b)) =
            ((), (K.map f).tgt q.snd.2) by rw [hx.perm_eq, hb])] at h
        field_simp
        linear_combination h
      · rw [if_neg hb, ite_self, mul_zero] at h
        exact ((mul_eq_zero.1 h).resolve_right this).trans
          (if_neg fun e => hb (congrArg (fun s => s.snd.2) e)).symm
    · refine ((K.cell f (K.obj y)).hom.mat_eq_zero p₀ q fun e => hq e.1.symm).trans ?_
      change _ = ite (imageEquiv hx huniq hdeg f p₀ = q) _ _
      refine (if_neg fun e => hq ?_).symm
      rw [← e]
      exact TwistedCentre.src_appEquiv_symm (K.halfBraiding d) (K.obj y) _

end FarTopology.Fusion.Detection

end
