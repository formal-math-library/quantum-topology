import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.Circle
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.NatCoevCoev

/-!
# A circle passes the insertion of a pair

An inserted and removed pair passes the insertion of a pair compatibly with reduction. As two
insertions interchange compatibly, so do a removal and an insertion where the removed letters
belong to one pair.

## Main results

* `PairNormal.compatible_circle_coev`: a circle passes an insertion compatibly with reduction.
* `PairNormal.compatibleAt_natEv_coev_addPair`: a removal interchanges with an insertion at a pair
  just inserted.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

namespace PairNormal

variable {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- A circle passes the insertion of a pair compatibly with reduction. -/
theorem compatible_circle_coev (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (d : ElbowIsos obj a b e c) (K : List O) :
    Compatible φ ((ElbowMove.circle (a := a) (b := b) (.of (.coev K))).eval d) := by
  rw [compatible_iff, eval_circle]
  intro N
  refine compatibleAt_of_upTo H hφ
    (.cons H hφ hab (stepsUpTo_coev N) (.circle H hφ hab (reducesUpTo_nil _)))
    (.circle H hφ hab (.cons H hφ hab (stepsUpTo_coev N.addLoop) (reducesUpTo_nil _))) ?_
  convert Related.refl (obj := obj) (e := e) (c := c) N.addLoop.addPair using 1
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.inv_comp_eq, Iso.refl_hom, Category.comp_id]
  obtain ⟨n, P, w⟩ := N
  have h := headCircle_natural e c (α_ (pairsHom obj c P) (w.eval obj) _ ≪≫
    whiskerLeftIso (pairsHom obj c P) (coevHeadNat c (w.eval obj)) ≪≫ (α_ _ _ _).symm).hom
  rw [headCircle_comp e c (_ ≫ _) (coevHead c (nest obj K))] at h
  dsimp only [eval, endoPow] at h ⊢
  refine Eq.trans ?_ (Eq.trans
    (congrArg (fun η => 𝟙 _ ⊗≫ endoPow (c ≫ e) n ◁ η ⊗≫ 𝟙 _) h.symm) ?_)
  all_goals
    simp only [evalCircle, evalAddPair, circleHeadNat]
    dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval, eval, endoPow, Iso.trans_hom,
      Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso, whiskerRightIso,
      Functor.mapIso_hom, Functor.mapIso_inv, Iso.refl_hom, Iso.refl_inv]
    bicategory

/-- A removal interchanges with an insertion compatibly at a pair just inserted. -/
theorem compatibleAt_natEv_coev_addPair (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) (d : ElbowIsos obj a b e c) {K : List O} (N : PairNormal a b K) :
    CompatibleAt φ N.addPair ((ElbowMove.natEv (.of (.coev (a := a) (b := b) K))).eval d) := by
  have hc : Compatible φ _ := Compatible.append (e := e) (c := c) H hφ hab
    (compatible_natCoev_coev H hφ hab d K) (.single (.of (.ev (a :: b :: K))))
  have h := CompatibleAt.trans hab (CompatibleAt.symm H (Compatible.compatibleAt @hc N))
    (Compatible.compatibleAt (compatible_circle_coev H hφ hab d K) N)
  obtain ⟨K', η, hs, hr⟩ := stepsUpTo_coev (e := e) (c := c) (φ := φ) N
  refine CompatibleAt.of_related H hφ hab (hr.symm H) (CompatibleAt.of_prepend hs ?_)
  convert h using 1
  simp only [ElbowMove.circle, ElbowMove.eval]
  ext
  simp

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
