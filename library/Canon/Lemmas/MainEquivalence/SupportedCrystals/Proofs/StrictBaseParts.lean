import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.StrictParts

/-!
# Embedded strict squares over a part of the base

Let a square of functors of prestacks commute on the nose and be an embedded part of the 2-fibre
product.  Over a part of the base the points of an embedded part of the square are an embedded part
of the 2-fibre product, also where the part of the base is not embedded in the whole.

## Main results

* `MainEquivalence.isPointEquivalence_pairLift_of_bijective`: base changes of full parts.
* `MainEquivalence.isEmbeddedPart_restrictedMap_over`: parts of an embedded strict square over a
  part of the base.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel
  SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (fiberProduct FiberProductPoint restrictPointsι
  restrictPointsLift)

namespace MainEquivalence

/-- **The base change of a full part** is the part of the pairs whose first point lies in it. -/
theorem isPointEquivalence_pairLift_of_bijective {k : Type u} [CommRing k]
    {W V P Y : ClassicalPrestack k} {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {c : P.toBasedCategory ⥤ᵇ W.toBasedCategory} {y : Y.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {p : P.toBasedCategory ⥤ᵇ Y.toBasedCategory} (θ : c.comp b ⟶ p.comp y)
    (hc : ∀ a a', Function.Bijective (c.map : (a ⟶ a') → _))
    (hy : ∀ a a', Function.Bijective (y.map : (a ⟶ a') → _))
    (h : ∀ x : (fiberProduct b y).obj, ∃ (a : P.obj) (φ : c.obj a ⟶ x.fst),
      W.p.IsHomLift (𝟙 (W.p.obj x.fst)) φ) : IsPointEquivalence (pairLift c p θ) := by
  let s (a : P.obj) : b.obj (c.obj a) ⟶ y.obj (p.obj a) := θ.toNatTrans.app a
  have hs (a : P.obj) : IsIso (s a) := isIso_transformation_app θ a
  refine ⟨fun a a' => ⟨fun m n e => (hc _ _).1 (congrArg FiberProductPoint.Hom.fst e :),
    fun φ => ?_⟩, fun x => ?_⟩
  · obtain ⟨m, hm⟩ := (hc a a').2 φ.fst
    exact ⟨m, FiberProductPoint.Hom.ext hm ((hy _ _).1 ((cancel_epi (s a)).1
      ((θ.toNatTrans.naturality m).symm.trans ((congrArg (b.map · ≫ s a') hm).trans φ.w))))⟩
  · obtain ⟨a, φ, hφ⟩ := h x
    obtain ⟨n, hn⟩ := (hy (p.obj a) x.snd).2 (inv (s a) ≫ b.map φ ≫ x.iso.hom)
    exact ⟨a, ⟨φ, n, ((congrArg (s a ≫ ·) hn).trans (IsIso.hom_inv_id_assoc _ _)).symm⟩,
      IsHomLift.of_fac' _ _ _ (@IsHomLift.domain_eq _ _ _ _ W.p _ _ _ _ _ φ hφ) rfl
        (@IsHomLift.fac' _ _ _ _ W.p _ _ _ _ _ φ hφ)⟩

variable {k : Type u} [Field k] [CharZero k] {W V Q Z : ClassicalPrestack k}
  {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {a : Z.toBasedCategory ⥤ᵇ W.toBasedCategory}
  {q : Z.toBasedCategory ⥤ᵇ Q.toBasedCategory} {h : Q.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {S : ObjectProperty Z.obj} {hS : ∀ {x y : Z.obj}, (x ⟶ y) → S x → S y}
  {T : ObjectProperty Q.obj} {hT : ∀ {x y : Q.obj}, (x ⟶ y) → T x → T y}

/-- **Parts of an embedded strict square over a part of the base** are embedded. -/
theorem isEmbeddedPart_restrictedMap_over {w : a.comp b = q.comp h}
    (hι : IsEmbeddedPart (restrictPointsι Z S hS))
    (hE : IsEmbeddedPart (pairLift a q (eqToHom w))) :
    IsEmbeddedPart (pairLift ((restrictPointsι Z (fun z => S z ∧ T (q.obj z))
        fun m hz => ⟨hS m hz.1, hT (q.map m) hz.2⟩).comp a)
      (restrictedMap (hT := hT) fun _ hz => hz.2) (eqToHom (restrictedMap_comp _ w))) := by
  let U : ObjectProperty Z.obj := fun z => S z ∧ T (q.obj z)
  have hU {x y : Z.obj} (m : x ⟶ y) (hz : U x) : U y := ⟨hS m hz.1, hT (q.map m) hz.2⟩
  let c := restrictPointsLift (hP := hS) (restrictPointsι Z U hU) fun z => z.property.1
  let θ : c.comp ((restrictPointsι Z S hS).comp (pairLift a q (eqToHom w))) ⟶ _ :=
    invTransformation (restrictedPair (hS := hU) (hT := hT) (fun _ hz => hz.2) w)
  have hθ : IsPointEquivalence (pairLift c _ θ) := isPointEquivalence_pairLift_of_bijective θ
    (fun x y => ⟨fun _ _ e => U.hom_ext (congrArg (·.hom) e), fun m => ⟨U.homMk m.hom, rfl⟩⟩)
    (bijective_fiberProductMap_restrictPointsι b h) fun x =>
      ⟨⟨x.fst.obj, x.fst.property, hT (FiberProductPoint.Hom.snd x.iso.inv) x.snd.snd.property⟩,
        𝟙 x.fst, IsHomLift.id rfl⟩
  exact (hι.comp hE).of_square (isPointEquivalence_pairLift_swap hθ)

end MainEquivalence

end
