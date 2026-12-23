import Canon.Lemmas.LanglandsSpectral.CF.Proofs.JointlyConservative
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SmoothLocal
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DegreeSheaf
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.GerbeSection

/-!
# Isomorphisms of D-modules are seen at the points

A map of D-modules on a prestack in groupoids is an isomorphism if it is one on the morphisms out of
every point, or out of the points with a property that holds smooth locally.

## Main results

* `SatakeTheory.Tori.isIso_of_holdsSmoothLocally`
* `SatakeTheory.Tori.isIso_map_of_holdsSmoothLocally`: the same for inverse images.
* `SatakeTheory.Tori.isZero_obj_of_holdsSmoothLocally`: inverse images that vanish.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack SatakeTheory.OneLabel
open DerivedGeometry.Prestack (sheafPullback qcohHo)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {V W : ClassicalPrestack k}
  {A B : qcohHo.obj (op (deRham W))} (f : A ⟶ B)

/-- Maps of D-modules that are isomorphisms at the points with a property that holds smooth locally
are isomorphisms. -/
theorem isIso_of_holdsSmoothLocally {D : ObjectProperty W.obj} (hD : HoldsSmoothLocally D)
    (h : ∀ a : W.obj, D a → Nontrivial (W.p.obj a) →
      IsIso ((sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op a))))).map f)) :
    IsIso f := by
  have := Prestack.quasicategory_qcoh (deRham W)
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective A
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective B
  obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq f
  refine (isInvertibleEdge_iff_isIso_class c).1 (isInvertibleEdge_of_forall_dmodPullback
    (fun a : {a : W.obj // D a ∧ Nontrivial (W.p.obj a)} =>
      elementsProj W (coyoneda.obj (op a.1))) (fun a _ p => ?_) c fun a => ?_)
  · obtain ⟨b, m, hb, hm, q, hq⟩ := hD a p
    exact ⟨⟨b, hb, q.nontrivial⟩, ⟨b, 𝟙 b⟩, b, m, ⟨𝟙 b⟩, hm, q, hq⟩
  · have := Prestack.quasicategory_qcoh (deRham (elementsPrestack W (coyoneda.obj (op a.1))))
    exact (isInvertibleEdge_iff_isIso_class _).2 (h a.1 a.2.1 a.2.2)

/-- Everything that holds at all points holds smooth locally. -/
theorem holdsSmoothLocally_true {k : Type u} [CommRing k] {W : ClassicalPrestack k} :
    HoldsSmoothLocally fun _ : W.obj => True := fun x p => ⟨x, 𝟙 x, trivial, by
  rw [W.p.map_id]
  exact ⟨RingHom.Smooth.id _, p, rfl⟩⟩

/-- A map of D-modules is an isomorphism along a morphism if it is one at the images of the points
with a property that holds smooth locally. -/
theorem isIso_map_of_holdsSmoothLocally (G : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    {D : ObjectProperty V.obj} (hD : HoldsSmoothLocally D)
    (h : ∀ v : V.obj, D v → Nontrivial (V.p.obj v) →
      IsIso ((sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op (G.obj v)))))).map f)) :
    IsIso ((sheafPullback (deRhamMap G)).map f) := by
  refine isIso_of_holdsSmoothLocally _ hD fun v hv hn => ?_
  have := h v hv hn
  change IsIso ((sheafPullback (deRhamMap G) ⋙
    sheafPullback (deRhamMap (elementsProj V (coyoneda.obj (op v))))).map f)
  rw [sheafPullback_elementsProj_comp]
  exact inferInstanceAs (IsIso ((sheafPullback (deRhamMap (elementsImage G v))).map
    ((sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op (G.obj v)))))).map f)))

/-- A D-module vanishes along a morphism if it does at the images of the points with a property that
holds smooth locally. -/
theorem isZero_obj_of_holdsSmoothLocally (G : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    {D : ObjectProperty V.obj} (hD : HoldsSmoothLocally D)
    (h : ∀ v : V.obj, D v → Nontrivial (V.p.obj v) →
      IsZero ((sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op (G.obj v)))))).obj A)) :
    IsZero ((sheafPullback (deRhamMap G)).obj A) := by
  have hz := Prestack.isStableCategory_qcoh (deRham W)
  have := hz.quasicategory
  have : HasZeroObject (qcohHo.obj (op (deRham W))) := hasZeroObject_hoFunctor hz.exists_zero
  have h₀ := fun {Z : ClassicalPrestack k} (q : Z.toBasedCategory ⥤ᵇ W.toBasedCategory) =>
    isZero_obj_sheafPullback (deRhamMap q) (isZero_zero (qcohHo.obj (op (deRham W))))
  let f := (isZero_zero (qcohHo.obj (op (deRham W)))).to_ A
  have := isIso_map_of_holdsSmoothLocally f G hD fun v hv hn => by
    rw [(h₀ _).eq_of_src ((sheafPullback _).map f) ((h₀ _).iso (h v hv hn)).hom]
    infer_instance
  exact (h₀ G).of_iso (asIso ((sheafPullback (deRhamMap G)).map f)).symm

end SatakeTheory.Tori

end
