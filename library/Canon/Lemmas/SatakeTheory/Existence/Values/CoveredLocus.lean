import Canon.Lemmas.SatakeTheory.Existence.Signs.DoubleCover
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced

/-!
# Morphisms that cover a locus

A morphism of prestacks in groupoids covers a set of points when its points over reduced algebras
lie in the set and those of the set come from them smooth locally.  Double covers of the source
cover the same set.

## Main definitions and results

* `SatakeTheory.CoversLocus`: covers of a locus, with `SatakeTheory.CoversLocus.elementsProj_comp` for
  double covers.
* `SatakeTheory.restrictCentre`: automorphisms of all points on a part of the points.
* `SatakeTheory.nonempty_iso_of_obj`, `SatakeTheory.IsDoubleCover.nonempty_iso_of_obj`: rational points
  with one image.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace SatakeTheory

/-- The points over reduced algebras lie in `S`, and those in `S` come from them smooth locally. -/
structure CoversLocus {k : Type u} [CommRing k] {E P : ClassicalPrestack k}
    (Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory) (S : Set P.obj) : Prop where
  /-- The points lie in the locus. -/
  mem (b : E.obj) : IsReduced (E.p.obj b) → Φ.obj b ∈ S
  /-- The points of the locus come from them smooth locally. -/
  exists_smooth (a : P.obj) : a ∈ S → IsReduced (P.p.obj a) → ∀ p : PrimeSpectrum (P.p.obj a),
    ∃ (b : E.obj) (m : a ⟶ Φ.obj b), (P.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (P.p.map m).hom.toRingHom)

section

variable {k : Type u} [CommRing k] {P Q : ClassicalPrestack k}

section

variable {L : ObjectProperty P.obj} (hL : ∀ {a b : P.obj}, (a ⟶ b) → L a → L b)

/-- Automorphisms of all points on a part of the points. -/
def restrictCentre : P.baseCenter →* (restrictPoints P L hL).baseCenter where
  toFun β := ⟨{ app a := L.homMk (β.1.app a.obj)
                naturality _ _ f := L.hom_ext (β.1.naturality f.hom) }, fun a => β.2 a.obj⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem coversLocus_restrictPointsι : CoversLocus (restrictPointsι P L hL) {a | L a} where
  mem b _ := b.property
  exists_smooth a ha _ p := ⟨⟨a, ha⟩, 𝟙 a, by
    have h : P.p.map (𝟙 a) = 𝟙 _ := P.p.map_id a
    refine h.symm ▸ ⟨RingHom.Smooth.id _, p, rfl⟩⟩

end

/-- Smoothness and the primes reached do not change along equalities of algebras. -/
theorem smooth_eqToHom_comp {A A' B B' : CommAlgCat.{u} k} (h : A = A') (h' : B' = B) {n : A' ⟶ B'}
    (hn : n.hom.toRingHom.Smooth) {q : PrimeSpectrum A}
    (hq : PrimeSpectrum.comap (eqToHom h.symm).hom.toRingHom q ∈
      Set.range (PrimeSpectrum.comap n.hom.toRingHom)) :
    (eqToHom h ≫ n ≫ eqToHom h').hom.toRingHom.Smooth ∧
      q ∈ Set.range (PrimeSpectrum.comap (eqToHom h ≫ n ≫ eqToHom h').hom.toRingHom) := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ⟨hn, hq⟩

variable {β : Q.baseCenter} {F : Q.obj ⥤ Type u} (hF : IsDoubleCover β F)
  {w : Q.toBasedCategory ⥤ᵇ P.toBasedCategory}

include hF

/-- **Double covers of a cover of a locus cover it.** -/
theorem CoversLocus.elementsProj_comp {S : Set P.obj} (hw : CoversLocus w S) :
    CoversLocus ((elementsProj Q F).comp w) S where
  mem b hb := hw.mem b.1 hb
  exists_smooth a ha hred p := by
    obtain ⟨b, m, hm, q, hq⟩ := hw.exists_smooth a ha hred p
    have hb : IsReduced (P.p.obj (w.obj b)) := by
      algebraize [(P.p.map m).hom.toRingHom]
      exact isReduced_of_smooth (P.p.obj a) _
    obtain ⟨z, n, ⟨s⟩, hn, hr⟩ := hF.exists_smooth b
      (PrimeSpectrum.comap (eqToHom (w.w_obj b).symm).hom.toRingHom q) (w.w_obj b ▸ hb)
    obtain ⟨hn', r, hr'⟩ := smooth_eqToHom_comp (w.w_obj b) (w.w_obj z).symm hn hr
    have h : P.p.map (w.map n) = eqToHom (w.w_obj b) ≫ Q.p.map n ≫ eqToHom (w.w_obj z).symm :=
      CategoryTheory.Functor.congr_hom w.w n
    rw [← h] at hn' hr'
    have h' : P.p.map (m ≫ w.map n) = P.p.map m ≫ P.p.map (w.map n) := P.p.map_comp _ _
    refine ⟨⟨z, s⟩, m ≫ w.map n, h' ▸ hm.comp hn', r, ?_⟩
    rw [← hq, ← hr']
    exact congrArg (fun f : P.p.obj a ⟶ P.p.obj (w.obj z) =>
      PrimeSpectrum.comap f.hom.toRingHom r) h'

/-- **Points of a double cover over fields are isomorphic if their images are.** -/
theorem IsDoubleCover.nonempty_iso_of_obj {b b' : (elementsPrestack Q F).obj}
    (hb : IsField (Q.p.obj b'.1)) (h : Nonempty (b.1 ≅ b'.1)) : Nonempty (b ≅ b') := by
  obtain ⟨i⟩ := h
  let _ := hb.toField
  obtain ⟨e, he, h⟩ := hF.exists_idempotent b'.1 (F.map i.hom b.2) b'.2 inferInstance
  have hid : (Q.p.map (𝟙 b'.1)).hom e = e := by
    rw [Q.p.map_id]
    rfl
  have h := h (𝟙 b'.1)
  rw [hid, Functor.map_id_apply, Functor.map_id_apply, Category.id_comp] at h
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 he with he | he
  · let m : b ⟶ b' := CategoryOfElements.homMk _ _ (i.hom ≫ β.1.app b'.1)
      ((Functor.map_comp_apply ..).trans (h.2 he).symm)
    have h₁ : Q.p.map m.1 = Q.p.map i.hom :=
      (Q.p.map_comp _ _).trans ((congrArg (_ ≫ ·) (β.2 b'.1)).trans (Category.comp_id _))
    have : IsIso ((elementsPrestack Q F).p.map m) := by
      change IsIso (Q.p.map m.1)
      rw [h₁]
      infer_instance
    have := (elementsPrestack Q F).isStronglyCocartesian m
    have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (elementsPrestack Q F).p
      ((elementsPrestack Q F).p.map m) m
    exact ⟨asIso m⟩
  · exact ⟨CategoryOfElements.isoMk _ _ i (h.1 he).symm⟩

end

section

variable {k : Type u} [Field k] {E P : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {b b' : E.obj}
  (hb : Nonempty (E.p.obj b ≅ CommAlgCat.of k k)) (h : Nonempty (Φ.obj b ≅ Φ.obj b'))

include hb h

/-- A point with the image of a rational one is rational. -/
theorem isField_of_obj_iso : IsField (E.p.obj b') := by
  obtain ⟨⟨i⟩, ⟨j⟩⟩ := hb, h
  exact (CommAlgCat.algEquivOfIso (eqToIso (Φ.w_obj b').symm ≪≫ P.p.mapIso j.symm ≪≫
    eqToIso (Φ.w_obj b) ≪≫ i)).toMulEquiv.isField (Field.toIsField k)

/-- **Rational points with one image are isomorphic** for morphisms with the same maps into reduced
algebras. -/
theorem nonempty_iso_of_obj (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) →
    Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b))) : Nonempty (b ≅ b') := by
  let _ := (isField_of_obj_iso hb h).toField
  have : IsReduced (E.p.obj b) :=
    let _ := (isField_of_obj_iso hb ⟨Iso.refl (Φ.obj b)⟩).toField
    inferInstance
  obtain ⟨i⟩ := h
  obtain ⟨f, hf⟩ := (hff b b' inferInstance).2 i.hom
  obtain ⟨g, hg⟩ := (hff b' b inferInstance).2 i.inv
  exact ⟨f, g, (hff b b inferInstance).1 <| by
    rw [Functor.map_comp, hf, hg, i.hom_inv_id, CategoryTheory.Functor.map_id],
    (hff b' b' inferInstance).1 <| by
      rw [Functor.map_comp, hf, hg, i.inv_hom_id, CategoryTheory.Functor.map_id]⟩

end

end SatakeTheory

end
