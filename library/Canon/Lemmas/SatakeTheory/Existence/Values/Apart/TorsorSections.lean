import Canon.Lemmas.SatakeTheory.Factorisation.TorsorPieces

/-!
# Sections of torsors

The sections of a torsor are pulled back along maps of torsors.  Those of a torsor on a scheme cut
into open pieces are the families of sections on the pieces.

## Main definitions and results

* `SatakeTheory.TorsorSection`: the sections of a torsor.
* `SatakeTheory.pullSection`: inverse images of sections.
* `SatakeTheory.bijective_pullSection_of_pieces`: sections on a scheme cut into pieces.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor

namespace SatakeTheory

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' Y'' : Over B}

/-- The sections of a torsor. -/
@[reducible] def TorsorSection (P : SchemeTorsor G Y) : Type u :=
  {s : Y ⟶ P.tot // s ≫ P.proj = 𝟙 Y}

variable {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {R : SchemeTorsor G Y''} {f : Y' ⟶ Y}

/-- The inverse image of a section. -/
def pullSection (e : MapOver f Q P) (s : TorsorSection P) : TorsorSection Q :=
  ⟨e.isPullback.lift (f ≫ s.1) (𝟙 _) (by
    rw [Category.assoc, s.2, Category.comp_id, Category.id_comp]), e.isPullback.lift_snd _ _ _⟩

theorem pullSection_hom (e : MapOver f Q P) (s : TorsorSection P) :
    (pullSection e s).1 ≫ e.hom = f ≫ s.1 :=
  e.isPullback.lift_fst _ _ _

/-- The inverse image of a section is the section over it. -/
theorem pullSection_eq_iff {e : MapOver f Q P} {s : TorsorSection P} {t : TorsorSection Q} :
    pullSection e s = t ↔ t.1 ≫ e.hom = f ≫ s.1 :=
  ⟨fun h => h ▸ pullSection_hom e s, fun h => Subtype.ext (e.isPullback.hom_ext
    ((pullSection_hom e s).trans h.symm) ((pullSection e s).2.trans t.2.symm))⟩

/-- Inverse images of inverse images. -/
theorem pullSection_pullSection {g : Y'' ⟶ Y'} {f' : Y'' ⟶ Y} {e : MapOver f Q P}
    {e' : MapOver g R Q} {c : MapOver f' R P} (hf : g ≫ f = f') (h : e'.hom ≫ e.hom = c.hom)
    (s : TorsorSection P) : pullSection e' (pullSection e s) = pullSection c s := by
  refine Eq.symm (pullSection_eq_iff.2 ?_)
  rw [← h, ← Category.assoc, pullSection_hom, Category.assoc, pullSection_hom, ← Category.assoc, hf]

/-- Inverse images along isomorphisms. -/
theorem bijective_pullSection [IsIso f] (e : MapOver f Q P) :
    Function.Bijective (pullSection e) := by
  refine ⟨fun s s' h => Subtype.ext ((cancel_epi f).1 ?_), fun t => ?_⟩
  · rw [← pullSection_hom, ← pullSection_hom, h]
  · exact ⟨⟨inv f ≫ t.1 ≫ e.hom, by
      rw [Category.assoc, Category.assoc, e.isPullback.w, ← Category.assoc t.1, t.2,
        Category.id_comp, IsIso.inv_hom_id]⟩, pullSection_eq_iff.2 (by simp)⟩

variable {α : Type} {V : α → Over B} {j : ∀ a, V a ⟶ Y} {T : ∀ a, SchemeTorsor G (V a)}

/-- **Sections on a scheme cut into pieces** are families of sections on the pieces. -/
theorem bijective_pullSection_of_pieces (hj : Factorisation.IsPieces j)
    (q : ∀ a, MapOver (j a) (T a) P) :
    Function.Bijective fun (s : TorsorSection P) a => pullSection (q a) s := by
  refine ⟨fun s s' h => Subtype.ext (hj.hom_ext fun a => ?_), fun t => ?_⟩
  · rw [← pullSection_hom, ← pullSection_hom]
    exact congrArg (fun t : TorsorSection (T a) => t.1 ≫ (q a).hom) (congrFun h a)
  · obtain ⟨g, hg⟩ := hj.exists_desc fun a => (t a).1 ≫ (q a).hom
    refine ⟨⟨g, hj.hom_ext fun a => ?_⟩, funext fun a => pullSection_eq_iff.2 (hg a).symm⟩
    rw [← Category.assoc, hg, Category.assoc, (q a).isPullback.w, ← Category.assoc, (t a).2,
      Category.id_comp, Category.comp_id]

end SatakeTheory

end
