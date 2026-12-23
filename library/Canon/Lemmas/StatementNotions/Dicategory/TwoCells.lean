/-
Laws of vertical composition in a dicategory object.
-/
import Canon.StatementNotions.Dicategory.TwoCells

/-!
# Laws of vertical composition

Between cells with given ends, the coherence of vertical composition in a dicategory object reads
as the laws of a bicategory.

## Main results

* `StatementNotions.TwoCell.vassoc_pentagon`, `StatementNotions.TwoCell.vassoc_triangle`: coherence.
* `StatementNotions.TwoCell.vassoc_naturality`, `StatementNotions.TwoCell.topId_naturality`,
  `StatementNotions.TwoCell.bottomId_naturality`: naturality.
-/

universe u v

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.TwoCell

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {D E F G H : C.C₁.carrier}

attribute [local instance] category

/-- 3-morphisms that are equal as morphisms of 2-cells are equal. -/
theorem hom_ext {h k : C.TwoCell D E} {f g : h ⟶ k} (e : IsEqUpTo f.1 g.1) : f = g :=
  Subtype.ext (eq_of_isEqUpTo e)

/-- An isomorphism between 2-morphisms with given ends is the given one. -/
theorem isEqUpTo_isoMk {h k : C.TwoCell D E} {x y : C.C₂.carrier} (f : x ≅ y) (hx : h.1 = x)
    (hy : y = k.1) (hs : IsEqToHom (C.s₁.toFunctor.map f.hom))
    (ht : IsEqToHom (C.t₁.toFunctor.map f.hom)) : IsEqUpTo (isoMk f hx hy hs ht).hom.1 f.hom :=
  isEqUpTo_eqToIso_trans hx f hy

/-- The associator is that of the dicategory object. -/
theorem isEqUpTo_vassoc {h : C.TwoCell D E} {k : C.TwoCell E F} {l : C.TwoCell F G}
    {h' k' l' : C.C₂.carrier} {e : C.tgt₁ h' = C.src₁ k'} {e' : C.tgt₁ k' = C.src₁ l'}
    (hh : h.1 = h') (hk : k.1 = k') (hl : l.1 = l') :
    IsEqUpTo (vassoc h k l).hom.1 (C.vassoc h' k' l' e e').hom := by
  subst hh hk hl
  exact isEqUpTo_isoMk ..

/-- The inverse associator is that of the dicategory object. -/
theorem isEqUpTo_vassoc_inv {h : C.TwoCell D E} {k : C.TwoCell E F} {l : C.TwoCell F G}
    {h' k' l' : C.C₂.carrier} {e : C.tgt₁ h' = C.src₁ k'} {e' : C.tgt₁ k' = C.src₁ l'}
    (hh : h.1 = h') (hk : k.1 = k') (hl : l.1 = l') :
    IsEqUpTo (vassoc h k l).inv.1 (C.vassoc h' k' l' e e').symm.hom := by
  subst hh hk hl
  exact (isEqUpTo_eqToIso_trans ..).isoInv

/-- The unit above is that of the dicategory object. -/
theorem isEqUpTo_topId (h : C.TwoCell D E) : IsEqUpTo (topId h).hom.1 (C.topId h.1).hom :=
  isEqUpTo_isoMk ..

/-- The unit below is that of the dicategory object. -/
theorem isEqUpTo_bottomId (h : C.TwoCell D E) :
    IsEqUpTo (bottomId h).hom.1 (C.bottomId h.1).hom :=
  isEqUpTo_isoMk ..

/-- The vertical composite of 3-morphisms is that of the dicategory object. -/
theorem isEqUpTo_vcompMap {h h' : C.TwoCell D E} {k k' : C.TwoCell E F} {f : h ⟶ h'} {g : k ⟶ k'}
    {x y : C.V.carrier} {m : x ⟶ y} (hf : IsEqUpTo f.1 m.fst) (hg : IsEqUpTo g.1 m.snd) :
    IsEqUpTo (vcompMap f g).1 (C.vcomp.toFunctor.map m) :=
  (isEqUpTo_strictPullback (F := C.t₁.toFunctor) (G := C.s₁.toFunctor) hf hg).map
    C.vcomp.toFunctor

/-- A 3-morphism above a 2-morphism. -/
theorem isEqUpTo_vcompMap_id {h h' : C.TwoCell D E} {k : C.TwoCell E F} {f : h ⟶ h'}
    {x y : C.C₂.carrier} {f' : x ≅ y} [IsEqToHom (C.t₁.toFunctor.map f'.hom)] {k' : C.C₂.carrier}
    {e : C.tgt₁ x = C.src₁ k'} (hf : IsEqUpTo f.1 f'.hom) (hk : k.1 = k') :
    IsEqUpTo (vcompMap f (𝟙 k)).1 (C.mapVLeft f' k' e).hom :=
  isEqUpTo_vcompMap hf (isEqUpTo_id hk)

/-- A 3-morphism below a 2-morphism. -/
theorem isEqUpTo_id_vcompMap {h : C.TwoCell D E} {k k' : C.TwoCell E F} {g : k ⟶ k'}
    {x y : C.C₂.carrier} {g' : x ≅ y} [IsEqToHom (C.s₁.toFunctor.map g'.hom)] {h' : C.C₂.carrier}
    {e : C.tgt₁ h' = C.src₁ x} (hg : IsEqUpTo g.1 g'.hom) (hh : h.1 = h') :
    IsEqUpTo (vcompMap (𝟙 h) g).1 (C.mapVRight h' g' e).hom :=
  isEqUpTo_vcompMap (isEqUpTo_id hh) hg

/-- Vertical composition preserves identities. -/
theorem vcompMap_id (h : C.TwoCell D E) (k : C.TwoCell E F) :
    vcompMap (𝟙 h) (𝟙 k) = 𝟙 (vcomp h k) :=
  Subtype.ext (C.vcomp.toFunctor.map_id _)

/-- Vertical composition preserves composites. -/
theorem vcompMap_comp {h h' h'' : C.TwoCell D E} {k k' k'' : C.TwoCell E F} (f : h ⟶ h')
    (f' : h' ⟶ h'') (g : k ⟶ k') (g' : k' ⟶ k'') :
    vcompMap (f ≫ f') (g ≫ g') = vcompMap f g ≫ vcompMap f' g' :=
  Subtype.ext (C.vcomp.toFunctor.map_comp
    (X := ⟨h.1, k.1, h.2.2.trans k.2.1.symm⟩) (Y := ⟨h'.1, k'.1, h'.2.2.trans k'.2.1.symm⟩)
    (Z := ⟨h''.1, k''.1, h''.2.2.trans k''.2.1.symm⟩)
    { fst := f.1, snd := g.1, w := comp_eqToHom_of_isEqToHom f.2.2 g.2.1 _ _ }
    { fst := f'.1, snd := g'.1, w := comp_eqToHom_of_isEqToHom f'.2.2 g'.2.1 _ _ })

/-- The associator is natural. -/
theorem vassoc_naturality {h h' : C.TwoCell D E} {k k' : C.TwoCell E F} {l l' : C.TwoCell F G}
    (f : h ⟶ h') (g : k ⟶ k') (m : l ⟶ l') :
    vcompMap (vcompMap f g) m ≫ (vassoc h' k' l').hom =
      (vassoc h k l).hom ≫ vcompMap f (vcompMap g m) := by
  have := naturality_of_isTwoIso C.vassoc_isTwoIso
    (x := ⟨⟨h.1, k.1, h.2.2.trans k.2.1.symm⟩, l.1, k.2.2.trans l.2.1.symm⟩)
    (y := ⟨⟨h'.1, k'.1, h'.2.2.trans k'.2.1.symm⟩, l'.1, k'.2.2.trans l'.2.1.symm⟩)
    { fst := { fst := f.1, snd := g.1, w := comp_eqToHom_of_isEqToHom f.2.2 g.2.1 _ _ }
      snd := m.1
      w := comp_eqToHom_of_isEqToHom g.2.2 m.2.1 _ _ }
  refine hom_ext (.trans (isEqUpTo_comp (isEqUpTo_refl _) (isEqUpTo_isoMk ..))
    ((isEqUpTo_of_eq this).trans ?_))
  exact (isEqUpTo_comp (isEqUpTo_vassoc rfl rfl rfl)
    (isEqUpTo_refl (vcompMap f (vcompMap g m)).1)).symm

/-- The unit above is natural. -/
theorem topId_naturality {h h' : C.TwoCell D E} (f : h ⟶ h') :
    vcompMap (𝟙 _) f ≫ (topId h').hom = (topId h).hom ≫ f := by
  refine hom_ext ((isEqUpTo_comp (f' := C.topIdSrc.toFunctor.map f.1) ?_
    (isEqUpTo_topId h')).trans ((isEqUpTo_of_eq (naturality_of_isTwoIso C.topId_isTwoIso f.1)).trans
      (isEqUpTo_comp (isEqUpTo_topId h) (isEqUpTo_refl f.1)).symm))
  exact isEqUpTo_vcompMap ((f.2.1.map C.id₂.toFunctor).isEqUpTo'
    (congrArg C.id₂.toFunctor.obj h.2.1.symm)) (isEqUpTo_refl f.1)

/-- The unit below is natural. -/
theorem bottomId_naturality {h h' : C.TwoCell D E} (f : h ⟶ h') :
    vcompMap f (𝟙 _) ≫ (bottomId h').hom = (bottomId h).hom ≫ f := by
  refine hom_ext ((isEqUpTo_comp (f' := C.bottomIdSrc.toFunctor.map f.1) ?_
    (isEqUpTo_bottomId h')).trans ((isEqUpTo_of_eq
      (naturality_of_isTwoIso C.bottomId_isTwoIso f.1)).trans
        (isEqUpTo_comp (isEqUpTo_bottomId h) (isEqUpTo_refl f.1)).symm))
  exact isEqUpTo_vcompMap (isEqUpTo_refl f.1) ((f.2.2.map C.id₂.toFunctor).isEqUpTo'
    (congrArg C.id₂.toFunctor.obj h.2.2.symm))

/-- The pentagon of vertical composition. -/
theorem vassoc_pentagon (h : C.TwoCell D E) (k : C.TwoCell E F) (l : C.TwoCell F G)
    (m : C.TwoCell G H) :
    vcompMap (vassoc h k l).hom (𝟙 m) ≫ (vassoc h (vcomp k l) m).hom ≫
        vcompMap (𝟙 h) (vassoc k l m).hom =
      (vassoc (vcomp h k) l m).hom ≫ (vassoc h k (vcomp l m)).hom := by
  have := C.vertical.vassoc_pentagon h.1 k.1 l.1 m.1 (h.2.2.trans k.2.1.symm)
    (k.2.2.trans l.2.1.symm) (l.2.2.trans m.2.1.symm)
  exact hom_ext (.trans (isEqUpTo_glue (isEqUpTo_vcompMap_id (isEqUpTo_isoMk ..) rfl)
    (isEqUpTo_glue (isEqUpTo_isoMk ..) (isEqUpTo_id_vcompMap (isEqUpTo_isoMk ..) rfl)))
    ((isEqUpTo_of_agree this).trans
      (isEqUpTo_glue (isEqUpTo_isoMk ..) (isEqUpTo_isoMk ..)).symm))

/-- The triangle of vertical composition. -/
theorem vassoc_triangle (h : C.TwoCell D E) (k : C.TwoCell E F) :
    (vassoc h (idCell E) k).hom ≫ vcompMap (𝟙 h) (topId k).hom =
      vcompMap (bottomId h).hom (𝟙 k) := by
  have := C.vertical.vassoc_middle h.1 k.1 (h.2.2.trans k.2.1.symm)
  exact hom_ext (.trans (isEqUpTo_glue
    (isEqUpTo_vassoc rfl (congrArg C.id₂.toFunctor.obj k.2.1.symm) rfl)
    (isEqUpTo_id_vcompMap (isEqUpTo_topId _) rfl)) ((isEqUpTo_of_agree this).trans
      (isEqUpTo_vcompMap_id (isEqUpTo_bottomId _) rfl).symm))

end StatementNotions.TwoCell
