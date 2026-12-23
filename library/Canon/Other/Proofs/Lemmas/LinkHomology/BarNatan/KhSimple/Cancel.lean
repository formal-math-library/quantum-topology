import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Straight

/-!
# Adjoining a strip that can be cancelled

When a strip stacked with another is, on both sides, the straight strip up to homotopy equivalence
of degree zero, attaching it can be undone up to a natural equivalence of degree zero (as in
Bar-Natan, Lemmas 8.8 and 8.9): the strip of one crossing, cancelled by the opposite crossing, is
the case used for tangles.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UndottedCob ArcCode

variable {R : Type*} [CommRing R] {m : ℕ} (T : CochainComplex (Mat_ (UndottedCob R m)) ℤ)
  {A B : CochainComplex (Mat_ (UndottedCob R (m + m))) ℤ}
  [Finite (Σ s, (T.X s).ι)] [Finite (Σ s, (A.X s).ι)] [Finite (Σ s, (B.X s).ι)]

/-- A homotopy equivalence of strips gives one of the attached complexes. -/
def attachMapEquiv {A A' : CochainComplex (Mat_ (UndottedCob R (m + m))) ℤ}
    [Finite (Σ s, (A.X s).ι)] [Finite (Σ s, (A'.X s).ι)] (ε : HomotopyEquiv A A') :
    HomotopyEquiv (attachComplex T A) (attachComplex T A') :=
  ⟨attachMap (𝟙 T) ε.hom, attachMap (𝟙 T) ε.inv,
    (Homotopy.ofEq (attachMap_comp _ _ _ _).symm).trans
      ((nonempty_homotopy_attachMap (Homotopy.ofEq (Category.comp_id _))
        ε.homotopyHomInvId).some.trans (Homotopy.ofEq attachMap_id)),
    (Homotopy.ofEq (attachMap_comp _ _ _ _).symm).trans
      ((nonempty_homotopy_attachMap (Homotopy.ofEq (Category.comp_id _))
        ε.homotopyInvHomId).some.trans (Homotopy.ofEq attachMap_id))⟩

variable (ε : HomotopyEquiv (straightComplex R m) (stackComplex A B))

/-- A strip cancelled by another can be detached again. -/
def cancelEquiv : HomotopyEquiv T (attachComplex (attachComplex T A) B) :=
  ((HomotopyEquiv.ofIso (straightIso T).symm).trans (attachMapEquiv T ε)).trans
    (HomotopyEquiv.ofIso (attachAssocIso T A B).symm)

variable {ε} in
/-- Detaching a cancelled strip has degree zero. -/
theorem isHomogeneousMap_cancelEquiv (hε : IsHomogeneousMap 0 ε.hom)
    (hε' : IsHomogeneousMap 0 ε.inv) :
    IsHomogeneousMap 0 (cancelEquiv T ε).hom ∧ IsHomogeneousMap 0 (cancelEquiv T ε).inv := by
  obtain ⟨hi, hi'⟩ := isHomogeneousMap_straightIso T
  obtain ⟨hk, hk'⟩ := isHomogeneousMap_attachAssocIso T A B
  have hj : IsHomogeneousMap 0 (attachMapEquiv T ε).hom := by
    simpa [attachMapEquiv] using (isHomogeneousMap_id T).attachMap hε
  have hj' : IsHomogeneousMap 0 (attachMapEquiv T ε).inv := by
    simpa [attachMapEquiv] using (isHomogeneousMap_id T).attachMap hε'
  exact ⟨by simpa [cancelEquiv, HomotopyEquiv.trans, HomotopyEquiv.ofIso]
      using (hi'.comp hj).comp hk',
    by simpa [cancelEquiv, HomotopyEquiv.trans, HomotopyEquiv.ofIso]
      using hk.comp (hj'.comp hi)⟩

variable {T} {T' : CochainComplex (Mat_ (UndottedCob R m)) ℤ} [Finite (Σ s, (T'.X s).ι)]

/-- Detaching a cancelled strip is natural. -/
theorem cancelEquiv_natural (f : T ⟶ T') :
    (cancelEquiv T ε).hom ≫ attachMap (attachMap f (𝟙 A)) (𝟙 B) =
      f ≫ (cancelEquiv T' ε).hom := by
  have hk : (attachAssocIso T A B).inv ≫ attachMap (attachMap f (𝟙 A)) (𝟙 B) =
      attachMap f (𝟙 _) ≫ (attachAssocIso T' A B).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, attachAssocIso_natural, stackMap_id]
  have hi : (straightIso T).inv ≫ attachMap f (𝟙 _) = f ≫ (straightIso T').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, straightIso_natural]
  have hj : attachMap (𝟙 T) ε.hom ≫ attachMap f (𝟙 (stackComplex A B)) =
      attachMap f (𝟙 (straightComplex R m)) ≫ attachMap (𝟙 T') ε.hom := by
    rw [← attachMap_comp, ← attachMap_comp, Category.comp_id, Category.id_comp, Category.id_comp,
      Category.comp_id]
  simp only [cancelEquiv, attachMapEquiv, HomotopyEquiv.trans, HomotopyEquiv.ofIso, Iso.symm_hom,
    Category.assoc]
  rw [hk, reassoc_of% hj, reassoc_of% hi]

include ε in
/-- Attaching a cancellable strip loses no homotopy class of maps. -/
theorem nonempty_homotopy_of_attachMap {f g : T ⟶ T'}
    (h : Nonempty (Homotopy (attachMap f (𝟙 A)) (attachMap g (𝟙 A)))) :
    Nonempty (Homotopy f g) := by
  obtain ⟨h⟩ := h
  obtain ⟨hh⟩ := nonempty_homotopy_attachMap h (Homotopy.refl (𝟙 B))
  let e := cancelEquiv T ε
  let e' := cancelEquiv T' ε
  have hto : ∀ f : T ⟶ T',
      Homotopy f (e.hom ≫ attachMap (attachMap f (𝟙 A)) (𝟙 B) ≫ e'.inv) := fun f =>
    (Homotopy.ofEq (Category.comp_id f).symm).trans ((e'.homotopyHomInvId.symm.compLeft f).trans
      (Homotopy.ofEq (by rw [← Category.assoc, ← cancelEquiv_natural ε f, Category.assoc])))
  exact ⟨(hto f).trans (((hh.compRight e'.inv).compLeft e.hom).trans (hto g).symm)⟩

variable {ε}

/-- Attaching a strip cancelled on both sides gains none: every homogeneous map of the attached
complexes is homotopic to an attached one of its degree. -/
theorem exists_homotopy_attachMap (hε : IsHomogeneousMap 0 ε.hom)
    (hε' : IsHomogeneousMap 0 ε.inv) (η : HomotopyEquiv (straightComplex R m) (stackComplex B A))
    {d : ℤ} {φ : attachComplex T A ⟶ attachComplex T' A} (hφ : IsHomogeneousMap d φ) :
    ∃ f : T ⟶ T', IsHomogeneousMap d f ∧ Nonempty (Homotopy (attachMap f (𝟙 A)) φ) := by
  let e := cancelEquiv T ε
  let e' := cancelEquiv T' ε
  refine ⟨e.hom ≫ attachMap φ (𝟙 B) ≫ e'.inv, ?_, nonempty_homotopy_of_attachMap η ⟨?_⟩⟩
  · simpa using (isHomogeneousMap_cancelEquiv T hε hε').1.comp
      ((hφ.attachMap (isHomogeneousMap_id B)).comp (isHomogeneousMap_cancelEquiv T' hε hε').2)
  -- after a further cancelling strip both sides are conjugate to the same map
  refine (Homotopy.ofEq (Category.id_comp _).symm).trans
    ((e.homotopyInvHomId.symm.compRight _).trans ((Homotopy.ofEq (Category.assoc _ _ _)).trans
      (((Homotopy.ofEq (cancelEquiv_natural ε _)).compLeft e.inv).trans ?_)))
  refine (Homotopy.ofEq (by simp only [Category.assoc]; rfl)).trans
    (((e.homotopyInvHomId.compRight (attachMap φ (𝟙 B) ≫ e'.inv ≫ e'.hom)).trans
      (Homotopy.ofEq (Category.id_comp _))).trans
        ((e'.homotopyInvHomId.compLeft _).trans (Homotopy.ofEq (Category.comp_id _))))

variable (T : CochainComplex (Mat_ (UndottedCob ℤ m)) ℤ)
  (A : CochainComplex (Mat_ (UndottedCob ℤ (m + m))) ℤ)
  [Finite (Σ s, (T.X s).ι)] [Finite (Σ s, (A.X s).ι)]

variable {T A} {B : CochainComplex (Mat_ (UndottedCob ℤ (m + m))) ℤ} [Finite (Σ s, (B.X s).ι)]

end Canon.BarNatan

end
