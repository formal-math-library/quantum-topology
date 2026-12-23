import Canon.Lemmas.Supplements.Multifusion.PathFunctor

/-!
# Strict compatible equivalences through another one

Let `p : Y ⟶ Z` and `g : X ⟶ Z` be strict compatible equivalences of identified multifusion
2-categories.  If the strict functor of `g` factors through that of `p`, then `g` factors through
`p`, in a unique way for each factorisation of the strict functor.

## Main results

* `Supplements.IdentificationSpace.exists_lift_hom`, `Supplements.IdentificationSpace.hom_ext`
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory HigherFusion LinearTwoCat TensorCat

namespace Supplements.IdentificationSpace

open FurtherNotions.PathGray FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

section Central

variable {ι : Type} {D D' D₁ : LinearGrayCat.{w, u} k ι} {p : D' ⟶ D}
  (hp : ∀ i j (x y : D'.hom i j), ((LinearGrayCat.Functor.fn p i j).map x y).IsEquivalence)
  {V : D₁ ⟶ D'}

/-- An isomorphism from the values of a composite, as one from those of the first factor. -/
noncomputable def factorIso {C : Type*} [Category* C] {i : ι} {J₁ : C ⥤ D₁.EndUnit i}
    {J' : C ⥤ D'.EndUnit i} {J : C ⥤ D.EndUnit i}
    (α : J₁ ⋙ LinearGrayCat.Functor.endMap (V ≫ p) i ≅ J)
    (β : J' ⋙ LinearGrayCat.Functor.endMap p i ≅ J) : J₁ ⋙ LinearGrayCat.Functor.endMap V i ≅ J' :=
  have := isEquivalence_endMap p hp i
  CategoryTheory.Functor.fullyFaithfulCancelRight (LinearGrayCat.Functor.endMap p i)
    (CategoryTheory.Functor.associator _ _ _ ≪≫
      CategoryTheory.Functor.isoWhiskerLeft _ (LinearGrayCat.Functor.endMapCompIso V p i).symm ≪≫
        α ≪≫ β.symm)

@[reassoc]
theorem endMap_map_factorIso {C : Type*} [Category* C] {i : ι} {J₁ : C ⥤ D₁.EndUnit i}
    {J' : C ⥤ D'.EndUnit i} {J : C ⥤ D.EndUnit i}
    (α : J₁ ⋙ LinearGrayCat.Functor.endMap (V ≫ p) i ≅ J)
    (β : J' ⋙ LinearGrayCat.Functor.endMap p i ≅ J) (c : C) :
    (LinearGrayCat.Functor.endMap p i).map ((factorIso hp α β).hom.app c) ≫ β.hom.app c =
      (LinearGrayCat.Functor.endMapCompIso V p i).inv.app (J₁.obj c) ≫ α.hom.app c := by
  simp [factorIso]

/-- The composite of the isomorphism with the second factor is the given one. -/
theorem vcomp_factorIso {C : Type*} [Category* C] {i : ι} {J₁ : C ⥤ D₁.EndUnit i}
    {J' : C ⥤ D'.EndUnit i} {J : C ⥤ D.EndUnit i}
    (α : J₁ ⋙ LinearGrayCat.Functor.endMap (V ≫ p) i ≅ J)
    (β : J' ⋙ LinearGrayCat.Functor.endMap p i ≅ J) (c : C) :
    vcomp (mapCell (LinearGrayCat.Functor.fn p i i) (cell ((factorIso hp α β).hom.app c)))
      (cell (β.hom.app c)) = cell (α.hom.app c) := by
  refine (congrArg (vcomp · _) (FurtherNotions.PathGray.cell_endMap p _).symm).trans
    ((cell_comp_eq _ _).symm.trans ((congrArg cell (endMap_map_factorIso hp α β c)).trans ?_))
  simp [-cell_comp_eq, LinearGrayCat.Functor.endMapCompIso, eqToHom_app]

theorem isMonoidal_factorIso {C : Type*} [Category* C] [MonoidalCategory C] {i : ι}
    {J₁ : C ⥤ D₁.EndUnit i} [J₁.LaxMonoidal] {J' : C ⥤ D'.EndUnit i} [J'.LaxMonoidal]
    {J : C ⥤ D.EndUnit i} [J.LaxMonoidal] {α : J₁ ⋙ LinearGrayCat.Functor.endMap (V ≫ p) i ≅ J}
    (hα : NatTrans.IsMonoidal α.hom) {β : J' ⋙ LinearGrayCat.Functor.endMap p i ≅ J}
    (hβ : NatTrans.IsMonoidal β.hom) : NatTrans.IsMonoidal (factorIso hp α β).hom := by
  have := isEquivalence_endMap p hp i
  refine isMonoidal_of_whiskerRight (LinearGrayCat.Functor.endMap p i) ?_
  have h : CategoryTheory.Functor.whiskerRight (factorIso hp α β).hom
      (LinearGrayCat.Functor.endMap p i) = (CategoryTheory.Functor.associator _ _ _ ≪≫
      CategoryTheory.Functor.isoWhiskerLeft _ (LinearGrayCat.Functor.endMapCompIso V p i).symm ≪≫
        α ≪≫ β.symm).hom := by
    ext c
    simp [factorIso]
  rw [h]
  dsimp
  infer_instance

/-- Invertible 2-morphisms may be cancelled at the end of composites. -/
theorem eq_of_vcomp {B : Type*} [Bicategory B] {a b a' b' : B} {f g : a ⟶ b} {g' h : a' ⟶ b'}
    {θ η : f ⟶ g} (e : g' ≅ h) (hg : arr g = arr g')
    (he : vcomp (cell θ) (cell e.hom) = vcomp (cell η) (cell e.hom)) : θ = η := by
  cases hg
  rw [← cell_comp_eq, ← cell_comp_eq] at he
  exact (cancel_mono e.hom).1 (eq_of_cell he)

/-- Tensoring a composite on the right. -/
theorem rightCell_vcomp (D : LinearGrayCat.{w, u} k ι) {i j l : ι} (y : D.hom j l)
    {A E : Cell (D.hom i j)} (h : arr A.cod = arr E.dom) :
    rightCell D y (vcomp A E) = vcomp (rightCell D y A) (rightCell D y E) := by
  obtain ⟨a, b, p, q, α⟩ := A
  obtain ⟨a', b', q', r, β⟩ := E
  cases h
  rw [← cell_comp_eq, ← mapCell_right, ← cell_map, Functor.map_comp]
  simp

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {J : D.CentralFunctor E} {J' : D'.CentralFunctor E} {J₁ : D₁.CentralFunctor E}

/-- A compatibility of a composite, as one of its first factor. -/
noncomputable def factorCompat (c : LinearGrayCat.CentralFunctor.Compat (V ≫ p) J₁ J)
    (d : LinearGrayCat.CentralFunctor.Compat p J' J) :
    LinearGrayCat.CentralFunctor.Compat V J₁ J' where
  iso i := factorIso hp (c.iso i) (d.iso i)
  isMonoidal i := isMonoidal_factorIso hp (c.isMonoidal i) (d.isMonoidal i)
  halfBraiding e i j x := by
    have := hp i j (LinearGrayCat.Functor.obj V i j x) (LinearGrayCat.Functor.obj V i j x)
    refine ((LinearGrayCat.Functor.fn p i j).map _ _).map_injective (eq_of_vcomp
      ((D.actLeft (LinearGrayCat.Functor.obj p i j (LinearGrayCat.Functor.obj V i j x))).mapIso
        ((d.iso j).app e)) ?_ ?_)
    · simp
    · have h := congrArg cell (c.halfBraiding e x)
      have h' := congrArg cell (d.halfBraiding e (LinearGrayCat.Functor.obj V i j x))
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
      simp [eqToHom_map] at h h' ⊢
      have hi := vcomp_factorIso hp (c.iso i) (d.iso i) e
      have hj := vcomp_factorIso hp (c.iso j) (d.iso j) e
      have ha (i : ι) := FurtherNotions.PathGray.arr_endMap p ((J'.fn i).obj e)
      have hl := (congrArg (mapArr (LinearGrayCat.Functor.fn p i j)) (arr_actLeft D'
        (LinearGrayCat.Functor.obj V i j x) ((J'.fn j).obj e))).trans (mapArr_leftArr p _ _)
      rw [vcomp_assoc, vcomp_assoc, h', ← leftCell_vcomp]
      · refine (congrArg (vcomp _ <| leftCell D _ ·) hj).trans (h.trans ?_)
        rw [← vcomp_assoc, ← rightCell_vcomp]
        · exact congrArg (fun t => vcomp (rightCell D _ t) _) hi.symm
        · exact (ha i).symm
        · exact congrArg (rightArr D _) (ha i).symm
        · exact (arr_actRight D _ _).symm
      · exact (ha j).symm
      · exact ((congrArg (mapArr (LinearGrayCat.Functor.fn p i j)) (arr_actRight D'
          (LinearGrayCat.Functor.obj V i j x) ((J'.fn i).obj e))).trans
            (mapArr_rightArr p _ _)).symm
      · exact hl.trans (congrArg (leftArr D _) (ha j).symm)
      · refine (congrArg (mapArr (LinearGrayCat.Functor.fn p i j)) (((congrArg (mapArr
          (LinearGrayCat.Functor.fn V i j)) (arr_actLeft D₁ x ((J₁.fn j).obj e))).trans
            (mapArr_leftArr V _ _)).trans (congrArg (leftArr D' _)
              (FurtherNotions.PathGray.arr_endMap V _).symm))).trans (mapArr_leftArr p _ _)
      · exact congrArg (leftArr D _) (ha j).symm

end Central

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  {X Y Z : StrictIdentified.{w, u} (k := k) π}

/-- A compatible monoidal equivalence is an equivalence on the categories of 1-morphisms. -/
theorem isEquivalence_fn (p : Y ⟶ Z) (i j : Fin 1) :
    (LinearGrayCat.Functor.fn p.toHom.functor i j).IsEquivalence := by
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact p.isEquivalence

/-- The compatibility of a composite. -/
theorem cell_comp_compat (f : X ⟶ Y) (p : Y ⟶ Z) (i : Fin 1) (e : E) :
    cell (((f ≫ p).toHom.compat.iso i).hom.app e) =
      vcomp (mapCell (LinearGrayCat.Functor.fn p.toHom.functor i i)
        (cell ((f.toHom.compat.iso i).hom.app e))) (cell ((p.toHom.compat.iso i).hom.app e)) :=
  (congrArg cell (CentralCat.comp_app _ _ i e)).trans ((cell_eqToHom_comp _ _).trans
    ((cell_comp_eq _ _).trans (congrArg (vcomp · _) (FurtherNotions.PathGray.cell_endMap _ _))))

/-- The identification of the centres of a composite. -/
theorem cell_comp_centreIso (f : X ⟶ Y) (p : Y ⟶ Z) (z : F) :
    cell ((f ≫ p).centreIso.hom.app z) =
      vcomp (mapCell (LinearGrayCat.Functor.fn p.toHom.functor 0 0)
        (cell (f.centreIso.hom.app z))) (cell (p.centreIso.hom.app z)) :=
  (congrArg cell (StrictIdentified.compIso_app _ _ z)).trans ((cell_eqToHom_comp _ _).trans
    ((cell_comp_eq _ _).trans (congrArg (vcomp · _) (FurtherNotions.PathGray.cell_endMap _ _))))

/-- An equivalence whose strict functor factors through that of another one factors through it. -/
theorem exists_lift_hom (p : Y ⟶ Z) (g : X ⟶ Z)
    (V : X.toCentralCat.toGrayCat ⟶ Y.toCentralCat.toGrayCat)
    (h : g.toHom.functor = V ≫ p.toHom.functor) :
    ∃ g' : X ⟶ Y, g'.toHom.functor = V ∧ g' ≫ p = g := by
  obtain ⟨⟨Γ, c⟩, he, ci, hci, hc⟩ := g
  dsimp only at h
  subst h
  have hp := fun i j => (isEquivalence_fn p i j).1
  have he' : (LinearGrayCat.Functor.fn V 0 0).IsEquivalence :=
    isEquivalence_of_comp_right p.isEquivalence he
  have hsq (e : E) : (LinearGrayCat.Functor.endMap V 0).map (X.identification.square.hom.app e) ≫
      (factorIso hp ci p.centreIso).hom.app (π.obj e) =
        ((factorCompat hp c p.toHom.compat).iso 0).hom.app e ≫
          Y.identification.square.hom.app e := by
    have := isEquivalence_endMap p.toHom.functor hp 0
    refine (p.toHom.functor.endMap 0).map_injective
      ((cancel_mono (p.centreIso.app (π.obj e)).hom).1 ?_)
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
    have h₁ := endMap_map_factorIso hp ci p.centreIso (π.obj e)
    have h₂ := endMap_map_factorIso_assoc hp (c.iso 0) (p.toHom.compat.iso 0) e
      (Z.identification.square.hom.app e)
    refine (congrArg (_ ≫ ·) h₁).trans (Eq.trans ?_ ((congrArg (_ ≫ ·) (p.square e)).trans h₂).symm)
    rw [← hc e]
    exact (LinearGrayCat.Functor.endMapCompIso V p.toHom.functor 0).inv.naturality_assoc _ _
  refine ⟨(⟨⟨V, factorCompat hp c p.toHom.compat⟩, he', factorIso hp ci p.centreIso,
    isMonoidal_factorIso hp hci p.isMonoidal, hsq⟩ : StrictIdentified.Hom X Y), rfl,
      StrictIdentified.Hom.ext' (CentralCat.Hom.ext' rfl fun i e => heq_of_cell ?_)
        fun z => heq_of_cell ?_⟩
  · exact (cell_comp_compat _ _ i e).trans
      (vcomp_factorIso hp (c.iso i) (p.toHom.compat.iso i) e)
  · exact (cell_comp_centreIso _ _ z).trans (vcomp_factorIso hp ci p.centreIso z)

/-- Equivalences with the same strict functor are equal if their composites with another one are. -/
theorem hom_ext (p : Y ⟶ Z) {g g' : X ⟶ Y} (h : g.toHom.functor = g'.toHom.functor)
    (hp : g ≫ p = g' ≫ p) : g = g' := by
  obtain ⟨⟨V, c⟩, he, ci, hci, hc⟩ := g
  obtain ⟨⟨V', c'⟩, he', ci', hci', hc'⟩ := g'
  dsimp only at h
  subst h
  refine StrictIdentified.Hom.ext' (CentralCat.Hom.ext' rfl fun i e => heq_of_eq ?_)
    fun z => heq_of_eq ?_
  · have := isEquivalence_endMap p.toHom.functor (fun i j => (isEquivalence_fn p i j).1) i
    refine (p.toHom.functor.endMap i).map_injective
      (eq_of_vcomp ((p.toHom.compat.iso i).app e) rfl ?_)
    have h := congrArg (fun t => cell ((t.toHom.compat.iso i).hom.app e)) hp
    rw [FurtherNotions.PathGray.cell_endMap, FurtherNotions.PathGray.cell_endMap]
    exact (cell_comp_compat _ _ i e).symm.trans (h.trans (cell_comp_compat _ _ i e))
  · have := isEquivalence_endMap p.toHom.functor (fun i j => (isEquivalence_fn p i j).1) 0
    refine (p.toHom.functor.endMap 0).map_injective (eq_of_vcomp (p.centreIso.app z) rfl ?_)
    have h := congrArg (fun t => cell (t.centreIso.hom.app z)) hp
    rw [FurtherNotions.PathGray.cell_endMap, FurtherNotions.PathGray.cell_endMap]
    exact (cell_comp_centreIso _ _ z).symm.trans (h.trans (cell_comp_centreIso _ _ z))

end Supplements.IdentificationSpace
