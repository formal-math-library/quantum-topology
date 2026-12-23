import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilySpace

/-!
# The spaces of composite algebras as spaces of families

At an index `(k, [b])` the space of composite algebras of a diagram is the space of families of
sections over the maps into `k` times `Δ[b]` which are, at every vertex of `Δ[b]`, algebras whose
restrictions along all maps into `k` are composite.

## Main results

* `Canon.isMoritaFamily_iff_isFamily`
* `Canon.moritaLevelIso`
* `Canon.moritaUple_map_moritaLevelIso`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- An algebra over the maps into `k` whose restrictions along all maps into `k` are composite. -/
def NerveSection.IsStablyComposite {k : MultiSimplex n}
    (s : NerveSection (nerveMap (Over.forget k).op) F) : Prop :=
  s.PreservesCocartesian (MultiSimplex.inert n) ∧ ∀ ⦃k' : MultiSimplex n⦄ (h : k' ⟶ k),
    IsCompositeAlgebra (s.pullback (nerveMap (Over.map h).op))

/-- The chains of maps into `k` times a simplex, over `(Δ^op)^n`. -/
abbrev levelProjection (k : MultiSimplex n) (b : SimplexCategory) :
    nerve (Over k)ᵒᵖ ⊗ SSet.stdSimplex.obj b ⟶ nerve (MultiSimplex n)ᵒᵖ :=
  fst _ _ ≫ nerveMap (Over.forget k).op

/-- At every vertex of the simplex an algebra with composite restrictions. -/
def IsStablyCompositeLevel {k : MultiSimplex n} {b : SimplexCategory}
    (s : NerveSection (levelProjection k b) F) : Prop :=
  ∀ i : (SSet.stdSimplex.{0}.obj b) _⦋0⦌, NerveSection.IsStablyComposite (s.atParam i)

variable (v : MultiSimplex (n + 1)) (q : SimplexCategory)

/-- Regrouping the parameters of a family. -/
noncomputable def toMoritaDomain :
    (nerve (Over ((MultiSimplex.firstIndices n).obj v))ᵒᵖ ⊗
      SSet.stdSimplex.obj (v (Fin.last n))) ⊗ SSet.stdSimplex.obj q ⟶ moritaDomain v q :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _))

/-- Regrouping the parameters of a family back. -/
noncomputable def ofMoritaDomain : moritaDomain v q ⟶
    (nerve (Over ((MultiSimplex.firstIndices n).obj v))ᵒᵖ ⊗
      SSet.stdSimplex.obj (v (Fin.last n))) ⊗ SSet.stdSimplex.obj q :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)

variable {v q}

/-- A multi-simplex over `k` with last index `[0]` placed at a vertex of the last index. -/
theorem exists_firstIndices_map {k' : MultiSimplex n}
    (h : k' ⟶ (MultiSimplex.firstIndices n).obj v) (i : Fin ((v (Fin.last n)).len + 1)) :
    ∃ (v' : MultiSimplex (n + 1)) (g : v' ⟶ v) (e : (MultiSimplex.firstIndices n).obj v' = k'),
      (MultiSimplex.firstIndices n).map g = eqToHom e ≫ h ∧
        (g (Fin.last n)).toOrderHom 0 = i := by
  have e : (MultiSimplex.firstIndices n).obj ((MultiSimplex.snocZero n).obj k') = k' :=
    funext fun j ↦ MultiSimplex.snocZero_obj_castSucc k' j
  let g : ∀ j, (MultiSimplex.snocZero n).obj k' j ⟶ v j :=
    Fin.lastCases (eqToHom (MultiSimplex.snocZero_obj_last k') ≫ SimplexCategory.const _ _ i)
      (fun j ↦ eqToHom (MultiSimplex.snocZero_obj_castSucc k' j) ≫ h j)
  have h₁ : g (Fin.last n) = eqToHom (MultiSimplex.snocZero_obj_last k') ≫
      SimplexCategory.const _ _ i := Fin.lastCases_last
  have h₂ : ∀ j, g j.castSucc = eqToHom (MultiSimplex.snocZero_obj_castSucc k' j) ≫ h j :=
    fun j ↦ Fin.lastCases_castSucc j
  refine ⟨(MultiSimplex.snocZero n).obj k', g, e, funext fun j ↦
    (h₂ j).trans (congrArg (· ≫ h j) (Functor.eqToHom_proj e j).symm), ?_⟩
  exact congrArg (fun f ↦ (SimplexCategory.Hom.toOrderHom f) 0) h₁

/-- A family is one of the space of composite algebras exactly when, regrouped, it is a family of
stably composite levels. -/
theorem isMoritaFamily_iff_isFamily
    (s : NerveSection (moritaProjection v q) F) :
    IsMoritaFamily ((Functor.const (Discrete PUnit.{1})).obj F) (j := ⟨⟨⟩⟩) s ↔
      NerveSection.IsFamily (p := levelProjection ((MultiSimplex.firstIndices n).obj v)
        (v (Fin.last n))) IsStablyCompositeLevel (s.pullback (toMoritaDomain v q)) := by
  have hat : ∀ (i : Fin ((v (Fin.last n)).len + 1)) (r : Fin (q.len + 1)),
      s.atVertex i r = NerveSection.atParam (p := nerveMap (Over.forget _).op)
        (NerveSection.atParam (p := levelProjection ((MultiSimplex.firstIndices n).obj v)
          (v (Fin.last n))) (s.pullback (toMoritaDomain v q)) (SSet.stdSimplex.obj₀Equiv.symm r))
        (SSet.stdSimplex.obj₀Equiv.symm i) :=
    fun _ _ ↦ rfl
  have htr : ∀ {v' : MultiSimplex (n + 1)} (g : v' ⟶ v) (i' : Fin ((v' (Fin.last n)).len + 1))
      (r : Fin (q.len + 1)),
      (s.transport (((Functor.const (Discrete PUnit.{1})).obj F).map (𝟙 ⟨⟨⟩⟩)) g (𝟙 q)).atVertex
          i' r = (s.atVertex ((g (Fin.last n)).toOrderHom i') r).pullback
        (nerveMap (Over.map ((MultiSimplex.firstIndices n).map g)).op) := fun g i' r ↦
    NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq (NerveSection.app_heq s
      (Prod.ext rfl (Prod.ext (SSet.stdSimplex.objEquiv.injective rfl)
        (SSet.stdSimplex.objEquiv.injective rfl)))))
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun r i ↦ ?_, fun e ⟨a, ha⟩ ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective r
      obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
      rw [← hat]
      refine ⟨h₁ i r, fun k' h ↦ ?_⟩
      obtain ⟨v', g, e, hg, hi⟩ := exists_firstIndices_map h i
      have := h₃ (𝟙 _) g 0 r
      rw [htr, hg, hi] at this
      subst e
      have hh : eqToHom rfl ≫ h = h := Category.id_comp h
      rwa [hh] at this
    · exact h₂ _ ⟨a.1, congrArg Prod.fst ha⟩ ⟨a.2, congrArg Prod.snd ha⟩
  · rintro ⟨hP, hV⟩
    refine ⟨fun i r ↦ ?_, fun e ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, fun j f v' g i' r ↦ ?_⟩
    · rw [hat]
      exact (hP _ _).1
    · exact hV ((ofMoritaDomain v q).app _ e) ⟨(a, b), Prod.ext ha hb⟩
    · obtain ⟨⟨⟨⟩⟩⟩ := j
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      rw [htr, hat]
      exact (hP _ _).2 _

/-- The space of composite algebras at an index as a space of families. -/
noncomputable def moritaLevelIso (C : EnMonoidalQuasicategory.{u} n) (v : MultiSimplex (n + 1)) :
    C.moritaUple.obj (op v) ≅ NerveSection.familySpace
      (levelProjection ((MultiSimplex.firstIndices n).obj v) (v (Fin.last n))) C.diagram
      IsStablyCompositeLevel :=
  NatIso.ofComponents
    (fun q ↦
      { hom := ↾fun s ↦ ⟨s.1.pullback (toMoritaDomain v q.unop),
          (isMoritaFamily_iff_isFamily s.1).1 s.2⟩
        inv := ↾fun t ↦ ⟨t.1.pullback (ofMoritaDomain v q.unop),
          (isMoritaFamily_iff_isFamily _).2 t.2⟩
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
        inv_hom_id := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl })
    fun {q q'} a ↦ by
      refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
      refine Subtype.ext (NerveSection.ext (funext fun m ↦ funext fun x ↦
        eq_of_heq (NerveSection.app_heq s.1 (Prod.ext ?_ (Prod.ext ?_ ?_)))))
      · show (x.1.1 ⋙ (Over.map (𝟙 _)).op) = x.1.1
        rw [Over.mapId_eq]
        rfl
      · exact SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv x.1.2))
      · rfl

/-- The map of the maps into `k` times a simplex given by maps of both. -/
abbrev levelBaseMap {k k' : MultiSimplex n} {b b' : SimplexCategory} (h : k' ⟶ k) (η : b' ⟶ b) :
    nerve (Over k')ᵒᵖ ⊗ SSet.stdSimplex.obj b' ⟶ nerve (Over k)ᵒᵖ ⊗ SSet.stdSimplex.obj b :=
  nerveMap (Over.map h).op ⊗ₘ SSet.stdSimplex.map η

/-- Restriction along a map into `k` keeps stably composite algebras. -/
theorem NerveSection.IsStablyComposite.pullback {k k' : MultiSimplex n}
    {s : NerveSection (nerveMap (Over.forget k).op) F} (hs : IsStablyComposite s) (h : k' ⟶ k) :
    IsStablyComposite (s.pullback (nerveMap (Over.map h).op)) := by
  refine ⟨fun e _ he ↦ hs.1 (e ⋙ (Over.map h).op) (isStronglyCocartesian_forget_op _ _) he,
    fun k'' h' ↦ ?_⟩
  have e : s.pullback (nerveMap (Over.map (h' ≫ h)).op) =
      (s.pullback (nerveMap (Over.map h).op)).pullback (nerveMap (Over.map h').op) := by
    refine NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq (NerveSection.app_heq s ?_))
    show x ⋙ (Over.map (h' ≫ h)).op = (x ⋙ (Over.map h').op) ⋙ (Over.map h).op
    rw [Over.mapComp_eq]
    rfl
  exact e ▸ hs.2 (h' ≫ h)

/-- Restriction along maps of indices keeps stably composite levels. -/
theorem IsStablyCompositeLevel.pullback {k k' : MultiSimplex n} {b b' : SimplexCategory}
    (h : k' ⟶ k) (η : b' ⟶ b) {s : NerveSection (levelProjection k b) F}
    (hs : IsStablyCompositeLevel s) :
    IsStablyCompositeLevel (k := k') (b := b') (s.pullback (levelBaseMap h η)) := fun i ↦ by
  have e : (s.atParam ((SSet.stdSimplex.map η).app _ i)).pullback (nerveMap (Over.map h).op) =
      NerveSection.atParam (p := nerveMap (Over.forget _).op)
        (s.pullback (levelBaseMap h η)) i := by
    refine NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq (NerveSection.app_heq s
      (Prod.ext rfl ?_)))
    exact (NatTrans.naturality_apply (SSet.stdSimplex.map η)
      (SimplexCategory.const m.unop ⦋0⦌ 0).op i).symm
  exact e ▸ (hs _).pullback _

variable (F) in
/-- Restriction of families of levels along maps of indices. -/
noncomputable def levelRestrict {k k' : MultiSimplex n} {b b' : SimplexCategory} (h : k' ⟶ k)
    (η : b' ⟶ b) :
    NerveSection.familySpace (levelProjection k b) F IsStablyCompositeLevel ⟶
      NerveSection.familySpace (levelProjection k' b') F IsStablyCompositeLevel :=
  NerveSection.familyMap (F := F) (p := levelProjection k b) (levelBaseMap h η)
    (P := IsStablyCompositeLevel) (P' := IsStablyCompositeLevel (k := k') (b := b'))
    fun _ hs ↦ IsStablyCompositeLevel.pullback h η hs

/-- The maps of the space of composite algebras are restrictions of families of levels. -/
theorem moritaUple_map_moritaLevelIso (C : EnMonoidalQuasicategory.{u} n)
    {v v' : MultiSimplex (n + 1)} (g : v' ⟶ v) :
    C.moritaUple.map g.op ≫ (moritaLevelIso C v').hom =
      (moritaLevelIso C v).hom ≫
        levelRestrict C.diagram ((MultiSimplex.firstIndices n).map g) (g (Fin.last n)) := by
  refine SSet.hom_ext fun q ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext ?_
  refine NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq (NerveSection.app_heq s.1
    (Prod.ext rfl (Prod.ext rfl ?_))))
  exact SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv x.2))

/-- The spaces of levels at equal indices. -/
noncomputable def levelCast {k k' : MultiSimplex n} {b b' : SimplexCategory} (e : k = k')
    (e' : b = b') : NerveSection.familySpace (levelProjection k b) F IsStablyCompositeLevel ≅
      NerveSection.familySpace (levelProjection k' b') F IsStablyCompositeLevel :=
  eqToIso (by subst e e'; rfl)

/-- Restriction of levels commutes with moving them to equal indices. -/
theorem levelRestrict_cast {k k' k₀ k₀' : MultiSimplex n} {b b' b₀ b₀' : SimplexCategory}
    (e₁ : k = k₀) (e₁' : k' = k₀') (e₂ : b = b₀) (e₂' : b' = b₀') (h : k' ⟶ k) (η : b' ⟶ b)
    (h₀ : k₀' ⟶ k₀) (η₀ : b₀' ⟶ b₀) (hh : h = eqToHom e₁' ≫ h₀ ≫ eqToHom e₁.symm)
    (hη : η = eqToHom e₂' ≫ η₀ ≫ eqToHom e₂.symm) :
    levelRestrict F h η ≫ (levelCast e₁' e₂').hom =
      (levelCast e₁ e₂).hom ≫ levelRestrict F h₀ η₀ := by
  subst e₁ e₁' e₂ e₂'
  obtain rfl : h = h₀ := hh.trans ((Category.id_comp _).trans (Category.comp_id _))
  obtain rfl : η = η₀ := hη.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Canon
