import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.IsoTransport
import Canon.Lemmas.MainEquivalence.NilpotentCone.FamilyMap

/-!
# Connections on torsors induced along a family of homomorphisms

A map of torsors along a family of homomorphisms carries an identification of inverse images to
another if it commutes with carrying points along them.  An identification along which the family
does not move is carried to exactly one of the induced torsor, and maps out of the induced torsor
commute with identifications if they do so on the given one.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.FamilyMap.Carries`

## Main results

* `AlgebraicGeometry.SchemeTorsor.FamilyMap.exists_carries`
* `AlgebraicGeometry.SchemeTorsor.FamilyMap.Carries.commutes`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor.FamilyMap

variable {B : Scheme.{u}} {G G' S : Over B} [GrpObj G] [GrpObj G'] {Y Y' N N' : Over B}
  {c : S ⊗ G ⟶ G'} {r : Y' ⟶ S} {q : Y' ⟶ Y} {E : SchemeTorsor G Y'} {T : SchemeTorsor G' Y'}
  {F : SchemeTorsor G' Y}

/-- A map along a family *carries* one identification of inverse images to another, over a map
`g`, if it commutes with carrying points along them. -/
def Carries (t : FamilyMap c r q E F) {r₂ r₁ : N' ⟶ Y'} {q₂ q₁ : N ⟶ Y} (g : N' ⟶ N)
    (w : g ≫ q₂ = r₂ ≫ q) (e' : E.pullback r₂ ≅ E.pullback r₁)
    (e : F.pullback q₂ ≅ F.pullback q₁) : Prop :=
  ∀ {V : Over B} (a : V ⟶ N') (p : V ⟶ E.tot) (hp : p ≫ E.proj = a ≫ r₂),
    pointAlong e' a p hp ≫ t.hom = pointAlong e (a ≫ g) (p ≫ t.hom)
      (by rw [Category.assoc, t.hom_proj, reassoc_of% hp, Category.assoc, w])

variable {r₂ r₁ : N' ⟶ Y'}

/-- **An identification along which the family does not move induces one of the induced torsor.** -/
theorem exists_carries (t : FamilyMap c r (𝟙 Y') E T) (hr : r₂ ≫ r = r₁ ≫ r)
    (e' : E.pullback r₂ ≅ E.pullback r₁) : ∃ e : T.pullback r₂ ≅ T.pullback r₁,
      t.Carries (𝟙 N') (by rw [Category.id_comp, Category.comp_id]) e' e := by
  let t₂ := t.lift (MapOver.ofPullback E r₂) (MapOver.ofPullback T r₂) (𝟙 N')
    (by rw [Category.id_comp, Category.comp_id])
  let t₁ := t.lift ((MapOver.ofIso e').compOver (MapOver.ofPullback E r₁) (Category.id_comp r₁))
    (MapOver.ofPullback T r₁) (𝟙 N') (by rw [Category.id_comp, Category.comp_id])
  obtain ⟨m, hm⟩ := t₂.exists_mapOver ⟨t₁.hom, t₁.hom_proj, by rw [hr]; exact t₁.lift_hom⟩
  refine ⟨m.toIso rfl, fun {V} a p hp => ?_⟩
  have hl : (T.isPullback_pullbackFst r₂).lift (p ≫ t.hom) (a ≫ 𝟙 N')
      (by rw [Category.assoc, t.hom_proj, reassoc_of% hp, Category.comp_id, Category.comp_id]) =
        (E.isPullback_pullbackFst r₂).lift p a hp ≫ t₂.hom := by
    apply (T.isPullback_pullbackFst r₂).hom_ext
    · rw [IsPullback.lift_fst, Category.assoc]
      exact ((congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans
        (IsPullback.lift_fst_assoc _ _ _ _ _)).symm
    · rw [IsPullback.lift_snd, Category.assoc, t₂.hom_proj, IsPullback.lift_snd_assoc]
  rw [pointAlong, pointAlong, hl, MapOver.toIso_hom_hom, Category.assoc, Category.assoc,
    Category.assoc, reassoc_of% hm]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (IsPullback.lift_fst _ _ _ _).symm)

/-- The point of an inverse image carried along an identification. -/
theorem lift_comp_hom {P : SchemeTorsor G Y} {q₂ q₁ : N ⟶ Y} (e : P.pullback q₂ ≅ P.pullback q₁)
    {V : Over B} (z : V ⟶ (P.pullback q₂).tot) :
    z ≫ e.hom.hom ≫ P.pullbackFst q₁ =
      pointAlong e (z ≫ (P.pullback q₂).proj) (z ≫ P.pullbackFst q₂)
        (by rw [Category.assoc, Category.assoc, P.pullbackFst_proj]) := by
  rw [pointAlong]
  congr 1
  apply (P.isPullback_pullbackFst q₂).hom_ext
  · rw [IsPullback.lift_fst]
  · rw [IsPullback.lift_snd]

/-- The induced identification is the identity on a section where the given one is. -/
theorem Carries.isIdOnSection {t : FamilyMap c r (𝟙 Y') E T} {e' : E.pullback r₂ ≅ E.pullback r₁}
    {e : T.pullback r₂ ≅ T.pullback r₁} {w} (h : t.Carries (𝟙 N') w e' e) {d : Y' ⟶ N'}
    {h₂ : d ≫ r₂ = 𝟙 Y'} {h₁ : d ≫ r₁ = 𝟙 Y'} (he : E.IsIdOnSection d r₂ r₁ h₂ h₁ e') :
    T.IsIdOnSection d r₂ r₁ h₂ h₁ e := by
  let m₂ : MapOver d T (T.pullback r₁) :=
    ((MapOver.ofPullback T r₂).lift (MapOver.idMap T rfl) d h₂).compOver (MapOver.ofIso e)
      (Category.comp_id d)
  let m₁ : MapOver d T (T.pullback r₁) :=
    (MapOver.ofPullback T r₁).lift (MapOver.idMap T rfl) d h₁
  refine congrArg MapOver.hom (t.hom_ext (m := m₂) (m' := m₁) ?_)
  apply (T.isPullback_pullbackFst r₁).hom_ext
  · have hp : 𝟙 E.tot ≫ E.proj = (E.proj ≫ d) ≫ r₂ := by
      rw [Category.id_comp, Category.assoc, h₂, Category.comp_id]
    have h₃ : (t.hom ≫ T.sectionLift d r₂ h₂) ≫ e.hom.hom ≫ T.pullbackFst r₁ = t.hom := by
      rw [lift_comp_hom]
      refine (pointAlong_congr e _ _ _ ?_ ?_).trans ((h (E.proj ≫ d) (𝟙 E.tot) hp).symm.trans
        ((congrArg (· ≫ t.hom) (pointAlong_section e' _ _ hp he rfl)).trans (Category.id_comp _)))
      · rw [Category.assoc, sectionLift_proj, reassoc_of% t.hom_proj, Category.comp_id]
      · rw [Category.assoc, sectionLift_fst, Category.comp_id, Category.id_comp]
    have h₄ : (t.hom ≫ T.sectionLift d r₁ h₁) ≫ T.pullbackFst r₁ = t.hom := by
      rw [Category.assoc, sectionLift_fst, Category.comp_id]
    exact (Category.assoc _ _ _).trans ((congrArg (t.hom ≫ ·) (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (h₃.trans h₄.symm)))
  · rw [Category.assoc, m₂.isPullback.w, Category.assoc, m₁.isPullback.w]

/-- **Maps out of the induced torsor commute with identifications** that the maps on the given
torsor carry. -/
theorem Carries.commutes {t : FamilyMap c r (𝟙 Y') E T} {e' : E.pullback r₂ ≅ E.pullback r₁}
    {e : T.pullback r₂ ≅ T.pullback r₁} {w} (ht : t.Carries (𝟙 N') w e' e)
    {h : FamilyMap c r q E F} {q₂ q₁ : N ⟶ Y} {g : N' ⟶ N} {w₂ : g ≫ q₂ = r₂ ≫ q}
    (w₁ : g ≫ q₁ = r₁ ≫ q) {f : F.pullback q₂ ≅ F.pullback q₁} (hh : h.Carries g w₂ e' f)
    {m : MapOver q T F} (hm : t.hom ≫ m.hom = h.hom) : m.Commutes g w₂ w₁ e f := by
  let t₂ := t.lift (MapOver.ofPullback E r₂) (MapOver.ofPullback T r₂) (𝟙 N')
    (by rw [Category.id_comp, Category.comp_id])
  let m₂ : MapOver g (T.pullback r₂) (F.pullback q₁) :=
    (MapOver.ofIso e).compOver (m.pulledBack r₁ q₁ g w₁) (Category.id_comp g)
  let m₁ : MapOver g (T.pullback r₂) (F.pullback q₁) :=
    (m.pulledBack r₂ q₂ g w₂).compOver (MapOver.ofIso f) (Category.comp_id g)
  refine congrArg MapOver.hom (t₂.hom_ext (m := m₂) (m' := m₁) ?_)
  have ht₂ : t₂.hom ≫ T.pullbackFst r₂ = E.pullbackFst r₂ ≫ t.hom := IsPullback.lift_fst _ _ _ _
  have hp : E.pullbackFst r₂ ≫ E.proj = (E.pullback r₂).proj ≫ r₂ := E.pullbackFst_proj r₂
  apply (F.isPullback_pullbackFst q₁).hom_ext
  · have h₂ : (t₂.hom ≫ e.hom.hom ≫ T.pullbackFst r₁) ≫ m.hom =
        pointAlong e' (E.pullback r₂).proj (E.pullbackFst r₂) hp ≫ h.hom := by
      rw [lift_comp_hom, ← hm, ← Category.assoc (pointAlong e' _ _ _), ht]
      refine congrArg (· ≫ m.hom) (pointAlong_congr _ _ _ _ ?_ ht₂)
      rw [t₂.hom_proj]
    have h₁ : (t₂.hom ≫ (m.pulledBack r₂ q₂ g w₂).hom) ≫ f.hom.hom ≫ F.pullbackFst q₁ =
        pointAlong e' (E.pullback r₂).proj (E.pullbackFst r₂) hp ≫ h.hom := by
      rw [lift_comp_hom, hh]
      refine pointAlong_congr _ _ _ _ ?_ ?_
      · rw [Category.assoc, MapOver.pulledBack_proj, reassoc_of% t₂.hom_proj]
      · rw [Category.assoc, MapOver.pulledBack_fst, reassoc_of% ht₂, hm]
    refine Eq.trans ?_ (h₂.trans (h₁.symm.trans ?_))
    · rw [Category.assoc, Category.assoc, Category.assoc, ← MapOver.pulledBack_fst m r₁ q₁ g w₁]
      exact congrArg (t₂.hom ≫ ·) (Category.assoc _ _ _)
    · rw [Category.assoc, Category.assoc]
      exact congrArg (t₂.hom ≫ ·) (Category.assoc _ _ _).symm
  · rw [Category.assoc, m₂.isPullback.w, Category.assoc, m₁.isPullback.w]

/-- Maps along a family carry inverse images of identifications. -/
theorem Carries.lift {t : FamilyMap c r q E F} {q₂ q₁ : N ⟶ Y} {g : N' ⟶ N}
    {w : g ≫ q₂ = r₂ ≫ q} {e' : E.pullback r₂ ≅ E.pullback r₁} {e : F.pullback q₂ ≅ F.pullback q₁}
    (h : t.Carries g w e' e) {Z Z' M M' : Over B} {f' : Z' ⟶ Y'} {f : Z ⟶ Y}
    {E' : SchemeTorsor G Z'} {F' : SchemeTorsor G' Z} (m' : MapOver f' E' E) (m : MapOver f F' F)
    {s₂ s₁ : M' ⟶ Z'} {p₂ p₁ : M ⟶ Z} {n' : M' ⟶ N'} {n : M ⟶ N} {v₂' : n' ≫ r₂ = s₂ ≫ f'}
    {v₁' : n' ≫ r₁ = s₁ ≫ f'} {v₂ : n ≫ q₂ = p₂ ≫ f} {v₁ : n ≫ q₁ = p₁ ≫ f}
    {ε' : E'.pullback s₂ ≅ E'.pullback s₁} {ε : F'.pullback p₂ ≅ F'.pullback p₁}
    (hm' : m'.Commutes n' v₂' v₁' ε' e') (hm : m.Commutes n v₂ v₁ ε e) (l : Z' ⟶ Z)
    (hl : l ≫ f = f' ≫ q) (l' : M' ⟶ M) (hl' : l' ≫ n = n' ≫ g) (u₂ : l' ≫ p₂ = s₂ ≫ l)
    (u₁ : l' ≫ p₁ = s₁ ≫ l) : (t.lift m' m l hl).Carries l' u₂ ε' ε := by
  intro V a p hp
  apply m.isPullback.hom_ext
  · rw [pointAlong_mapOver e m hm, Category.assoc]
    have h₁ : (t.lift m' m l hl).hom ≫ m.hom = m'.hom ≫ t.hom := IsPullback.lift_fst _ _ _ _
    rw [h₁, ← Category.assoc, pointAlong_mapOver e' m' hm', h]
    refine pointAlong_congr _ _ _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hl']
    · rw [Category.assoc, Category.assoc, h₁]
  · rw [pointAlong_proj, Category.assoc, (t.lift m' m l hl).hom_proj, ← Category.assoc,
      pointAlong_proj, Category.assoc, Category.assoc, u₁]

end AlgebraicGeometry.SchemeTorsor.FamilyMap

end
