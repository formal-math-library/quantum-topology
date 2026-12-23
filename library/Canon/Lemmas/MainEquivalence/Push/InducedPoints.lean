import Canon.Lemmas.MainEquivalence.Push.InducedFrom
import Canon.Lemmas.MainEquivalence.Push.PartArrows

/-!
# Bundles and their pushes at points

Let `F` be the push of a bundle `Q` along a section of a line. Where the section is invertible the
isomorphism of `Q` with `F` takes a point `x` of `Q` to the image of `(x, l)`, moved by `λ (s (l))`.
So an isomorphism of induced bundles that comes from the push is the one induced from this map.

## Main results

* `MainEquivalence.PushMap.IsOffMap.comp_lift_hom`: the isomorphism with the push at points.
* `MainEquivalence.PushMap.IsInducedFrom.comp_hom`: isomorphisms that come from a push.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

section Induced

variable {B : Scheme.{u}} {P G : Over B} [GrpObj P] [GrpObj G] (j : P ⟶ G) [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {Y Y₀ V : Over B}
  {E : SchemeTorsor P Y} {v : V ⟶ Y} {q : V ⟶ Y₀} {F : SchemeTorsor P Y₀}

/-- The map of induced bundles at points of the bundle. -/
theorem comp_inducedRestriction_hom (m : MapOver q (E.pullback v) F) {T : Over B}
    {y : T ⟶ (E.pullback v).tot} {y' : T ⟶ ((inducedAlong j E).pullback v).tot}
    (h : y' ≫ (inducedAlong j E).pullbackFst v = y ≫ E.pullbackFst v ≫ toInducedAlong j E)
    (h' : y' ≫ ((inducedAlong j E).pullback v).proj = y ≫ (E.pullback v).proj) :
    y' ≫ (inducedRestriction j m).hom = y ≫ m.hom ≫ toInducedAlong j F := by
  let A := inducedMapOver j (.ofPullback E v)
  let l := A.lift (.ofPullback _ v) (𝟙 _) (Category.id_comp _)
  have hl : l.hom ≫ A.hom = (inducedAlong j E).pullbackFst v := MapOver.lift_hom_fst ..
  have hA : toInducedAlong j (E.pullback v) ≫ A.hom = E.pullbackFst v ≫ toInducedAlong j E :=
    toInducedAlong_inducedMapOver _
  have key : y' ≫ l.hom = y ≫ toInducedAlong j (E.pullback v) := by
    apply A.isPullback.hom_ext
    · rw [Category.assoc, hl, h, Category.assoc, hA]
    · rw [Category.assoc, l.isPullback.w, Category.comp_id, h', Category.assoc,
        toInducedAlong_proj]
  show y' ≫ l.hom ≫ (inducedMapOver j m).hom = _
  rw [reassoc_of% key, toInducedAlong_inducedMapOver]

end Induced

variable {k : Type u} [CommRing k]

section Points

variable {P : Over (Spec (CommRingCat.of k))} [GrpObj P] {c : Contraction P}
  {Y Y₀ V : Over (Spec (CommRingCat.of k))} {L : SchemeTorsor (lineUnits k) Y}
  {s : SectionOfLine L} {E : SchemeTorsor P Y} {q : Y ⟶ Y₀} {F : SchemeTorsor P Y₀}
  {m : PushMap c s E q F} {v : V ⟶ Y} {a : MapOver v (F.pullback (v ≫ q)) E}

/-- The isomorphism with the push at points of the bundle. -/
theorem PushMap.IsOffMap.comp_lift_hom (h : m.IsOffMap v a) {T : Over (Spec (CommRingCat.of k))}
    {x : T ⟶ (E.prod L).tot} {u : T ⟶ lineUnits k} {y : T ⟶ (E.pullback v).tot}
    (hx : x ≫ E.prodSnd L ≫ s.toFun = u ≫ lineUnitsInclusion k)
    (hy : y ≫ E.pullbackFst v = x ≫ E.prodFst L) :
    y ≫ (a.lift (.ofPullback E v) (𝟙 _) (Category.id_comp _)).hom ≫ F.pullbackFst (v ≫ q) =
      lift (x ≫ m.hom) (u ≫ c.cocharacter) ≫ F.act := by
  let b := a.lift (.ofPullback E v) (𝟙 _) (Category.id_comp _)
  have hb : b.hom ≫ a.hom = E.pullbackFst v := MapOver.lift_hom_fst ..
  have hy' : y ≫ (E.pullback v).proj ≫ v = x ≫ (E.prod L).proj := by
    rw [← E.pullbackFst_proj, reassoc_of% hy, SchemeTorsor.prod_proj]
  let z := (F.isPullback_pullbackFst (v ≫ q)).lift
      (lift (x ≫ m.hom) (u ≫ c.cocharacter) ≫ F.act) (y ≫ (E.pullback v).proj) (by
        rw [Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc, Category.assoc, m.hom_proj,
          Category.assoc, reassoc_of% hy'])
  have hz : z ≫ F.pullbackFst (v ≫ q) = _ := IsPullback.lift_fst _ _ _ _
  have hz' : z ≫ (F.pullback (v ≫ q)).proj = _ := IsPullback.lift_snd _ _ _ _
  have key : y ≫ b.hom = z := by
    apply a.isPullback.hom_ext
    · rw [Category.assoc, hb, hy]
      exact (h x u z hx hz (by rw [reassoc_of% hz', hy'])).symm
    · rw [Category.assoc, b.isPullback.w, Category.comp_id, hz']
  rw [reassoc_of% key, hz]

end Points

section Ext

variable {B : Scheme.{u}} {G G' Y Y' : Over B} [GrpObj G] [GrpObj G']

/-- Maps of torsors agree if they do so on a torsor that maps to their source. -/
theorem mapOver_ext_of_equivariant {E : SchemeTorsor G Y'} {T : SchemeTorsor G' Y'}
    {F : SchemeTorsor G' Y} {q : Y' ⟶ Y} {κ : E.tot ⊗ G ⟶ G'} {t : E.tot ⟶ T.tot}
    (ht_proj : t ≫ T.proj = E.proj) (ht : E.act ≫ t = lift (fst E.tot G ≫ t) κ ≫ T.act)
    {m m' : MapOver q T F} (h : t ≫ m.hom = t ≫ m'.hom) : m = m' := by
  refine (SchemeTorsor.existsUnique_mapOver_of_equivariant ht_proj ht (F := F) (q := q)
    (h := t ≫ m'.hom) ?_ ?_).unique h rfl
  · rw [Category.assoc, m'.isPullback.w, reassoc_of% ht_proj]
  · rw [reassoc_of% ht, m'.act_hom, comp_lift_assoc]
    simp

end Ext

section Compare

variable {P G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj G] [IsAffineHom G.hom]
  [Flat G.hom] [LocallyOfFinitePresentation G.hom] {j : P ⟶ G} [IsMonHom j] {c : Contraction P}
  {Y Y₀ U V : Over (Spec (CommRingCat.of k))} {L : SchemeTorsor (lineUnits k) Y}
  {s : SectionOfLine L} {Q : SchemeTorsor P Y} {q : Y ⟶ Y₀} {F : SchemeTorsor P Y₀}
  {E : SchemeTorsor G Y} {p : PushMap c s Q q F} {v : V ⟶ Y} {w : U ⟶ Y}
  {a : MapOver v (F.pullback (v ≫ q)) Q} {m : MapOver (𝟙 Y) (inducedAlong j Q) E}
  {θ : MapOver (w ≫ q) (E.pullback w) (inducedAlong j F)}

/-- A map that comes from a push is the map of the induced bundles. -/
theorem PushMap.IsInducedFrom.comp_hom (h : p.IsInducedFrom j m θ) (ha : p.IsOffMap v a)
    (hv : ∃ u, L.pullbackFst v ≫ s.toFun = u ≫ lineUnitsInclusion k) {f : V ⟶ U}
    (hf : f ≫ w = v) {e : MapOver f ((inducedAlong j Q).pullback v) (E.pullback w)}
    (he : e.hom ≫ E.pullbackFst w = (inducedAlong j Q).pullbackFst v ≫ m.hom) :
    e.hom ≫ θ.hom = (inducedRestriction j ((a.lift (.ofPullback Q v) (𝟙 _)
      (Category.id_comp _)).compOver (.ofPullback F (v ≫ q)) (Category.id_comp _))).hom := by
  obtain ⟨u₀, hu₀⟩ := hv
  let EV := Q.pullback v
  let LV := L.pullback v
  let y : (EV.prod LV).tot ⟶ (Q.prod L).tot :=
    pairs (Q.isPullback_pullbackFst v).w (.ofPullback L v)
  have hy₁ : y ≫ Q.prodFst L = EV.prodFst LV ≫ Q.pullbackFst v := pairs_fst _ _
  have hy₂ : y ≫ Q.prodSnd L = EV.prodSnd LV ≫ L.pullbackFst v := pairs_snd _ _
  have hu : y ≫ Q.prodSnd L ≫ s.toFun = (EV.prodSnd LV ≫ u₀) ≫ lineUnitsInclusion k := by
    rw [reassoc_of% hy₂, hu₀, Category.assoc]
  let T := (inducedAlong j Q).pullback v
  let i : EV.tot ⟶ T.tot := ((inducedAlong j Q).isPullback_pullbackFst v).lift
    (Q.pullbackFst v ≫ toInducedAlong j Q) EV.proj (by
      rw [Category.assoc, toInducedAlong_proj, Q.pullbackFst_proj])
  have hi₁ : i ≫ (inducedAlong j Q).pullbackFst v = Q.pullbackFst v ≫ toInducedAlong j Q :=
    IsPullback.lift_fst _ _ _ _
  have hi₂ : i ≫ T.proj = EV.proj := IsPullback.lift_snd _ _ _ _
  have hi : EV.act ≫ i = lift (fst _ _ ≫ i) (snd _ _ ≫ j) ≫ T.act := by
    apply ((inducedAlong j Q).isPullback_pullbackFst v).hom_ext
    · rw [Category.assoc, hi₁, reassoc_of% Q.act_pullbackFst v, act_toInducedAlong,
        Category.assoc, (inducedAlong j Q).act_pullbackFst, comp_lift_assoc, comp_lift_assoc,
        lift_fst_assoc, lift_snd_assoc, lift_fst_assoc, lift_snd, Category.assoc, Category.assoc,
        hi₁]
    · show (_ ≫ i) ≫ T.proj = (_ ≫ T.act) ≫ T.proj
      rw [Category.assoc, hi₂, EV.act_proj, Category.assoc, T.act_proj, lift_fst_assoc,
        Category.assoc, hi₂]
  have hq : f ≫ w ≫ q = v ≫ q := by rw [← hf, Category.assoc]
  let b := (a.lift (.ofPullback Q v) (𝟙 _) (Category.id_comp _)).compOver
    (.ofPullback F (v ≫ q)) (Category.id_comp _)
  refine congrArg MapOver.hom (mapOver_ext_of_equivariant (E := EV.prod LV) (T := T)
    (κ := snd _ _ ≫ fst _ _ ≫ j) (t := EV.prodFst LV ≫ i) (m := e.compOver θ hq)
      (m' := inducedRestriction j b) ?_ ?_ ?_)
  · rw [Category.assoc, hi₂, SchemeTorsor.prod_proj]
  · rw [SchemeTorsor.act_prodFst_assoc, hi, comp_lift_assoc]
    simp
  · have h₁ : (EV.prodFst LV ≫ i ≫ e.hom) ≫ θ.hom = _ := h y _ _ hu (by
      rw [Category.assoc, Category.assoc, he, reassoc_of% hi₁, reassoc_of% hy₁])
    have h₂ : EV.prodFst LV ≫ b.hom = _ := ha.comp_lift_hom hu hy₁.symm
    have h₃ := comp_inducedRestriction_hom j b (y := EV.prodFst LV) (y' := EV.prodFst LV ≫ i)
      (by rw [Category.assoc, hi₁]) (by
        show (_ ≫ i) ≫ T.proj = _ ≫ EV.proj
        rw [Category.assoc, hi₂])
    show (EV.prodFst LV ≫ i) ≫ e.hom ≫ θ.hom = _
    rw [h₃, ← Category.assoc (EV.prodFst LV) b.hom, h₂, ← h₁]
    simp only [Category.assoc]

end Compare

end MainEquivalence

end
