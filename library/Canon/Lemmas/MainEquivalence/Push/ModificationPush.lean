import Canon.MainEquivalence.PushOff

/-!
# Modifications and pushes

The bundles with a given push are modifications of it, so inverse images of them respect the pushes.

## Main results

* `MainEquivalence.PushMap.IsOffMap.exists_point`: points of the push off the zeros of the section.
* `MainEquivalence.PushMap.IsOffMap.comp_pairs`: inverse images, off the zeros of the section.
* `SatakeTheory.MainEquivalence.pairs_comp_pushMap`: inverse images of modifications.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)

open scoped MonObj in
/-- Points of a torsor with the same translate by a point of the group agree. -/
theorem AlgebraicGeometry.SchemeTorsor.point_eq_of_act_eq {B : Scheme.{u}} {G Y T : Over B}
    [GrpObj G] {P : SchemeTorsor G Y} {x y : T ⟶ P.tot} {g : T ⟶ G}
    (h : lift x g ≫ P.act = lift y g ≫ P.act) : x = y := by
  have h' := congrArg (lift · g⁻¹ ≫ P.act) h
  simpa only [SchemeTorsor.act, ← GrpObj.RightAction.act_mul, mul_inv_cancel,
    GrpObj.RightAction.act_one_point] using h'

/-- Maps to a torsor over another base that agree over the open agree. -/
theorem BeilinsonDrinfeldGrassmannian.HasGlueCharts.hom_ext_of_comp {k H : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] {Y Y₀ U D E : Over (Spec (CommRingCat.of k))} {jU : U ⟶ Y}
    {i : D ⟶ Y} (h : HasGlueCharts jU i) {q : Y ⟶ Y₀} (N : SchemeTorsor (hopfGroup k H) Y₀)
    (π : E ⟶ Y) [Flat π.left] {f g : E ⟶ N.tot} (hf : f ≫ N.proj = π ≫ q)
    (hg : g ≫ N.proj = π ≫ q) (e : ∀ {T : Over (Spec (CommRingCat.of k))} (s : T ⟶ E) (r : T ⟶ U),
      s ≫ π = r ≫ jU → s ≫ f = s ≫ g) : f = g := by
  have hQ := N.isPullback_pullbackFst q
  suffices h : hQ.lift f π hf = hQ.lift g π hg from
    (hQ.lift_fst _ _ hf).symm.trans ((congrArg (· ≫ N.pullbackFst q) h).trans (hQ.lift_fst _ _ hg))
  refine h.torsor_hom_ext (N.pullback q) π (hQ.lift_snd ..) (hQ.lift_snd ..) fun x r hr =>
    hQ.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, hQ.lift_fst, hQ.lift_fst, e x r hr]
  · rw [Category.assoc, Category.assoc, hQ.lift_snd, hQ.lift_snd]

namespace MainEquivalence

/-- The base of the map of pairs, composed with a map of the base. -/
theorem pairs_comp_proj {k : Type u} [CommRing k] {P M Y Y' Y₀ : Over (Spec (CommRingCat.of k))}
    [GrpObj P] [GrpObj M] {E : SchemeTorsor P Y'} {F : SchemeTorsor M Y} {f : Y' ⟶ Y}
    {e : E.tot ⟶ F.tot} (he : e ≫ F.proj = E.proj ≫ f) {L : SchemeTorsor (lineUnits k) Y}
    {L' : SchemeTorsor (lineUnits k) Y'} (l : MapOver f L' L) {q : Y ⟶ Y₀} {q' : Y' ⟶ Y₀}
    (h : f ≫ q = q') : pairs he l ≫ (F.prod L).proj ≫ q = (E.prod L').proj ≫ q' := by
  rw [← Category.assoc, pairs_proj, Category.assoc, h]

variable {k : Type u} [CommRing k] {P : Over (Spec (CommRingCat.of k))} [GrpObj P]
  {c : Contraction P} {Y Y₀ V : Over (Spec (CommRingCat.of k))} {L : SchemeTorsor (lineUnits k) Y}
  {s : SectionOfLine L} {E : SchemeTorsor P Y} {q : Y ⟶ Y₀} {F : SchemeTorsor P Y₀}
  {m : PushMap c s E q F} {v : V ⟶ Y} {a : MapOver v (F.pullback (v ≫ q)) E}
  (hm : m.IsOffMap v a)

include hm

/-- Points of the push over a part of the base where the section is invertible. -/
theorem PushMap.IsOffMap.exists_point
    {T : Over (Spec (CommRingCat.of k))} {x : T ⟶ (E.prod L).tot} {u : T ⟶ lineUnits k}
    (hu : x ≫ E.prodSnd L ≫ s.toFun = u ≫ lineUnitsInclusion k) {r : T ⟶ V}
    (hr : r ≫ v = x ≫ (E.prod L).proj) :
    ∃ p : T ⟶ (F.pullback (v ≫ q)).tot, p ≫ (F.pullback (v ≫ q)).proj = r ∧
      p ≫ F.pullbackFst (v ≫ q) = lift (x ≫ m.hom) (u ≫ c.cocharacter) ≫ F.act ∧
        p ≫ a.hom = x ≫ E.prodFst L := by
  have h : (lift (x ≫ m.hom) (u ≫ c.cocharacter) ≫ F.act) ≫ F.proj = r ≫ v ≫ q := by
    rw [Category.assoc, F.act_proj, lift_fst_assoc, Category.assoc, m.hom_proj, reassoc_of% hr]
  refine ⟨(F.isPullback_pullbackFst _).lift _ r h, IsPullback.lift_snd .., IsPullback.lift_fst ..,
    hm x u _ hu (IsPullback.lift_fst ..) ?_⟩
  rw [IsPullback.lift_snd_assoc, hr]

/-- Inverse images respect the pushes over parts of the bases where the sections are invertible. -/
theorem PushMap.IsOffMap.comp_pairs {Y' V' : Over (Spec (CommRingCat.of k))} {b : Y' ⟶ Y}
    {v' : V' ⟶ Y'} {g : V' ⟶ V} (hg : g ≫ v = v' ≫ b) {L' : SchemeTorsor (lineUnits k) Y'}
    {s' : SectionOfLine L'} {l : MapOver b L' L} (hl : l.hom ≫ s.toFun = s'.toFun)
    (hs : ∃ u, L.pullbackFst v ≫ s.toFun = u ≫ lineUnitsInclusion k) {E' : SchemeTorsor P Y'}
    {e : MapOver b E' E} {q' : Y' ⟶ Y₀} {m' : PushMap c s' E' q' F}
    {a' : MapOver v' (F.pullback (v' ≫ q')) E'} (hm' : m'.IsOffMap v' a')
    {o : MapOver g (F.pullback (v' ≫ q')) (F.pullback (v ≫ q))}
    (ho : o.hom ≫ F.pullbackFst _ = F.pullbackFst _) (he : a'.hom ≫ e.hom = o.hom ≫ a.hom)
    {T : Over (Spec (CommRingCat.of k))} {x : T ⟶ (E'.prod L').tot} {r : T ⟶ V'}
    (hr : x ≫ (E'.prod L').proj = r ≫ v') : x ≫ pairs e.isPullback.w l ≫ m.hom = x ≫ m'.hom := by
  obtain ⟨u₀, hu₀⟩ := hs
  let z := x ≫ pairs e.isPullback.w l
  have hr₁ : (r ≫ g) ≫ v = z ≫ (E.prod L).proj := by
    rw [Category.assoc, hg, ← reassoc_of% hr, Category.assoc, pairs_proj]
  have hy : (z ≫ E.prodSnd L) ≫ L.proj = (r ≫ g) ≫ v := by
    rw [hr₁, Category.assoc, ← (E.isPullback_prodFst L).w]
    rfl
  let y := (L.isPullback_pullbackFst v).lift _ _ hy
  have hu : z ≫ E.prodSnd L ≫ s.toFun = (y ≫ u₀) ≫ lineUnitsInclusion k := by
    rw [Category.assoc y, ← hu₀, IsPullback.lift_fst_assoc, Category.assoc z]
  have hu' : x ≫ E'.prodSnd L' ≫ s'.toFun = (y ≫ u₀) ≫ lineUnitsInclusion k := by
    rw [← hu, ← hl, Category.assoc, pairs_snd_assoc]
  obtain ⟨p, hp, hp₁, hp₂⟩ := hm.exists_point hu hr₁
  obtain ⟨p', hp', hp₁', hp₂'⟩ := hm'.exists_point hu' hr.symm
  have hpp : p' ≫ o.hom = p := by
    refine a.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, ← he, reassoc_of% hp₂', hp₂, Category.assoc, pairs_fst]
    · rw [Category.assoc, o.isPullback.w, reassoc_of% hp', hp]
  refine (Category.assoc _ _ _).symm.trans (SchemeTorsor.point_eq_of_act_eq (P := F)
    (g := (y ≫ u₀) ≫ c.cocharacter) ?_)
  rw [← hp₁, ← hp₁', ← hpp, Category.assoc, ho]

end MainEquivalence

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {P : BunPoint X (hopfGroup k H)} {I : Type u} [Fintype I] {A B : CommAlgCat.{u} k}
  {F : I → FramedPoint P} {c : Contraction (hopfGroup k H)}
  {M : Modification A (fun i => (F i).point) P.torsor}
  {L : SchemeTorsor (lineUnits k) (X ⊗ testScheme A)} {s : SectionOfLine L}

/-- **Inverse images of modifications respect the pushes.** -/
theorem pairs_comp_pushMap {M' : Modification B (fun i => (F i).point) P.torsor} {f : A →ₐ[k] B}
    (hf : f.comp M.map = M'.map) {e : MapOver (X ◁ algHomEquivSpec f) M'.source M.source}
    (he : M'.off.hom ≫ e.hom = (offMap _ P.torsor hf).hom ≫ M.off.hom)
    {L' : SchemeTorsor (lineUnits k) (X ⊗ testScheme B)} {s' : SectionOfLine L'}
    (l : MapOver (X ◁ algHomEquivSpec f) L' L) (hl : l.hom ≫ s.toFun = s'.toFun)
    (hs : ∃ u, L.pullbackFst (graphsComplementι (paramTuple (fun i => (F i).point) M.map)) ≫
      s.toFun = u ≫ lineUnitsInclusion k)
    {m : PushMap c s M.source (X ◁ algHomEquivSpec M.map) P.torsor}
    (hm : m.IsOffMap (graphsComplementι (paramTuple (fun i => (F i).point) M.map)) M.off)
    {m' : PushMap c s' M'.source (X ◁ algHomEquivSpec M'.map) P.torsor}
    (hm' : m'.IsOffMap (graphsComplementι (paramTuple (fun i => (F i).point) M'.map)) M'.off) :
    MainEquivalence.pairs e.isPullback.w l ≫ m.hom = m'.hom := by
  have hb : X ◁ algHomEquivSpec f ≫ X ◁ algHomEquivSpec M.map = X ◁ algHomEquivSpec M'.map := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← algHomEquivSpec_comp, hf]
  have := (M'.source.prod L').flat
  refine (hasGlueCharts_discι (paramTuple (fun i => (F i).point) M'.map)).hom_ext_of_comp P.torsor
    (M'.source.prod L').proj ?_ m'.hom_proj fun x r hr => hm.comp_pairs (complementMap_ι _ hf) hl hs
      hm' (offMap_hom_fst hf) he hr
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) m.hom_proj).trans
    (pairs_comp_proj e.isPullback.w l hb))

end SatakeTheory.MainEquivalence

end
