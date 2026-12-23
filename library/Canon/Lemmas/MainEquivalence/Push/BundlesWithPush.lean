import Canon.Lemmas.MainEquivalence.Push.ModificationPush
import Canon.Lemmas.MainEquivalence.Push.OffZeros
import Canon.Lemmas.MainEquivalence.Push.PushedMaps
import Canon.Lemmas.MainEquivalence.Push.SectionOrders

/-!
# Bundles with a given push are modifications

Let a section have its zeros at points of a curve whose graphs do not meet. A bundle with a given
push is a modification of it at these points, and base changes of such bundles are inverse images of
modifications.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_isOffMap_push`: the modification.
* `SatakeTheory.MainEquivalence.isPush_of_hom`, `SatakeTheory.MainEquivalence.exists_hom_of_isPush`:
  base changes are inverse images.
* `SatakeTheory.MainEquivalence.hom_eq_of_map_eq`: base changes are determined by maps of algebras.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)

/-- Isomorphisms at one corner of a square are cancelled. -/
theorem CategoryTheory.inv_comp_comp_eq {C : Type*} [Category* C] {X Y Z W : C} {f : X ⟶ Y}
    [IsIso f] {g : X ⟶ Z} {h : Z ⟶ W} {l : Y ⟶ W} (e : g ≫ h = f ≫ l) : (inv f ≫ g) ≫ h = l := by
  rw [Category.assoc, e, IsIso.inv_hom_id_assoc]

namespace MainEquivalence

variable {k : Type u} [CommRing k]

/-- Sections that are invertible over a part of the base are so over its inverse images. -/
theorem exists_units_of_mapOver {Y Y' W W' : Over (Spec (CommRingCat.of k))}
    {L : SchemeTorsor (lineUnits k) Y} {L' : SchemeTorsor (lineUnits k) Y'} {s : SectionOfLine L}
    {s' : SectionOfLine L'} {v : W ⟶ Y}
    (hv : ∃ u, L.pullbackFst v ≫ s.toFun = u ≫ lineUnitsInclusion k) {f : Y' ⟶ Y}
    (m : MapOver f L' L) (hm : m.hom ≫ s.toFun = s'.toFun) {v' : W' ⟶ Y'} {g : W' ⟶ W}
    (h : g ≫ v = v' ≫ f) : ∃ u, L'.pullbackFst v' ≫ s'.toFun = u ≫ lineUnitsInclusion k := by
  obtain ⟨u, hu⟩ := hv
  exact ⟨(m.restrict g h).hom ≫ u, by
    rw [← hm, ← MapOver.restrict_hom_fst_assoc m g h, hu, Category.assoc]⟩

/-- The section of a type is the inverse image of that over the push. -/
theorem TypePush.exists_sectionMap {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
    [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {π : P ⟶ M} [IsMonHom π]
    {c : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c V V₀} [IsIso t.base]
    {E₀ : BundlesOfType X π V₀} {A : CommAlgCat.{u} k} {φ : E₀.right.algebra →ₐ[k] A}
    {g : V.algebra ⟶ A} (hg : E₀.hom.map ≫ CommAlgCat.ofHom φ = t.base ≫ g) :
    ∃ l : MapOver (X ◁ algHomEquivSpec φ) (t.line.pullback (X ◁ (algSpec (.of k)).map g.op))
        (t.line.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E₀.hom.map).op)),
      l.hom ≫ (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E₀.hom.map).op)).toFun =
        (t.sec.pullback (X ◁ (algSpec (.of k)).map g.op)).toFun := by
  obtain rfl := inv_comp_comp_eq hg
  refine ⟨(MapOver.ofPullback t.line _).lift (.ofPullback t.line _) _
    (whiskerLeft_algSpec_comp X _ (CommAlgCat.ofHom φ)), ?_⟩
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t.sec.toFun) (MapOver.lift_hom_fst ..))

end MainEquivalence

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Maps of lines keep the orders of sections. -/
theorem FramedPoint.HasOrder.of_mapOver [IsAlgClosed k] {P : BunPoint X (hopfGroup k H)}
    {F : FramedPoint P} {A : CommAlgCat.{u} k} {φ : P.algebra →ₐ[k] A}
    {L L' : SchemeTorsor (lineUnits k) (X ⊗ testScheme A)} {s : SectionOfLine L}
    {s' : SectionOfLine L'} {n : ℕ} (h : F.HasOrder φ s n) (m : MapOver (𝟙 _) L L')
    (hm : m.hom ≫ s'.toFun = s.toFun) : F.HasOrder φ s' n := by
  obtain ⟨l, hl, e⟩ := h
  refine ⟨l ≫ m.hom, ?_, ?_⟩
  · rw [Category.assoc, m.isPullback.w, Category.comp_id, hl]
  · rw [Category.assoc, hm, e]

/-- **Maps of torsors are determined off graphs.** -/
theorem mapOver_hom_eq_of_off [IsAlgClosed k] {I : Type u} [Fintype I] {A : CommAlgCat.{u} k}
    {y : I → (testScheme A ⟶ X)} {Y : Over (Spec (CommRingCat.of k))}
    {f f' : X ⊗ testScheme A ⟶ Y} (hf : f = f')
    {Q : SchemeTorsor (hopfGroup k H) (graphsComplement y)}
    {P : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)} {P' : SchemeTorsor (hopfGroup k H) Y}
    (e : MapOver (graphsComplementι y) Q P) {m : MapOver f P P'} {m' : MapOver f' P P'}
    (h : e.hom ≫ m.hom = e.hom ≫ m'.hom) : m.hom = m'.hom := by
  subst hf
  exact congrArg MapOver.hom (mapOver_eq_of_hasGlueCharts (hasGlueCharts_discι y) e h)

variable {M : Over (Spec (CommRingCat.of k))} [GrpObj M] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {π : hopfGroup k H ⟶ M} [IsMonHom π]
  {c : Contraction (hopfGroup k H)} {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} [IsIso t.base] {E₀ : BundlesOfType X π V₀}

/-- Orders of the section over the push are orders of the section of a type. -/
theorem FramedPoint.HasOrder.push [IsAlgClosed k] {F : FramedPoint E₀.right} {n : ℕ}
    (h : F.HasOrder (AlgHom.id k _)
      (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E₀.hom.map).op)) n)
    {A : CommAlgCat.{u} k} {φ : E₀.right.algebra →ₐ[k] A} {g : V.algebra ⟶ A}
    (hg : E₀.hom.map ≫ CommAlgCat.ofHom φ = t.base ≫ g) :
    F.HasOrder φ (t.sec.pullback (X ◁ (algSpec (.of k)).map g.op)) n := by
  obtain ⟨l, hl⟩ := TypePush.exists_sectionMap hg
  refine (h.pullback φ).of_mapOver ((l.lift (MapOver.ofPullback _ _) (𝟙 _)
    (Category.id_comp _))) ?_
  rw [← hl, MapOver.lift_hom_fst_assoc]
  rfl

variable {I : Type u} [Fintype I] {F : I → FramedPoint E₀.right} {n : I → ℕ}
  (hz : (t.sec.pullback (X ◁ (algSpec (.of k)).map (inv t.base ≫ E₀.hom.map).op)).HasZeros
    fun i : Σ i, Fin (n i) => (F i.1).point)

include hz

/-- The section of a type is invertible off the graphs. -/
theorem exists_units_push {A : CommAlgCat.{u} k} {φ : E₀.right.algebra →ₐ[k] A} {g : V.algebra ⟶ A}
    (hg : E₀.hom.map ≫ CommAlgCat.ofHom φ = t.base ≫ g) :
    ∃ u, (t.line.pullback (X ◁ (algSpec (.of k)).map g.op)).pullbackFst
      (graphsComplementι (paramTuple (fun i => (F i).point) φ)) ≫
        (t.sec.pullback (X ◁ (algSpec (.of k)).map g.op)).toFun = u ≫ lineUnitsInclusion k := by
  obtain ⟨l, hl⟩ := TypePush.exists_sectionMap hg
  exact exists_units_of_mapOver hz.exists_units l hl (g := graphsComplementMap (algHomEquivSpec φ)
    _ _ (fun _ => rfl) ≫ graphsComplementRelabel Sigma.fst fun i => (F i).point)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (graphsComplementRelabel_ι _ _)).trans
        (graphsComplementMap_ι ..)))

/-- **A bundle is its push off the graphs.** -/
theorem existsUnique_isOffMap_push {E : BundlesOfType X π V} (p : t.Push c E E₀) :
    ∃! a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) p.base.hom))
      (E₀.right.torsor.pullback (offToBase _ p.base.hom)) E.right.torsor, p.map.IsOffMap _ a :=
  p.map.existsUnique_isOffMap (exists_units_push hz p.map_comp_base)

variable {E E' : BundlesOfType X π V} {p : t.Push c E E₀} {p' : t.Push c E' E₀}
  {a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) p.base.hom))
    (E₀.right.torsor.pullback (offToBase _ p.base.hom)) E.right.torsor} (ha : p.map.IsOffMap _ a)
  {a' : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) p'.base.hom))
    (E₀.right.torsor.pullback (offToBase _ p'.base.hom)) E'.right.torsor}
  (ha' : p'.map.IsOffMap _ a')

include ha ha'

/-- Base changes of bundles with a push, off the graphs. -/
theorem off_comp_hom {m : E ⟶ E'} (h : p.baseChange m = p')
    {g : E.right.algebra →ₐ[k] E'.right.algebra} (e : m.right.map.hom = g)
    (hg : g.comp p.base.hom = p'.base.hom) : a'.hom ≫ m.right.torsor.hom =
      (offMap (fun i => (F i).point) E₀.right.torsor hg).hom ≫ a.hom := by
  subst e
  exact ha.hom_comp_eq (@ha') (existsUnique_isOffMap_push hz p') (e := m.right.torsor)
    (l := t.lineMap m) (t.lineMap_hom_toFun m) (congrArg (fun p => p.map.hom) h)
    (complementMap_ι _ hg) (o := offMap (fun i => (F i).point) E₀.right.torsor hg)
    (offMap_hom_fst (x := fun i => (F i).point) (P := E₀.right.torsor) hg)

/-- **Base changes are inverse images of modifications.** -/
theorem isPush_of_hom {m : E ⟶ E'} (h : p.baseChange m = p') :
    Modification.IsPush m.right.map.hom
      (⟨p.base.hom, E.right.torsor, a⟩ : Modification _ (fun i => (F i).point) E₀.right.torsor)
      ⟨p'.base.hom, E'.right.torsor, a'⟩ := by
  have hb : m.right.map.hom.comp p.base.hom = p'.base.hom := congrArg (fun p => p.base.hom) h
  exact ⟨hb, m.right.torsor, off_comp_hom hz ha ha' h rfl hb⟩

variable [IsAlgClosed k]

/-- **Base changes of bundles with a push** are determined by the maps of algebras. -/
theorem hom_eq_of_map_eq {m m' : E ⟶ E'} (h : p.baseChange m = p') (h' : p.baseChange m' = p')
    (e : m.right.map.hom = m'.right.map.hom) : m = m' := by
  have hb : m.right.map.hom.comp p.base.hom = p'.base.hom := congrArg (fun p => p.base.hom) h
  have h₁ := off_comp_hom hz ha ha' h rfl hb
  have h₂ := off_comp_hom hz ha ha' h' e.symm hb
  have e' : m.right.map = m'.right.map := CommAlgCat.hom_ext e
  have w : X ◁ (algSpec (.of k)).map m.right.map.op =
      X ◁ (algSpec (.of k)).map m'.right.map.op := by rw [e']
  exact StructuredArrow.hom_ext _ _ (BunPoint.Hom.ext e'
    (mapOver_hom_eq_of_off w a' (h₁.trans h₂.symm)))

variable (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π)

include hc hc'

/-- **Inverse images of modifications are base changes.** -/
theorem exists_hom_of_isPush {f : E.right.algebra →ₐ[k] E'.right.algebra}
    (h : Modification.IsPush f (⟨p.base.hom, E.right.torsor, a⟩ :
      Modification _ (fun i => (F i).point) E₀.right.torsor) ⟨p'.base.hom, E'.right.torsor, a'⟩) :
    ∃ m : E ⟶ E', m.right.map.hom = f ∧ p.baseChange m = p' := by
  obtain ⟨hg, m₁, hm₁⟩ := h
  have hf : E.hom.map ≫ CommAlgCat.ofHom f = E'.hom.map := by
    refine (congrArg (· ≫ CommAlgCat.ofHom f) (inv_comp_comp_eq p.map_comp_base)).symm.trans
      ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (congrArg CommAlgCat.ofHom hg)).trans
      (inv_comp_comp_eq p'.map_comp_base)
  obtain ⟨n, hn, e⟩ := TypePush.exists_hom_of_pairs hc' hc (p := p) (p' := p') (m := m₁) hf
    (congrArg CommAlgCat.ofHom hg) fun l hl => pairs_comp_pushMap (F := F)
      (M := ⟨p.base.hom, E.right.torsor, a⟩) (M' := ⟨p'.base.hom, E'.right.torsor, a'⟩) hg hm₁ l hl
        (exists_units_push hz p.map_comp_base) (@ha) (@ha')
  exact ⟨n, congrArg (fun n => n.map.hom) hn, e⟩

end SatakeTheory.MainEquivalence
