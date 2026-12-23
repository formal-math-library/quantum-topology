import Canon.Lemmas.MainEquivalence.Push.Bundles
import Canon.Lemmas.MainEquivalence.Push.LineSections
import Canon.MainEquivalence.FramedPoint

/-!
# Bundles and their pushes off the zeros of a section

The push of a bundle `E` along a section `s` of a line is isomorphic to `E` where `s` is invertible:
a point `x` of `E` goes to the image of `(x, l)`, moved by `λ (s (l))`, for each frame `l` of the
line. So the bundles with a given push are modifications of it at the zeros of `s`.

## Main definitions

* `MainEquivalence.PushMap.IsOffMap`: the inverse of this isomorphism.
* `MainEquivalence.TypePush.pushes`: the pushes to a given bundle. The category of elements is that
  of the bundles with this push.
* `LanglandsStatement.Modification.induced`: the modification of the induced bundles.
* `SatakeTheory.MainEquivalence.FramedPoint.induced`: framed points of an induced bundle.
* `SatakeTheory.MainEquivalence.FramedPoint.HasOrder`: the order of a section at a framed point.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement SatakeTheory.OpenWindow
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

section Off

variable {k : Type u} [CommRing k] {P : Over (Spec (CommRingCat.of k))} [GrpObj P]
  {c : Contraction P} {Y Y₀ V : Over (Spec (CommRingCat.of k))} {L : SchemeTorsor (lineUnits k) Y}
  {s : SectionOfLine L} {E : SchemeTorsor P Y} {q : Y ⟶ Y₀} {F : SchemeTorsor P Y₀}

/-- The map `a` from the push `F` to the bundle `E`, over a part `V` of the base where the section
is invertible: it takes the image of `(x, l)`, moved by `λ (s (l))`, to `x`. -/
def PushMap.IsOffMap (m : PushMap c s E q F) (v : V ⟶ Y) (a : MapOver v (F.pullback (v ≫ q)) E) :
    Prop :=
  ∀ {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ (E.prod L).tot) (u : T ⟶ lineUnits k)
    (r : T ⟶ (F.pullback (v ≫ q)).tot), x ≫ E.prodSnd L ≫ s.toFun = u ≫ lineUnitsInclusion k →
      r ≫ F.pullbackFst (v ≫ q) = lift (x ≫ m.hom) (u ≫ c.cocharacter) ≫ F.act →
        r ≫ (F.pullback (v ≫ q)).proj ≫ v = x ≫ (E.prod L).proj → r ≫ a.hom = x ≫ E.prodFst L

end Off

section BaseChange

variable {k : Type u} [CommRing k] {P : Over (Spec (CommRingCat.of k))} [GrpObj P]
  {c : Contraction P} {Y Y' Y₀ W : Over (Spec (CommRingCat.of k))} {E : SchemeTorsor P Y}
  {E' : SchemeTorsor P Y'} {L : SchemeTorsor (lineUnits k) W} {f : Y ⟶ W} {f' : Y' ⟶ W}
  {g : Y' ⟶ Y} {s : SectionOfLine (L.pullback f)} {s' : SectionOfLine (L.pullback f')}
  {q : Y ⟶ Y₀} {F₀ : SchemeTorsor P Y₀}

/-- The push of a base change at points of the torsor and frames of a line from below. -/
theorem comp_pushBaseChange_hom (h : PushMap c s E q F₀) (m : MapOver g E' E)
    (l : MapOver g (L.pullback f') (L.pullback f)) (hs : l.hom ≫ s.toFun = s'.toFun) {q' : Y' ⟶ Y₀}
    (hq : g ≫ q = q') (hl : l.hom ≫ L.pullbackFst f = L.pullbackFst f')
    {T : Over (Spec (CommRingCat.of k))} {x : T ⟶ (E'.prod (L.pullback f')).tot}
    {y : T ⟶ (E.prod (L.pullback f)).tot} (h₁ : x ≫ E'.prodFst _ ≫ m.hom = y ≫ E.prodFst _)
    (h₂ : x ≫ E'.prodSnd _ ≫ L.pullbackFst f' = y ≫ E.prodSnd _ ≫ L.pullbackFst f) :
    x ≫ (pushBaseChange h m l hs hq).hom = y ≫ h.hom := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h.hom) ?_)
  apply (E.isPullback_prodFst _).hom_ext
  · rw [Category.assoc, pairs_fst, h₁]
  · rw [Category.assoc, pairs_snd]
    apply (L.isPullback_pullbackFst _).hom_ext
    · rw [Category.assoc, Category.assoc, hl, h₂, Category.assoc]
    · have h₃ := congrArg (· ≫ E.proj) h₁
      simp only [Category.assoc, m.isPullback.w, l.isPullback.w] at h₃ ⊢
      rw [← (E.isPullback_prodFst (L.pullback f)).w, ← h₃,
        reassoc_of% (E'.isPullback_prodFst (L.pullback f')).w]

end BaseChange

namespace TypePush

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c' V V₀}

theorem Push.ext {E : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀} {p p' : t.Push c E E₀}
    (h : p.base = p'.base) (h' : p.map.hom = p'.map.hom) : p = p' := by
  obtain ⟨b, _, ⟨m, _, _⟩, _⟩ := p
  obtain ⟨b', _, ⟨m', _, _⟩, _⟩ := p'
  obtain rfl : b = b' := h
  obtain rfl : m = m' := h'
  rfl

/-- Base changes of bundles of type `V` lie over those of their types. -/
theorem whiskerLeft_comp {E E' : BundlesOfType X π V} (m : E ⟶ E') :
    X ◁ (algSpec (.of k)).map m.right.map.op ≫ X ◁ (algSpec (.of k)).map E.hom.map.op =
      X ◁ (algSpec (.of k)).map E'.hom.map.op := by
  rw [← show E.hom.map ≫ m.right.map = E'.hom.map from
    congrArg (fun n ↦ n.map) (StructuredArrow.w m)]
  exact whiskerLeft_algSpec_comp X _ _

variable (t) in
/-- The base change of the line. -/
def lineMap {E E' : BundlesOfType X π V} (m : E ⟶ E') :
    MapOver (X ◁ (algSpec (.of k)).map m.right.map.op)
      (t.line.pullback (X ◁ (algSpec (.of k)).map E'.hom.map.op))
      (t.line.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)) :=
  (MapOver.ofPullback t.line _).lift (.ofPullback t.line _) _ (whiskerLeft_comp m)

theorem lineMap_hom_fst {E E' : BundlesOfType X π V} (m : E ⟶ E') :
    (t.lineMap m).hom ≫ t.line.pullbackFst _ = t.line.pullbackFst _ :=
  MapOver.lift_hom_fst ..

/-- The push of a base change. -/
def Push.baseChange {E E' : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀} (p : t.Push c E E₀)
    (m : E ⟶ E') : t.Push c E' E₀ where
  base := p.base ≫ m.right.map
  map_comp_base := ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.right.map)
    p.map_comp_base)).trans ((Category.assoc _ _ _).trans (congrArg (t.base ≫ ·)
      (congrArg (fun n ↦ n.map) (StructuredArrow.w m))))
  map := pushBaseChange p.map m.right.torsor (t.lineMap m) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ t.sec.toFun) (lineMap_hom_fst m))) (whiskerLeft_algSpec_comp X _ _)
  hom_toType := by
    have h := pairs_comp m.right.torsor.isPullback.w (t.lineMap m) E.toType_proj
      (.ofPullback t.line _) E'.toType_proj (.ofPullback t.line _) (BundlesOfType.hom_toType m)
        (lineMap_hom_fst m)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) p.hom_toType).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t.map.hom) h)))

/-- The push of a base change at points of the bundle. -/
theorem Push.comp_baseChange_hom {E E' : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀}
    (p : t.Push c E E₀) (m : E ⟶ E') {T : Over (Spec (CommRingCat.of k))}
    {x : T ⟶ (E'.right.torsor.prod (t.line.pullback (X ◁ (algSpec (.of k)).map E'.hom.map.op))).tot}
    {y : T ⟶ (E.right.torsor.prod (t.line.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op))).tot}
    (h₁ : x ≫ E'.right.torsor.prodFst _ ≫ m.right.torsor.hom = y ≫ E.right.torsor.prodFst _)
    (h₂ : x ≫ E'.right.torsor.prodSnd _ ≫ t.line.pullbackFst _ =
      y ≫ E.right.torsor.prodSnd _ ≫ t.line.pullbackFst _) :
    x ≫ (p.baseChange m).map.hom = y ≫ p.map.hom :=
  comp_pushBaseChange_hom p.map m.right.torsor (t.lineMap m) _ _ (lineMap_hom_fst m) h₁ h₂

variable (t c) in
/-- The pushes of the bundles of type `V` to a given bundle of type `V₀`. -/
def pushes (E₀ : BundlesOfType X π V₀) : BundlesOfType X π V ⥤ Type u where
  obj E := t.Push c E E₀
  map m := TypeCat.ofHom fun p => p.baseChange m
  map_id E := ConcreteCategory.hom_ext _ _ fun p => Push.ext (Category.comp_id _) <| by
    have h := p.comp_baseChange_hom (𝟙 E) (x := 𝟙 _) (y := 𝟙 _)
      (congrArg (𝟙 _ ≫ ·) (Category.comp_id _)) rfl
    rwa [Category.id_comp, Category.id_comp] at h
  map_comp m m' := ConcreteCategory.hom_ext _ _ fun p => Push.ext (Category.assoc _ _ _).symm <| by
    have h := p.comp_baseChange_hom (m ≫ m') (x := 𝟙 _)
      (y := MainEquivalence.pairs m'.right.torsor.isPullback.w (t.lineMap m') ≫
        MainEquivalence.pairs m.right.torsor.isPullback.w (t.lineMap m))
      (by rw [Category.id_comp, Category.assoc, pairs_fst, pairs_fst_assoc]; rfl)
      (by rw [Category.id_comp, Category.assoc, pairs_snd_assoc, pairs_snd_assoc, lineMap_hom_fst,
        lineMap_hom_fst])
    have h₁ := (p.baseChange m).comp_baseChange_hom m' (x := 𝟙 _)
      (y := MainEquivalence.pairs m'.right.torsor.isPullback.w (t.lineMap m'))
      (by rw [Category.id_comp, pairs_fst])
      (by rw [Category.id_comp, pairs_snd_assoc, lineMap_hom_fst])
    have h₂ := p.comp_baseChange_hom m
      (x := MainEquivalence.pairs m'.right.torsor.isPullback.w (t.lineMap m'))
      (y := MainEquivalence.pairs m'.right.torsor.isPullback.w (t.lineMap m') ≫
        MainEquivalence.pairs m.right.torsor.isPullback.w (t.lineMap m))
      (by rw [Category.assoc, pairs_fst])
      (by rw [Category.assoc, pairs_snd_assoc (l := t.lineMap m), lineMap_hom_fst])
    rw [Category.id_comp] at h h₁
    exact h.trans (h₂.symm.trans h₁.symm)

end TypePush

end MainEquivalence

namespace LanglandsStatement.Modification

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G']
  {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A] [Algebra k A]
  {y : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  (j : G ⟶ G') [IsMonHom j] [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]

/-- The modification of the induced bundles. -/
def induced (M : Modification A y P) : Modification A y (inducedAlong j P) where
  map := M.map
  source := inducedAlong j M.source
  off := ((inducedMapOver j (.ofPullback P (offToBase y M.map))).lift
    (.ofPullback (inducedAlong j P) _) (𝟙 _) (Category.id_comp _)).compOver
      (inducedMapOver j M.off) (Category.id_comp _)

end LanglandsStatement.Modification

namespace SatakeTheory.MainEquivalence.FramedPoint

open _root_.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G'] {P : BunPoint X G}
  (F : FramedPoint P)

/-- The framed point of the induced bundle. -/
def induced (j : G ⟶ G') [IsMonHom j] [IsAffineHom G'.hom] [Flat G'.hom]
    [LocallyOfFinitePresentation G'.hom] :
    FramedPoint (⟨P.algebra, inducedAlong j P.torsor⟩ : BunPoint X G') where
  point := F.point
  frame := ⟨F.frame.hom ≫ toInducedAlong j P.torsor, by
    rw [Category.assoc, toInducedAlong_proj]
    exact F.frame.isDiscToCurve⟩
  chart := F.chart
  isAffineOpen := F.isAffineOpen
  coord := F.coord
  isCoordinate := F.isCoordinate
  le_preimage := F.le_preimage

/-- A section of a line, over an algebra under that of the bundle, has *order `n`* at a framed point
if on the disc it is the power `t ^ n` of the coordinate for a frame of the line. -/
def HasOrder [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {P : BunPoint X (hopfGroup k H)} (F : FramedPoint P) {A : CommAlgCat.{u} k}
    (φ : P.algebra →ₐ[k] A) {L : SchemeTorsor (lineUnits k) (X ⊗ testScheme A)}
    (s : SectionOfLine L) (n : ℕ) : Prop :=
  ∃ l : discOver k A ⟶ L.tot, l ≫ L.proj =
      seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn φ) ≫ pointDiscι (movedPoint F.point φ) ∧
    lineMonoidEquiv (A := PowerSeries A) (l ≫ s.toFun) = PowerSeries.X ^ n

end SatakeTheory.MainEquivalence.FramedPoint

end
