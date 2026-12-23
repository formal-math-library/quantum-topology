import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelChains
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LoopPrestack
import Canon.Lemmas.SatakeTheory.Existence.QuotientFrames
import Canon.Lemmas.SatakeTheory.OpenWindow.ClassWindow

/-!
# Points with classes of loops as chains of loops

Let the points of a prestack have classes of loops, naturally.  They are chains of two bundles, the
first of which has the frame off the point, and their windows are those of these chains.

## Main definitions and results

* `SatakeTheory.OpenWindow.NaturalClass.loops`: the chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsTheory DerivedGeometry
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.OneLabel
open scoped PowerSeries LaurentSeries

namespace SatakeTheory

namespace OneLabel.DiscChange

variable {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k}

/-- The map of discs of a map of algebras changes the coefficients of Laurent series. -/
theorem laurent_ofUnit_one (φ : R ⟶ S) :
    (DiscChange.ofUnit φ 1).laurent = mapCoeffAlgHom φ.hom := by
  have hX : PowerSeries.mapAlgHom φ.hom (PowerSeries.X : (R : Type u)⟦X⟧) = PowerSeries.X :=
    PowerSeries.map_X _
  let d : DiscChange R S :=
    { base := φ
      disc := PowerSeries.mapAlgHom φ.hom
      laurent := mapCoeffAlgHom φ.hom
      disc_C r := PowerSeries.map_C _ _
      associated_X := Associated.of_eq hX
      laurent_comp := ofPowerSeriesAlgHom_mapAlgHom k φ }
  have hd : d.factor = 1 := d.factor_eq (u := 1) (hX.trans (mul_one _).symm)
  have h : d = DiscChange.ofUnit φ 1 :=
    DiscChange.ext_factor rfl (hd.trans (DiscChange.factor_ofUnit φ 1).symm)
  exact congrArg DiscChange.laurent h.symm

theorem loops_ofUnit_one {H : Type u} [CommRing H] [HopfAlgebra k H] (φ : R ⟶ S)
    (g : LoopGroup k H R) :
    (DiscChange.ofUnit φ 1).loops H g = pointsMap k H (mapCoeffAlgHom φ.hom) g :=
  congrArg (pointsMap k H · g) (DiscChange.laurent_ofUnit_one φ)

theorem ofUnit_id_one : DiscChange.ofUnit (𝟙 R) 1 = DiscChange.id R :=
  DiscChange.ext_factor rfl ((DiscChange.factor_ofUnit _ 1).trans DiscChange.factor_id.symm)

theorem ofUnit_comp_one {T : CommAlgCat.{u} k} (φ : R ⟶ S) (ψ : S ⟶ T) :
    DiscChange.ofUnit (φ ≫ ψ) 1 = (DiscChange.ofUnit φ 1).comp (DiscChange.ofUnit ψ 1) :=
  DiscChange.ext_factor rfl <| by
    rw [DiscChange.factor_comp, DiscChange.factor_ofUnit, DiscChange.factor_ofUnit,
      DiscChange.factor_ofUnit, map_one, mul_one]

theorem jet_ofUnit_one {H : Type u} [CommRing H] [HopfAlgebra k H] (φ : R ⟶ S)
    (m : ℕ) : (DiscChange.ofUnit φ 1).jet m (1 : ArcGroup k H S) = 1 :=
  DiscJet.ext ((congrArg (Units.map _) (factor_ofUnit φ 1)).trans (map_one _)) (map_one _)

end OneLabel.DiscChange

namespace OpenWindow.NaturalClass

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]

/-- Loops with one class after a map of algebras differ by an arc. -/
theorem mem_range_of_map_loopTorsorClass {R S : CommAlgCat.{u} k}
    {φ : R ⟶ S} {g : LoopGroup k H R} {g' : LoopGroup k H S}
    (e : (torsorGrassmannian (hopfGroup k H)).map φ (loopTorsorClass k H R g) =
      loopTorsorClass k H S g') :
    g'⁻¹ * 1 * (DiscChange.ofUnit φ 1).loops H g ∈ (ArcGroup.toLoopGroup k H S).range := by
  obtain ⟨x, hx⟩ := loopTorsorClass_eq_iff.1 (e.symm.trans (OneLabel.map_loopTorsorClass φ g))
  rw [DiscChange.loops_ofUnit_one, ← hx, mul_one, inv_mul_cancel_left]
  exact ⟨x, rfl⟩

variable {P : ClassicalPrestack k} (c : NaturalClass H P)
  (h : ∀ a, ∃ g, loopTorsorClass k H (P.p.obj a) g = c.cls a)

/-- The chain of two bundles of a point. -/
def loopsAt (a : P.obj) : LoopChain k H (Fin 2) :=
  ⟨P.p.obj a, ![1, (h a).choose]⟩

/-- The map of the chains of a map of points. -/
def loopsHom {a b : P.obj} (f : a ⟶ b) : LoopChain.Hom (c.loopsAt h a) (c.loopsAt h b) where
  change := DiscChange.ofUnit (P.p.map f) 1
  shift := 1
  isArc := Fin.forall_fin_two.2 ⟨mem_range_of_map_loopTorsorClass
      ((OneLabel.map_loopTorsorClass _ _).trans (congrArg _ (map_one _))),
    mem_range_of_map_loopTorsorClass ((congrArg _ (h a).choose_spec).trans
      ((c.map_cls f).trans (h b).choose_spec.symm))⟩

/-- **Points with classes of loops as chains of two bundles**, the first of which has the frame off
the point. -/
def loops : P.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H (Fin 2) where
  obj := c.loopsAt h
  map f := c.loopsHom h f
  map_id a := LoopChain.Hom.ext
    ((congrArg (DiscChange.ofUnit · 1) (P.p.map_id a)).trans DiscChange.ofUnit_id_one) rfl
  map_comp f g := LoopChain.Hom.ext
    ((congrArg (DiscChange.ofUnit · 1) (P.p.map_comp f g)).trans (DiscChange.ofUnit_comp_one _ _))
    ((one_mul _).trans (map_one _)).symm
  w := rfl

variable {ρ : MatrixRealisation k H} {N : ℕ}

theorem loopTorsorClass_between (a : P.obj) :
    loopTorsorClass k H (P.p.obj a) ((c.loopsAt h a).between 0 1) = c.cls a := by
  have e : (c.loopsAt h a).between 0 1 = (h a).choose := by
    change (1 : LoopGroup k H (P.p.obj a))⁻¹ * (h a).choose = _
    rw [inv_one, one_mul]
  exact (congrArg _ e).trans (h a).choose_spec

theorem hasLevel_loopsAt_iff {a : P.obj} :
    LoopChain.hasLevel ρ N 0 1 (c.loopsAt h a) ↔ c.level ρ N a := by
  rw [level, ← c.loopTorsorClass_between h a]
  exact isLoopClass_loopTorsorClass.symm

theorem arc_loopsHom {a b : P.obj} (f : a ⟶ b) :
    LoopChain.arc (P := c.loopsAt h a) (Q := c.loopsAt h b) (c.loopsHom h f) 0 = 1 :=
  LoopChain.eq_arc _ (Eq.symm (by
    rw [map_one]
    change (1 : LoopGroup k H (P.p.obj b))⁻¹ * 1 * (DiscChange.ofUnit (P.p.map f) 1).loops H 1 = 1
    rw [map_one, inv_one, mul_one, mul_one]))

variable (ρ N) in
/-- The chains of the points of level `N`. -/
def levelLoops : (c.levelPart ρ N).obj ⥤
    (LoopChain.hasLevel (k := k) (H := H) ρ N (0 : Fin 2) 1).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (c.loops h).toFunctor)
    fun a => (c.hasLevel_loopsAt_iff h).2 a.property

/-- **The windows of points with classes are those of their chains.** -/
theorem levelLoops_toWindow {m : ℕ} (hm : 2 * N ≤ m) :
    c.levelLoops h ρ N ⋙ LoopChain.toWindow ρ N 0 1 hm = (c.window ρ N).toFunctor ⋙
      (quotientAtlas (A := jetsOnWindows ρ N hm) (Iso.refl _)).toFunctor := by
  refine ActedFunctor.QuotientPoint.functor_ext (fun a => ?_) (fun {a b} f => ?_) fun {a b} f => ?_
  · have ha : HasLevel ρ N ((c.loopsAt h a.obj).between 0 1) :=
      (c.hasLevel_loopsAt_iff h).2 a.property
    have e : loopPointOver ha = classWindow a.property := Over.OverMorphism.ext
      (classWindow_left a.property ha (c.loopTorsorClass_between h a.obj)).symm
    exact congrArg (ActedFunctor.QuotientPoint.mk (A := jetsOnWindows ρ N hm) (P.p.obj a.obj)) e
  · have h₁ : ((c.levelLoops h ρ N ⋙ LoopChain.toWindow ρ N 0 1 hm).map f).base =
      P.p.map f.hom := rfl
    have h₂ : (((c.window ρ N).toFunctor ⋙
      (quotientAtlas (A := jetsOnWindows ρ N hm) (Iso.refl _)).toFunctor).map f).base =
      P.p.map f.hom := rfl
    exact (heq_of_eq h₁).trans (heq_of_eq h₂).symm
  · have h₁ : ((c.levelLoops h ρ N ⋙ LoopChain.toWindow ρ N 0 1 hm).map f).elem =
        (DiscChange.ofUnit (P.p.map f.hom) 1).jet m (LoopChain.arc (P := c.loopsAt h a.obj)
          (Q := c.loopsAt h b.obj) (c.loopsHom h f.hom) 0) := rfl
    have h₂ : (((c.window ρ N).toFunctor ⋙
      (quotientAtlas (A := jetsOnWindows ρ N hm) (Iso.refl _)).toFunctor).map f).elem = 1 := rfl
    rw [c.arc_loopsHom h f.hom] at h₁
    exact (heq_of_eq (h₁.trans (DiscChange.jet_ofUnit_one _ m))).trans (heq_of_eq h₂).symm

end OpenWindow.NaturalClass

end SatakeTheory

end
