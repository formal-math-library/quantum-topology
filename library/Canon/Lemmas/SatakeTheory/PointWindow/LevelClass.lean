import Canon.Lemmas.SatakeTheory.PointFibre.LoopClass
import Canon.Lemmas.SatakeTheory.PointWindow.LoopWindows

/-!
# Classes of loops of a level and their windows

The points of the affine Grassmannian that are classes of loops of level `N` embed naturally in the
lattice ambient of level `N`.

## Main definitions

* `SatakeTheory.OneLabel.IsLoopClass`: the classes of loops of level `N`.
* `SatakeTheory.OneLabel.classWindow`: their points in the ambient.

## Main results

* `SatakeTheory.OneLabel.map_classWindow`: naturality.
* `SatakeTheory.OneLabel.classWindow_eq_iff`: equality.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra Opposite

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  (ρ : MatrixRealisation k H) (N : ℕ) {R S : CommAlgCat.{u} k}

/-- The class of a loop of level `N`. -/
def IsLoopClass (c : (torsorGrassmannian (hopfGroup k H)).obj R) : Prop :=
  ∃ g, HasLevel ρ N g ∧ loopTorsorClass k H R g = c

variable {ρ N}

/-- Two loops have one class exactly when they differ by an arc on the right. -/
theorem loopTorsorClass_eq_iff {g g' : LoopGroup k H R} :
    loopTorsorClass k H R g = loopTorsorClass k H R g' ↔
      ∃ a, g * ArcGroup.toLoopGroup k H R a = g' := by
  refine ⟨fun h => ?_, fun ⟨a, ha⟩ => ha ▸ (loopTorsorClass_mul k H R g a).symm⟩
  obtain ⟨s, hs⟩ := TrivialisedTorsor.toClass_ofSection_eq_iff.1 h
  obtain ⟨f, rfl⟩ := algHomEquivSpec.surjective s
  let a : ArcGroup k H R := Points.ofAlgHom k H f
  have ha : loopSection k H R (ArcGroup.toLoopGroup k H R a * g⁻¹) = loopSection k H R g'⁻¹ := by
    rw [loopSection_mul, loopSection_toLoopGroup]
    exact hs
  refine ⟨a⁻¹, ?_⟩
  rw [map_inv, ← inv_inj, mul_inv_rev, inv_inv]
  exact Units.ext (WithConv.ofConv_injective (algHomEquivSpec.injective ha))

theorem map_loopTorsorClass (f : R ⟶ S) (g : LoopGroup k H R) :
    (torsorGrassmannian (hopfGroup k H)).map f (loopTorsorClass k H R g) =
      loopTorsorClass k H S (pointsMap k H (LaurentSeries.mapCoeffAlgHom f.hom) g) :=
  AlgebraicGeometry.map_loopTorsorClass k H f g

theorem IsLoopClass.map {c : (torsorGrassmannian (hopfGroup k H)).obj R} (hc : IsLoopClass ρ N c)
    (f : R ⟶ S) : IsLoopClass ρ N ((torsorGrassmannian (hopfGroup k H)).map f c) := by
  obtain ⟨g, hg, rfl⟩ := hc
  exact ⟨_, hg.map f.hom, (map_loopTorsorClass f g).symm⟩

/-- The point of the ambient of a class of loops. -/
def classWindow {c : (torsorGrassmannian (hopfGroup k H)).obj R} (hc : IsLoopClass ρ N c) :
    (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k :=
  Over.homMk (windowPoint hc.choose_spec.1) (windowPoint_hom hc.choose_spec.1)

theorem classWindow_left {c : (torsorGrassmannian (hopfGroup k H)).obj R} (hc : IsLoopClass ρ N c)
    {g : LoopGroup k H R} (hg : HasLevel ρ N g) (h : loopTorsorClass k H R g = c) :
    (classWindow hc).left = windowPoint hg :=
  (windowPoint_eq_iff hc.choose_spec.1 hg).2
    (loopTorsorClass_eq_iff.1 (hc.choose_spec.2.trans h.symm))

/-- **The point of a class is natural in the algebra.** -/
theorem map_classWindow {c : (torsorGrassmannian (hopfGroup k H)).obj R} (hc : IsLoopClass ρ N c)
    (f : R ⟶ S) : (algSpec (.of k)).map f.op ≫ classWindow hc = classWindow (hc.map f) := by
  obtain ⟨g, hg, rfl⟩ := hc
  refine Over.OverMorphism.ext ((congrArg (Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ ·)
    (classWindow_left _ hg rfl)).trans ((map_windowPoint hg f.hom).trans ?_))
  exact (classWindow_left _ (hg.map f.hom) (map_loopTorsorClass f g).symm).symm

/-- **Classes of loops with one point are equal.** -/
theorem classWindow_eq_iff {c c' : (torsorGrassmannian (hopfGroup k H)).obj R}
    (hc : IsLoopClass ρ N c) (hc' : IsLoopClass ρ N c') :
    classWindow hc = classWindow hc' ↔ c = c' := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  obtain ⟨g, hg, rfl⟩ := hc
  obtain ⟨g', hg', rfl⟩ := hc'
  exact loopTorsorClass_eq_iff.2 ((windowPoint_eq_iff hg hg').1
    ((classWindow_left _ hg rfl).symm.trans ((congrArg Over.Hom.left h).trans
      (classWindow_left _ hg' rfl))))

end SatakeTheory.OneLabel

end
