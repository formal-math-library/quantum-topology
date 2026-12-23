import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelEquations
import Canon.Lemmas.SatakeTheory.PointWindow.LevelClass

/-!
# Points with classes of loops of a level

Let the points of a prestack in groupoids have classes of loops, naturally.  Those whose class is
that of a loop of level `N` are cut out by finitely many equations at every point.

## Main definitions and results

* `SatakeTheory.OpenWindow.NaturalClass`: classes for all points.
* `SatakeTheory.OpenWindow.NaturalClass.cutOut`: the equations.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra DerivedGeometry
open LanglandsTheory (Kashiwara.CutOut Kashiwara.avoiding Kashiwara.cutOut_avoiding)
open LaurentSeries (mapCoeffAlgHom coeff_mapCoeffAlgHom)
open SatakeTheory.OneLabel

namespace SatakeTheory.OpenWindow

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ}

/-- The level of a loop after a map of algebras. -/
theorem hasLevel_map_iff {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (g : LoopGroup k H R) :
    HasLevel ρ N (pointsMap k H (mapCoeffAlgHom f) g) ↔
      (∀ j p q, ∀ i < -(N : ℤ), f ((ρ.matrix g j p q).coeff i) = 0) ∧
        ∀ j p q, ∀ i < -(N : ℤ), f ((ρ.matrix g⁻¹ j p q).coeff i) = 0 := by
  have key (g : LoopGroup k H R) : HasPoleOrder ρ N (pointsMap k H (mapCoeffAlgHom f) g) ↔
      ∀ j p q, ∀ i < -(N : ℤ), f ((ρ.matrix g j p q).coeff i) = 0 :=
    forall₅_congr fun j p q i _ => by rw [matrix_map, Matrix.map_apply, coeff_mapCoeffAlgHom]
  exact and_congr (key g) (by rw [← map_inv]; exact key g⁻¹)

variable [Algebra.FinitePresentation k H]

/-- A loop has the level of its class. -/
theorem isLoopClass_loopTorsorClass {R : CommAlgCat.{u} k} {g : LoopGroup k H R} :
    IsLoopClass ρ N (loopTorsorClass k H R g) ↔ HasLevel ρ N g := by
  refine ⟨fun ⟨g', hg', h⟩ => ?_, fun h => ⟨g, h, rfl⟩⟩
  obtain ⟨a, rfl⟩ := loopTorsorClass_eq_iff.1 h
  have h := hg'.mul_loops_mul (DiscChange.id R) 1 a
  rwa [map_one, one_mul] at h

variable (H) in
/-- Classes of the points of a prestack, naturally. -/
structure NaturalClass (P : ClassicalPrestack k) where
  /-- The class of a point. -/
  cls (a : P.obj) : (torsorGrassmannian (hopfGroup k H)).obj (P.p.obj a)
  map_cls {a b : P.obj} (f : a ⟶ b) :
    (torsorGrassmannian (hopfGroup k H)).map (P.p.map f) (cls a) = cls b

namespace NaturalClass

variable {P : ClassicalPrestack k} (c : NaturalClass H P)

variable (ρ N) in
/-- The class is that of a loop of level `N`. -/
def level : ObjectProperty P.obj := fun a => IsLoopClass ρ N (c.cls a)

theorem level_of_hom {a b : P.obj} (f : a ⟶ b) (h : c.level ρ N a) : c.level ρ N b := by
  rw [level, ← c.map_cls f]
  exact h.map _

/-- **The points of a level are cut out.** -/
theorem cutOut (h : ∀ a, ∃ g, loopTorsorClass k H (P.p.obj a) g = c.cls a) :
    Kashiwara.CutOut P {a | c.level ρ N a} (Kashiwara.avoiding P {a | c.level ρ N a}) := by
  refine Kashiwara.cutOut_avoiding fun a => ?_
  obtain ⟨g, hg⟩ := h a
  have ht := finite_levelEquations (ρ := ρ) g N
  refine ⟨ht.toFinset, fun b φ => ?_⟩
  change IsLoopClass ρ N (c.cls b) ↔ _
  rw [← c.map_cls φ, ← hg, OneLabel.map_loopTorsorClass, isLoopClass_loopTorsorClass,
    hasLevel_map_iff]
  refine ⟨fun H x hx => ?_, fun H => ⟨fun l p q n hn =>
    H _ (ht.mem_toFinset.2 ⟨l, p, q, n, hn, Or.inl rfl⟩), fun l p q n hn =>
    H _ (ht.mem_toFinset.2 ⟨l, p, q, n, hn, Or.inr rfl⟩)⟩⟩
  obtain ⟨l, p, q, n, hn, rfl | rfl⟩ := ht.mem_toFinset.1 hx
  · exact H.1 l p q n hn
  · exact H.2 l p q n hn

end NaturalClass

end SatakeTheory.OpenWindow

end
