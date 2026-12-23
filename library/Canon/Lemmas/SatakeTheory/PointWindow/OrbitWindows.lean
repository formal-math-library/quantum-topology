import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.SatakeTheory.PointFibre.OrbitClass
import Canon.Lemmas.SatakeTheory.PointWindow.FibreWindow
import Canon.Lemmas.SatakeTheory.PointWindow.RationalLoops

/-!
# Windows of the orbits

The window of a rational point of level `N` is the closed point of the lattice ambient of a loop,
and the point lies in the orbit sets of that loop.  So the points of the closure of an orbit are
those with a window in the Schubert variety, and those off the orbit have theirs in its boundary.

## Main results

* `SatakeTheory.OneLabel.exists_range_fibreWindow_eq`
* `SatakeTheory.OneLabel.mem_orbitClosurePoints_iff`,
  `SatakeTheory.OneLabel.range_fibreWindow_subset_boundary`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra
open SatakeTheory.OpenWindow (isLoopClass_loopTorsorClass)
open SatakeTheory.PointFibre (exists_loop_mem_orbitPoints_iff ratPoint)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)
  {ρ : MatrixRealisation k H} {N : ℕ}

/-- **The window of a rational point** is the closed point of a loop in the orbits of the point. -/
theorem exists_range_fibreWindow_eq (a : (levelFibre ht ρ N).obj)
    (e : (levelFibre ht ρ N).p.obj a ≅ CommAlgCat.of k k) :
    ∃ g : LoopGroup k H k, ρ.IsBounded N g ∧
      Set.range ((fibreWindow ht ρ N).obj a).2.left = {ρ.loopClosedPoint N g} ∧
      ∀ l, a.obj ∈ pointsOver x (orbitPoints P x l) ↔
        P.IsDominant l ∧ loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l := by
  obtain ⟨g, hg, hl⟩ := exists_loop_mem_orbitPoints_iff ht P a.obj e
  have hc : IsLoopClass ρ N (loopTorsorClass k H (CommAlgCat.of k k) g) := hg ▸ a.property.map e.hom
  have hN := isLoopClass_loopTorsorClass.1 hc
  refine ⟨g, hasLevel_iff_isBounded.1 hN, ?_, hl⟩
  let i := ((algSpec (.of k)).mapIso e.op).hom.left
  have : IsIso i := ((Over.forget _).mapIso ((algSpec (.of k)).mapIso e.op)).isIso_hom
  have h : i ≫ (classWindow a.property).left = (ρ.loopPoint N g).left :=
    (congrArg (·.left) (map_classWindow a.property e.hom)).trans
      ((classWindow_left _ hN hg.symm).trans (windowPoint_eq_loopPoint hN))
  have hi (q : Spec (CommRingCat.of k)) :
      (classWindow a.property).left (i q) = ρ.loopClosedPoint N g :=
    (congrArg (fun f => f q) h).trans
      (congrArg (ρ.loopPoint N g).left (Subsingleton.elim (α := PrimeSpectrum k) q _))
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨_, hi (IsLocalRing.closedPoint k)⟩)
  rintro _ ⟨q, rfl⟩
  obtain ⟨q, rfl⟩ := i.surjective q
  exact hi q

include ht in
/-- Isomorphic rational points lie in the same orbits. -/
theorem mem_orbitPoints_iff_of_iso {a b : (grassmannianGerbeAt (H := H) x).obj} (j : a ≅ b)
    (e : (grassmannianGerbeAt (H := H) x).p.obj b ≅ CommAlgCat.of k k) (l : Λ →+ ℤ) :
    a ∈ pointsOver x (orbitPoints P x l) ↔ b ∈ pointsOver x (orbitPoints P x l) := by
  obtain ⟨g, hg, h⟩ := exists_loop_mem_orbitPoints_iff ht P a
    ((grassmannianGerbeAt (H := H) x).p.mapIso j ≪≫ e)
  obtain ⟨g', hg', h'⟩ := exists_loop_mem_orbitPoints_iff ht P b e
  have hc : loopTorsorClass k H (CommAlgCat.of k k) g = loopTorsorClass k H _ g' := by
    refine hg.symm.trans (Eq.trans ?_ hg')
    exact (Functor.map_comp_apply _ _ _ _).trans
      (congrArg _ ((fibreClass ht).map_cls j.hom))
  obtain ⟨a, rfl⟩ := loopTorsorClass_eq_iff.1 hc
  rw [h, h', loopQuotientPoint_ground_eq_iff.2 ⟨a, (inv_mul_cancel_left _ _).symm⟩]

section Closure

attribute [local instance] zariskiTopologyPoints

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {l : Λ →+ ℤ}
  (hl : P.IsDominant l)

include hH hl

omit [Algebra.FinitePresentation k H] in
/-- The closure of an orbit in the affine Grassmannian. -/
theorem mem_orbitClosurePoints_iff_mem_closure {a : (grassmannianGerbeAt (H := H) x).obj}
    {z : (loopQuotient k H).obj (CommAlgCat.of k k)}
    (h : ∀ l, a ∈ pointsOver x (orbitPoints P x l) ↔ P.IsDominant l ∧ z ∈ P.arcOrbit l) :
    a ∈ pointsOver x (orbitClosurePoints P x l) ↔ z ∈ closure (P.arcOrbit l) := by
  rw [P.closure_arcOrbit_eq hH hl, mem_pointsOver_orbitClosurePoints]
  simp only [Set.mem_iUnion₂, h]
  exact ⟨fun ⟨_, μ, h, hμ⟩ => ⟨μ, ⟨hμ.1, h⟩, hμ.2⟩, fun ⟨μ, h, hμ⟩ => ⟨hl, μ, h.2, h.1, hμ⟩⟩

variable (a : (levelFibre ht ρ N).obj) (e : (levelFibre ht ρ N).p.obj a ≅ CommAlgCat.of k k)

include e

/-- **The points of the closure of an orbit** are those with a window in the Schubert variety. -/
theorem mem_orbitClosurePoints_iff (hN : ρ.IsBounded N (P.loopPoint l)) :
    a.obj ∈ pointsOver x (orbitClosurePoints P x l) ↔
      Set.range ((fibreWindow ht ρ N).obj a).2.left ⊆ ρ.schubertVariety P N l := by
  obtain ⟨g, hg, hr, ho⟩ := exists_range_fibreWindow_eq P ht a e
  rw [mem_orbitClosurePoints_iff_mem_closure P hH hl ho, hr, Set.singleton_subset_iff,
    ← ρ.loopClosedPoint_mem_levelPoints hH P hg,
    ← ρ.schubertVariety_inter_closedPoints hH P ((ρ.schubertPoints_nonempty_iff P).2 hN)]
  exact and_iff_left (ρ.isClosed_loopClosedPoint g)

/-- **The points off the orbit** have their windows in the boundary of the Schubert variety. -/
theorem range_fibreWindow_subset_boundary
    (ha : a.obj ∈ pointsOver x (orbitClosurePoints P x l \ orbitPoints P x l)) :
    Set.range ((fibreWindow ht ρ N).obj a).2.left ⊆
      closure (ρ.levelPoints N (closure (P.arcOrbit l) \ P.arcOrbit l)) := by
  obtain ⟨g, hg, hr, ho⟩ := exists_range_fibreWindow_eq P ht a e
  rw [pointsOver_sdiff] at ha
  rw [hr, Set.singleton_subset_iff]
  exact subset_closure ⟨g, ⟨hg, (mem_orbitClosurePoints_iff_mem_closure P hH hl ho).1 ha.1,
    fun h => ha.2 ((ho l).2 ⟨hl, h⟩)⟩, rfl⟩

end Closure

end SatakeTheory.OneLabel

end
