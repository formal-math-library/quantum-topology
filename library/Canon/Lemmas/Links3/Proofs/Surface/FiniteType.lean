import Canon.Bridge.Proofs.Manifold3.HakenSurface
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.StableMappingClass.Moduli.PolygonModel.Basic
import Canon.Other.Proofs.Skein.Curves
import Canon.Skein.Surface.SimpleDiagram
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# Surfaces of finite type: two definitions agree

`Canon.IsFiniteTypeSurface I F` says that the manifold `F` is two-dimensional and homeomorphic to
a connected closed orientable surface with finitely many points removed.  `FiniteTypeSurface g V`
is the closed polygon surface of genus `g` without the finite set `V`.  By the classification of
closed surfaces `F` is of finite type in the first sense exactly when it is homeomorphic to one of
the spaces `FiniteTypeSurface g V`.
-/

open scoped Manifold ContDiff

namespace Published3.Links

/-- The closed polygon surface of genus `g` is a closed orientable surface of genus `g`. -/
theorem isOfType_closedSurface (g : ℕ) : Surface.IsOfType (ClosedSurface g) g 0 0 :=
  StableMappingClass.Moduli.PolygonModel.isOfType_closedSurface g

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A manifold is a surface of finite type exactly when it is homeomorphic to a closed polygon
surface without finitely many points. -/
theorem isFiniteTypeSurface_iff_exists_homeomorph (I : ModelWithCorners ℝ E H) :
    Canon.IsFiniteTypeSurface I F ↔
      ∃ (g : ℕ) (V : Finset (ClosedSurface g)), Nonempty (F ≃ₜ FiniteTypeSurface g V) := by
  constructor
  · rintro ⟨-, S, _, _, _, _, _, hor, V, ⟨e⟩⟩
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
    obtain ⟨g, hg⟩ := Surface.exists_isOfType_closed hor
    obtain ⟨f⟩ := (hg.nonempty_homeomorph_iff (isOfType_closedSurface g)).2 ⟨rfl, rfl, rfl⟩
    refine ⟨g, V.map f.toEquiv.toEmbedding, ⟨e.trans (f.subtype fun x => ?_)⟩⟩
    simp
  · rintro ⟨g, V, ⟨e⟩⟩
    obtain ⟨f⟩ := ((isOfType_closedSurface g).nonempty_homeomorph_iff
      (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl (Surface.standard g)))).2
      ⟨rfl, rfl, rfl⟩
    let P : Finset (Surface.standard g) := V.map f.toEquiv.toEmbedding
    let k : F ≃ₜ ↥(P : Set (Surface.standard g))ᶜ := e.trans (f.subtype fun x => by simp [P])
    have hF : Surface.IsOfType F g 0 V.card :=
      ⟨Fin.elim0, P, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, V.card_map _,
        ⟨k.trans (Homeomorph.setCongr (by simp))⟩⟩
    have := hF.connectedSpace
    have := isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
    have : LocallyCompactSpace F :=
      (P.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp
        k.isOpenEmbedding).locallyCompactSpace
    have := FiniteDimensional.of_locallyCompact_manifold F I
    exact hF.isFiniteTypeSurface I

end Published3.Links
