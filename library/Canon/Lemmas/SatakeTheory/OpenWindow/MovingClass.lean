import Canon.Lemmas.SatakeTheory.OpenWindow.DiscSeries
import Canon.Lemmas.SatakeTheory.PointFibre.LoopClass

/-!
# From a moving point to the affine Grassmannian

A point of the Beilinson–Drinfeld Grassmannian of one point over `R` whose point lies in an affine
open with a coordinate gives a point of the affine Grassmannian: the discs are those of series in
the coordinate less its value at the point.  It is natural in maps of points.

## Main definitions

* `SatakeTheory.OpenWindow.IsLabelIn`: the points of the Grassmannian over an open of the curve.
* `SatakeTheory.OpenWindow.openClass`: the point of the affine Grassmannian.

## Main results

* `SatakeTheory.OpenWindow.openClass_hom`: naturality.
* `SatakeTheory.OpenWindow.openClass_eq_loopTorsorClass`: it is the class of a loop.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData InfinityCat
open LanglandsStatement.FactorisationOperation LanglandsTheory LanglandsTheory.ChainMoves
open SatakeTheory.PointFibre
open scoped MonObj PowerSeries LaurentSeries

namespace SatakeTheory.OpenWindow

/-- Both ways to change the coefficients of Laurent series. -/
theorem mapAlgHom_eq_mapCoeffAlgHom {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) :
    LaurentSeries.mapAlgHom f = LaurentSeries.mapCoeffAlgHom f :=
  AlgHom.ext fun x => HahnSeries.ext (funext fun n =>
    (LaurentSeries.coeff_mapCoeffAlgHom f x n).symm)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens}

section Label

variable [IsProper X.hom] {A : RootedGrassmannianPoint k H X 0}

variable (V A) in
/-- The point of the curve lies in the open. -/
def IsLabelIn : Prop :=
  ∀ i, ⊤ ≤ (A.point.chain.points i).left ⁻¹ᵁ V

/-- The disc of a point of the Grassmannian over the open. -/
theorem IsLabelIn.isDiscIn (hA : IsLabelIn V A) :
    IsDiscIn V (A.point.chain.discOn Set.univ) where
  punctured := discOn_punctured _
  card_points := by
    obtain ⟨i, hi⟩ : ∃ i : Label A.point.chain.operation, ∀ j, j = i := by
      rw [A.operation_eq]
      exact ⟨(0 : Fin 1), fun j => Subsingleton.elim (α := Fin 1) j 0⟩
    refine Finset.card_eq_one.2 ⟨A.point.chain.points i, Finset.ext fun q => ?_⟩
    rw [ChainNode.mem_pointsAt, Finset.mem_singleton]
    exact ⟨fun ⟨j, _, h⟩ => h ▸ congrArg _ (hi j), fun h => ⟨i, trivial, h.symm⟩⟩
  le_preimage q hq := by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hA i

end Label

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {s : Γ(X.left, V)} (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s) {A B : RootedGrassmannianPoint k H X 0} (hA : IsLabelIn V A)
  (hB : IsLabelIn V B)

/-- The disc as that of series. -/
def openOn : discOver k A.point.chain.algebra ⟶
    testScheme (functionsFunctor.obj (A.point.chain.discOn Set.univ)) :=
  algHomEquivSpec (openSeries hA.isDiscIn hV hs).toAlgHom

/-- The punctured disc as that of Laurent series. -/
def openOff : puncturedDiscOver k A.point.chain.algebra ⟶
    testScheme (functionsFunctor.obj ((offNode A).disc A.point.chain.points)) :=
  algHomEquivSpec (openLaurent hA.isDiscIn hV hs).toAlgHom

instance : IsIso (openOn hV hs hA) :=
  isIso_algHomEquivSpec (openSeries hA.isDiscIn hV hs)

instance : IsIso (openOff hV hs hA) :=
  isIso_algHomEquivSpec (openLaurent hA.isDiscIn hV hs)

theorem openOff_comp :
    openOff hV hs hA ≫ functionsTestHom X (ChainNode.discHom A.point.chain.disjoint
        ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ)) =
      puncturedDiscInclusion k A.point.chain.algebra ≫ openOn hV hs hA :=
  (congrArg (openOff hV hs hA ≫ ·) (ChainPoint.functionsTestHom_congr
    (g := puncture (A.point.chain.discOn Set.univ)) rfl)).trans
    ((algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
      (AlgHom.ext (openLaurent_puncture hA.isDiscIn hV hs))).trans (algHomEquivSpec_comp _ _)))

/-- The point of the affine Grassmannian of a point of the Grassmannian over the open. -/
def openClass : (torsorGrassmannian (hopfGroup k H)).obj A.point.chain.algebra :=
  (modification A).toClass.pullback (openOn hV hs hA) (openOff hV hs hA) (openOff_comp hV hs hA)

/-- The discs of series are natural. -/
theorem openOn_naturality (f : A.point.chain.discOn Set.univ ⟶ B.point.chain.discOn Set.univ) :
    openOn hV hs hB ≫ functionsTestHom X f = discOverMap f.map ≫ openOn hV hs hA :=
  (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
    (openSeries_comp hA.isDiscIn hB.isDiscIn hV hs f)).trans (algHomEquivSpec_comp _ _))

/-- So are the punctured discs. -/
theorem openOff_naturality (f : A.point.chain.discOn Set.univ ⟶ B.point.chain.discOn Set.univ)
    (f' : (offNode A).disc A.point.chain.points ⟶ (offNode B).disc B.point.chain.points)
    (hf : f'.map = f.map) :
    openOff hV hs hB ≫ functionsTestHom X f' = puncturedDiscOverMap f.map ≫ openOff hV hs hA :=
  (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
    ((openLaurent_comp hA.isDiscIn hB.isDiscIn hV hs f f' hf).trans
      (congrArg (AlgHom.comp · (openLaurent hA.isDiscIn hV hs).toAlgHom)
        (mapAlgHom_eq_mapCoeffAlgHom f.map.hom)))).trans
        (algHomEquivSpec_comp _ _))

/-- **The point of the affine Grassmannian is natural.** -/
theorem openClass_hom (φ : A ⟶ B) :
    openClass hV hs hB =
      (torsorGrassmannian (hopfGroup k H)).map φ.hom.chain.map (openClass hV hs hA) :=
  (pullback_pullback_eq (modification A).toClass (modification B).toClass (modification_hom φ)
    (openOff_comp hV hs hA) (openOff_comp hV hs hB) (puncturedDiscOverMap_comp φ.hom.chain.map)
    (openOn_naturality hV hs hA hB (pushOn φ))
    (openOff_naturality hV hs hA hB (pushOn φ) (pushOff φ) (pushOff_map φ))).trans
      (torsorGrassmannian_map_apply φ.hom.chain.map (openClass hV hs hA)).symm

variable [Algebra.FinitePresentation k H]

/-- **The point of the affine Grassmannian is the class of the loop of the move** from the
trivialisation to a section of the second bundle. -/
theorem openClass_eq_loopTorsorClass
    {t : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot}
    {ht : t ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _}
    {b : Disc A.point.chain (offNode A) ⟶ hopfGroup k H}
    (h : IsMove (firstNode_le_offNode A)
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj ht b) :
    openClass hV hs hA = loopTorsorClass k H A.point.chain.algebra
      (ChainMoves.pointMap (openLaurent hA.isDiscIn hV hs).toAlgHom b) := by
  have hloop : loopSection k H A.point.chain.algebra
      (ChainMoves.pointMap (openLaurent hA.isDiscIn hV hs).toAlgHom b)⁻¹ =
        openOff hV hs hA ≫ b⁻¹ := by
    rw [← map_inv]
    exact loopSection_pointMap _ _
  rw [openClass, toClass_eq_ofSection (modification A) t ht b⁻¹ (modification_triv_eq h),
    TrivialisedTorsor.pullback_toClass_ofSection, loopTorsorClass]
  exact congrArg (fun c => (TrivialisedTorsor.ofSection _ c).toClass) hloop.symm

end SatakeTheory.OpenWindow

end
