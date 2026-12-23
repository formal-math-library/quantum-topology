import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ModifiedRoot
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ReachedProducts
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.PointMaps
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.PointSigns

/-!
# Crystals on loops are those on points with canonical roots

The loops of the points of the affine Grassmannian with canonical roots reach every loop smooth
locally, and maps of such points are those of their loops.  So crystals on loops up to arcs are
crystals on these points, with any parameters.

## Main results

* `SatakeTheory.MainEquivalence.bijective_canonicalLoops_map`: maps of points are maps of loops.
* `SatakeTheory.MainEquivalence.exists_canonicalLoops_hom`: every loop is reached smooth locally.
* `SatakeTheory.MainEquivalence.isEquivalence_dmodPullback_canonicalLoops`: crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry
open SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (existsUnique_isFramed_of_pointClass_eq ratPoint)

namespace SatakeTheory

namespace OpenWindow.NaturalClass

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {P : ClassicalPrestack k} (c : NaturalClass H P)
  (h : ∀ a, ∃ g, loopTorsorClass k H (P.p.obj a) g = c.cls a)

/-- Maps of the bundles of points are maps of algebras that move the classes. -/
theorem map_cls_of_hom {a b : P.obj} (y : FramedChain.Hom (c.framedAt h a) (c.framedAt h b)) :
    (torsorGrassmannian (hopfGroup k H)).map y.base (c.cls a) = c.cls b := by
  obtain ⟨s, hs⟩ := y.isArc 0
  rw [← (h a).choose_spec, ← (h b).choose_spec]
  refine (OneLabel.map_loopTorsorClass y.base _).trans (loopTorsorClass_eq_iff.2 ⟨s, ?_⟩).symm
  rw [hs, DiscChange.loops_ofUnit_one]
  exact mul_inv_cancel_left _ _

/-- Maps of algebras that take the class of a loop to that of a point are maps to its bundle. -/
def toFramedAt {l : FramedChain k H 1} {a : P.obj} (φ : l.base ⟶ P.p.obj a)
    (e : (torsorGrassmannian (hopfGroup k H)).map φ (loopTorsorClass k H _ (l.loop 0)) = c.cls a) :
    FramedChain.Hom l (c.framedAt h a) where
  base := φ
  isArc i := by
    have e' := mem_range_of_map_loopTorsorClass (e.trans (h a).choose_spec.symm)
    rw [mul_one] at e'
    exact Subsingleton.elim 0 i ▸ e'

end OpenWindow.NaturalClass

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {x : testScheme (CommAlgCat.of k k) ⟶ X} [Algebra.FinitePresentation k H]
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)

/-- **Maps of points with canonical roots are the maps of their loops.** -/
theorem bijective_canonicalLoops_map (z z' : (canonicalFibre hH 𝒜 F x).obj) :
    Function.Bijective ((canonicalLoops hH 𝒜 F ht).map :
      (z ⟶ z') → ((canonicalLoops hH 𝒜 F ht).obj z ⟶ (canonicalLoops hH 𝒜 F ht).obj z')) := by
  refine bijective_map_canonicalRoots hH (spinorRootChain hH 𝒜 F) (chartedRoots hH 𝒜 F x)
    (fun a => a.property) ((chartedClass hH 𝒜 F ht).framed
      (exists_loopTorsorClass_eq_chartedClass hH 𝒜 F ht)).map fun y => ?_
  obtain ⟨⟨⟨A, hA⟩, i, hi⟩, -⟩ := z
  obtain ⟨⟨⟨B, hB⟩, j, hj⟩, -⟩ := z'
  obtain ⟨sA, hsA⟩ := hi.exists_frame (ChainPoint.endNode A.obj.isHecke)
  obtain ⟨sB, hsB⟩ := hj.exists_frame (ChainPoint.endNode B.obj.isHecke)
  obtain ⟨c, ⟨hc, hcy⟩, hu⟩ := existsUnique_isFramed_of_pointClass_eq ht hA hB hsA hsB y.base
    ((chartedClass hH 𝒜 F ht).map_cls_of_hom _ y)
  refine ⟨c, fun ψ hψ => ?_, fun φ => ⟨fun h => hu _ ⟨isFramed_chain φ.hom.hom.hom,
    congrArg (·.base) h⟩, fun h => FramedChain.Hom.ext
      ((congrArg ChainPoint.Hom.map h).trans hcy)⟩⟩
  obtain ⟨φ, hφ, hu'⟩ := existsUnique_fibreHom (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) ψ
    ((congrArg (IsFramed A.obj B.obj) hψ).mpr hc)
  exact ⟨ObjectProperty.homMk φ, hφ, fun φ' h => ObjectProperty.hom_ext _ (hu' _ h)⟩

/-- **Every loop is smooth locally that of a point with a canonical root.** -/
theorem exists_canonicalLoops_hom (l : (framedChains k H 1).obj)
    (h : IsReduced ((framedChains k H 1).p.obj l))
    (p : PrimeSpectrum ((framedChains k H 1).p.obj l)) :
    ∃ (l' : (framedChains k H 1).obj) (m : l ⟶ l'),
      (∃ z, Nonempty ((canonicalLoops hH 𝒜 F ht).obj z ⟶ l')) ∧
        ((framedChains k H 1).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap ((framedChains k H 1).p.map m).hom.toRingHom) := by
  obtain ⟨a, φ, hφ, ⟨q, rfl⟩, ha⟩ := exists_fibrePoint_of_loop hH ht (FramedChain.loop l 0) p
  obtain ⟨b, m, hb, hm, q, rfl⟩ := holdsSmoothLocally_isChartedAt (𝒜 := 𝒜) (F := F) hH a q
  have hr {A B : CommAlgCat.{u} k} (g : A ⟶ B) (hg : g.hom.toRingHom.Smooth) (_ : IsReduced A) :
      IsReduced B :=
    let := g.hom.toRingHom.toAlgebra
    have := RingHom.smooth_algebraMap.1 hg
    isReduced_of_smooth A B
  obtain ⟨c, n, ⟨s⟩, hn, q, rfl⟩ := (isDoubleCover_canonicalRoots hH (spinorRootChain hH 𝒜 F)
    (chartedRoots hH 𝒜 F x) (fun a => a.property) (Iso.refl _)
    (β := restrictCentre (isChartedAt.map hH) (pointSign x))
    fun a => isNegation_grassmannianSign a.obj.obj).exists_smooth ⟨b, hb⟩ q (hr _ hm (hr φ hφ h))
  have e : (torsorGrassmannian (hopfGroup k H)).map ((grassmannianGerbeAt x).p.map m ≫
      (chartedFibre 𝒜 F x hH).p.map n) ((fibreClass ht).cls a) = (chartedClass hH 𝒜 F ht).cls c :=
    (Functor.map_comp_apply _ _ _ _).trans ((congrArg _ ((fibreClass ht).map_cls m)).trans
      ((chartedClass hH 𝒜 F ht).map_cls n))
  exact ⟨(canonicalLoops hH 𝒜 F ht).obj ⟨c, s⟩, (chartedClass hH 𝒜 F ht).toFramedAt
    (exists_loopTorsorClass_eq_chartedClass hH 𝒜 F ht) (φ ≫ (grassmannianGerbeAt x).p.map m ≫
      (chartedFibre 𝒜 F x hH).p.map n) ((Functor.map_comp_apply _ _ _ _).trans
        ((congrArg _ ha.symm).trans e)), ⟨⟨c, s⟩, ⟨𝟙 _⟩⟩, hφ.comp (hm.comp hn), q, rfl⟩

/-- **Crystals on loops, with parameters, are those on the points with canonical roots.** -/
theorem isEquivalence_dmodPullback_canonicalLoops (Z : ClassicalPrestack k) :
    InfinityCat.IsEquivalence
      (ClassicalPrestack.dmodPullback (timesMap (canonicalLoops hH 𝒜 F ht) Z)) :=
  isEquivalence_dmodPullback_timesMap_of_reached _
    (fun z z' _ _ => bijective_canonicalLoops_map hH 𝒜 F ht z z')
    (exists_canonicalLoops_hom hH 𝒜 F ht) Z

end MainEquivalence

end SatakeTheory

end
