import Canon.Lemmas.LanglandsStatement.SquareRootGerbe.LocalRoot
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceTypes
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceWindow

/-!
# Modifications of given types with a root

If a loop has the lattices of an open part of a scheme of lattices then each lattice there is that
of a modification of a given bundle, and near each point a line on the stack of bundles has a square
root at the bundle before the modification.

## Main results

* `SatakeTheory.HeckeSlices.exists_typedRoot`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData
open SatakeTheory.OpenWindow SatakeTheory.OneLabel SatakeTheory.Transforms

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {ρ : MatrixRealisation k H} {N : ℕ}
  {Γ : Over (Spec (CommRingCat.of k))} (i : Γ ⟶ ρ.latticeAmbient N k) [IsClosedImmersion i.left]
  (U : Γ.left.Opens) {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} (σ : DiscFrame hV hs hx b.torsor)

/-- **All lattices are those of modifications**, with a root near a given point. -/
theorem exists_typedRoot (L : StackLine (bunStack X (hopfGroup k H))) (hU : HasLoop i U)
    (e : (schemePoints (testScheme b.algebra ⨯ openPart U)).obj) (p : PrimeSpectrum e.1) :
    ∃ (w : (typedRoots σ i U L).obj)
      (f : e ⟶ (typedForget σ i U).obj ((squareRootGerbeProj _).obj w)),
      f.1.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap f.1.hom.toRingHom) := by
  obtain ⟨C, ε, g, hg, hε⟩ := hU
  have : Mono i := Over.mono_of_mono_left _
  have : Mono (openPartι U) := Over.mono_of_mono_left _
  let a : testScheme e.1 ⟶ testScheme b.algebra ⨯ openPart U := e.2
  let u : b.algebra ⟶ e.1 := (algSpec.fullyFaithful.preimage (a ≫ prod.fst)).unop
  let v : C ⟶ e.1 := (algSpec.fullyFaithful.preimage (a ≫ prod.snd ≫ ε.inv)).unop
  have hu : testHom u = a ≫ prod.fst := algSpec.fullyFaithful.map_preimage _
  have hv : testHom v = a ≫ prod.snd ≫ ε.inv := algSpec.fullyFaithful.map_preimage _
  -- A modification with this lattice.
  obtain ⟨M, hM, hc⟩ := exists_modificationClass_eq σ (A := e.1) u.hom
    (pointsMap k H (LaurentSeries.mapCoeffAlgHom v.hom) g)
  have hc' : (torsorGrassmannian (hopfGroup k H)).map v (loopTorsorClass k H C g) =
      (sliceClass σ).cls (Hecke.sliceOf M) :=
    (map_loopTorsorClass v g).trans (hc.symm.trans (sliceClass_cls_sliceOf σ M).symm)
  have h : IsLoopClass ρ N ((sliceClass σ).cls (Hecke.sliceOf M)) := hc' ▸ hg.map v
  have ha : (a ≫ prod.snd) ≫ openPartι U ≫ i = classWindow h := by
    refine Eq.trans ?_ ((map_classWindow hg v).trans ((classWindow_eq_iff _ h).2 hc'))
    show _ = testHom v ≫ _
    rw [hε, hv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  let z : (typedSlice σ i U).obj := ⟨Hecke.sliceOf M, h, a ≫ prod.snd, ha⟩
  have hz : a = ((typedForget σ i U).obj z).2 := prod.hom_ext
    (hu.symm.trans ((congrArg testHom (CommAlgCat.hom_ext hM.symm)).trans (prod.lift_fst _ _).symm))
    (Eq.trans ((cancel_mono (openPartι U)).1 ((cancel_mono i).1 ((Category.assoc _ _ _).trans
      (ha.trans ((latticePoint_comp σ i U z).symm.trans (Category.assoc _ _ _).symm)))))
        (prod.lift_snd _ _).symm)
  -- A root near the point.
  obtain ⟨w, m, hm, hp⟩ := SquareRootPoint.exists_near (L.pullback (typedSource σ i U)) z p
  exact ⟨w, ⟨(typedSlice σ i U).p.map m, (congrArg (testHom _ ≫ ·) hz).trans
    ((typedForget σ i U).map m).2⟩, hm, hp⟩

end SatakeTheory.HeckeSlices
