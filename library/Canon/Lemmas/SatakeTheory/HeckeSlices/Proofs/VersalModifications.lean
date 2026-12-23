import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ElementLifting
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.SourceMorphisms
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LiftedModifications
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceTypes
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceWindow

/-!
# Modifications of a versal bundle of given types are formally smooth

The modifications of a versal bundle with a lattice in an open part of a scheme of lattices lift
along thickenings with the bundle before the modification and the lattice, if there is a loop over
the open part with the lattices of its points.

## Main results

* `SatakeTheory.HeckeSlices.exists_classWindow_eq`: arcs close to the unit do not move lattices.
* `SatakeTheory.HeckeSlices.isFormallySmooth_typedSlice`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack LanglandsSpectral
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.Transforms

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {A : CommAlgCat.{u} k}

/-- Arcs that agree to finite order have the same jet. -/
theorem jet_id_eq {m : ℕ} {a b : ArcGroup k H A} (h : jetι m A ≫ arcMap a = jetι m A ≫ arcMap b) :
    (DiscChange.id A).jet m a = (DiscChange.id A).jet m b := by
  refine DiscJet.ext ((factor_jet_id a).trans (factor_jet_id b).symm)
    (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => TruncatedDisc.ext_coeff
      fun n hn => ?_)))
  exact (TruncatedDisc.coeff_ofSeries hn _).trans ((jetι_arcMap_eq_iff.1 h x n hn).trans
    (TruncatedDisc.coeff_ofSeries hn _).symm)

variable [Algebra.FinitePresentation k H] {ρ : MatrixRealisation k H} {N : ℕ}

/-- **Arcs close to the unit do not move lattices.** -/
theorem exists_classWindow_eq {g : LoopGroup k H A}
    {c c' : (torsorGrassmannian (hopfGroup k H)).obj A} (hc : IsLoopClass ρ N c)
    (hg : c = loopTorsorClass k H A g) {a : ArcGroup k H A}
    (ha : jetι (2 * N) A ≫ arcMap a = jetι (2 * N) A ≫ arcMap 1)
    (hg' : c' = loopTorsorClass k H A (ArcGroup.toLoopGroup k H A a * g)) :
    ∃ hc' : IsLoopClass ρ N c', classWindow hc' = classWindow hc := by
  obtain ⟨h, h'⟩ := exists_classWindow_eq_act hc hg a hg'
  obtain ⟨_, h₁⟩ := exists_classWindow_eq_act hc hg 1 (c' := c) (by rw [map_one, one_mul, hg])
  exact ⟨h, h'.trans ((congrArg (fun j => (ρ.discJetPoints N).act A j _) (jet_id_eq ha)).trans
    h₁.symm)⟩

variable {Γ : Over (Spec (CommRingCat.of k))} {i : Γ ⟶ ρ.latticeAmbient N k} {U : Γ.left.Opens}

/-- The points of an open part with a loop are lattices of loops. -/
theorem HasLoop.exists_classWindow_eq (hU : HasLoop i U) (u : testScheme A ⟶ openPart U) :
    ∃ (g : LoopGroup k H A) (h : IsLoopClass ρ N (loopTorsorClass k H A g)),
      classWindow h = u ≫ openPartι U ≫ i := by
  obtain ⟨C, e, g, h, hg⟩ := hU
  obtain ⟨f, hf⟩ : ∃ f : C ⟶ A, testHom f = u ≫ e.inv :=
    ⟨CommAlgCat.ofHom (algHomEquivSpec.symm (u ≫ e.inv)), algHomEquivSpec.apply_symm_apply _⟩
  have h1 := map_loopTorsorClass f g
  refine ⟨_, h1 ▸ h.map f, ((classWindow_eq_iff (h1 ▸ h.map f) (h.map f)).2 h1.symm).trans ?_⟩
  refine (map_classWindow h f).symm.trans ((congrArg (testHom f ≫ ·) hg).trans ?_)
  rw [hf, Category.assoc, e.inv_hom_id_assoc]

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {σ : DiscFrame hV hs hx b.torsor}

/-- The class of a modification whose lattice comes from a loop over another algebra. -/
theorem cls_eq_loopTorsorClass {w : (typedSlice σ i U).obj} {f : A ⟶ (Hecke.heckePt w.obj).algebra}
    {u : testScheme A ⟶ openPart U} (hu : testHom f ≫ u = latticePoint σ i U w)
    {g : LoopGroup k H A} (h : IsLoopClass ρ N (loopTorsorClass k H A g))
    (hg : classWindow h = u ≫ openPartι U ≫ i) :
    (sliceClass σ).cls w.obj = loopTorsorClass k H _ ((loopGroupPresheaf k H).map f g) := by
  refine ((classWindow_eq_iff w.property.choose (h.map f)).1 ?_).trans (map_loopTorsorClass f g)
  refine (latticePoint_comp σ i U w).symm.trans (Eq.trans ?_ (map_classWindow h f))
  rw [← hu]
  exact (Category.assoc _ _ _).trans (congrArg (testHom f ≫ ·) hg.symm)

variable [IsClosedImmersion i.left]

/-- A modification of a versal bundle lifts along a thickening with the bundle before it and its
lattice. -/
theorem exists_typed_lift [Algebra.Smooth k H]
    (hc : FramedPoint.IsVersal (2 * N) (⟨b, x, hx, σ⟩ : FramedPoint hV hs
      (BasedFunctor.id (bunStack X (hopfGroup k H)).toBasedCategory)))
    (hU : HasLoop i U) {w₀ : (typedSlice σ i U).obj} {E : BunPoint X (hopfGroup k H)}
    (p : E ⟶ ⟨(Hecke.heckePt w₀.obj).algebra, (Hecke.heckePt w₀.obj).source⟩)
    (hp : IsThickening p.map) (u : testScheme E.algebra ⟶ openPart U)
    (hu : testHom p.map ≫ u = latticePoint σ i U w₀) :
    ∃ (w : (typedSlice σ i U).obj) (φ : w ⟶ w₀)
      (j : (⟨(Hecke.heckePt w.obj).algebra, (Hecke.heckePt w.obj).source⟩ : BunPoint _ _) ⟶ E),
      IsIso j.map ∧ j ≫ p = (typedSource σ i U).map φ ∧
        testHom j.map ≫ latticePoint σ i U w = u := by
  let y := w₀.obj
  obtain ⟨g, hg, hgu⟩ := hU.exists_classWindow_eq u
  let M₀ : Modification (Hecke.heckePt y).algebra (oneTuple x) b.torsor :=
    ⟨(Hecke.paramHom y).hom, (Hecke.heckePt y).source, offOfIso (Hecke.bundleHom y).torsor
      (tupleMap_ι_whiskerLeft y.2.2) (tupleMap_ι y.2.2) (Hecke.heckePt y).modification⟩
  obtain ⟨φ, hφ, off, a, hoff, ha, hcls⟩ := exists_modification_lift (M := M₀) (E := E.torsor) hc hp
    p.torsor (cls_eq_loopTorsorClass hu hg hgu)
  let M : Modification E.algebra (oneTuple x) b.torsor := ⟨φ.hom, E.torsor, off⟩
  have h1 := Hecke.exists_sliceOf_hom_source M (y := y) p.map hφ p.torsor
  have h2 : (offOfIso (Hecke.bundleHom y).torsor (tupleMap_ι_whiskerLeft y.2.2)
      (tupleMap_ι y.2.2) (Hecke.heckePt y).modification).hom ≫ p.torsor.hom =
        (offMap (oneTuple x) b.torsor hφ).hom ≫ off.hom := hoff
  obtain ⟨ψ, hψ⟩ := by with_reducible exact h1 h2
  obtain ⟨h, hh⟩ := exists_classWindow_eq hg rfl ha ((sliceClass_cls_sliceOf σ M).trans hcls)
  let w : (typedSlice σ i U).obj := ⟨Hecke.sliceOf M, h, u, hgu.symm.trans hh.symm⟩
  have : Mono i := Over.mono_of_mono_left _
  have : Mono (openPartι U) := Over.mono_of_mono_left _
  have h3 : latticePoint σ i U w = u := (cancel_mono (openPartι U)).1 ((cancel_mono i).1
    ((Category.assoc _ _ _).trans ((latticePoint_comp σ i U w).trans
      ((hh.trans hgu).trans (Category.assoc _ _ _).symm))))
  exact ⟨w, ⟨ψ⟩, 𝟙 E, inferInstanceAs (IsIso (𝟙 E.algebra)), (Category.id_comp p).trans hψ.symm,
    (congrArg (· ≫ latticePoint σ i U w) (testHom_id E.algebra)).trans
      ((Category.id_comp _).trans h3)⟩

variable (i U) in
/-- **Modifications of a versal bundle lift along thickenings.** -/
theorem isFormallySmooth_typedSlice [CharZero k]
    {c : FramedPoint hV hs (BasedFunctor.id (bunStack X (hopfGroup k H)).toBasedCategory)}
    (hc : c.IsVersal (2 * N)) (hU : HasLoop i U) :
    IsFormallySmooth (prodLift (typedSource c.frame i U)
      ((typedForget c.frame i U).comp (schemeMap prod.snd))) := by
  obtain ⟨b, x, hx, σ⟩ := c
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have h (w : (typedSlice σ i U).obj) : imageElement (typedSource σ i U)
      ((typedForget σ i U).comp (schemeMap prod.snd)) w = latticePoint σ i U w :=
    (Functor.map_id_apply _ _ _).trans
      (prod.lift_snd (testHom (Hecke.paramHom w.obj)) (latticePoint σ i U w))
  refine isFormallySmooth_prodLift fun w₀ E p hp u hu => ?_
  obtain ⟨w, φ, j, hj, hjp, hju⟩ := exists_typed_lift hc hU p hp u (hu.trans (h w₀))
  exact ⟨w, φ, j, hj, hjp, (congrArg _ (h w)).trans hju⟩

end SatakeTheory.HeckeSlices

end
