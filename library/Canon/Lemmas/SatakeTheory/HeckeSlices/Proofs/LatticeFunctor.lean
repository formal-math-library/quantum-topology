import Canon.Lemmas.CategoryTheory.Adjunction.Linear
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.LocusAdjoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.CanonicalCover
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SourceValues

/-!
# Crystals on lattices given by crystals on bundles

A bundle with a frame on the disc at a point is modified there by loops.  The chains with the
canonical root cover the lattices of loops of a level, and give each crystal on bundles with a root
a crystal on these lattices, whose values are those at the modified bundles.

## Main definitions and results

* `SatakeTheory.HeckeSlices.latticeFunctor`: the crystals on lattices.
* `SatakeTheory.HeckeSlices.hasSourceValues_latticeFunctor`: their values.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  HopfAlgebra SSet InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.Tori SatakeTheory.Transforms
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {e : (squareRootGerbe L).obj}
  {x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  (σ : DiscFrame hV hs hx (bundleAt e).torsor) (ρ : MatrixRealisation k H) (N : ℕ)

variable [(Crystals.pull (canonicalWindow hG hL hH 𝒜 F σ ρ N)).IsRightAdjoint]

/-- **The crystals on lattices** given by crystals on bundles. -/
def latticeFunctor : Transforms.Crystals (squareRootGerbe L) ⥤
    Transforms.Crystals (schemePoints (sliceAmbient (bundleAt e) ρ N)) :=
  Crystals.pull (canonicalResult hG hL hH 𝒜 F σ ρ N) ⋙
    (Crystals.pull (canonicalWindow hG hL hH 𝒜 F σ ρ N)).leftAdjoint

instance : (latticeFunctor hG hL hH 𝒜 F σ ρ N).Additive :=
  have := (Adjunction.ofIsRightAdjoint
    (Crystals.pull (canonicalWindow hG hL hH 𝒜 F σ ρ N))).left_adjoint_additive
  inferInstanceAs (_ ⋙ _).Additive

instance : (latticeFunctor hG hL hH 𝒜 F σ ρ N).Linear k :=
  have adj := Adjunction.ofIsRightAdjoint (Crystals.pull (canonicalWindow hG hL hH 𝒜 F σ ρ N))
  have := adj.left_adjoint_additive
  have := adj.left_adjoint_linear (k := k)
  inferInstanceAs ((_ ⋙ _).Linear k)

/-- **Their values** are those at the modified bundles. -/
theorem hasSourceValues_latticeFunctor {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (T : BorelTorus k H Λ) (hb : Algebra.Smooth k (bundleAt e).algebra)
    {A : Type u} [CommRing A] [Algebra k A] {M : Transforms.Crystals (squareRootGerbe L)}
    (ν : A →ₐ[k] End M) :
    HasSourceValues (N := N) σ ν (mapAction (latticeFunctor hG hL hH 𝒜 F σ ρ N) ν) := by
  intro Q _ hQ M h p
  obtain ⟨g, hg, hc⟩ := id h
  have hc' := hc.trans (sliceClass_cls_sliceOf σ M).symm
  let z₀ : ((loopSliceClass σ).levelPart ρ N).obj := ⟨⟨Hecke.sliceOf M, g, hc'⟩, g, hg, hc'⟩
  obtain ⟨z, m, hm, hp⟩ := (coversLocus_canonicalWindow hG hL hH 𝒜 F σ ρ N T).exists_smooth
    ((sliceWindow σ ρ N).obj z₀) ((coversLocus_sliceWindow σ hH T).mem z₀ hQ) hQ p
  obtain ⟨φ, hφ, -⟩ := existsUnique_hom_of_testHom σ (z := z₀)
    (z' := (canonicalLoops hG hL hH 𝒜 F σ ρ N).obj z) m.1 m.2
  let y := (canonicalSliceι hG hL hH 𝒜 F σ ρ N).obj z
  let r := (rootFunctor L (GlobalCut.start (mapOperation (colourAction.{u + 1} 0
    (id : Fin (0 + 1) → Fin (0 + 1)))))).obj y.1
  let n : bunPoint Q M.source ⟶ r.point := (heckeSource X (hopfGroup k H) PUnit.{u + 1}).map φ.1
  have hn : BunPoint.Hom.map n = m.1 := hφ
  refine ⟨r, n, ?_, ?_, ?_⟩
  · rw [hn]
    exact hm
  · rw [hn]
    exact hp
  · have hs : testHom (BunPoint.Hom.map n) ≫ prod.lift (testHom (CommAlgCat.ofHom M.map))
        (OneLabel.classWindow h) = ((canonicalWindow hG hL hH 𝒜 F σ ρ N).obj z).2 :=
      (congrArg₂ (fun f c => testHom f ≫ prod.lift (testHom (CommAlgCat.ofHom M.map)) c) hn
        ((OneLabel.classWindow_eq_iff h z₀.property).2 (sliceClass_cls_sliceOf σ M).symm)).trans m.2
    obtain ⟨n', hn'⟩ := exists_hom_pointPrestack r (universalPoint _)
    rw [universalHom_universalPoint] at hn'
    let a := schemeMap (S := pointSpec r) (testHom (BunPoint.Hom.map n) ≫
      prod.lift (testHom (CommAlgCat.ofHom M.map)) (OneLabel.classWindow h))
    let m' : (canonicalWindow hG hL hH 𝒜 F σ ρ N).obj z ⟶ a.obj (universalPoint _) :=
      CategoryOfElements.homMk _ _ (𝟙 _) (by
        exact ((CategoryTheory.Functor.map_id_apply _ _ _).trans hs.symm).trans
          (Category.id_comp _).symm)
    obtain ⟨i⟩ := (isLocusCover_canonicalWindow hG hL hH 𝒜 F σ ρ N T hb).nonempty_pull_iso
      (Adjunction.ofIsRightAdjoint _) (canonicalResult hG hL hH 𝒜 F σ ρ N) (a := a)
      (b := (pointPrestack r).comp (BasedFunctor.id _)) m' n' (φ := 𝟙 _) rfl
      (hn'.trans (Category.comp_id (𝟙 _)).symm)
    exact actionIso_of_iso (F := latticeFunctor hG hL hH 𝒜 F σ ρ N ⋙ Crystals.pull a) ν i

end SatakeTheory.HeckeSlices

end
