import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.FiniteMaps
import Canon.Lemmas.MainEquivalence.Separated.ArcIsomorphisms
import Canon.Lemmas.MainEquivalence.Separated.Proofs.FamilyGraph
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.GraphPerfect

/-!
# The graph of a family of irreducible local systems

A family of irreducible local systems over a smooth affine scheme `S` is separated from all other
families: its graph in the product of `S` with the stack of connections with poles is finite over
the product. So the direct image of the structure sheaf along the graph has a dual.

Main result: `SatakeTheory.MainEquivalence.exists_exactPairing_of_isIrreducible`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry LanglandsStatement
  ClassicalLanglands HopfAlgebra MonoidalCategory LanglandsSpectral LanglandsSpectral.RankOne
  DerivedGeometry.Prestack
open SatakeTheory.CoarseFunctor
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] (hGd : HopfAlgebra.IsReductive k Hd)
  [LieAlgebra.IsKilling k (PointDerivation k Hd)] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)
  {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (hA : A.IsIrreducible)
  [Algebra.Smooth k A.toBunPoint.algebra]

include hGd hη hf hA

/-- **The direct image of the graph** of a family of irreducible local systems in the stack of
connections with poles has a dual. -/
theorem exists_exactPairing_of_isIrreducible [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {R : PoleChart X} (hR : R.IsAdapted)
    {ι : Type (u + 1)} {u : ι → (R.bundleStack BG).points _⦋0⦌} (h : R.MeetsLocalSystems BG u)
    (hY : IsPerfectArtinStack (R.openPole BG u)) (hs : IsSmoothStack (R.openPole BG u))
    {G : ColoursQCoh hm (pointSlice (localSystems X BG) (localSystemPoint f A).pt) ⥤
      ColoursQCoh hm (Prestack.prod (pointSlice (localSystems X BG) (localSystemPoint f A).pt)
        (R.openPole BG u))}
    (adjG : pullbackColourMap hm (Prestack.prod.lift (𝟙 _) (localSystemMap f A ≫ toOpenPole h)) ⊣
      G) : ∃ E, Nonempty (ExactPairing (G.obj (𝟙_ _)) E) := by
  have : Algebra.Smooth k Hd := hGd.1
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base (localSystems X BG)
  let x := pointSlice.identityPoint (localSystems X BG) (localSystemPoint f A).pt
  have hx : IsStronglyInitial x := HomInitial.isStronglyInitial_identity _
  have hV := isPerfectArtinStack_prod
    (CoarseFunctor.isPerfectArtinStack_pointSlice (localSystems X BG) (localSystemPoint f A).pt) hY
  refine exists_exactPairing_of_finite hV.1 ?_ ((isAffineMorphism_pathReplacement_iff _).1
    (isAffineMorphism_pathReplacement_proj _ (isEquivalence_toAnimated k) hV.1.2.1 ⟨x, hx⟩))
    (hf.exists_finite_hom hη hR h hs A fun σ τ ρ e e' e'' m n hm hn p => ?_) adjG
  · refine hV.1.isSmoothStack_iff.2 fun _ => CoarseFunctor.isSmoothOverBase_prod hs hx ?_
    rw [show (pointSlice _ _).proj.app _ x = discreteVertex (localSystemPoint f A).R from
      (DiscretePoint.identity (localSystemPoint f A)).over]
    exact ⟨discreteEdge (CommAlgCat.ofHom (Algebra.ofId k A.toBunPoint.algebra)),
      isSmooth_discreteEdge (RingHom.smooth_algebraMap.2 ‹_›)⟩
  · let q : σ.toBunPoint.algebra ⟶ CommAlgCat.of k k :=
      CommAlgCat.ofHom ((⟨PowerSeries.constantCoeff, fun r => by simp⟩ : k⟦X⟧ →ₐ[k] k).comp
        e.toAlgHom)
    obtain ⟨σ₀, p₀, hp₀⟩ := σ.exists_lift q
    have h₀ : σ₀.toBunPoint.algebra = CommAlgCat.of k k :=
      IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) q p₀
    exact _root_.MainEquivalence.exists_hom_of_isIrreducible hGd e e' e'' m n hm hn
      (h₀ ▸ Function.bijective_id : Function.Bijective (algebraMap k σ₀.toBunPoint.algebra)) p₀
      (hA.of_hom (p ≫ p₀))

end SatakeTheory.MainEquivalence

end
