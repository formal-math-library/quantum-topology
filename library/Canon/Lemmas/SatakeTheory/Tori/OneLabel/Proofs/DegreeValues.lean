import Canon.LanglandsStatement.RootedCrossChain
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DegreePosition
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.PositionValues

/-!
# The values of a simple sheaf of a torus at modifications of given degrees

Let a sheaf on the local Hecke space of a torus be the simple perverse one of a cocharacter at all
rational points of the curve.  At a rational modification on the curve, restricted to the disc, it
has cohomology in degree zero as soon as the difference of the degrees of the two bundles is that
of the cocharacter.

## Main results

* `SatakeTheory.Tori.not_homologyVanishes_of_degrees`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits SSet InfinityCat DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral SatakeTheory.HeckeKernel
open AlgebraicGeometry.SchemeTorsor

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}

/-- **The value of a simple sheaf at a rational modification** whose degrees differ by the
cocharacter is not zero in degree zero. -/
theorem not_homologyVanishes_of_degrees (hH : HopfAlgebra.IsReductive k H)
    (hT : Function.Injective P.torus) {s : colourSpace k H X 0 ⟶ moduleFamily k}
    {hs : IsCorrespondenceSection _ (pullback.snd _ _) (moduleFamilyProj k) _ s}
    (hS : ∀ x, IsSimpleOfWeightAt P ⟨_, s, hs⟩ rfl x l) {w : (colourSpace k H X 0) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    (hw : algebrasOf ((colourSpacePoints k H X 0).app _ w) = algebraVertex R)
    {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {B : RootedColourChain.{u, u + 1} k H X}
    (hB : B.point = colourSpaceChain w) (e : k ≃ₐ[k] B.point.chain.algebra)
    (hh : (FactorisationOperation.colour B.point.chain.operation).isHecke = true)
    (x : CrossChain A B.colourChain)
    [IsReduced (testScheme A.algebra).left] [Subsingleton (testScheme A.algebra).left]
    {c₀ c₁ : GlobalCut A.operation}
    (h₀ : c₀.1 ≤ x.operation.lift
      (B.colourChain.node ((ChainPoint.startNode hh).around Set.univ)))
    (h₁ : c₁.1 ≤ x.operation.lift
      (B.colourChain.node ((ChainPoint.endNode hh).around Set.univ)))
    {r : ℕ} (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {n d : Fin r → ℤ}
    (hn : ∀ i, P.cocharacterHom l (coordinate f i (.single 1 1)) = AddMonoidAlgebra.single (n i) 1)
    (hd : ∀ i, HasFibreDegree (characterTorsor (coordinate f i) (cutWhole A c₀)).characterLine
      (d i + n i))
    (hd' : ∀ i, HasFibreDegree (characterTorsor (coordinate f i) (cutWhole A c₁)).characterLine
      (d i)) : ¬ ∀ a, ((tupleOf (s.app _ w)).obj a).toDGModule.HomologyVanishes 0 := by
  obtain ⟨τ, D, hD⟩ := B
  dsimp only at hB
  subst hB
  obtain ⟨y, rfl⟩ := exists_grassmannianParts_eq hH w e
  have hy : colourSpaceChain ((grassmannianParts k H X 0).app _ y) =
      (ClassicalPrestack.classicalPointAt y).obj.point :=
    congrArg (fun c : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 0 => c.obj 0)
      (grassmannianParts_chains y)
  generalize colourSpaceChain ((grassmannianParts k H X 0).app _ y) = D at hy hD e hh x h₀ h₁
  subst hy
  let C := ClassicalPrestack.classicalPointAt y
  have hC : HasPositionShape C.obj P l :=
    hasPositionShape_of_degrees (C := C.obj) x h₀ h₁ f hT e hn hd hd'
  have := LanglandsTheory.subsingleton_label C.obj
  let x₀ : testScheme (CommAlgCat.of k k) ⟶ X :=
    testHom (CommAlgCat.ofHom (e.symm : _ →ₐ[k] k)) ≫ C.obj.point.chain.points 0
  have hx : RootedGrassmannianPoint.IsAt x₀ C := fun i => by
    have he : CommAlgCat.ofHom (e.symm : _ →ₐ[k] k) ≫
        CommAlgCat.ofHom (Algebra.ofId k C.obj.point.chain.algebra) = 𝟙 _ :=
      CommAlgCat.hom_ext (AlgHom.ext fun a => (e.commutes (e.symm a)).symm.trans
        (e.apply_symm_apply a))
    rw [← Category.assoc, ← PuncturedDiscData.testHom_comp, he, PuncturedDiscData.testHom_id,
      Category.id_comp, Subsingleton.elim i 0]
  have h := not_homologyVanishes_of_hasPositionShape hH hT (hS x₀) hR
    ((grassmannianParts_algebra y).symm.trans hw) hx hC
  rwa [← tupleOf_sectionValue, sectionValue_grassmannianRestriction] at h

end SatakeTheory.Tori

end
