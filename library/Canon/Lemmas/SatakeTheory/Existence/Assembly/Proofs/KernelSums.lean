import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.KernelAlgebra
import Canon.Lemmas.SatakeTheory.Existence.Invariants.OneSummand
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.TrivialAction
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UnitAction
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.TrivialTorsor
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.UnitValue
import Canon.Lemmas.SatakeTheory.Existence.Representations.SmallSimpleClass
import Canon.Lemmas.SatakeTheory.Existence.Representations.TrivialSums

/-!
# The kernel on the trivial bundles

Let `r` send representations to their sheaves on the spectral space over one label, and let `S` be a
monoidal functor to the crystals on the local Hecke space.  On the trivial bundles the kernel of the
two functors is a sum of values of `S`, as a trivial representation is a sum of trivial lines.

## Main results

* `SatakeTheory.exists_isFiberSum_toChains_kernelFunctor`: the values of the functor of two variables.
* `SatakeTheory.exists_isFiberSum_toChains`: the algebra of the kernel.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack AlgebraicGeometry LanglandsStatement LanglandsSpectral LanglandsTheory
  TensorCat
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open scoped CategoryTheory.Prod

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {W : Prestack k} (τ : PointwiseTensor (moduleFamilyProj k))
  {A : Type u} [CommRing A] [HopfAlgebra k A] {η : classifyingPoints k A ⟶ W.obj}
  (S : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))))
  {r : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}
  (hη : IsClassifyingStack k A η)
  (hr : ∀ V, ∃ O, r.toFunctor.obj V = HomotopyCategory.mk O ∧
    IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O)
  [PreservesFiniteCoproducts r.toFiber]

include hη hr in
/-- **Products with a trivial representation** are sums of copies. -/
theorem exists_isFiberSum_actionFunctor_trivialRep (M : Type u) [AddCommGroup M] [Module k M]
    [Module.Finite k M] {D : Type*} [Category* D] [MonoidalCategory D]
    (G : OneLabelFunctor D (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))) (V : D) :
    ∃ i : Fin (Module.finrank k M) → (G.toFunctor.obj V ⟶
        (actionFunctor hH W τ r G).toFunctor.obj (FDComod.trivialRep A M, V)),
      (∀ l, (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1))
        (i l)) ∧
      IsFiberSum (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) (steps 1) i := by
  have := preservesFiniteCoproducts_actionFunctor_left hH W τ r G inferInstance V
  have hs := isFiberSum_of_preservesFiniteCoproducts
    (F := Prod.sectL _ V ⋙ (actionFunctor hH W τ r G).toFiber) _
    (FDComod.isColimitTrivialRep A (Module.finBasis k M))
  have : Quasicategory (sheafFamily (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W)) := quasicategory_spaceSheaves W
  obtain ⟨O, hO, e, he⟩ := exists_iso_structureSheaf hη hr (Iso.refl (𝟙_ (FDComod.{u, u} k A)))
  obtain ⟨θ, hθ⟩ := IsStructureSheaf.exists_iso_actionFunctor hH τ (G := G) (V := (𝟙_ _, V)) hO e he
  have hm (l) := (actionFunctor hH W τ r G).isHomLift_map
    ((FDComod.toTrivialRep (k := k) A (Module.finBasis k M l)) ×ₘ 𝟙 V)
  refine ⟨fun l => θ.inv ≫ (actionFunctor hH W τ r G).toFunctor.map
    ((FDComod.toTrivialRep (k := k) A (Module.finBasis k M l)) ×ₘ 𝟙 V),
    fun l => isHomLift_comp_id inferInstance (hm l), ?_⟩
  exact hs.of_iso (fun _ => θ) (Iso.refl _) (fun _ => hθ) (IsHomLift.id
    ((actionFunctor hH W τ r G).obj_toFunctor _)) fun l =>
      (θ.hom_inv_id_assoc _).trans (Category.comp_id _).symm

variable [RightRigidCategory (FDComod.{u, u} k A)] {π : Prestack.point k ⟶ W}
  (hπ : ForgetsAction η π)

include hη hr hπ in
/-- **The kernel on the trivial bundles** is a sum of values of the functor to the crystals. -/
theorem exists_isFiberSum_toChains_kernelFunctor (U V : FDComod.{u, u} k A) :
    ∃ (n : ℕ) (i : Fin n → (S.toFunctor.obj V ⟶
        (toChainsHo k H X π).obj ((kernelFunctor hH W S τ r).toFunctor.obj (op U, V)))),
      (∀ l, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) (i l)) ∧
      IsFiberSum (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))) (steps 1) i := by
  let U' := (opRightDualFunctor (FDComod.{u, u} k A)).obj (op U)
  let G := middleFunctor hH W S
  obtain ⟨O, e, hO⟩ := hr U'
  obtain ⟨O', e', hO'⟩ := hr (FDComod.trivialRep A U'.carrier)
  obtain ⟨θ, hθ⟩ := exists_iso_toChains_actionFunctor π τ hH G hη (hπ U') hO hO'
    (F := r.precomp (hasTuples_spectralSheaves X W) (opRightDualFunctor _)) (Z := op U) e e' V
  obtain ⟨i, hi, hs⟩ := exists_isFiberSum_actionFunctor_trivialRep hH τ hη hr U'.carrier G V
  have hs' := isFiberSum_toChainsHo π hH ((actionFunctor hH W τ r G).obj_toFunctor _) hi hs
  have hV := toChainsHo_middleFunctor π hH S V
  let Q := indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
  have h₁ : Q.IsHomLift (𝟙 (steps 1)) (eqToIso hV).hom :=
    IsHomLift.eqToHom_codomain_lift_id hV (S.obj_toFunctor V)
  have h₂ : Q.IsHomLift (𝟙 (steps 1)) (eqToIso hV).inv := inferInstance
  have h₃ : Q.IsHomLift (𝟙 (steps 1)) θ.inv := inferInstance
  refine ⟨_, fun l => (eqToIso hV).inv ≫ (toChainsHo k H X π).map (i l) ≫ θ.inv, fun l =>
    isHomLift_comp_id h₂ (isHomLift_comp_id (isHomLift_toChainsHo π (hi l)) h₃), ?_⟩
  exact hs'.of_iso (fun _ => eqToIso hV) θ.symm (fun _ => h₁) h₃ fun l =>
    (eqToIso hV).hom_inv_id_assoc _

include hη hr hπ in
/-- **The algebra of the kernel on the trivial bundles** is a sum of values of the functor to the
crystals. -/
theorem exists_isFiberSum_toChains
    {𝒜 : StepAlgebra (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))}
    {ι : ∀ U, (kernelFunctor hH W S τ r).toFunctor.obj (op U, U) ⟶ 𝒜.obj}
    (h : (kernelFunctor hH W S τ r).IsCoendAlgebra
      (fun a : SimpleClass (FDComod.{u, u} k A) => a.out) 𝒜 ι) :
    ∃ (Λ : Type u) (V : Λ → FDComod.{u, u} k A)
      (κ : ∀ l, S.toFunctor.obj (V l) ⟶ (toChainsHo k H X π).obj 𝒜.obj),
      (∀ l, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) (κ l)) ∧
      IsFiberSum (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))) (steps 1) κ := by
  choose n i hi hs using fun a : SimpleClass (FDComod.{u, u} k A) =>
    exists_isFiberSum_toChains_kernelFunctor hH τ S hη hr hπ a.out a.out
  have hK := IsHomLift.codomain_eq (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))
    convolvePair 𝒜.mul
  have h₀ := (h.keepsSums.isSumOver hK fun a => h.isHomLift a.out).isFiberSum
  have hι := isFiberSum_toChainsHo π hH (u := fun a : SimpleClass (FDComod.{u, u} k A) => ι a.out)
    hK (fun a => h.isHomLift a.out) h₀
  let e := (equivShrink.{u} (Σ a, Fin (n a))).symm
  exact ⟨_, fun l => (e l).1.out, _, fun l => isHomLift_comp_id (hi (e l).1 (e l).2)
    (isHomLift_toChainsHo π (h.isHomLift (e l).1.out)),
      (hι.sigma (fun a => isHomLift_toChainsHo π (h.isHomLift a.out)) hs).comp_equiv e⟩

end SatakeTheory

end
