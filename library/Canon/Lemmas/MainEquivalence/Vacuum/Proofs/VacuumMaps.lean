import Canon.Lemmas.MainEquivalence.Action.Proofs.GlobalSections
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.FiniteVacuum

/-!
# Maps from the vacuum object to a family of crystals

The left adjoint of a Langlands functor takes the structure sheaf to the vacuum object. The maps
from its translates to a half-twisted crystal are the vacuum coefficient of the crystal. So they are
finitely generated over an algebra that acts, if the crystal is finite on charts and has nilpotent
covectors.

## Main results

* `SatakeTheory.MainEquivalence.exists_addEquiv_coeff`: maps from the vacuum object.
* `SatakeTheory.MainEquivalence.exists_finset_of_isNilpotentAt`: finite generation.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  LanglandsStatement LanglandsTheory ClassicalLanglands HopfAlgebra DerivedGeometry.Prestack
open SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.Joint (HasFiniteCharts)
open DerivedGeometry.ClassicalPrestack (Covector)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)

include hc hc' adj

/-- **Maps from translates of the vacuum object** are the vacuum coefficient, naturally. -/
theorem exists_addEquiv_coeff (hLS : (localSystems X BG).IsPerfectArtinStack)
    (i : ℤ) : ∃ θ : ∀ N, ((e.obj (unitObject (localSystems X BG)))⟦i⟧ ⟶ N) ≃+
        (unitObject (point k) ⟶ (StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh (point k)) coeff).obj (N⟦-i⟧)),
      ∀ {N N'} (f : N ⟶ N') (x), θ N' (x ≫ f) = θ N x ≫
        (StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh (point k)) coeff).map (f⟦-i⟧' ) := by
  obtain ⟨Γ, -, ⟨adjΓ⟩, h⟩ := exists_areNaturallyEquivalent_sections hLS hc'
  obtain ⟨j⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh _) h
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh (localSystems X BG))] at j
  let Z := StableHomotopy (isStableCategory_halfTwisted L)
  let a := ((adjΓ.comp adj).ofNatIsoRight j.symm).comp (shiftEquiv Z i).toAdjunction
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have : e.Additive := adj.left_adjoint_additive
  have : ((hoPull (toPoint (localSystems X BG)) ⋙ e) ⋙ (shiftEquiv Z i).functor).Additive :=
    inferInstanceAs ((hoPull (toPoint (localSystems X BG)) ⋙ e) ⋙ shiftFunctor Z i).Additive
  rw [← hoPull_obj_unitObject (toPoint (localSystems X BG))]
  exact ⟨fun N => a.homAddEquiv _ N, fun f x => a.homEquiv_naturality_right x f⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {θ : X.left.Modules}
  {P : HopfAlgebra.Pinning k H Λ}

/-- **Maps from the vacuum object to a family of crystals** with nilpotent covectors are finitely
generated over the algebra. -/
theorem exists_finset_of_isNilpotentAt
    (hθ : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
    {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    {N : StableHomotopy (isStableCategory_halfTwisted L)} (α : A →+* End N)
    (β : A →ₐ[k] End ((ofHalfTwisted L).obj N)) (hβ : ∀ a, β a = (ofHalfTwisted L).map (α a))
    (hN : HasFiniteCharts β)
    (hnil : ∀ (E : BunPoint X (hopfGroup k H)) (_ : IsField E.algebra)
      (ξ : Covector (X := bunStack X (hopfGroup k H)) E), IsCovectorOf β ξ →
      ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
        (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t),
          IsNilpotentAt ht ξ) (i : ℤ) :
    ∃ s : Finset ((e.obj (hoObj (structureSheaf (localSystems X BG))))⟦i⟧ ⟶ N),
      AddSubgroup.closure {g | ∃ f ∈ s, ∃ a : A, g = f ≫ α a} = ⊤ := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨M, _, φ, hφ⟩ := exists_finite_coeff hθ hG hcoeff hN hβ hnil (-i)
  obtain ⟨ψ, hψ⟩ := exists_addEquiv_coeff hc hc' adj
    (LanglandsSpectral.isPerfectArtinStack_localSystems hGd hη) i
  exact exists_finset_closure_eq_top ((ψ N).trans φ) (α := fun a f => f ≫ α a) fun a f =>
    (congrArg φ (hψ (α a) f)).trans (hφ a (ψ N f))

end SatakeTheory.MainEquivalence

end
