import Canon.Lemmas.MainEquivalence.Action.Proofs.LinearLanglands
import Canon.Lemmas.MainEquivalence.ConstantRank.FiniteFrom
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.LanglandsFamilies
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.IrreducibleCharts
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.NoCodirection
import Canon.Lemmas.MainEquivalence.Separated.Proofs.PointFunctions
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.LeftAdjointDegrees
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.VacuumMaps

/-!
# Families of irreducible local systems

Let `A` be an irreducible bundle with connection over a smooth algebra, for a semisimple dual group.
The left adjoint of a Langlands functor takes the sheaf of `A` to a half-twisted crystal whose
covectors are nilpotent.  So the maps to it from the vacuum object are sums of finitely many ones,
moved by the functions on the base.

## Main results

* `SatakeTheory.MainEquivalence.isFiniteFrom_of_isIrreducible`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry LanglandsStatement
  ClassicalLanglands HopfAlgebra DerivedGeometry.Prestack
open SatakeTheory.CoarseFunctor hiding unitObject

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] [LieAlgebra.IsKilling k (PointDerivation k Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules}
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}
  {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
  [Algebra.Smooth k A.toBunPoint.algebra]
  {Q : StableHomotopy (isStableCategory_qcoh (pointSlice (localSystems X BG)
      (localSystemPoint f A).pt)) ⥤ StableHomotopy (isStableCategory_qcoh (localSystems X BG))}

/-- **Families of irreducible local systems**: the maps from the vacuum object to the value at such
a family are sums of finitely many ones, moved by functions. -/
theorem isFiniteFrom_of_isIrreducible
    (hθ : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd) (hdual : P.IsDual Pd)
    (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) (hcoeff : IsVacuumCoefficient P θ coeff)
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c) (hf : IsLocalSystemDictionary η f)
    (hA : A.IsIrreducible) (adjQ : hoPull (localSystemMap f A) ⊣ Q) (i : ℤ) :
    IsFiniteFrom (Q ⋙ e) ((e.obj (hoObj (structureSheaf (localSystems X BG))))⟦i⟧)
      (CoarseFunctor.unitObject (pointSlice (localSystems X BG) (localSystemPoint f A).pt)) := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  let U := CoarseFunctor.unitObject (pointSlice (localSystems X BG) (localSystemPoint f A).pt)
  obtain ⟨ψ⟩ : Nonempty (A.toBunPoint.algebra ≃ₐ[k] End U) :=
    exists_algEquiv_end (localSystemPoint f A)
  have := adjQ.right_adjoint_additive
  have := CategoryTheory.Adjunction.linear_rightAdjoint (R := k) adjQ
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := adj.left_adjoint_additive
  have := linear_leftAdjoint_of_hasLanglandsLaws hG hGd hη hL hS hc' adj
  have : (e ⋙ ofHalfTwisted L).Linear k := inferInstance
  let β : A.toBunPoint.algebra →ₐ[k] End ((ofHalfTwisted L).obj (e.obj (Q.obj U))) :=
    ((Q ⋙ e ⋙ ofHalfTwisted L).mapEndAlgHom U).comp ψ.toAlgHom
  let α : A.toBunPoint.algebra →+* End (e.obj (Q.obj U)) :=
    (((Q ⋙ e).mapEndAlgHom (k := k) U).comp ψ.toAlgHom).toRingHom
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base (localSystems X BG)
  have : IsNoetherianRing A.toBunPoint.algebra := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨d, hd⟩ := exists_forall_le_of_connectiveHo hθ hG hGd hdual hη hL hS hcoeff hc hc' adj
  have hβ := hasNoCodirection_of_family (β := β) hG hGd hη hL hS hc hc' adj
    (x := pointSlice.identityPoint (localSystems X BG) (localSystemPoint f A).pt)
    (HomInitial.isStronglyInitial_identity _) adjQ fun g => ⟨ψ.symm g, by
      change (ofHalfTwisted L).map (e.map (Q.map (ψ (ψ.symm g)))) = _
      rw [ψ.apply_symm_apply]⟩
  obtain ⟨s, hs⟩ := exists_finset_of_isNilpotentAt hc hc' adj hθ hG hGd hη hcoeff α β
    (fun _ => rfl)
    (hasFiniteCharts_of_isIrreducible hG hGd hη hf hA hc adj hd adjQ ψ β fun _ => rfl)
    (fun _ hE _ hξ _ _ ht => isNilpotentAt_of_hasNoCodirection hG hGd hdual hη hS hβ ht hE hξ) i
  refine ⟨s, hs ▸ congrArg AddSubgroup.closure (Set.ext fun g => ?_)⟩
  exact ⟨fun ⟨a, ha, t, ht⟩ => ⟨a, ha, ψ.symm t, ht.trans (by
    change _ = a ≫ e.map (Q.map (ψ (ψ.symm t)))
    rw [ψ.apply_symm_apply]
    rfl)⟩, fun ⟨a, ha, t, ht⟩ => ⟨a, ha, ψ t, ht⟩⟩

end SatakeTheory.MainEquivalence

end
