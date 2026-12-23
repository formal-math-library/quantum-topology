import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothDescent.DGPointRing
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.ConstantVertex
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.ShiftEvaluation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.GeneratedComponents

/-!
# Classes to the ground field and values of sections

The model of `k ⊕ V[1]` has `π₀ = k`, so classes from it to the ground field are all equal.

## Main results

* `LanglandsSpectral.edgeClass_to_constant_eq`, `LanglandsSpectral.exists_quotient_iso_constant`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack CommDGAlgCat DGQuotient
  SquareZeroIdeals
open SSet (hoObj edgeClass leftFibrations overFibreMap)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {V : Type u} [AddCommGroup V] [Module k V]
  [Module kᵐᵒᵖ V] [IsCentralScalar k V]

/-- The structure map reaches all of the ring of a dg point whose `H₀` injects into `k`. -/
theorem surjective_algebraMap_pointRing {Y : Prestack k}
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] CommAlgCat.of k k}
    (hθ : Function.Injective θ) :
    Function.Surjective (algebraMap k
      (pointRing (animatedAlgebras.piZero k) Y.proj w.1.1)) := fun z => by
  obtain ⟨y, rfl⟩ := (dgPoints.pointRingEquiv w).surjective z
  refine ⟨θ y, ?_⟩
  refine ((dgPoints.pointRingEquiv w).commutes _).symm.trans
    (congrArg (dgPoints.pointRingEquiv w) (hθ ?_))
  exact θ.commutes _

omit [CharZero k] in
/-- Classes to the constant algebra `k` from an algebra with `π₀` spanned by `1` are equal. -/
theorem edgeClass_to_constant_eq {a : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    (ha : Function.Surjective (algebraMap k
      (pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k : SSet.{u + 1})) a)))
    (c c' : hoObj a ⟶ hoObj (constantVertex (CommAlgCat.of k k))) : c = c' := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq c
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq c'
  refine edgeClass_eq_of_piZero rfl e e' (CommAlgCat.hom_ext (AlgHom.ext fun z => ?_))
  obtain ⟨r, rfl⟩ := ha z
  exact (AlgHom.commutes _ r).trans (AlgHom.commutes _ r).symm

variable (V) in
/-- The discrete corner is isomorphic to the constant algebra `k`. -/
theorem exists_quotient_iso_constant : ∃ j : hoObj
    (resolvedPoint (commQuotient (splitSquareZero k k V 1).isDGIdeal_ann)) ⟶
      hoObj (constantVertex (CommAlgCat.of k k)), IsIso j := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨ψ, -, hψ⟩ := exists_discreteModels k
  obtain ⟨i, hi, -⟩ := hψ (CommAlgCat.of k k) (B := CommDGAlgCat.ofAlgebra k k) (𝟙 _)
    (fun i hi => (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_mem_degreeZeroDeg hi.ne ha)
    Function.bijective_id
  have hb := quotientAugment_bijective k k V 1
  obtain ⟨h, h₁, h₂⟩ := exists_inv_resolvedClass
    (fun i hi => splitSquareZero_quotient_discrete k k V 1 i hi.ne)
    (fun i hi => (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_mem_degreeZeroDeg hi.ne ha)
    (quotientAugment k k V 1) hb.2 fun a ha _ => ⟨0, map_zero _, by
      rw [hb.1 (ha.trans (map_zero _).symm), map_zero]⟩
  obtain ⟨j, hj⟩ := exists_iso_discreteVertex (constantVertex (CommAlgCat.of k k)) rfl
  have hj' : IsIso (edgeClass j) := (isInvertibleEdge_iff_isIso_class j).1 hj
  have hi' : IsIso (edgeClass i) := (isInvertibleEdge_iff_isIso_class i).1 hi
  have : IsIso (resolvedClass (quotientAugment k k V 1)) := ⟨h, h₁, h₂⟩
  exact ⟨(asIso (resolvedClass (quotientAugment k k V 1)) ≪≫ (@asIso _ _ _ _ _ hi').symm ≪≫
    (@asIso _ _ _ _ _ hj').symm).hom, Iso.isIso_hom _⟩

variable {Y : Prestack k} (γ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Y.obj)

/-- The value of a section at the constant algebra `k`. -/
abbrev groundValue : Y.points _⦋0⦌ :=
  γ.left.app (op ⦋0⦌) (constantVertex (CommAlgCat.of k k))

omit [CharZero k] in
/-- The image of the value of a section in the fibre. -/
theorem fst_app_sectionValue (v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    (pullback.fst _ _ : _ ⟶ Y.points).app _ (LanglandsSpectral.sectionValue γ v) =
    γ.left.app (op ⦋0⦌) v :=
  (fst_app_overFibreMap γ (identityFibrePoint v)).trans (congrArg (γ.left.app (op ⦋0⦌))
    (hom_app_fst (W := Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))) (identityFibrePoint v)))

end SatakeTheory.RankOne.LanglandsSpectral

end
