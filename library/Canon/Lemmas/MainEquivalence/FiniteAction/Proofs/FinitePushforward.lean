import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.PointwiseCounit
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueAlongEdge
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueHomologyExact
import Canon.Lemmas.DerivedGeometry.ProperPushforward.SheafRing
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.FiniteValues

/-!
# Finitely generated homology of affine pushforwards

If the pushforward of the structure sheaf along an affine map has finitely generated homology in
degree zero at a dg point, then the ring of the fibre is finite over the ring of the point.  So the
pushforward of a sheaf has finitely generated homology at the point as soon as the sheaf has it over
the point.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 2.2.

## Main results

* `DerivedGeometry.Prestack.finite_counitHomologyIn`: affine pushforwards.
* `DerivedGeometry.Prestack.isCoherent_valueTuple_iff`: coherent values of a sheaf.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace RingModule

variable {M N : RingModule k} (g : M ⟶ N)

/-- A map of rings is finite if a semilinear map over it is onto from a finitely generated module to
a free module of rank one. -/
theorem finite_ring (hg : Function.Surjective g.map) {n : N.module}
    (hn : Function.Bijective fun r : N.ring => r • n) (hM : Module.Finite M.ring M.module) :
    g.ring.hom.toRingHom.Finite := by
  let := g.ring.hom.toRingHom.toAlgebra
  let := Module.compHom N.module g.ring.hom.toRingHom
  have : Module.Finite M.ring N.module := Module.Finite.of_surjective
    ({ toFun := g.map, map_add' := map_add g.map, map_smul' := g.map_smul } :
      M.module →ₗ[M.ring] N.module) hg
  exact Module.Finite.equiv (LinearEquiv.ofBijective
    ({ toFun := fun r => r • n, map_add' := fun a b => add_smul a b n,
       map_smul' := fun a b => mul_smul (g.ring.hom a) b n } : N.ring →ₗ[M.ring] N.module) hn).symm

end RingModule

namespace Prestack

variable {k : Type u} [Field k] [CharZero k] {W Z : Prestack k} (π : W ⟶ Z)

attribute [local instance] DivisionRing.toRatAlgebra

/-- Let the pushforward of the structure sheaf along an affine map have finitely generated homology
in degree zero at a point.  Then the pushforward of a sheaf is finitely generated there as soon as
the sheaf is so at the point above. -/
theorem finite_counitHomologyIn (hπ : leftFibrations (dgPointsMap π))
    (haff : IsAffineMorphism (dgPointsMap π))
    {hZ : Quasicategory (QCoh Z : SSet.{u + 1})} {hW : Quasicategory (QCoh W : SSet.{u + 1})}
    {G : (⟨_, hW⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hZ⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback π)) G)
    {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    {w : (Limits.pullback (dgPointsMap π) (altSlice.forget (SSet.const z : Δ[0] ⟶ _))) _⦋0⦌}
    (hw : IsStronglyInitial w)
    (hO : Module.Finite
      ((sheafHomologyIn 0 Z).obj (HomotopyCategory.mk z,
        (HoCat.functor G).obj (HomotopyCategory.mk (structureSheaf W)))).ring
      ((sheafHomologyIn 0 Z).obj (HomotopyCategory.mk z,
        (HoCat.functor G).obj (HomotopyCategory.mk (structureSheaf W)))).module)
    (n : ℤ) (M : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory)
    (hM : Module.Finite
      ((sheafHomologyIn n W).obj (HomotopyCategory.mk ((Limits.pullback.fst (dgPointsMap π)
        (altSlice.forget _)).app _ w), M)).ring
      ((sheafHomologyIn n W).obj (HomotopyCategory.mk ((Limits.pullback.fst (dgPointsMap π)
        (altSlice.forget _)).app _ w), M)).module) :
    Module.Finite
      ((sheafHomologyIn n Z).obj (HomotopyCategory.mk z, (HoCat.functor G).obj M)).ring
      ((sheafHomologyIn n Z).obj (HomotopyCategory.mk z, (HoCat.functor G).obj M)).module := by
  let x := (Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ w
  let ε := counitTransformation π adj
  let c := sliceArrow π w
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Z).app _ z)
  obtain ⟨S, hS⟩ := exists_algebraVertex_eq ((dgPoints.algebra W).app _ x)
  have hS' : (dgPoints.algebra Z).app _ ((dgPointsMap π).app _ x) = algebraVertex S :=
    (congrArg (fun f => f.app (op ⦋0⦌) x) (algebra_eq_dgPointsMap_comp π rfl)).symm.trans hS.symm
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((c.map (dgPoints.algebra Z)).ofEq hR.symm hS')
  let ψ := CommDGAlgCat.homologyZeroMap φ
  let g (m : ℤ) (N) := (counitHomologyIn π (HoCat.functor G) ε m (sliceHom π w)).app N
  have key (m : ℤ) (N) : ((sheafRingEquiv m hS.symm N).toRingHom.comp
      (g m N).ring.hom.toRingHom).Finite ↔ ψ.Finite := by
    have h : (sheafRingEquiv m hS.symm N).toRingHom.comp (g m N).ring.hom.toRingHom =
        ψ.comp (sheafRingEquiv m hR.symm ((HoCat.functor G).obj N)).toRingHom :=
      RingHom.ext fun r => sheafRingEquiv_counitHomologyIn m π (HoCat.functor G) ε c φ hR.symm
        hS.symm hS' hφ.symm N r
    rw [h]
    exact ⟨.of_comp_finite, fun h => h.comp (.of_surjective _ (RingEquiv.surjective _))⟩
  have h₀ := (key 0 (HomotopyCategory.mk (structureSheaf W))).1 (RingHom.Finite.comp
    (.of_surjective _ (RingEquiv.surjective _)) (RingModule.finite_ring _
      (bijective_counitHomologyIn π hπ haff adj hw 0 _).2 (bijective_smul_structureOne W x) hO))
  have h₁ := (key n M).2 h₀
  have h₂ : (g n M).ring.hom.toRingHom = (sheafRingEquiv n hS.symm M).symm.toRingHom.comp
      ((sheafRingEquiv n hS.symm M).toRingHom.comp (g n M).ring.hom.toRingHom) :=
    RingHom.ext fun r => ((sheafRingEquiv n hS.symm M).symm_apply_apply _).symm
  have h₃ : (g n M).ring.hom.toRingHom.Finite :=
    h₂ ▸ RingHom.Finite.comp (.of_surjective _ (RingEquiv.surjective _)) h₁
  exact RingModule.finite_of_bijective (g n M) (bijective_counitHomologyIn π hπ haff adj hw n M)
    h₃ hM

/-- The value of a sheaf at a dg point is coherent if the homology of the sheaf there is bounded and
finitely generated. -/
theorem isCoherent_valueTuple_iff {Y : Prestack k} {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} :
    (∀ a, ((valueTuple Y F y).obj a).toDGModule.IsCoherent) ↔
      (∃ l m : ℤ, ∀ n, n < l ∨ m < n → Subsingleton ((sheafHomologyIn n Y).obj
        (HomotopyCategory.mk y, HomotopyCategory.mk F)).module) ∧
      ∀ n, Module.Finite
        ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, HomotopyCategory.mk F)).ring
        ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, HomotopyCategory.mk F)).module := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y)
  let M := moduleOf R ((pointValue hR.symm).app _ F)
  have e (n : ℤ) : (sheafHomologyIn n Y).obj (HomotopyCategory.mk y, HomotopyCategory.mk F) =
      (⟨R, M⟩ : SemifreePair k).ringHomologyIn n :=
    congrArg (fun P : SemifreePair k => P.ringHomologyIn n) (ofVertex_qcohSingle hR.symm F)
  let Φ (T : ℤ → RingModule k) : Prop := (∃ l m : ℤ, ∀ n, n < l ∨ m < n →
    Subsingleton (T n).module) ∧ ∀ n, Module.Finite (T n).ring (T n).module
  refine Iff.trans ?_ (congrArg Φ (funext e)).symm.to_iff
  rw [valueTuple_eq_pointValue hR.symm F]
  refine ⟨fun h => ?_, fun h _ => ?_⟩
  · obtain ⟨⟨l, m, hb⟩, hf⟩ := h (0 : Fin 1)
    exact ⟨⟨l, m, fun n hn => (DGModule.homologyVanishes_iff_subsingleton n).1 (hb n hn)⟩,
      fun n => (DGModule.hasFiniteHomology_iff_finite n).1 (hf n)⟩
  · obtain ⟨⟨l, m, hb⟩, hf⟩ := h
    exact ⟨⟨l, m, fun n hn => (DGModule.homologyVanishes_iff_subsingleton n).2 (hb n hn)⟩,
      fun n => (DGModule.hasFiniteHomology_iff_finite n).2 (hf n)⟩

end Prestack

end DerivedGeometry

end
