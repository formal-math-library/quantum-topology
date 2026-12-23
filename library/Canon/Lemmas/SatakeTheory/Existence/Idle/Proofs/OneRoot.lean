import Canon.Lemmas.SatakeTheory.Existence.Idle.OneRun
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.RunRoots

/-!
# Chains with roots over an operation with one run

## Main results

* `SatakeTheory.bijective_map_toGerbe`, `SatakeTheory.reachesPoints_toGerbe`: they are the chains with a
  square root of the relative determinant of the run.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.BunPicard LanglandsTheory.Hecke
open scoped TensorProduct

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)
  {ρ : FactorisationOperation.{u + 1}} {E : RootSet ρ} (hE : ∀ E', E' = E)

omit [Algebra.FiniteType k H] in
/-- Runs of a chain over an operation with one run are this run. -/
theorem eq_runAt_of_one_run {E : RootSet ρ} (hE : ∀ E', E' = E) (c : ChainFibre k H X ρ)
    (D : RootSet c.1.operation) : D = runAt c E := by
  obtain ⟨c, rfl⟩ := c
  exact hE D

include hE in
/-- **Morphisms of chains with roots over an operation with one run** are those of chains with a
root of the run. -/
theorem bijective_map_toGerbe (w w' : RootedFibre k H X ρ) : Function.Bijective
    (((runRoots hinv hpush hR hR' hC hC' (ρ := ρ)).toGerbe E).map : (w ⟶ w') → _) := by
  refine ⟨fun φ φ' h => Subtype.ext ?_, fun m => ?_⟩
  · have h₁ : forgetMap φ = forgetMap φ' := congrArg SquareRootPoint.Hom.point h
    have h₂ : ∀ x, φ.1.root (isComap_runAt (forgetMap φ) E) x =
        φ'.1.root (isComap_runAt (forgetMap φ') E) x := fun x =>
      DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root h) x
    refine RootedChainPoint.Hom.ext' (congrArg Subtype.val h₁) fun {D' E'} i i' x => ?_
    obtain rfl := eq_runAt_of_one_run hE (forgetObj w') E'
    obtain rfl := i.eq_comap.trans (isComap_runAt (forgetMap φ) E).eq_comap.symm
    exact h₂ x
  · let n : forgetObj w ⟶ forgetObj w' := SquareRootPoint.Hom.point m
    let r : w.1.root (runAt (forgetObj w) E) →ₛₗ[(ChainPoint.Hom.map n.1).hom.toRingHom]
        w'.1.root (runAt (forgetObj w') E) :=
      { SquareRootPoint.Hom.root m with map_smul' := SquareRootPoint.Hom.root_smul m }
    have hm : ∀ x y, w'.1.square (runAt (forgetObj w') E) (r x ⊗ₜ r y) =
        runPush hpush n.1 (isComap_runAt n E) (w.1.square (runAt (forgetObj w) E) (x ⊗ₜ y)) :=
      fun x y => (SquareRootPoint.Hom.map_square m x y).symm
    obtain ⟨χ, hχ, hr⟩ := exists_hom_of_one_run hinv hpush (A := w.1) (B := w'.1) n.1
      (fun D => eq_runAt_of_one_run hE (forgetObj w') D) (isComap_runAt n E) r hm
    refine ⟨⟨χ, IsHomLift.of_fac' _ _ _ w.2 w'.2 ?_⟩, SquareRootPoint.Hom.ext ?_ ?_⟩
    · have := n.2
      exact (congrArg ChainPoint.Hom.operation hχ).trans
        (IsHomLift.fac' (chainBase k H X ⋙ CategoryTheory.Prod.fst _ _) (𝟙 ρ) n.1)
    · exact Subtype.ext hχ
    · exact AddMonoidHom.ext fun x => hr _ x

include hE hinv in
/-- A root of the run of a chain, given by a pairing, is that of a chain with roots. -/
theorem exists_rooted_of_pairing (c : ChainFibre k H X ρ) (N : ModuleCat.{u} c.1.algebra)
    (hN : Module.Invertible c.1.algebra N)
    (s : N →ₗ[c.1.algebra] N →ₗ[c.1.algebra] c.1.RunDet (runAt c E))
    (hs : Function.Surjective (TensorProduct.lift s)) :
    ∃ (w : RootedFibre k H X ρ) (χ : forgetObj w ⟶ c)
      (f : w.1.root (runAt (forgetObj w) E) →+ N),
      (operationFibre (chainBase k H X) hC hC' ρ).p.IsHomLift (𝟙 c.1.algebra) χ ∧
        (∀ (r : w.1.chain.algebra) x, f (r • x) = (ChainPoint.Hom.map χ.1).hom r • f x) ∧
          ∀ x y, runPush hpush χ.1 (isComap_runAt χ E) (squarePairing w.1 _ x y) =
            s (f x) (f y) := by
  have := hinv c.1 (runAt c E)
  obtain ⟨Q, e, he⟩ := exists_runRoots_of_one_run (eq_runAt_of_one_run hE c) hN
    (s := TensorProduct.lift s) (Module.Invertible.bijective_of_surjective hs)
  let w : RootedFibre k H X ρ :=
    ⟨ofRunRoots Q (not_isSplit_of_one_run (eq_runAt_of_one_run hE c)), c.2⟩
  obtain ⟨f, hf, hf'⟩ : ∃ f : Q.root (runAt c E) →+ N, (∀ x, f x = e.symm x) ∧
      ∀ (r : c.1.algebra) x, f (r • x) = r • f x :=
    ⟨e.symm.toLinearMap.toAddMonoidHom, fun _ => rfl, e.symm.map_smul⟩
  refine ⟨w, 𝟙 c, f, IsHomLift.id rfl, hf', fun x y => ?_⟩
  have h₁ : ∀ z : c.1.RunDet (runAt c E),
      runPush hpush (𝟙 c : c ⟶ c).1 (isComap_runAt (𝟙 c) E) z = z := fun z =>
    runPush_id hpush (isComap_runAt (𝟙 c) E) z
  have h₂ : ∀ x y : Q.root (runAt c E),
      Q.square (runAt c E) (x ⊗ₜ y) = s (e.symm x) (e.symm y) := fun x y => by
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [he, e.symm_apply_apply, e.symm_apply_apply]
    exact TensorProduct.lift.tmul x y
  have h₃ : squarePairing w.1 (runAt (forgetObj w) E) x y = Q.square (runAt c E) (x ⊗ₜ y) :=
    TensorProduct.curry_apply (Q.square (runAt c E)) x y
  exact ((h₁ _).trans (h₃.trans (h₂ x y))).trans
    (congrArg₂ (fun a b => s a b) (hf x).symm (hf y).symm)

include hE in
/-- **Every chain with a root of the run** comes from a chain with roots. -/
theorem reachesPoints_toGerbe :
    ReachesPoints ((runRoots hinv hpush hR hR' hC hC' (ρ := ρ)).toGerbe E) :=
  reachesPoints_fibreRoots hR hR' hC hC' (M := fun A D => A.RunDet D) hinv
    (fun {_ _} g {_ _} h => runPush hpush g h)
    (fun {_ _} g {_ _} h => span_runPush hpush g h) (fun {_ _} h x => runPush_id hpush h x)
    (fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp hpush g' h' rfl h'' x).symm)
    squarePairing surjective_squarePairing
    (fun {_ _} φ {_ _} h x y => (square_root hpush φ h x y).symm) E
    (exists_rooted_of_pairing hinv hpush hC hC' hE)

end SatakeTheory

end
