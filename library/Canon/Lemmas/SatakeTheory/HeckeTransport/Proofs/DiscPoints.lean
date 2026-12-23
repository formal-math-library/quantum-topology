import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Canon.Lemmas.SatakeTheory.HeckeTransport.ModificationChain
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.DiscGerbe
import Canon.Lemmas.SatakeTheory.LocalHecke.StepRoots

/-!
# Every modification with a root is that of a chain

A modification on the disc around a tuple of points, with a square root of its relative determinant,
is that of a chain on discs over the identity of a colour.

## Main results

* `SatakeTheory.HeckeTransport.reachesPoints_discGerbe`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsTheory SSet
open LanglandsStatement LanglandsStatement.ChainPoint LanglandsSpectral DerivedGeometry
open LanglandsTheory.Hecke SatakeTheory.LocalHecke SatakeTheory.MainEquivalence
open LanglandsStatement.FactorisationOperation (Label heckeInputs)
open scoped TensorProduct

namespace SatakeTheory.HeckeTransport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.lazyProjDelta false

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Root

variable {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} {ι : Type} [Finite ι]
  {l : ι → Label C.operation} {D : RootSet C.operation} (hl : Set.range l = D.labels)

/-- The relative determinant of a run as that of its modification, a linear bijection. -/
theorem exists_pointDet_linearEquiv :
    ∃ p : C.RunDet D ≃ₗ[C.algebra] (C.runPoint D l hl).relativeDet,
      ∀ a, p a = pointDet hH C D hl a := by
  let p : C.RunDet D →ₗ[C.algebra] (C.runPoint D l hl).relativeDet :=
    { toFun := pointDet hH C D hl
      map_add' := map_add _
      map_smul' := (pointDet hH C D hl).map_smulₛₗ }
  have hp : Function.Surjective p := LinearMap.range_eq_top.1 <|
    (Submodule.span_eq (LinearMap.range p)).symm.trans (span_range_pointDet hH C D hl)
  have := invertible_runDet_chainPoint hH C D
  have := LocalHeckePoint.invertible_relativeDet hH (C.runPoint D l hl)
  exact ⟨.ofBijective p (Module.Invertible.bijective_of_surjective hp), fun _ => rfl⟩

/-- **A square root of the relative determinant of a modification** made by a chain with one step is
one of the chain. -/
theorem exists_rootedStep (hC : (heckeInputs C.operation).Subsingleton)
    (M : ModuleCat.{u} C.algebra) (hM : Module.Invertible C.algebra M)
    {q : M →ₗ[C.algebra] M →ₗ[C.algebra] (C.runPoint D l hl).relativeDet}
    (hq : Function.Surjective (TensorProduct.lift q)) :
    ∃ (s : ∀ E, C.SquareMap E M) (hs : ∀ E, SquareMap.IsBijective (s E)),
      pairRoots hH (rootedStep C hC M s hs) D hl = q := by
  refine (exists_pointDet_linearEquiv hH (D := D) hl).elim fun p hp => ?_
  have := LocalHeckePoint.invertible_relativeDet hH (C.runPoint D l hl)
  have hq' := Module.Invertible.bijective_of_surjective hq
  have hE := (subsingleton_rootSet hC).elim D
  refine ⟨fun E => hE E ▸ p.symm.toLinearMap ∘ₗ TensorProduct.lift q, fun E => ?_, ?_⟩
  · obtain rfl := hE E
    exact p.symm.bijective.comp hq'
  · exact LinearMap.ext₂ fun x y => (hp _).symm.trans (p.apply_symm_apply _)

/-- A morphism to the modification of a chain with one step carries roots to the chain. -/
theorem exists_hom_runRoot (hC : (heckeInputs C.operation).Subsingleton)
    (y : SquareRootPoint (localHeckeLine hH X ι)) (ψ : y.point ⟶ C.runPoint D l hl) :
    ∃ (M : ModuleCat.{u} C.algebra) (_ : Module.Invertible C.algebra M) (s : ∀ E, C.SquareMap E M)
      (hs : ∀ E, SquareMap.IsBijective (s E))
      (m : y ⟶ (runRoot hH (rootedStep C hC M s hs) D hl).point), m.point = ψ :=
  (exists_squareRootPoint_push y ψ).elim fun N h => h.elim fun hN h => h.elim fun q h =>
    h.elim fun hq h => (exists_rootedStep hH hl hC N hN hq).elim fun s h' =>
      h'.elim fun hs e => ⟨N, hN, s, hs, by subst e; exact h⟩

end Root

/-- The identity of a colour has one step. -/
theorem subsingleton_heckeInputs_colour (n : ℕ) : (heckeInputs (colourIdentity
    (FactorisationOperad.single.{u + 1} (heckeColour n)) (0 : Fin 1))).Subsingleton :=
  fun a _ b _ => Subsingleton.elim (α := Fin 1) a b

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- **Every modification with a root is that of a chain on discs.** -/
theorem reachesPoints_discGerbe (n : ℕ) : BunPicard.ReachesPoints (discGerbe hH hL n) := by
  intro y
  let ρ := colourIdentity (FactorisationOperad.single.{u + 1} (heckeColour n)) (0 : Fin 1)
  have hρ : (heckeInputs ρ).Subsingleton := subsingleton_heckeInputs_colour n
  have hl := Set.range_id.trans (labels_colourRun (Y := FactorisationOperad.single.{u + 1}
    (heckeColour n)) (r := (0 : Fin 1)) rfl).symm
  obtain ⟨T, r, h₁, h₂, ψ, hψ⟩ := exists_runPoint (ρ := ρ) (R := y.point.algebra)
    (x := y.point.points) (l := id) (fun _ _ h => absurd trivial h) hρ (colourRun rfl) hl
    y.point.source y.point.target y.point.modification
  let C : ChainPoint X (hopfGroup k H) := ⟨ρ, y.point.algebra, y.point.points, _, T, r, h₁, h₂⟩
  obtain ⟨N, hN, s, hs, m, hm⟩ := exists_hom_runRoot hH (C := C) hl hρ y ψ
  let w : (labelsDisc hL n).obj := ⟨rootedStep C hρ N s hs, rfl⟩
  let f : y ⟶ (discGerbe hH hL n).obj w := m
  have hf : (squareRootGerbe (localHeckeLine hH X (Fin (n + 1)))).p.IsHomLift
      (𝟙 y.point.algebra) f := IsHomLift.of_fac' _ _ _ rfl rfl (by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg LocalHeckePoint.Hom.map hm).trans hψ)
  have := BunPicard.isIso_of_isHomLift_id _ f (R := y.point.algebra)
  exact ⟨w, inv f, IsHomLift.lift_id_inv_isIso _ y.point.algebra f⟩

end SatakeTheory.HeckeTransport

end
