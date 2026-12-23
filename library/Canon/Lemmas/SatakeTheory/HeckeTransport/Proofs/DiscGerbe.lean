import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RunLines
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledDisc
import Canon.Lemmas.SatakeTheory.HeckeTransport.RunDeterminant

/-!
# Chains with one run and square roots of the relative determinant

A chain on discs with roots makes at each run a modification on the disc around the labels of the
run, with a square root of its relative determinant.

## Main definitions and results

* `SatakeTheory.HeckeTransport.runFunctor`: the modification of a run.
* `SatakeTheory.HeckeTransport.runGerbe`: the modification with its root.
* `SatakeTheory.HeckeTransport.discGerbe`: that of the chains on discs over a colour, an equivalence
  on reduced algebras by `isEquivalence_discGerbe`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsTheory SSet
open LanglandsStatement LanglandsStatement.ChainPoint LanglandsSpectral DerivedGeometry
open LanglandsTheory.Hecke SatakeTheory.LocalHecke SatakeTheory.MainEquivalence
open LanglandsStatement.FactorisationOperation (Label labelMap labelMap_comp labelMap_id)
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)
open scoped TensorProduct

namespace SatakeTheory.HeckeTransport

section Labels

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {ρ : FactorisationOperation.{u + 1}}

/-- A label of an operation at a chain over it. -/
def chainLabel (c : ChainFibre k H X ρ) (i : Label ρ) : Label c.1.operation :=
  labelMap (eqToHom c.2) i

theorem chainLabel_map {c d : ChainFibre k H X ρ} (φ : c ⟶ d) (i : Label ρ) :
    chainLabel c i = labelMap (ChainPoint.Hom.operation φ.1) (chainLabel d i) := by
  rw [chainFibre_hom_operation φ]
  exact (congrArg (labelMap · i) (eqToHom_trans _ _).symm).trans (labelMap_comp _ i)

theorem range_chainLabel (c : ChainFibre k H X ρ) {ι : Type} {E : RootSet ρ} {l : ι → Label ρ}
    (hl : Set.range l = E.labels) :
    Set.range (fun i => chainLabel c (l i)) = (runAt c E).labels := by
  obtain ⟨c, rfl⟩ := c
  exact (congrArg Set.range (funext fun i =>
    (congrArg (labelMap · (l i)) (eqToHom_refl _ rfl)).trans (labelMap_id (l i)))).trans hl

end Labels

section Functor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}} {E : RootSet ρ} {ι : Type} [Finite ι] {l : ι → Label ρ}
  (hl : Set.range l = E.labels)

/-- **The modification made by a run** of a chain with roots. -/
def runFunctor : (localFibre hL ρ).toBasedCategory ⥤ᵇ
    (localHeckeStack X (hopfGroup k H) ι).toBasedCategory where
  obj w := w.1.chain.runPoint (runAt (forgetObj w) E) (fun i => chainLabel (forgetObj w) (l i))
    (range_chainLabel (forgetObj w) hl)
  map {w w'} φ := ChainPoint.runMap (RootedChainPoint.Hom.chain φ.1)
    (range_chainLabel (forgetObj w) hl) (range_chainLabel (forgetObj w') hl)
    (isComap_runAt (forgetMap φ) E) fun i => chainLabel_map (forgetMap φ) (l i)
  map_id _ := ChainPoint.runMap_id _ _ _
  map_comp _ _ := ChainPoint.runMap_comp _ _ _ _ _ _ _ _ _ _ _
  w := rfl

end Functor

section Gerbe

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.lazyProjDelta false

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}} {E : RootSet ρ} {ι : Type} [Finite ι] {l : ι → Label ρ}
  (hl : Set.range l = E.labels)

omit hL in
/-- The square of the root of a run, in the relative determinant of its modification. -/
def pairRoots (A : RootedChainPoint.{u, u + 1} k H X) (D : RootSet A.chain.operation)
    {l : ι → Label A.chain.operation} (hl : Set.range l = D.labels) :
    A.root D →ₗ[A.chain.algebra] A.root D →ₗ[A.chain.algebra]
      (A.chain.runPoint D l hl).relativeDet :=
  LinearMap.mk₂ A.chain.algebra (fun x y => pointDet hH A.chain D hl (A.square D (x ⊗ₜ y)))
    (fun x y z => by rw [TensorProduct.add_tmul, map_add, map_add])
    (fun c x y => by
      rw [← TensorProduct.smul_tmul', map_smul]
      exact (pointDet hH A.chain D hl).map_smulₛₗ c _)
    (fun x y z => by rw [TensorProduct.tmul_add, map_add, map_add])
    fun c x y => by
      rw [TensorProduct.tmul_smul, map_smul]
      exact (pointDet hH A.chain D hl).map_smulₛₗ c _

omit hL in
theorem surjective_pairRoots (A : RootedChainPoint.{u, u + 1} k H X)
    (D : RootSet A.chain.operation) {l : ι → Label A.chain.operation}
    (hl : Set.range l = D.labels) :
    Function.Surjective (TensorProduct.lift (pairRoots hH A D hl)) := by
  intro b
  have hb : b ∈ Submodule.span (A.chain.runPoint D l hl).algebra
      (Set.range (pointDet hH A.chain D hl)) :=
    span_range_pointDet hH A.chain D hl ▸ Submodule.mem_top
  obtain ⟨a, rfl⟩ : ∃ a, pointDet hH A.chain D hl a = b := by
    induction hb using Submodule.span_induction with
    | mem x h => exact h
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ x y⟩
    | smul r x _ hx =>
      obtain ⟨x, rfl⟩ := hx
      exact ⟨(r : A.chain.algebra) • x, (pointDet hH A.chain D hl).map_smulₛₗ r x⟩
  obtain ⟨t, rfl⟩ := (A.square_bijective D).surjective a
  refine ⟨t, ?_⟩
  clear hb
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

omit hL in
/-- The root of a run, as a square root of the relative determinant of its modification. -/
@[reducible] def runRoot (A : RootedChainPoint.{u, u + 1} k H X) (D : RootSet A.chain.operation)
    {l : ι → Label A.chain.operation} (hl : Set.range l = D.labels) :
    RootAt (localHeckeLine hH X ι) (A.chain.runPoint D l hl) :=
  ⟨A.root D, A.invertible D, pairRoots hH A D hl, surjective_pairRoots hH A D hl⟩

omit hL in
theorem detMap_pairRoots {A B : RootedChainPoint.{u, u + 1} k H X} (f : A ⟶ B)
    {D : RootSet A.chain.operation} {D' : RootSet B.chain.operation}
    {l : ι → Label A.chain.operation} (hl : Set.range l = D.labels)
    {l' : ι → Label B.chain.operation} (hl' : Set.range l' = D'.labels)
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain f).operation D D')
    (e : ∀ i, l i = labelMap (RootedChainPoint.Hom.chain f).operation (l' i)) (x y : A.root D) :
    LocalHeckePoint.detMap hH (ChainPoint.runMap (RootedChainPoint.Hom.chain f) hl hl' h e)
        (pairRoots hH A D hl x y) =
      pairRoots hH B D' hl' (RootedChainPoint.Hom.root f h x) (RootedChainPoint.Hom.root f h y) :=
  detMap_pointDet hH hl (RootedChainPoint.Hom.chain f) hl' h e
    (RootedChainPoint.Hom.root_square f h x y)

/-- The roots of a run, as square roots of the relative determinant of its modification. -/
def runRootFamily : RootFamily (runFunctor hL hl) fun _ : PUnit.{1} => localHeckeLine hH X ι where
  root _ w := runRoot hH w.1 _ (range_chainLabel (forgetObj w) hl)
  map _ {_ _} φ := (RootedChainPoint.Hom.root φ.1 (isComap_runAt (forgetMap φ) E)).toAddMonoidHom
  map_smul _ {_ _} φ r x :=
    (RootedChainPoint.Hom.root φ.1 (isComap_runAt (forgetMap φ) E)).map_smulₛₗ r x
  map_square _ {w w'} φ x y := detMap_pairRoots hH φ.1 (range_chainLabel (forgetObj w) hl)
    (range_chainLabel (forgetObj w') hl) (isComap_runAt (forgetMap φ) E)
    (fun i => chainLabel_map (forgetMap φ) (l i)) x y
  map_id _ w x := w.1.rootCast_rfl (RootSet.isComap_id_iff.1
    (isComap_runAt (forgetMap (𝟙 w)) E)) x
  map_comp _ {_ _ _} φ ψ x :=
    RootedChainPoint.Hom.comp_root φ.1 ψ.1 (isComap_runAt (forgetMap (φ ≫ ψ)) E)
      (isComap_runAt (forgetMap φ) E) (isComap_runAt (forgetMap ψ) E) x

/-- **The modification made by a run of a chain, with its root.** -/
def runGerbe : (localFibre hL ρ).toBasedCategory ⥤ᵇ
    (squareRootGerbe (localHeckeLine hH X ι)).toBasedCategory :=
  (runRootFamily hH hL hl).toGerbe ⟨⟩

section Colour

variable {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card}

/-- The run of the identity of a colour of Hecke kind. -/
def colourRun (hr : (Y.colour r).isHecke = true) : RootSet (colourIdentity Y r) where
  carrier := {r}
  subset_heckeInputs _ (h : _ = r) := ⟨h ▸ hr, congrArg some h⟩
  nonempty := Set.singleton_nonempty r
  mem_of_between _ _ h _ := by
    obtain ⟨_, ⟨_, hd⟩, -⟩ := Relation.TransGen.head'_iff.1 h
    exact hd.elim

/-- It changes the bundle at all labels. -/
theorem labels_colourRun (hr : (Y.colour r).isHecke = true) :
    (colourRun hr).labels = Set.univ :=
  Set.eq_univ_of_forall fun j => ⟨r, rfl, rfl, j, rfl⟩

end Colour

/-- **Chains on discs over a colour as modifications with a root** of their relative
determinant. -/
def discGerbe (n : ℕ) : (labelsDisc hL n).toBasedCategory ⥤ᵇ
    (squareRootGerbe (localHeckeLine hH X (Fin (n + 1)))).toBasedCategory :=
  runGerbe hH hL (E := colourRun (Y := FactorisationOperad.single.{u + 1} (heckeColour n)) rfl)
    (l := id) (Set.range_id.trans (labels_colourRun _).symm)

theorem discGerbe_map_colourCentre {n : ℕ} (P : (labelsDisc hL n).obj) :
    (discGerbe hH hL n).map ((colourCentre hL (Y := FactorisationOperad.single.{u + 1}
      (heckeColour n)) (r := (0 : Fin 1)) rfl).1.app P) = negHom ((discGerbe hH hL n).obj P) := by
  refine SquareRootPoint.Hom.ext (ChainPoint.runMap_id _ (isComap_runAt (𝟙 (forgetObj P)) _)
    fun i => chainLabel_map (𝟙 (forgetObj P)) i) (AddMonoidHom.ext fun x => ?_)
  exact markNeg_root_pos _ (hasMark_of_hom_eq_id P.2 _) x

end Gerbe

end SatakeTheory.HeckeTransport

end
