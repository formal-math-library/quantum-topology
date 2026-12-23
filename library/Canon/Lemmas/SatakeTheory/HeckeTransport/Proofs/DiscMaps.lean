import Canon.Lemmas.SatakeTheory.HeckeTransport.ModificationMaps
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.DiscPoints

/-!
# Morphisms of modifications with roots are those of chains

A morphism between the modifications made by chains with one step and a root, with a map of the
roots, is that of a morphism of the chains with roots.

## Main results

* `SatakeTheory.HeckeTransport.full_runGerbe`, `SatakeTheory.HeckeTransport.faithful_runGerbe`
* `SatakeTheory.HeckeTransport.isEquivalence_discGerbe`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsTheory SSet
open LanglandsStatement LanglandsStatement.ChainPoint LanglandsSpectral DerivedGeometry
open LanglandsTheory.Hecke SatakeTheory.LocalHecke SatakeTheory.MainEquivalence
open LanglandsStatement.FactorisationOperation (Label heckeInputs labelMap labelMap_comp)
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)
open scoped TensorProduct

namespace SatakeTheory.HeckeTransport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type} [Finite ι]

section Root

variable {A B : RootedChainPoint.{u, u + 1} k H X} {l : ι → Label A.chain.operation}
  {l' : ι → Label B.chain.operation} (hA : (heckeInputs A.chain.operation).Subsingleton)
  (hB : (heckeInputs B.chain.operation).Subsingleton)
  {D : RootSet A.chain.operation} {E : RootSet B.chain.operation} (hl : Set.range l = D.labels)
  (hl' : Set.range l' = E.labels)

/-- A map of roots over a morphism of chains is pushed when its squares map to each other on the
modifications. -/
theorem isRunPushed_of_detMap {f : ChainPoint.Hom A.chain B.chain}
    (h : RootSet.IsComap f.operation D E) (e : ∀ i, l i = labelMap f.operation (l' i))
    {a : A.chain.RunDet D} {b : B.chain.RunDet E}
    (hab : LocalHeckePoint.detMap hH (runMap f hl hl' h e) (pointDet hH A.chain D hl a) =
      pointDet hH B.chain E hl' b) : IsRunPushed f h a b := by
  obtain ⟨p, -, hp⟩ := exists_runPushMap hH f h
  refine (exists_pointDet_linearEquiv hH (C := B.chain) (D := E) hl').elim fun q hq => ?_
  exact (hp a b).2 (q.injective ((hq b).trans (hab.symm.trans
    ((detMap_pointDet hH hl f hl' h e ((hp a (p a)).2 rfl)).trans (hq (p a)).symm))))

include hA hB in
/-- **Morphisms of modifications with roots are those of chains** with one step and a root. -/
theorem exists_rootedHom_of_point {o : A.chain.operation ⟶ B.chain.operation}
    (h : RootSet.IsComap o D E) (e : ∀ i, l i = labelMap o (l' i))
    (m : (runRoot hH A D hl).point ⟶ (runRoot hH B E hl').point) :
    ∃ (f : A ⟶ B) (ho : (RootedChainPoint.Hom.chain f).operation = o),
      runMap (RootedChainPoint.Hom.chain f) hl hl' (ho ▸ h) (ho ▸ e) = m.point ∧
        ∀ (h' : RootSet.IsComap (RootedChainPoint.Hom.chain f).operation D E) (x : A.root D),
          RootedChainPoint.Hom.root f h' x = m.root x := by
  obtain ⟨f, rfl, hf⟩ := exists_runMap_eq hA hB hl hl' h e m.point
  have hm : f.map = LocalHeckePoint.Hom.map m.point := congrArg LocalHeckePoint.Hom.map hf
  let r : A.root D →ₛₗ[f.map.hom.toRingHom] B.root E :=
    { toFun := m.root
      map_add' := m.root.map_add
      map_smul' := fun c x => (m.root_smul c x).trans
        (congrArg (fun g : A.chain.algebra ⟶ B.chain.algebra => g.hom c • m.root x) hm.symm) }
  obtain ⟨μ, rfl, hμ⟩ := exists_rootedHom hA hB f h r m.span_range_root fun x y =>
    isRunPushed_of_detMap hH hl hl' h e (by
      rw [hf]
      exact m.map_square x y)
  exact ⟨μ, rfl, hf, hμ⟩

end Root

section Functor

variable {ρ : FactorisationOperation.{u + 1}}

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] in
/-- A run and its labels on chains over one operation lie over each other. -/
theorem isComap_runAt_eqToHom (c d : ChainFibre k H X ρ) (E : RootSet ρ) :
    RootSet.IsComap (eqToHom (c.2.trans d.2.symm)) (runAt c E) (runAt d E) := by
  obtain ⟨c, hc⟩ := c
  obtain ⟨d, rfl⟩ := d
  have key : ∀ {σ τ : FactorisationOperation.{u + 1}} (e : σ = τ) (E : RootSet τ),
      RootSet.IsComap (eqToHom e) (cast (congrArg RootSet e.symm) E) E := by
    rintro σ _ rfl E
    exact RootSet.isComap_id_iff.2 rfl
  exact key hc E

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] in
theorem chainLabel_eqToHom (c d : ChainFibre k H X ρ) (i : Label ρ) :
    chainLabel c i = labelMap (eqToHom (c.2.trans d.2.symm)) (chainLabel d i) :=
  (congrArg (labelMap · i) (eqToHom_trans _ _).symm).trans (labelMap_comp _ i)

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hρ : (heckeInputs ρ).Subsingleton) {E : RootSet ρ} {l : ι → Label ρ}
  (hl : Set.range l = E.labels)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
include hρ in
theorem subsingleton_heckeInputs_operation (w : (localFibre hL ρ).obj) :
    (heckeInputs w.1.chain.operation).Subsingleton := by
  have key : ∀ {σ : FactorisationOperation.{u + 1}}, σ = ρ → (heckeInputs σ).Subsingleton := by
    rintro _ rfl
    exact hρ
  exact key w.2

include hρ in
/-- **Morphisms of modifications with roots are those of chains** over an operation with one
step. -/
theorem full_runGerbe : (runGerbe hH hL hl).toFunctor.Full where
  map_surjective {w w'} m := by
    obtain ⟨f, ho, hf, hr⟩ := exists_rootedHom_of_point hH
      (subsingleton_heckeInputs_operation hL hρ w) (subsingleton_heckeInputs_operation hL hρ w')
      (range_chainLabel (forgetObj w) hl) (range_chainLabel (forgetObj w') hl)
      (isComap_runAt_eqToHom (forgetObj w) (forgetObj w') E)
      (fun i => chainLabel_eqToHom (forgetObj w) (forgetObj w') (l i)) m
    let φ : w ⟶ w' := ⟨f, IsHomLift.of_fac' _ _ _ w.2 w'.2 (ho.trans (by
      rw [Category.id_comp]
      exact (eqToHom_trans _ _).symm))⟩
    exact ⟨φ, SquareRootPoint.Hom.ext hf (AddMonoidHom.ext fun x => hr _ x)⟩

include hρ in
/-- **Morphisms of chains with roots are determined by those of their modifications**, over an
operation with one step. -/
theorem faithful_runGerbe : (runGerbe hH hL hl).toFunctor.Faithful where
  map_injective {w w'} φ ψ h := by
    have hA := subsingleton_heckeInputs_operation hL hρ w
    have hB := subsingleton_heckeInputs_operation hL hρ w'
    have ho := (chainFibre_hom_operation (forgetMap φ)).trans
      (chainFibre_hom_operation (forgetMap ψ)).symm
    have hc := eq_of_runMap_eq hB (range_chainLabel (forgetObj w) hl)
      (range_chainLabel (forgetObj w') hl) ho (hf := isComap_runAt (forgetMap φ) E)
      (ef := fun i => chainLabel_map (forgetMap φ) (l i)) (hg := isComap_runAt (forgetMap ψ) E)
      (eg := fun i => chainLabel_map (forgetMap ψ) (l i)) (congrArg SquareRootPoint.Hom.point h)
    exact Subtype.ext (rootedHom_ext hA hB (D := runAt (forgetObj w) E)
      (E := runAt (forgetObj w') E) hc fun _ _ x =>
        DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root h) x)

variable (n : ℕ) (R : CommAlgCat.{u} k)

/-- **Chains on discs over a colour are modifications with a root** of their relative
determinant. -/
theorem isEquivalence_discGerbe : (Functor.Fiber.inducedFunctor
    (fiberInclusion_comp_eq (discGerbe hH hL n) R)).IsEquivalence :=
  have : (discGerbe hH hL n).toFunctor.Full :=
    full_runGerbe hH hL (subsingleton_heckeInputs_colour n) _
  have : (discGerbe hH hL n).toFunctor.Faithful :=
    faithful_runGerbe hH hL (subsingleton_heckeInputs_colour n) _
  BunPicard.isEquivalence_fibre_of_fullyFaithful (discGerbe hH hL n)
    (reachesPoints_discGerbe hH hL n) R

end Functor

end SatakeTheory.HeckeTransport

end
