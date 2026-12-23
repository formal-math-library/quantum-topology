import Canon.Lemmas.LanglandsTheory.SegalLocal.GlueMorphisms
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingTransport
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.ChainSlices

/-!
# Maps of chains whose bundles agree

When the bundles of a chain at all cuts agree, a map of its bundle off all labels extends to every
cut as soon as it does so to one of them.  So maps of such chains are maps of their images over a
part with all labels.

## Main results

* `SatakeTheory.extendsTop_of_cutsExtend`: extension to another cut.
* `SatakeTheory.existsUnique_chainHom_of_cutsExtend`: maps of chains.
* `SatakeTheory.bijective_chainImage_of_mem_agreeing`: maps of their images.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.Hecke (topNode le_topNode chainHom_ext_top exists_chainHom_of_cuts)
open LanglandsTheory.UnitLocus (CutsExtend)
open LanglandsStatement.FactorisationOperation

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A B U : ChainPoint.{u, w} X (hopfGroup k H)}

section

variable {h' : (colour B.operation).isHecke = true} {o : A.operation ⟶ B.operation}
  {φ : A.algebra ⟶ B.algebra} {hp : ∀ i, B.points i = testHom φ ≫ A.points (labelMap o i)}
  {top : NodeTorsorMap o φ hp (topNode h')}

omit [IsAlgClosed k] in
/-- **A map off all labels extends to a cut** when it does so to another one whose bundles agree
with those there. -/
theorem extendsTop_of_cutsExtend (ho : Function.Surjective (labelMap o))
    {n n' : ChainNode B.operation} (h : ExtendsTop top n ∅) (hB : CutsExtend B n' n)
    (hA : CutsExtend A ((aroundAll n ∅).lift o) ((aroundAll n' ∅).lift o)) :
    ExtendsTop top n' ∅ := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨d, hd, s, hs⟩ := hB
  obtain ⟨e, he, h⟩ := hA
  have htop : topNode ((topNode h').lift o).isHecke ≤ (topNode h').lift o :=
    ⟨Set.subset_univ _, fun j _ _ => (ho j).imp fun _ hi => ⟨trivial, hi⟩,
      fun _ _ j _ _ => (ho j).imp fun _ hi => ⟨trivial, hi⟩⟩
  obtain ⟨e', he'⟩ : ∃ e' : ((aroundAll n' ∅).lift o).disc A.points ⟶
      ((aroundAll n ∅).lift o).disc A.points, e'.map = 𝟙 _ :=
    UnitLocus.exists_discHom A.points (Set.image_univ_of_surjective ho) (Set.image_empty _)
  obtain ⟨r, hr⟩ := h.mono he (cut_le _) (cut_le _) htop
    (ChainNode.lift_monotone o (le_topNode h' n ∅)) (ChainNode.lift_monotone o (le_topNode h' n' ∅))
    e' he'
  let u := t.compOver r (ChainPoint.functionsTestHom_comp e' (ChainPoint.liftDiscHom o φ hp
    (aroundAll n ∅)) (e' ≫ ChainPoint.liftDiscHom o φ hp (aroundAll n ∅)) rfl)
  refine ⟨s.compOver u (ChainPoint.functionsTestHom_comp _ d _ ?_), ?_⟩
  · show (e'.map ≫ φ) ≫ d.map = φ
    rw [he', hd, Category.id_comp]
    exact Category.comp_id _
  · show _ ≫ s.hom ≫ t.hom ≫ r.hom = _
    rw [← Category.assoc, hs, ← Category.assoc, ht, Category.assoc, hr]

end

/-- **Maps of chains whose bundles agree** are maps to a part of the second one with all labels. -/
theorem existsUnique_chainHom_of_cutsExtend {p : B ⟶ U} [IsIso (ChainPoint.Hom.map p)]
    (hs : Function.Surjective (labelMap (ChainPoint.Hom.operation p)))
    (hk : (colour U.operation).isHecke = (colour B.operation).isHecke)
    (hA : ∀ n n', CutsExtend A n n') (hB : ∀ n n', CutsExtend B n n')
    {o : A.operation ⟶ B.operation} (hl : Function.Surjective (labelMap o))
    (φ : A.algebra ⟶ B.algebra) {g : A ⟶ U}
    (ho : o ≫ ChainPoint.Hom.operation p = ChainPoint.Hom.operation g)
    (hφ : φ ≫ ChainPoint.Hom.map p = ChainPoint.Hom.map g) :
    ∃! χ : A ⟶ B, ChainPoint.Hom.operation χ = o ∧ ChainPoint.Hom.map χ = φ ∧ χ ≫ p = g := by
  have hp : ∀ i, B.points i = testHom φ ≫ A.points (labelMap o i) := by
    intro i
    obtain ⟨j, rfl⟩ := hs i
    refine (cancel_epi (testHom (ChainPoint.Hom.map p))).1 ?_
    rw [← ChainPoint.Hom.points_eq p j, ChainPoint.Hom.points_eq g j, ← hφ, ← ho, labelMap_comp,
      PuncturedDiscData.testHom_comp, Category.assoc]
  by_cases h' : (colour B.operation).isHecke = true
  swap
  · exact ⟨⟨o, φ, hp, fun N => absurd N.isHecke h', fun {N _} _ => absurd N.isHecke h'⟩,
      ⟨rfl, rfl, ChainPoint.Hom.ext' ho hφ fun N => absurd N.isHecke fun h => h' (hk.symm.trans h)⟩,
      fun χ' h => ChainPoint.Hom.ext' h.1 h.2.1 fun N => absurd N.isHecke h'⟩
  have hU := hk.trans h'
  obtain ⟨le₁, le₂⟩ := topNode_equiv (ChainPoint.Hom.operation p) h' hU hs
  obtain ⟨top, htop⟩ := exists_nodeTorsorMap_of_part p g ho hφ (hp := hp) le₁ le₂
  -- the map at the top extends to the start, so to all cuts
  have hct : CarriesPart p g ho top (topNode hU) := ⟨le₁, htop⟩
  let n := (aroundAll (topNode hU) ∅).lift (ChainPoint.Hom.operation p)
  have hn : aroundAll n ∅ = n := ChainNode.ext (Set.image_univ_of_surjective hs).symm
    (Set.image_empty _).symm rfl
  obtain ⟨t, -, ht⟩ := extendsTop_of_part hφ hct (le_topNode hU _ ∅) le₂ hn.le hn.ge
  choose t ht using fun c => extendsTop_of_cutsExtend hl ⟨t, ht⟩ (hB c n) (hA _ _)
  obtain ⟨χ, rfl, rfl, h₃⟩ := exists_chainHom_of_cuts h' o φ hp top t ht
  have e : ChainPoint.Hom.torsor χ (topNode h') = top :=
    MapOver.ext ((ChainPoint.comp_restrict_self _ _).symm.trans h₃)
  have hχ : χ ≫ p = g := by
    refine chainHom_ext_top hU ho hφ ?_
    obtain ⟨_, h₂⟩ := carriesPart_torsor χ p le₁ (y := topNode hU)
    rw [e, htop] at h₂
    have hle : (topNode hU).lift (ChainPoint.Hom.operation g) ≤
        (topNode h').lift (ChainPoint.Hom.operation χ) :=
      ho ▸ (ChainNode.lift_comp_le _ _ _).1.trans (ChainNode.lift_monotone _ le₂)
    have := isIso_restrict_of_le_of_le (lift_le_lift_part p g ho le₁) hle
    refine (cancel_mono (A.restrict (lift_le_lift_part p g ho le₁)).hom).1 ?_
    rw [Category.assoc, A.restrict_trans]
    exact h₂.symm
  exact ⟨χ, ⟨rfl, rfl, hχ⟩, fun χ' h =>
    chainHom_eq_of_comp_eq p h' hU hs h.1 h.2.1 (h.2.2.trans hχ.symm)⟩

/-- A map of operations that reaches all labels does so under other names. -/
theorem surjective_labelMap_of_eq {ρ ρ' σ σ' : FactorisationOperation.{w}} {o : ρ ⟶ σ}
    (ho : Function.Surjective (labelMap o)) (e : ρ' = ρ) (e' : σ = σ') {o' : ρ' ⟶ σ'}
    (h : o' = eqToHom e ≫ o ≫ eqToHom e') : Function.Surjective (labelMap o') := by
  subst e e'
  obtain rfl : o' = o := h.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact ho

section Images

open SatakeTheory.LocalHecke (localFibre localTransport agreeing)

variable [Algebra.FiniteType k H]
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}} {w y : (localFibre hL ρ).obj}

/-- Maps of chains keep the agreement of bundles. -/
theorem mem_agreeing_of_chainMaps {R : Set (ChainNode ρ × ChainNode ρ)} (χ : (chainMaps hL w).obj y)
    (hw : w ∈ agreeing hL R) : y ∈ agreeing hL R := fun p hp =>
  have h := LocalHecke.surjective_and_le_lift_nodeAt w.2.symm y.2.symm χ.2
  CutsExtend.map χ.1 h.1 (h.2 p.1) (h.2 p.2) (hw p hp)

/-- **Maps of chains whose bundles agree** are those of their images over a part with all labels. -/
theorem bijective_chainImage_of_mem_agreeing {o : ρ ⟶ σ} (ho : Function.Surjective (labelMap o))
    (hk : (colour σ).isHecke = (colour ρ).isHecke) (hw : w ∈ agreeing hL Set.univ)
    (hy : y ∈ agreeing hL Set.univ) : Function.Bijective ((chainImage hL o w).app y) := by
  have e := congrArg Prod.fst (LanglandsSpectral.map_transportHom (RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) o y)
  have : IsIso (ChainPoint.Hom.map ((RootedChainPoint.toChain k H X).map (toImage hL o y))) :=
    isIso_map_transportHom (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL)
      o y
  exact bijective_chainImage_of_existsUnique hL fun φ g h₁ h₂ =>
    existsUnique_chainHom_of_cutsExtend (p := (RootedChainPoint.toChain k H X).map (toImage hL o y))
      (surjective_labelMap_of_eq ho y.2 ((localTransport hL o).obj y).2.symm e)
      ((congrArg (fun τ => (colour τ).isHecke) ((localTransport hL o).obj y).2).trans
        (hk.trans (congrArg (fun τ => (colour τ).isHecke) y.2.symm)))
      (cutsExtend_of_mem_agreeing hL hw) (cutsExtend_of_mem_agreeing hL hy)
      (LocalHecke.surjective_and_le_lift_nodeAt w.2.symm y.2.symm rfl).1 φ h₁ h₂

end Images

end SatakeTheory

end
