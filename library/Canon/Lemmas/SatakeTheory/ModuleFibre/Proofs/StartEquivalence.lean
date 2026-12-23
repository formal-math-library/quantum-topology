import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.CurveRoots
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.SingleBundle
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.SatakeTheory.ModuleFibre.CurveFunctors
import Canon.Lemmas.SatakeTheory.ModuleFibre.IdleChains

/-!
# Chains without modifications are bundles with a tuple of points

Over an operation by which no Hecke colour acts a chain with roots of a line is a bundle with a
root and a tuple of points of the curve.

## Main results

* `SatakeTheory.ModuleFibre.isEquivalence_fibre_startFunctor`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

namespace SatakeTheory.ModuleFibre

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ρ : ModuleOperation.{u + 1}}

/-- The bundle with root at the start and the tuple of points of a chain. -/
abbrev startFunctor (L : StackLine (bunStack X G)) (ρ : ModuleOperation.{u + 1}) :
    (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ
      ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).toBasedCategory :=
  cutTuple L (GlobalCut.start ρ)

/-- Every label of a chain over an operation is at a label of the operation. -/
theorem labelAt_surjective (a : (curveFibre X G ρ).obj) : Function.Surjective (labelAt a) :=
  fun i => ⟨ModuleOperation.labelMap (eqToHom (operation_eq a).symm) i,
    congrArg (fun f => ModuleOperation.labelMap f i)
      ((eqToHom_trans (operation_eq a) (operation_eq a).symm).trans (eqToHom_refl _ _))⟩

/-- No Hecke colour acts. -/
def IsIdle (ρ : ModuleOperation.{u + 1}) : Prop :=
  ModuleOperation.actingInputs ρ = ∅

namespace IsIdle

variable (h : IsIdle ρ)
include h

/-- There is one cut. -/
theorem subsingleton_globalCut : Subsingleton (GlobalCut ρ) :=
  ⟨fun c c' => (eq_start_of_inputs_eq_empty c
    (Set.subset_empty_iff.1 (c.1.inputs_subset.trans h.le))).trans
      (eq_start_of_inputs_eq_empty c'
        (Set.subset_empty_iff.1 (c'.1.inputs_subset.trans h.le))).symm⟩

/-- The start of the operation restricts to every node of a chain over it. -/
theorem cutAt_le (a : (curveFibre X G ρ).obj) (n : GlobalNode a.1.operation) :
    (cutAt a (GlobalCut.start ρ)).1 ≤ n := by
  have e : IsIdle a.1.operation := (operation_eq a).symm ▸ h
  rw [cutAt, start_lift_eqToHom]
  exact start_le_of_inputs_eq_empty (Set.subset_empty_iff.1 (n.inputs_subset.trans e.le))

/-- The functor is faithful. -/
theorem faithful_startFunctor : (startFunctor L ρ).toFunctor.Faithful where
  map_injective {a b φ ψ} e := by
    have := h.subsingleton_globalCut
    have e₁ : rootHom φ (GlobalCut.start ρ) = rootHom ψ (GlobalCut.start ρ) :=
      congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e
    refine hom_ext_rootHom_at (GlobalCut.start ρ) (Subtype.ext ?_) e₁
    refine chainHom_ext (h.cutAt_le ((forgetCurveRoots L ρ).obj b))
      ((hom_operation ((forgetCurveRoots L ρ).map φ)).trans
        (hom_operation ((forgetCurveRoots L ρ).map ψ)).symm) _ _
      ((rootHom_point φ (GlobalCut.start ρ)).symm.trans
        ((congrArg SquareRootPoint.Hom.point e₁).trans (rootHom_point ψ (GlobalCut.start ρ))))

/-- The functor is full. -/
theorem full_startFunctor : (startFunctor L ρ).toFunctor.Full where
  map_surjective {a b} μ := by
    have := h.subsingleton_globalCut
    let A := (forgetCurveRoots L ρ).obj a
    let B := (forgetCurveRoots L ρ).obj b
    let u : a.1.rootPoint (cutAt A (GlobalCut.start ρ)) ⟶
        b.1.rootPoint (cutAt B (GlobalCut.start ρ)) := μ.fst
    have hop : A.1.operation = B.1.operation := (operation_eq A).trans (operation_eq B).symm
    -- the maps of algebras agree
    have hv : u.point.map = μ.snd.val := by
      have hw := μ.w
      exact (Category.comp_id _).symm.trans (hw.trans (Category.id_comp _))
    have hp : ∀ i, B.1.points i =
        testHom u.point.map ≫ A.1.points (ModuleOperation.labelMap (eqToHom hop) i) := by
      intro i
      obtain ⟨j, rfl⟩ := labelAt_surjective B i
      refine (congrFun μ.snd.2 ⟨j⟩).symm.trans ?_
      rw [hv]
      refine congrArg (fun l => testHom μ.snd.val ≫ A.1.points l) ?_
      exact congrArg (fun f => ModuleOperation.labelMap f j)
        (eqToHom_trans hop (operation_eq B)).symm
    obtain ⟨f, hf, hf'⟩ := exists_chainHom (h.cutAt_le B) (eqToHom hop)
      (D := cutAt A (GlobalCut.start ρ)) (by rw [cutAt, cutAt, lift_lift, eqToHom_trans])
      u.point hp
    let φ : A ⟶ B := ⟨f, IsHomLift.of_fac' _ _ _ A.2 B.2 (hf.trans (by simp; rfl))⟩
    obtain ⟨χ, hχ, hχ'⟩ := exists_rootHom_eq_at (GlobalCut.start ρ) φ u (hf' _).symm
    refine ⟨χ, ClassicalPrestack.FiberProductPoint.Hom.ext hχ' ?_⟩
    refine CategoryOfElements.ext _ _ _ (Eq.trans ?_ hv)
    exact (congrArg BunPoint.Hom.map (rootHom_point χ (GlobalCut.start ρ))).symm.trans
      (congrArg (fun m => BunPoint.Hom.map (SquareRootPoint.Hom.point m)) hχ')

end IsIdle

omit [IsProper X.hom] in
/-- A root is pushed along a map of points. -/
theorem exists_rootAt_push (P : SquareRootPoint L) {b : BunPoint X G} (t : P.point ⟶ b) :
    ∃ (R : RootAt L b) (m : P ⟶ R.point), m.point = t := by
  obtain ⟨N, hN, sq, hs, m, hm⟩ := exists_squareRootPoint_push P t
  exact ⟨⟨N, hN, sq, hs⟩, m, hm⟩

/-- **Every bundle with a root and a tuple of points is one of a chain.** -/
theorem reachesPoints_startFunctor (L : StackLine (bunStack X G)) (ρ : ModuleOperation.{u + 1}) :
    LanglandsTheory.BunPicard.ReachesPoints (startFunctor L ρ) := by
  rintro ⟨P, ⟨R, x⟩, iso, hl⟩
  have hR : R = P.point.algebra :=
    ClassicalPrestack.FiberProductPoint.base_eq
      (⟨P, ⟨R, x⟩, iso, hl⟩ : ((squareRootGerbe L).prod
        (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).obj)
  subst hR
  let C : GlobalChain.{u, u + 1} X G :=
    LanglandsTheory.SingleBundle.constantBundle (ρ := ρ) (fun i => x ⟨i⟩) P.point.torsor
  let A : (curveFibre X G ρ).obj := ⟨C, rfl⟩
  have ht : ∀ D : GlobalCut ρ, ∃ t : P.point ⟶ (cutFunctor D).obj A, t.map = 𝟙 _ := fun D =>
    LanglandsTheory.SingleBundle.exists_toCut _ P.point.torsor (cutAt A D).1 (cutAt A D).2
  choose t ht using ht
  choose Rt n hn using fun D => exists_rootAt_push P (t D)
  obtain ⟨m, hm⟩ := exists_withRootsHom A Rt (GlobalCut.start ρ)
  let a := withRoots A Rt
  let f : P ⟶ ((startFunctor L ρ).obj a).fst := n (GlobalCut.start ρ) ≫ m
  have hf : (squareRootGerbe L).p.IsHomLift (𝟙 P.point.algebra) f :=
    IsHomLift.of_fac' _ _ _ rfl rfl (by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      refine (congrArg BunPoint.Hom.map (SquareRootPoint.comp_point _ _)).trans ?_
      exact (congrArg₂ (fun u v => BunPoint.Hom.map (u ≫ v)) (hn _) hm).trans
        ((congrArg BunPoint.Hom.map (Category.comp_id (t (GlobalCut.start ρ)))).trans (ht _)))
  have : IsIso f := LanglandsTheory.BunPicard.isIso_of_isHomLift_id _ f (R := P.point.algebra)
  have hf' := IsHomLift.lift_id_inv_isIso (squareRootGerbe L).p P.point.algebra f
  have hid : (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).p.IsHomLift (𝟙 P.point.algebra)
      (𝟙 ((startFunctor L ρ).obj a).snd) := IsHomLift.id rfl
  obtain ⟨μ, hμ, -, -⟩ := LanglandsTheory.BunPicard.exists_prod_hom
    (P := (startFunctor L ρ).obj a) (Q := ⟨P, ⟨P.point.algebra, x⟩, iso, hl⟩)
    (R := P.point.algebra) (inv f) (𝟙 ((startFunctor L ρ).obj a).snd) (hφ := hf') (hψ := hid)
  exact ⟨a, μ, hμ⟩

/-- **Over an operation by which no Hecke colour acts chains with roots are bundles with roots
and tuples of points.** -/
theorem isEquivalence_fibre_startFunctor (h : IsIdle ρ) (L : StackLine (bunStack X G))
    (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (startFunctor L ρ) R)).IsEquivalence :=
  have := h.faithful_startFunctor (L := L)
  have := h.full_startFunctor (L := L)
  LanglandsTheory.BunPicard.isEquivalence_fibre_of_fullyFaithful (startFunctor L ρ)
    (reachesPoints_startFunctor L ρ) R

end SatakeTheory.ModuleFibre

end
