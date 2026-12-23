import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptModule
import Canon.Lemmas.MainEquivalence.Families.ConstantValues
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleEdges
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.Relabelling
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanUniversal

/-!
# Arrows by which no Hecke colour acts, read at points

Chains at the module move by equivalences to the end of an operation by which no Hecke colour acts.
So an arrow of the automorphic family over such an operation is read at the module, at any points of
any space, as a coCartesian arrow.

## Main results

* `SatakeTheory.MainEquivalence.isCoCartesianEdge_span_of_isIdle`
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.CoarseFunctor
open SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.MainEquivalence

section Constant

variable {Z : SSet.{w}} {n : ℕ} {σ : ComposableArrows FinPtd.{w} n}

instance isIso_constantPartPoint (x : SubOperation (𝟭 FinPtd.{w}) σ) :
    IsIso (constantPartPoint Z x) := by
  have e : constantPartPoint Z x ≫ pullback.snd _ _ = lift
      (SSet.const (nerveEquiv.symm ((SubOperation.toOperation σ).obj x))) (𝟙 Z) :=
    pullback.lift_snd _ _ _
  refine ⟨pullback.snd _ _ ≫ snd _ _, constantPartPoint_snd Z x, pullback.hom_ext
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ((comp_lift _ _ _).trans
    (Eq.trans (congrArg₂ lift ?_ (Category.comp_id _)) (lift_comp_fst_snd _))))
  exact (SSet.comp_const _ _).trans ((SSet.comp_const _ _).symm.trans pullback.condition)

/-- Over one space transports are equivalences. -/
theorem isEquivalence_constantTransport {B E : SSet.{w}} {b : Z ⟶ B} (p : E ⟶ B ⊗ NFin.{w})
    {x y : SubOperation (𝟭 FinPtd.{w}) σ} (f : x ⟶ y) :
    ((constantTransport f b).pullFunctor p).IsEquivalence := by
  have : IsIso (constantTransport f b).target := by
    have : IsIso (pullback.snd (SSet.const (nerveEquiv.symm ((SubOperation.toOperation σ).obj x)) :
        Δ[0] ⟶ _) (constantOperations Z) ≫ snd _ _) :=
      IsIso.of_isIso_fac_left (constantPartPoint_snd Z x)
    exact IsIso.comp_isIso
  exact isEquivalence_sectionsFunctor_of_isIso (constantTransport f b).target _

end Constant

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

omit [CharZero k] in
/-- **Objects correspond** along maps of operations at the module that keep the nodes. -/
theorem objectsCorrespond_of_isNodeBijective {ρ ρ' : ModuleOperation.{u + 1}} (o : ρ ⟶ ρ')
    (ho : IsNodeBijective o) :
    ObjectsCorrespond χ hχ hG (ModuleOperation.toOperation.map o) := by
  intro R _
  refine isEquivalence_fiber_operationTransport_of_backLift
    (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) _ R
    fun y hy _ => ?_
  obtain ⟨A, rfl, rfl⟩ := exists_left_of_module χ hχ y ρ' hy
  obtain ⟨x, m, hm⟩ := exists_isStronglyCartesian_left χ hχ A ho
  exact ⟨x, m, backLift_of_isStronglyCartesian hm⟩

omit [CharZero k] in
/-- Objects correspond from an operation by which no Hecke colour acts to its end. -/
theorem objectsCorrespond_of_isIdle {Y Y' : HeckeActionOperad.{u + 1}} {f : Y ⟶ Y'}
    (hf : IsIdle (mapOperation f)) {g : Y' ⟶ Y'} (hg : g = 𝟙 Y')
    {r : Fin (HeckeActionOperad.toFinPtd.obj Y').card}
    (hr : r = ModuleOperation.modulePosition Y')
    (o : (⟨Y, Y', f, r⟩ : HeckeOperation.{u}) ⟶ ⟨Y', Y', g, r⟩) (ho : o.post = 𝟙 Y') :
    ObjectsCorrespond χ hχ hG o := by
  subst hg hr
  refine objectsCorrespond_of_isNodeBijective hG (ρ := mapOperation f)
    (ρ' := identityOperation Y') o (.of_actingInputs_eq_empty _ hf
      (isIdle_identityOperation Y') ?_)
  rw [show ModuleOperation.labelMap (ρ := mapOperation f) (ρ' := identityOperation Y') o =
    fun i => i from congrArg HeckeActionOperad.Hom.label ho]
  exact Function.bijective_id

variable {D : Type (u + 1)} [Category.{0} D] {Ψ : D ⥤ HeckeActionOperad.{u + 1}}
  {Φ : D ⥤ FinPtd.{u + 1}}
  (ι : PositionEmbedding Φ (Ψ ⋙ HeckeActionOperad.toFinPtd) (𝟭 FinPtd.{u + 1}))
  {Z : SSet.{u + 1}} {b : Z ⟶ DGAlgebra k} (hb : leftFibrations b)
  (α : pullback (nerveMap (KeptOperation.toKept ι)) (constantOperations Z) ⟶
    dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ))
  (hω : α ≫ globalOperations χ hχ = pullback.fst _ _ ≫
    nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ HeckeActionOperad.toFinPtd))
  (hβ : α ≫ globalAlgebras χ hχ = pullback.snd _ _ ≫ snd _ _ ≫ b)

include hG hb in
/-- **An arrow by which no Hecke colour acts**, with universal values, is read at the module as a
coCartesian arrow. -/
theorem isCoCartesianEdge_span_of_isIdle
    {e : (pullback (nerveMap Ψ) (globalProjection χ hχ)) _⦋1⦌}
    (he : IsUniversalGlobalEdge χ hχ
      ((pullback.snd (nerveMap Ψ) (globalProjection χ hχ)).app _ e))
    {c d : D} {f : c ⟶ d} (hf : (pullback.fst (nerveMap Ψ) (globalProjection χ hχ)).app _ e =
      ComposableArrows.mk₁ f)
    (hidle : IsIdle (mapOperation (Ψ.map f)))
    (hd : ∀ r, ι.toFun d r = ModuleOperation.modulePosition (Ψ.obj d)) :
    IsCoCartesianEdge (constantFamily.proj b (moduleFamilyProj k))
      ((correspondenceFamily.span ι (moduleFamilyProj k) α hω hβ).app _ e) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hW := leftFibrations_globalOperations χ hχ hG
  have hZ := leftFibrations_constantOperations hb
  have hu : IsUniversalEdge (constantOperations Z) (snd _ _ ≫ b) (moduleFamilyProj k)
      ((correspondenceFamily.span ι (moduleFamilyProj k) α hω hβ).app _ e) := by
    refine isUniversalEdge_span ι α hω hβ (isCoCartesianFamily_moduleFamilyProj k) hW hZ he hf
      fun r => Or.inr ⟨⟨constantTransport _ b, isEquivalence_constantTransport _ _⟩, ?_⟩
    obtain ⟨T⟩ := exists_partTransport hW
      ((SubOperation.span ι (ComposableArrows.mk₁ f)).map (pushHom r))
    exact ⟨T, isEquivalence_pullFunctor_of_objectsCorrespond χ hχ hG
      (objectsCorrespond_of_isIdle hG hidle (Ψ.map_id d) (hd r) _ (Ψ.map_id d)) T⟩
  have hq := (isSymmetricMonoidal_constantFamily hb hp hpart).isCoCartesianFibration
  exact (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).2
    (isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_of_isUniversalEdge hZ hu))

end SatakeTheory.MainEquivalence

end
