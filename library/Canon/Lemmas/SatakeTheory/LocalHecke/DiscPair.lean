import Canon.Lemmas.LanglandsTheory.RelativeDet.PushedLine
import Canon.Lemmas.LanglandsTheory.RunPush.SectionsBaseChange
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.DiscQuotientChange
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.ParamChange

/-!
# The relative determinant of two bundles on a disc identified off its points

Two torsors on a disc around points restrict to one torsor on the disc with all the points
punctured.  For a connected reductive group in characteristic zero the relative determinant of their
adjoint sections, with the pairs that agree on the punctured disc, is a line; it pulls back along
maps of discs that take points to points, by a semilinear map whose values span.

## Main definitions and results

* `SatakeTheory.LocalHecke.discDet`: the relative determinant, with `invertible_discDet`.
* `SatakeTheory.LocalHecke.exists_pushMap_of_disc`: its pullback.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open LanglandsStatement LanglandsStatement.RelativeDet LanglandsStatement.ChainPoint
  LanglandsSpectral LanglandsTheory
open LanglandsStatement.RankedDet (IsStage Stage)
open BeilinsonDrinfeldGrassmannian (IsBandIdeal)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {D : PuncturedDiscData X} (hD : D.punctured = ∅) {f : D ⟶ punctureAll D}
  (hf : f.map = 𝟙 D.algebra)
  {P₀ P₁ : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {Q : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (punctureAll D)))}
  {e₀ : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q P₀}
  {e₁ : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q P₁}
  {Γ : Submodule (PuncturedDiscData.functionsFunctor.obj D : Type u)
    (DiscSections D P₀ × DiscSections D P₁)}
  (hΓ : ∀ p, p ∈ Γ ↔ DiscSections.pullback f e₀ p.1 = DiscSections.pullback f e₁ p.2)

variable (Γ) in
/-- The relative determinant of the adjoint sections of two bundles on a disc. -/
def discDet : ModuleCat.{u} D.algebra :=
  letI : AddCommGroup (relativeDetLine D.algebra (graphsFunctionsIdeal D) Γ) :=
    Module.addCommMonoidToAddCommGroup D.algebra
  ModuleCat.of D.algebra (relativeDetLine D.algebra (graphsFunctionsIdeal D) Γ)

/-- The maps for all common lattices of an element of the relative determinant. -/
def discDet.family (ω : discDet Γ) : Family D.algebra (graphsFunctionsIdeal D) Γ :=
  ω.1

include hH hD hf hΓ

/-- Either member of an agreeing pair of adjoint sections determines the other. -/
theorem eq_zero_of_mem_pairs : (∀ p ∈ Γ, p.1 = 0 → p = 0) ∧ ∀ p ∈ Γ, p.2 = 0 → p = 0 := by
  let b := Module.finBasis k (adjointComodule k H)
  let hdet := hH.det_coeff_adjointComodule b
  let := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
  have hI := isBandIdeal_graphs hD f hf
  exact ⟨eq_zero_of_fst_eq_zero hΓ (isLatticeMap_pullback _ b hdet e₁) hI,
    eq_zero_of_snd_eq_zero hΓ (isLatticeMap_pullback _ b hdet e₀) hI⟩

/-- The agreeing pairs with first member in a large power of the ideal of the graphs are a
stage. -/
theorem exists_isStage_pairs : ∃ N, ∀ e, N ≤ e →
    IsStage D.algebra (graphsFunctionsIdeal D) Γ (powerStage (graphsFunctionsIdeal D) Γ e)
      (Module.finrank k (adjointComodule k H) * (e * D.points.card)) := by
  let b := Module.finBasis k (adjointComodule k H)
  let hdet := hH.det_coeff_adjointComodule b
  let := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
  obtain ⟨N, hN⟩ := exists_forall_isStage_powerStage hΓ (isLatticeMap_pullback _ b hdet e₀)
    (isLatticeMap_pullback _ b hdet e₁) (isBandIdeal_graphs hD f hf) (isMonogenicOfDegree_graphs hD)
  exact ⟨N, fun e he => (hN e he).1⟩

/-- Every common lattice contains the agreeing pairs over all large powers of the ideal of the
graphs. -/
theorem exists_powerStage_le_pairs (L : CommonLattice D.algebra (graphsFunctionsIdeal D) Γ) :
    ∃ N, ∀ e, N ≤ e → powerStage (graphsFunctionsIdeal D) Γ e ≤ L.pairs := by
  let b := Module.finBasis k (adjointComodule k H)
  let hdet := hH.det_coeff_adjointComodule b
  let := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
  have hr₁ := isLatticeMap_pullback _ b hdet e₁
  obtain ⟨N, hN⟩ := L.2.2.1.2.2
  exact ⟨N, fun e he => exists_powerStage_le (r := DiscSections.pullback f e₀) hΓ hr₁
    (isBandIdeal_graphs hD f hf) L.2.1 hN he⟩

/-- Two common lattices contain a stage. -/
theorem exists_stage_le_pairs (L M : CommonLattice D.algebra (graphsFunctionsIdeal D) Γ) :
    ∃ s : Stage D.algebra (graphsFunctionsIdeal D) Γ, s.1.1 ≤ L.pairs ∧ s.1.1 ≤ M.pairs := by
  obtain ⟨N, hN⟩ := exists_isStage_pairs hH hD hf hΓ
  obtain ⟨NL, hL⟩ := exists_powerStage_le_pairs hH hD hf hΓ L
  obtain ⟨NM, hM⟩ := exists_powerStage_le_pairs hH hD hf hΓ M
  exact ⟨⟨(_, _), hN (N + NL + NM) (by omega)⟩, hL _ (by omega), hM _ (by omega)⟩

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] hH hD hf hΓ in
/-- The ideal of the graphs contains a power of itself. -/
theorem exists_pow_graphs_le : ∃ a, graphsFunctionsIdeal D ^ a ≤ graphsFunctionsIdeal D :=
  ⟨1, (pow_one _).le⟩

/-- **The relative determinant of two bundles on a disc identified off its points is a line.** -/
theorem invertible_discDet : Module.Invertible D.algebra (discDet Γ) :=
  invertible_relativeDetLine (eq_zero_of_mem_pairs hH hD hf hΓ).1
    (eq_zero_of_mem_pairs hH hD hf hΓ).2
    (fun L M => (exists_stage_le_pairs hH hD hf hΓ L M).elim fun s hs =>
      ⟨ofStage exists_pow_graphs_le s, hs⟩)
    (ofStage exists_pow_graphs_le
      ⟨(_, _), (exists_isStage_pairs hH hD hf hΓ).choose_spec _ le_rfl⟩)

variable {D' : PuncturedDiscData X} (hD' : D'.punctured = ∅) {f' : D' ⟶ punctureAll D'}
  (hf' : f'.map = 𝟙 D'.algebra)
  {P₀' P₁' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  {Q' : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (punctureAll D')))}
  {e₀' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f')) Q' P₀'}
  {e₁' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f')) Q' P₁'}
  {Γ' : Submodule (PuncturedDiscData.functionsFunctor.obj D' : Type u)
    (DiscSections D' P₀' × DiscSections D' P₁')}
  (hΓ' : ∀ p, p ∈ Γ' ↔ DiscSections.pullback f' e₀' p.1 = DiscSections.pullback f' e₁' p.2)
  {g : D ⟶ D'}
  (t₀ : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map g)) P₀' P₀)
  (t₁ : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map g)) P₁' P₁)
  {gq : punctureAll D ⟶ punctureAll D'}
  (t : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map gq)) Q' Q)
  (h₀ : t.hom ≫ e₀.hom = e₀'.hom ≫ t₀.hom) (h₁ : t.hom ≫ e₁.hom = e₁'.hom ≫ t₁.hom)

include hΓ' h₀ h₁

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] hH hD hf in
/-- **Agreeing pairs go to agreeing pairs** along maps of the bundles that commute with the
restrictions off the points. -/
theorem pullback_mem_pairs {p : DiscSections D P₀ × DiscSections D P₁} (hp : p ∈ Γ) :
    (DiscSections.pullback g t₀ p.1, DiscSections.pullback g t₁ p.2) ∈ Γ' := by
  let a₀ : SchemeTorsor.MapOver (functionsTestHom X (g ≫ f')) Q' P₀ :=
    e₀'.compOver t₀ (functionsTestHom_comp g f' _ rfl)
  let a₁ : SchemeTorsor.MapOver (functionsTestHom X (g ≫ f')) Q' P₁ :=
    e₁'.compOver t₁ (functionsTestHom_comp g f' _ rfl)
  refine (hΓ' _).2 ((DiscSections.pullback_pullback t₀ e₀' a₀ rfl p.1).trans (Eq.trans ?_
    (DiscSections.pullback_pullback t₁ e₁' a₁ rfl p.2).symm))
  exact (DiscSections.pullback_pullback e₀ t a₀ h₀ p.1).symm.trans
    ((congrArg (DiscSections.pullback gq t) ((hΓ p).1 hp)).trans
      (DiscSections.pullback_pullback e₁ t a₁ h₁ p.2))

include hD' hf'

/-- **The adjoint sections of the two bundles change their parameters** along maps of discs that
take points to points. -/
theorem isParamChange_of_disc (hg : ∀ p ∈ D.points, testHom g.map ≫ p ∈ D'.points) :
    letI := g.map.hom.toRingHom.toAlgebra
    IsParamChange (PuncturedDiscData.functionsFunctor.map g).hom.toRingHom
      (DiscSections.pullbackₛₗ g t₀) (DiscSections.pullbackₛₗ g t₁) (graphsFunctionsIdeal D)
      (graphsFunctionsIdeal D') Γ Γ' :=
  letI := g.map.hom.toRingHom.toAlgebra
  have hA := eq_zero_of_mem_pairs hH hD hf hΓ
  have hB := eq_zero_of_mem_pairs hH hD' hf' hΓ'
  { map_algebraMap := fun r => PuncturedDiscData.functionsFunctor_baseHom g r
    exists_pow_le := exists_pow_graphsFunctionsIdeal_le g hg
    exists_quotient_change := fun e => exists_quotient_change_functions g hD hD' hg e
    isBaseChangeMap₀ := isBaseChangeMap_pullback t₀
    isBaseChangeMap₁ := isBaseChangeMap_pullback t₁
    mem := fun _ hp => pullback_mem_pairs hΓ hΓ' t₀ t₁ t h₀ h₁ hp
    injective₀ := hA.1
    injective₁ := hA.2
    injective₀' := hB.1
    injective₁' := hB.2
    directed := fun s t => exists_stage_le_pairs hH hD hf hΓ (ofStage exists_pow_graphs_le s)
      (ofStage exists_pow_graphs_le t)
    directed' := fun s t => exists_stage_le_pairs hH hD' hf' hΓ' (ofStage exists_pow_graphs_le s)
      (ofStage exists_pow_graphs_le t) }

set_option linter.unusedSectionVars false in
/-- **The relative determinant pulls back** along maps of discs that take points to points, by a
semilinear map whose values span. -/
theorem exists_pushMap_of_disc (hg : ∀ p ∈ D.points, testHom g.map ≫ p ∈ D'.points) :
    ∃ p : discDet Γ →ₛₗ[g.map.hom.toRingHom] discDet Γ',
      Submodule.span D'.algebra (Set.range p) = ⊤ ∧ ∀ a b,
        IsPushedBy (DiscSections.pullbackₛₗ g t₀) (DiscSections.pullbackₛₗ g t₁)
          (discDet.family a) (discDet.family b) ↔ b = p a :=
  exists_pushMap (isParamChange_of_disc hH hD hf hΓ hD' hf' hΓ' t₀ t₁ t h₀ h₁ hg) le_rfl
    exists_pow_graphs_le exists_pow_graphs_le
    (fun L => (exists_stage_le_pairs hH hD hf hΓ L L).imp fun _ h => h.1)
    (fun L => (exists_stage_le_pairs hH hD' hf' hΓ' L L).imp fun _ h => h.1)
    ⟨(_, _), (exists_isStage_pairs hH hD hf hΓ).choose_spec _ le_rfl⟩

end SatakeTheory.LocalHecke

end
