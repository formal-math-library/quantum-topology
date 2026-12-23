import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Iso
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClass
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.DeltaSocle
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.RestrictionInjective
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.Classes
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ThetaChart

/-!
# A class into a delta module seen on one chart is seen on every chart through it

On a chart where a quasi-coherent module is the delta module of a coordinate subspace of
codimension `q`, restriction in degree `q` to an open meeting the subspace is injective, so a
class seen on one chart is seen on every open through one of its points of the subspace. The
surjectivity on cells of `ThetaChart` also holds for the part of the structure sheaf of one
dimension.

## Main results

* `SatakeTheory.restriction_ne_zero_of_delta`: passing to another open.
* `SatakeTheory.reaches_deltaCell_of_part`: the surjection for one part.
* `SatakeTheory.finrank_ext_deltaCell_part_le`: the dimension on a cell.
-/

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
  Opposite DerivedGeometry ClassicalLanglands LanglandsStatement SatakePackage.LanglandsStatement
  LanglandsSatake SatakePackage.LanglandsSatake Semipurity SatakePackage.Semipurity SheafOfModules

noncomputable section

namespace SatakePackage.SatakeTheory

attribute [local instance] sectionsAlgebra operatorsRing SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  (hpoly : Function.Bijective
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))
  (S : Set (Fin n)) {A : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [Smooth X.hom] [CharZero k] in
/-- A function invertible at a point where some coordinates vanish is not in their ideal. -/
theorem notMem_span_coord_of_mem_basicOpen {x : X.left} (hxU : x ∈ U)
    (hx : ∀ i ∈ S, x ∉ X.left.basicOpen (c.coord i)) {f : Γ(X.left, U)}
    (hf : x ∈ X.left.basicOpen f) : f ∉ Ideal.span (c.coord '' S) := by
  intro hmem
  have hle : Ideal.span (c.coord '' S) ≤ (IsLocalRing.maximalIdeal (X.left.presheaf.stalk x)).comap
      (X.left.presheaf.germ U x hxU).hom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    exact fun hu => hx i hi ((X.left.mem_basicOpen _ x hxU).2 hu)
  exact hle hmem ((X.left.mem_basicOpen f x hxU).1 hf)

variable (hA : isQuasicoherentDModule X A)
  (E : IsDeltaOn A hU c S)

include hU hpoly hA E in
/-- **A class seen on a delta chart is seen on an open through a point of the subspace.** -/
theorem restriction_ne_zero_of_delta {s : ℕ} (hs : S.ncard = s)
    (v : Ext.{u} (structureModule X) A s)
    (hv : (Ext.mk₀ (sectionsSupportedInι (structureModule X) U)).comp v (zero_add s) ≠ 0)
    {V : X.left.Opens} {x : X.left} (hxU : x ∈ U) (hxV : x ∈ V)
    (hx : ∀ i ∈ S, x ∉ X.left.basicOpen (c.coord i)) :
    (Ext.mk₀ (sectionsSupportedInι (structureModule X) V)).comp v (zero_add s) ≠ 0 := by
  classical
  have : HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))) :=
    CategoryTheory.hasExt_of_enoughProjectives _
  have : IsNoetherianRing Γ(X.left, U) :=
    isNoetherianRing_of_ringEquiv (MvPolynomial (Fin n) k)
      (AlgEquiv.ofBijective _ hpoly).toRingEquiv
  obtain ⟨f, hfV, hxf⟩ := hU.exists_basicOpen_le (⟨x, hxV⟩ : V) hxU
  have hs' : Fintype.card S = s := by rw [← hs, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let e : Fin s ↪ Fin n :=
    (Fintype.equivFinOfCardEq hs').symm.toEmbedding.trans (Function.Embedding.subtype _)
  have heS : Set.range e = S := by
    ext i
    exact ⟨fun ⟨j, hj⟩ => hj ▸ ((Fintype.equivFinOfCardEq hs').symm j).2,
      fun hi => ⟨Fintype.equivFinOfCardEq hs' ⟨i, hi⟩, by simp [e]⟩⟩
  have hprime : (Ideal.span (c.coord '' S)).IsPrime := by
    rw [← heS, ← Set.range_comp]
    exact isPrime_span_coord c hpoly e
  obtain ⟨E⟩ := E
  obtain ⟨ε, -, -, hnil, -, -, -⟩ := exists_deltaSocle hU c E
  have hinj := injective_mulOn_smul_of_deltaEquiv hU c E (f := f)
    (isSMulRegular_iff_right_eq_zero_of_smul.2 fun b hb => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      change Ideal.Quotient.mk _ (f * b) = 0 at hb
      rw [Ideal.Quotient.eq_zero_iff_mem] at hb
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hprime.mem_or_mem hb).resolve_left
        (notMem_span_coord_of_mem_basicOpen c S hxU hx hxf)))
  intro h0
  refine hv (ext_eq_zero_of_restriction_eq_zero hU c hA e (f := f) (fun j t => ?_)
    (fun t ht => hinj (ht.trans (smul_zero _).symm)) _ ?_)
  · obtain ⟨a, ha⟩ := hnil (e j) (heS ▸ ⟨j, rfl⟩) t
    exact ⟨a, by rw [map_pow]; exact ha⟩
  · rw [Ext.mk₀_comp_mk₀_assoc, sectionsSupportedInOfLE_ι,
      ← sectionsSupportedInOfLE_ι (structureModule X) hfV, ← Ext.mk₀_comp_mk₀_assoc, h0,
      Ext.comp_zero]

variable [IsAlgClosed k] {m : ℕ} (e : Fin m ↪ Fin n) (hS : S ⊆ Set.range e) {C : Set X.left}
  (hC : IsLocallyClosed C)
  (hCeq : C = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j)))) (N : ℕ)

omit [CharZero k] [IsAlgClosed k] hU in
include hCeq in
/-- The extension by zero from a cell in one part sees that part only. -/
theorem isIso_extendByZero_map_retraction (hN : U ≤ dimensionLocus X N) :
    IsIso ((extendByZero hC).map (structureModuleRetraction X N)) := by
  have := isIso_extendByZero_map_sectionsSupportedInι hC (U := dimensionLocus X N)
    ((hCeq ▸ Set.sdiff_subset : C ⊆ U).trans (SetLike.coe_subset_coe.2 hN)) (structureModule X)
  refine IsIso.of_isIso_fac_left (f := (extendByZero hC).map
    (sectionsSupportedInι (structureModule X) (dimensionLocus X N)))
    (h := 𝟙 _) ?_
  rw [← Functor.map_comp, sectionsSupportedInι_retraction_self]
  exact (extendByZero hC).map_id _

omit [IsAlgClosed k] in
include hU hpoly hS hCeq E in
/-- A cell sees a delta module in one degree, with values in one part as well. -/
theorem subsingleton_ext_deltaCell_part (hA' : IsCoherentDModule A) {q : ℕ}
    (hq : q + S.ncard ≠ 2 * m) :
    Subsingleton (Ext.{u} ((extendByZero hC).obj A) (structureModuleOfDim X N) q) := by
  have := subsingleton_ext_deltaCell hU c hpoly S hA' E e hS hC hCeq hq
  refine Function.Injective.subsingleton (f := fun z : Ext.{u} ((extendByZero hC).obj A)
    (structureModuleOfDim X N) q => z.comp
      (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X N))) (add_zero q))
    fun z z' h => ?_
  have h' := congrArg (fun w => Ext.comp w (Ext.mk₀ (structureModuleRetraction X N)) (add_zero q)) h
  simpa [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    sectionsSupportedInι_retraction_self] using h'

include hU hpoly hS hCeq E in
/-- A cell sees a delta module in a space of dimension at most one. -/
theorem finrank_ext_deltaCell_part_le (hA' : IsCoherentDModule A) (q : ℕ) :
    Module.Finite k (Ext.{u} ((extendByZero hC).obj A) (structureModuleOfDim X N) q) ∧
      Module.finrank k (Ext.{u} ((extendByZero hC).obj A) (structureModuleOfDim X N) q) ≤ 1 := by
  by_cases hq : q + S.ncard = 2 * m
  · have : HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))) :=
      CategoryTheory.hasExt_of_enoughProjectives _
    have : IsNoetherianRing Γ(X.left, U) :=
      isNoetherianRing_of_ringEquiv (MvPolynomial (Fin n) k)
        (AlgEquiv.ofBijective _ hpoly).toRingEquiv
    obtain ⟨E⟩ := E
    obtain ⟨F⟩ := nonempty_linearEquiv_deltaModule hU c S e hS
      (isChartModule_of_isCoherentDModule U hU hA') E hC hCeq (isPrime_span_coord c hpoly e) hq
    let ι := sectionsSupportedInι (structureModule X) (dimensionLocus X N)
    let f := F.toLinearMap ∘ₗ Ext.postcompOfLinear (Ext.mk₀ ι) k ((extendByZero hC).obj A)
      (add_zero q)
    have hf : Function.Injective f := F.injective.comp fun z z' h => by
      have h' := congrArg
        (fun w => Ext.comp w (Ext.mk₀ (structureModuleRetraction X N)) (add_zero q)) h
      simpa [ι, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
        sectionsSupportedInι_retraction_self] using h'
    exact ⟨Module.Finite.of_injective f hf,
      (LinearMap.finrank_le_finrank_of_injective hf).trans_eq (Module.finrank_self k)⟩
  · have := subsingleton_ext_deltaCell_part hU c hpoly S E e hS hC hCeq N hA' hq
    exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton]; exact zero_le_one⟩

variable {s : ℕ} (hs : S.ncard = s) (v : Ext.{u} (structureModuleOfDim X N) A s)

include hU hpoly hS hCeq E hs in
/-- **On a cell inside the support a class out of one part reaches every class.** -/
theorem reaches_deltaCell_of_part (hA' : IsCoherentDModule A) (hN : U ≤ dimensionLocus X N)
    (hv : (Ext.mk₀ (sectionsSupportedInOfLE (structureModule X) hN)).comp v (zero_add s) ≠ 0) :
    Reaches hC v (structureModuleOfDim X N) := by
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf X) hC
  let Ψ := extendByZero (R := differentialOperatorSheaf X) hC
  let ι := sectionsSupportedInι (structureModule X) (dimensionLocus X N)
  let ρ := structureModuleRetraction X N
  have hιρ : ι ≫ ρ = 𝟙 _ := sectionsSupportedInι_retraction_self N
  have hv' : (Ext.mk₀ (sectionsSupportedInι (structureModule X) U)).comp
      ((Ext.mk₀ ρ).comp v (zero_add s)) (zero_add s) ≠ 0 := by
    rwa [← sectionsSupportedInOfLE_ι (structureModule X) hN, Ext.mk₀_comp_mk₀_assoc,
      Category.assoc, hιρ, Category.comp_id]
  have := isIso_extendByZero_map_retraction c e hC hCeq N hN
  change ∀ q r (hqr : s + q = r), Function.Surjective
    fun b : Ext ((extendByZero hC).obj A) (structureModuleOfDim X N) q =>
      (Strata.restrictedClass hC v).comp b hqr
  intro q r hqr x
  obtain ⟨b, hb⟩ := surjective_restrictedClass_comp_deltaCell hU c hpoly S hA' E e hS hC hCeq hs
    ((Ext.mk₀ ρ).comp v (zero_add s)) hv' q r hqr
    ((Ext.mk₀ (Ψ.map ρ)).comp (x.comp (Ext.mk₀ ι) (add_zero r)) (zero_add r))
  refine ⟨b.comp (Ext.mk₀ ρ) (add_zero q), ?_⟩
  dsimp only at hb ⊢
  have hb' : (Ext.mk₀ (Ψ.map ρ)).comp ((Strata.restrictedClass hC v).comp b hqr) (zero_add r) =
      (Ext.mk₀ (Ψ.map ρ)).comp (x.comp (Ext.mk₀ ι) (add_zero r)) (zero_add r) := by
    refine Eq.trans ?_ hb
    rw [Strata.restrictedClass, Strata.restrictedClass, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Ext.comp_assoc (Ext.mk₀ _) _ _ (zero_add s) hqr (by omega)]
  have hcancel := congrArg (fun z => (Ext.mk₀ (inv (Ψ.map ρ))).comp z (zero_add r)) hb'
  simp only [Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, Ext.mk₀_id_comp] at hcancel
  rw [← Ext.comp_assoc (Strata.restrictedClass hC v) b (Ext.mk₀ ρ) hqr (add_zero q) (by omega),
    hcancel, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hιρ, Ext.comp_mk₀_id]

end SatakePackage.SatakeTheory

end
