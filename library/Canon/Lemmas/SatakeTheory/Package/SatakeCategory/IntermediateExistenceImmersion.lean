import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageConnectionHolonomic
import Canon.Lemmas.ClassicalLanglands.DModule.TransferCharts
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SliceDelta
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionHolonomic
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.ConjugateDirectImage
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OperatorRing
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.IntermediateExistence
import Canon.Lemmas.SatakeCategory.DeltaReindex

/-!
# The intermediate extension of the structure sheaf of an immersed smooth scheme

Along an immersion `f : Z → X` of smooth schemes the module `f_* (D_{X←Z} ⊗ O_Z)` is holonomic,
has no sections off the closure of `Z` or supported on its boundary, and is the delta module of
`Z` in adapted coordinates, as it is generated there by the image of `1`. So it contains the
intermediate extension of the structure sheaf of `Z`, which therefore exists.

## Main results

* `ClassicalLanglands.nonempty_deltaEquiv_of_isGeneratedAlong`
* `ClassicalLanglands.exists_isIntermediateExtensionOfStructure_of_isImmersion`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

attribute [local instance] sectionsAlgebra opRing

attribute [local instance 2000] opModule

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

/-- The indices outside the image of the second summand are those in the image of the first. -/
theorem compl_range_natAdd (r d : ℕ) :
    (Set.range (Fin.natAdd r : Fin d → Fin (r + d)))ᶜ = Set.range (Fin.castAdd d) := by
  ext i
  induction i using Fin.addCases with
  | left i =>
    refine ⟨fun _ => ⟨i, rfl⟩, fun _ ⟨l, hl⟩ => ?_⟩
    have := congrArg Fin.val hl
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  | right j =>
    refine ⟨fun h => (h ⟨j, rfl⟩).elim, fun ⟨l, hl⟩ => ?_⟩
    have := congrArg Fin.val hl
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} (f : Z ⟶ X)
  [IsImmersion f.left]

omit [CharZero k] [IsImmersion f.left] in
/-- In adapted coordinates the subscheme is the common zero locus of the last ones. -/
theorem mem_range_iff_forall_notMem_basicOpen {U : X.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f.left ⁻¹ᵁ U)) (hπ : Function.Surjective (preimageSections f U))
    {r d : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d))
    (hker : RingHom.ker (preimageSections f U) = c.subspaceIdeal) {y : X.left} (hy : y ∈ U) :
    y ∈ Set.range f.left ↔ ∀ j, y ∉ X.left.basicOpen (c.coord (.inr j)) := by
  refine ⟨fun ⟨z, hz⟩ j hj => ?_, fun h => ?_⟩
  · subst hz
    have hz' : z ∈ f.left ⁻¹ᵁ X.left.basicOpen (c.coord (.inr j)) := hj
    rw [Scheme.preimage_basicOpen, ← preimageSections_apply, RingHom.mem_ker.1
      (hker.ge (Ideal.subset_span ⟨j, rfl⟩)), Scheme.basicOpen_zero] at hz'
    exact hz'
  · let q := hU.primeIdealOf ⟨y, hy⟩
    have hq : RingHom.ker (preimageSections f U) ≤ q.asIdeal := by
      rw [hker]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      by_contra hna
      have hpre : q ∈ hU.fromSpec ⁻¹ᵁ X.left.basicOpen (c.coord (.inr j)) := by
        rw [hU.fromSpec_preimage_basicOpen]
        exact hna
      have hmem : hU.fromSpec q ∈ X.left.basicOpen (c.coord (.inr j)) := hpre
      rw [hU.fromSpec_primeIdealOf] at hmem
      exact h j hmem
    obtain ⟨p, hp⟩ : q ∈ Set.range (PrimeSpectrum.comap (preimageSections f U).toRingHom) := by
      rw [range_comap_of_surjective _ _ hπ]
      exact hq
    refine ⟨hV.fromSpec p, ?_⟩
    calc f.left (hV.fromSpec p) = (hV.fromSpec ≫ f.left) p := rfl
      _ = (Spec.map (f.left.appLE U (f.left ⁻¹ᵁ U) le_rfl) ≫ hU.fromSpec) p := by
        rw [hU.SpecMap_appLE_fromSpec f.left hV le_rfl]
      _ = hU.fromSpec q := congrArg hU.fromSpec hp
      _ = y := hU.fromSpec_primeIdealOf ⟨y, hy⟩

variable [Smooth Z.hom] [Smooth X.hom]

omit [IsImmersion f.left] [Smooth Z.hom] [Smooth X.hom] in
/-- A module generated along the subscheme by a copy of its functions is, in adapted coordinates,
the delta module. -/
theorem nonempty_deltaEquiv_of_isGeneratedAlong
    {B : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f.left ⁻¹ᵁ U)) (hπ : Function.Surjective (preimageSections f U))
    {r d : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d))
    (hker : RingHom.ker (preimageSections f U) = c.subspaceIdeal)
    (hgen : IsGeneratedAlong f B (structureModule Z) hU hV c) :
    Nonempty ((differentialOperatorsOn X U ⧸ deltaRelations hU (c.reindex finSumFinEquiv)
        (Set.range (Fin.natAdd r)))
      ≃ₗ[differentialOperatorsOn X U] dSections B U) := by
  obtain ⟨g, hinj, hcoeff, hop, hspan⟩ := hgen
  let : Algebra ℚ Γ(X.left, U) := ((algebraMap k Γ(X.left, U)).comp (algebraMap ℚ k)).toAlgebra
  let π := preimageSections f U
  let Φ := differentialFrameOn X hU (c.reindex finSumFinEquiv)
  obtain ⟨cV, hderiv⟩ := exists_coordinateSystem_deriv f c hπ hker
  let S := sliceOn hU hV c π hπ hker hderiv
  let one : dSections (structureModule Z) (f.left ⁻¹ᵁ U) := (1 : Γ(Z.left, f.left ⁻¹ᵁ U))
  let u : dSections B U := g one
  have hfun : ∀ a, Φ.coeff a • u = g (π a : Γ(Z.left, f.left ⁻¹ᵁ U)) := fun a => by
    refine (congrArg (· • u) (coe_differentialFrameOn_coeff X hU _ a)).trans
      ((hcoeff a one).trans (congrArg g ?_))
    exact (congrArg (fun b : Γ(Z.left, f.left ⁻¹ᵁ U) => b * 1) (restrictSections_self Z _ _)).trans
      (mul_one (π a))
  have hu : ∀ j, Φ.coeff (S.coord j) • u = 0 := fun j => by
    refine (hfun _).trans ((congrArg g ?_).trans (map_zero g))
    exact show (π (S.coord j) : Γ(Z.left, f.left ⁻¹ᵁ U)) = 0 from
      RingHom.mem_ker.1 (hker.ge (Ideal.subset_span ⟨j, rfl⟩))
  have hDu : ∀ i, Φ.op (Fin.castAdd d i) • u = 0 := fun i => by
    refine (op_smul_apply_of_evalOperators hU hV c π g hop cV hderiv i one).trans
      ((congrArg g ?_).trans (map_zero g))
    exact (differentialFrameOn_op_apply Z hV cV i 1).trans (cV.deriv i).map_one_eq_zero
  have hfree : ∀ a, Φ.coeff a • u = 0 → S.proj a = 0 := fun a ha =>
    hinj (((hfun a).symm.trans ha).trans (map_zero g).symm)
  have htop : Submodule.span (differentialOperatorsOn X U) {u} = ⊤ := by
    refine eq_top_iff.2 (hspan.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨l, rfl⟩
    obtain ⟨a, rfl⟩ := hπ l
    exact Submodule.mem_span_singleton.2 ⟨_, hfun a⟩
  have hrel : deltaRelations hU (c.reindex finSumFinEquiv) (Set.range (Fin.natAdd r)) =
      LinearMap.ker (LinearMap.toSpanSingleton _ (dSections B U) u) := by
    rw [S.ker_toSpanSingleton_eq hu hDu hfree htop, deltaRelations, compl_range_natAdd,
      ← Set.range_comp (f := Fin.natAdd r), ← Set.range_comp (f := S.coord)]
    refine congrArg (fun s => Submodule.span _ (s ∪ _)) (congrArg Set.range (funext fun j => ?_))
    simp [S, sliceOn]
  refine ⟨(Submodule.quotEquivOfEq _ _ hrel).trans
    (LinearMap.quotKerEquivOfSurjective _ fun x => ?_)⟩
  exact Submodule.mem_span_singleton.1 (htop ▸ Submodule.mem_top)

/-- **The intermediate extension of the structure sheaf of an immersed smooth scheme exists.** -/
theorem exists_isIntermediateExtensionOfStructure_of_isImmersion [CompactSpace X.left] :
    ∃ M, IsIntermediateExtensionOfStructure X (Set.range f.left) M := by
  let L := structureModule Z
  have hL : IsIntegrableConnection L := isIntegrableConnection_functions Z
  let N := (transferBimoduleLeft f).sheafTensorOnSheaves.obj L
  let B := (pushforwardModules f).obj N
  have hqc : isQuasicoherentDModule X B :=
    isQuasicoherentDModule_pushforwardModules (hasTransferCharts f)
      hL.isQuasicoherentDModule
  have hzero : ∀ U, f.left ⁻¹ᵁ U = ⊥ → Subsingleton (sectionsModule X B U) := fun U hU =>
    subsingleton_pushforward_of_preimage_eq_bot f (operatorsToPushforward f) N hU
  have hB : IsHolonomicDModule B :=
    isHolonomicDModule_of_isGeneratedAlong f hqc hL
      (fun U _ => injective_restrictModule_coborderRange f (operatorsToPushforward f) N U) hzero
      fun U hU hV r d c hb hc => isGeneratedAlong_pushforwardModules f L hU hV hb c hc
  refine Exists.imp (fun _ ⟨_, _, _, hM⟩ => hM)
    (exists_isIntermediateExtensionOfStructure_of_holonomic f.left.isLocallyClosed_range hB
    (fun V hV => hzero V <| eq_bot_iff.2 fun z hz => (hV hz (subset_closure ⟨z, rfl⟩)).elim)
    (fun V => injective_restrictModule_coborderRange f (operatorsToPushforward f) N V)
    fun x hx => ?_)
  obtain ⟨U, hU, hxU, hb, h⟩ := exists_adapted_affineOpen f le_rfl (subset_coborder hx :
    x ∈ f.left.coborderRange)
  rcases h with hbot | ⟨hV, hπ, r, d, c, hker⟩
  · obtain ⟨z, rfl⟩ := hx
    have hz : z ∈ f.left ⁻¹ᵁ U := hxU
    rw [hbot] at hz
    exact hz.elim
  refine ⟨U, hU, r + d, c.reindex finSumFinEquiv, Set.range (Fin.natAdd r), hxU, fun y hy => ?_,
    nonempty_deltaEquiv_of_isGeneratedAlong f hU hV hπ c hker
      (isGeneratedAlong_pushforwardModules f L hU hV hb c hker)⟩
  rw [mem_range_iff_forall_notMem_basicOpen f hU hV hπ c hker hy, Set.forall_mem_range]
  simp

end SatakePackage.ClassicalLanglands

end
