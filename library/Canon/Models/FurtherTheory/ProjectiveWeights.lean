/-
The two weight filtrations of a projective variety.
-/
import Canon.AlgebraicGeometry.Grassmannian.PairVariety.Sanity
import Canon.Lemmas.FurtherTheory.CompactSupportWeights.Punctured
import Canon.Lemmas.FurtherTheory.Grassmannian.ClopenPart
import Canon.Lemmas.SingularCohomology.ClosedMayerVietoris

/-!
# The two weight filtrations of a projective variety

For a projective variety the cohomology with compact supports is the cohomology, and the weight
filtrations of the two agree.  In the one-point compactification the point at infinity is isolated,
so the points over it of a smooth projective variety form a union of components, which is Zariski
closed.

## Main results

* `FurtherTheory.bijective_map_compactSupportToOnePoint`
* `FurtherTheory.compactSupportWeightFiltration_eq_comap`
-/

open CategoryTheory AlgebraicTopology AlgebraicGeometry Module Set

namespace FurtherTheory

attribute [local instance] Grassmannian.classicalTopology

section Compact

variable {M : Type} [TopologicalSpace M]

/-- In positive degrees the cohomology of the one-point compactification of a compact space
restricts injectively to the space, the point at infinity being isolated. -/
theorem eq_zero_of_map_coe_eq_zero [CompactSpace M] {i : ℕ} (hi : i ≠ 0)
    {d : singularCohomologyB ℚ (OnePoint M) ℚ i}
    (hd : singularCohomologyB.map ℚ ℚ i OnePointExcision.coe d = 0) : d = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have hU : IsOpen (range ((↑) : M → OnePoint M)) := OnePoint.isOpen_range_coe
  have hV : IsOpen ({OnePoint.infty} : Set (OnePoint M)) := by
    rw [← OnePoint.compl_range_coe, ← image_univ]
    exact OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_univ, isCompact_univ⟩
  refine singularCohomologyB.eq_zero_of_openCover hU hV OnePoint.range_coe_union_infty
    (fun g => ?_) d ?_ ?_
  · have : IsEmpty ↥(range ((↑) : M → OnePoint M) ∩ {OnePoint.infty}) := by
      exact isEmpty_coe_sort.2 OnePoint.isCompl_range_coe_infty.inf_eq_bot
    exact ⟨0, 0, @Subsingleton.elim _ (subsingleton_singularCohomology_of_isEmpty _ k) _ _⟩
  · let h : C(range ((↑) : M → OnePoint M), M) :=
      ⟨_, OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm.continuous⟩
    have : subsetInclusion (range ((↑) : M → OnePoint M)) = OnePointExcision.coe.comp h :=
      ContinuousMap.ext fun x => (congrArg Subtype.val
        (OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.apply_symm_apply x)).symm
    rw [this, singularCohomologyB.map_comp, LinearMap.comp_apply, hd, map_zero]
  · exact @Subsingleton.elim _ (subsingleton_singularCohomology_of_subsingleton ℚ _ ℚ hi) _ _

open Classical in
/-- A homeomorphism of a compact space to `Z` carries the cohomology with compact supports
bijectively to the cohomology of `Z`. -/
theorem bijective_map_compactSupportToOnePoint [CompactSpace M] [T2Space M] {Z : Type}
    [TopologicalSpace Z] (e : M ≃ₜ Z) (i : ℕ) :
    Function.Bijective (singularCohomologyB.map ℚ ℚ i (OnePointExcision.coe.comp (e.symm : C(Z, M)))
      ∘ₗ compactSupportToOnePoint M i) := by
  rw [singularCohomologyB.map_comp, LinearMap.comp_assoc, LinearMap.coe_comp]
  refine Function.Bijective.comp (singularCohomologyB.bijective_map_of_homotopyEquiv
    e.symm.toHomotopyEquiv _ rfl i) ?_
  have hι : Function.Bijective
    (compactSupportCohomology.ι ℚ ℚ i (⊤ : TopologicalSpace.Compacts M)) :=
    Module.DirectLimit.bijective_of_of_isTop fun _ => le_top
  have hforget : Function.Bijective
      (relativeCohomology.forget ℚ M ℚ ((⊤ : TopologicalSpace.Compacts M) : Set M)ᶜ i) :=
    relativeCohomology.forget_empty_bijective ℚ ℚ compl_univ i
  refine (Function.Bijective.of_comp_iff _ hι).1 ?_
  convert hforget using 1
  funext c
  obtain ⟨d, rfl⟩ := (OnePointExcision.bijective_map_coe ℚ ℚ i ⊤).2 c
  rw [Function.comp_apply, LinearMap.comp_apply, compactSupportToOnePoint_ι, onePointClass_map_coe]
  induction d using Submodule.Quotient.induction_on with
  | _ φ => rfl

end Compact

/-- The retraction of the one-point compactification of a compact space to it that sends the
isolated point at infinity to `z`. -/
def onePointRetraction {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] [CompactSpace M]
    (f : C(M, Y)) (z : Y) : C(OnePoint M, Y) where
  toFun x := x.elim z f
  continuous_toFun := by
    refine (OnePoint.continuous_iff _).2 ⟨?_, f.continuous⟩
    rw [Filter.empty_mem_iff_bot.1 (Filter.mem_coclosedCompact_iff.2 isClosed_closure.isCompact)]
    exact Filter.tendsto_bot

variable {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (e : analyticPoints (Over.mk π) ≃ₜ Z)

/-- Let the complex points of `X` be the projective variety `Z`.  A regular map of a smooth
projective variety `S` to their one-point compactification, followed by the retraction to `Z`, is
regular: the points of `S` over the point at infinity form a union of components. -/
theorem isRegularPairMap_onePointRetraction [CompactSpace (analyticPoints (Over.mk π))]
    (he : ∀ (S : Grassmannian.SmoothProjectiveVariety) (f : S.points → analyticPoints (Over.mk π)),
      Continuous f → IsRegularToOnePoint π S (fun x => (f x : OnePoint _)) →
        Grassmannian.IsRegularPairMap S.points Z fun x => e (f x))
    (z : Z) (S : Grassmannian.SmoothProjectiveVariety)
    {ε : S.points → OnePoint (analyticPoints (Over.mk π))} (hε : IsRegularToOnePoint π S ε)
    (hε' : Continuous ε) :
    Grassmannian.IsRegularPairMap S.points Z fun x => onePointRetraction (e : C(_, Z)) z (ε x) := by
  set C := Subtype.val '' (ε ⁻¹' {OnePoint.infty}) with hC
  have hCε : ∀ x : S.points, x.1 ∈ C ↔ ε x = OnePoint.infty := fun x =>
    Subtype.val_injective.mem_set_image
  have hrange : IsClosed (range (OnePoint.some : analyticPoints (Over.mk π) → _)) := by
    rw [← image_univ]
    exact OnePoint.isClosed_image_coe.2 ⟨isClosed_univ, isCompact_univ⟩
  have hclosed : IsClosed (S.points \ C) := by
    have : S.points \ C = Subtype.val '' (ε ⁻¹' range OnePoint.some) := by
      ext W
      refine ⟨fun h => ⟨⟨W, h.1⟩, ?_, rfl⟩, ?_⟩
      · exact OnePoint.ne_infty_iff_exists.1 fun h' => h.2 ((hCε ⟨W, h.1⟩).2 h')
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, fun h' => OnePoint.ne_infty_iff_exists.2 hx ((hCε x).1 h')⟩
    rw [this]
    exact (isClosed_of_isZariskiClosedPair S.isZariskiClosed).isClosedMap_subtype_val _
      (hrange.preimage hε')
  let S' : Grassmannian.SmoothProjectiveVariety :=
    ⟨S.dim, S.codimFst, S.codimSnd, S.points \ C,
      isZariskiClosedPair_sdiff S.isZariskiClosed hε.1 hclosed,
      isNonsingularPair_sdiff S.isNonsingular hε.1⟩
  have hex : ∀ x : S'.points, ∃ q : analyticPoints (Over.mk π), q = ε ⟨x.1, x.2.1⟩ := fun x =>
    OnePoint.ne_infty_iff_exists.1 fun h' => x.2.2 ((hCε ⟨x.1, x.2.1⟩).2 h')
  choose f hf using hex
  have hreg : Grassmannian.IsRegularPairMap S'.points Z fun x => e (f x) := by
    have hfε : OnePoint.some ∘ f = fun x : S'.points => ε ⟨x.1, x.2.1⟩ := funext hf
    refine he S' f (OnePoint.isOpenEmbedding_coe.continuous_iff.2 (hfε ▸ hε'.comp (by fun_prop)))
      ⟨?_, fun y q hq V s hqV => ?_⟩
    · convert Grassmannian.PairVarietySanity.isZariskiClosedPair_empty using 1
      exact image_eq_empty.2 (eq_empty_of_forall_notMem fun x hx => OnePoint.coe_ne_infty _ hx)
    · obtain ⟨P, Q, hQ, hPQ⟩ := hε.2 ⟨y.1, y.2.1⟩ q ((hf y).symm.trans hq) V s hqV
      exact ⟨P, Q, hQ, fun x q' hq' => hPQ ⟨x.1, x.2.1⟩ q' ((hf x).symm.trans hq')⟩
  refine isRegularPairMap_of_locally fun x => ?_
  by_cases hx : ε x = OnePoint.infty
  · refine ⟨C, S.points \ C, fun _ => z, S'.isZariskiClosed, fun h => h.2 ((hCε x).2 hx), ?_,
      Grassmannian.PairVarietySanity.isRegularPairMap_const _ _ _, fun y hy _ => ?_⟩
    · exact fun W hW => (em (W ∈ C)).imp id fun h => ⟨hW, h⟩
    · rw [(hCε y).1 hy]
      rfl
  · refine ⟨S.points \ C, C, fun y => e (f y), hε.1, fun h => hx ((hCε x).1 h), ?_, hreg,
      fun y hy _ => ?_⟩
    · exact fun W hW => (em (W ∈ C)).symm.imp (fun h => ⟨hW, h⟩) id
    · have := hf ⟨y.1, hy⟩
      rw [← this]
      rfl

/-- The weights of a projective variety in cohomology with compact supports are those in
cohomology. -/
theorem compactSupportWeightFiltration_eq_comap [IsSeparated π] [LocallyOfFiniteType π]
    [QuasiCompact π] [T2Space (analyticPoints (Over.mk π))] [FiniteDimensional ℂ V]
    (hZ : Grassmannian.IsZariskiClosedPair Z)
    (he : ∀ (S : Grassmannian.SmoothProjectiveVariety) (f : S.points → analyticPoints (Over.mk π)),
      Continuous f → (IsRegularToOnePoint π S (fun x => (f x : OnePoint _)) ↔
        Grassmannian.IsRegularPairMap S.points Z fun x => e (f x))) (i k : ℕ) :
    compactSupportWeightFiltration π i k = (Grassmannian.weightFiltration Z hZ i k).comap
      (singularCohomologyB.map ℚ ℚ i
        (OnePointExcision.coe.comp (e.symm : C(Z, analyticPoints (Over.mk π)))) ∘ₗ
        compactSupportToOnePoint _ i) := by
  have hle := map_compactSupportWeightFiltration_le π Z hZ
    (OnePointExcision.coe.comp (e.symm : C(Z, analyticPoints (Over.mk π)))) (fun S f hf hf' => by
      refine (he S (fun x => e.symm (f x)) (e.symm.continuous.comp hf')).2 ?_
      simpa only [e.apply_symm_apply] using hf) i k
  refine le_antisymm (Submodule.map_le_iff_le_comap.1 hle) fun c hc => ?_
  refine (mem_compactSupportWeightFiltration_iff π).2 fun r hr D g hg => ?_
  rcases r with _ | r
  · have : IsEmpty D.Realisation := ⟨Quot.ind fun u => u.1.elim0⟩
    exact @Subsingleton.elim _ (subsingleton_singularCohomology_of_isEmpty _ i) _ _
  have hi : i ≠ 0 := by omega
  have := hZ.compactSpace
  have : CompactSpace (analyticPoints (Over.mk π)) := e.symm.compactSpace
  rcases isEmpty_or_nonempty Z with h | ⟨⟨z⟩⟩
  · have : IsEmpty (analyticPoints (Over.mk π)) := e.toEquiv.isEmpty
    rw [eq_zero_of_map_coe_eq_zero (d := compactSupportToOnePoint _ i c) hi
      (@Subsingleton.elim _ (subsingleton_singularCohomology_of_isEmpty _ i) _ _), map_zero]
  let ρ := onePointRetraction (e : C(analyticPoints (Over.mk π), Z)) z
  choose ε hε hgε using hg
  have hεc : ∀ p, Continuous (ε p) := fun p => by
    have : ε p = fun x => g (Quot.mk D.Glue ⟨p, x, stdSimplex.vertex 0⟩) :=
      funext fun x => (hgε p x _).symm
    rw [this]
    exact g.continuous.comp (continuous_quot_mk.comp
      (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)))
  let D' : Grassmannian.SmoothTruncation Z (r + 1) :=
    { D with
      toBase := fun p x => ρ (ε p x)
      isRegular_toBase := fun p => isRegularPairMap_onePointRetraction π e
        (fun S f hf => (he S f hf).1) z _
        (hε p) (hεc p)
      continuous_toBase := fun p => ρ.continuous.comp (hεc p)
      toBase_face := fun p hp i x => congrArg ρ (by
        rw [← hgε _ _ (stdSimplex.vertex 0), ← hgε _ x (stdSimplex.map i.succAbove
          (stdSimplex.vertex 0))]
        exact congrArg g (Quot.sound ⟨p, hp, i, x, _, rfl, rfl⟩).symm) }
  set q := OnePointExcision.coe.comp (e.symm : C(Z, analyticPoints (Over.mk π))) with hq
  have hρ : singularCohomologyB.map ℚ ℚ i (q.comp ρ) (compactSupportToOnePoint _ i c) =
      compactSupportToOnePoint _ i c := by
    have hcoe : (q.comp ρ).comp OnePointExcision.coe = OnePointExcision.coe :=
      ContinuousMap.ext fun x => congrArg OnePoint.some (e.symm_apply_apply x)
    refine sub_eq_zero.1 (eq_zero_of_map_coe_eq_zero hi ?_)
    rw [map_sub, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hcoe, sub_self]
  clear_value q
  have hD : D'.realisationMap = ρ.comp g := ContinuousMap.ext fun u => by
    induction u using Quot.ind with | mk u => ?_
    exact congrArg ρ (hgε u.1 u.2.1 u.2.2).symm
  have h := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hc
    (r + 1)) hr) D'
  rw [hD] at h
  have h' : singularCohomologyB.map ℚ ℚ i (ρ.comp g) (singularCohomologyB.map ℚ ℚ i q
      (compactSupportToOnePoint _ i c)) = 0 := h
  rw [← hρ, singularCohomologyB.map_comp]
  rwa [singularCohomologyB.map_comp] at h'

end FurtherTheory
