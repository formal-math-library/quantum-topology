/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ExtensionPairGenerated
import Canon.Lemmas.ClassicalLanglands.DModule.IsoAway
import Canon.Lemmas.ClassicalLanglands.DModule.StructureSimple
import Canon.Lemmas.ClassicalLanglands.LocalFrame.ChartedSubscheme
import Canon.Lemmas.SatakeCategory.DeltaReindex
import Canon.Lemmas.SatakeCategory.IntermediateExistenceImmersion
import Canon.Lemmas.SatakeCategory.SimpleIso

/-!
# The intermediate extension of an irreducible smooth subvariety is simple and unique

Let `Y` be locally closed and, near each of its points, cut out by coordinates. Then an
intermediate extension of its structure sheaf exists. If `Y` is irreducible, off the boundary
such a module agrees with the direct image of the functions on `Y` with its reduced structure:
on each chart both are the delta module and the functions have only constant endomorphisms. So it
is simple, and any two are isomorphic.

## Main results

* `ClassicalLanglands.exists_isIntermediateExtensionOfStructure_of_charts`
* `ClassicalLanglands.IsIntermediateExtensionOfStructure.isSimpleDModule`
* `ClassicalLanglands.IsIntermediateExtensionOfStructure.nonempty_iso`
* `ClassicalLanglands.IsIntermediateExtensionOfStructure.subset_of_isZeroOn`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite
  TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- **Existence.** A locally closed set cut out by coordinates has an intermediate extension of
its structure sheaf. -/
theorem exists_isIntermediateExtensionOfStructure_of_charts [CompactSpace X.left]
    {Y : Set X.left} (hY : IsLocallyClosed Y)
    (hcharts : ∀ x ∈ Y, ∃ (V : X.left.Opens) (_ : IsAffineOpen V) (n : ℕ)
      (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (S : Set (Fin n)),
      x ∈ V ∧ ∀ y ∈ V, y ∈ Y ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i)) :
    ∃ M, IsIntermediateExtensionOfStructure X Y M := by
  obtain ⟨Z, f, hZ, hf, rfl⟩ := exists_smooth_immersion_of_charts hY hcharts
  exact exists_isIntermediateExtensionOfStructure_of_isImmersion f

variable (f : Z ⟶ X) [IsImmersion f.left] [Smooth Z.hom]

/-- An intermediate extension is, near each point of the subscheme, isomorphic to the direct
image of its functions. -/
theorem exists_iso_over_pushforward {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsIntermediateExtensionOfStructure X (Set.range f.left) M) {x : X.left}
    (hx : x ∈ f.left.coborderRange) :
    ∃ V : X.left.Opens, x ∈ V ∧ V ≤ f.left.coborderRange ∧
      Nonempty (M.over V ≅ ((pushforwardModules f).obj
        ((transferBimoduleLeft f).sheafTensorOnSheaves.obj (structureModule Z))).over V) := by
  have hqc := isQuasicoherentDModule_pushforwardModules (hasTransferCharts f)
    (isIntegrableConnection_functions Z).isQuasicoherentDModule
  by_cases hxZ : x ∈ Set.range f.left
  · obtain ⟨V, hV, n, c, S, hxV, hS, ⟨e⟩⟩ := hM.2.2.2 x hxZ
    have hVW : V ≤ f.left.coborderRange := fun y hy h => h.2 ((hS y hy).2 fun i hi hyi => by
      obtain ⟨z, hz, hzY⟩ := mem_closure_iff.1 h.1
        (X.left.basicOpen (c.coord i) : Set X.left) (X.left.basicOpen _).isOpen hyi
      exact (hS z (X.left.basicOpen_le _ hz)).1 hzY i hi hz)
    obtain ⟨r, d, ε, hε⟩ := exists_sum_equiv S
    let c' := c.reindex ε.symm
    let σ : Fin n ≃ Fin (r + d) := ε.symm.trans finSumFinEquiv
    have hc : c'.reindex finSumFinEquiv = c.reindex σ := CoordinateSystem.ext fun _ => rfl
    have hσ : σ '' S = Set.range (Fin.natAdd r) := by
      ext i
      refine ⟨fun ⟨l, hl, hli⟩ => ?_, fun ⟨j, hj⟩ => ⟨ε (.inr j), (hε _).2 ⟨j, rfl⟩, ?_⟩⟩
      · obtain ⟨j, rfl⟩ := (hε l).1 hl
        exact ⟨j, by simpa [σ] using hli⟩
      · simpa [σ] using hj
    have hrange : ∀ y ∈ V, y ∈ Set.range f.left ↔
        ∀ j, y ∉ X.left.basicOpen (c'.coord (.inr j)) := by
      intro y hy
      simp only [c', CoordinateSystem.reindex_coord, Equiv.symm_symm]
      rw [hS y hy]
      exact ⟨fun h j => h _ ((hε _).2 ⟨j, rfl⟩), fun h i hi => by
        obtain ⟨j, rfl⟩ := (hε i).1 hi
        exact h j⟩
    have : IsReduced Z.left := isReduced_of_smooth Z.hom
    have hker := ker_preimageSections_eq_subspaceIdeal hV c' f hrange
    have hV' := isAffineOpen_preimage_of_le_coborderRange f hV hVW
    obtain ⟨e'⟩ := nonempty_deltaEquiv_of_isGeneratedAlong f hV hV'
      (surjective_preimageSections f hV hVW) c' hker
      (isGeneratedAlong_pushforwardModules f (structureModule Z) hV hV' hVW c' hker)
    have heq : deltaRelations hV (c'.reindex finSumFinEquiv) (Set.range (Fin.natAdd r)) =
        deltaRelations hV c S := by
      rw [hc, ← hσ, deltaRelations_reindex]
    exact ⟨V, hxV, hVW, nonempty_iso_over_of_linearEquiv hV hM.1.1.1 hqc
      (e.symm.trans ((Submodule.quotEquivOfEq _ _ heq.symm).trans e'))⟩
  · refine ⟨⟨(closure (Set.range f.left))ᶜ, isClosed_closure.isOpen_compl⟩,
      fun h => hxZ (closure_inter_coborder.le ⟨h, hx⟩),
      fun y hy h => hy (h.1), ?_⟩
    exact ⟨((SheafOfModules.isZero_over_iff M).2 hM.2.1).iso
      ((SheafOfModules.isZero_over_iff _).2 fun V hV =>
        subsingleton_pushforward_of_preimage_eq_bot f (operatorsToPushforward f) _
          (eq_bot_iff.2 fun z hz => (hV hz (subset_closure ⟨z, rfl⟩)).elim))⟩

variable [IsAlgClosed k] [IrreducibleSpace Z.left]

/-- **Off the boundary an intermediate extension is the direct image of the functions.** -/
theorem nonempty_iso_over_pushforward {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsIntermediateExtensionOfStructure X (Set.range f.left) M) :
    Nonempty (M.over f.left.coborderRange ≅ ((pushforwardModules f).obj
      ((transferBimoduleLeft f).sheafTensorOnSheaves.obj (structureModule Z))).over
        f.left.coborderRange) := by
  choose V hxV hVW hiso using
    fun x : f.left.coborderRange => exists_iso_over_pushforward f hM x.2
  exact nonempty_iso_over_of_locally_iso (isIntegrableConnection_functions Z)
    (isSimpleDModule_structureModule Z)
    (isQuasicoherentDModule_pushforwardModules (hasTransferCharts f)
      (isIntegrableConnection_functions Z).isQuasicoherentDModule) le_rfl
    (fun U _ hU => subsingleton_pushforward_of_preimage_eq_bot f (operatorsToPushforward f) _ hU)
    (fun U hU hV r d c hb hc => isGeneratedAlong_pushforwardModules f _ hU hV hb c hc)
    V hVW (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩) fun x => (hiso x).some

/-- The intermediate extension along an irreducible subscheme is simple and does not vanish off
the boundary. -/
theorem isSimpleDModule_and_not_isZero_over
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsIntermediateExtensionOfStructure X (Set.range f.left) M) :
    IsSimpleDModule M ∧ ¬ IsZero (M.over f.left.coborderRange) := by
  let W := f.left.coborderRange
  let L := structureModule Z
  let B := (pushforwardModules f).obj ((transferBimoduleLeft f).sheafTensorOnSheaves.obj L)
  have hL : IsIntegrableConnection L := isIntegrableConnection_functions Z
  have hLs : IsSimpleDModule L := isSimpleDModule_structureModule Z
  have hB : isQuasicoherentDModule X B :=
    isQuasicoherentDModule_pushforwardModules (hasTransferCharts f) hL.isQuasicoherentDModule
  have hgen := fun U (hU : IsAffineOpen U) hV r d
    (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d)) hb hc =>
      isGeneratedAlong_pushforwardModules f L hU hV hb c hc
  have hzero : ∀ U, f.left ⁻¹ᵁ U = ⊥ → Subsingleton (sectionsModule X B U) := fun U hU =>
    subsingleton_pushforward_of_preimage_eq_bot f (operatorsToPushforward f) _ hU
  obtain ⟨φ⟩ := nonempty_iso_over_pushforward f hM
  have hbij : ∀ {U : X.left.Opens} (hU : U ≤ W),
      Function.Bijective (SheafOfModules.overApp φ.hom hU) := fun {U} hU =>
    Function.bijective_iff_has_inverse.2 ⟨SheafOfModules.overApp φ.inv hU,
      fun x => congr(($(φ.hom_inv_id)).val.app (op (Over.mk (homOfLE hU))) x),
      fun x => congr(($(φ.inv_hom_id)).val.app (op (Over.mk (homOfLE hU))) x)⟩
  have hnt : ∀ {U : X.left.Opens}, U ≤ W →
      (Nontrivial (sectionsModule X M U) ↔ Nontrivial (sectionsModule X B U)) := fun hU =>
    (Equiv.ofBijective _ (hbij hU)).nontrivial_congr
  obtain ⟨U, hU, hUW, hcov, hsimple⟩ := exists_cover_isSimpleModule_sectionsModule f hLs
    (le_refl W) (fun U _ => hzero U) hgen
  have hpoint : ∀ {V : X.left.Opens}, Nontrivial (sectionsModule X B V) →
      ((V : Set X.left) ∩ Set.range f.left).Nonempty := fun {V} hne => by
      by_contra h
      refine not_subsingleton_iff_nontrivial.2 hne (hzero V (eq_bot_iff.2 fun z hz => ?_))
      exact h ⟨f.left z, hz, z, rfl⟩
  have hmeet : ∀ i j, Nontrivial (sectionsModule X B (U i)) →
      Nontrivial (sectionsModule X B (U j)) →
      ∃ V ≤ U i ⊓ U j, Nontrivial (sectionsModule X B V) := fun i j hi hj => by
    obtain ⟨-, hxi, z, rfl⟩ := hpoint hi
    obtain ⟨-, hxj, z', rfl⟩ := hpoint hj
    obtain ⟨w, hwi, hwj⟩ := nonempty_preirreducible_inter (f.left ⁻¹ᵁ U i).isOpen
      (f.left ⁻¹ᵁ U j).isOpen ⟨z, hxi⟩ ⟨z', hxj⟩
    obtain ⟨V, hV, hwV, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
      (U := U i ⊓ U j) (x := f.left w) ⟨hwi, hwj⟩
    exact ⟨V, hle, nontrivial_sectionsModule_of_isGeneratedAlong hB hL hLs hgen V hV
      ((hle.trans inf_le_left).trans (hUW i)) ⟨_, hwV, w, rfl⟩⟩
  have hne : ∃ i, Nontrivial (sectionsModule X B (U i)) := by
    obtain ⟨z⟩ := (inferInstance : Nonempty Z.left)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov (subset_coborder ⟨z, rfl⟩ : f.left z ∈ W))
    exact ⟨i, nontrivial_sectionsModule_of_isGeneratedAlong hB hL hLs hgen _ (hU i) (hUW i)
      ⟨_, hi, z, rfl⟩⟩
  refine ⟨isSimpleDModule_of_cover hM.1.1.1 U hU hUW hcov (fun i hi => ?_) (fun i j hi hj => ?_)
    (hne.imp fun i hi => (hnt (hUW i)).2 hi) fun N hN hN0 => hM.2.2.1 N hN fun V hV => ?_,
    fun h0 => ?_⟩
  · have := hsimple i ((hnt (hUW i)).1 hi)
    exact IsSimpleModule.congr
      (LinearEquiv.ofBijective
        ({ toFun := SheafOfModules.overApp φ.hom (hUW i)
           map_add' := SheafOfModules.overApp_add φ.hom (hUW i)
           map_smul' := SheafOfModules.overApp_smul φ.hom (hUW i) } :
          sectionsModule X M (U i) →ₗ[differentialOperatorsOn X (U i)] sectionsModule X B (U i))
        (hbij (hUW i)))
  · obtain ⟨V, hle, hV⟩ := hmeet i j ((hnt (hUW i)).1 hi) ((hnt (hUW j)).1 hj)
    exact ⟨V, hle, (hnt ((hle.trans inf_le_left).trans (hUW i))).2 hV⟩
  · exact hN0 V (hV.trans fun y hy h => hy (subset_closure h))
  · obtain ⟨i, hi⟩ := hne
    have := (hnt (hUW i)).2 hi
    exact not_subsingleton _ ((SheafOfModules.isZero_over_iff M).1 h0 _ (hUW i))

variable {Y : Set X.left} (hY : IsLocallyClosed Y) (hirr : IsIrreducible Y)
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (hM : IsIntermediateExtensionOfStructure X Y M)

omit [IsAlgClosed k] [IrreducibleSpace Z.left] [IsImmersion f.left] [Smooth Z.hom] in
include hY hirr hM in
/-- The subvariety of an intermediate extension is an immersed smooth irreducible scheme. -/
theorem exists_irreducible_smooth_immersion :
    ∃ (Z : Over (Spec (CommRingCat.of k))) (f : Z ⟶ X),
      IrreducibleSpace Z.left ∧ Smooth Z.hom ∧ IsImmersion f.left ∧ Set.range f.left = Y := by
  obtain ⟨Z, f, hZ, hf, hr⟩ := exists_smooth_immersion_of_charts hY fun x hx => by
    obtain ⟨V, hV, n, c, S, hxV, hS, -⟩ := hM.2.2.2 x hx
    exact ⟨V, hV, n, c, S, hxV, hS⟩
  refine ⟨Z, f, ?_, hZ, hf, hr⟩
  obtain ⟨y, z, rfl⟩ : ∃ y, y ∈ Set.range f.left := hr ▸ hirr.nonempty
  have : PreirreducibleSpace Z.left := ⟨fun u v hu hv ⟨a, _, ha⟩ ⟨b, _, hb⟩ => by
    obtain ⟨u', hu', rfl⟩ := f.left.isEmbedding.isInducing.isOpen_iff.1 hu
    obtain ⟨v', hv', rfl⟩ := f.left.isEmbedding.isInducing.isOpen_iff.1 hv
    obtain ⟨y, hy, hyu, hyv⟩ := hirr.isPreirreducible u' v' hu' hv'
      ⟨_, hr.le ⟨a, rfl⟩, ha⟩ ⟨_, hr.le ⟨b, rfl⟩, hb⟩
    obtain ⟨w, rfl⟩ := hr.ge hy
    exact ⟨w, trivial, hyu, hyv⟩⟩
  exact { toNonempty := ⟨z⟩ }

omit [IrreducibleSpace Z.left] [IsImmersion f.left] [Smooth Z.hom] in
include hY hirr hM in
/-- **The intermediate extension of an irreducible subvariety is simple.** -/
theorem IsIntermediateExtensionOfStructure.isSimpleDModule : IsSimpleDModule M := by
  obtain ⟨Z, f, _, _, _, rfl⟩ := exists_irreducible_smooth_immersion hY hirr hM
  exact (isSimpleDModule_and_not_isZero_over f hM).1

omit [IrreducibleSpace Z.left] [IsImmersion f.left] [Smooth Z.hom] in
include hY hirr hM in
/-- **The intermediate extension of an irreducible subvariety is unique.** -/
theorem IsIntermediateExtensionOfStructure.nonempty_iso
    (hN : IsIntermediateExtensionOfStructure X Y N) : Nonempty (M ≅ N) := by
  obtain ⟨Z, f, _, _, _, rfl⟩ := exists_irreducible_smooth_immersion hY hirr hM
  obtain ⟨⟨hMq, hMs⟩, h0⟩ := isSimpleDModule_and_not_isZero_over f hM
  obtain ⟨⟨hNq, hNs⟩, -⟩ := isSimpleDModule_and_not_isZero_over f hN
  obtain ⟨φ⟩ := nonempty_iso_over_pushforward f hM
  obtain ⟨ψ⟩ := nonempty_iso_over_pushforward f hN
  obtain ⟨e⟩ := nonempty_iso_of_over_iso (A := ⟨M, hMq⟩) (B := ⟨N, hNq⟩)
    (fun U hU => isCompact_inf_of_smooth hU f.left.coborderRange) h0 (φ ≪≫ ψ.symm)
  exact ⟨(isQuasicoherentDModule X).ι.mapIso e⟩

omit [IrreducibleSpace Z.left] [IsImmersion f.left] [Smooth Z.hom] in
include hY hirr hM in
/-- **The intermediate extension does not vanish near any point of the subvariety.** -/
theorem IsIntermediateExtensionOfStructure.subset_of_isZeroOn {C : Set X.left} (hC : IsClosed C)
    (h0 : IsZeroOn M ⟨Cᶜ, hC.isOpen_compl⟩) : Y ⊆ C := by
  obtain ⟨Z, f, _, _, _, rfl⟩ := exists_irreducible_smooth_immersion hY hirr hM
  intro x hx
  by_contra hxC
  obtain ⟨V, hV, hxV, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
    (U := f.left.coborderRange ⊓ ⟨Cᶜ, hC.isOpen_compl⟩) (x := x) ⟨subset_coborder hx, hxC⟩
  obtain ⟨φ⟩ := nonempty_iso_over_pushforward f hM
  have hL := isIntegrableConnection_functions Z
  have : Nontrivial (sectionsModule X ((pushforwardModules f).obj
      ((transferBimoduleLeft f).sheafTensorOnSheaves.obj (structureModule Z))) V) :=
    nontrivial_sectionsModule_of_isGeneratedAlong
      (isQuasicoherentDModule_pushforwardModules (hasTransferCharts f) hL.isQuasicoherentDModule)
      hL (isSimpleDModule_structureModule Z)
      (fun U hU hV r d c hb hc => isGeneratedAlong_pushforwardModules f _ hU hV hb c hc)
      V hV (hle.trans inf_le_left) ⟨x, hxV, hx⟩
  have : Subsingleton (sectionsModule X M V) := h0 V (hle.trans inf_le_right)
  have hinj : Function.Injective (SheafOfModules.overApp φ.inv (hle.trans inf_le_left)) :=
    Function.LeftInverse.injective (g := SheafOfModules.overApp φ.hom (hle.trans inf_le_left))
      fun x => congr(($(φ.inv_hom_id)).val.app (op (Over.mk (homOfLE (hle.trans inf_le_left)))) x)
  exact not_subsingleton (sectionsModule X ((pushforwardModules f).obj
    ((transferBimoduleLeft f).sheafTensorOnSheaves.obj (structureModule Z))) V) hinj.subsingleton

end ClassicalLanglands

end
