import Canon.Lemmas.ClassicalLanglands.LocalFrame.ChartedSubscheme
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.AffineSections
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.IntermediateExistenceImmersion
import Mathlib.Tactic.Clean

/-!
# The delta module of a chart as a holonomic module on the whole scheme

In coordinates on an affine open `U` the delta module of the common zero locus of some of them is
the module of sections of the direct image of the functions on this locus. Extended from `U`,
it is holonomic, determined on `U` and zero on the opens missing the locus.

## Main results

* `LanglandsSatake.exists_holonomic_delta`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands TopologicalSpace

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra opRing

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

omit [CharZero k] [Smooth X.hom] in
/-- An extension from an open is zero where the sections over the traces vanish. -/
theorem isZeroOn_extendFromOpen_of_subsingleton
    {B : SheafOfModules.{u} (differentialOperatorSheaf X)} {U W : X.left.Opens}
    (h : ∀ V ≤ W, Subsingleton (sectionsModule X B (U ⊓ V))) :
    IsZeroOn ((extendFromOpen U (differentialOperatorSheaf X)).obj B) W :=
  h

omit [CharZero k] [Smooth X.hom] in
/-- A module with the sections of another over an open has those of the extension from it. -/
theorem nonempty_linearEquiv_extendFromOpen
    {B : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens} {A C : Type u}
    [AddCommGroup A] [Module (differentialOperatorsOn X U) A] [AddCommGroup C]
    [Module (differentialOperatorsOn X U) C] (q : C ≃ₗ[differentialOperatorsOn X U] A)
    {e : A → sectionsModule X B U} (he : IsLinearMap (differentialOperatorsOn X U) e)
    (he' : Function.Bijective e) :
    Nonempty (C ≃ₗ[differentialOperatorsOn X U]
      sectionsModule X ((extendFromOpen U (differentialOperatorSheaf X)).obj B) U) :=
  ⟨q.trans (LinearEquiv.ofBijective ((isLinearMap_comp
      (isLinearMap_app ((extendFromOpenUnit U (differentialOperatorSheaf X)).app B) U) he).mk' _)
    ((bijective_extendFromOpenUnit_app le_rfl).comp he'))⟩

/-- **The delta module of a chart** consists of the sections of a holonomic module determined on
the chart and zero on the opens missing the zero locus. -/
theorem exists_holonomic_delta [IsSeparated X.hom] {U : X.left.Opens} (hU : IsAffineOpen U)
    {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (S : Set (Fin n)) :
    ∃ Q : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule Q ∧
      (∀ V : X.left.Opens,
        Function.Bijective (Q.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op)) ∧
      (∀ W : X.left.Opens, (∀ y ∈ U, y ∈ W → ∃ i ∈ S, y ∈ X.left.basicOpen (c.coord i)) →
        IsZeroOn Q W) ∧
      Nonempty ((differentialOperatorsOn X U ⧸ deltaRelations hU c S)
        ≃ₗ[differentialOperatorsOn X U] sectionsModule X Q U) := zeta% reduceProj% clean% by
  let Y : Set X.left := (U : Set X.left) ∩ ⋂ i ∈ S, (X.left.basicOpen (c.coord i) : Set X.left)ᶜ
  have hYmem : ∀ y ∈ U, y ∈ Y ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i) := fun y hy => by
    simp [Y, hy]
  have hY : IsLocallyClosed Y := U.isOpen.isLocallyClosed.inter
    (isClosed_biInter fun i _ => (X.left.basicOpen _).isOpen.isClosed_compl).isLocallyClosed
  obtain ⟨Z, f, _, _, hr⟩ := exists_smooth_immersion_of_charts hY fun x hx =>
    ⟨U, hU, n, c, S, hx.1, hYmem⟩
  have : IsReduced Z.left := isReduced_of_smooth Z.hom
  let B := (pushforwardModules f).obj
    ((transferBimoduleLeft f).sheafTensorOnSheaves.obj (structureModule Z))
  have hL : IsIntegrableConnection (structureModule Z) := isIntegrableConnection_functions Z
  have hzero : ∀ V, f.left ⁻¹ᵁ V = ⊥ → Subsingleton (sectionsModule X B V) := fun V hV =>
    subsingleton_pushforward_of_preimage_eq_bot f (operatorsToPushforward f) _ hV
  have hB : IsHolonomicDModule B := isHolonomicDModule_of_isGeneratedAlong f
    (isQuasicoherentDModule_pushforwardModules (hasTransferCharts f) hL.isQuasicoherentDModule)
    hL (fun V _ => injective_restrictModule_coborderRange f (operatorsToPushforward f) _ V) hzero
    fun V hV hV' r d c' hb hc =>
      isGeneratedAlong_pushforwardModules f (structureModule Z) hV hV' hb c' hc
  have hrange : ∀ y ∈ U, y ∈ Set.range f.left ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i) :=
    fun y hy => hr ▸ hYmem y hy
  have hUW : U ≤ f.left.coborderRange := fun y hy h => h.2 ((hrange y hy).2 fun i hi hyi => by
    obtain ⟨z, hz, hzY⟩ := mem_closure_iff.1 h.1
      (X.left.basicOpen (c.coord i) : Set X.left) (X.left.basicOpen _).isOpen hyi
    exact (hrange z (X.left.basicOpen_le _ hz)).1 hzY i hi hz)
  obtain ⟨r, d, ε, hε⟩ := exists_sum_equiv S
  let σ : Fin n ≃ Fin (r + d) := ε.symm.trans finSumFinEquiv
  have hc : (c.reindex ε.symm).reindex finSumFinEquiv = c.reindex σ :=
    CoordinateSystem.ext fun _ => rfl
  have hσ : σ '' S = Set.range (Fin.natAdd r) := by
    ext i
    refine ⟨fun ⟨l, hl, hli⟩ => ?_, fun ⟨j, hj⟩ => ⟨ε (.inr j), (hε _).2 ⟨j, rfl⟩, ?_⟩⟩
    · obtain ⟨j, rfl⟩ := (hε l).1 hl
      exact ⟨j, by simpa [σ] using hli⟩
    · simpa [σ] using hj
  have hrange' : ∀ y ∈ U, y ∈ Set.range f.left ↔
      ∀ j, y ∉ X.left.basicOpen ((c.reindex ε.symm).coord (.inr j)) := fun y hy => by
    simp only [CoordinateSystem.reindex_coord, Equiv.symm_symm]
    rw [hrange y hy]
    exact ⟨fun h j => h _ ((hε _).2 ⟨j, rfl⟩), fun h i hi => by
      obtain ⟨j, rfl⟩ := (hε i).1 hi
      exact h j⟩
  have hV := isAffineOpen_preimage_of_le_coborderRange f hU hUW
  have hker := ker_preimageSections_eq_subspaceIdeal hU (c.reindex ε.symm) f hrange'
  obtain ⟨e⟩ := nonempty_deltaEquiv_of_isGeneratedAlong f hU hV
    (surjective_preimageSections f hU hUW) (c.reindex ε.symm) hker
    (isGeneratedAlong_pushforwardModules f (structureModule Z) hU hV hUW _ hker)
  have heq : deltaRelations hU c S = deltaRelations hU ((c.reindex ε.symm).reindex finSumFinEquiv)
      (Set.range (Fin.natAdd r)) := by
    rw [hc, ← hσ, deltaRelations_reindex]
  have : X.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X.hom]
    infer_instance⟩
  have := quasiCompact_ι_of_isAffineOpen hU
  refine ⟨(extendFromOpen U (differentialOperatorSheaf X)).obj B,
    isHolonomicDModule_extendFromOpen U hB, fun V => bijective_restriction_extendFromOpen U V,
    fun W hW => isZeroOn_extendFromOpen_of_subsingleton fun V hVW => ?_,
    nonempty_linearEquiv_extendFromOpen (Submodule.quotEquivOfEq _ _ heq)
      (IsLinearMap.mk (f := e) e.map_add e.map_smul) e.bijective⟩
  refine hzero (U ⊓ V) (eq_bot_iff.2 fun z hz => ?_)
  obtain ⟨i, hi, hzi⟩ := hW (f.left z) hz.1 (hVW hz.2)
  exact (hrange (f.left z) hz.1).1 ⟨z, rfl⟩ i hi hzi

end SatakePackage.LanglandsSatake

end
