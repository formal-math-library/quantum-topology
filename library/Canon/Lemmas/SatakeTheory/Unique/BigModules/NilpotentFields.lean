/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Semisimple.FamilyExtension
import Canon.Lemmas.SatakeTheory.IntermediateClauses
import Canon.Lemmas.SatakeTheory.Unique.BigModules.EigenMap
import Canon.Lemmas.SatakeCategory.NilpotentFieldsSimple

/-!
# Maps from an intermediate extension to a D-module with nilpotent fields

Let `C` be an irreducible smooth subvariety of dimension at most `d` and `d` vector fields near
one of its points, tangent to `C`, triangular for brackets and independent at the point. The
intermediate extension of `O_C` maps to every quasi-coherent D-module living on the closure of
`C`, not zero near the point and without sections that vanish near it, on which the fields act
locally nilpotently. For simple modules the map is the isomorphism of
`ClassicalLanglands.nonempty_iso_of_nilpotentFields`.

## Main results

* `SatakeTheory.exists_hom_ne_zero_of_nilpotentFields`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ClassicalLanglands DerivedGeometry
  Opposite TopologicalSpace

namespace SatakeTheory

attribute [local instance] sectionsAlgebra operatorsRing

attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- A quotient of a simple D-module is zero if it is zero over an open subset over which the module
is not. -/
theorem isZero_of_epi_of_isSimple {L Q : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hL : IsSimpleDModule L) (p : L ⟶ Q) [Epi p] (hQ : isQuasicoherentDModule X Q)
    {W : X.left.Opens} (hQ0 : IsZero (Q.over W)) (hL0 : ¬ IsZeroOn L W) : IsZero Q := by
  obtain ⟨hLq, _⟩ := hL
  let p' : (⟨L, hLq⟩ : DModule X) ⟶ ⟨Q, hQ⟩ := ObjectProperty.homMk p
  by_cases h : p' = 0
  · exact IsZero.of_epi_eq_zero p (congrArg (isQuasicoherentDModule X).ι.map h)
  · have : Mono p' := mono_of_nonzero_from_simple h
    have : Epi p' := (isQuasicoherentDModule X).ι.epi_of_epi_map (inferInstanceAs (Epi p))
    have : IsIso p' := isIso_of_mono_of_epi p'
    exact absurd ((SheafOfModules.isZero_over_iff L).1 (hQ0.of_iso
      ((SheafOfModules.overFunctor _ W).mapIso
        ((isQuasicoherentDModule X).ι.mapIso (asIso p'))))) hL0

/-- On a chart with fields spanning the tangent derivations of a coordinate subspace, the delta
module of the subspace maps to every module with a common kernel of the fields and the
coordinates. -/
theorem exists_linearMap_sections_of_fields [Smooth X.hom] {V : X.left.Opens}
    (hV : IsAffineOpen V) {r s : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin r ⊕ Fin s))
    [IsDomain (Γ(X.left, V) ⧸ c.subspaceIdeal)]
    {L M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hL : IsQuotientOn (deltaRelations hV (c.reindex finSumFinEquiv) (Set.range (Fin.natAdd r))) L)
    (E : Fin r → vectorFields X V)
    (hE : ∀ a j, vectorFieldDerivation (E a) (c.coord (.inr j)) ∈ c.subspaceIdeal)
    (hdet : IsUnit (Matrix.of fun a i => Ideal.Quotient.mk c.subspaceIdeal
      (vectorFieldDerivation (E a) (c.coord (.inl i)))).det)
    [IsSimpleModule (differentialOperatorsOn X V) (sectionsModule X L V)]
    {w' : sectionsModule X L V} (hw'0 : w' ≠ 0)
    (hw'c : ∀ j, mulOn X V (c.coord (.inr j)) • w' = 0) (hw'E : ∀ a, (E a).1 • w' = 0)
    {w : sectionsModule X M V} (hw0 : w ≠ 0)
    (hwc : ∀ j, mulOn X V (c.coord (.inr j)) • w = 0) (hwE : ∀ a, (E a).1 • w = 0) :
    ∃ φ : sectionsModule X L V →ₗ[differentialOperatorsOn X V] sectionsModule X M V, φ ≠ 0 := by
  classical
  let Φ := differentialFrameOn X hV (c.reindex finSumFinEquiv)
  let S : Φ.Slice c.quotient.differentialFrame :=
    { proj := c.slice.proj
      proj_surjective := c.slice.proj_surjective
      coord := c.slice.coord
      ker_proj := c.slice.ker_proj
      der_coord := c.slice.der_coord
      proj_der := c.slice.proj_der }
  let : Algebra ℚ Γ(X.left, V) := ((algebraMap k Γ(X.left, V)).comp (algebraMap ℚ k)).toAlgebra
  have hker : ∀ {P : SheafOfModules.{u} (differentialOperatorSheaf X)}
      {m : sectionsModule X P V}, (∀ j, mulOn X V (c.coord (.inr j)) • m = 0) → m ∈ S.kernel _ :=
    fun h j => (congrArg (· • _) (coe_differentialFrameOn_coeff X hV _ _)).trans (h j)
  have hc : ∀ l, (c.reindex finSumFinEquiv).coord l = c.coord (finSumFinEquiv.symm l) :=
    fun l => rfl
  obtain ⟨ν, hν⟩ := S.exists_eigen (fun a => (E a).1)
    (fun a l => vectorFieldDerivation (E a) ((c.reindex finSumFinEquiv).coord l))
    (fun a => vectorField_eq_sum_op hV (c.reindex finSumFinEquiv) (E a))
    (fun a j => by
      rw [hc, finSumFinEquiv_symm_apply_natAdd]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hE a j))
    (by
      simp only [hc, finSumFinEquiv_symm_apply_castAdd]
      exact hdet)
  obtain ⟨v, hvc, hvop, hgen⟩ := hL.exists_generator
  have hv : v ∈ S.kernel (sectionsModule X L V) := fun j =>
    (congrArg (fun f => Φ.coeff f • v) ((congrArg c.coord
      (finSumFinEquiv_symm_apply_natAdd j).symm).trans (hc _).symm)).trans (hvc _ ⟨j, rfl⟩)
  have hop : ∀ i, Φ.op (Fin.castAdd s i) • v = 0 := fun i => hvop _ fun ⟨j, hj⟩ => by
    have := congrArg Fin.val hj
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hv0 : v ≠ 0 := fun h0 => hw'0 <| by
    obtain ⟨P, hP⟩ := hgen w'
    rw [← hP, h0, smul_zero]
  have := ClassicalLanglands.smooth_sections (X := X) hV
  have := c.smooth_quotient_subspaceIdeal
  refine exists_linearMap_ne_zero_of_eigen S hv hop (fun J hJ => ?_) hv0 hw'0 (hker hw'c)
    (hν _ _ (hker hw'c) hw'E) hw0 (hker hwc) (hν _ _ (hker hwc) hwE)
  refine or_iff_not_imp_left.2 fun h => SatakeCategory.eq_top_of_derivation_mem (k := k) J h
    fun D a ha => ?_
  rw [c.quotient.derivation_eq_sum D]
  change Derivation.coeFnAddMonoidHom
    (∑ i, D (c.quotient.coord i) • c.quotient.deriv i) a ∈ J
  rw [map_sum, Finset.sum_apply]
  exact sum_mem fun i _ => J.mul_mem_left _ (hJ i a ha)

/-- **The intermediate extension of a subvariety maps to the modules with nilpotent fields along
it.** -/
theorem exists_hom_ne_zero_of_nilpotentFields [Smooth X.hom] [IsAlgClosed k] {C : Set X.left}
    (hC : IsLocallyClosed C) (hirr : IsIrreducible C)
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hL : IsIntermediateExtensionOfStructure X C L) {U : X.left.Opens} (hU : IsAffineOpen U)
    {d : ℕ} (v : Fin d → vectorFields X U)
    (hbr : ∀ a b, a < b → (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
      Submodule.span k ((fun l => (v l).1) '' Set.Ioi a))
    (f : Fin d → Γ(X.left, U)) {x₀ : X.left} (hx₀ : x₀ ∈ C)
    (hdet : x₀ ∈ X.left.basicOpen (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det)
    (htan : ∀ a f, (∀ x ∈ C, x ∉ X.left.basicOpen f) →
      ∀ x ∈ C, x ∉ X.left.basicOpen (vectorFieldDerivation (v a) f))
    (hdim : topologicalKrullDim ↥(closure C) ≤ d)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    (hM0 : IsZeroOn M ⟨(closure C)ᶜ, isClosed_closure.isOpen_compl⟩)
    (hinj : ∀ W : X.left.Opens, x₀ ∈ W → ∀ V : X.left.Opens, Function.Injective
      (M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    (hne : ∀ W : X.left.Opens, x₀ ∈ W → ¬ IsZeroOn M W)
    (hnilL : ∀ a, ∀ t : sectionsModule X L U, ∃ i : ℕ, (v a).1 ^ i • t = 0)
    (hnilM : ∀ a, ∀ t : sectionsModule X M U, ∃ i : ℕ, (v a).1 ^ i • t = 0) :
    ∃ g : L ⟶ M, g ≠ 0 := by
  have hLs := hL.isSimpleDModule hC hirr
  have hneL : ∀ W : X.left.Opens, x₀ ∈ W → ¬ IsZeroOn L W := fun W hW h => by
    refine hL.subset_of_isZeroOn hC hirr W.isOpen.isClosed_compl ?_ hx₀ hW
    exact fun V hV => h V fun y hy => not_not.1 (hV hy)
  obtain ⟨V, hV, hVU, s, c, hxV, hrange, h, htanV, hdetV, hlift⟩ :=
    exists_tangentChart hirr hL hU v f hx₀ hdet htan hdim
  obtain ⟨hLq, hLsimple⟩ := hLs
  have := nontrivial_sectionsModule_of_not_isZeroOn hLq hneL hV hxV
  have := nontrivial_sectionsModule_of_not_isZeroOn hM hne hV hxV
  have hUc := fun (A : X.left.Opens) (hA : IsAffineOpen A) => isCompact_inf_of_smooth hA V
  have := IsSimpleDModule.isSimpleModule_sectionsModule hV ⟨hLq, hLsimple⟩ hUc
  obtain ⟨w', hw'0, hw'c, hw'E⟩ := exists_ne_zero_field_smul_eq_zero hV hVU v hbr c hrange htanV
    hLq (isZeroOn_of_isIntermediateExtension hL) (hlift L hLq) hnilL
  obtain ⟨w, hw0, hwc, hwE⟩ := exists_ne_zero_field_smul_eq_zero hV hVU v hbr c hrange htanV
    hM hM0 (hlift M hM) hnilM
  have := isPrime_subspaceIdeal_of_isIrreducible hV c hirr hrange hx₀ hxV
  obtain ⟨φ, hφ⟩ := exists_linearMap_sections_of_fields hV c h
    (fun a => restrictVectorField hVU (v a)) htanV hdetV hw'0 hw'c hw'E hw0 hwc hwE
  obtain ⟨σ, hσ⟩ := exists_overApp_eq hV hLq φ
  obtain ⟨g, hg, -⟩ := LanglandsSatake.existsUnique_hom_over_eq hUc hLq hM (hinj V hxV)
    (fun Q p _ hQ hQ0 => isZero_of_epi_of_isSimple ⟨hLq, hLsimple⟩ p hQ hQ0 (hneL V hxV)) σ
  refine ⟨g, fun h0 => hφ (LinearMap.ext fun m => ?_)⟩
  rw [← hσ, ← hg, h0, Functor.map_zero]
  rfl

end SatakeTheory
