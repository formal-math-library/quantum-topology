/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Pinning.ChartExtension
import Canon.Lemmas.LanglandsSatake.Pinning.ChartLine
import Canon.Lemmas.LanglandsSatake.Pinning.DeltaSocle
import Canon.Lemmas.LanglandsStatement.Semipurity.DeRhamCount
import Canon.Lemmas.LanglandsStatement.Semipurity.DeltaLocalization
import Canon.Lemmas.LanglandsStatement.Semipurity.OrbitCount
import Canon.Lemmas.SatakeTheory.IntermediateClauses
import Canon.Lemmas.SatakeTheory.SchubertCells.PavedUnion

/-!
# The line of a delta module on a small open

On an affine open with coordinates let the sections of a quasi-coherent module be the delta module
of a coordinate subspace of codimension `q` with prime ideal. A horizontal function on the subspace
is constant, so the classes of degree `q` of the functions supported on the open into the module
are at most a line. On affine space this holds on every basic open meeting the subspace.

## Main results

* `SatakeTheory.exists_smul_eq_ext_supported_of_delta`: the line.
* `SatakeTheory.exists_smul_eq_ext_supported_basicOpen`: on a basic open of affine space.
-/

noncomputable section

universe u

open CategoryTheory Abelian AlgebraicGeometry Opposite DerivedGeometry LanglandsStatement
  LanglandsSatake Semipurity SheafOfModules

open ClassicalLanglands hiding sectionsAt

open scoped ModuleCat

namespace SatakeTheory

attribute [local instance] sectionsAlgebra operatorsRing sectionOperatorsRing SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- Extensions of the functions by a module with coordinate socle of codimension `q` are at most a
line in degree `q` when the coordinate subspace is integral. -/
theorem exists_smul_eq_ext_sections_of_socle
    [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
    {q : ℕ} (e : Fin q ↪ Fin n)
    {L : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))}
    (hnil : ∀ j (ℓ : L), ∃ a : ℕ, functionOperators X U (c.coord (e j)) ^ a • ℓ = 0)
    {ε : L} (hann : ∀ a, functionOperators X U a • ε = 0 ↔
      a ∈ Ideal.span (Set.range fun j => c.coord (e j)))
    (hker : ∀ ℓ : L, (∀ j, functionOperators X U (c.coord (e j)) • ℓ = 0) →
      ∃ a, ℓ = functionOperators X U a • ε)
    (hop : ∀ i, i ∉ Set.range e → ∀ a, (chartDifferentialFrame hU c).op i •
      functionOperators X U a • ε = functionOperators X U (c.deriv i a) • ε)
    (hI : (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime)
    (z z' : Ext.{u} ((sectionsAt U).obj (structureModule X)) L q) (hz : z ≠ 0) :
    ∃ a : k, z' = a • z := by
  classical
  obtain ⟨hq, σ, hσ, hσ'⟩ := exists_perm_castLE e
  let ψ := functionOperators X U
  let Φ : DifferentialFrame Γ(X.left, U) ((differentialOperatorSheaf X).obj.obj (op U)) n :=
    chartDifferentialFrame hU c
  obtain ⟨hgen, hone⟩ := structureModule_trivialConnection hU c
  obtain ⟨K, b, d, hd, ⟨hsurj, hbker, hbreg⟩, hK, hbψ, hbP⟩ :=
    exists_socleProjection hU c e hnil hann hker hq σ hσ
  let d' : Fin n → Module.End k L := fun i => operatorEnd L (Φ.op i)
  have hdd : ∀ j, d' (σ (Fin.castLE hq j)) = d j := fun j =>
    LinearMap.ext fun ℓ => (hd j ℓ).symm
  obtain ⟨-, τ, hτ, hτr⟩ := ext_trivialConnection (k := k) Φ hgen hone σ hq L b d'
    (fun _ _ => rfl) hsurj (by simpa only [hdd] using hbker)
    (fun j ℓ h => by simp only [hdd] at h ⊢; exact hbreg j ℓ h)
  have := hI
  have hline : ∀ γ, ∃ s : k, τ γ = s • b ε := fun γ => by
    obtain ⟨ℓ, hℓ, hkill⟩ := (hτr (τ γ)).1 ⟨γ, rfl⟩
    obtain ⟨a, ha⟩ := hK (b ℓ)
    have hderiv : ∀ i, i ∉ Set.range e →
        c.deriv i a ∈ Ideal.span (Set.range fun j => c.coord (e j)) := fun i hi => by
      obtain ⟨l, rfl⟩ := σ.surjective i
      have hl : q ≤ l := not_lt.1 fun h => hi ⟨⟨l, h⟩, (hσ ⟨l, h⟩).symm⟩
      refine (hann _).1 ?_
      rw [← hop _ hi, ← ha, ← hbP _ (fun j => by
        rw [← chartFrame_coeff hU c]
        exact commute_op_coeff Φ ((c.deriv_coord _ _).trans (if_neg fun h => hi ⟨j, h.symm⟩)))
        (fun j => Φ.op_commute _ _) ℓ]
      exact congrArg Subtype.val (hkill l hl)
    obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_D_eq_zero (kaehler_mk_eq_zero c e hderiv)
    refine ⟨r, hℓ.symm.trans (Subtype.ext ?_)⟩
    have h0 : (b ε : L) = ε := by simpa [ψ] using hbψ 1
    rw [Submodule.coe_smul, h0, ha]
    change ψ a • ε = constantOperator X (op U) r • ε
    rw [← functionOperators_algebraMap, ← sub_eq_zero, ← sub_smul, ← map_sub]
    exact (hann _).2 (Ideal.Quotient.eq.1 hr.symm)
  obtain ⟨s, hs⟩ := hline z
  obtain ⟨s', hs'⟩ := hline z'
  have hs0 : s ≠ 0 := fun h => hz (hτ (by rw [hs, h, zero_smul, map_zero]))
  exact ⟨s' / s, hτ (by rw [map_smul, hs, hs', smul_smul, div_mul_cancel₀ _ hs0])⟩

variable [Smooth X.hom] (S : Set (Fin n)) {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (hA : isQuasicoherentDModule X A)
  (E : IsDeltaOn A hU c S)
  {q : ℕ} (hS : S.ncard = q)

include hA E hS in
/-- **The line of a delta module.** -/
theorem exists_smul_eq_ext_supported_of_delta (hI : (Ideal.span (c.coord '' S)).IsPrime)
    (z z' : Ext.{u} (sectionsSupportedIn (structureModule X) U) A q) (hz : z ≠ 0) :
    ∃ a : k, z' = a • z := by
  classical
  have : Algebra.Smooth k Γ(X.left, U) := smooth_sections (k := k) hU
  have : IsNoetherianRing Γ(X.left, U) := Algebra.FiniteType.isNoetherianRing k _
  have := isNoetherianRing_differentialOperatorsOn U hU c
  have : HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))) :=
    CategoryTheory.hasExt_of_enoughProjectives _
  have hS' : Fintype.card S = q := by rw [← hS, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let e : Fin q ↪ Fin n :=
    (Fintype.equivFinOfCardEq hS').symm.toEmbedding.trans (Function.Embedding.subtype _)
  have heS : Set.range e = S := by
    ext i
    exact ⟨fun ⟨j, hj⟩ => hj ▸ ((Fintype.equivFinOfCardEq hS').symm j).2,
      fun hi => ⟨Fintype.equivFinOfCardEq hS' ⟨i, hi⟩, by simp [e]⟩⟩
  obtain ⟨E⟩ := E
  obtain ⟨ε, -, -, hnil, hann, hker, hop⟩ := exists_deltaSocle hU c E
  rw [← heS, ← Set.range_comp] at hI hann
  obtain ⟨F⟩ := nonempty_linearEquiv_ext_supported hU hA (isChartModule_structureModule hU) q
  obtain ⟨a, ha⟩ := exists_smul_eq_ext_sections_of_socle hU c e
    (L := (sectionsAt U).obj A) (fun j ℓ => hnil _ (heS ▸ ⟨j, rfl⟩) ℓ) hann
    (fun ℓ h => hker ℓ (fun i hi => by obtain ⟨j, rfl⟩ := heS.symm ▸ hi; exact h j))
    (fun i hi => hop i (heS ▸ hi)) hI (F z) (F z') fun h => hz (F.map_eq_zero_iff.1 h)
  exact ⟨a, F.injective (ha.trans (map_smul F a z).symm)⟩

include hA E hS in
/-- **The line on a basic open of affine space** meeting the subspace. -/
theorem exists_smul_eq_ext_supported_basicOpen
    (hpoly : Function.Bijective
      (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))
    {f : Γ(X.left, U)} (hf : f ∉ Ideal.span (c.coord '' S))
    (z z' : Ext.{u} (sectionsSupportedIn (structureModule X) (X.left.basicOpen f)) A q)
    (hz : z ≠ 0) : ∃ a : k, z' = a • z := by
  classical
  have E₁ : IsDeltaOn A (hU.basicOpen f) (basicOpenCoordinates X hU f c) S :=
    E.elim (nonempty_deltaEquiv_basicOpen hU c f S hA)
  refine exists_smul_eq_ext_supported_of_delta (hU.basicOpen f) (basicOpenCoordinates X hU f c) S
    hA E₁ hS ?_ z z' hz
  let := restrictionAlgebra X (X.left.basicOpen_le f)
  have : IsLocalization (Submonoid.powers f) Γ(X.left, X.left.basicOpen f) :=
    hU.isLocalization_basicOpen f
  have hprime : (Ideal.span (c.coord '' S)).IsPrime := by
    rw [show S = Set.range ((Fintype.equivFin S).symm.toEmbedding.trans
      (Function.Embedding.subtype _)) by ext i; simpa using
        ⟨fun hi => ⟨Fintype.equivFin S ⟨i, hi⟩, by simp⟩, fun ⟨j, hj⟩ => hj ▸ Subtype.coe_prop _⟩,
      ← Set.range_comp]
    exact isPrime_span_coord c hpoly _
  have hdisj : Disjoint (Submonoid.powers f : Set Γ(X.left, U))
      (Ideal.span (c.coord '' S) : Set Γ(X.left, U)) :=
    Set.disjoint_left.2 fun _ ⟨m, hm⟩ h => hf (hprime.mem_of_pow_mem m (by subst hm; exact h))
  have h := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f)
    Γ(X.left, X.left.basicOpen f) _ hprime hdisj
  rwa [Ideal.map_span, Set.image_image] at h

end SatakeTheory

end
