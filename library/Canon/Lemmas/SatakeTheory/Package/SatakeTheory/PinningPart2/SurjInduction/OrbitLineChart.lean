import Canon.Lemmas.LanglandsSatake.Pinning.ChartExtension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.DeltaSocle
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.DeltaLocalization
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.OrbitCount
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.PavedUnion
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# The line of a delta module on a small open

On an affine open with coordinates let the sections of a quasi-coherent module be the delta module
of a coordinate subspace of codimension `q` with prime ideal. A horizontal function on the subspace
is constant, so the classes of degree `q` of the functions supported on the open into the module
are a line. On affine space this holds on every basic open meeting the subspace.

## Main results

* `SatakeTheory.nonempty_linearEquiv_ext_supported_of_delta`: the line.
* `SatakeTheory.nonempty_linearEquiv_ext_supported_basicOpen`: on a basic open of affine space.
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory Abelian AlgebraicGeometry Opposite DerivedGeometry LanglandsStatement
  LanglandsSatake SatakePackage.LanglandsSatake Semipurity SatakePackage.Semipurity SheafOfModules

open ClassicalLanglands hiding sectionsAt

open scoped ModuleCat

namespace SatakePackage.SatakeTheory

section Frame

variable {k R D : Type u} [Field k] [CharZero k] [CommRing R] [Ring D] [Algebra k D] {n q : ℕ}
  {Φ : DifferentialFrame R D n} {z : Fin n → R} (hz : ∀ i j, Φ.der i (z j) = if i = j then 1 else 0)
  {e : Fin q ↪ Fin n} {φ : R →+* D} (hφ : Φ.coeff = φ) {N : ModuleCat.{u} D} {η : N}

include k hz hφ in
/-- The socle of a module with the generator and relations of a delta module. -/
theorem hasSocle_of_generator (hη : ∀ y, ∃ P : D, P • η = y)
    (hann : ∀ P : D, P • η = 0 ↔ P ∈ Submodule.span D
      ((fun i => Φ.coeff (z i)) '' Set.range e ∪ Φ.op '' (Set.range e)ᶜ))
    (hfun : ∀ a, φ a • η = 0 ↔ a ∈ Ideal.span (z '' Set.range e)) :
    HasSocle φ (fun j => z (e j)) (Φ.op '' (Set.range e)ᶜ) N := by
  subst hφ
  have hgen : Submodule.span D {η} = ⊤ :=
    eq_top_iff.2 fun y _ => Submodule.mem_span_singleton.2 (hη y)
  have hkill : ∀ i ∈ Set.range e, Φ.coeff (z i) • η = 0 := fun i hi =>
    (hann _).2 (Submodule.subset_span (.inl ⟨i, hi, rfl⟩))
  have hop : ∀ i, i ∉ Set.range e → Φ.op i • η = 0 := fun i hi =>
    (hann _).2 (Submodule.subset_span (.inr ⟨i, hi, rfl⟩))
  refine ⟨η, ?_, fun a => (hfun a).trans (by rw [← Set.range_comp]; rfl), fun ℓ hℓ => ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩ ℓ
    exact (exists_pow_coeff_smul_eq_zero Φ hgen hkill ⟨j, rfl⟩ ℓ).imp fun a ha => by rwa [map_pow]
  · exact (exists_eq_coeff_smul (k := k) Φ hz hgen hkill hop
      (Set.forall_mem_range.2 fun j => hℓ _ ⟨j, rfl⟩)).imp fun _ h => h.symm
  · rintro _ ⟨i, hi, rfl⟩
    exact hop i hi

/-- An element kills the generator of a cyclic quotient exactly when it is a relation. -/
theorem smul_mk_one_eq_zero_iff {D : Type u} [Ring D] (I : Submodule D D) (P : D) {ε : D ⧸ I}
    (hε : ε = LinearEquiv.refl D (D ⧸ I) (Submodule.Quotient.mk 1)) : P • ε = 0 ↔ P ∈ I := by
  rw [hε, LinearEquiv.refl_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.mk_eq_zero]

end Frame

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  {A : SheafOfModules.{u} (differentialOperatorSheaf X)} [Smooth X.hom]

section Relations

attribute [local instance] ClassicalLanglands.opRing

attribute [local instance 2000] ClassicalLanglands.opModule

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

/-- The functions among the relations of a delta module are the ideal of the coordinates. -/
theorem mulOn_mem_deltaRelations (S : Set (Fin n)) (a : Γ(X.left, U)) :
    mulOn X U a ∈ deltaRelations hU c S ↔ a ∈ Ideal.span (c.coord '' S) := by
  obtain ⟨ε, hε, -, -, hann, -⟩ := exists_deltaSocle hU c (LinearEquiv.refl
    (differentialOperatorsOn X U) (differentialOperatorsOn X U ⧸ deltaRelations hU c S))
  exact (smul_mk_one_eq_zero_iff _ _ hε).symm.trans (hann a)

omit [Smooth X.hom] in
/-- A delta module on a basic open. -/
theorem nonempty_deltaEquiv_restrict {S : Set (Fin n)} (hA : isQuasicoherentDModule X A)
    (f : Γ(X.left, U)) (E : Nonempty (DeltaEquiv hU c S A)) :
    Nonempty (DeltaEquiv (hU.basicOpen f) (basicOpenCoordinates X hU f c) S A) :=
  E.elim (nonempty_deltaEquiv_basicOpen hU c f S hA)

end Relations

/-- The socle of a delta module. -/
theorem hasSocle_deltaModule {q : ℕ} (e : Fin q ↪ Fin n) (E : DeltaEquiv hU c (Set.range e) A) :
    HasSocle (functionOperators X U) (fun j => c.coord (e j))
      ((coordinateFrame X hU c).op '' (Set.range e)ᶜ) ((sectionsAt U).obj A) := by
  obtain ⟨η, hη, hann⟩ := exists_deltaGenerator hU c _ E
  refine hasSocle_of_generator (k := k) (fun l i => CoordinateSystem.deriv_coord c l i)
    (coordinateFrame_coeff X hU c) hη hann fun a => (hann _).trans
      ((mem_deltaRelations hU c _ (mulOn X U a)).symm.trans (mulOn_mem_deltaRelations hU c _ a))

variable [IsAlgClosed k] {S : Set (Fin n)} (hA : isQuasicoherentDModule X A)
  (E : Nonempty (DeltaEquiv hU c S A)) {q : ℕ} (hS : S.ncard = q)

include hA E hS in
/-- **The line of a delta module.** -/
theorem nonempty_linearEquiv_ext_supported_of_delta (hI : (Ideal.span (c.coord '' S)).IsPrime) :
    Nonempty (Ext.{u} (sectionsSupportedIn (structureModule X) U) A q ≃ₗ[k] k) := by
  classical
  have : Algebra.Smooth k Γ(X.left, U) := smooth_sections (k := k) hU
  have : IsNoetherianRing Γ(X.left, U) := Algebra.FiniteType.isNoetherianRing k _
  have := isNoetherianRing_differentialOperatorsOn U hU c
  have : HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))) :=
    CategoryTheory.hasExt_of_enoughProjectives _
  obtain ⟨e, rfl⟩ : ∃ e : Fin q ↪ Fin n, Set.range e = S := by
    have hS' : Fintype.card S = q := by rw [← hS, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact ⟨(Fintype.equivFinOfCardEq hS').symm.toEmbedding.trans (Function.Embedding.subtype _),
      Set.ext fun i => ⟨fun ⟨j, hj⟩ => hj ▸ ((Fintype.equivFinOfCardEq hS').symm j).2,
        fun hi => ⟨Fintype.equivFinOfCardEq hS' ⟨i, hi⟩, by simp⟩⟩⟩
  obtain ⟨E⟩ := E
  have hI : (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime := by
    rwa [← Set.range_comp] at hI
  obtain ⟨F⟩ := nonempty_linearEquiv_ext_supported hU hA (isChartModule_structureModule hU) q
  have h := ext_trivialConnection_of_hasSocle (k := k) (coordinateFrame_coeff X hU c)
    (by exact functionOperators_algebraMap) (coordinateOperator_mul X hU c)
    (N := (sectionsAt U).obj (structureModule X)) (ν := (1 : Γ(X.left, U)))
    ⟨fun r r' h => (mul_one r).symm.trans ((functionOperators_smul_self X r 1).symm.trans
      (h.trans ((functionOperators_smul_self X r' 1).trans (mul_one r')))),
      fun s : Γ(X.left, U) => ⟨s, (functionOperators_smul_self X s 1).trans (mul_one s)⟩⟩
    (coordinateOperator_one X hU c) (hasSocle_deltaModule hU c e E)
  obtain ⟨F'⟩ := h.2 hI fun a ha => by
    obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_D_eq_zero (kaehler_mk_eq_zero c e ha)
    exact ⟨r, Ideal.Quotient.eq.1 hr⟩
  exact ⟨F.trans F'⟩

include hA E hS in
/-- **The line on a basic open of affine space** meeting the subspace. -/
theorem nonempty_linearEquiv_ext_supported_basicOpen
    (hpoly : Function.Bijective
      (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))
    {f : Γ(X.left, U)} (hf : f ∉ Ideal.span (c.coord '' S)) :
    Nonempty (Ext.{u} (sectionsSupportedIn (structureModule X) (X.left.basicOpen f)) A q ≃ₗ[k]
      k) := by
  classical
  refine nonempty_linearEquiv_ext_supported_of_delta (hU.basicOpen f)
    (basicOpenCoordinates X hU f c) hA (nonempty_deltaEquiv_restrict hU c hA f E) hS ?_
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

end SatakePackage.SatakeTheory

end
