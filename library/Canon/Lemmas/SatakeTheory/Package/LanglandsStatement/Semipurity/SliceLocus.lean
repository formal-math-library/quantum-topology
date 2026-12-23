import Canon.ClassicalLanglands.VectorFieldAlgebra
import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Sections
import Canon.Lemmas.AlgebraicGeometry.InvariantSetFields
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.VectorField.Frame
import Canon.Lemmas.Topology.TopDimensionalComponents
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The orbit in a product chart

Let the functions of an affine open be the polynomials in `z_1, …, z_d` and `σ_1, …, σ_p`, vector
fields kill the `σ` and be triangular on the `z`, and a set `Y` through the origin be kept by
them. Then `σ = 0` lies in the closure of `Y`; if this closure is irreducible of dimension at most
`d` it is `σ = 0` on the chart.

## Main results

* `MvPolynomial.mem_span_of_pderiv_mem`: ideals kept by the derivatives along `z` at the origin.
* `Semipurity.mem_closure_iff_of_slice`: the orbit is `σ = 0`.
-/

universe u

noncomputable section

namespace SatakePackage.MvPolynomial

open _root_.MvPolynomial

variable {k : Type u} [Field k] {α β : Type*}

/-- Setting the variables of the second kind to zero. -/
def orbitEval (k : Type u) [Field k] (α β : Type*) :
    MvPolynomial (α ⊕ β) k →ₐ[k] MvPolynomial α k :=
  aeval (Sum.elim X fun _ => 0)

/-- It is left inverse to the inclusion. -/
theorem orbitEval_rename (f : MvPolynomial α k) :
    orbitEval k α β (rename Sum.inl f) = f := by
  rw [orbitEval, aeval_rename, Sum.elim_comp_inl, aeval_X_left_apply]

/-- Its kernel is spanned by the variables of the second kind. -/
theorem ker_orbitEval :
    RingHom.ker (orbitEval k α β) = Ideal.span (X '' Set.range (Sum.inr : β → α ⊕ β)) := by
  refine le_antisymm (fun f hf => ?_) (Ideal.span_le.2 ?_)
  · have hsub : ∀ g : MvPolynomial (α ⊕ β) k, g - rename Sum.inl (orbitEval k α β g) ∈
        Ideal.span (X '' Set.range (Sum.inr : β → α ⊕ β)) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a => simp [orbitEval]
      | add g h hg hh =>
        rw [map_add, map_add, add_sub_add_comm]
        exact add_mem hg hh
      | mul_X g i hg =>
        rcases i with a | b
        · have : orbitEval k α β (X (Sum.inl a)) = X a := by simp [orbitEval]
          rw [map_mul, map_mul, this, rename_X, ← sub_mul]
          exact Ideal.mul_mem_right _ _ hg
        · have : orbitEval k α β (X (Sum.inr b)) = 0 := by simp [orbitEval]
          rw [map_mul, this, mul_zero, map_zero, sub_zero]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ⟨b, rfl⟩, rfl⟩)
    have h := hsub f
    rwa [show orbitEval k α β f = 0 from hf, map_zero, sub_zero] at h
  · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    simp [orbitEval]

/-- An ideal vanishing at the origin and kept by the derivatives of the first kind lies in the
span of the variables of the second kind. -/
theorem mem_span_of_pderiv_mem [CharZero k] {I : Ideal (MvPolynomial (α ⊕ β) k)}
    (hI : ∀ a, ∀ f ∈ I, pderiv (Sum.inl a) f ∈ I) (h0 : ∀ f ∈ I, constantCoeff f = 0)
    {f : MvPolynomial (α ⊕ β) k} (hf : f ∈ I) :
    f ∈ Ideal.span (X '' Set.range (Sum.inr : β → α ⊕ β)) := by
  classical
  refine mem_ideal_span_X_image.2 fun m hm => ?_
  by_contra! hout
  refine mem_support_iff.1 hm ?_
  clear hm
  suffices key : ∀ n, ∀ m : α ⊕ β →₀ ℕ, m.sum (fun _ c => c) = n →
      (∀ b, m (Sum.inr b) = 0) → ∀ f ∈ I, coeff m f = 0 from
    key _ m rfl (fun b => hout _ ⟨b, rfl⟩) f hf
  intro n
  induction n with
  | zero =>
    intro m hm _ f hf
    have : m = 0 := Finsupp.ext fun i => by
      by_contra h
      exact h ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).1 hm i
        (Finsupp.mem_support_iff.2 h))
    rw [this, ← constantCoeff_eq]
    exact h0 f hf
  | succ n ih =>
    intro m hm hb f hf
    obtain ⟨i, hi⟩ : m.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h => by
      simp [h] at hm
    rcases i with a | b
    swap
    · exact absurd (hb b) (Finsupp.mem_support_iff.1 hi)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + Finsupp.single (Sum.inl a) 1 :=
      ⟨m - Finsupp.single (Sum.inl a) 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)))).symm⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at hm
    have h := ih m' (by omega) (fun b => by simpa using hb b) _ (hI a f hf)
    rw [coeff_pderiv] at h
    exact (mul_eq_zero.1 h).resolve_right (Nat.cast_add_one_ne_zero _)

/-- An ideal kept by derivations triangular on the variables of the first kind is kept by their
derivatives. -/
theorem pderiv_mem_of_derivation_mem {d : ℕ} [Fintype β]
    {D : Fin d → Derivation k (MvPolynomial (Fin d ⊕ β) k) (MvPolynomial (Fin d ⊕ β) k)}
    (hσ : ∀ a l, D a (X (Sum.inr l)) = 0) (hz : ∀ a, D a (X (Sum.inl a)) = 1)
    (hz' : ∀ a b, b < a → D a (X (Sum.inl b)) = 0) {I : Ideal (MvPolynomial (Fin d ⊕ β) k)}
    (hI : ∀ a, ∀ f ∈ I, D a f ∈ I) (a : Fin d) {f : MvPolynomial (Fin d ⊕ β) k} (hf : f ∈ I) :
    pderiv (Sum.inl a) f ∈ I := by
  classical
  have hsum : D a = ∑ i, D a (X i) • pderiv i := derivation_ext fun j => by
    rw [← Derivation.coeFnAddMonoidHom_apply (∑ i, D a (X i) • pderiv i), map_sum,
      Finset.sum_apply]
    simp [pderiv_X, Pi.single_apply]
  obtain ⟨j, hj⟩ : ∃ j, d ≤ (a : ℕ) + j := ⟨d, Nat.le_add_left _ _⟩
  induction j generalizing a with
  | zero => exact absurd a.2 (by omega)
  | succ j ih =>
    have h := hI a f hf
    rw [hsum, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply,
      Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset β))
        (fun l _ => by simp [hσ]), add_zero,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, hz, one_smul] at h
    refine (Ideal.add_mem_iff_left I (Ideal.sum_mem _ fun b hb => ?_)).1 h
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hb) with hlt | hgt
    · rw [hz' a b hlt, zero_smul]; exact zero_mem _
    · exact Ideal.mul_mem_left _ _ (ih b (hsum := derivation_ext fun j => by
        rw [← Derivation.coeFnAddMonoidHom_apply (∑ i, D b (X i) • pderiv i), map_sum,
          Finset.sum_apply]
        simp [pderiv_X, Pi.single_apply]) (by have := Fin.lt_def.1 hgt; omega))

end SatakePackage.MvPolynomial

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands Topology MvPolynomial SatakePackage.MvPolynomial

namespace SatakePackage.Semipurity

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}
  (hU : IsAffineOpen U) {d p : ℕ}
  (e : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k] Γ(X.left, U))

omit hU in
/-- A function without constant term vanishes at the origin. -/
theorem notMem_basicOpen_of_constantCoeff_eq_zero {σ : Type*}
    (e : MvPolynomial σ k ≃ₐ[k] Γ(X.left, U)) {x : X.left} (hxU : x ∈ U)
    (hx : ∀ i, x ∉ X.left.basicOpen (e (MvPolynomial.X i))) {f : MvPolynomial σ k}
    (hf : constantCoeff f = 0) : x ∉ X.left.basicOpen (e f) := by
  let G := (X.left.presheaf.germ U x hxU).hom
  have hpt : ∀ r : MvPolynomial σ k, G (e (r - MvPolynomial.C (constantCoeff r))) ∈
      IsLocalRing.maximalIdeal (X.left.presheaf.stalk x) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm, map_add, map_add]
      exact add_mem hp hq
    | mul_X p i _ =>
      have hi : G (e (MvPolynomial.X i)) ∈
          IsLocalRing.maximalIdeal (X.left.presheaf.stalk x) := fun hu =>
        hx i ((Scheme.mem_basicOpen _ _ _ hxU).2 hu)
      rw [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero, map_mul, map_mul]
      exact Ideal.mul_mem_left _ _ hi
  have h := hpt f
  rw [hf, map_zero, sub_zero] at h
  exact fun hu => h ((Scheme.mem_basicOpen _ _ _ hxU).1 hu)

variable [CharZero k] {v : Fin d → vectorFields X U}
  (hvσ : ∀ a l, vectorFieldApply (v a) (e (MvPolynomial.X (Sum.inr l))) = 0)
  (hvz : ∀ a, vectorFieldApply (v a) (e (MvPolynomial.X (Sum.inl a))) = 1)
  (hvz' : ∀ a b, b < a → vectorFieldApply (v a) (e (MvPolynomial.X (Sum.inl b))) = 0)
  {Y : Set X.left}
  (htan : ∀ a f, (∀ (x) (hx : x ∈ U), x ∈ Y → f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) →
    ∀ (x) (hx : x ∈ U), x ∈ Y → vectorFieldApply (v a) f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal)
  {x₀ : X.left} (hx₀ : x₀ ∈ U) (hx₀Y : x₀ ∈ Y)
  (horigin : ∀ i, x₀ ∉ X.left.basicOpen (e (MvPolynomial.X i)))

include hvσ hvz hvz' htan hx₀ hx₀Y horigin in
/-- A function vanishing on the kept set is a combination of the slice coordinates. -/
theorem mem_span_of_forall_mem_prime {f : MvPolynomial (Fin d ⊕ Fin p) k}
    (hf : ∀ (x) (hx : x ∈ U), x ∈ Y → e f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    f ∈ Ideal.span (MvPolynomial.X '' Set.range (Sum.inr : Fin p → Fin d ⊕ Fin p)) := by
  let I : Ideal (MvPolynomial (Fin d ⊕ Fin p) k) :=
    ⨅ (x : X.left) (hx : x ∈ U) (_ : x ∈ Y), (hU.primeIdealOf ⟨x, hx⟩).asIdeal.comap e
  have hmem : ∀ g, g ∈ I ↔
      ∀ (x) (hx : x ∈ U), x ∈ Y → e g ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := fun g => by
    simp [I]
  let D : Fin d → Derivation k (MvPolynomial (Fin d ⊕ Fin p) k) (MvPolynomial (Fin d ⊕ Fin p) k) :=
    fun a => Derivation.mk'
      (e.symm.toLinearMap ∘ₗ (vectorFieldDerivation (v a)).toLinearMap ∘ₗ e.toLinearMap)
      fun p q => by simp [map_mul, smul_eq_mul]
  have hD : ∀ a g, e (D a g) = vectorFieldApply (v a) (e g) := fun a g =>
    e.apply_symm_apply _
  refine mem_span_of_pderiv_mem (I := I) (fun a g hg => ?_) (fun g hg => ?_) ((hmem f).2 hf)
  · refine pderiv_mem_of_derivation_mem (D := D)
      (fun a l => e.injective ((hD a _).trans ((hvσ a l).trans (map_zero e).symm)))
      (fun a => e.injective ((hD a _).trans ((hvz a).trans (map_one e).symm)))
      (fun a b h => e.injective ((hD a _).trans ((hvz' a b h).trans (map_zero e).symm)))
      (fun a g hg => (hmem _).2 fun x hx hxY => ?_) a hg
    rw [hD]
    exact htan a _ ((hmem g).1 hg) x hx hxY
  · by_contra h0
    have hC : e (MvPolynomial.C (constantCoeff g)) =
        algebraMap k Γ(X.left, U) (constantCoeff g) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    have h1 := (hmem g).1 hg x₀ hx₀ hx₀Y
    have h2 : e (g - MvPolynomial.C (constantCoeff g)) ∈
        (hU.primeIdealOf ⟨x₀, hx₀⟩).asIdeal := by
      by_contra h
      exact notMem_basicOpen_of_constantCoeff_eq_zero e hx₀ horigin (by simp)
        ((Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨x₀, hx₀⟩ _).2 h)
    have h3 := sub_mem h1 h2
    rw [map_sub, sub_sub_cancel, hC] at h3
    exact (hU.primeIdealOf ⟨x₀, hx₀⟩).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h3 ((isUnit_iff_ne_zero.2 h0).map _))

include hU hvσ hvz hvz' htan hx₀ hx₀Y horigin in
/-- The coordinate subspace `σ = 0` lies in the closure of the kept set. -/
theorem mem_closure_of_forall_notMem_basicOpen {x : X.left} (hx : x ∈ U)
    (hxσ : ∀ l, x ∉ X.left.basicOpen (e (MvPolynomial.X (Sum.inr l)))) : x ∈ closure Y := by
  rw [mem_closure_iff]
  intro W hW hxW
  by_contra hne
  obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨x, hxW⟩ hx
  obtain ⟨r, rfl⟩ := e.surjective g
  have hr := mem_span_of_forall_mem_prime hU e hvσ hvz hvz' htan hx₀ hx₀Y horigin (f := r)
    fun y hy hyY => by
      by_contra h
      exact hne ⟨y, hgW ((Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨y, hy⟩ _).2 h), hyY⟩
  have : e r ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    refine (show Ideal.span (MvPolynomial.X '' Set.range (Sum.inr : Fin p → Fin d ⊕ Fin p)) ≤
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.comap e from Ideal.span_le.2 ?_) hr
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    by_contra h
    exact hxσ l ((Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨x, hx⟩ _).2 h)
  exact (Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨x, hx⟩ _).1 hxg this

include hU hvσ hvz hvz' htan hx₀ hx₀Y horigin in
/-- **The orbit is the coordinate subspace `σ = 0` of the chart.** -/
theorem mem_closure_iff_of_slice (hY : IsIrreducible Y)
    (hdim : topologicalKrullDim ↥(closure Y) ≤ (d : ℕ)) {x : X.left} (hx : x ∈ U) :
    x ∈ closure Y ↔ ∀ l, x ∉ X.left.basicOpen (e (MvPolynomial.X (Sum.inr l))) := by
  refine ⟨fun hxY => ?_,
    mem_closure_of_forall_notMem_basicOpen hU e hvσ hvz hvz' htan hx₀ hx₀Y horigin hx⟩
  let π : Γ(X.left, U) →+* MvPolynomial (Fin d) k :=
    (orbitEval k (Fin d) (Fin p)).toRingHom.comp e.symm.toRingEquiv.toRingHom
  have hπ : Function.Surjective π := fun f =>
    ⟨e (rename Sum.inl f), by simp [π, orbitEval_rename]⟩
  let D' : Set (PrimeSpectrum Γ(X.left, U)) := Set.range (PrimeSpectrum.comap π)
  let C' : Set (PrimeSpectrum Γ(X.left, U)) := hU.fromSpec ⁻¹' closure Y
  have hker : ∀ q : PrimeSpectrum Γ(X.left, U), q ∈ D' ↔
      ∀ l, e (MvPolynomial.X (Sum.inr l)) ∈ q.asIdeal := fun q => by
    rw [show D' = PrimeSpectrum.zeroLocus (RingHom.ker π) from range_comap_of_surjective _ _ hπ,
      PrimeSpectrum.mem_zeroLocus]
    refine ⟨fun h l => h (by simp [π, orbitEval]), fun h f hf => ?_⟩
    obtain ⟨r, rfl⟩ := e.surjective f
    have hr : r ∈ RingHom.ker (orbitEval k (Fin d) (Fin p)) := by simpa [π] using hf
    rw [ker_orbitEval] at hr
    refine (show Ideal.span (MvPolynomial.X '' Set.range (Sum.inr : Fin p → Fin d ⊕ Fin p)) ≤
      q.asIdeal.comap e from Ideal.span_le.2 ?_) hr
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact h l
  have hmem : ∀ q : PrimeSpectrum Γ(X.left, U), hU.fromSpec q ∈ U := fun q => by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨q, rfl⟩
  have hsub : D' ⊆ C' := fun q hq =>
    mem_closure_of_forall_notMem_basicOpen hU e hvσ hvz hvz' htan hx₀ hx₀Y horigin (hmem q)
      fun l hl => by
        have := (Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨_, hmem q⟩ _).1 hl
        rw [IsAffineOpen.primeIdealOf_fromSpec hU q (hmem q)] at this
        exact this ((hker q).1 hq l)
  have hemb := PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ π hπ
  have hcd : (hU.fromSpec : _ → X.left) ⁻¹' closure Y = C' := rfl
  have hC' : IsIrreducible C' := by
    refine ⟨⟨_, (show hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) ∈ closure Y by
      rw [hU.fromSpec_primeIdealOf]; exact hxY)⟩, ?_⟩
    exact hY.closure.isPreirreducible.preimage hU.fromSpec.isOpenEmbedding
  have heq : D' = C' := by
    refine IsIrreducible.eq_of_le_topologicalKrullDim (e := d) ?_ hemb.isClosed_range hC'
      (isClosed_closure.preimage hU.fromSpec.continuous) hsub ?_ ?_
    · rw [show D' = PrimeSpectrum.comap π '' Set.univ from Set.image_univ.symm]
      exact (irreducibleSpace_def _).1 inferInstance |>.image _ hemb.continuous.continuousOn
    · rw [show ((d : ℕ) : WithBot ℕ∞) = ringKrullDim (MvPolynomial (Fin d) k) by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]; simp,
        ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      exact (IsHomeomorph.topologicalKrullDim_eq _
        hemb.isEmbedding.toHomeomorph.isHomeomorph).le
    · refine le_trans ?_ hdim
      refine (IsInducing.codRestrict (e := fun q : C' => hU.fromSpec q.1) ?_
        (fun q => q.2)).topologicalKrullDim_le
      exact hU.fromSpec.isOpenEmbedding.isInducing.comp IsInducing.subtypeVal
  intro l
  have hq : hU.primeIdealOf ⟨x, hx⟩ ∈ D' := by
    rw [heq]
    change hU.fromSpec _ ∈ closure Y
    rwa [hU.fromSpec_primeIdealOf]
  exact fun hl => (Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨x, hx⟩ _).1 hl
    ((hker _).1 hq l)

end SatakePackage.Semipurity
