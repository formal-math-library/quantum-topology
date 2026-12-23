/-
Invariant multilinear forms of a representation determine the Lie algebra of the group.
-/
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.InvariantTheory.Comodule.FreeAction
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Invariant forms determine the Lie algebra

Let `c` be the matrix of coefficients of a faithful representation of a linearly reductive group.
A matrix that kills all invariant multilinear forms on rows is the matrix of a point derivation: the
derivation of the polynomial ring in the coefficients that it defines descends to the group, since
the invariant integral of its values is the value of a derived invariant form.  Finitely many forms
suffice, and they suffice for matrices with entries in any module.

## Main definitions

* `SatakeTheory.CoarseFunctor.Lambda.IsInvariantForm`: invariant multilinear forms on rows.
* `SatakeTheory.CoarseFunctor.Lambda.formDeriv`: the derivative of a form along a matrix.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.exists_pointDerivation`
* `SatakeTheory.CoarseFunctor.Lambda.exists_invariantForms`
* `SatakeTheory.CoarseFunctor.Lambda.exists_linearMap_of_formDeriv_eq_zero`
-/

noncomputable section

open TensorProduct Coalgebra Function HopfAlgebra

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}

/-- A multilinear form of degree `p` on rows of length `n`, given by its values on the standard
rows, is invariant under the matrix of coefficients `c`. -/
def IsInvariantForm (c : Fin n → Fin n → H) {p : ℕ} (β : (Fin p → Fin n) → k) : Prop :=
  ∀ J, ∑ I, β I • ∏ l, c (J l) (I l) = algebraMap k H (β J)

/-- The derivative of a form along a matrix with entries in a module: `(β X) J` is the sum of the
values of `β` at `J` with one row `J l` replaced by its image under `X`. -/
def formDeriv {M : Type*} [AddCommMonoid M] [Module k M] {p : ℕ} (X : Fin n → Fin n → M)
    (β : (Fin p → Fin n) → k) (J : Fin p → Fin n) : M :=
  ∑ l, ∑ i, β (update J l i) • X (J l) i

/-- The Leibniz rule for a finite product. -/
theorem derivation_prod {k A M ι : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]
    [AddCommMonoid M] [Module A M] [Module k M] (D : Derivation k A M) [DecidableEq ι]
    (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) • D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h)),
      mul_smul]

variable {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)

include hc in
/-- The comultiplication of a product of coefficients. -/
theorem comul_prod {p : ℕ} (M J : Fin p → Fin n) :
    comul (R := k) (∏ l, c (M l) (J l)) =
      ∑ I : Fin p → Fin n, (∏ l, c (M l) (I l)) ⊗ₜ[k] ∏ l, c (I l) (J l) := by
  have h := map_prod (Bialgebra.comulAlgHom k H) (fun l ↦ c (M l) (J l)) Finset.univ
  simp only [Bialgebra.comulAlgHom_apply, hc.1, Finset.prod_univ_sum, Fintype.piFinset_univ] at h
  rw [h]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hsplit : ∀ x y : H, x ⊗ₜ[k] y = (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) x *
      (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) y := by simp
  simp only [hsplit, Finset.prod_mul_distrib, map_prod]

include hc in
/-- The integrals of the products of coefficients are invariant forms. -/
theorem isInvariantForm_average {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    {p : ℕ} (J : Fin p → Fin n) : IsInvariantForm c fun I ↦ μ (∏ l, c (I l) (J l)) := fun M ↦ by
  have h := hμ.contract (∏ l, c (M l) (J l))
  rw [comul_prod hc, map_sum, map_sum] at h
  simpa [Algebra.algebraMap_eq_smul_one] using h

include hc in
/-- **Invariant forms determine the Lie algebra**: a matrix that kills all invariant forms of a
faithful representation is the matrix of a point derivation. -/
theorem exists_pointDerivation {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun q : Fin n × Fin n ↦ c q.1 q.2) = ⊤)
    {X : Fin n → Fin n → k}
    (hX : ∀ (p : ℕ) (β : (Fin p → Fin n) → k), IsInvariantForm c β → formDeriv X β = 0) :
    ∃ δ : PointDerivation k H,
      ∀ i j, PointDerivation.toForm k H δ (c i j) = X i j := by
  let S := MvPolynomial (Fin n × Fin n) k
  let π : S →ₐ[k] H := MvPolynomial.aeval fun q ↦ c q.1 q.2
  let _ : Algebra S H := π.toAlgebra
  have : IsScalarTower k S H := IsScalarTower.of_algebraMap_eq fun r ↦ (π.commutes r).symm
  have hsmul : ∀ (f : S) (h : H), f • h = π f * h := fun f h ↦ Algebra.smul_def f h
  have hπ : Function.Surjective π := by
    rw [← AlgHom.range_eq_top, ← htop, Algebra.adjoin_range_eq_range_aeval]
  let D : Derivation k S H := MvPolynomial.mkDerivation k fun q ↦ ∑ i, X q.1 i • c i q.2
  have hD : ∀ q, D (MvPolynomial.X q) = ∑ i, X q.1 i • c i q.2 := fun q ↦
    MvPolynomial.mkDerivation_X ..
  have hword : ∀ w : List (Fin n × Fin n), μ (D (w.map MvPolynomial.X).prod) = 0 := fun w ↦ by
    let I : Fin w.length → Fin n := fun l ↦ (w.get l).1
    let J : Fin w.length → Fin n := fun l ↦ (w.get l).2
    refine Eq.trans ?_ (congrFun (hX _ _ (isInvariantForm_average hc hμ J)) I)
    rw [← Fin.prod_univ_fun_getElem, derivation_prod, map_sum, formDeriv]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hsmul, map_prod, hD, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    congr 2
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l), update_self]
    congr 1
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    rw [update_of_ne (Finset.ne_of_mem_erase hm)]
    exact MvPolynomial.aeval_X ..
  have hall : ∀ P, μ (D P) = 0 := fun P ↦ by
    have hP : P ∈ Submodule.span k
        (Submonoid.closure (Set.range (MvPolynomial.X (R := k) (σ := Fin n × Fin n))) : Set S) := by
      rw [← Algebra.adjoin_eq_span, MvPolynomial.adjoin_range_X]
      trivial
    induction hP using Submodule.span_induction with
    | mem P hP =>
      rw [← FreeMonoid.mrange_lift] at hP
      obtain ⟨w, rfl⟩ := hP
      exact (congrArg (fun P ↦ μ (D P)) (FreeMonoid.lift_apply ..)).trans (hword w.toList)
    | zero => rw [map_zero, map_zero]
    | add P Q _ _ hP hQ => rw [map_add, map_add, hP, hQ, add_zero]
    | smul a P _ hP => rw [D.map_smul, map_smul, hP, smul_zero]
  have hker : ∀ f, π f = 0 → D f = 0 := fun f hf ↦ hμ.eq_zero_of_mul fun h ↦ by
    obtain ⟨u, rfl⟩ := hπ h
    have := hall (f * u)
    rwa [D.leibniz, hsmul, hf, zero_mul, zero_add, hsmul, mul_comm] at this
  obtain ⟨g, hg⟩ := π.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  replace hg : ∀ h, π (g h) = h := LinearMap.congr_fun hg
  have hDg : ∀ f, D (g (π f)) = D f := fun f ↦
    sub_eq_zero.1 ((map_sub D _ _).symm.trans (hker _ (by rw [map_sub, hg, sub_self])))
  refine ⟨PointDerivation.mk (counit (R := k) (A := H) ∘ₗ (D : S →ₗ[k] H) ∘ₗ g)
    fun a b ↦ ?_, fun i j ↦ ?_⟩
  · have h := hDg (g a * g b)
    rw [map_mul, hg, hg, D.leibniz, hsmul, hsmul, hg, hg] at h
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe, h,
      map_add, Bialgebra.counit_mul]
    ring
  · have h := hDg (MvPolynomial.X (i, j))
    rw [MvPolynomial.aeval_X] at h
    simp [h, hD, hc.2]

include hc in
/-- Finitely many invariant forms determine the Lie algebra. -/
theorem exists_invariantForms {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun q : Fin n × Fin n ↦ c q.1 q.2) = ⊤) :
    ∃ (m : ℕ) (p : Fin m → ℕ) (β : ∀ l, (Fin (p l) → Fin n) → k),
      (∀ l, IsInvariantForm c (β l)) ∧
      ∀ X : Fin n → Fin n → k, (∀ l, formDeriv X (β l) = 0) →
        ∃ δ : PointDerivation k H,
          ∀ i j, PointDerivation.toForm k H δ (c i j) = X i j := by
  let F : (Σ p : ℕ, ((Fin p → Fin n) → k) × (Fin p → Fin n)) → Module.Dual k (Fin n → Fin n → k) :=
    fun q ↦ ∑ l, ∑ i, q.2.1 (update q.2.2 l i) •
      (LinearMap.proj i : (Fin n → k) →ₗ[k] k) ∘ₗ LinearMap.proj (q.2.2 l)
  have hF : ∀ q X, F q X = formDeriv X q.2.1 q.2.2 := fun q X ↦ by
    simp [F, formDeriv]
  let s : Set (Module.Dual k (Fin n → Fin n → k)) := F '' {q | IsInvariantForm c q.2.1}
  obtain ⟨t, hts, ht⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).1
    (IsNoetherian.noetherian (Submodule.span k s))
  choose q hq hqF using fun l : Fin t.card ↦ hts (t.equivFin.symm l).2
  refine ⟨t.card, fun l ↦ (q l).1, fun l ↦ (q l).2.1, hq, fun X hX ↦
    exists_pointDerivation hc hμ htop fun p β hβ ↦ funext fun J ↦ ?_⟩
  have hker : Submodule.span k s ≤ LinearMap.ker (LinearMap.applyₗ X : _ →ₗ[k] k) := by
    rw [ht, Submodule.span_le]
    intro f hf
    obtain ⟨l, hl⟩ := t.equivFin.symm.surjective ⟨f, hf⟩
    have h : F (q l) = f := (hqF l).trans (congrArg Subtype.val hl)
    exact (LinearMap.congr_fun h X).symm.trans ((hF _ _).trans (congrFun (hX l) _))
  exact (hF ⟨p, β, J⟩ X).symm.trans (hker (Submodule.subset_span ⟨_, hβ, rfl⟩))

/-- Forms that determine the Lie algebra determine its points over every module. -/
theorem exists_linearMap_of_formDeriv_eq_zero {α : Type*} {p : α → ℕ}
    {β : ∀ l, (Fin (p l) → Fin n) → k}
    (hβ : ∀ X : Fin n → Fin n → k, (∀ l, formDeriv X (β l) = 0) →
      ∃ δ : PointDerivation k H,
        ∀ i j, PointDerivation.toForm k H δ (c i j) = X i j)
    {M : Type*} [AddCommGroup M] [Module k M] {X : Fin n → Fin n → M}
    (hX : ∀ l, formDeriv X (β l) = 0) :
    ∃ ξ : H →ₗ[k] M, (∀ a b, ξ (a * b) = counit (R := k) a • ξ b + counit (R := k) b • ξ a) ∧
      ∀ i j, ξ (c i j) = X i j := by
  classical
  let b := Module.Basis.ofVectorSpace k M
  have hcoord : ∀ a, ∃ δ : PointDerivation k H,
      ∀ i j, PointDerivation.toForm k H δ (c i j) = b.repr (X i j) a := fun a ↦
    hβ (fun i j ↦ b.repr (X i j) a) fun l ↦ funext fun J ↦ by
      simpa [formDeriv] using congrArg (fun x ↦ b.repr x a) (congrFun (hX l) J)
  choose δ hδ using hcoord
  let s := Finset.univ.biUnion fun q : Fin n × Fin n ↦ (b.repr (X q.1 q.2)).support
  refine ⟨∑ a ∈ s, (PointDerivation.toForm k H (δ a)).smulRight (b a), fun x y ↦ ?_,
    fun i j ↦ ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Finset.smul_sum,
      ← Finset.sum_add_distrib, PointDerivation.toForm_mul, smul_smul, ← add_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_comm (counit y)]
  · simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, hδ]
    rw [← Finsupp.sum_of_support_subset (b.repr (X i j)) (s := s) (fun a ha ↦
      Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, ha⟩) (fun a r ↦ r • b a) (by simp)]
    exact b.linearCombination_repr _

end SatakeTheory.CoarseFunctor.Lambda
