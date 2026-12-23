import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan
import Canon.Lemmas.MainEquivalence.Connected.HorizontalLine
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Restrict
import Mathlib.Algebra.DualNumber

/-!
# Forms with values in a bundle with a connection

On a smooth projective curve over an algebraically closed field of characteristic zero, a vector
bundle with a connection has degree zero.  If it has no horizontal sections and the genus is at
least two, then some regular form with values in it is not the image of a section.  Horizontal
sections disappear if a multiple of a regular form is added to the connection.

## Main results

* `Derivation.inv_det_smul`: the logarithmic derivative of a determinant.
* `CurveField.IsLatticeFamily.chi_eq_of_connection`
* `CurveField.IsLatticeFamily.exists_form_forall_ne`
* `CurveField.finite_setOf_exists_horizontal`
-/

open Module AlgebraicSet
open KaehlerDifferential (D)
open scoped KaehlerDifferential

open DualNumber in
/-- **The logarithmic derivative of a determinant** is a trace. -/
theorem Derivation.inv_det_smul {k K E n : Type*} [CommRing k] [Field K] [Algebra k K]
    [AddCommGroup E] [Module k E] [Module K E] [IsScalarTower k K E] [Fintype n] [DecidableEq n]
    (δ : Derivation k K E) {M : Matrix n n K} (hM : M.det ≠ 0) :
    M.det⁻¹ • δ M.det = ∑ i, ∑ j, M⁻¹ i j • δ (M j i) := by
  have key (δ : Derivation k K K) : δ M.det = M.det * (M⁻¹ * M.map δ).trace := by
    let φ : K →+* K[ε] :=
      { toFun f := .inl f + .inr (δ f)
        map_one' := by simp
        map_mul' f g := by ext <;> simp [mul_comm]
        map_zero' := by simp
        map_add' f g := by ext <;> simp }
    have h1 : φ.mapMatrix M = (TrivSqZeroExt.inlHom K K).mapMatrix M *
        (1 + (ε : K[ε]) • (TrivSqZeroExt.inlHom K K).mapMatrix (M⁻¹ * M.map δ)) := by
      rw [mul_add, mul_one, mul_smul_comm, ← map_mul, Matrix.mul_nonsing_inv_cancel_left _ _
        (isUnit_iff_ne_zero.2 hM)]
      ext i j <;> simp [φ]
    have h2 := congrArg TrivSqZeroExt.snd (φ.map_det M)
    rw [h1, Matrix.det_mul, Matrix.det_one_add_smul, ← RingHom.map_det, eps_pow_two, mul_zero,
      add_zero, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace] at h2
    simpa [φ] using h2
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun ℓ ↦ ?_)
  have h := key (ℓ.compDer δ)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply] at h
  rw [map_sub, _root_.map_smul, sub_eq_zero, map_sum]
  simp only [map_sum, _root_.map_smul]
  rw [show ℓ (δ M.det) = _ from h, smul_eq_mul, inv_mul_cancel_left₀ hM]
  rfl

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [CharZero k]
  [IsCurveField k K] {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V} {N : V →ₗ[k] Dual K V →ₗ[K] Ω[K⁄k]}

/-- **A bundle with a connection has degree zero.** -/
theorem IsLatticeFamily.chi_eq_of_connection (hL : IsLatticeFamily L)
    (hN : ∀ (f : K) v φ, N (f • v) φ = φ v • D k K f + f • N v φ)
    (hreg : ∀ x, ∀ v ∈ L x, ∀ φ : Dual K V, (∀ w ∈ L x, φ w ∈ x.ring) → N v φ ∈ regularForms x) :
    chi L = finrank K V * (1 - genus k K : ℤ) := by
  obtain ⟨b, hb⟩ := hL.exists_generic
  choose c hc using hL.exists_basis
  obtain ⟨-, hfin, hchi⟩ := chi_eq b c hc hb
  have hdet (x) : b.det (c x) ≠ 0 := (b.isUnit_det (c x)).ne_zero
  have htr (x) : ∑ j, N (c x j) ((c x).coord j) =
      (b.det (c x))⁻¹ • D k K (b.det (c x)) + ∑ i, N (b i) (b.coord i) := by
    have hinv : (b.toMatrix (c x))⁻¹ = (c x).toMatrix b :=
      Matrix.inv_eq_left_inv (Basis.toMatrix_mul_toMatrix_flip _ _)
    have hcoord (i) : b.coord i = ∑ j, b.toMatrix (c x) i j • (c x).coord j :=
      (c x).ext fun l ↦ by simp [Basis.toMatrix_apply, Finsupp.single_apply]
    rw [b.det_apply, Derivation.inv_det_smul _ (hdet x), hinv]
    simp_rw [hcoord, map_sum, _root_.map_smul]
    rw [Finset.sum_comm (f := fun i j ↦ b.toMatrix (c x) i j • N (b i) ((c x).coord j)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [← b.sum_toMatrix_smul_self (c x) j]
    rw [map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hN _ _ _
  have hres (x) : (ord x (b.det (c x)) : k) = -placeResidue x (∑ i, N (b i) (b.coord i)) := by
    have h1 : placeResidue x (∑ j, N (c x j) ((c x).coord j)) = 0 := by
      refine placeResidue_eq_zero (sum_mem fun j _ ↦ hreg x _ ?_ _ fun w hw ↦ ?_)
      · rw [hc]
        exact self_mem_basisLattice _ _ _
      · exact mem_basisLattice.1 (hc x ▸ hw) j
    rw [htr, map_add] at h1
    rw [eq_neg_iff_add_eq_zero, ← h1, add_left_inj]
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    obtain ⟨g, hg0, hg⟩ : ∃ g ≠ 0, b.det (c x) = g * π ^ (ord x (b.det (c x)) - 1) :=
      ⟨b.det (c x) * π ^ (1 - ord x (b.det (c x))), mul_ne_zero (hdet x) (zpow_ne_zero _ hπ0), by
        rw [mul_assoc, ← zpow_add₀ hπ0]
        simp⟩
    have hg1 : ord x g = 1 := by
      have h2 := congrArg (ord x) hg
      rw [ord_mul x hg0 (zpow_ne_zero _ hπ0), ord_zpow, hπ] at h2
      linarith
    generalize ord x (b.det (c x)) = n at hg ⊢
    have e₁ : (g * π ^ (n - 1))⁻¹ * g * ((n - 1 : ℤ) : K) * π ^ (n - 1 - 1) =
        ((n - 1 : ℤ) : K) * π⁻¹ := by
      rw [zpow_sub_one₀ hπ0 (n - 1)]
      field_simp
    have e₂ : (g * π ^ (n - 1))⁻¹ * π ^ (n - 1) = g⁻¹ := by
      field_simp
    have hD : (b.det (c x))⁻¹ • D k K (b.det (c x)) =
        ((n - 1 : ℤ) : k) • (π⁻¹ • D k K π) + g⁻¹ • D k K g := by
      rw [hg, Derivation.leibniz, Derivation.leibniz_zpow, smul_add, ← Int.cast_smul_eq_zsmul K,
        smul_smul, smul_smul, smul_smul, smul_smul, e₁, e₂, ← algebraMap_smul K ((n - 1 : ℤ) : k),
        map_intCast, smul_smul]
    rw [hD, map_add, _root_.map_smul, placeResidue_inv_smul_D x hg1, placeResidue_inv_smul_D x hπ]
    simp
  have hsum : ∑ᶠ x, ord x (b.det (c x)) = 0 := by
    have h1 := (Int.castAddHom k).map_finsum hfin
    simp only [Int.coe_castAddHom, hres, finsum_neg_distrib, finsum_placeResidue_eq_zero,
      neg_zero] at h1
    exact_mod_cast h1
  rw [hchi, hsum, Fintype.card_fin, sub_zero]

/-- A vector with regular image under a regular connection is regular. -/
theorem IsLatticeFamily.mem_of_regular (hL : IsLatticeFamily L)
    (hN : ∀ (f : K) v φ, N (f • v) φ = φ v • D k K f + f • N v φ) {x : Place k K}
    (hreg : ∀ v ∈ L x, ∀ φ : Dual K V, (∀ w ∈ L x, φ w ∈ x.ring) → N v φ ∈ regularForms x) {v : V}
    (hv : ∀ φ : Dual K V, (∀ w ∈ L x, φ w ∈ x.ring) → N v φ ∈ regularForms x) : v ∈ L x := by
  classical
  obtain ⟨b, hb⟩ := hL.exists_basis x
  rw [hb, mem_basisLattice]
  by_contra! hcon
  obtain ⟨j, hj⟩ := hcon
  have hj0 : b.repr v j ≠ 0 := fun h ↦ hj (by simp [h])
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i ↦ b.repr v i ≠ 0)
    (fun i ↦ ord x (b.repr v i)) ⟨j, by simpa using hj0⟩
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have hi0 : b.repr v i ≠ 0 := by simpa using hi
  have hlt : ord x (b.repr v i) < 0 :=
    (hmin j (by simpa using hj0)).trans_lt (not_le.1 fun h ↦ hj (mem_ring_of_ord_nonneg x h))
  set n := -ord x (b.repr v i)
  have ht : π ^ n ∈ x.ring := mem_ring_of_ord_nonneg x (by rw [ord_zpow, hπ]; omega)
  have hcoord (w) (hw : w ∈ L x) : b.coord i w ∈ x.ring := mem_basisLattice.1 (hb ▸ hw) i
  have hmem : π ^ n • v ∈ L x := by
    rw [hb, mem_basisLattice]
    intro l
    rw [_root_.map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hl : b.repr v l = 0
    · simp [hl]
    · have := hmin l (by simpa using hl)
      refine mem_ring_of_ord_nonneg x ?_
      rw [ord_mul x (zpow_ne_zero _ hπ0) hl, ord_zpow, hπ]
      omega
  have h := sub_mem (hreg _ hmem _ hcoord) (smul_mem_regularForms ht (hv _ hcoord))
  have hn : (n : K) ≠ 0 := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    exact Int.cast_ne_zero.2 (by omega)
  have hne := mul_ne_zero hi0 hn
  rw [hN, add_sub_cancel_right, Derivation.leibniz_zpow, ← Int.cast_smul_eq_zsmul K, smul_smul,
    smul_smul, smul_D_mem_regularForms_iff x hπ, b.coord_apply,
    mem_ring_iff x (mul_ne_zero hne (zpow_ne_zero _ hπ0)), ord_mul x hne (zpow_ne_zero _ hπ0),
    ord_mul x hi0 hn, ord_zpow, hπ, ← map_intCast (algebraMap k K), ord_algebraMap] at h
  omega

/-- **A flat bundle without horizontal sections has a form that is not exact**, if the genus is at
least two. -/
theorem IsLatticeFamily.exists_form_forall_ne [Nontrivial V] (hL : IsLatticeFamily L)
    (hg : 2 ≤ genus k K) (hN : ∀ (f : K) v φ, N (f • v) φ = φ v • D k K f + f • N v φ)
    (hreg : ∀ x, ∀ v ∈ L x, ∀ φ : Dual K V, (∀ w ∈ L x, φ w ∈ x.ring) → N v φ ∈ regularForms x)
    (h0 : ∀ v, N v = 0 → v = 0) :
    ∃ A : Dual K V →ₗ[K] Ω[K⁄k],
      (∀ x, ∀ φ : Dual K V, (∀ w ∈ L x, φ w ∈ x.ring) → A φ ∈ regularForms x) ∧ ∀ v, N v ≠ A := by
  by_contra! hcon
  let W : Submodule k (Dual K V →ₗ[K] Ω[K⁄k]) :=
    { carrier := {A | ∀ x, ∀ φ : Dual K V, (∀ w ∈ L x, φ w ∈ x.ring) → A φ ∈ regularForms x}
      add_mem' h h' x φ hφ := add_mem (h x φ hφ) (h' x φ hφ)
      zero_mem' x _ _ := zero_mem _
      smul_mem' c _ h x φ hφ := (regularForms x).smul_mem c (h x φ hφ) }
  have := hL.isFiniteFamily.1
  -- multiplication by a regular form is onto
  have hsurj {η : Ω[K⁄k]} (hη0 : η ≠ 0) (hη : ∀ x, η ∈ regularForms x) {A} (hA : A ∈ W) :
      ∃ v ∈ H0 L, ∀ φ, A φ = φ v • η := by
    let e : H0 L →ₗ[k] W := (N ∘ₗ (H0 L).subtype).codRestrict W fun v x φ hφ ↦
      hreg x _ (mem_H0.1 v.2 x) φ hφ
    let m : H0 L →ₗ[k] W :=
      { toFun v := ⟨(Dual.eval K V v).smulRight η, fun x φ hφ ↦
          smul_mem_regularForms (hφ _ (mem_H0.1 v.2 x)) (hη x)⟩
        map_add' v w := Subtype.ext (LinearMap.ext fun φ ↦ by simp [add_smul])
        map_smul' c v := Subtype.ext (LinearMap.ext fun φ ↦ by simp) }
    have he : Function.Bijective e := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext (h0 _ ?_), fun A ↦ ?_⟩
      · exact congrArg Subtype.val hv
      · obtain ⟨v, hv⟩ := hcon A A.2
        exact ⟨⟨v, mem_H0.2 fun x ↦ hL.mem_of_regular hN (hreg x) fun φ hφ ↦ hv ▸ A.2 x φ hφ⟩,
          Subtype.ext hv⟩
    have := Module.Finite.equiv (LinearEquiv.ofBijective e he)
    have hm : Function.Injective m := (injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext <|
      (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ ↦
        (smul_eq_zero.1 (LinearMap.congr_fun (congrArg Subtype.val hv) φ)).resolve_right hη0
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (LinearEquiv.ofBijective e he).finrank_eq).1 hm ⟨A, hA⟩
    exact ⟨v, v.2, fun φ ↦ (LinearMap.congr_fun (congrArg Subtype.val hv) φ).symm⟩
  -- two independent regular forms
  obtain ⟨η₁, η₂, hη₁, hη₂, hη⟩ : ∃ η₁ η₂ : Ω[K⁄k], (∀ x, η₁ ∈ regularForms x) ∧
      (∀ x, η₂ ∈ regularForms x) ∧ LinearIndependent k ![η₁, η₂] := by
    have hd : 1 < finrank k (dualForms (regular : Place k K → Submodule k K)) := by
      rw [finrank_dualForms isLatticeFamily_regular]
      exact hg
    have := Module.nontrivial_of_finrank_pos (zero_lt_one.trans hd)
    obtain ⟨ψ₁, hψ₁⟩ := exists_ne (0 : dualForms (regular : Place k K → Submodule k K))
    obtain ⟨ψ₂, hψ⟩ := exists_linearIndependent_pair_of_one_lt_finrank hd hψ₁
    refine ⟨ψ₁.1 1, ψ₂.1 1, fun x ↦ ψ₁.2 x 1 (mem_regular.2 (one_mem _)),
      fun x ↦ ψ₂.2 x 1 (mem_regular.2 (one_mem _)), LinearIndependent.pair_iff.2 fun s t h ↦ ?_⟩
    exact LinearIndependent.pair_iff.1 hψ s t (Subtype.ext (LinearMap.ext_ring h))
  have hη₁0 : η₁ ≠ 0 := hη.ne_zero 0
  -- a form with values in the bundle
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ H0 (CurveField.twist L (formDivisor η₁)), v ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦ ?_
    have h1 := chi_twist_eq hL (formDivisor η₁)
    rw [degree_formDivisor hη₁0, hL.chi_eq_of_connection hN hreg, chi, h, finrank_bot,
      Nat.cast_zero] at h1
    obtain ⟨b, -⟩ := hL.exists_generic
    have := Module.Finite.of_basis b
    have h2 : (0 : ℤ) < finrank K V * (genus k K - 1) :=
      mul_pos (by exact_mod_cast finrank_pos (R := K) (M := V)) (by omega)
    have h3 := Int.natCast_nonneg (finrank k (H1 (CurveField.twist L (formDivisor η₁))))
    linarith
  have hA : (Dual.eval K V v).smulRight η₁ ∈ W := by
    intro x φ hφ
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    have hord (n : ℤ) : π ^ n ∈ ordGE x n := Or.inr (by rw [ord_zpow, hπ, mul_one])
    have h1 := hφ _ (mem_H0.1 hv x _ (hord _))
    rw [formDivisor_apply, _root_.map_smul, smul_eq_mul, ← mem_regular, ← ordGE_zero] at h1
    have h2 := mul_mem_ordGE (hord (-formOrder x η₁)) h1
    rw [← mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, one_mul, add_zero] at h2
    exact (smul_mem_regularForms_iff x hη₁0 _).2 h2
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual K V, φ v ≠ 0 := by
    by_contra! h
    exact hv0 ((Module.forall_dual_apply_eq_zero_iff K _).1 h)
  set ω := φ v • η₁
  have hω : ω ≠ 0 := smul_ne_zero hφ hη₁0
  -- a place at which it does not vanish
  have := infinite_place (k := k) (K := K)
  obtain ⟨x, hx⟩ := ((hL.finite_setOf_not_mem_regularForms (φ.smulRight ω)).union
    (finite_setOf_formOrder_ne_zero ω)).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_exists,
    not_and] at hx
  have hreg' (f : K) : f • ω ∈ regularForms x ↔ f ∈ x.ring := by
    rw [smul_mem_regularForms_iff x hω, hx.2, neg_zero, ordGE_zero, mem_regular]
  -- a regular form that vanishes there
  obtain ⟨f₁, hf₁⟩ := exists_smul_eq_of_ne_zero hω η₁
  obtain ⟨f₂, hf₂⟩ := exists_smul_eq_of_ne_zero hω η₂
  obtain ⟨a₁, ha₁⟩ := exists_sub_algebraMap_ord_pos x ((hreg' f₁).1 (hf₁ ▸ hη₁ x))
  obtain ⟨a₂, ha₂⟩ := exists_sub_algebraMap_ord_pos x ((hreg' f₂).1 (hf₂ ▸ hη₂ x))
  have hmem {f : K} {a : k} (h : f = algebraMap k K a ∨ 0 < ord x (f - algebraMap k K a)) :
      f - algebraMap k K a ∈ ordGE x 1 := h.imp sub_eq_zero.2 id
  obtain ⟨c₁, c₂, hc, hca⟩ : ∃ c₁ c₂ : k, ¬(c₁ = 0 ∧ c₂ = 0) ∧ c₁ * a₁ + c₂ * a₂ = 0 := by
    by_cases h : a₁ = 0
    · exact ⟨1, 0, by simp, by simp [h]⟩
    · exact ⟨a₂, -a₁, by simp [h], by ring⟩
  obtain ⟨w, hw, hwA⟩ := hsurj (η := c₁ • η₁ + c₂ • η₂)
    (fun h ↦ hc (LinearIndependent.pair_iff.1 hη _ _ h))
    (fun y ↦ add_mem ((regularForms y).smul_mem _ (hη₁ y)) ((regularForms y).smul_mem _ (hη₂ y))) hA
  have hf : c₁ • f₁ + c₂ • f₂ ∈ ordGE x 1 := by
    have h := add_mem ((ordGE x 1).smul_mem c₁ (hmem ha₁)) ((ordGE x 1).smul_mem c₂ (hmem ha₂))
    have h1 := congrArg (algebraMap k K) hca
    simp only [map_add, map_mul, map_zero] at h1
    rwa [smul_sub, smul_sub, sub_add_sub_comm, Algebra.smul_def c₁ (algebraMap k K a₁),
      Algebra.smul_def c₂ (algebraMap k K a₂), h1, sub_zero] at h
  have h1 : ω = (φ w * (c₁ • f₁ + c₂ • f₂)) • ω := by
    conv_lhs => rw [show ω = _ from hwA φ, ← hf₁, ← hf₂]
    rw [mul_smul, add_smul, smul_assoc, smul_assoc]
  have h2 : φ w * (c₁ • f₁ + c₂ • f₂) = 1 :=
    smul_left_injective K hω (h1.symm.trans (one_smul _ _).symm)
  have h3 : φ w ∈ ordGE x 0 := by
    rw [ordGE_zero, mem_regular]
    exact (hreg' _).1 (hx.1 w (mem_H0.1 hw x))
  have h4 := mul_mem_ordGE h3 hf
  rw [h2, mem_ordGE, ord_one] at h4
  simp at h4

omit [IsScalarTower k K V] in
/-- **Few twists of a connection by multiples of a regular form have horizontal sections.** -/
theorem finite_setOf_exists_horizontal [FiniteDimensional K V]
    (hN : ∀ (f : K) v φ, N (f • v) φ = φ v • D k K f + f • N v φ) {η : Ω[K⁄k]} (hη : η ≠ 0)
    (hη' : ∀ x, η ∈ regularForms x) :
    {c : k | ∃ v ≠ 0, ∀ φ : Dual K V, N v φ = c • φ v • η}.Finite := by
  classical
  set S := {c : k | ∃ v ≠ 0, ∀ φ : Dual K V, N v φ = c • φ v • η}
  choose v hv0 hv using fun c : S ↦ c.2
  have hconst (c : k) (f : K) (hf : D k K f = c • f • η) : c = 0 ∨ f = 0 := by
    obtain ⟨F, a, ha⟩ := exists_eq_mul_algebraMap (k := k) (n := 2) (v := ![1, f]) (a := 0)
      (A := fun i j ↦ if i = 1 ∧ j = 1 then -c • η else 0)
      (fun x i j ↦ by
        split
        · exact (regularForms x).smul_mem _ (hη' x)
        · exact zero_mem _)
      (fun i ↦ by fin_cases i <;> simp [hf, smul_comm c f])
    have hf' : f = algebraMap k K (a 1 * (a 0)⁻¹) := by
      have h0 : 1 = F * algebraMap k K (a 0) := ha 0
      have h1 : f = F * algebraMap k K (a 1) := ha 1
      rw [map_mul, map_inv₀, h1, eq_inv_of_mul_eq_one_left h0.symm, mul_comm]
    rw [hf', Derivation.map_algebraMap, eq_comm, smul_eq_zero, smul_eq_zero, or_iff_left hη,
      ← hf'] at hf
    exact hf
  have hind : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro g hg
      by_cases hga : g a = 0
      · rw [Finset.sum_insert ha, hga, zero_smul, zero_add] at hg
        simpa [hga] using ih g hg
      set f : S → K := fun i ↦ g i / g a
      have hfa : f a = 1 := div_self hga
      have hf : ∑ i ∈ insert a s, f i • v i = 0 := by
        have := congrArg ((g a)⁻¹ • ·) hg
        simpa only [Finset.smul_sum, smul_smul, smul_zero, f, div_eq_inv_mul] using this
      choose h hh using fun i ↦
        exists_smul_eq_of_ne_zero hη (D k K (f i) + ((i : k) - a) • f i • η)
      have hh0 : ∑ i ∈ s, h i • v i = 0 := by
        refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ ↦ ?_
        have hterm (i : S) : N (f i • v i) φ - (a : k) • φ (f i • v i) • η =
            (h i * φ (v i)) • η := by
          rw [mul_comm (h i), mul_smul, hh, hN, hv, _root_.map_smul, smul_eq_mul, smul_add,
            sub_smul, smul_sub, smul_comm (φ (v i)) (i : k), smul_comm (φ (v i)) (a : k),
            smul_comm (f i) (i : k), smul_smul, smul_smul, mul_comm (φ (v i)), add_sub_assoc]
        have h1 : N (∑ i ∈ insert a s, f i • v i) φ -
            (a : k) • φ (∑ i ∈ insert a s, f i • v i) • η = 0 := by
          rw [hf]
          simp
        have h2 : h a • η = 0 := by simp [hh, hfa]
        rw [map_sum, LinearMap.sum_apply, map_sum, Finset.sum_smul, Finset.smul_sum,
          ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_insert ha,
          mul_comm, mul_smul, h2, smul_zero, zero_add, ← Finset.sum_smul] at h1
        rw [map_sum]
        simpa only [_root_.map_smul, smul_eq_mul] using (smul_eq_zero.1 h1).resolve_right hη
      have hs (i) (hi : i ∈ s) : f i = 0 := by
        have h1 := hh i
        rw [ih h hh0 i hi, zero_smul, eq_comm, add_eq_zero_iff_eq_neg, ← neg_smul, neg_sub] at h1
        refine (hconst _ _ h1).resolve_left fun h2 ↦ ha ?_
        rwa [← Subtype.ext (sub_eq_zero.1 h2)] at hi
      rw [Finset.sum_insert ha, Finset.sum_eq_zero fun i hi ↦ by rw [hs i hi, zero_smul], hfa,
        one_smul, add_zero] at hf
      exact absurd hf (hv0 a)
  have := hind.finite
  exact Set.toFinite S

end CurveField
