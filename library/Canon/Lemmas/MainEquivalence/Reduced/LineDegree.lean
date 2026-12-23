import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Filtration
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionUnimodular
import Canon.Lemmas.MainEquivalence.Reduced.Evaluation
import Canon.Lemmas.MainEquivalence.Reduced.Poles
import Canon.Lemmas.MainEquivalence.Reduced.TriangularLattice
import Canon.MainEquivalence.CohomologyBound

/-!
# Lines in associated bundles

A comatrix associates a bundle with a torsor on a curve. A rational point of the torsor with regular
translates gives the degrees of line quotients of the bundle. They are compared with the bounds for
the first cohomology of the twists.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.cohomologyLE_iff`: the bound over the ground field.
* `ClassicalLanglands.BunG.TwoChartTorsor.le_of_lineDegreeLE`: the degrees of line quotients.
* `ClassicalLanglands.BunG.TwoChartTorsor.surjective_cech_of_triangular`,
  `ClassicalLanglands.BunG.TwoChartTorsor.lineDegreeLE_of_triangular`: triangular bundles.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra Module PositiveGradedBialgebra TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor
open scoped Matrix

/-- The diagonal entries of a triangular matrix are invertible. -/
theorem Matrix.mul_apply_self_eq_one {R : Type*} [CommRing R] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) R} (h : M * N = 1) {deg : Fin n → ℕ}
    (hM : ∀ p q, M p q ≠ 0 → p = q ∨ deg p < deg q) (p : Fin n) : M p p * N p p = 1 := by
  have := invertibleOfRightInverse M N h
  have hM' : M.BlockTriangular deg := fun p q hpq ↦ by
    by_contra h1
    rcases hM p q h1 with rfl | h2
    · exact lt_irrefl _ hpq
    · exact lt_asymm hpq h2
  have hN := Matrix.blockTriangular_inv_of_blockTriangular hM'
  rw [Matrix.inv_eq_right_inv h] at hN
  have h1 := congrFun (congrFun h p) p
  rwa [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single p] at h1
  · intro q _ hq
    by_contra h2
    rcases hM p q (left_ne_zero_of_mul h2) with rfl | h3
    · exact hq rfl
    · exact right_ne_zero_of_mul h2 (hN h3)
  · simp

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {x : Place k K} {z : K}

/-- The order of an element that goes to regular ones. -/
theorem mem_ordGE_neg_iff {n : ℤ} : z ∈ ordGE x (-n) ↔ ∀ f ∈ ordGE x n, f * z ∈ x.ring := by
  constructor
  · intro hz f hf
    have h := mul_mem_ordGE hf hz
    rwa [add_neg_cancel, ordGE_zero] at h
  · intro h
    rcases eq_or_ne z 0 with rfl | hz
    · exact zero_mem _
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    have h1 : ord x (π ^ n) = n := by rw [ord_zpow, hπ, mul_one]
    have h2 := h (π ^ n) (.inr h1.ge)
    rw [mem_ring_iff x (mul_ne_zero (zpow_ne_zero n hπ0) hz), ord_mul x (zpow_ne_zero n hπ0) hz,
      h1] at h2
    exact .inr (by omega)

/-- The order of a multiple. -/
theorem mul_mem_ordGE_iff {t : K} (ht : t ≠ 0) {n : ℤ} :
    z * t ∈ ordGE x n ↔ z ∈ ordGE x (n - ord x t) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [mem_ordGE, mem_ordGE, ord_mul x hz ht, or_iff_right hz, or_iff_right (mul_ne_zero hz ht),
      sub_le_iff_le_add]

/-- The degree of a twist of the divisor of a family of functions. -/
theorem degree_zsmul_add_ofSupportFinite (m : ℤ) (P : Place k K →₀ ℤ) {f : Place k K → ℤ}
    (hf : f.support.Finite) :
    degree (m • P + .ofSupportFinite f hf) = m * degree P + ∑ᶠ x, f x := by
  rw [Lambda.degree_add, degree_eq_finsum (.ofSupportFinite f hf), degree, degree,
    Finsupp.sum_smul_index fun _ ↦ rfl, Finsupp.mul_sum]
  rfl

end CurveField

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Field F]
  [Algebra k F] [IsCurveField k F] {C : TwoChartCurve k} {T : TwoChartTorsor H C k}
  {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {n : ℕ}
  {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)

include hψ hc

variable (T) in
/-- **The first cohomology of a twist** is the cokernel of the Čech map. -/
theorem nonempty_coker_cechBase_equiv_H1 (m : ℤ) :
    Nonempty ((T.P.rows c ⧸ LinearMap.range (T.cechBase c m)) ≃ₗ[k]
      H1 (twist (T.lattice ψ c) (m • poleDivisor (k := k) (ψ (C.coord k))))) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨hP₀, hP₁, -⟩ := poleDivisor_spec hψ.transcendental
  let P := poleDivisor (k := k) (ψ (C.coord k))
  let M := twist (T.lattice ψ c) (m • P)
  let t := ψ (C.coord k)
  let E₀ : Submodule k (T.Fibre ψ c) := ⨅ x ∈ {x : Place k F | t ∈ x.ring}, M x
  let E₁ : Submodule k (T.Fibre ψ c) := ⨅ x ∈ {x : Place k F | t⁻¹ ∈ x.ring}, M x
  let E : Submodule k (T.Fibre ψ c) := ⨅ x ∈ {x : Place k F | t ∈ x.ring ∧ t⁻¹ ∈ x.ring}, M x
  have hE₀ (e) : e ∈ E₀ ↔ e ∈ Set.range (T.toFibre₀ ψ c) := by
    rw [T.mem_range_toFibre₀_iff_twist hψ hc hP₀ m]
    simp [E₀, M, t, P]
  have hE₁ (e) : e ∈ E₁ ↔ ∃ w, t ^ m • T.toFibre₁ ψ c w = e := by
    rw [T.exists_smul_toFibre₁_eq_iff hψ hc hP₁ m]
    simp [E₁, M, t, P]
  have hE (e) : e ∈ E ↔ e ∈ Set.range (T.toFibre ψ c) := by
    rw [T.mem_range_toFibre_iff_twist hψ hc hP₀ m]
    simp [E, M, t, P]
  obtain ⟨e⟩ := nonempty_quotient_equiv_H1 ((T.isLatticeFamily_lattice hψ hc).twist (m • P))
    hψ.transcendental (E := E) (E₀ := E₀) (E₁ := E₁) (by simp [E, M, t]) (by simp [E₀, M, t])
    (by simp [E₁, M, t])
  let τ : T.P.rows c →ₗ[k] E :=
    { toFun v := ⟨T.toFibre ψ c v, (hE _).2 ⟨v, rfl⟩⟩
      map_add' v w := Subtype.ext (map_add _ v w)
      map_smul' r v := Subtype.ext ((T.toFibre_smul ψ (algebraMap k _ r) v).trans
        ((congrArg (· • T.toFibre ψ c v) (ψ.commutes r)).trans (algebraMap_smul F r _))) }
  let τ' : T.P.rows c ≃ₗ[k] E := LinearEquiv.ofBijective τ
    ⟨fun v w h ↦ T.toFibre_injective hψ hc (congrArg Subtype.val h), fun v ↦ by
      obtain ⟨w, hw⟩ := (hE _).1 v.2
      exact ⟨w, Subtype.ext hw⟩⟩
  refine ⟨Submodule.Quotient.equiv _ _ τ' (Submodule.ext fun v ↦ ?_) ≪≫ₗ e⟩
  rw [Submodule.mem_comap, Submodule.mem_sup]
  have hτ (v) : T.toFibre ψ c (T.cechBase c m v) =
      T.toFibre₀ ψ c v.1 - t ^ m • T.toFibre₁ ψ c v.2 := by
    rw [cechBase_apply, toFibre_cech]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨_, (hE₀ _).2 ⟨v.1, rfl⟩, _, neg_mem ((hE₁ _).2 ⟨v.2, rfl⟩),
      (sub_eq_add_neg _ _).symm.trans (hτ v).symm⟩
  · rintro ⟨_, h₀, _, h₁, h⟩
    obtain ⟨v₀, rfl⟩ := (hE₀ _).1 h₀
    obtain ⟨v₁, rfl⟩ := (hE₁ _).1 h₁
    refine ⟨_, ⟨(v₀, -v₁), rfl⟩, Subtype.ext ((hτ _).trans ?_)⟩
    rw [map_neg, smul_neg, sub_neg_eq_add]
    exact h

/-- The bound for the first cohomology of a bundle over the ground field. -/
theorem cohomologyLE_iff {m : ℤ} {q : ℕ} : T.CohomologyLE c m q ↔
    finrank k (H1 (twist (T.lattice ψ c) (m • poleDivisor (k := k) (ψ (C.coord k))))) ≤ q := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨e⟩ := T.nonempty_coker_cechBase_equiv_H1 hψ hc m
  have := ((T.isLatticeFamily_lattice hψ hc).twist
    (m • poleDivisor (k := k) (ψ (C.coord k)))).isFiniteFamily.2
  have := e.symm.finiteDimensional
  have h (p : PrimeSpectrum k) : Module.rank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[k]
      (T.P.rows c ⧸ LinearMap.range (T.cechBase c m))) ≤ q ↔
      finrank k (T.P.rows c ⧸ LinearMap.range (T.cechBase c m)) ≤ q := by
    rw [← finrank_eq_rank, finrank_baseChange, Nat.cast_le]
  rw [← e.finrank_eq]
  exact ⟨fun h1 ↦ (h ⊥).1 (h1 ⊥), fun h1 p ↦ (h p).2 h1⟩

variable {s : T.RationalPoint ψ} {g : Place k F → Points k H F}
  (hg : ∀ x, (s.act (g x)).IsRegularAt x)

section Quotient

variable {a : Fin n → F} (ha : a ≠ 0) {t : Place k F → F} (ht0 : ∀ x, t x ≠ 0)
  (ht1 : (Function.support fun x ↦ ord x (t x)).Finite)
  (ht : ∀ x (v : Fin n → F), (∀ j, ∑ i, v i * pointHom (g x) (c i j) ∈ x.ring) →
    (∑ i, v i * a i) * t x ∈ x.ring)

include hg ha ht0 ht1 ht

/-- A line that is a quotient of a bundle bounds its first cohomology from below. -/
theorem le_of_cohomologyLE {m : ℤ} {q : ℕ} (h : T.CohomologyLE c m q) :
    (genus k F : ℤ) - 1 - q ≤
      m * degree (poleDivisor (k := k) (ψ (C.coord k))) + ∑ᶠ x, ord x (t x) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  rw [cohomologyLE_iff hψ hc] at h
  obtain ⟨e, he⟩ := s.exists_fibre_equiv hψ hc
  let P := m • poleDivisor (k := k) (ψ (C.coord k))
  let D : Place k F →₀ ℤ := P + .ofSupportFinite _ ht1
  change finrank k (H1 (twist (T.lattice ψ c) P)) ≤ q at h
  let φ : T.Fibre ψ c →ₗ[F] F := (dotProductBilin F F).flip a ∘ₗ e.toLinearMap
  have hφ (x) : φ ∈ Lambda.homLattice (twist (T.lattice ψ c) P) (divisorLattice D) x := by
    refine Lambda.mem_homLattice.2 fun v hv ↦ ?_
    have h1 : φ v * t x ∈ ordGE x (-P x) := mem_ordGE_neg_iff.2 fun f hf ↦ by
      have h2 := ht x (e (f • v)) ((he x (g x) (hg x) _).1 (hv f hf))
      rwa [← mul_assoc, ← smul_eq_mul f, ← map_smul]
    rwa [mul_mem_ordGE_iff (ht0 x), ← neg_add'] at h1
  have hφ' : Function.Surjective φ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    intro y
    refine ⟨e.symm (Pi.single i (y / a i)), ?_⟩
    have h1 : Pi.single i (y / a i) ⬝ᵥ a = y := by
      rw [single_dotProduct, div_mul_cancel₀ y hi]
    exact (congrArg (· ⬝ᵥ a) (e.apply_symm_apply _)).trans h1
  have hL := ((T.isLatticeFamily_lattice hψ hc).twist P).isFiniteFamily.2
  have h1 := LinearMap.finrank_le_finrank_of_surjective (mapH1_surjective hφ hφ')
  have h2 := chi_divisorLattice D
  rw [chi, degree_zsmul_add_ofSupportFinite] at h2
  omega

/-- A line that is a quotient of a bundle has at most the degree of its bound. -/
theorem le_of_lineDegreeLE {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k))))
    {θ : ℤ} (h : T.LineDegreeLE c δ (genus k F) θ) : -∑ᶠ x, ord x (t x) ≤ θ := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have h1 := le_of_cohomologyLE hψ hc hg ha ht0 ht1 ht h
  have h2 := (poleDivisor_spec (k := k) hψ.transcendental).2.2
  rw [← hδ] at h1 h2
  have h3 := Int.emod_nonneg (θ - 1) h2.ne'
  have h4 := Int.mul_ediv_add_emod (θ - 1) δ
  push_cast [Int.toNat_of_nonneg h3] at h1
  linarith [mul_comm ((θ - 1) / δ) (δ : ℤ)]

end Quotient

section Triangular

variable {deg : Fin n → ℕ}
  (htri : ∀ x p q, pointHom (g x) (c p q) ≠ 0 → p = q ∨ deg p < deg q)

include hg htri

/-- A bundle with triangular matrices at the places, as a sum of lines up to unitriangular
matrices. -/
theorem exists_isTriangular (m : ℤ) :
    ∃ (e : T.Fibre ψ c ≃ₗ[F] Fin n → F) (U : Place k F → Matrix (Fin n) (Fin n) F)
      (D : Fin n → Place k F →₀ ℤ), IsTriangular
        (twist (T.lattice ψ c) (m • poleDivisor (k := k) (ψ (C.coord k)))) e
        (fun p ↦ -(deg p : ℤ)) U D ∧
      ∀ p, degree (D p) = m * degree (poleDivisor (k := k) (ψ (C.coord k))) +
        ∑ᶠ x, ord x (pointHom (g x) (c p p)) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨e, he⟩ := s.exists_fibre_equiv hψ hc
  let M (x : Place k F) := CellDatum.pointMatrix c (g x)
  have hMN (x) : M x * CellDatum.pointMatrix c (g x)⁻¹ = 1 := by
    rw [← CellDatum.pointMatrix_mul hc, mul_inv_cancel, CellDatum.pointMatrix_one hc]
  have hd (x p) := Matrix.mul_apply_self_eq_one (hMN x) (htri x) p
  have hd0 (x p) : M x p p ≠ 0 := left_ne_zero_of_mul_eq_one (hd x p)
  -- almost all diagonal entries are units
  have hfin (p) : (Function.support fun x ↦ ord x (pointHom (g x) (c p p))).Finite := by
    have h1 := (T.isLatticeFamily_lattice hψ hc).finite_setOf_ne (Basis.ofEquivFun e)
    refine h1.subset fun x hx h2 ↦ hx ?_
    have h3 (v : Fin n → F) : (∀ j, v j ∈ x.ring) ↔ ∀ j, (v ᵥ* M x) j ∈ x.ring := by
      have h4 := he x (g x) (hg x) (e.symm v)
      rw [e.apply_symm_apply] at h4
      refine Iff.trans ?_ h4
      rw [h2, mem_basisLattice]
      simp
    have h4 : M x p p ∈ x.ring := by
      have h5 := (h3 (Pi.single p 1)).1 (fun j ↦ ?_) p
      · rwa [Matrix.single_one_vecMul] at h5
      · rw [Pi.single_apply]
        split_ifs
        exacts [one_mem _, zero_mem _]
    have h5 : CellDatum.pointMatrix c (g x)⁻¹ p p ∈ x.ring := by
      refine (h3 (CellDatum.pointMatrix c (g x)⁻¹ p)).2 (fun j ↦ ?_) p
      change (CellDatum.pointMatrix c (g x)⁻¹ * M x) p j ∈ _
      rw [mul_eq_one_comm.1 (hMN x), Matrix.one_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    have h6 := ord_mul x (hd0 x p) (right_ne_zero_of_mul_eq_one (hd x p))
    rw [hd x p, ord_one] at h6
    have h7 := (mem_ring_iff x (hd0 x p)).1 h4
    have h8 := (mem_ring_iff x (right_ne_zero_of_mul_eq_one (hd x p))).1 h5
    change ord x (M x p p) = 0
    omega
  let P := m • poleDivisor (k := k) (ψ (C.coord k))
  let D (p : Fin n) := P + .ofSupportFinite _ (hfin p)
  have hD (p) : degree (D p) = m * degree (poleDivisor (k := k) (ψ (C.coord k))) +
      ∑ᶠ x, ord x (pointHom (g x) (c p p)) :=
    degree_zsmul_add_ofSupportFinite m _ (hfin p)
  refine ⟨e, fun x ↦ M x * Matrix.diagonal fun p ↦ (M x p p)⁻¹, D,
    ⟨fun x v ↦ ?_, fun x p q hpq ↦ ?_⟩, hD⟩
  · have h1 : v ∈ twist (T.lattice ψ c) P x ↔ ∀ j, (e v ᵥ* M x) j ∈ ordGE x (-P x) := by
      have h2 (f : F) : f • v ∈ T.lattice ψ c x ↔ ∀ j, f * (e v ᵥ* M x) j ∈ x.ring := by
        rw [he x (g x) (hg x), map_smul, Matrix.smul_vecMul]
        rfl
      exact ⟨fun h j ↦ mem_ordGE_neg_iff.2 fun f hf ↦ (h2 f).1 (h f hf) j,
        fun h f hf ↦ (h2 f).2 fun j ↦ mem_ordGE_neg_iff.1 (h j) f hf⟩
    refine h1.trans (forall_congr' fun j ↦ ?_)
    rw [← Matrix.vecMul_vecMul, Matrix.vecMul_diagonal]
    change _ ↔ _ ∈ ordGE x (-(P x + ord x (M x j j)))
    rw [neg_add', ← mul_mem_ordGE_iff (hd0 x j), inv_mul_cancel_right₀ (hd0 x j)]
  · rw [Matrix.mul_diagonal]
    rcases eq_or_ne p q with rfl | h
    · rw [Matrix.one_apply_eq, mul_inv_cancel₀ (hd0 x p)]
    · rw [Matrix.one_apply_ne h]
      by_contra h1
      have := (htri x p q (left_ne_zero_of_mul h1)).resolve_left h
      omega

variable [CharZero k]

/-- A triangular bundle whose lines have large degrees has no first cohomology. -/
theorem surjective_cech_of_triangular {m : ℤ}
    (h : ∀ p, 2 * (genus k F : ℤ) - 2 < m * degree (poleDivisor (k := k) (ψ (C.coord k))) +
      ∑ᶠ x, ord x (pointHom (g x) (c p p))) : Function.Surjective (T.cech c m) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨e, U, D, hD, hdeg⟩ := exists_isTriangular hψ hc hg htri m
  obtain ⟨hP₀, hP₁, -⟩ := poleDivisor_spec (k := k) hψ.transcendental
  exact (T.surjective_cech_iff hψ hc hP₀ hP₁ m).2 (hD.subsingleton_H1
    ((T.isLatticeFamily_lattice hψ hc).twist _) fun p ↦ hdeg p ▸ h p)

/-- A triangular bundle whose lines but the last quotient have large degrees has the bound that
belongs to the degree of this quotient. -/
theorem lineDegreeLE_of_triangular {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k)))) {e : Fin n}
    (he : ∀ p ≠ e, deg e < deg p) {θ : ℤ} (h : -∑ᶠ x, ord x (pointHom (g x) (c e e)) ≤ θ)
    (h' : ∀ p ≠ e, 2 * (genus k F : ℤ) - 2 < (θ - 1) / δ * δ +
      ∑ᶠ x, ord x (pointHom (g x) (c p p))) : T.LineDegreeLE c δ (genus k F) θ := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨e', U, D, hD, hdeg⟩ := exists_isTriangular hψ hc hg htri ((θ - 1) / δ)
  have h1 := (poleDivisor_spec (k := k) hψ.transcendental).2.2
  rw [← hδ] at h1
  have h2 := Int.emod_nonneg (θ - 1) h1.ne'
  have h3 := Int.mul_ediv_add_emod (θ - 1) δ
  refine (cohomologyLE_iff hψ hc).2 ((hD.finrank_H1_le
    ((T.isLatticeFamily_lattice hψ hc).twist _) (q := e) (fun p hp ↦ ?_) fun p hp ↦ ?_).trans
      (finrank_H1_divisorLattice_le ?_))
  · have := he p hp
    omega
  · rw [hdeg, ← hδ]
    exact h' p hp
  · rw [hdeg, ← hδ, Int.toNat_of_nonneg h2]
    linarith [mul_comm ((θ - 1) / δ) (δ : ℤ)]

end Triangular

end ClassicalLanglands.BunG.TwoChartTorsor

end
