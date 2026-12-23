import Canon.Lemmas.MainEquivalence.DeepBundles.HighestWeightBlocks
import Canon.Lemmas.MainEquivalence.Parabolic.AdjointWeights
import Canon.Lemmas.MainEquivalence.Parabolic.LeviNormal
import Canon.Lemmas.MainEquivalence.Parabolic.LeviReduction
import Canon.Lemmas.MainEquivalence.Reduced.BoundedDegrees
import Canon.Lemmas.MainEquivalence.Reduced.SubgroupDegrees
import Canon.MainEquivalence.DegreePart
import Canon.MainEquivalence.LeviType

/-!
# The Levi reduction of a deep bundle

Let a bundle under a reductive group on a curve have bounds for the degrees of its highest weights
that are deep in the dominant cone, and let it reach the bounds on a set `J` of simple roots. Then
the simple roots in `J` have large degrees in a reduced Borel form. So the bundle comes from the
Levi subgroup of the other simple roots.

## Main results

* `HopfAlgebra.CellDatum.exists_forall_lt_root`: degrees of roots.
* `HopfAlgebra.CellDatum.HasDegrees.hasLeviType`: the type of a bundle under a Levi subgroup.
* `HopfAlgebra.CellDatum.HasDegrees.surjective_cech_normal`: the cohomology of the normal bundle.
* `HopfAlgebra.CellDatum.exists_forall_degree_mem`: a reduced Borel form.
* `HopfAlgebra.CellDatum.exists_levi`: the Levi reduction.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCurve)

/-- The coefficients of a representation in a basis. -/
theorem FDComod.eq_coeff {k H : Type*} [Field k] [Ring H] [Bialgebra k H] (M : FDComod k H) {n : ℕ}
    (B : Module.Basis (Fin n) k M) {c : Fin n → Fin n → H}
    (h : ∀ j, M.coact (B j) = ∑ i, B i ⊗ₜ c i j) : c = FDComod.coeff M B := by
  funext p q
  have h' := congrArg (FDComod.coordTensor B H p) ((h q).symm.trans (FDComod.coact_basis M B q))
  simpa only [map_sum, FDComod.coordTensor_basis_tmul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] using h'

/-- A coweight that is not positive on the simple roots is not positive on the positive roots. -/
theorem RootPairing.Base.IsPos.apply_root_nonpos {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] {P : RootPairing ι ℤ X Y} {b : P.Base} {i : ι} (hi : b.IsPos i) {l : X →+ ℤ}
    (hl : ∀ j ∈ b.support, l (P.root j) ≤ 0) : l (P.root i) ≤ 0 :=
  hi.induction_on_add (p := fun i ↦ l (P.root i) ≤ 0) hl fun i j k hk hi hj ↦ by
    rw [hk, map_add]
    exact add_nonpos hi (hl j hj)

namespace HopfAlgebra.CellDatum

section Numbers

variable {k H X : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) [Finite ι]

omit [Finite ι] in
/-- A coweight that is negative on some simple roots and zero on the others. -/
theorem apply_root_nonpos {J : Set b.support} {l : X →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0)
    (hJ' : ∀ j ∉ J, l (D.P.root j) = 0) (j : ι) (hj : j ∈ b.support) : l (D.P.root j) ≤ 0 := by
  by_cases h : (⟨j, hj⟩ : b.support) ∈ J
  · exact (hJ _ h).le
  · exact (hJ' _ h).le

/-- **Degrees of roots.** If the values of a coweight on the simple roots are bounded below and
those on the highest weights are at most a vector that is deep in the dominant cone, with equality
on `J`, then the values on the positive roots that contain a simple root in `J` are large. -/
theorem exists_forall_lt_root {c : ℤ} (hc : 0 ≤ c) (A : ℤ) :
    ∃ N : ℚ, ∀ {J : Set b.support} {l : X →+ ℤ}, (∀ j ∈ J, l (D.P.root j) < 0) →
      (∀ j ∉ J, l (D.P.root j) = 0) →
      ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ μ : X →+ ℤ, (∀ i ∈ b.support, -c ≤ μ (D.P.root i)) → (∀ i, μ ((V i).weight 0) ≤ θ i) →
        (∀ j ∈ J, μ ((V j).weight 0) = θ j) → ∀ i, l (D.P.root i) < 0 → A < μ (D.P.root i) := by
  classical
  have := Fintype.ofFinite ι
  choose f _ hf using b.exists_root_eq_sum_nat_or_neg
  let B : ℤ := ∑ i, ∑ j ∈ b.support, f i j
  have hB (i) : ∑ j ∈ b.support, (f i j : ℤ) ≤ B :=
    Finset.single_le_sum (f := fun i ↦ ∑ j ∈ b.support, (f i j : ℤ)) (fun _ _ ↦ by positivity)
      (Finset.mem_univ i)
  refine ⟨(A + 1 + c * B : ℤ), fun {J l} hJ hJ' θ hθ μ hμ hμ' hμJ i hi ↦ ?_⟩
  have hneg : ∑ j ∈ b.support, f i j * l (D.P.root j) ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (apply_root_nonpos hJ hJ' j hj)
  rcases hf i with h | h
  · obtain ⟨j, hj, h1⟩ : ∃ j : b.support, j ∈ J ∧ 0 < f i j := by
      by_contra! hn
      refine hi.ne ?_
      rw [h, map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      by_cases h1 : (⟨j, hj⟩ : b.support) ∈ J
      · rw [Nat.le_zero.1 (hn _ h1), zero_smul, map_zero]
      · rw [map_nsmul, hJ' _ h1, smul_zero]
    -- the degree of this simple root is large
    have h2 : A + 1 + c * B ≤ μ (D.P.root j) := by
      have h3 := (hθ j).trans (Finset.sum_le_sum fun i _ ↦ (?_ :
        weightMatrix V j i * θ i ≤ weightMatrix V j i * μ ((V i).weight 0)))
      · rw [← eq_sum_weightMatrix] at h3
        exact_mod_cast h3
      · rcases eq_or_ne j i with rfl | hji
        · rw [hμJ _ hj]
        · exact mul_le_mul_of_nonpos_left (by exact_mod_cast hμ' i) (weightMatrix_nonpos V hji)
    have h3 : f i j * (μ (D.P.root j) + c) ≤ ∑ j ∈ b.support, f i j * (μ (D.P.root j) + c) :=
      Finset.single_le_sum (f := fun j ↦ f i j * (μ (D.P.root j) + c)) (fun j hj ↦
        mul_nonneg (Nat.cast_nonneg _) (by linarith [hμ j hj])) j.2
    have h4 : (1 : ℤ) ≤ f i j := by exact_mod_cast h1
    have h5 : μ (D.P.root i) = ∑ j ∈ b.support, f i j * μ (D.P.root j) := by
      rw [h, map_sum]
      simp
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← h5] at h3
    nlinarith [hB i, hμ j j.2]
  · rw [h, map_neg, map_sum] at hi
    simp only [map_nsmul, nsmul_eq_mul] at hi
    linarith

end Numbers

variable {k H F X : Type u} {ι Y : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [AddCommGroup X] [AddCommGroup Y] [Field F] [Algebra k F] [IsCurveField k F]
  [Finite ι] {D : CellDatum k H ι X Y} [D.P.IsReduced] {b : D.P.Base} {C : TwoChartCurve k}
  {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k)))) {J : Set b.support} {l : X →+ ℤ}
  (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)
  {W : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C k} {μ : X →+ ℤ}
  (h : D.HasDegrees b (Bialgebra.Quotient.mkBialgHom (R := k) _) ψ W μ)

include hψ h

include hδ hJ hJ' in
/-- **The type of a bundle under a Levi subgroup** in terms of its degrees. -/
theorem HasDegrees.hasLeviType {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i))
    {θ : b.support → ℤ} (hμ : ∀ j ∈ J, μ ((V j).weight 0) = θ j)
    (hμ' : ∀ j ∈ J, ∀ p ≠ 0, 2 * (genus k F : ℤ) + δ < θ j - μ ((V j).weight p)) :
    HasLeviType V J δ (genus k F) θ W := by
  have h0 (j) (hj : j ∈ J) (p) :=
    (V j).mk_fixed_eq_zero (apply_root_nonpos hJ hJ') j.2 (hJ j hj) p
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · refine h.lineDegreeLE (V j).isComatrix (V j).torus_c hψ (e := 0) ?_ hδ (hμ j hj).le
    refine (V j).isComatrix.map_of_injective _ (e := fun _ : Fin 1 ↦ 0)
      (fun _ _ _ ↦ Subsingleton.elim _ _) fun _ q hq ↦ ?_
    obtain ⟨q, rfl⟩ := Fin.exists_succ_eq_of_ne_zero fun h ↦ hq ⟨0, h.symm⟩
    exact (h0 j hj q).1
  · refine h.lineDegreeLE (V j).isComatrix.transpose_antipode (χ := fun p ↦ -(V j).weight p)
      (fun p q ↦ ?_) hψ (e := 0) ?_ hδ (by rw [map_neg, hμ j hj])
    · rw [map_antipode, (V j).torus_c]
      rcases eq_or_ne p q with rfl | hpq
      · simp [AddMonoidAlgebra.antipode_single]
      · simp [hpq, hpq.symm]
    · refine (V j).isComatrix.transpose_antipode.map_of_injective _ (e := fun _ : Fin 1 ↦ 0)
        (fun _ _ _ ↦ Subsingleton.elim _ _) fun _ q hq ↦ ?_
      obtain ⟨q, rfl⟩ := Fin.exists_succ_eq_of_ne_zero fun h ↦ hq ⟨0, h.symm⟩
      exact (map_antipode _ _).trans ((congrArg _ (h0 j hj q).2).trans (map_zero _))
  · refine h.cohomologyLE (V j).isComatrix (V j).torus_c (Fin.succ_injective _) hψ ?_ fun p ↦ ?_
    · refine (V j).isComatrix.map_of_injective _ (Fin.succ_injective _) fun p q hq ↦ ?_
      obtain rfl : q = 0 := by_contra fun h ↦ hq (Fin.exists_succ_eq_of_ne_zero h)
      exact (h0 j hj p).2
    · rw [← hδ]
      have := isDedekindDomain_self_tensor k C.A₀
      have := isDedekindDomain_self_tensor k C.A₁
      have h1 := hμ' j hj p.succ (Fin.succ_ne_zero p)
      have h2 := (poleDivisor_spec (k := k) hψ.transcendental).2.2
      rw [← hδ] at h2
      have h3 := Int.emod_lt_of_pos (θ j - 2) h2
      have h4 := Int.mul_ediv_add_emod (θ j - 2) δ
      linarith [mul_comm ((θ j - 2) / δ) (δ : ℤ)]

/-- **The normal bundle of an attractor** has no first cohomology on a bundle under the fixed points
whose roots have large degrees, and the one of the opposite attractor has no sections. -/
theorem HasDegrees.surjective_cech_normal [Algebra.FiniteType k H] [Module.Free ℤ X]
    (hμ : ∀ i, l (D.P.root i) < 0 → 2 * (genus k F : ℤ) - 2 < μ (D.P.root i) ∧ 0 < μ (D.P.root i))
    {d m : ℕ} {v : Module.Basis (Fin d) k (PointDerivation k H)} {y : Fin d → X}
    (hv : ∀ j, IsHomogeneous (innerAction D.torus) (v j) (y j)) {c : Fin d → Fin d → H}
    (hc : ∀ j, adjointCoact k H (v j) = ∑ i, v i ⊗ₜ c i j) {r : Fin m → Fin d}
    (hr : Function.Injective r) :
    ((∀ i, i ∈ Set.range r ↔ l (y i) < 0) → Function.Surjective (W.cech
      (fun i j ↦ inclusionHom (k := k) (attractorIdeal_le_fixedIdeal _ l)
        (normalComatrix _ l c r i j)) 0)) ∧
    ((∀ i, i ∈ Set.range r ↔ 0 < l (y i)) → W.sections
      (fun i j ↦ inclusionHom (k := k) (attractorIdeal_le_fixedIdeal _ l)
        (normalComatrix _ l c r i j)) 0 = ⊥) := by
  have hcm : FDComod.IsComatrix (k := k) c :=
    FDComod.eq_coeff (adjointComodule k H) v hc ▸ FDComod.isComatrix_coeff _ _
  have hχ (p q) : D.torus (antipode k (c q p)) =
      if p = q then AddMonoidAlgebra.single (-y p) 1 else 0 := by
    rw [map_antipode, apply_coeff hv hc]
    rcases eq_or_ne p q with rfl | hpq
    · simp [AddMonoidAlgebra.antipode_single]
    · simp [hpq, hpq.symm]
  have hroot (j) (hj : l (y j) ≠ 0) : ∃ i, D.P.root i = y j :=
    (D.eq_zero_or_exists_root_eq (v.ne_zero j) (hv j)).resolve_left fun h ↦ hj (by rw [h, map_zero])
  have hc' (h' : ∀ p, ∀ q ∉ Set.range r, l (y q) ≠ l (y (r p))) :=
    hcm.transpose_antipode.map_of_injective (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction D.torus) l)) hr fun p q hq ↦ Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.subset_span ⟨_, (by rw [map_sub, sub_ne_zero]; exact h' p q hq),
          antipode_mem_grading _ (mem_grading_sub hv hc q (r p))⟩)
  constructor
  · intro hr'
    refine h.surjective_cech hcm.transpose_antipode hχ hr hψ (hc' fun p q hq h1 ↦ hq ?_) fun p ↦ ?_
    · rw [hr', h1]
      exact (hr' _).1 ⟨p, rfl⟩
    · have h1 := (hr' _).1 ⟨p, rfl⟩
      obtain ⟨i, hi⟩ := hroot (r p) h1.ne
      have h2 := (hμ i (hi ▸ h1)).1
      rw [hi] at h2
      rw [map_neg, zero_mul]
      omega
  · intro hr'
    refine h.sections_eq_bot hcm.transpose_antipode hχ hr hψ (hc' fun p q hq h1 ↦ hq ?_) fun p ↦ ?_
    · rw [hr', h1]
      exact (hr' _).1 ⟨p, rfl⟩
    · have h1 := (hr' _).1 ⟨p, rfl⟩
      obtain ⟨i, hi⟩ := hroot (r p) h1.ne'
      have h2 : D.P.root (D.P.reflectionPerm i i) = -y (r p) := by
        rw [D.P.root_reflectionPerm, D.P.reflection_apply_self, hi]
      have h3 := (hμ _ (by rw [h2, map_neg]; omega)).2
      rwa [h2, ← zero_mul (degree (poleDivisor (k := k) (ψ (C.coord k))))] at h3

omit hψ h in
/-- **A reduced Borel form of a deep bundle** reaches the bounds that the bundle reaches. -/
theorem exists_forall_degree_mem [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [Module.Finite ℤ X] {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i))
    (hψ : TwoChartCurve.IsFunctionField ψ)
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k)))) (hH : IsReductive k H) {r : ℕ}
    {κ : Fin r → H} {χ : Fin r → X}
    (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
    (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1) :
    ∃ N : ℚ, ∀ (J : Set b.support) (θ : b.support → ℤ) (d : Fin r → ℤ),
      (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ T : TwoChartTorsor H C k, D.HasDegreesLE V κ δ (genus k F) θ d T →
        (∀ j ∈ J, ¬ T.LineDegreeLE (V j).c δ (genus k F) (θ j - 1)) →
        ∃ (s : T.RationalPoint ψ) (β : D.BorelForm F b),
          (∀ x, (s.act (β.point x)).IsRegularAt x) ∧
          β.degree ∈ D.degreeSet V χ (genus k F) J θ d := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨N, hN⟩ := exists_forall_lineDegreeLE_iff hψ hδ V
  refine ⟨N, fun J θ d hθ T hT hTJ ↦ ?_⟩
  obtain ⟨s⟩ := T.nonempty_rationalPoint hH hψ.injective
  obtain ⟨β₀, hβ₀⟩ := s.exists_borelForm (D := D) b
  obtain ⟨β, hβ, hred⟩ := β₀.exists_joined_forall_le_degree fun i hi ↦ ⟨_, ⟨V ⟨i, hi⟩⟩⟩
  obtain ⟨s, hs⟩ := RationalPoint.exists_forall_isRegularAt_of_joined hβ₀ hβ.symm
  obtain ⟨hT₁, hT₂⟩ := (hasDegreesLE_iff V hψ hs hδ hκ hκχ).1 hT
  have h := hN θ hθ T s β hs hred
  have h₁ := h.1.1 hT₁
  refine ⟨s, β, hs, hred, h₁, fun j hj ↦ ?_, hT₂⟩
  have := mt (h.2 h₁ j).2 (hTJ j hj)
  have := h₁ j
  omega

omit hψ h in
/-- **The Levi reduction of a deep bundle.** -/
theorem exists_levi [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ X]
    [Module.Free ℤ X] {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i))
    (hψ : TwoChartCurve.IsFunctionField ψ)
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k)))) (hH : IsReductive k H)
    (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0) {r : ℕ} {κ : Fin r → H}
    {χ : Fin r → X} (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
    (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1) :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ T : TwoChartTorsor H C k, D.HasDegreesLE V κ δ (genus k F) θ d T →
        (∀ j ∈ J, ¬ T.LineDegreeLE (V j).c δ (genus k F) (θ j - 1)) →
        ∃ (W : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C k)
          (_ : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k)
            (fixedIdeal (innerAction D.torus) l)) T W),
          (∃ μ ∈ D.degreeSet V χ (genus k F) J θ d,
            D.HasDegrees b (Bialgebra.Quotient.mkBialgHom (R := k) _) ψ W μ) ∧
          HasLeviType V J δ (genus k F) θ W ∧
          ∀ {d m : ℕ} {v : Module.Basis (Fin d) k (PointDerivation k H)} {y : Fin d → X}
            (_ : ∀ j, IsHomogeneous (innerAction D.torus) (v j) (y j)) {c : Fin d → Fin d → H}
            (_ : ∀ j, adjointCoact k H (v j) = ∑ i, v i ⊗ₜ c i j) (r : Fin m → Fin d),
            Function.Injective r →
            ((∀ i, i ∈ Set.range r ↔ l (y i) < 0) → Function.Surjective (W.cech
              (fun i j ↦ inclusionHom (k := k) (attractorIdeal_le_fixedIdeal _ l)
                (normalComatrix _ l c r i j)) 0)) ∧
            ((∀ i, i ∈ Set.range r ↔ 0 < l (y i)) → W.sections
              (fun i j ↦ inclusionHom (k := k) (attractorIdeal_le_fixedIdeal _ l)
                (normalComatrix _ l c r i j)) 0 = ⊥) := by
  have hg : (0 : ℤ) ≤ 2 * genus k F := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_forall_degree_mem V hψ hδ hH hκ hκχ
  obtain ⟨N₂, hN₂⟩ := exists_forall_lt_sub_weight V hg (2 * genus k F + δ)
  obtain ⟨N₃, hN₃⟩ := exists_forall_lt_root V hg (2 * genus k F)
  refine ⟨max N₁ (max N₂ N₃), fun θ d hθ T hT hTJ ↦ ?_⟩
  have hθ₂ := hN₂ θ fun i ↦ (le_max_left _ _).trans ((le_max_right _ _).trans (hθ i))
  obtain ⟨s, β, hs, hred, h₁, h₂, hT₂⟩ :=
    hN₁ J θ d (fun i ↦ (le_max_left _ _).trans (hθ i)) T hT hTJ
  have h₃ := hN₃ hJ hJ' θ (fun i ↦ (le_max_right _ _).trans ((le_max_right _ _).trans (hθ i)))
    β.degree hred h₁ h₂
  obtain ⟨W, ⟨e⟩, hW⟩ := RationalPoint.exists_levi hψ hs
    (fun i hi ↦ hi.apply_root_nonpos (apply_root_nonpos hJ hJ')) fun i hi ↦ by
      have := h₃ i hi
      omega
  exact ⟨W, e, ⟨_, ⟨hred, h₁, h₂, hT₂⟩, hW⟩, hW.hasLeviType hψ hδ hJ hJ' V h₂ fun j _ ↦
    hθ₂ β.degree hred h₁ j, fun hv _ hc r hr ↦ hW.surjective_cech_normal hψ (fun i hi ↦ by
      have := h₃ i hi
      omega) hv hc hr⟩

end HopfAlgebra.CellDatum

end
