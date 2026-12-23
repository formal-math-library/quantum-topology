import Canon.Models.QuantumSl2H.Header
import Canon.Models.QuantumSl2H.PBW
import Mathlib.LinearAlgebra.TensorAlgebra.Basis

noncomputable section

open TensorProduct PowerSeries UniversalEnvelopingAlgebra

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

/-- The PBW basis `fⁱ hʲ eᵏ` of `U(sl₂)` over `ℚ` (`PBW`). -/
theorem exists_pbwBasis : ∃ b : Module.Basis (ℕ × ℕ × ℕ) ℚ U, ∀ i j k : ℕ,
    b (i, j, k) = ι ℚ fL ^ i * ι ℚ hL ^ j * ι ℚ eL ^ k :=
  ⟨pbwBasis, fun i j k => pbwBasis_apply (i, j, k)⟩

namespace Topo

/-- `c • a = c a` with `c` mapped into `U⟦h⟧`. -/
theorem smul_eq (c : ℚ⟦X⟧) (a : UU) : c • a = PowerSeries.map (algebraMap ℚ U) c * a := rfl

/-- `h • a = h a`. -/
theorem X_smul (a : UU) : (X : ℚ⟦X⟧) • a = X * a := by
  rw [smul_eq, map_X]

/-- `hⁿ M = {hⁿ y}` for any `ℚ⟦h⟧`-module `M`. -/
theorem mem_pow_smul_top {M : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] (n : ℕ) (x : M) :
    x ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ M) ↔ ∃ y, x = (X ^ n : ℚ⟦X⟧) • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp [eq_comm]

end Topo

/-- `hⁿ 𝕌` is the set of series with vanishing coefficients below `n`. -/
theorem mem_pow_smul_top_iff (n : ℕ) (a : UU) :
    a ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ UU) ↔ ∀ m < n, coeff m a = 0 := by
  rw [Topo.mem_pow_smul_top, ← X_pow_dvd_iff]
  constructor
  · rintro ⟨y, rfl⟩
    rw [Topo.smul_eq, map_pow, map_X]
    exact dvd_mul_right _ _
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [Topo.smul_eq, map_pow, map_X]⟩

/-- `U(sl₂)⟦h⟧` is h-adically complete for the coefficientwise `ℚ⟦h⟧`-action. -/
theorem isAdicComplete : IsAdicComplete 𝔥 UU where
  haus' x hx := by
    ext m
    simpa using (mem_pow_smul_top_iff (m + 1) x).mp (SModEq.zero.mp (hx (m + 1))) m
      (Nat.lt_succ_self m)
  prec' f hf := by
    refine ⟨PowerSeries.mk fun m => coeff m (f (m + 1)), fun n => ?_⟩
    rw [SModEq.sub_mem, mem_pow_smul_top_iff]
    intro m hm
    have h := (mem_pow_smul_top_iff (m + 1) _).mp
      (SModEq.sub_mem.mp (hf (Nat.succ_le_of_lt hm))) m (Nat.lt_succ_self m)
    rw [map_sub, sub_eq_zero] at h
    rw [map_sub, coeff_mk, ← h, sub_self]

/-- `isAdicComplete` as an instance; it also gives `IsHausdorff 𝔥 UU`. -/
scoped instance instIsAdicComplete : IsAdicComplete 𝔥 UU := isAdicComplete

example : IsHausdorff 𝔥 UU := inferInstance

/-- `U[[h]] ≅ U⟦h⟧` coefficientwise, as `ℚ⟦h⟧`-modules. -/
def seriesEquiv : PowerSeriesModule ℚ U ≃ₗ[ℚ⟦X⟧] UU where
  toFun x := PowerSeries.mk fun n => ((HahnModule.of ℚ).symm x).coeff n
  invFun a := HahnModule.of ℚ (HahnSeries.toPowerSeries.symm a)
  left_inv x := by
    have : (PowerSeries.mk fun n => ((HahnModule.of ℚ).symm x).coeff n) =
        HahnSeries.toPowerSeries ((HahnModule.of ℚ).symm x) := by
      ext n
      rw [coeff_mk, HahnSeries.coeff_toPowerSeries]
    simp only [this, RingEquiv.symm_apply_apply]
    exact (HahnModule.of ℚ).apply_symm_apply x
  right_inv a := by
    ext n
    simp
  map_add' x y := by
    ext n
    simp only [map_add, coeff_mk]
    rfl
  map_smul' c x := by
    ext n
    simp only [coeff_mk, RingHom.id_apply, Topo.smul_eq, coeff_mul, coeff_map,
      ← Algebra.smul_def]
    change ((HahnModule.of ℚ).symm
        (HahnSeries.ofPowerSeries ℕ ℚ c • (id x : HahnModule ℕ ℚ U))).coeff n = _
    rw [HahnModule.coeff_smul]
    refine (Finset.sum_subset (fun p hp => ?_) (fun p hp hp' => ?_)).trans
      (Finset.sum_congr rfl fun p _ => ?_)
    · obtain ⟨-, -, h⟩ := (Finset.mem_vaddAntidiagonal _ _).mp hp
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr h
    · by_cases h1 : (HahnSeries.ofPowerSeries ℕ ℚ c).coeff p.1 = 0
      · rw [h1, zero_smul]
      · have h2 : ((HahnModule.of ℚ).symm x).coeff p.2 = 0 := by
          by_contra h2
          exact hp' ((Finset.mem_vaddAntidiagonal _ _).mpr ⟨(HahnSeries.mem_support _ _).mpr h1,
            (HahnSeries.mem_support _ _).mpr h2, Finset.HasAntidiagonal.mem_antidiagonal.mp hp⟩)
        change _ • ((HahnModule.of ℚ).symm x).coeff p.2 = 0
        rw [h2, smul_zero]
    · congr 1
      simpa only [Nat.cast_id] using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℕ) c p.1

/-- `seriesEquiv` preserves coefficients. -/
theorem coeff_seriesEquiv (x : PowerSeriesModule ℚ U) (n : ℕ) :
    coeff n (seriesEquiv x) = PowerSeriesModule.coeff n x := by
  show coeff n (PowerSeries.mk _) = _
  rw [coeff_mk]
  rfl

/-- `U(sl₂)⟦h⟧ ≅ A⟦h⟧` for a `ℚ`-space `A` (here `A = U(sl₂)`). -/
theorem topologicallyFree : Module.TopologicallyFree ℚ UU :=
  ⟨U, inferInstance, inferInstance, ⟨seriesEquiv⟩⟩

/-- A `ℚ`-basis `b` of `U(sl₂)` gives the topological basis `C ∘ b` of `𝕌`. -/
theorem isTopologicalBasis_C {J : Type} (b : Module.Basis J ℚ U) :
    Module.IsTopologicalBasis (k := ℚ) (fun i => (C (b i) : UU)) :=
  ⟨U, inferInstance, inferInstance, b, seriesEquiv, fun i => by
    ext n
    show coeff n (PowerSeries.mk fun m =>
      ((HahnModule.of ℚ).symm (HahnModule.of ℚ (HahnSeries.single 0 (b i)))).coeff m) = _
    rw [coeff_mk, Equiv.symm_apply_apply, HahnSeries.coeff_single, coeff_C]
    split_ifs <;> rfl⟩

namespace Topo

/-- The quotient map `T(sl₂) → U(sl₂)`. -/
abbrev quot : TensorAlgebra ℚ L →ₐ[ℚ] U := UniversalEnvelopingAlgebra.mkAlgHom ℚ L

/-- `T(sl₂) → U(sl₂)` is onto. -/
theorem quot_surjective : Function.Surjective quot := by
  unfold quot UniversalEnvelopingAlgebra.mkAlgHom
  exact RingCon.mkₐ_surjective _

/-- `T(sl₂)` has countable dimension (a basis indexed by `FreeMonoid (Fin (finrank ℚ L))`). -/
theorem rank_tensorAlgebra_le : Module.rank ℚ (TensorAlgebra ℚ L) ≤ Cardinal.aleph0 := by
  rw [← (Module.finBasis ℚ L).tensorAlgebra.mk_eq_rank'']
  exact @Cardinal.mk_le_aleph0 _ (inferInstanceAs (Countable (List _)))

/-- `U(sl₂)` has countable dimension over `ℚ`. -/
theorem rank_le : Module.rank ℚ U ≤ Cardinal.aleph0 :=
  (LinearMap.rank_le_of_surjective quot.toLinearMap quot_surjective).trans
    rank_tensorAlgebra_le

end Topo

/-- `𝕌` has topological rank at most `ℵ₀`: the basis `Basis.ofVectorSpace` of `U(sl₂)` gives a
topological basis, indexed by a set of cardinality `rank U ≤ ℵ₀`. -/
theorem topologicalRank_le : Module.topologicalRank ℚ UU ≤ Cardinal.aleph0 := by
  let b := Module.Basis.ofVectorSpace ℚ U
  refine (csInf_le' (s := {c | ∃ (J : Type) (e : J → UU),
    Module.IsTopologicalBasis (k := ℚ) e ∧ Cardinal.mk J = c})
    ⟨_, _, isTopologicalBasis_C b, rfl⟩).trans ?_
  rw [b.mk_eq_rank'']
  exact Topo.rank_le

/-- The PBW basis (`PBW`). -/
def pbw : Module.Basis (ℕ × ℕ × ℕ) ℚ U := exists_pbwBasis.choose

/-- `pbw (i, j, k) = fⁱ hʲ eᵏ`. -/
theorem pbw_apply (i j k : ℕ) : pbw (i, j, k) = ι ℚ fL ^ i * ι ℚ hL ^ j * ι ℚ eL ^ k :=
  exists_pbwBasis.choose_spec i j k

/-- The countable topological basis `fⁱ Hʲ eᵏ` of `𝕌`. -/
theorem isTopologicalBasis_pbw : Module.IsTopologicalBasis (k := ℚ)
    (fun p : ℕ × ℕ × ℕ => Fc ^ p.1 * H ^ p.2.1 * E ^ p.2.2) := by
  convert isTopologicalBasis_C pbw using 1
  funext ⟨i, j, k⟩
  simp only [pbw_apply, map_mul, map_pow, gen]

end UhSl2
