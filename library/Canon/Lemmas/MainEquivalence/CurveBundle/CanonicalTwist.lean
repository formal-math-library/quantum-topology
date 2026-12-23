import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Basic
import Canon.Lemmas.MainEquivalence.CurveBundle.SelfDual

/-!
# Differentials with values in a self-dual bundle

On a smooth projective curve the first cohomology of the differentials with values in a self-dual
vector bundle has the dimension of the space of sections of the bundle.

## Main results

* `CurveField.smul_D_mem_regularForms_iff_of_derivation`: coordinates generate the regular forms.
* `CurveField.IsSelfDual.finrank_H1`
-/

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [CharZero k]

omit [IsAlgClosed k] [IsCurveField k K] [CharZero k] in
/-- The differential of an element on which a derivation has the value one is not zero. -/
theorem D_ne_zero_of_derivation {δ : Derivation k K K} {y : K} (hy : δ y = 1) : D k K y ≠ 0 :=
  fun h ↦ one_ne_zero (α := K) (by
    rw [← hy, ← δ.liftKaehlerDifferential_comp_D, h, map_zero])

omit [IsAlgClosed k] in
/-- All differentials are multiples of that of an element on which a derivation has the value
one. -/
theorem derivation_smul_D {δ : Derivation k K K} {y : K} (hy : δ y = 1) (z : K) :
    δ z • D k K y = D k K z := by
  have hδ (z : K) : δ.liftKaehlerDifferential (D k K z) = δ z := δ.liftKaehlerDifferential_comp_D z
  obtain ⟨f, hf⟩ := exists_smul_eq_of_ne_zero (D_ne_zero_of_derivation hy) (D k K z)
  rw [← hf, ← hδ z, ← hf, map_smul, hδ, hy, smul_eq_mul, mul_one]

/-- A regular element on which a regular derivation has the value one is a coordinate: its
differential generates the regular forms. -/
theorem smul_D_mem_regularForms_iff_of_derivation {x : Place k K} {δ : Derivation k K K}
    (hδ : ∀ z ∈ x.ring, δ z ∈ x.ring) {y : K} (hy : y ∈ x.ring) (h1 : δ y = 1) (f : K) :
    f • D k K y ∈ regularForms x ↔ f ∈ x.ring := by
  refine ⟨fun h ↦ ?_, fun hf ↦ smul_mem_regularForms hf (D_mem_regularForms hy)⟩
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have h2 := derivation_smul_D h1 π
  have h3 : δ π ≠ 0 := fun h0 ↦ D_ne_zero_of_ord_eq_one x hπ (by rw [← h2, h0, zero_smul])
  have h4 : (f / δ π) • D k K π ∈ regularForms x := by rwa [← h2, smul_smul, div_mul_cancel₀ _ h3]
  have h5 := mul_mem ((smul_D_mem_regularForms_iff x hπ _).1 h4)
    (hδ π (mem_ring_of_ord_nonneg x (by omega)))
  rwa [div_mul_cancel₀ _ h3] at h5

variable {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L M : Place k K → Submodule k V} {B : LinearMap.BilinForm K V}

/-- **Serre duality for a self-dual bundle** `L`: the family `M` consists of the differentials with
values in `L`, divided by one nonzero differential `η`. -/
theorem IsSelfDual.finrank_H1 (h : IsSelfDual L B) (hB : B.Nondegenerate) (hM : IsLatticeFamily M)
    {η : Ω[K⁄k]} (hη : η ≠ 0) {u : Place k K → K} (hu : ∀ x, u x ≠ 0)
    (hLM : ∀ x v, u x • v ∈ M x ↔ v ∈ L x)
    (hreg : ∀ x f, (f * u x) • η ∈ regularForms x ↔ f ∈ x.ring) :
    finrank k (H1 M) = finrank k (H0 L) := by
  obtain ⟨b, -⟩ := hM.exists_generic
  have := Module.Finite.of_basis b
  have hmem (w : V) : (B w).smulRight η ∈ dualForms M ↔ w ∈ H0 L := by
    rw [mem_dualForms, mem_H0]
    refine forall_congr' fun x ↦ Iff.trans ⟨fun H v hv ↦ ?_, fun H v hv ↦ ?_⟩ (h x w).symm
    · have := H _ ((hLM x v).2 hv)
      rwa [LinearMap.smulRight_apply, map_smul, smul_eq_mul, mul_comm, hreg] at this
    · have := (hreg x _).2 (H ((u x)⁻¹ • v) ((hLM x _).1 (by rwa [smul_inv_smul₀ (hu x)])))
      rwa [map_smul, smul_eq_mul, mul_comm, mul_inv_cancel_left₀ (hu x)] at this
  rw [← finrank_dualForms hM]
  let Φ : H0 L →ₗ[k] dualForms M :=
    { toFun w := ⟨(B w).smulRight η, (hmem w).2 w.2⟩
      map_add' v w := Subtype.ext (LinearMap.ext fun z ↦ by simp [add_smul])
      map_smul' c w := Subtype.ext (LinearMap.ext fun z ↦ by
        change B (c • (w : V)) z • η = c • B w z • η
        rw [← algebraMap_smul K c (w : V), map_smul, LinearMap.smul_apply, smul_assoc,
          algebraMap_smul]) }
  refine (LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero _).2 fun w hw ↦ ?_,
    fun φ ↦ ?_⟩).finrank_eq.symm
  · refine Subtype.ext (hB.1 _ fun v ↦ ?_)
    have := LinearMap.congr_fun (congrArg Subtype.val hw) v
    exact (smul_eq_zero.1 this).resolve_right hη
  · choose s hs using fun v ↦ exists_smul_eq_of_ne_zero hη (φ.1 v)
    have hinj := smul_left_injective K hη
    let s' : Dual K V :=
      { toFun := s
        map_add' v w := hinj (by simp [add_smul, hs])
        map_smul' c w := hinj (by simp [hs, mul_smul]) }
    obtain ⟨w, hw⟩ := (B.toDual hB).surjective s'
    have hw' : (B w).smulRight η = φ.1 := LinearMap.ext fun v ↦ by
      have := LinearMap.congr_fun hw v
      rw [LinearMap.BilinForm.toDual_def] at this
      rw [LinearMap.smulRight_apply, this]
      exact hs v
    exact ⟨⟨w, (hmem w).1 (hw' ▸ φ.2)⟩, Subtype.ext hw'⟩

end CurveField
