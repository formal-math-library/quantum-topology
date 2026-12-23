import Canon.NumberTheory.LocalField.Classification
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

open scoped Pointwise NumberField

/-- A nontrivially normed field is not discrete (proof helper). -/
private theorem not_discreteTopology_of_nontriviallyNormed (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ¬ DiscreteTopology 𝕜 := fun h =>
  (NormedField.nhdsNE_neBot (0 : 𝕜)).ne (discreteTopology_iff_nhds_ne.mp h 0)

/-- `ℝ` is a local field (the source's first example, Poonen §1.1.2). -/
theorem isLocalField_real : IsLocalField ℝ :=
  { not_discreteTopology := not_discreteTopology_of_nontriviallyNormed ℝ }

/-- `ℚ_p` is a local field. -/
theorem isLocalField_padic (p : ℕ) [Fact p.Prime] : IsLocalField ℚ_[p] :=
  { not_discreteTopology := not_discreteTopology_of_nontriviallyNormed ℚ_[p] }

/-- `ℚ` with its usual (archimedean) topology is not a local field: it is not locally compact. -/
theorem not_isLocalField_rat : ¬ IsLocalField ℚ := fun h => by
  obtain ⟨s, hs, hmem⟩ := exists_compact_mem_nhds (0 : ℚ)
  have h0 := mem_interior_iff_mem_nhds.mpr hmem
  rw [Rat.interior_compact_eq_empty hs] at h0
  exact h0

/-- A field with the discrete topology (e.g. a finite field) is not a local field. -/
theorem not_isLocalField_of_discreteTopology (K : Type*) [Field K] [TopologicalSpace K]
    [DiscreteTopology K] : ¬ IsLocalField K := fun h =>
  h.not_discreteTopology ‹_›

/-- `ℝ` is an archimedean local field. -/
theorem isArchimedean_real : IsLocalField.IsArchimedean ℝ :=
  ⟨isLocalField_real, Or.inl ⟨RingEquiv.refl ℝ, IsHomeomorph.id⟩⟩

/-- `ℂ` is an archimedean local field. -/
theorem isArchimedean_complex : IsLocalField.IsArchimedean ℂ :=
  ⟨{ not_discreteTopology := not_discreteTopology_of_nontriviallyNormed ℂ },
    Or.inr ⟨RingEquiv.refl ℂ, IsHomeomorph.id⟩⟩

/-- `ℚ_p` is a nonarchimedean local field: it is a local field of characteristic `0` that is
neither `ℝ` nor `ℂ` (it is totally disconnected, they are connected). -/
theorem isNonarchimedean_padic (p : ℕ) [Fact p.Prime] : IsLocalField.IsNonarchimedean ℚ_[p] := by
  refine ⟨isLocalField_padic p, fun ⟨_, h⟩ => ?_⟩
  have key : ∀ (F : Type) [TopologicalSpace F] [PreconnectedSpace F] (e : ℚ_[p] → F),
      IsHomeomorph e → False := by
    intro F _ _ e he
    let f := he.homeomorph e
    have hpre : IsPreconnected (Set.univ : Set ℚ_[p]) := by
      have := (isPreconnected_univ (α := F)).image f.symm f.symm.continuous.continuousOn
      rwa [Set.image_univ_of_surjective f.symm.surjective] at this
    exact zero_ne_one (hpre.subsingleton (Set.mem_univ 0) (Set.mem_univ 1))
  rcases h with ⟨e, he⟩ | ⟨e, he⟩
  · exact key ℝ e he
  · exact key ℂ e he

/-- `ℚ` (usual topology) is not a nonarchimedean local field, since it is not a local field. -/
theorem not_isNonarchimedean_rat : ¬ IsLocalField.IsNonarchimedean ℚ := fun h =>
  not_isLocalField_rat h.1

/-- The completion `k_v` is complete. -/
theorem completeSpace_placeCompletion {K : Type*} [Field K] (w : AbsoluteValue.Place K) :
    CompleteSpace w.Completion :=
  inferInstance

/-- The representative absolute value of the place of `v` is equivalent to `v` (proof helper). -/
private theorem out_mk_isEquiv {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hv : v.IsNontrivial) :
    (Quotient.out (s := AbsoluteValue.placeSetoid K) (AbsoluteValue.Place.mk v hv)).1.IsEquiv v :=
  Quotient.exact (Quotient.out_eq (s := AbsoluteValue.placeSetoid K) (AbsoluteValue.Place.mk v hv))

/-- The place of `v` is nonarchimedean iff `v` is (proof helper). -/
private theorem isNonarchimedean_mk_iff {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hv : v.IsNontrivial) :
    (AbsoluteValue.Place.mk v hv).IsNonarchimedean ↔ IsNonarchimedean ⇑v := by
  have h := out_mk_isEquiv v hv
  simp only [AbsoluteValue.Place.IsNonarchimedean, IsNonarchimedean, le_sup_iff, h.le_iff_le]

/-- The norm of `x ∈ K` in the completion `K_v` is `v x` (proof helper). -/
private theorem norm_coe_completion {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x : K) :
    ‖(x : v.Completion)‖ = v x :=
  (UniformSpace.Completion.norm_coe _).trans (WithAbs.norm_toAbs_eq v x)

/-- The embedding `k → k_v` at a place `w`. -/
private noncomputable def toCompletion {K : Type*} [Field K] (w : AbsoluteValue.Place K) (x : K) :
    w.Completion :=
  UniformSpace.Completion.coe' (WithAbs.toAbs _ x)

/-- The real absolute value on `ℚ` is nontrivial (proof helper). -/
private theorem real_isNontrivial : Rat.AbsoluteValue.real.IsNontrivial :=
  ⟨2, two_ne_zero, by norm_num [Rat.AbsoluteValue.real_eq_abs]⟩

/-- The `p`-adic absolute value on `ℚ` is nontrivial (proof helper). -/
private theorem padic_isNontrivial (p : ℕ) [Fact p.Prime] :
    (Rat.AbsoluteValue.padic p).IsNontrivial := by
  refine ⟨(p : ℚ), by exact_mod_cast (Fact.out : p.Prime).ne_zero, ?_⟩
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime, Rat.cast_inv,
    Rat.cast_natCast]
  exact (inv_lt_one_of_one_lt₀ hp).ne

/-- At the real place of `ℚ` (archimedean), `O_v` is all of `k_v = ℝ`. -/
theorem completionIntegers_real_eq_top :
    (AbsoluteValue.Place.mk Rat.AbsoluteValue.real real_isNontrivial).completionIntegers = ⊤ := by
  have hna : ¬ (AbsoluteValue.Place.mk Rat.AbsoluteValue.real
      real_isNontrivial).IsNonarchimedean := by
    rw [isNonarchimedean_mk_iff]
    intro h
    have h2 := h 1 1
    norm_num [Rat.AbsoluteValue.real_eq_abs] at h2
  rw [AbsoluteValue.Place.completionIntegers, dif_neg hna]

/-- At the `p`-adic place of `ℚ`, `p⁻¹ ∉ O_v = ℤ_p`. -/
theorem inv_p_not_mem_completionIntegers_padic (p : ℕ) [Fact p.Prime] :
    toCompletion (AbsoluteValue.Place.mk (Rat.AbsoluteValue.padic p) (padic_isNontrivial p))
      (p : ℚ)⁻¹ ∉
      (AbsoluteValue.Place.mk (Rat.AbsoluteValue.padic p)
        (padic_isNontrivial p)).completionIntegers := by
  have hna : (AbsoluteValue.Place.mk (Rat.AbsoluteValue.padic p)
      (padic_isNontrivial p)).IsNonarchimedean := by
    rw [isNonarchimedean_mk_iff]
    intro a b
    simp only [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.nonarchimedean
  rw [AbsoluteValue.Place.completionIntegers, dif_pos hna]
  intro hmem
  have hmem' : ‖toCompletion (AbsoluteValue.Place.mk (Rat.AbsoluteValue.padic p)
      (padic_isNontrivial p)) (p : ℚ)⁻¹‖ ≤ 1 := hmem
  have h1 := (norm_coe_completion (Quotient.out (s := AbsoluteValue.placeSetoid ℚ)
    (AbsoluteValue.Place.mk (Rat.AbsoluteValue.padic p) (padic_isNontrivial p))).1
    ((p : ℚ)⁻¹)).symm.trans_le hmem'
  have h2 := (out_mk_isEquiv _ (padic_isNontrivial p)).le_one_iff.mp h1
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [map_inv₀, Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime,
    Rat.cast_inv, Rat.cast_natCast, inv_inv] at h2
  linarith

/-- If `D(P) = G` (e.g. `P` is the only prime above `p`), the decomposition field is `K`. -/
theorem decompositionField_eq_bot_of_stabilizer_eq_top {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (P : Ideal (𝓞 L))
    (h : MulAction.stabilizer (L ≃ₐ[K] L) P = ⊤) : Ideal.decompositionField K P = ⊥ := by
  rw [Ideal.decompositionField, h]
  exact IsGalois.fixedField_top

/-- The tower `K ⊆ L^{D(P)} ⊆ L^{I(P)}`: the decomposition field lies in the inertia field. -/
theorem decompositionField_le_inertiaField {K L : Type*} [Field K] [Field L] [Algebra K L]
    (P : Ideal (𝓞 L)) : Ideal.decompositionField K P ≤ Ideal.inertiaField K P :=
  IntermediateField.fixedField_le (Ideal.inertia_le_stabilizer P)

/-- The zero ideal of `𝓞_L` is fixed by every `σ ∈ Gal(L/K)`, so `D(⊥) = G` and its
decomposition field is `K`. -/
theorem decompositionField_bot {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Ideal.decompositionField K (⊥ : Ideal (𝓞 L)) = ⊥ := by
  have h : MulAction.stabilizer (L ≃ₐ[K] L) (⊥ : Ideal (𝓞 L)) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    exact MulAction.mem_stabilizer_iff.mpr (Ideal.smul_bot σ)
  rw [Ideal.decompositionField, h]
  exact IsGalois.fixedField_top

/-- Agreement with Mathlib: for `L/K` Galois, `Ideal.decompositionField K P` is a decomposition
field of `P` in the sense of Mathlib's `IsDecompositionField`. -/
theorem isDecompositionField_decompositionField {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (P : Ideal (𝓞 L)) :
    IsDecompositionField K L P (Ideal.decompositionField K P) :=
  inferInstanceAs (IsDecompositionField K L P
    (FixedPoints.intermediateField (MulAction.stabilizer Gal(L/K) P) : IntermediateField K L))

/-- Agreement with Mathlib: for `L/K` Galois, `Ideal.inertiaField K P` is an inertia field of `P`
in the sense of Mathlib's `IsInertiaField`. -/
theorem isInertiaField_inertiaField {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (P : Ideal (𝓞 L)) :
    IsInertiaField K L P (Ideal.inertiaField K P) :=
  inferInstanceAs (IsInertiaField K L P
    (FixedPoints.intermediateField (Ideal.inertia Gal(L/K) P) : IntermediateField K L))

/-- If `I(P) = {1}` (e.g. `P` unramified over `K`), the inertia field is `L`. -/
theorem inertiaField_eq_top_of_inertia_eq_bot {K L : Type*} [Field K] [Field L] [Algebra K L]
    (P : Ideal (𝓞 L)) (h : P.inertia (L ≃ₐ[K] L) = ⊥) : Ideal.inertiaField K P = ⊤ := by
  rw [Ideal.inertiaField, h, IntermediateField.fixedField_bot]

/-- The zero ideal of `𝓞_L` (a number field) has trivial inertia, so its inertia field is `L`,
although its decomposition group is all of `Gal(L/K)`. -/
theorem inertiaField_bot {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] :
    Ideal.inertiaField K (⊥ : Ideal (𝓞 L)) = ⊤ := by
  have h : (⊥ : Ideal (𝓞 L)).inertia (L ≃ₐ[K] L) = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    have hx : ∀ a : 𝓞 L, σ (algebraMap (𝓞 L) L a) = algebraMap (𝓞 L) L a := fun a => by
      have h0 : σ • a = a := sub_eq_zero.mp (Ideal.mem_bot.mp (AddSubgroup.mem_inertia.mp hσ a))
      exact congrArg (algebraMap (𝓞 L) L) h0
    ext z
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (𝓞 L) z
    rw [map_div₀, hx, hx, AlgEquiv.one_apply]
  rw [Ideal.inertiaField, h, IntermediateField.fixedField_bot]

/-- The unit ideal has inertia group `Gal(L/K)`, so its inertia field is `K`. -/
theorem inertiaField_top {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] : Ideal.inertiaField K (⊤ : Ideal (𝓞 L)) = ⊥ := by
  have h : (⊤ : Ideal (𝓞 L)).inertia (L ≃ₐ[K] L) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    exact AddSubgroup.mem_inertia.mpr fun x => by simp
  rw [Ideal.inertiaField, h]
  exact IsGalois.fixedField_top
