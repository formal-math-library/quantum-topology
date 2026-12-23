/-
Hermitian metrics and sphere bundles of complex vector bundles over compact manifolds.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernSum
import Canon.Lemmas.Supplements.ChernClass.VectorBundle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.UrysohnsLemma

/-!
# Sphere bundles of complex vector bundles

A complex vector bundle over a compact space has a Hermitian metric, by an embedding in a Hermitian
space.  Over the product of its sphere bundle and the circle, a compact manifold if the base is one,
the pulled back bundle has a section without zeros.

## Main results

* `Supplements.ChernClass.exists_metric`: the metric.
* `Supplements.ChernClass.unitHomeomorph`: the vectors other than zero are the positive multiples
  of those of length one.
* `Supplements.ChernClass.exists_section_without_zeros`: the manifold.
-/

open Bundle Filter Module Set Topology ComparisonTheorems.FramingNumber

noncomputable section

namespace Supplements.ChernClass

section Length

variable {B F H : Type} {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : C(TotalSpace F V, H)}

/-- The length of a multiple of a vector. -/
theorem norm_smul_total (hι : ∀ b, ∃ ℓ : V b →ₗ[ℂ] H, Function.Injective ℓ ∧ ∀ v, ι ⟨b, v⟩ = ℓ v)
    (t : ℂ) (x : TotalSpace F V) : ‖ι ⟨x.proj, t • x.2⟩‖ = ‖t‖ * ‖ι x‖ := by
  obtain ⟨ℓ, -, h⟩ := hι x.proj
  rw [h, map_smul, norm_smul]
  exact congrArg (‖t‖ * ‖·‖) (h x.2).symm

/-- A vector is zero when its length is. -/
theorem mem_nonzeroVectors_iff_norm
    (hι : ∀ b, ∃ ℓ : V b →ₗ[ℂ] H, Function.Injective ℓ ∧ ∀ v, ι ⟨b, v⟩ = ℓ v)
    {x : TotalSpace F V} : x ∈ nonzeroVectors F V ↔ 0 < ‖ι x‖ := by
  obtain ⟨ℓ, hℓ, h⟩ := hι x.proj
  rw [norm_pos_iff, show ι x = ℓ x.2 from h x.2]
  exact (ℓ.map_eq_zero_iff hℓ).not.symm

end Length

variable {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F] {V : B → Type}
  [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]

/-- A coordinate on the fibres over an open set, cut off by a function on the base. -/
theorem continuous_smul_linearMapAt (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (ρ : C(B, ℝ)) (hρ : tsupport ρ ⊆ e.baseSet) :
    Continuous fun x : TotalSpace F V => (ρ x.proj : ℂ) • e.linearMapAt ℂ x.proj x.2 := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hπ := FiberBundle.continuous_proj F V
  by_cases hx : x₀.proj ∈ e.baseSet
  · have h : ContinuousAt (fun x : TotalSpace F V => (ρ x.proj : ℂ) • (e x).2) x₀ :=
      (Complex.continuous_ofReal.comp (ρ.continuous.comp hπ)).continuousAt.smul
        (e.continuousAt (e.mem_source.2 hx)).snd
    refine h.congr ?_
    filter_upwards [(e.open_baseSet.preimage hπ).mem_nhds hx] with x hx
    exact congrArg _ (congrFun (e.coe_linearMapAt_of_mem hx) x.2).symm
  · refine (continuousAt_const (y := (0 : F))).congr ?_
    filter_upwards [((isClosed_tsupport ρ).isOpen_compl.preimage hπ).mem_nhds
      fun h => hx (hρ h)] with x hx
    have h0 : ρ x.proj = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [h0, Complex.ofReal_zero, zero_smul]

variable (F V) in
/-- **A Hermitian metric** on a complex vector bundle over a compact space, by an embedding in a
Hermitian space.  The vectors of length one form a compact space. -/
theorem exists_metric [CompactSpace B] [T2Space B] [FiniteDimensional ℂ F] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (ι : C(TotalSpace F V, H)), (∀ b, ∃ ℓ : V b →ₗ[ℂ] H, Function.Injective ℓ ∧
        ∀ v, ι ⟨b, v⟩ = ℓ v) ∧ IsCompact {x | ‖ι x‖ = 1} := by
  have h : ∀ x : B, ∃ ρ : C(B, ℝ), tsupport ρ ⊆ (trivializationAt F V x).baseSet ∧ ρ x = 1 := by
    intro x
    obtain ⟨ρ, h1, h2, -⟩ := exists_tsupport_one_of_isOpen_isClosed
      (trivializationAt F V x).open_baseSet isClosed_closure.isCompact isClosed_singleton
      (singleton_subset_iff.2 (mem_baseSet_trivializationAt F V x))
    exact ⟨ρ, h1, h2 (mem_singleton x)⟩
  choose ρ hρ h1 using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y | ρ x y ≠ 0}) fun x _ =>
    (isOpen_ne.preimage (ρ x).continuous).mem_nhds (by simp [h1])
  let L : F ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ F)) := .ofFinrankEq (by simp)
  let H := PiLp 2 fun _ : t => EuclideanSpace ℂ (Fin (finrank ℂ F))
  let ℓ : ∀ b, V b →ₗ[ℂ] H := fun b => (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ
    LinearMap.pi fun y : t => (ρ y b : ℂ) • (L : F →ₗ[ℂ] _) ∘ₗ
      (trivializationAt F V y.1).linearMapAt ℂ b
  let ι : C(TotalSpace F V, H) := ⟨fun x => ℓ x.proj x.2, by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun y => ?_)
    refine (L.continuous.comp (continuous_smul_linearMapAt (trivializationAt F V y.1) (ρ y)
      (hρ y))).congr fun x => ?_
    exact map_smul L _ _⟩
  refine ⟨H, inferInstance, inferInstance, ι, fun b => ⟨ℓ b, ?_, fun _ => rfl⟩, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨y, hy, hb⟩ := mem_iUnion₂.1 (ht.2 (mem_univ b))
    have hbe : b ∈ (trivializationAt F V y).baseSet := hρ y (subset_tsupport _ hb)
    have h0 : (ρ y b : ℂ) • L ((trivializationAt F V y).linearMapAt ℂ b v) = 0 :=
      congrArg (fun z : H => z ⟨y, hy⟩) hv
    rw [smul_eq_zero_iff_right (Complex.ofReal_ne_zero.2 hb), L.map_eq_zero_iff] at h0
    rw [← (trivializationAt F V y).symmₗ_linearMapAt (R := ℂ) hbe v, h0, map_zero]
  · refine isCompact_iff_ultrafilter_le_nhds.2 fun f hf => ?_
    have hπ := FiberBundle.continuous_proj F V
    obtain ⟨b, -, hb⟩ := isCompact_univ.ultrafilter_le_nhds (f.map (π F V)) (by simp)
    replace hb : Tendsto (π F V) f (𝓝 b) := hb
    obtain ⟨y, hy, hyb⟩ := mem_iUnion₂.1 (ht.2 (mem_univ b))
    let e := trivializationAt F V y
    have hbe : b ∈ e.baseSet := hρ y (subset_tsupport _ hyb)
    have hc : 0 < ‖ρ y b‖ / 2 := half_pos (norm_pos_iff.2 hyb)
    have h1 : ∀ᶠ x : TotalSpace F V in f, x.proj ∈ e.baseSet := hb (e.open_baseSet.mem_nhds hbe)
    have h2 : ∀ᶠ x : TotalSpace F V in f, L (e x).2 ∈ Metric.closedBall 0 (‖ρ y b‖ / 2)⁻¹ := by
      filter_upwards [h1, hb.eventually ((ρ y).continuous.norm.continuousAt.eventually
        (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hyb)))), hf (mem_principal_self _)]
        with x hx h3 h4
      have h5 : ‖(ρ y x.proj : ℂ) • L (e.linearMapAt ℂ x.proj x.2)‖ ≤ 1 :=
        (PiLp.norm_apply_le (ι x) ⟨y, hy⟩).trans_eq h4
      rw [norm_smul, Complex.norm_real, e.coe_linearMapAt_of_mem hx] at h5
      rw [mem_closedBall_zero_iff, ← one_div, le_div_iff₀' hc]
      exact (mul_le_mul_of_nonneg_right h3.le (norm_nonneg _)).trans h5
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (finrank ℂ F)))
      (‖ρ y b‖ / 2)⁻¹).ultrafilter_le_nhds (f.map fun x => L (e x).2) (le_principal_iff.2 h2)
    have hz' : Tendsto (fun x : TotalSpace F V => (e x).2) f (𝓝 (L.symm z)) :=
      ((L.symm.continuous.tendsto z).comp (show Tendsto (fun x => L (e x).2) f (𝓝 z) from hz)).congr
        fun x => L.symm_apply_apply _
    have hx₀ : Tendsto id (f : Filter (TotalSpace F V))
        (𝓝 (e.toOpenPartialHomeomorph.symm (b, L.symm z))) := by
      refine ((e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.2 hbe)).tendsto.comp
        (hb.prodMk_nhds hz')).congr' ?_
      filter_upwards [h1] with x hx
      exact (congrArg _ (e.mk_proj_snd (e.mem_source.2 hx))).trans
        (e.toOpenPartialHomeomorph.left_inv (e.mem_source.2 hx))
    exact ⟨_, (isClosed_eq ι.continuous.norm continuous_const).mem_of_tendsto hx₀
      (hf (mem_principal_self _)), hx₀⟩

section Sphere

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : C(TotalSpace F V, H)}

/-- **The vectors other than zero** are the positive multiples of the vectors of length one. -/
def unitHomeomorph (hι : ∀ b, ∃ ℓ : V b →ₗ[ℂ] H, Function.Injective ℓ ∧ ∀ v, ι ⟨b, v⟩ = ℓ v) :
    ↥{x | ‖ι x‖ = 1} × ℝ ≃ₜ nonzeroVectors F V where
  toFun p := ⟨⟨p.1.1.proj, (Real.exp p.2 : ℂ) • p.1.1.2⟩, (mem_nonzeroVectors_iff_norm hι).2 (by
    rw [norm_smul_total hι, p.1.2, mul_one]
    exact norm_pos_iff.2 (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)))⟩
  invFun x := (⟨⟨x.1.proj, ((‖ι x.1‖⁻¹ : ℝ) : ℂ) • x.1.2⟩, (norm_smul_total hι _ _).trans (by
    rw [Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ ((mem_nonzeroVectors_iff_norm hι).1 x.2).ne'])⟩, Real.log ‖ι x.1‖)
  left_inv p := by
    have h : ‖ι ⟨p.1.1.proj, (Real.exp p.2 : ℂ) • p.1.1.2⟩‖ = Real.exp p.2 := by
      rw [norm_smul_total hι, p.1.2, mul_one, Complex.norm_real, Real.norm_of_nonneg
        (Real.exp_pos _).le]
    refine Prod.ext (Subtype.ext (congrArg (TotalSpace.mk p.1.1.proj) ?_)) ?_
    · change ((‖ι ⟨p.1.1.proj, (Real.exp p.2 : ℂ) • p.1.1.2⟩‖⁻¹ : ℝ) : ℂ) •
        (Real.exp p.2 : ℂ) • p.1.1.2 = p.1.1.2
      rw [h, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.exp_ne_zero _),
        Complex.ofReal_one, one_smul]
    · exact (congrArg Real.log h).trans (Real.log_exp _)
  right_inv x := by
    have h := (mem_nonzeroVectors_iff_norm hι).1 x.2
    refine Subtype.ext (congrArg (TotalSpace.mk x.1.proj) ?_)
    change (Real.exp (Real.log ‖ι x.1‖) : ℂ) • ((‖ι x.1‖⁻¹ : ℝ) : ℂ) • x.1.2 = x.1.2
    rw [Real.exp_log h, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h.ne',
      Complex.ofReal_one, one_smul]
  continuous_toFun := (continuous_smul_totalSpace.comp ((Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun x : nonzeroVectors F V => ‖ι x.1‖ :=
      ι.continuous.norm.comp continuous_subtype_val
    have h0 (x : nonzeroVectors F V) : ‖ι x.1‖ ≠ 0 := ((mem_nonzeroVectors_iff_norm hι).1 x.2).ne'
    exact ((continuous_smul_totalSpace.comp ((Complex.continuous_ofReal.comp
      (h.inv₀ h0)).prodMk continuous_subtype_val)).subtype_mk _).prodMk (h.log h0)

/-- Every point of the circle is off some point. -/
theorem exists_coe_ne (θ : AddCircle (1 : ℝ)) : ∃ a : ℝ, θ ≠ a := by
  by_cases h : θ = 0
  · refine ⟨1 / 2, fun h' => ?_⟩
    have := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (a := 1 / 2) (by norm_num)).1
      (h'.symm.trans h)
    norm_num at this
  · exact ⟨0, by simpa using h⟩

variable (F V) in
/-- **A compact space with a vector field.**  A complex vector bundle of positive rank over a
compact manifold `B` pulls back to a compact manifold, the product of the sphere bundle and the
circle, where it has a section without zeros.  The vectors other than zero map to it over `B`. -/
theorem exists_section_without_zeros [CompactSpace B] [T2Space B] [Nonempty B] {D : ℕ}
    [ChartedSpace (Fin D → ℂ) B] [FiniteDimensional ℂ F] (hF : 0 < finrank ℂ F) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : CompactSpace M) (_ : T2Space M) (_ : Nonempty M)
      (D' : ℕ) (_ : ChartedSpace (Fin D' → ℂ) M) (j : C(M, nonzeroVectors F V))
      (r : C(nonzeroVectors F V, M)), ∀ x, (j (r x)).1.proj = x.1.proj := by
  obtain ⟨H, _, _, ι, hι, hc⟩ := exists_metric F V
  have := isCompact_iff_compactSpace.1 hc
  have : T2Space (TotalSpace F V) := (orbibundle (D := D) (V := V)
    (.ofFinrankEq (by simp) : F ≃L[ℂ] (Fin (finrank ℂ F) → ℂ))).t2Space
  have hN := (isOpen_nonzeroVectors F V).isOpenEmbedding_subtypeVal
  have : Nontrivial F := finrank_pos_iff.1 hF
  have : Nonempty (nonzeroVectors F V) := by
    obtain ⟨b⟩ := ‹Nonempty B›
    obtain ⟨z, hz⟩ := exists_ne (0 : F)
    exact ⟨⟨⟨b, (VectorBundle.continuousLinearEquivAt ℂ F V b).symm z⟩,
      fun h => hz ((LinearEquiv.map_eq_zero_iff _).1 h)⟩⟩
  let φ := unitHomeomorph hι
  let L : ((Fin D → ℂ) × F) ≃L[ℂ] (Fin (D + finrank ℂ F) → ℂ) := .ofFinrankEq (by simp)
  choose a ha using exists_coe_ne
  let c : ↥{x | ‖ι x‖ = 1} × AddCircle (1 : ℝ) →
      OpenPartialHomeomorph (↥{x | ‖ι x‖ = 1} × AddCircle (1 : ℝ)) (TotalSpace F V) := fun m =>
    ((OpenPartialHomeomorph.refl _).prod (AddCircle.openPartialHomeomorphCoe 1 (a m.2)).symm).trans
      (φ.toOpenPartialHomeomorph.trans (hN.toOpenPartialHomeomorph _))
  have hc (m) : m ∈ (c m).source := by
    simp [c, ha]
  let d : TotalSpace F V → OpenPartialHomeomorph (TotalSpace F V) (Fin (D + finrank ℂ F) → ℂ) :=
    fun x => (trivializationAt F V x.proj).toOpenPartialHomeomorph.trans
      (((chartAt (Fin D → ℂ) x.proj).prod (OpenPartialHomeomorph.refl F)).trans
        L.toHomeomorph.toOpenPartialHomeomorph)
  have hd (x) : x ∈ (d x).source := by
    simp [d]
  refine ⟨↥{x | ‖ι x‖ = 1} × AddCircle (1 : ℝ), inferInstance, inferInstance, inferInstance,
    ‹Nonempty (nonzeroVectors F V)›.map fun x => ((φ.symm x).1, 0), D + finrank ℂ F,
    { atlas := range fun m => (c m).trans (d (c m m))
      chartAt := fun m => (c m).trans (d (c m m))
      mem_chart_source := fun m => ⟨hc m, hd _⟩
      chart_mem_atlas := mem_range_self }, ?_, ?_, ?_⟩
  · exact ⟨fun m => ⟨m.1.1, (mem_nonzeroVectors_iff_norm hι).2 (by rw [m.1.2]; exact one_pos)⟩,
      (continuous_subtype_val.comp continuous_fst).subtype_mk _⟩
  · exact ⟨fun x => ((φ.symm x).1, 0), by fun_prop⟩
  · exact fun x => rfl

end Sphere

end Supplements.ChernClass
