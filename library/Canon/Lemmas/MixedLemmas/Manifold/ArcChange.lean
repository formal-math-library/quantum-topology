/-
Changes of parameter between arcs on intervals of any lengths.
-/
import Canon.Lemmas.Manifold.ArcReparam

/-!
# Changes of parameter between arcs

Two parametrisations of one embedded arc, on intervals of any lengths, differ by a smooth change of
parameter; so a smooth function with positive derivative on an interval has a smooth inverse.

## Main results

* `MixedLemmas.exists_reparam_of_image_Icc_eq`: the change of parameter.
* `MixedLemmas.exists_contDiff_inverse_Icc`: the inverse function.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace MixedLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {γ γ' : ℝ → M}
  {a b : ℝ}

/-- The parameter of `[0, a]` which corresponds to a parameter of `[-1, 1]`. -/
private def stretch (a x : ℝ) : ℝ := a * ((x + 1) / 2)

private theorem hasDerivAt_stretch (a x : ℝ) : HasDerivAt (stretch a) (a / 2) x :=
  ((((hasDerivAt_id x).add_const 1).div_const 2).const_mul a).congr_deriv (by ring)

private theorem contDiff_stretch (a : ℝ) : ContDiff ℝ ∞ (stretch a) := by
  unfold stretch
  fun_prop

private theorem mapsTo_stretch (ha : 0 < a) : MapsTo (stretch a) (Icc (-1) 1) (Icc 0 a) :=
  fun x hx => ⟨mul_nonneg ha.le (by linarith [hx.1]),
    mul_le_of_le_one_right ha.le (by linarith [hx.2])⟩

private theorem stretch_symm (ha : 0 < a) (t : ℝ) : stretch a (2 / a * t - 1) = t := by
  unfold stretch
  field_simp
  ring

private theorem mapsTo_symm (ha : 0 < a) :
    MapsTo (fun t => 2 / a * t - 1) (Icc 0 a) (Icc (-1) 1) := fun t ht => by
  have h := mul_nonneg (div_pos two_pos ha).le ht.1
  have h' := mul_le_mul_of_nonneg_left ht.2 (div_pos two_pos ha).le
  rw [div_mul_cancel₀ _ ha.ne'] at h'
  exact ⟨by linarith, by linarith⟩

private theorem image_stretch (ha : 0 < a) : stretch a '' Icc (-1) 1 = Icc 0 a :=
  (mapsTo_stretch ha).image_subset.antisymm fun t ht => ⟨_, mapsTo_symm ha ht, stretch_symm ha t⟩

/-- An embedded arc on `[0, a]`, run through on `[-1, 1]`. -/
private theorem arc_stretch (ha : 0 < a) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 a))
    (hd : ∀ t ∈ Icc 0 a, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 a) t ≠ 0) (hi : InjOn γ (Icc 0 a)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ ∘ stretch a) (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ) I (γ ∘ stretch a) (Icc (-1) 1) t ≠ 0) ∧
      InjOn (γ ∘ stretch a) (Icc (-1) 1) := by
  refine ⟨hγ.comp (contDiff_stretch a).contMDiff.contMDiffOn (mapsTo_stretch ha), fun t ht h => ?_,
    hi.comp (fun x _ y _ h => ?_) (mapsTo_stretch ha)⟩
  · have h2 := ((hγ.mdifferentiableOn (by simp)) _ (mapsTo_stretch ha ht)).hasMFDerivWithinAt.comp t
      (hasDerivAt_stretch a t).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt (mapsTo_stretch ha)
    rw [h2.mfderivWithin (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt] at h
    set L : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 a) (stretch a t)
    have h3 : L ((1 : ℝ) • (a / 2)) = 0 := DFunLike.congr_fun h (1 : ℝ)
    rw [one_smul, ← mul_one (a / 2), ← smul_eq_mul, map_smul,
      smul_eq_zero_iff_right (half_pos ha).ne'] at h3
    exact hd _ (mapsTo_stretch ha ht) (ContinuousLinearMap.ext_ring h3)
  · have := mul_left_cancel₀ ha.ne' h
    linarith

/-- **Changes of parameter between arcs.**  Two embeddings of intervals `[0, a]` and `[0, b]` with
the same image and the same starting point differ by a smooth change of parameter. -/
theorem exists_reparam_of_image_Icc_eq [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    (ha : 0 < a) (hb : 0 < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 a))
    (hd : ∀ t ∈ Icc 0 a, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 a) t ≠ 0) (hi : InjOn γ (Icc 0 a))
    (hγ' : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ' (Icc 0 b))
    (hd' : ∀ t ∈ Icc 0 b, mfderivWithin 𝓘(ℝ, ℝ) I γ' (Icc 0 b) t ≠ 0) (hi' : InjOn γ' (Icc 0 b))
    (him : γ '' Icc 0 a = γ' '' Icc 0 b) (h0 : γ 0 = γ' 0) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t ∈ Icc 0 a, 0 < deriv θ t) ∧ θ 0 = 0 ∧ θ a = b ∧
      ∀ t ∈ Icc 0 a, θ t ∈ Icc 0 b ∧ γ t = γ' (θ t) := by
  suffices h : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t ∈ Icc 0 a, 0 < deriv θ t) ∧ θ 0 = 0 ∧ θ a = b ∧
      ∀ t ∈ Icc 0 a, γ t = γ' (θ t) by
    obtain ⟨θ, hθ, hθd, hθ0, hθ1, hθe⟩ := h
    have hm : MonotoneOn θ (Icc 0 a) := (strictMonoOn_of_deriv_pos (convex_Icc _ _)
      hθ.continuous.continuousOn fun t ht => hθd t (interior_subset ht)).monotoneOn
    exact ⟨θ, hθ, hθd, hθ0, hθ1, fun t ht => ⟨⟨hθ0.symm.trans_le (hm ⟨le_rfl, ha.le⟩ ht ht.1),
      (hm ht ⟨ha.le, le_rfl⟩ ht.2).trans_eq hθ1⟩, hθe t ht⟩⟩
  obtain ⟨h1, h2, h3⟩ := arc_stretch ha hγ hd hi
  obtain ⟨h1', h2', h3'⟩ := arc_stretch hb hγ' hd' hi'
  have h4 : ∀ c, stretch c (-1) = 0 := fun c => by simp [stretch]
  obtain ⟨ψ, hψ, hψd, hψ0, hψ1, hψe⟩ := exists_reparam_of_image_eq h1 h2 h3 h1' h2' h3'
    (by rw [image_comp, image_comp, image_stretch ha, image_stretch hb, him])
    (by rw [comp_apply, comp_apply, h4, h4, h0])
  refine ⟨fun t => stretch b (ψ (2 / a * t - 1)), ?_, fun t ht => ?_, ?_, ?_, fun t ht => ?_⟩
  · exact (contDiff_stretch b).comp (hψ.comp (by fun_prop))
  · have h5 := (hasDerivAt_stretch b (ψ (2 / a * t - 1))).comp t
      ((hψ.differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id t).const_mul (2 / a)).sub_const 1))
    have h6 := hψd _ (mapsTo_symm ha ht)
    refine lt_of_lt_of_eq ?_ h5.deriv.symm
    positivity
  · simp [hψ0, h4]
  · have h5 : 2 / a * a - 1 = 1 := by rw [div_mul_cancel₀ _ ha.ne']; norm_num
    simp only [h5, hψ1, stretch]
    ring
  · have h5 := hψe _ (mapsTo_symm ha ht)
    rwa [comp_apply, stretch_symm ha] at h5

/-- **Inverse functions on an interval.**  A smooth function with positive derivative which carries
`[0, a]` onto `[0, b]` has a smooth inverse. -/
theorem exists_contDiff_inverse_Icc {f : ℝ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : ContDiffOn ℝ ∞ f (Icc 0 a)) (hd : ∀ t ∈ Icc 0 a, 0 < derivWithin f (Icc 0 a) t)
    (h0 : f 0 = 0) (h1 : f a = b) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = 0 ∧ g b = a ∧
      ∀ t ∈ Icc 0 b, g t ∈ Icc 0 a ∧ f (g t) = t := by
  have hm : StrictMonoOn f (Icc 0 a) := strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuousOn
    fun t ht => by
      rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)]
      exact hd t (interior_subset ht)
  have him : f '' Icc 0 a = Icc 0 b := by
    refine subset_antisymm ?_ (by
      have h2 := intermediate_value_Icc ha.le hf.continuousOn
      rwa [h0, h1] at h2)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨h0.symm.trans_le (hm.monotoneOn ⟨le_rfl, ha.le⟩ ht ht.1),
      (hm.monotoneOn ht ⟨ha.le, le_rfl⟩ ht.2).trans_eq h1⟩
  have hid : ∀ t ∈ Icc 0 b, mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id (Icc 0 b) t ≠ 0 := fun t ht h => by
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_id (uniqueDiffOn_Icc hb t ht)] at h
    exact one_ne_zero (α := ℝ) (DFunLike.congr_fun h (1 : ℝ))
  have hfd : ∀ t ∈ Icc 0 a, mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (Icc 0 a) t ≠ 0 := fun t ht h => by
    rw [mfderivWithin_eq_fderivWithin] at h
    refine (hd t ht).ne' ?_
    rw [← fderivWithin_derivWithin]
    exact DFunLike.congr_fun h (1 : ℝ)
  obtain ⟨g, hg, -, hg0, hg1, hge⟩ := exists_reparam_of_image_Icc_eq (I := 𝓘(ℝ, ℝ)) (γ := id)
    hb ha contMDiffOn_id hid (injOn_id _) hf.contMDiffOn hfd hm.injOn (by rw [image_id, him])
    h0.symm
  exact ⟨g, hg, hg0, hg1, fun t ht => ⟨(hge t ht).1, (hge t ht).2.symm⟩⟩

end MixedLemmas
