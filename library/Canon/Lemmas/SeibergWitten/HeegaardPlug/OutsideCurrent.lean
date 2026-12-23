/-
Currents of small energy outside the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurrentFlow
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VanishingCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantMiddle
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl

/-!
# Currents outside the plug

The energy of a current is at least the length of each piece of a trajectory along which it has a
positive multiplicity. The trajectories outside the plug are long, so currents of small energy
vanish there.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsCurrent.integral_density_le`: the energy of currents.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.vanishesAt`: nothing outside the plug.
-/

open Filter Manifold MeasureTheory Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {G : ExactField o} {Λ : (M → Fin 3 → ℝ) → ℝ} {γ : ℝ → M}

/-- **The energy of a current** is at least the length of a piece of a trajectory along which its
multiplicities are positive. -/
theorem ExactField.IsCurrent.integral_density_le [CompactSpace M] {J : Type*} [Fintype J]
    {x y : J → M} (h : G.IsCurrent x y Λ) (hG : G.HasMildZeros) (hγ : G.IsTrajectory γ) {c d : ℝ}
    (hcd : c ≤ d) (hi : InjOn γ (Icc c d)) (h0 : ∀ t ∈ Icc c d, G.field (γ t) ≠ 0)
    (hm : ∀ t ∈ Icc c d, ∃ m : ℕ, m ≠ 0 ∧ G.HasMultiplicity Λ m (γ t)) :
    ∫ t in c..d, G.density (γ t) ≤ Λ fun x k => G.form x fun _ => G.frame k x := by
  set l : M → Fin 3 → ℝ := fun x k => G.form x fun _ => G.frame k x
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l :=
    contMDiff_pi_space.2 (contMDiff_apply_frame G.isFrame G.isSmoothForm)
  have hlG (x : M) : l x ⬝ᵥ G.field x = G.density x :=
    ((G.form_vector x _).trans (Finset.sum_congr rfl fun k _ => by
      rw [mul_comm, Matrix.vec_single_eq_const])).symm
  have hG0 (x : M) : 0 ≤ G.density x := by
    by_cases hx : G.field x = 0
    · rw [← hlG, hx, dotProduct_zero]
    · exact (hG.density_pos x hx).le
  have hc (f : M → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      Continuous fun t => f (γ t) * G.density (γ t) :=
    (hf.continuous.mul G.continuous_density).comp hγ.continuous
  have h1 (x : M) : ∃ U ∈ 𝓝 x, ∀ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → (∀ x, 0 ≤ f x) →
      tsupport f ⊆ U → ∫ t in c..d, f (γ t) * G.density (γ t) ≤ Λ (f • l) := by
    by_cases hx : x ∈ γ '' Icc c d
    · obtain ⟨t, ht, rfl⟩ := hx
      obtain ⟨m, hm0, h1⟩ := hm t ht
      obtain ⟨δ, ⟨U, hU, hUΛ⟩, hδ : 0 < δ⟩ := ((h1 _ (hγ.comp_add t) (by simp)).and
        self_mem_nhdsWithin).exists
      have hV : IsClosed (γ '' (Icc c d \ Ioo (t - δ) (t + δ))) :=
        ((isCompact_Icc.diff isOpen_Ioo).image hγ.continuous).isClosed
      have htV : γ t ∉ γ '' (Icc c d \ Ioo (t - δ) (t + δ)) := fun ⟨u, hu, hut⟩ => hu.2 (by
        rw [hi hu.1 ht hut]
        constructor <;> linarith)
      refine ⟨U ∩ (γ '' (Icc c d \ Ioo (t - δ) (t + δ)))ᶜ ∩ {x | G.field x ≠ 0},
        inter_mem (inter_mem hU (hV.isOpen_compl.mem_nhds htV))
          ((isOpen_ne.preimage G.contMDiff.continuous).mem_nhds (h0 t ht)), fun f hf hf0 hfU => ?_⟩
      have h2 : G.IsTestForm (f • l) := ⟨hf.smul hl, fun z hz => by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds fun h => (hfU h).2 hz] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]⟩
      have h3 : ∫ u in c..d, f (γ u) * G.density (γ u) ≤
          ∫ u in (t - δ)..(t + δ), f (γ u) * G.density (γ u) := by
        have h4 : ∫ u in Icc c d, f (γ u) * G.density (γ u) =
            ∫ u in Icc c d ∩ Ioo (t - δ) (t + δ), f (γ u) * G.density (γ u) :=
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc inter_subset_left
            fun u hu => by
              rw [image_eq_zero_of_notMem_tsupport (f := f) fun h => (hfU h).1.2
                (mem_image_of_mem γ ⟨hu.1, fun h => hu.2 ⟨hu.1, h⟩⟩), zero_mul]
        rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le (by linarith),
          ← integral_Icc_eq_integral_Ioc, h4]
        exact setIntegral_mono_set ((hc f hf).integrableOn_Ioc)
          (.of_forall fun u => mul_nonneg (hf0 _) (hG0 _))
          (inter_subset_right.trans Ioo_subset_Ioc_self).eventuallyLE
      have h4 := hUΛ (f • l) h2 ((tsupport_smul_subset_left f l).trans (hfU.trans fun _ h => h.1.1))
      have h5 (u : ℝ) : (f • l) ((γ ∘ fun x => x + t) u) ⬝ᵥ G.field ((γ ∘ fun x => x + t) u) =
          f (γ (u + t)) * G.density (γ (u + t)) := by
        simp [hlG]
      simp only [h5] at h4
      rw [intervalIntegral.integral_comp_add_right fun u => f (γ u) * G.density (γ u),
        neg_add_eq_sub, add_comm δ] at h4
      rw [h4]
      refine h3.trans (le_mul_of_one_le_left (intervalIntegral.integral_nonneg (by linarith)
        fun u _ => mul_nonneg (hf0 _) (hG0 _)) ?_)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
    · refine ⟨_, ((isCompact_Icc.image hγ.continuous).isClosed.isOpen_compl.mem_nhds hx),
        fun f hf hf0 hfU => ?_⟩
      have h2 : ∫ t in c..d, f (γ t) * G.density (γ t) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_]
        · simp
        · rw [uIcc_of_le hcd] at ht
          simp [image_eq_zero_of_notMem_tsupport fun h => hfU h (mem_image_of_mem γ ht)]
      rw [h2]
      refine h.nonneg (hf.smul hl) (fun z => ?_) fun z hz => ?_
      · simpa [hlG] using mul_nonneg (hf0 z) (hG0 z)
      · funext k
        simp [l, hG.form_eq_zero z hz]
  choose U hU h2 using h1
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x => interior (U x)) fun x =>
    interior_mem_nhds.2 (hU x)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) (isClosed_univ (X := M))
    (fun x : s => interior (U x)) (fun _ => isOpen_interior) (by
      rw [← top_eq_univ, ← hs]
      exact iUnion₂_subset fun x hx => subset_iUnion (fun x : s => interior (U x)) ⟨x, hx⟩)
  have h3 (K : Finset s) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (∑ i ∈ K, ⇑(ρ i)) ∧
      ∫ t in c..d, (∑ i ∈ K, ⇑(ρ i)) (γ t) * G.density (γ t) ≤ Λ ((∑ i ∈ K, ⇑(ρ i)) • l) := by
    classical
    induction K using Finset.induction_on with
    | empty =>
      refine ⟨contMDiff_const, ?_⟩
      simpa using h.nonneg (η := 0) contMDiff_const (fun z => by simp) fun z _ => rfl
    | insert i K hi ih =>
      rw [Finset.sum_insert hi]
      refine ⟨(ρ i).contMDiff.add ih.1, ?_⟩
      rw [add_smul, h.map_add ((ρ i).contMDiff.smul hl) (ih.1.smul hl)]
      simp only [Pi.add_apply, add_mul]
      rw [intervalIntegral.integral_add ((hc _ (ρ i).contMDiff).intervalIntegrable _ _)
        ((hc _ ih.1).intervalIntegrable _ _)]
      exact add_le_add (h2 i (ρ i) (ρ i).contMDiff (fun z => ρ.nonneg i z)
        ((hρ i).trans interior_subset)) ih.2
  have h4 : ∑ i, ⇑(ρ i) = 1 := by
    funext x
    rw [Finset.sum_apply, ← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  have h5 := (h3 Finset.univ).2
  rw [h4, one_smul] at h5
  simpa using h5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M}

omit [T2Space M] in
theorem PlugField.back_mem_outside {w : ℂ} {t : ℝ} (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) :
    F.back (w, t) ∈ F.outside := mem_image_of_mem _ ⟨mem_univ _, ht⟩

namespace PlugField.IsVariant

omit [T2Space M] in
theorem vector_eq (h : F.IsVariant A G E μ) {x : M} (hx : x ∉ A) (v : Fin 3 → ℝ) :
    G.vector v x = F.vector v x := by
  simp only [ExactField.vector, h.frame_eq x hx]

/-- **The trajectories outside the plug** are the given lines. -/
theorem exists_eq_back (h : F.IsVariant A G E μ) (hγ : G.IsTrajectory γ) {s : ℝ}
    (hs : γ s ∈ F.outside) : ∃ w r, 5 / 2 < T + 1 / 2 ∧
      ∀ t ∈ Ioo (5 / 2) (T + 1 / 2), (w, t) ∈ F.back.source ∧ γ (t + r) = F.back (w, t) := by
  obtain ⟨⟨w, t₀⟩, ⟨-, ht₀⟩, h1⟩ := hs
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have h2 (t : ℝ) (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) : (w, t) ∈ F.back.source := by
    rw [F.back_source]
    exact ⟨⟨by linarith [ht.1], ht.2⟩, fun h => absurd ht.1 h.not_gt⟩
  refine ⟨w, s - t₀, ht₀.1.trans ht₀.2, fun t ht => ⟨h2 t ht, ?_⟩⟩
  refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 3) (t₀ := t₀)
    (γ' := fun t => F.back (w, t)) ht₀ (G.contMDiff_vector.of_le (by norm_num))
    ((hγ.comp_add (s - t₀)).isMIntegralCurveOn _) (fun t ht => ?_) (by simp [h1]) ht
  have hA : F.back (w, t) ∉ A := fun h3 =>
    disjoint_left.1 h.disjoint h3 (.inl (.inr (back_mem_outside ht)))
  have h3 : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.back (w, t) :=
    F.isSmoothChart_back.mdifferentiable.mdifferentiableAt (h2 t ht)
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (w, t)) t
      ((0 : ℝ →L[ℝ] ℂ).prod (.id ℝ ℝ)) :=
    (hasMFDerivAt_const w t).prodMk (hasMFDerivAt_id t)
  refine (h3.hasMFDerivAt.comp t h4).hasMFDerivWithinAt.congr_mfderiv ?_
  let B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.back (w, t)
  have h5 : B (0, 1) = G.vector (G.field (F.back (w, t))) (F.back (w, t)) := by
    rw [h.field_eq hA, h.vector_eq hA]
    exact (F.isProductAt_back _ (h2 t ht)).mfderiv_apply
  refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
  have h6 : B (0, r) = r • B (0, 1) := by
    rw [← map_smul]
    simp
  exact h6.trans (congrArg (r • ·) h5)

/-- **Nothing outside the plug**: a current of small energy vanishes on the trajectories that leave
the plug. -/
theorem vanishesAt [CompactSpace M] (h : F.IsVariant A G E μ)
    (hΛ : G.IsCurrent (fun i => F.lower i 0) (fun i => F.upper i 0) Λ)
    (hm : ∀ x ∈ F.middle, ∃ m : ℕ, G.HasMultiplicity Λ m x)
    (hE : Λ (fun x k => G.form x fun _ => G.frame k x) ≤ E) (hγ : G.IsTrajectory γ) {s : ℝ}
    (hs : γ s ∈ F.outside) (t : ℝ) : G.VanishesAt Λ (γ t) := by
  obtain ⟨w, r, hT, hr⟩ := h.exists_eq_back hγ hs
  have hA {t : ℝ} (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) : F.back (w, t) ∉ A := fun h3 =>
    disjoint_left.1 h.disjoint h3 (.inl (.inr (back_mem_outside ht)))
  have h0 {t : ℝ} (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) : G.field (γ (t + r)) ≠ 0 := fun h0 => by
    rw [(hr t ht).2, h.field_eq (hA ht)] at h0
    simpa [h0] using F.dotProduct_self _ fun h1 => hA ht (h.handles_subset h1)
  by_cases h1 : ∃ u ∈ Ioo (5 / 2) (T + 1 / 2), G.HasMultiplicity Λ 0 (γ (u + r))
  · obtain ⟨u, hu, h1⟩ := h1
    have h2 : G.IsTrajectory (γ ∘ (· + (u + r))) := hγ.comp_add _
    obtain ⟨δ, U, hU, h3⟩ := (h1 _ h2 (by simp)).exists
    have h4 := (hΛ.isInvariant (fun i => (h.isSimpleZero_lower i).1)
      fun i => (h.isSimpleZero_upper i).1).vanishesAt h2
      ⟨U, by simpa using hU, fun η hη hηU => by simpa using h3 η hη hηU⟩ (t - (u + r))
    simpa using h4
  · push Not at h1
    have h2 (c d : ℝ) (hc : 5 / 2 < c) (hcd : c ≤ d) (hd : d < T + 1 / 2) :
        ∫ t in c..d, G.density (γ (t + r)) ≤ E := by
      have hI : Icc c d ⊆ Ioo (5 / 2) (T + 1 / 2) := Icc_subset_Ioo hc hd
      refine (hΛ.integral_density_le h.hasMildZeros (hγ.comp_add r) hcd (fun u hu v hv huv => ?_)
        (fun t ht => h0 (hI ht)) fun t ht => ?_).trans hE
      · have h3 := (hr u (hI hu)).2.symm.trans (huv.trans (hr v (hI hv)).2)
        exact congrArg Prod.snd (F.back.injOn (hr u (hI hu)).1 (hr v (hI hv)).1 h3)
      · obtain ⟨m, hm⟩ := hm (γ (t + r)) (by
          rw [(hr t (hI ht)).2]
          exact .inl (.inr (back_mem_outside (hI ht))))
        exact ⟨m, fun h3 => h1 t (hI ht) (h3 ▸ hm), hm⟩
    have h3 : Continuous fun t => G.density (γ (t + r)) :=
      G.continuous_density.comp (hγ.continuous.comp (continuous_add_const r))
    have h4 : Continuous fun u => ∫ t in (0 : ℝ)..u, G.density (γ (t + r)) :=
      intervalIntegral.continuous_primitive (fun _ _ => h3.intervalIntegrable _ _) 0
    have h5 (c d : ℝ) : ∫ t in c..d, G.density (γ (t + r)) =
        (∫ t in (0 : ℝ)..d, G.density (γ (t + r))) - ∫ t in (0 : ℝ)..c, G.density (γ (t + r)) :=
      (intervalIntegral.integral_interval_sub_left (h3.intervalIntegrable _ _)
        (h3.intervalIntegrable _ _)).symm
    have h6 : ∫ t in (5 / 2)..(T + 1 / 2), G.density (γ (t + r)) ≤ E := by
      have h6 : Tendsto (fun ε => ∫ t in (5 / 2 + ε)..(T + 1 / 2 - ε), G.density (γ (t + r)))
          (𝓝[>] 0) (𝓝 (∫ t in (5 / 2)..(T + 1 / 2), G.density (γ (t + r)))) := by
        simp only [h5 (_ + _), h5 (5 / 2)]
        refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ _ _ (by simp))
        exact (h4.comp (by fun_prop)).sub (h4.comp (by fun_prop))
      refine le_of_tendsto h6 ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (T - 2) / 2 by linarith)] with ε hε
      exact h2 _ _ (by linarith [hε.1]) (by linarith [hε.2]) (by linarith [hε.1])
    refine absurd (h.lt_integral w) (not_lt.2 (Eq.trans_le ?_ h6))
    refine intervalIntegral.integral_congr_Ioo_of_le hT.le fun t ht => ?_
    rw [(hr t ht).2, ExactField.density, ExactField.density, h.field_eq (hA ht),
      h.vector_eq (hA ht), h.form_eq _ (hA ht)]

end PlugField.IsVariant

end SeibergWitten.HeegaardPlug
