/-
Pushing a manifold into the part where a function is positive.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.FlowLines
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Skein.BandFamilyMap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pushing a manifold into a superlevel set

Let `r` be a smooth function with compact superlevel sets on a manifold without boundary.  If `r`
has no critical point where it is not positive, the part outside `r > 0` is an open collar, and
the manifold is isotopic in itself to the part `r > 0`.

## Main definitions and results

* `Manifold.IsLevelLines`: lines parametrised by a function.
* `Manifold.exists_pos_forall_le_mfderiv_ne_zero`: the function has no critical point with a small
  positive value either.
* `Manifold.exists_isLevelLines`: the lines of the collar.
* `Manifold.exists_homotopy_onto_nonneg`: the manifold retracts onto the superlevel set.
* `Manifold.exists_push_onto_pos`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {r : X → ℝ}

/-- A function without critical points in `r ≤ 0` has none with small positive values. -/
theorem exists_pos_forall_le_mfderiv_ne_zero (hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r)
    (hc : IsCompact {x | 0 ≤ r x})
    (h0 : ∀ x, r x ≤ 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r x ≠ 0) :
    ∃ c > 0, ∀ x, r x ≤ c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r x ≠ 0 := by
  set C : Set X := {x | mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r x = 0} with hC
  have hCc : IsClosed C := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
    obtain ⟨U, hU, Z, -, hZ⟩ := exists_local_field_mfderiv_eq_one hr hx
    refine mem_of_superset hU fun y hy h0 => ?_
    have h1 := hZ y hy
    rw [show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r y = 0 from h0] at h1
    exact (one_ne_zero : (1 : ℝ) ≠ 0) h1.symm
  rcases (C ∩ {x | 0 ≤ r x}).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x _ hx => ?_⟩
    rcases le_or_gt (r x) 0 with h | h
    · exact h0 x h hx
    · exact notMem_empty x (he ▸ ⟨hx, h.le⟩)
  · obtain ⟨x₀, hx₀, hmin⟩ := (hc.inter_left hCc).exists_isMinOn hne hr.continuous.continuousOn
    have hpos : 0 < r x₀ := not_le.1 fun h => h0 x₀ h hx₀.1
    refine ⟨r x₀ / 2, half_pos hpos, fun x hx hx0 => ?_⟩
    rcases le_or_gt (r x) 0 with h | h
    · exact h0 x h hx0
    · have : r x₀ ≤ r x := hmin ⟨hx0, h.le⟩
      linarith

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivative of a function of the function `r` along a tangent vector. -/
theorem mfderiv_real_comp_apply {g : ℝ → ℝ} {g' : ℝ} {x : X} (hg : HasDerivAt g g' (r x))
    (hr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r x) (v : TangentSpace 𝓘(ℝ, E) x) :
    (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => g (r y)) x v) =
      g' * show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r x v := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (g ∘ r) x _ :=
    HasMFDerivAt.comp x hg.hasFDerivAt.hasMFDerivAt hr.hasMFDerivAt
  rw [show (fun y => g (r y)) = g ∘ r from rfl, h1.mfderiv]
  exact mul_comm _ _

variable [T2Space X]

/-- The lines of a field outside a superlevel set, parametrised by an exponential of the function,
which is `1` where the function vanishes. -/
theorem exists_expLines (hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r)
    (hc : ∀ c, IsCompact {x | c ≤ r x})
    (h0 : ∀ x, r x ≤ 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r x ≠ 0) :
    ∃ k > 0, ∃ L : X → ℝ → X,
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ (fun a : X × ℝ => L a.1 a.2)
        ({z | Real.exp (r z * k) < 2} ×ˢ Ioo 0 2) ∧
      (∀ z, Real.exp (r z * k) < 2 → ∀ s ∈ Ioo (0 : ℝ) 2, Real.exp (r (L z s) * k) = s) ∧
      (∀ z, Real.exp (r z * k) < 2 → L z (Real.exp (r z * k)) = z) ∧
      ∀ z, Real.exp (r z * k) < 2 → ∀ s ∈ Ioo (0 : ℝ) 2, ∀ s' ∈ Ioo (0 : ℝ) 2,
        L (L z s) s' = L z s' := by
  obtain ⟨c₀, hc₀, hreg⟩ := exists_pos_forall_le_mfderiv_ne_zero hr (hc 0) h0
  have : SigmaCompactSpace X := ⟨⟨fun n : ℕ => {x | -(n : ℝ) ≤ r x}, fun n => hc _,
    iUnion_eq_univ_iff.2 fun x => by
      obtain ⟨n, hn⟩ := exists_nat_ge (-r x)
      exact ⟨n, show -(n : ℝ) ≤ r x by linarith⟩⟩⟩
  -- a field along which `r` increases outside the part `r > c₀`
  obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, E)
    (TangentSpace 𝓘(ℝ, E) (M := X)) (n := ⊤)
    (fun x => {v | r x ≤ c₀ → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r x v = (1 : ℝ)})
    (fun x v₁ h₁ v₂ h₂ a b _ _ hab hx => by
      rw [map_add, map_smul, map_smul, h₁ hx, h₂ hx]
      show a * 1 + b * 1 = 1
      rw [mul_one, mul_one, hab])
    (fun x₀ => by
      by_cases h : r x₀ ≤ c₀
      · obtain ⟨U, hU, Z, hZ, hZ1⟩ := exists_local_field_mfderiv_eq_one hr (hreg x₀ h)
        exact ⟨U, hU, Z, hZ, fun y hy _ => hZ1 y hy⟩
      · exact ⟨{x | c₀ < r x}, (isOpen_lt continuous_const hr.continuous).mem_nhds (not_le.1 h),
          fun _ => 0, (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E) (M := X))).contMDiffOn,
          fun y hy h' => absurd h' (not_le.2 hy)⟩)
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hk : 0 < Real.log 3 / c₀ := div_pos hlog hc₀
  obtain ⟨L, hLs, hLq, hLself, hLL, -⟩ := exists_flowLines
    (ρ := fun x => Real.exp (r x * (Real.log 3 / c₀)))
    ((Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)).contMDiff.comp hr)
    (fun x => Real.exp_pos _)
    (fun c hc' => by
      convert hc (Real.log c / (Real.log 3 / c₀)) using 3 with x
      rw [div_le_iff₀ hk, ← Real.log_le_iff_le_exp hc'])
    V.contMDiff (fun x hx => by
      have hx' : r x ≤ c₀ := by
        have h3 : r x * (Real.log 3 / c₀) < Real.log 3 :=
          (Real.lt_log_iff_exp_lt (by norm_num)).2 hx
        rw [mul_div_assoc', div_lt_iff₀ hc₀, mul_comm (Real.log 3)] at h3
        exact (lt_of_mul_lt_mul_right h3 hlog.le).le
      rw [mfderiv_real_comp_apply (g := fun t => Real.exp (t * (Real.log 3 / c₀)))
        ((Real.hasDerivAt_exp _).comp (r x) ((hasDerivAt_id (r x)).mul_const _))
        (hr.mdifferentiable (by simp) x), show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r x (V x) = (1 : ℝ) from
          hV x hx']
      exact mul_pos (mul_pos (Real.exp_pos _) (mul_pos one_pos hk)) one_pos)
  exact ⟨_, hk, L, hLs, hLq, hLself, hLL⟩

/-- The part of the manifold where the function `r` is less than `c` is filled by lines parametrised
by `r`: the point at the level `s` on the line of `z` is `Λ z s`. -/
structure IsLevelLines (r : X → ℝ) (c : ℝ) (Λ : X → ℝ → X) : Prop where
  pos : 0 < c
  contMDiffOn : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ (fun a : X × ℝ => Λ a.1 a.2)
    ({z | r z < c} ×ˢ Iio c)
  level : ∀ z, r z < c → ∀ s < c, r (Λ z s) = s
  self : ∀ z, r z < c → Λ z (r z) = z
  trans : ∀ z, r z < c → ∀ s < c, ∀ s' < c, Λ (Λ z s) s' = Λ z s'

/-- **Lines outside a superlevel set.**  They exist for a function with compact superlevel sets and
no critical point where it is not positive. -/
theorem exists_isLevelLines (hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r)
    (hc : ∀ c, IsCompact {x | c ≤ r x})
    (h0 : ∀ x, r x ≤ 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r x ≠ 0) :
    ∃ c Λ, IsLevelLines (E := E) r c Λ := by
  obtain ⟨k, hk, L, hLs, hLr, hLself, hLL⟩ := exists_expLines hr hc h0
  have h2 : ∀ s : ℝ, s < Real.log 2 / k ↔ Real.exp (s * k) < 2 := fun s => by
    rw [lt_div_iff₀ hk, Real.lt_log_iff_exp_lt two_pos]
  have hm : ∀ s < Real.log 2 / k, Real.exp (s * k) ∈ Ioo (0 : ℝ) 2 := fun s hs =>
    ⟨Real.exp_pos _, (h2 s).1 hs⟩
  refine ⟨_, fun z s => L z (Real.exp (s * k)), div_pos (Real.log_pos one_lt_two) hk, ?_,
    fun z hz s hs => ?_, fun z hz => hLself z ((h2 _).1 hz), fun z hz s hs s' hs' =>
      hLL z ((h2 _).1 hz) _ (hm s hs) _ (hm s' hs')⟩
  · refine hLs.comp (t := {z | Real.exp (r z * k) < 2} ×ˢ Ioo 0 2)
      (contMDiff_fst.prodMk ((Real.contDiff_exp.comp
        (contDiff_id.mul contDiff_const)).contMDiff.comp contMDiff_snd)).contMDiffOn
      fun a ha => ⟨(h2 _).1 ha.1, hm _ ha.2⟩
  · exact mul_right_cancel₀ hk.ne' (Real.exp_injective (hLr z ((h2 _).1 hz) _ (hm s hs)))

/-- **Retraction onto a superlevel set.**  The points outside move along lines to its boundary. -/
theorem exists_homotopy_onto_nonneg (hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r)
    (hc : ∀ c, IsCompact {x | c ≤ r x})
    (h0 : ∀ x, r x ≤ 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r x ≠ 0) :
    ∃ f : C(unitInterval × X, X), (∀ x, f (0, x) = x) ∧ (∀ x, 0 ≤ r (f (1, x))) ∧
      (∀ t x, 0 ≤ r x → f (t, x) = x) ∧ ∀ t x, r x ≤ 0 → r (f (t, x)) ≤ 0 := by
  classical
  obtain ⟨c, Λ, hΛ⟩ := exists_isLevelLines hr hc h0
  have hc0 := hΛ.pos
  let f : unitInterval × X → X := fun p => if r p.2 ≤ 0 then Λ p.2 ((1 - p.1) * r p.2) else p.2
  have hf : ∀ p, 0 ≤ r p.2 → f p = p.2 := fun p hp => by
    by_cases h : r p.2 ≤ 0
    · have h1 : r p.2 = 0 := le_antisymm h hp
      have h2 := hΛ.self p.2 (h1.trans_lt hc0)
      rw [h1] at h2
      show (if r p.2 ≤ 0 then Λ p.2 ((1 - p.1) * r p.2) else p.2) = p.2
      rw [if_pos h, h1, mul_zero, h2]
    · exact if_neg h
  have hneg : ∀ t : unitInterval, ∀ x, r x ≤ 0 → (1 - (t : ℝ)) * r x ≤ 0 := fun t x hx =>
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 t.2.2) hx
  have hrf : ∀ t x, r x ≤ 0 → r (f (t, x)) = (1 - t) * r x := fun t x hx => by
    rw [show f (t, x) = Λ x ((1 - t) * r x) from if_pos hx]
    exact hΛ.level x (hx.trans_lt hc0) _ ((hneg t x hx).trans_lt hc0)
  have hrc := hr.continuous
  have hcont : Continuous f := by
    have huniv : {p : unitInterval × X | r p.2 ≤ 0} ∪ {p | 0 ≤ r p.2} = univ :=
      eq_univ_of_forall fun p => le_total (r p.2) 0
    rw [← continuousOn_univ, ← huniv]
    refine ContinuousOn.union_of_isClosed ?_ (continuous_snd.continuousOn.congr hf)
      (isClosed_le (by fun_prop) continuous_const) (isClosed_le continuous_const (by fun_prop))
    refine (hΛ.contMDiffOn.continuousOn.comp (f := fun p : unitInterval × X =>
      (p.2, (1 - (p.1 : ℝ)) * r p.2)) (by fun_prop) fun p hp => ⟨?_, ?_⟩).congr
        fun p hp => if_pos hp
    · exact lt_of_le_of_lt hp hc0
    · exact (hneg p.1 p.2 hp).trans_lt hc0
  refine ⟨⟨f, hcont⟩, fun x => ?_, fun x => ?_, fun t x hx => hf (t, x) hx, fun t x hx => ?_⟩
  · rcases le_total (r x) 0 with h | h
    · show (if r x ≤ 0 then Λ x ((1 - (0 : ℝ)) * r x) else x) = x
      rw [if_pos h, sub_zero, one_mul, hΛ.self x (h.trans_lt hc0)]
    · exact hf (0, x) h
  · rcases le_total (r x) 0 with h | h
    · show 0 ≤ r (f (1, x))
      rw [hrf 1 x h]
      simp
    · show 0 ≤ r (f (1, x))
      rwa [hf (1, x) h]
  · show r (f (t, x)) ≤ 0
    rw [hrf t x hx]
    exact hneg t x hx

/-- **Pushing a manifold into a superlevel set.** -/
theorem exists_push_onto_pos (hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r)
    (hc : ∀ c, IsCompact {x | c ≤ r x})
    (h0 : ∀ x, r x ≤ 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r x ≠ 0) :
    ∃ Θ : ℝ → X → X,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × X => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ u x, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Θ u) x)) ∧
      (∀ u, Injective (Θ u)) ∧ range (Θ 1) = {x | 0 < r x} := by
  obtain ⟨k, hk, L, hLs, hLq, hLself, hLL⟩ := exists_expLines hr hc h0
  let q : X → ℝ := fun x => Real.exp (r x * k)
  have hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ q :=
    (Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)).contMDiff.comp hr
  have hq1 : ∀ x, 1 < q x ↔ 0 < r x := fun x => by
    rw [Real.one_lt_exp_iff]
    exact mul_pos_iff_of_pos_right hk
  -- a path of diffeomorphisms of the line from the identity to one that carries `0` to `1`
  obtain ⟨φ, hφ, hφd, hφ0, hφ1⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := 0) (b := 3 / 2) (α₀ := 1) (β₀ := 1) (α₁ := 1) (β₁ := 0) (by norm_num) one_pos one_pos
    (by norm_num)
  let m : ℝ → ℝ → ℝ := fun u s => s + Real.smoothTransition u * (φ s - s)
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => m p.1 p.2 :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hφ.comp contDiff_snd).sub contDiff_snd))
  have hmu : ∀ u, ContDiff ℝ ∞ (m u) := fun u => hm.comp (contDiff_const.prodMk contDiff_id)
  have hmd : ∀ u s, 0 < deriv (m u) s := fun u s => by
    have h1 : HasDerivAt (m u) (1 + Real.smoothTransition u * (deriv φ s - 1)) s :=
      (hasDerivAt_id s).add ((((hφ.differentiable (by simp)) s).hasDerivAt.sub
        (hasDerivAt_id s)).const_mul _)
    rw [h1.deriv]
    have h2 := Real.smoothTransition.nonneg u
    have h3 := Real.smoothTransition.le_one u
    nlinarith [hφd s, mul_nonneg h2 (hφd s).le]
  have hm1 : ∀ u s, 3 / 2 ≤ s → m u s = s := fun u s hs => by
    simp only [m, hφ1 s hs]
    ring
  have hm0 : ∀ u s, s ≤ 0 → m u s = 1 * s + Real.smoothTransition u := fun u s hs => by
    simp only [m, hφ0 s hs]
    ring
  let n : ℝ → ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ := fun u => SmoothReparam.diffeomorph (m u) (hmu u) (hmd u)
    (SmoothReparam.tendsto_atTop_of_eq_affine one_pos (β := 0) fun s hs => by
      rw [hm1 u s hs, one_mul, add_zero])
    (SmoothReparam.tendsto_atBot_of_eq_affine one_pos (hm0 u))
  have hmono : ∀ u, StrictMono (m u) := fun u => strictMono_of_deriv_pos (hmd u)
  have hnm : ∀ u s, (n u).symm (m u s) = s := fun u => (n u).symm_apply_apply
  have hmn : ∀ u s, m u ((n u).symm s) = s := fun u => (n u).apply_symm_apply
  have hm00 : ∀ u, m u 0 = Real.smoothTransition u := fun u => by
    rw [hm0 u 0 le_rfl, mul_zero, zero_add]
  have hm2 : ∀ u, m u 2 = 2 := fun u => hm1 u 2 (by norm_num)
  have hmI : ∀ u, ∀ s ∈ Ioo (0 : ℝ) 2, m u s ∈ Ioo (0 : ℝ) 2 := fun u s hs =>
    ⟨((Real.smoothTransition.nonneg u).trans_eq (hm00 u).symm).trans_lt (hmono u hs.1),
      (hmono u hs.2).trans_eq (hm2 u)⟩
  have hnI : ∀ u s, m u 0 < s → s < 2 → (n u).symm s ∈ Ioo (0 : ℝ) 2 := fun u s h1 h2 =>
    ⟨(hmono u).lt_iff_lt.1 ((hmn u s).symm ▸ h1),
      (hmono u).lt_iff_lt.1 (by rw [hmn, hm2]; exact h2)⟩
  have hn1 : ∀ u s, 3 / 2 ≤ s → (n u).symm s = s := fun u s hs => by
    conv_lhs => rw [← hm1 u s hs]
    exact hnm u s
  -- moving along the lines is smooth
  have hsm : ∀ (W : ℝ × X → ℝ) (p₀ : ℝ × X),
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ W p₀ →
      (q p₀.2 < 2 → W p₀ ∈ Ioo (0 : ℝ) 2) → (∀ p, 3 / 2 ≤ q p.2 → W p = q p.2) →
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun p => if q p.2 < 2 then L p.2 (W p) else p.2) p₀ := by
    intro W p₀ hW hI hW1
    have hqc : ContinuousAt (fun p : ℝ × X => q p.2) p₀ :=
      (hq.continuous.comp continuous_snd).continuousAt
    rcases lt_or_ge (q p₀.2) 2 with h | h
    · have h1 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ (fun a : X × ℝ => L a.1 a.2)
          (p₀.2, W p₀) := hLs.contMDiffAt <| prod_mem_nhds
            ((isOpen_lt hq.continuous continuous_const).mem_nhds h) (isOpen_Ioo.mem_nhds (hI h))
      refine (h1.comp p₀ (contMDiffAt_snd.prodMk hW)).congr_of_eventuallyEq ?_
      filter_upwards [hqc.eventually (gt_mem_nhds h)] with p hp
      rw [if_pos hp]
      rfl
    · refine (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E))).congr_of_eventuallyEq ?_
      filter_upwards [hqc.eventually (lt_mem_nhds ((by norm_num : (3 / 2 : ℝ) < 2).trans_le h))]
        with p hp
      split_ifs with h'
      · rw [hW1 p hp.le, hLself _ h']
      · rfl
  let Θ : ℝ → X → X := fun u z => if q z < 2 then L z (m u (q z)) else z
  let G : ℝ → X → X := fun u z => if q z < 2 then L z ((n u).symm (q z)) else z
  have hq0 : ∀ z, 0 < q z := fun z => Real.exp_pos _
  have hqΘ : ∀ u z, q (Θ u z) = m u (q z) := fun u z => by
    simp only [Θ]
    split_ifs with h
    · exact hLq z h _ (hmI u _ ⟨hq0 z, h⟩)
    · exact (hm1 u _ (by linarith)).symm
  have hGΘ : ∀ u z, G u (Θ u z) = z := fun u z => by
    simp only [G, hqΘ, hnm]
    by_cases h : q z < 2
    · have h1 := hmI u _ ⟨hq0 z, h⟩
      rw [if_pos h1.2, show Θ u z = L z (m u (q z)) from if_pos h, hLL z h _ h1 _ ⟨hq0 z, h⟩,
        hLself z h]
    · rw [hm1 u _ (by linarith), if_neg h, show Θ u z = z from if_neg h]
  have hΘ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × X => Θ p.1 p.2) := fun p =>
    hsm (fun p => m p.1 (q p.2)) p
      ((hm.contMDiff.comp (contMDiff_fst.prodMk_space (hq.comp contMDiff_snd))) p)
      (fun h => hmI _ _ ⟨hq0 _, h⟩) fun p hp => hm1 _ _ hp
  have hΘu : ∀ u, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Θ u) := fun u =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨Θ, hΘ, fun x => ?_, fun u x => bijective_mfderiv_of_injective
    (Skein.injective_mfderiv_of_leftInverse ((hΘu u).mdifferentiable (by simp) x) (g := G u) ?_
      (hGΘ u)), fun u => LeftInverse.injective (hGΘ u), ?_⟩
  · simp only [Θ, m, Real.smoothTransition.zero, zero_mul, add_zero]
    split_ifs with h
    · exact hLself x h
    · rfl
  · have h1 := hsm (fun p => (n u).symm (q p.2)) ((0 : ℝ), Θ u x)
      ((((n u).symm.contMDiff.comp (hq.comp contMDiff_snd))) _)
      (fun h => hnI u _ (by rw [hqΘ]; exact hmono u (hq0 x)) h) fun p hp => hn1 u _ hp
    exact (h1.comp (Θ u x) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  · have h10 : m 1 0 = 1 := by rw [hm00, Real.smoothTransition.one]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩
      refine (hq1 _).1 ?_
      rw [hqΘ]
      exact h10.symm.trans_lt (hmono 1 (hq0 x))
    · by_cases h : q y < 2
      · have h1 := hnI 1 (q y) (by rw [h10]; exact (hq1 y).2 hy) h
        refine ⟨L y ((n 1).symm (q y)), ?_⟩
        have h2 : q (L y _) = _ := hLq y h _ h1
        simp only [Θ, h2, hmn]
        rw [if_pos h1.2, hLL y h _ h1 _ ⟨hq0 y, h⟩, hLself y h]
      · exact ⟨y, if_neg h⟩

end Manifold
