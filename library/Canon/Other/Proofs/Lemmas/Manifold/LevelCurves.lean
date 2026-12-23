import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Regular.Pair
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldBoundary
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents

/-!
# Curves cut out by two functions

A compact part of the common zeros of two smooth functions on a 3-manifold with independent
differentials, cut by a third function that is transversal to them, is a one-manifold with
boundary: finitely many circles and arcs.

## Main results

* `Canon.exists_tripleChart`
* `Canon.OneManifoldBoundary.exists_hasEulerChar`
* `Canon.oneManifoldBoundary_pairLevel`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

/-- A compact one-manifold with boundary has an Euler characteristic, which is zero when it has
no end. -/
theorem OneManifoldBoundary.exists_hasEulerChar {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [CompactSpace Z] {φ : Z → ℝ} (hZ : OneManifoldBoundary φ) :
    ∃ χ, HasEulerChar Z χ ∧ ((∀ x, 0 < φ x) → χ = 0) := by
  classical
  have : ∀ x : Z, ∃ χ, HasEulerChar (connectedComponent x) χ ∧
      ((∀ y ∈ connectedComponent x, 0 < φ y) → χ = 0) ∧ χ ≤ 1 := fun x => by
    rcases hZ.arc_or_circle x with ⟨e, he⟩ | ⟨⟨ψ⟩, -⟩
    · have : ContractibleSpace (Icc (0 : ℝ) 1) :=
        (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
      refine ⟨1, hasEulerChar_of_contractible.of_homeomorph e, fun h => ?_, le_rfl⟩
      exact absurd ((he ⟨0, by simp⟩).2 (Or.inl rfl)) (h _ (e ⟨0, by simp⟩).2).ne'
    · exact ⟨0, hasEulerChar_circle.of_homeomorph ψ.symm, fun _ => rfl, zero_le_one⟩
  obtain ⟨χ, hχ, -⟩ := exists_hasEulerChar_of_components hZ.finite_components (fun _ => 1)
    fun x => by obtain ⟨a, ha, -, hle⟩ := this x; exact ⟨a, ha, hle⟩
  refine ⟨χ, hχ, fun h => ?_⟩
  have hsum := hasEulerChar_of_components hZ.finite_components (fun _ => 0) fun x => by
    obtain ⟨a, ha, h0, -⟩ := this x
    exact h0 (fun y _ => h y) ▸ ha
  simpa using hχ.unique hsum

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {g₁ g₂ f : N → ℝ}

/-- Where the differentials of three functions are independent, the functions are the coordinates
of a chart. -/
theorem exists_tripleChart (h₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g₁)
    (h₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g₂) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {x : N}
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((g₁ y, g₂ y), f y)) x)) :
    ∃ e : OpenPartialHomeomorph N ((ℝ × ℝ) × ℝ),
      x ∈ e.source ∧ ∀ y ∈ e.source, e y = ((g₁ y, g₂ y), f y) := by
  have hbij : Bijective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((g₁ y, g₂ y), f y)) x) := by
    let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (ℝ × ℝ) × ℝ :=
      (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((g₁ y, g₂ y), f y)) x).toLinearMap
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D) (by simp)).2 hs, hs⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    ((h₁.prodMk_space h₂).prodMk_space hf).contMDiffOn (mem_univ x) hbij
  exact ⟨Φ.toOpenPartialHomeomorph, hxΦ, fun y hy => (hΦ hy).symm⟩

/-- A compact part of the common zeros of two independent functions where a third, transversal to
them, is not negative, is a one-manifold with boundary. -/
theorem oneManifoldBoundary_pairLevel (h₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g₁)
    (h₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g₂) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {O : Set N}
    (hO : IsOpen O) {C : Set N} (hC : C = {x | x ∈ O ∧ g₁ x = 0 ∧ g₂ x = 0 ∧ 0 ≤ f x})
    (hreg : ∀ x ∈ C, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (g₁ y, g₂ y)) x))
    (hregf : ∀ x ∈ C, f x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((g₁ y, g₂ y), f y)) x)) :
    OneManifoldBoundary fun x : C => f x := by
  subst hC
  have key : ∀ (e : OpenPartialHomeomorph N ((ℝ × ℝ) × ℝ)) (x : N), x ∈ e.source →
      (∀ y ∈ e.source, (e y).1 = (g₁ y, g₂ y)) → g₁ x = 0 → g₂ x = 0 → x ∈ O →
      ∃ r > (0 : ℝ), ∀ t, |t - (e x).2| ≤ r → ((0, 0), t) ∈ e.target ∧
        g₁ (e.symm ((0, 0), t)) = 0 ∧ g₂ (e.symm ((0, 0), t)) = 0 ∧
        e.symm ((0, 0), t) ∈ O ∧ (0 < f x → 0 < f (e.symm ((0, 0), t))) := by
    intro e x hxe he h1 h2 hxO
    have hev : ∀ᶠ t in 𝓝 (e x).2, ((0, 0), t) ∈ e.target ∧ e.symm ((0, 0), t) ∈ O ∧
        (0 < f x → 0 < f (e.symm ((0, 0), t))) := by
      have hpt : (((0 : ℝ), (0 : ℝ)), (e x).2) = e x :=
        Prod.ext (by rw [he x hxe, h1, h2]) rfl
      have hline : Tendsto (fun t : ℝ => (((0 : ℝ), (0 : ℝ)), t)) (𝓝 (e x).2) (𝓝 (e x)) := by
        have := ((continuous_const (y := ((0 : ℝ), (0 : ℝ)))).prodMk continuous_id).tendsto (e x).2
        simpa [hpt] using this
      have hsymm : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
        simpa [e.left_inv hxe] using (e.symm.continuousAt (e.map_source hxe)).tendsto
      refine (hline.eventually (e.open_target.mem_nhds (e.map_source hxe))).and
        (((hsymm.comp hline).eventually (hO.mem_nhds hxO)).and ?_)
      by_cases hfx : 0 < f x
      · exact ((hsymm.comp hline).eventually
          ((isOpen_lt continuous_const hf.continuous).mem_nhds hfx)).mono fun t ht _ => ht
      · exact Eventually.of_forall fun t h => absurd h hfx
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨r / 2, half_pos hr, fun t ht => ?_⟩
    obtain ⟨ht1, ht2, ht3⟩ := hball (y := t) (by rw [Real.dist_eq]; linarith)
    have := (he _ (e.map_target ht1)).symm.trans (by rw [e.right_inv ht1])
    exact ⟨ht1, congrArg Prod.fst this, congrArg Prod.snd this, ht2, ht3⟩
  refine ⟨hf.continuous.comp continuous_subtype_val, fun x => x.2.2.2.2, fun x hx => ?_,
    fun x hx => ?_⟩
  · obtain ⟨e, hxe, he⟩ := exists_regularPairChart h₁ h₂ (hreg x.1 x.2)
    obtain ⟨r, hr, hseg⟩ := key e x.1 hxe he x.2.2.1 x.2.2.2.1 x.2.1
    classical
    have hm : ∀ t ∈ Icc (-1 : ℝ) 1, |(e x.1).2 + r * t - (e x.1).2| ≤ r := fun t ht => by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (abs_le.2 ⟨ht.1, ht.2⟩)
    let g : ℝ → {x | x ∈ O ∧ g₁ x = 0 ∧ g₂ x = 0 ∧ 0 ≤ f x} := fun t =>
      if h : t ∈ Icc (-1 : ℝ) 1 then ⟨e.symm ((0, 0), (e x.1).2 + r * t),
        let h' := hseg _ (hm t h); ⟨h'.2.2.2.1, h'.2.1, h'.2.2.1, (h'.2.2.2.2 hx).le⟩⟩ else x
    have hg : ∀ t ∈ Icc (-1 : ℝ) 1, (g t : N) = e.symm ((0, 0), (e x.1).2 + r * t) :=
      fun t ht => by simp only [g, dif_pos ht]
    refine ⟨g, ?_, fun s hs t ht hst => ?_, ?_, ?_, fun t ht => ?_⟩
    · refine IsInducing.subtypeVal.continuousOn_iff.2 ((e.continuousOn_symm.comp
        (by fun_prop) fun t ht => (hseg _ (hm t ht)).1).congr hg)
    · have := congrArg Prod.snd (e.symm.injOn (hseg _ (hm s hs)).1 (hseg _ (hm t ht)).1
        ((hg s hs).symm.trans ((congrArg Subtype.val hst).trans (hg t ht))))
      exact mul_left_cancel₀ hr.ne' (add_left_cancel this)
    · refine Subtype.ext ((hg 0 (by simp)).trans ?_)
      rw [mul_zero, add_zero, show (((0 : ℝ), (0 : ℝ)), (e x.1).2) = e x.1 from
        Prod.ext (by rw [he x.1 hxe, x.2.2.1, x.2.2.2.1]) rfl, e.left_inv hxe]
    · rw [show g '' Ioo (-1) 1 = Subtype.val ⁻¹' (e.source ∩
        (fun y => ((e y).2 - (e x.1).2) / r) ⁻¹' Ioo (-1) 1) from ?_]
      · refine (ContinuousOn.isOpen_inter_preimage ?_ e.open_source isOpen_Ioo).preimage
          continuous_subtype_val
        exact ((continuous_snd.comp_continuousOn e.continuousOn).sub continuousOn_const).div_const _
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [mem_preimage, hg t (Ioo_subset_Icc_self ht)]
        refine ⟨e.map_target (hseg _ (hm t (Ioo_subset_Icc_self ht))).1, ?_⟩
        rw [mem_preimage, e.right_inv (hseg _ (hm t (Ioo_subset_Icc_self ht))).1]
        simpa [hr.ne'] using ht
      · rintro ⟨hye, hy⟩
        refine ⟨_, hy, Subtype.ext ((hg _ (Ioo_subset_Icc_self hy)).trans ?_)⟩
        rw [show (e x.1).2 + r * (((e y.1).2 - (e x.1).2) / r) = (e y.1).2 by field_simp; ring,
          show (((0 : ℝ), (0 : ℝ)), (e y.1).2) = e y.1 from
            Prod.ext (by rw [he y.1 hye, y.2.2.1, y.2.2.2.1]) rfl, e.left_inv hye]
    · rw [hg t (Ioo_subset_Icc_self ht)]
      exact (hseg _ (hm t (Ioo_subset_Icc_self ht))).2.2.2.2 hx
  · obtain ⟨e, hxe, he⟩ := exists_tripleChart h₁ h₂ hf (hregf x.1 x.2 hx)
    obtain ⟨r, hr, hseg⟩ := key e x.1 hxe (fun y hy => by rw [he y hy]) x.2.2.1 x.2.2.2.1 x.2.1
    classical
    have he2 : (e x.1).2 = 0 := by rw [he x.1 hxe]; exact hx
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, |r * t - (e x.1).2| ≤ r := fun t ht => by
      rw [he2, sub_zero, abs_of_nonneg (mul_nonneg hr.le ht.1)]
      exact mul_le_of_le_one_right hr.le ht.2
    have hfe : ∀ t ∈ Icc (0 : ℝ) 1, f (e.symm ((0, 0), r * t)) = r * t := fun t ht => by
      have h' := (hseg _ (hm t ht)).1
      exact congrArg Prod.snd ((he _ (e.map_target h')).symm.trans (e.right_inv h'))
    let g : ℝ → {x | x ∈ O ∧ g₁ x = 0 ∧ g₂ x = 0 ∧ 0 ≤ f x} := fun t =>
      if h : t ∈ Icc (0 : ℝ) 1 then ⟨e.symm ((0, 0), r * t),
        let h' := hseg _ (hm t h); ⟨h'.2.2.2.1, h'.2.1, h'.2.2.1,
          (hfe t h).symm ▸ mul_nonneg hr.le h.1⟩⟩ else x
    have hg : ∀ t ∈ Icc (0 : ℝ) 1, (g t : N) = e.symm ((0, 0), r * t) := fun t ht => by
      simp only [g, dif_pos ht]
    refine ⟨g, ?_, fun s hs t ht hst => ?_, ?_, ?_, fun t ht => ?_⟩
    · refine IsInducing.subtypeVal.continuousOn_iff.2 ((e.continuousOn_symm.comp
        (by fun_prop) fun t ht => (hseg _ (hm t ht)).1).congr hg)
    · have := congrArg Prod.snd (e.symm.injOn (hseg _ (hm s hs)).1 (hseg _ (hm t ht)).1
        ((hg s hs).symm.trans ((congrArg Subtype.val hst).trans (hg t ht))))
      exact mul_left_cancel₀ hr.ne' this
    · refine Subtype.ext ((hg 0 (by simp)).trans ?_)
      rw [mul_zero, show (((0 : ℝ), (0 : ℝ)), (0 : ℝ)) = e x.1 by
        rw [he x.1 hxe, x.2.2.1, x.2.2.2.1, show f x.1 = 0 from hx], e.left_inv hxe]
    · rw [show g '' Ico 0 1 = Subtype.val ⁻¹' (e.source ∩ f ⁻¹' Iio r) from ?_]
      · exact (e.open_source.inter (isOpen_Iio.preimage hf.continuous)).preimage
          continuous_subtype_val
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [mem_preimage, hg t (Ico_subset_Icc_self ht)]
        refine ⟨e.map_target (hseg _ (hm t (Ico_subset_Icc_self ht))).1, ?_⟩
        rw [mem_preimage, hfe t (Ico_subset_Icc_self ht), mem_Iio]
        exact mul_lt_of_lt_one_right hr ht.2
      · rintro ⟨hye, hy : f y.1 < r⟩
        have ht : f y.1 / r ∈ Ico (0 : ℝ) 1 :=
          ⟨div_nonneg y.2.2.2.2 hr.le, (div_lt_one hr).2 hy⟩
        refine ⟨_, ht, Subtype.ext ((hg _ (Ico_subset_Icc_self ht)).trans ?_)⟩
        rw [mul_div_cancel₀ _ hr.ne', show (((0 : ℝ), (0 : ℝ)), f y.1) = e y.1 by
          rw [he y.1 hye, y.2.2.1, y.2.2.2.1], e.left_inv hye]
    · show 0 < f (g t).1
      rw [hg t (Ioc_subset_Icc_self ht), hfe t (Ioc_subset_Icc_self ht)]
      exact mul_pos hr ht.1

end Canon

end
