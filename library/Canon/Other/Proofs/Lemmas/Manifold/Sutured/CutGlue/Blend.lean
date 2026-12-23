import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# Blends of two functions with one sign on a level

If two functions have one sign on a level of a third and both cross it transversally at their
zeros, then near the level every combination of them, weighted by a function of the third with
values in the unit interval, crosses the nearby levels transversally at its zeros.

## Main results

* `Canon.Sutured.exists_pos_forall_surjective_blend`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- Where a pair is submersive its two differentials take any two values at once. -/
theorem exists_mvfderiv_eq_of_surjective {f g : N → ℝ} {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x)) (a b : ℝ) :
    ∃ v, mvfderiv (𝓡 3) f x v = a ∧ mvfderiv (𝓡 3) g x v = b := by
  obtain ⟨v, hv⟩ := h (a, b)
  have e := (mfderiv_pair_apply hf hg v).symm.trans hv
  exact ⟨v, congrArg Prod.fst e, congrArg Prod.snd e⟩

variable [T2Space N]

/-- Near a compact part of a level of `f` the blends of two functions with one sign there and
transversal zeros cross the levels transversally at their zeros. -/
theorem exists_pos_forall_surjective_blend {f a b : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b) {K : Set N}
    (hK : IsCompact K) (hzero : ∀ x, f x = 0 → (a x = 0 ↔ b x = 0))
    (hpos : ∀ x, f x = 0 → (0 < a x ↔ 0 < b x))
    (hra : ∀ x ∈ K, f x = 0 → a x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, a y)) x))
    (hrb : ∀ x ∈ K, f x = 0 → b x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, b y)) x)) :
    ∃ η > (0 : ℝ), ∀ x ∈ K, |f x| ≤ η → ∀ l : ℝ → ℝ, ContDiff ℝ ∞ l →
      (∀ t, l t ∈ Icc (0 : ℝ) 1) → (1 - l (f x)) * a x + l (f x) * b x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (f y, (1 - l (f y)) * a y + l (f y) * b y)) x) := by
  have hd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g y := fun hg y => (hg y).mdifferentiableAt (by simp)
  set T : Set N := {x | ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * a x + s * b x = 0 →
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0 ∧ ∃ v, mvfderiv (𝓡 3) f x v = 0 ∧
      0 < (1 - s) * mvfderiv (𝓡 3) a x v + s * mvfderiv (𝓡 3) b x v}
  have hmix : ∀ {p q s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 0 < p → 0 < q → 0 < (1 - s) * p + s * q :=
    fun {p q s} hs hp hq => by
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa using hp
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) hp.le) (mul_pos hs0 hq)
  have hnear : ∀ x ∈ K, f x = 0 → T ∈ 𝓝 x := fun x hxK hx => by
    rcases lt_trichotomy (a x) 0 with hneg | h0 | hpos'
    · have hbneg : b x < 0 := lt_of_le_of_ne (not_lt.1 fun h => hneg.not_gt ((hpos x hx).2 h))
        fun h => hneg.ne ((hzero x hx).2 h)
      filter_upwards [ha.continuous.continuousAt.eventually (gt_mem_nhds hneg),
        hb.continuous.continuousAt.eventually (gt_mem_nhds hbneg)] with y h1 h2 s hs h
      have := hmix hs (neg_pos.2 h1) (neg_pos.2 h2)
      linarith
    · have hb0 : b x = 0 := (hzero x hx).1 h0
      obtain ⟨Y, C, V, hY, hC, hYC, hV, hxV, -, hYV⟩ := exists_field_mfderiv_eq isOpen_univ
        (hf.prodMk_space ha).contMDiffOn (isCompact_singleton (x := x)) (subset_univ _)
        (fun y hy => hy ▸ hra x hxK hx h0) ((0 : ℝ), (1 : ℝ))
      obtain ⟨Y', C', V', hY', hC', hYC', hV', hxV', -, hYV'⟩ := exists_field_mfderiv_eq
        isOpen_univ (hf.prodMk_space hb).contMDiffOn (isCompact_singleton (x := x)) (subset_univ _)
        (fun y hy => hy ▸ hrb x hxK hx hb0) ((0 : ℝ), (1 : ℝ))
      have hval : ∀ {g : N → ℝ} {Z : (y : N) → TangentSpace (𝓡 3) y},
          ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ y, mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
            (fun z => (f z, g z)) y (Z y) = ((0 : ℝ), (1 : ℝ)) →
          mvfderiv (𝓡 3) f y (Z y) = 0 ∧ mvfderiv (𝓡 3) g y (Z y) = 1 := fun {g Z} hg y h =>
        have e := (mfderiv_pair_apply (hd hf y) (hd hg y) (Z y)).symm.trans h
        ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
      have hx' := hxV (mem_singleton x)
      have hx'' := hxV' (mem_singleton x)
      have hdb : 0 ≤ mvfderiv (𝓡 3) b x (Y x) :=
        mfderiv_nonneg_of_signs hf ha hb hY hC hYC hV hx' hYV
          (fun y hy h => ((hpos y (hy.trans hx)).1 h).le) h0 hb0
      have hda : 0 ≤ mvfderiv (𝓡 3) a x (Y' x) :=
        mfderiv_nonneg_of_signs hf hb ha hY' hC' hYC' hV' hx'' hYV'
          (fun y hy h => ((hpos y (hy.trans hx)).2 h).le) hb0 h0
      have hc : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
          ContinuousAt (fun y => mvfderiv (𝓡 3) g y (Y y) + mvfderiv (𝓡 3) g y (Y' y)) x :=
        fun hg => ((continuousOn_mfderiv_apply isOpen_univ hg.contMDiffOn
          hY.contMDiffOn).continuousAt univ_mem).add
          ((continuousOn_mfderiv_apply isOpen_univ hg.contMDiffOn
          hY'.contMDiffOn).continuousAt univ_mem)
      have hax : 0 < mvfderiv (𝓡 3) a x (Y x) + mvfderiv (𝓡 3) a x (Y' x) :=
        add_pos_of_pos_of_nonneg (by rw [(hval ha x (hYV x hx')).2]; exact one_pos) hda
      have hbx : 0 < mvfderiv (𝓡 3) b x (Y x) + mvfderiv (𝓡 3) b x (Y' x) :=
        add_pos_of_nonneg_of_pos hdb (by rw [(hval hb x (hYV' x hx'')).2]; exact one_pos)
      have hfx : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0 := fun h => by
        obtain ⟨u, hu, -⟩ :=
          exists_mvfderiv_eq_of_surjective (hd hf x) (hd ha x) (hra x hxK hx h0) 1 0
        exact (one_ne_zero : (1 : ℝ) ≠ 0) (hu.symm.trans (DFunLike.congr_fun h u))
      filter_upwards [(hc ha).eventually (lt_mem_nhds hax), (hc hb).eventually (lt_mem_nhds hbx),
        hV.mem_nhds hx', hV'.mem_nhds hx'', eventually_mfderiv_ne_zero hf hfx]
        with y hay hby hyV hyV' hyf s hs _
      refine ⟨hyf, Y y + Y' y, ?_, ?_⟩
      · rw [map_add, (hval ha y (hYV y hyV)).1, (hval hb y (hYV' y hyV')).1, add_zero]
      · rw [map_add, map_add]
        exact hmix hs hay hby
    · filter_upwards [ha.continuous.continuousAt.eventually (lt_mem_nhds hpos'),
        hb.continuous.continuousAt.eventually (lt_mem_nhds ((hpos x hx).1 hpos'))]
        with y h1 h2 s hs h
      exact absurd h (hmix hs h1 h2).ne'
  obtain ⟨η, hη, hlow⟩ : ∃ η > (0 : ℝ), ∀ x ∈ K, |f x| ≤ η → x ∈ interior T := by
    rcases (K \ interior T).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx _ => by_contra fun h => (he.le ⟨hx, h⟩ : x ∈ (∅ : Set N))⟩
    obtain ⟨z, hz, hmin⟩ := (hK.diff isOpen_interior).exists_isMinOn hne
      hf.continuous.abs.continuousOn
    have hz0 : 0 < |f z| := abs_pos.2 fun h =>
      hz.2 (mem_interior_iff_mem_nhds.2 (hnear z hz.1 h))
    refine ⟨|f z| / 2, half_pos hz0, fun x hx hxf => by_contra fun h => ?_⟩
    have : |f z| ≤ |f x| := hmin ⟨hx, h⟩
    linarith
  refine ⟨η, hη, fun x hxK hxf l hl hl01 h0 => ?_⟩
  obtain ⟨hne, v, hv, hv'⟩ := interior_subset (hlow x hxK hxf) (l (f x)) (hl01 _) h0
  have hlf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => l (f y) := hl.contMDiff.comp hf
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (1 - l (f y)) * a y + l (f y) * b y :=
    ((contMDiff_const.sub hlf).mul ha).add (hlf.mul hb)
  refine surjective_mfderiv_pair (hd hf x) (hd hg x) hne (v := v) hv ?_
  obtain ⟨c, hc0, -, hc⟩ := exists_curve_hasDerivAt x v
  have hl' : HasDerivAt ((fun y => l (f y)) ∘ c) 0 0 := by
    have h := ((hl.differentiable (by simp)).differentiableAt.hasDerivAt).comp (0 : ℝ)
      (hc f (hd hf x))
    refine h.congr_deriv ?_
    show _ * mvfderiv (𝓡 3) f x v = 0
    rw [hv, mul_zero]
  have h := ((hl'.const_sub 1).mul (hc a (hd ha x))).add (hl'.mul (hc b (hd hb x)))
  show mvfderiv (𝓡 3) (fun y => (1 - l (f y)) * a y + l (f y) * b y) x v ≠ 0
  rw [show mvfderiv (𝓡 3) (fun y => (1 - l (f y)) * a y + l (f y) * b y) x v = _ from
    (hc _ (hd hg x)).unique h]
  simp only [comp_apply, hc0, neg_zero, zero_mul, zero_add]
  exact hv'.ne'

end Canon.Sutured

end
