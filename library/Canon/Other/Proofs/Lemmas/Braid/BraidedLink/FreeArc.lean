import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Twist
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode

/-!
# Free arcs

On each component of a braided link in general position a short interval of parameters meets no
double point. A change of parameter makes it a free arc around parameter zero.
-/

noncomputable section

open scoped ContDiff Topology
open Real Set Filter Function

namespace Canon.BraidTwist

open SpatialFramedLink

/-- A change of parameter of one component that gives it a free arc, whose shadow avoids a given
closed set if the shadow of the component does not lie in it. -/
theorem exists_hasFreeArc {F : SpatialFramedLink} (hb : F.toLink.IsBraided)
    (hg : F.toLink.IsGeneric) (i : Fin F.numComponents) {A : Set (ℝ × ℝ)} (hA : IsClosed A)
    (hiA : ∃ t, F.toLink.shadow i t ∉ A) :
    ∃ (H : CircleReparam) (h : FitsAt F i (fun t => F.curve i (H.toFun t))
      (fun t => F.framing i (H.toFun t))),
      F.IsIsotopicVia (replace h) (Equiv.refl _) ∧ (replace h).toLink.IsBraided ∧
        HasFreeArc (replace h).toLink i ∧
        ∀ (t : ℝ) (k : ℤ), |t - k| ≤ 2 / 5 → F.toLink.shadow i (H.toFun t) ∉ A := by
  set S : Set ℝ := {t | t ∈ Ico (0 : ℝ) 1 ∧ F.toLink.IsDoublePoint (i, t)} with hS
  have hSfin : S.Finite := (hg.finite_doublePoints.preimage
    (f := fun t : ℝ => (i, t)) (Prod.mk_right_injective i).injOn).subset fun t ht => ht
  set V := Ioo (0 : ℝ) 1 ∩ F.toLink.shadow i ⁻¹' Aᶜ
  have hVo : IsOpen V := isOpen_Ioo.inter (hA.isOpen_compl.preimage
    ((contDiff_coord (F.smooth i) 0).continuous.prodMk (contDiff_coord (F.smooth i) 1).continuous))
  have hVinf : V.Infinite := by
    obtain ⟨t, ht⟩ := hiA
    rw [← Int.fract_add_floor t, F.toLink.shadow_add_int] at ht
    obtain ⟨c, hc, hc'⟩ := mem_closure_iff.1
      (show Int.fract t ∈ closure (Ioo (0 : ℝ) 1) by
        rw [closure_Ioo zero_ne_one]; exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
      _ (hA.isOpen_compl.preimage ((contDiff_coord (F.smooth i) 0).continuous.prodMk
        (contDiff_coord (F.smooth i) 1).continuous)) ht
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hVo.mem_nhds ⟨hc', hc⟩)
    exact (Ioo_infinite (hab.1.trans hab.2)).mono hsub
  obtain ⟨m, hm, hmS⟩ := (hVinf.sdiff hSfin).nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hVo.sdiff hSfin.isClosed) m ⟨hm, hmS⟩
  set η : ℝ → ℝ := fun t => axisCross (fun u => F.curve i (u + m)) (coord (F.curve i) 0 t)
    (coord (F.curve i) 1 t) with hη
  have hx := contDiff_coord (F.smooth i) 0
  have hy := contDiff_coord (F.smooth i) 1
  have hηs : ContDiff ℝ ∞ η := (contDiff_const.mul hy).sub (contDiff_const.mul hx)
  have hηm : 0 < deriv η m := by
    have hd : deriv η m = coord (F.curve i) 0 m * deriv (coord (F.curve i) 1) m -
        coord (F.curve i) 1 m * deriv (coord (F.curve i) 0) m := by
      refine ((((hy.differentiable (by simp) m).hasDerivAt.const_mul _).sub
        ((hx.differentiable (by simp) m).hasDerivAt.const_mul _)).congr_deriv ?_).deriv
      simp [coord]
    rw [hd]
    exact cross_pos hb i m
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff.1
    ((hηs.continuous_deriv (by simp)).continuousAt.eventually (lt_mem_nhds hηm))
  set b := min 1 (min r r') with hb_def
  have hb0 : 0 < b := lt_min one_pos (lt_min hr hr')
  set H := (CapMoves.squeeze b hb0 (min_le_left _ _)).trans (CircleReparam.shift m) with hH
  have hwin : ∀ τ : ℝ, |τ| ≤ 2 / 5 → H.toFun τ = b * τ + m ∧ dist (b * τ + m) m < min r r' :=
    fun τ hτ => by
      refine ⟨by simp [hH, CircleReparam.trans, CircleReparam.shift,
        CapMoves.squeeze_apply hb0 (min_le_left _ _) hτ], ?_⟩
      have h : b * |τ| ≤ b * (2 / 5) := mul_le_mul_of_nonneg_left hτ hb0.le
      rw [Real.dist_eq, add_sub_cancel_right, abs_mul, abs_of_pos hb0]
      linarith [min_le_right (1 : ℝ) (min r r')]
  have hfit : FitsAt F i (fun t => F.curve i (H.toFun t)) fun t => F.framing i (H.toFun t) :=
    { smooth := (F.smooth i).comp H.smooth
      periodic := fun t => by simp [H.map_add_one, F.periodic i (H.toFun t)]
      deriv_ne_zero := F.toLink.deriv_comp_circleReparam_ne_zero i H
      eq_imp := fun s t e => F.toLink.exists_int_of_comp_circleReparam_eq i H e
      ne_curve := fun j hj s t e => hj (F.eq_imp i j _ t e).1.symm
      isFraming := (F.isFraming i).comp H.smooth
        (fun t => ⟨1, by simp [H.map_add_one]⟩) (F.smooth i) }
  have hsh : ∀ (j : Fin F.numComponents) (s : ℝ),
      (replace hfit).toLink.shadow j s =
        F.toLink.shadow j (if j = i then H.toFun s else s) := fun j s => by
    rcases eq_or_ne j i with rfl | hj <;> simp [Link.shadow, replace, *]
  refine ⟨H, hfit, ⟨.refl, fun j => if j = i then H.symm else .id,
    fun j t => ?_, fun j => ?_⟩, fun j t => ?_, ⟨fun j s t k hk e => ?_, ?_⟩, fun t k hk => ?_⟩
  · show F.curve j t = update F.curve i _ j _
    rcases eq_or_ne j i with rfl | hj
    · simp [CircleReparam.symm, CircleReparam.toFun_symm]
    · simp [hj, CircleReparam.id]
  · show AreFramingsHomotopic (fun t => update F.curve i _ j _)
      (fun t => fderiv ℝ (fun x => x) (F.curve j t) (F.framing j t))
      fun t => update F.framing i _ j _
    simp only [fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq]
    rcases eq_or_ne j i with rfl | hj
    · simpa [replace, CircleReparam.symm, CircleReparam.toFun_symm] using
        (F.isFraming j).homotopic_refl
    · simpa [replace, hj, CircleReparam.id] using (F.isFraming j).homotopic_refl
  · change Fin F.numComponents at j
    rcases eq_or_ne j i with rfl | hj
    · have hd : deriv ((replace hfit).toLink.shadow j) t =
          deriv H.toFun t • deriv (F.toLink.shadow j) (H.toFun t) := by
        have e : (replace hfit).toLink.shadow j = F.toLink.shadow j ∘ H.toFun :=
          funext fun s => by simp [hsh]
        have hd' : DifferentiableAt ℝ (F.toLink.shadow j) (H.toFun t) :=
          (hx.prodMk hy).differentiable (by simp) _
        rw [e]
        exact (hd'.hasDerivAt.scomp t (H.differentiable t).hasDerivAt).deriv
      rw [hd, hsh, if_pos rfl]
      simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h := mul_pos (H.deriv_pos t) (hb j (H.toFun t))
      simp only [Link.planeCross] at h
      linarith
    · have e : (replace hfit).toLink.shadow j = F.toLink.shadow j :=
        funext fun s => by simp [hsh, hj]
      rw [e]
      exact hb j t
  · change Fin F.numComponents at j
    obtain ⟨e1, hd⟩ := hwin (t - k) hk
    have hmem := hball (lt_of_lt_of_le hd (min_le_left _ _))
    rw [← e1] at hmem
    have hper : H.toFun t = H.toFun (t - k) + k := by
      rw [← H.map_add_int, sub_add_cancel]
    rw [hsh, hsh, if_pos rfl, hper, F.toLink.shadow_add_int] at e
    set s' := if j = i then H.toFun s else s with hs'
    by_contra hne
    refine hmem.2 ⟨⟨hmem.1.1.1.le, hmem.1.1.2⟩, (j, Int.fract s'),
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun hq => hne ?_, ?_⟩
    · obtain ⟨hji, l, hl⟩ := hq
      change j = i at hji
      subst hji
      refine ⟨rfl, ⌊s'⌋ - l - k, H.strictMono.injective ?_⟩
      change H.toFun (t - k) = Int.fract s' + l at hl
      rw [Int.fract, hs', if_pos rfl] at hl
      rw [H.map_add_int, hper, hs', if_pos rfl]
      push_cast
      linarith
    · change F.toLink.shadow j (Int.fract s') = _
      rw [← F.toLink.shadow_add_int j (Int.fract s') ⌊s'⌋, Int.fract_add_floor]
      exact e
  · have hmono : StrictMonoOn η (Ioo (m - min r r') (m + min r r')) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hηs.continuous.continuousOn fun u hu => ?_
      rw [interior_Ioo] at hu
      refine hball' ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2, min_le_right r r']
    intro s hs t ht hst
    have hval : ∀ τ ∈ Icc (-(2 / 5 : ℝ)) (2 / 5),
        Link.planeCross ((replace hfit).toLink.shadow i 0) ((replace hfit).toLink.shadow i τ) =
          η (b * τ + m) ∧ b * τ + m ∈ Ioo (m - min r r') (m + min r r') := fun τ hτ => by
      obtain ⟨e1, hd⟩ := hwin τ (abs_le.2 hτ)
      obtain ⟨e0, -⟩ := hwin 0 (by norm_num)
      rw [hsh, hsh, if_pos rfl, if_pos rfl, e0, e1]
      rw [Real.dist_eq, abs_lt] at hd
      exact ⟨by simp [hη, axisCross, coord, Link.planeCross, Link.shadow],
        by linarith, by linarith⟩
    simp only [(hval s hs).1, (hval t ht).1]
    exact hmono (hval s hs).2 (hval t ht).2 (by nlinarith)
  · obtain ⟨e1, hd⟩ := hwin (t - k) hk
    have hmem := hball (lt_of_lt_of_le hd (min_le_left _ _))
    rw [← e1] at hmem
    rw [show H.toFun t = H.toFun (t - k) + k by rw [← H.map_add_int, sub_add_cancel],
      F.toLink.shadow_add_int]
    exact hmem.1.2

end Canon.BraidTwist
