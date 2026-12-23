import Canon.Other.Proofs.Lemmas.Manifold.Tube.Retraction
import Canon.Other.Proofs.Knot.ExteriorMeridian

/-!
# The collar of the exterior of a tube

The exterior of a tube has an open collar of its boundary torus, and pushing along the collar
gives an embedding of the exterior in itself, homotopic to the identity, that misses the part of
the collar below height one.

## Main results

* `Canon.IsTube.exists_collar`
-/

noncomputable section

open Topology Set

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X] {τ : SolidTorus → X}

/-- The height `t` pushed outwards by `u`: heights from two on stay, zero goes to `u`. -/
private def pushHeight (u t : ℝ) : ℝ := t + u * max 0 ((2 - t) / 2)

/-- The exterior of a tube in a compact space has an open collar of its boundary and a push into
the part of the collar above height one, homotopic to the identity. -/
theorem IsTube.exists_collar [CompactSpace X] (hτ : IsTube τ) :
    ∃ (c : C(Torus × Ici (0 : ℝ), knotExterior τ)) (s : C(knotExterior τ, knotExterior τ)),
      IsOpenEmbedding c ∧ (∀ p, c (p, ⟨0, self_mem_Ici⟩) = hτ.exteriorTorusMap p) ∧
        Function.Injective s ∧ (∀ p, s (hτ.exteriorTorusMap p) = c
          (p, ⟨1, mem_Ici.2 zero_le_one⟩)) ∧
        range s = (c '' {q | (q.2 : ℝ) < 1})ᶜ ∧
        ContinuousMap.Homotopic (ContinuousMap.id _) s := by
  obtain ⟨f, hf, hτf⟩ := id hτ
  have hpre : ∀ q : Circle × ℂ, f q ∈ knotExterior τ ↔ 1 ≤ ‖q.2‖ := fun q => by
    simp only [tubeExterior, iUnion_const, mem_compl_iff]
    constructor
    · intro h
      by_contra hq
      push Not at hq
      exact h ⟨(q.1, ⟨q.2, mem_closedBall_zero_iff.2 hq.le⟩), hq, (hτf _).trans rfl⟩
    · rintro hq ⟨p, hp, e⟩
      rw [hτf] at e
      rw [← hf.injective e] at hq
      exact (not_lt.2 hq) hp
  let φ : Torus × Ici (0 : ℝ) ≃ₜ {q : Circle × ℂ // 1 ≤ ‖q.2‖} :=
    { toFun := fun q => ⟨(q.1.1, ((1 + q.2 : ℝ) : ℂ) * q.1.2), by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact le_trans (by linarith [q.2.2.out]) (le_abs_self _)⟩
      invFun := fun q => ((q.1.1, ⟨q.1.2 / (‖q.1.2‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, Complex.norm_real, norm_norm,
            div_self (ne_of_gt (lt_of_lt_of_le one_pos q.2))])⟩),
        ⟨‖q.1.2‖ - 1, sub_nonneg.2 q.2⟩)
      left_inv := fun q => by
        have h0 : (0 : ℝ) < 1 + q.2 := by linarith [q.2.2.out]
        have hn : ‖((1 + q.2 : ℝ) : ℂ) * q.1.2‖ = 1 + q.2 := by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos h0]
        refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Subtype.ext ?_)
        · simp only [hn]
          exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 h0.ne')
        · simp only [hn]
          ring
      right_inv := fun q => by
        refine Subtype.ext (Prod.ext rfl ?_)
        simp only [add_sub_cancel]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (ne_of_gt (lt_of_lt_of_le one_pos q.2)))
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _))
          (Continuous.subtype_mk (by fun_prop) _)
        exact (continuous_snd.comp continuous_subtype_val).div (by fun_prop)
          fun q => Complex.ofReal_ne_zero.2 (ne_of_gt (lt_of_lt_of_le one_pos q.2)) }
  let c₀ : Torus × Ici (0 : ℝ) → knotExterior τ := fun q => ⟨f (φ q).1, (hpre _).2 (φ q).2⟩
  have hc : IsOpenEmbedding c₀ :=
    (hf.restrictPreimage (knotExterior τ)).comp
      ((Homeomorph.setCongr (Set.ext fun q => (hpre q).symm)).isOpenEmbedding.comp
        φ.isOpenEmbedding)
  let c : C(Torus × Ici (0 : ℝ), knotExterior τ) := ⟨c₀, hc.continuous⟩
  have hc0 : ∀ p, c (p, ⟨0, self_mem_Ici⟩) = hτ.exteriorTorusMap p := fun p => Subtype.ext <| by
    show f (φ (p, ⟨0, self_mem_Ici⟩)).1 = τ (SolidTorus.boundaryMap p)
    rw [hτf]
    simp [φ, SolidTorus.boundaryMap]
  have hρ : ∀ {u t : ℝ}, 0 ≤ u → 0 ≤ t → 0 ≤ pushHeight u t := fun hu ht =>
    add_nonneg ht (mul_nonneg hu (le_max_left _ _))
  let F : unitInterval → knotExterior τ → knotExterior τ := fun u =>
    Function.extend c₀ (fun q => c₀ (q.1, ⟨pushHeight u q.2, hρ u.2.1 q.2.2⟩)) id
  have hFc : ∀ u q, F u (c q) = c (q.1, ⟨pushHeight u q.2, hρ u.2.1 q.2.2⟩) := fun u q =>
    hc.injective.extend_apply _ _ q
  have hFfix : ∀ u x, x ∉ c '' {q | (q.2 : ℝ) < 2} → F u x = x := fun u x hx => by
    by_cases h : ∃ q, c₀ q = x
    · obtain ⟨q, rfl⟩ := h
      have h2 : (2 : ℝ) ≤ q.2 := not_lt.1 fun h => hx ⟨q, h, rfl⟩
      show F u (c q) = c q
      rw [hFc]
      exact congrArg c (Prod.ext rfl (Subtype.ext
        (by simp [pushHeight, max_eq_left (show (2 - (q.2 : ℝ)) / 2 ≤ 0 by linarith)])))
    · exact Function.extend_apply' _ _ _ h
  have hFcont : Continuous fun ux : unitInterval × knotExterior τ => F ux.1 ux.2 := by
    have hcl : IsClosed {ux : unitInterval × knotExterior τ | ux.2 ∉ c '' {q | (q.2 : ℝ) < 2}} :=
      (hc.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl.preimage
        continuous_snd
    let Z : Set (Torus × Ici (0 : ℝ)) := {q | (q.2 : ℝ) ≤ 2}
    have hZ : IsCompact Z := by
      let g : Torus × Icc (0 : ℝ) 2 → Torus × Ici (0 : ℝ) := fun q => (q.1, ⟨q.2, q.2.2.1⟩)
      refine (congrArg IsCompact ?_).mp (isCompact_range (f := g) (by fun_prop))
      ext q
      exact ⟨fun ⟨r, hr⟩ => hr ▸ r.2.2.2, fun hq => ⟨(q.1, ⟨q.2, q.2.2, hq⟩), rfl⟩⟩
    have := isCompact_iff_compactSpace.1 hZ
    let ev : unitInterval × Z → unitInterval × knotExterior τ := fun x => (x.1, c x.2.1)
    have hev : Continuous ev := by fun_prop
    rw [← continuousOn_univ, show (univ : Set (unitInterval × knotExterior τ)) =
      range ev ∪ {ux | ux.2 ∉ c '' {q | (q.2 : ℝ) < 2}} from (eq_univ_of_forall fun ux => by
        by_cases h : ux.2 ∈ c '' {q | (q.2 : ℝ) < 2}
        · obtain ⟨q, hq, e⟩ := h
          exact Or.inl ⟨(ux.1, ⟨q, hq.out.le⟩), Prod.ext rfl e⟩
        · exact Or.inr h).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isCompact_range hev).isClosed hcl
    · rw [continuousOn_iff_continuous_domRestrict]
      have hq : IsQuotientMap (rangeFactorization ev) :=
        (hev.subtype_mk _).isClosedMap.isQuotientMap
          (hev.subtype_mk _) rangeFactorization_surjective
      refine hq.continuous_iff.2 ?_
      show Continuous fun x : unitInterval × Z => F x.1 (c x.2.1)
      simp only [hFc]
      exact c.continuous.comp ((continuous_fst.comp
        (continuous_subtype_val.comp continuous_snd)).prodMk
          (Continuous.subtype_mk (by unfold pushHeight; fun_prop) _))
    · exact continuous_snd.continuousOn.congr fun ux hux => hFfix _ _ hux
  let s : C(knotExterior τ, knotExterior τ) :=
    ⟨F 1, hFcont.comp (continuous_const.prodMk continuous_id)⟩
  have hρ1 : ∀ t : ℝ, pushHeight ((1 : unitInterval) : ℝ) t = if t < 2 then (t + 2) / 2 else t :=
    fun t => by
      simp only [pushHeight, Set.Icc.coe_one, one_mul]
      split_ifs with h
      · rw [max_eq_right (by linarith)]; ring
      · rw [max_eq_left (by linarith [not_lt.1 h]), add_zero]
  refine ⟨c, s, hc, hc0, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have key : ∀ x, x ∉ range c₀ → F 1 x ∉ range c₀ := fun x hx => by
      rw [show F 1 x = x from Function.extend_apply' _ _ _ hx]
      exact hx
    by_cases hx : x ∈ range c₀ <;> by_cases hy : y ∈ range c₀
    · obtain ⟨q, rfl⟩ := hx
      obtain ⟨r, rfl⟩ := hy
      change F 1 (c q) = F 1 (c r) at hxy
      rw [hFc, hFc] at hxy
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective hxy)
      have h3 := congrArg Subtype.val h2
      simp only [hρ1] at h3
      refine congrArg c₀ (Prod.ext h1 (Subtype.ext ?_))
      split_ifs at h3 <;> linarith
    · obtain ⟨q, rfl⟩ := hx
      exact absurd ((show F 1 (c q) = F 1 y from hxy) ▸ (hFc 1 q).symm ▸ mem_range_self _)
        (key y hy)
    · obtain ⟨r, rfl⟩ := hy
      exact absurd ((show F 1 (c r) = F 1 x from hxy.symm) ▸ (hFc 1 r).symm ▸ mem_range_self _)
        (key x hx)
    · change F 1 x = F 1 y at hxy
      rwa [show F 1 x = x from Function.extend_apply' _ _ _ hx,
        show F 1 y = y from Function.extend_apply' _ _ _ hy] at hxy
  · intro p
    show F 1 _ = _
    rw [← hc0, hFc]
    exact congrArg c (Prod.ext rfl (Subtype.ext (by simp [pushHeight])))
  · refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩ ⟨q, hq, hqx⟩
      change c q = F 1 x at hqx
      by_cases h : x ∈ range c₀
      · obtain ⟨r, rfl⟩ := h
        rw [show c₀ r = c r from rfl, hFc] at hqx
        have := congrArg (fun q : Torus × Ici (0 : ℝ) => (q.2 : ℝ)) (hc.injective hqx)
        simp only [hρ1] at this
        have := hq.out
        have := r.2.2.out
        split_ifs at * <;> linarith
      · rw [show F 1 x = x from Function.extend_apply' _ _ _ h] at hqx
        exact h ⟨q, hqx⟩
    · by_cases h : x ∈ c '' {q | (q.2 : ℝ) < 2}
      · obtain ⟨q, hq, rfl⟩ := h
        have h1 : (1 : ℝ) ≤ q.2 := not_lt.1 fun h => hx ⟨q, h, rfl⟩
        refine ⟨c (q.1, ⟨2 * q.2 - 2, show (0 : ℝ) ≤ 2 * q.2 - 2 by linarith⟩), ?_⟩
        show F 1 (c _) = c q
        rw [hFc]
        refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
        simp only [hρ1, if_pos (show 2 * (q.2 : ℝ) - 2 < 2 by linarith [hq.out])]
        ring
      · exact ⟨x, hFfix 1 x h⟩
  · exact ⟨{
      toFun := fun ux => F ux.1 ux.2
      continuous_toFun := hFcont
      map_zero_left := fun x => by
        by_cases h : x ∈ range c₀
        · obtain ⟨q, rfl⟩ := h
          show F 0 (c q) = c q
          rw [hFc]
          exact congrArg c (Prod.ext rfl (Subtype.ext (by simp [pushHeight])))
        · exact Function.extend_apply' _ _ _ h
      map_one_left := fun x => rfl }⟩

end Canon

end
