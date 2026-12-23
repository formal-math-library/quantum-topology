import Canon.Lemmas.Analysis.ConvexPrimitive
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Composition
import Canon.Published3.Analysis.InteriorBMap

/-!
# Maps that keep the boundary are interior b-maps of exponent one

The proofs about the Nahm pole condition use maps of the closed half space in four coordinates that
are smooth up to the boundary, send boundary points to boundary points and do not flatten the normal
coordinate: on every compact set the normal component is at least a positive multiple of the normal
coordinate. A function that is smooth up to the boundary and vanishes there is the product of the
normal coordinate and a smooth function. So these maps are the interior b-maps of exponent one.

## Main results

* `contDiffOn_heightQuotient`: the quotient by the normal coordinate is smooth up to the boundary.
* `isBoundaryMap_iff`: the two notions agree.
-/

open Set Filter Topology KapustinWitten
open scoped ContDiff

noncomputable section

namespace Published3.Links.BoundaryMap

variable {V V' : Set Coord} {T : Coord → Coord} {f : Coord → ℝ}

/-- The quotient of a function by the normal coordinate, continued to the boundary by the normal
derivative. -/
def heightQuotient (V : Set Coord) (f : Coord → ℝ) (z : Coord) : ℝ :=
  if z 3 = 0 then halfDeriv V 3 f z else f z / z 3

/-- The quotient of a function by the normal coordinate is smooth up to the boundary if the function
is smooth up to the boundary and vanishes there. -/
theorem contDiffOn_heightQuotient (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f (V ∩ closedUpperPart))
    (h0 : ∀ z ∈ V, z 3 = 0 → f z = 0) :
    ContDiffOn ℝ ∞ (heightQuotient V f) (V ∩ closedUpperPart) := by
  intro x hx
  rcases (show 0 ≤ x 3 from hx.2).eq_or_lt with h3 | h3
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV x hx.1
    set C : Set Coord := Metric.ball x r ∩ closedUpperPart
    have hCS : C ⊆ V ∩ closedUpperPart := inter_subset_inter_left _ hball
    have hconv : Convex ℝ C := (convex_ball x r).inter
      (convex_halfSpace_ge (f := fun z : Coord => z 3)
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).isLinear 0)
    have hu : UniqueDiffOn ℝ C := uniqueDiffOn_inter_closedUpperPart Metric.isOpen_ball
    set γ : Coord × ℝ → Coord := fun p => p.1 + ((p.2 - 1) * p.1 3) • Pi.single 3 1 with hγ
    have hγ3 : ∀ z t, γ (z, t) 3 = t * z 3 := fun z t => by simp [hγ]; ring
    have hγk : ∀ z t k, k ≠ 3 → γ (z, t) k = z k := fun z t k hk => by simp [hγ, hk]
    have hγs : ContDiff ℝ ∞ γ := by fun_prop
    have hmaps : MapsTo γ (C ×ˢ Icc (0 : ℝ) 1) C := by
      rintro ⟨z, t⟩ ⟨⟨hz, hz3⟩, ht⟩
      have hz3 : 0 ≤ z 3 := hz3
      refine ⟨lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).2 fun k => ?_) hz,
        show 0 ≤ γ (z, t) 3 from hγ3 z t ▸ mul_nonneg ht.1 hz3⟩
      by_cases hk : k = 3
      · subst hk
        refine le_trans ?_ (dist_le_pi_dist z x 3)
        rw [hγ3, ← h3, dist_zero_right, dist_zero_right, norm_mul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      · rw [hγk z t k hk]
        exact dist_le_pi_dist z x k
    have hD := contDiffOn_halfDeriv hV hf 3
    have hq := ConvexPrimitive.contDiffOn_parametric_integral hconv hu
      (hD.comp hγs.contDiffOn fun p hp => hCS (hmaps hp))
    have heq : ∀ z ∈ C, heightQuotient V f z =
        ∫ t in (0 : ℝ)..1, (halfDeriv V 3 f ∘ γ) (z, t) := by
      intro z hz
      rcases (show 0 ≤ z 3 from hz.2).eq_or_lt with hz3 | hz3
      · have : ∀ t, γ (z, t) = z := fun t => by simp [hγ, ← hz3]
        simp [heightQuotient, ← hz3, this]
      · have hc : Continuous fun t : ℝ => γ (z, t) := hγs.continuous.comp (by fun_prop)
        have hm : MapsTo (fun t : ℝ => γ (z, t)) (Icc 0 1) (V ∩ closedUpperPart) :=
          fun t ht => hCS (hmaps ⟨hz, ht⟩)
        have hder : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => f (γ (z, t)))
            (z 3 * (halfDeriv V 3 f ∘ γ) (z, t)) t := fun t ht => by
          have hp : γ (z, t) ∈ V ∩ upperPart :=
            ⟨(hm ⟨ht.1.le, ht.2.le⟩).1, show 0 < γ (z, t) 3 from hγ3 z t ▸ mul_pos ht.1 hz3⟩
          have h1 := ((contDiffAt_of_contDiffOn_closedUpperPart hV hf hp).differentiableAt
            (by simp)).hasFDerivAt
          have h2 : HasDerivAt (fun t : ℝ => γ (z, t)) (z 3 • Pi.single 3 1) t := by
            have := (((hasDerivAt_id t).sub_const 1).mul_const (z 3)).smul_const
              (Pi.single 3 1 : Coord)
            simpa [hγ] using this.const_add z
          have := h1.comp_hasDerivAt t h2
          rwa [map_smul, smul_eq_mul, ← halfDeriv_eq hV hp] at this
        have hi : IntervalIntegrable (fun t => z 3 * (halfDeriv V 3 f ∘ γ) (z, t))
            MeasureTheory.volume 0 1 :=
          ((hD.continuousOn.comp hc.continuousOn hm).const_mul (z 3)).intervalIntegrable_of_Icc
            zero_le_one
        have h1 : _ = f (γ (z, 1)) - f (γ (z, 0)) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
            (hf.continuousOn.comp hc.continuousOn hm) hder hi
        have e1 : γ (z, 1) = z := by simp [hγ]
        have e0 : f (γ (z, 0)) = 0 := h0 _ (hm ⟨le_rfl, zero_le_one⟩).1 (by simp [hγ3])
        rw [intervalIntegral.integral_const_mul, e1, e0, sub_zero] at h1
        rw [heightQuotient, if_neg hz3.ne', ← h1, mul_div_cancel_left₀ _ hz3.ne']
    refine ((hq.congr heq) x ⟨Metric.mem_ball_self hr, hx.2⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr))
      fun z hz => ⟨hz.2, hz.1.2⟩
  · have h2 : ContDiffAt ℝ ∞ (fun z => f z / z 3) x :=
      (contDiffAt_of_contDiffOn_closedUpperPart hV hf ⟨hx.1, h3⟩).div
        (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt h3.ne'
    refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [isOpen_upperPart.mem_nhds h3] with z hz using if_neg (ne_of_gt hz)

/-- A map between the closed half spaces of two open sets **keeps the boundary and does not flatten
the normal coordinate** if and only if it is an interior b-map of exponent one. -/
theorem isBoundaryMap_iff (hV : IsOpen V) (hV' : IsOpen V') :
    IsBoundaryMap V V' T ↔
      IsInteriorBMap {3} {3} 1 (V ∩ closedUpperPart) T ∧ MapsTo T (V ∩ closedUpperPart) V' := by
  have hb : IsInteriorBMap {3} {3} 1 (V ∩ closedUpperPart) T ↔
      (∃ U : Set Coord, IsOpen U ∧ V ∩ closedUpperPart = U ∩ closedUpperPart) ∧
        ContDiffOn ℝ ∞ T (V ∩ closedUpperPart) ∧ ∃ a : Coord → ℝ,
          ContDiffOn ℝ ∞ a (V ∩ closedUpperPart) ∧
            ∀ z ∈ V ∩ closedUpperPart, 0 < a z ∧ T z 3 = a z * z 3 ^ 1 := by
    simp [IsInteriorBMap, closedUpperPart]
  rw [hb]
  constructor
  · intro h
    have ha := contDiffOn_heightQuotient hV (h.contDiffOn_component 3) h.height_eq_zero
    refine ⟨⟨⟨V, hV, rfl⟩, h.contDiffOn, _, ha, fun z hz => ?_⟩, fun z hz => (h.mapsTo hz).1⟩
    rcases (show 0 ≤ z 3 from hz.2).eq_or_lt with h3 | h3
    · refine ⟨?_, by simp [← h3, h.height_eq_zero z hz.1 h3.symm]⟩
      obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hz.1)
      obtain ⟨c, hc, hle⟩ := h.exists_le_height _ (isCompact_closedBall z r) hball
      set p : ℝ → Coord := fun s => z + s • Pi.single 3 1
      have hp : Tendsto p (𝓝[>] 0) (𝓝 z) := by
        have : Tendsto p (𝓝 0) (𝓝 (p 0)) := (by fun_prop : Continuous p).tendsto 0
        simpa [p] using this.mono_left nhdsWithin_le_nhds
      have hK : ∀ᶠ s in 𝓝[>] 0, p s ∈ Metric.closedBall z r ∩ upperPart := by
        filter_upwards [hp (Metric.closedBall_mem_nhds z hr), self_mem_nhdsWithin] with s h1 h2
        exact ⟨h1, show 0 < p s 3 by simpa [p, ← h3] using h2⟩
      refine hc.trans_le (ge_of_tendsto ((ha z hz).continuousWithinAt.tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hp, hK.mono fun s hs => ⟨hball hs.1, upperPart_subset hs.2⟩⟩))
        (hK.mono fun s hs => ?_))
      have hs3 : 0 < p s 3 := hs.2
      rw [Function.comp_apply, heightQuotient, if_neg hs3.ne', le_div_iff₀ hs3]
      exact hle _ hs
    · have hT : 0 < T z 3 := (h.mapsTo_upperPart ⟨hz.1, h3⟩).2
      rw [heightQuotient, if_neg h3.ne']
      exact ⟨div_pos hT h3, by rw [pow_one]; exact (div_mul_cancel₀ _ h3.ne').symm⟩
  · rintro ⟨⟨-, hT, a, ha, h⟩, hm⟩
    have h : ∀ z ∈ V ∩ closedUpperPart, 0 < a z ∧ T z 3 = a z * z 3 := fun z hz =>
      ⟨(h z hz).1, (h z hz).2.trans (by rw [pow_one])⟩
    refine ⟨hV, hV', hT, fun z hz => ⟨hm hz, ?_⟩, fun z hz h3 => ?_, fun K hK hKV => ?_⟩
    · exact (mul_nonneg (h z hz).1.le hz.2).trans_eq (h z hz).2.symm
    · rw [(h z ⟨hz, h3.ge⟩).2, h3, mul_zero]
    · obtain ⟨c, hc, hle⟩ := (hK.inter_right isClosed_closedUpperPart).exists_forall_le'
        (ha.continuousOn.mono fun z hz => ⟨hKV hz.1, hz.2⟩) fun z hz => (h z ⟨hKV hz.1, hz.2⟩).1
      refine ⟨c, hc, fun z hz => ?_⟩
      have hz' : z ∈ K ∩ closedUpperPart := ⟨hz.1, upperPart_subset hz.2⟩
      rw [(h z ⟨hKV hz.1, hz'.2⟩).2]
      exact mul_le_mul_of_nonneg_right (hle z hz') hz'.2

end Published3.Links.BoundaryMap
