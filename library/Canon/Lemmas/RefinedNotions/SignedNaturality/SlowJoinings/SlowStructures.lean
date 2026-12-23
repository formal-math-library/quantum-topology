/-
Families of structures over the strip that are run through slowly.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.Supplements.StructureJoinings.GenericInside

/-!
# Slow families of structures

Structures over the strip may be run through at another speed and from another time.  At speeds of
at most one this keeps the hypotheses of compactness, with the same bounds for all speeds.  A space
of perturbations of a joining family gives one for the family run through slowly, with the same
parameters.

## Main definitions

* `RefinedNotions.SignedNaturality.slowPoint`: the point of the strip at another speed.

## Main results

* `RefinedNotions.SignedNaturality.isStructureFamily_slow`,
  `RefinedNotions.SignedNaturality.isTamedCorner_slow`: the hypotheses of compactness.
* `RefinedNotions.SignedNaturality.isPerturbation_slow`: the space of perturbations.
-/

open scoped Manifold ContDiff Topology
open Set Metric FloerAnalysis FloerAnalysis.Continuation HeegaardFloer

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The point of the strip that is reached at the speed `a.1` from the time `a.2`. -/
def slowPoint (a z : ℝ × ℝ) : ℝ × ℝ := (z.1, a.1 * z.2 + a.2)

section Structures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {ι κ : Type*} {T₀ T₁ : Set X}
  {F : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **Slow structures** have the bounds of the given ones. -/
theorem isStructureFamily_slow [IsManifold 𝓘(ℝ, E) ∞ X] (h : IsStructureFamily T₀ T₁ F) (i : κ → ι)
    {a : κ → ℝ × ℝ} (ha : ∀ k, |(a k).1| ≤ 1) :
    IsStructureFamily T₀ T₁ fun k z => F (i k) (slowPoint (a k) z) where
  sq_apply k z hz := h.sq_apply (i k) _ ⟨hz.1, mem_univ _⟩
  bounded φ hφ y r hr hsub := by
    have hB : UniqueDiffOn ℝ (closedBall y r) := uniqueDiffOn_convex (convex_closedBall y r)
      ⟨y, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ hr)⟩
    have hS := ((uniqueDiffOn_Icc (zero_lt_one (α := ℝ))).prod
      (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ))).prod hB
    let L : κ → (ℝ × ℝ) × E →L[ℝ] (ℝ × ℝ) × E := fun k =>
      ((ContinuousLinearMap.id ℝ ℝ).prodMap ((a k).1 • ContinuousLinearMap.id ℝ ℝ)).prodMap
        (ContinuousLinearMap.id ℝ E)
    have key := ((h.bounded φ hφ y r hr hsub).comp_index i).comp_affine hS hS L
      (fun k => ((0, (a k).2), 0)) (R := 1) (fun k => ?_) fun k q hq => ?_
    · refine key.congr fun k q _ => ?_
      have e : ((0, (a k).2), 0) + L k q = (slowPoint (a k) q.1, q.2) :=
        Prod.ext (Prod.ext (zero_add _) (add_comm _ _)) (zero_add _)
      exact congrArg (chartCoeff φ (F (i k))) e.symm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
      rw [one_mul]
      refine max_le_max (max_le_max le_rfl ?_) le_rfl
      exact (norm_smul (a k).1 q.1.2).trans_le (mul_le_of_le_one_left (norm_nonneg _) (ha k))
    · exact ⟨⟨by simpa [L] using hq.1.1, mem_univ _⟩, by simpa [L] using hq.2⟩
  totallyReal_zero φ L hφ K hK hKc := (h.totallyReal_zero φ L hφ K hK hKc).imp
    fun _ hC k t => hC (i k) ((a k).1 * t + (a k).2)
  totallyReal_one φ L hφ K hK hKc := (h.totallyReal_one φ L hφ K hK hKc).imp
    fun _ hC k t => hC (i k) ((a k).1 * t + (a k).2)

/-- Corners that are tamed for structures are tamed for the slow ones. -/
theorem isTamedCorner_slow {x : X} (h : IsTamedCorner T₀ T₁ F x) (i : κ → ι) (a : κ → ℝ × ℝ) :
    IsTamedCorner T₀ T₁ (fun k z => F (i k) (slowPoint (a k) z)) x := by
  obtain ⟨φ, L₀, L₁, Ω, c, r, hxs, hx0, h₀, h₁, hΩ, hΩ₀, hΩ₁, hc, hr, hrT, htame⟩ := h
  exact ⟨φ, L₀, L₁, Ω, c, r, hxs, hx0, h₀, h₁, hΩ, hΩ₀, hΩ₁, hc, hr, hrT,
    fun k z hz => htame (i k) (slowPoint (a k) z) ⟨hz.1, mem_univ _⟩⟩

end Structures

/-- Bump functions after an isomorphism of the space that does not increase norms. -/
theorem isBumpFamily_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set V} {δ : ℝ}
    {h : ℕ → V → ℝ} (hh : IsBumpFamily O δ h) (L : V ≃L[ℝ] V) (hL : ‖(L : V →L[ℝ] V)‖ ≤ 1) :
    IsBumpFamily (L ⁻¹' O) δ fun k z => h k (L z) where
  contDiff k := (hh.contDiff k).comp L.contDiff
  hasCompactSupport k := (hh.hasCompactSupport k).comp_homeomorph L.toHomeomorph
  tsupport_subset k :=
    (tsupport_comp_eq_preimage (h k) L.toHomeomorph).trans_subset
      (preimage_mono (hh.tsupport_subset k))
  nonneg k z := hh.nonneg k (L z)
  exists_mem z hz W hW := by
    obtain ⟨k, hk, hk0⟩ := hh.exists_mem (L z) hz (L.symm ⁻¹' W)
      (L.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [L.symm_apply_apply]))
    refine ⟨k, (tsupport_comp_eq_preimage (h k) L.toHomeomorph).trans_subset fun y hy => ?_, hk0⟩
    have := hk hy
    rwa [mem_preimage, show L.symm (L.toHomeomorph y) = y from L.symm_apply_apply y] at this
  exists_bound := by
    obtain ⟨M, hM, hM0, hb⟩ := hh.exists_bound
    refine ⟨M, hM, hM0, fun i k z => ?_⟩
    rw [show (fun z => h k (L z)) = h k ∘ (L : V →L[ℝ] V) from rfl,
      (L : V →L[ℝ] V).iteratedFDeriv_comp_right (hh.contDiff k) z (i := i)
        (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans (hb i k _)

variable {D : PointedDiagram} {A : NearlySymmetricData D} {m : ℕ}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {T : ℝ} {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {δ : ℝ} {h : ℕ → ℝ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}

/-- **A slow family** has the perturbations of the given one, run through slowly. -/
theorem isPerturbation_slow (H : IsPerturbation A J T Y δ h O) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsPerturbation A (fun t => J (ε * t)) (T / ε) Y δ (fun k z => h k (slowPoint (ε, 0) z)) O := by
  have hT : ∀ {t}, t ∈ Icc (-(T / ε)) (T / ε) → ε * t ∈ Icc (-T) T := fun {t} ht => by
    have := (div_le_iff₀' hε).1 (show -T / ε ≤ t by rw [neg_div]; exact ht.1)
    exact ⟨this, (le_div_iff₀' hε).1 ht.2⟩
  refine { H with
    time_pos := div_pos H.time_pos hε
    isPath := fun t => H.isPath _
    eq_bot := fun t ht => ?_
    eq_top := fun t ht => ?_
    contDiffOn := fun x₀ => ?_
    bumps := ?_
    tame := fun β hβ z hz => H.tame β hβ (z.1, ε * z.2) ⟨hz.1, hT hz.2⟩ }
  · rw [H.eq_bot _ ((le_div_iff₀' hε).1 (by rwa [neg_div])),
      show ε * -(T / ε) = -T by field_simp]
  · rw [H.eq_top _ ((div_le_iff₀' hε).1 ht), mul_div_cancel₀ _ hε.ne']
  · exact (H.contDiffOn x₀).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun a ha => ⟨mem_univ _, ha.2⟩
  · let L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 ε hε.ne'))
    have hL : ∀ z, L z = slowPoint (ε, 0) z := fun z =>
      Prod.ext rfl ((mul_comm _ _).trans (add_zero _).symm)
    have key := isBumpFamily_comp H.bumps L (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun z => ?_)
    · simp only [hL] at key
      convert key using 1
      ext z
      rw [mem_preimage, hL, slowPoint, add_zero]
      refine and_congr Iff.rfl ?_
      rw [mem_Ioo, mem_Ioo, ← neg_div, div_lt_iff₀' hε, lt_div_iff₀' hε]
    · rw [one_mul, ContinuousLinearEquiv.coe_coe, hL, slowPoint, add_zero]
      refine max_le_max le_rfl ?_
      rw [norm_mul, Real.norm_of_nonneg hε.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hε1

end RefinedNotions.SignedNaturality
