/-
The twist at a crossing circle turns a tube of the circle among tubes of the other components.
-/
import Canon.Lemmas.Clasper.TubeShrink
import Canon.Lemmas.Kirby.CrossingCircle.SurgeryMap
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.MappedFilling

/-!
# The twist as a turn of a tube

A tube of a link may be made thin so that its last solid torus is a given one of that component,
thinned.  So the twist at a crossing circle turns some tube of every link which has the circle as
its last component.

## Main results

* `SeibergWitten.TorsionSide.exists_tube_last`: a thin tube with a given last solid torus.
* `SeibergWitten.TorsionSide.exists_tubeTurn_twistMap`: the twist turns once a tube whose last
  solid torus is that of the box, thinned.
-/

open scoped Manifold ContDiff Topology
open Set Knot

noncomputable section

namespace SeibergWitten.TorsionSide

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Link (𝓡 3) M (n + 1)} {C : Link (𝓡 3) M 1}

/-- A link with a tube has a thin tube whose last solid torus is a given tube of that component,
thinned, the other solid tori being those of the tube, thinned in the same way. -/
theorem exists_tube_last [T2Space M] (T₀ : Tube L) (τ : Tube C)
    (hC : ∀ t, C 0 t = L (Fin.last n) t) :
    ∃ (T : Tube L) (ε : ℝ), 0 < ε ∧
      (∀ t w, T (Fin.last n) (t, w) = τ 0 (t, ε • Clasper.discShrink w)) ∧
      ∀ (i : Fin n) t w, T i.castSucc (t, w) = T₀ i.castSucc (t, ε • Clasper.discShrink w) := by
  obtain ⟨ε, hε0, hε1, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ t w (i : Fin n) s v, ‖w‖ < ε → ‖v‖ < 1 →
      τ 0 (t, w) ≠ T₀ i.castSucc (s, v) := by
    set A : Set M := ⋃ i : Fin n,
      T₀ i.castSucc '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) 1) with hA
    have hAc : IsClosed A := isClosed_iUnion_of_finite fun i =>
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image (T₀.continuous _)).isClosed
    have hsub : Icc (0 : ℝ) (2 * Real.pi) ×ˢ ({0} : Set ℂ) ⊆ τ 0 ⁻¹' Aᶜ := by
      rintro ⟨t, w⟩ ⟨-, rfl⟩ hmem
      obtain ⟨i, ⟨s, v⟩, -, hx⟩ := mem_iUnion.1 hmem
      rw [τ.core, hC, ← T₀.core] at hx
      exact (Fin.castSucc_lt_last i).ne (T₀.injective hx).1
    obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ := generalized_tube_lemma isCompact_Icc
      isCompact_singleton (hAc.isOpen_compl.preimage (τ.continuous 0)) hsub
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun t w i s v hw hv e => ?_⟩
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
    obtain ⟨l, hl, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos s 0
    simp only [zero_add, zsmul_eq_mul] at hk hl
    refine @hUV (t + k * (2 * Real.pi), w) ⟨hU (Ico_subset_Icc_self hk),
      hball (mem_ball_zero_iff.2 (hw.trans_le (min_le_left _ _)))⟩ (mem_iUnion.2
        ⟨i, (s + l * (2 * Real.pi), v), ⟨Ico_subset_Icc_self hl,
          mem_closedBall_zero_iff.2 hv.le⟩, ?_⟩)
    rw [T₀.apply_add_int_mul, τ.apply_add_int_mul, e]
  let φ : ℂ → ℂ := fun w => ε • Clasper.discShrink w
  have hφ : ∀ w, ‖φ w‖ < ε := fun w => by
    simpa [φ, norm_smul, abs_of_pos hε0] using
      mul_lt_mul_of_pos_left (Clasper.norm_discShrink_lt_one w) hε0
  have hφs : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (p.1, φ p.2)) :=
    contDiff_fst.prodMk ((Clasper.contDiff_discShrink.comp contDiff_snd).const_smul ε)
  have hφd : ∀ p, Function.Injective (fderiv ℝ (fun p : ℝ × ℂ => (p.1, φ p.2)) p) := fun p => by
    have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, φ p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ε • (fderiv ℝ Clasper.discShrink p.2).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
      hasFDerivAt_fst.prodMk
        (((Clasper.contDiff_discShrink.differentiable (by simp) p.2).hasFDerivAt.comp p
          hasFDerivAt_snd).const_smul ε)
    rw [hd.fderiv]
    intro a b hab
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq, ContinuousLinearMap.coe_fst',
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd'] at hab
    exact Prod.ext hab.1
      (Clasper.injective_fderiv_discShrink _ (smul_right_injective ℂ hε0.ne' hab.2))
  have hφinj : Function.Injective φ := fun a b hab =>
    Clasper.discShrink_injective (smul_right_injective ℂ hε0.ne' hab)
  let f : Fin (n + 1) → ℝ × ℂ → M := Fin.lastCases (τ 0) fun i => T₀ i.castSucc
  have hfs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (f i) := fun i => by
    cases i using Fin.lastCases <;> simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [τ.contMDiff 0, T₀.contMDiff _]
  have hfd : ∀ i q, Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (f i) q) := fun i q => by
    cases i using Fin.lastCases with
    | last =>
      rw [show f (Fin.last n) = τ 0 from Fin.lastCases_last]
      exact τ.mfderiv_injective 0 q
    | cast j =>
      rw [show f j.castSucc = T₀ j.castSucc from Fin.lastCases_castSucc _]
      exact T₀.mfderiv_injective j.castSucc q
  refine ⟨{ toFun := fun i p => f i (p.1, φ p.2)
            contMDiff' := fun i => (hfs i).comp ?_
            periodic' := fun i t w => ?_
            mfderiv_injective' := fun i p => ?_
            injective' := fun i j s t w w' e => ?_
            core' := fun i t => ?_ }, ε, hε0, fun t w => ?_, fun i t w => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hφs.contMDiff
  · cases i using Fin.lastCases <;> simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [τ.periodic 0 t _, T₀.periodic _ t _]
  · have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (fun p : ℝ × ℂ => (p.1, φ p.2)) p := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (hφs.differentiable (by simp) p).mdifferentiableAt
    rw [show (fun q : ℝ × ℂ => f i (q.1, φ q.2)) = f i ∘ fun q : ℝ × ℂ => (q.1, φ q.2) from rfl,
      mfderiv_comp p ((hfs i).mdifferentiableAt (by simp)) hd]
    refine (hfd i (p.1, φ p.2)).comp ?_
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact hφd p
  · cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at e ⊢
    · exact ⟨trivial, hφinj (τ.injective e).2.1, (τ.injective e).2.2⟩
    · exact absurd e (hε _ _ _ _ _ (hφ w) ((hφ w').trans_le hε1))
    · exact absurd e.symm (hε _ _ _ _ _ (hφ w') ((hφ w).trans_le hε1))
    · exact ⟨(T₀.injective e).1, hφinj (T₀.injective e).2.1, (T₀.injective e).2.2⟩
  · have h0 : φ 0 = 0 := by simp [φ, Clasper.discShrink_zero]
    cases i using Fin.lastCases <;> simp only [f, h0, Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [(τ.core 0 t).trans (hC t), T₀.core _ t]
  · show f (Fin.last n) (t, φ w) = _
    simp only [f, φ, Fin.lastCases_last]
  · show f i.castSucc (t, φ w) = _
    simp only [f, φ, Fin.lastCases_castSucc]

open Kirby.CrossingCircle in
/-- **The twist at a crossing circle turns a tube of every link which has the circle as its last
component once.**  The solid torus of the circle in it is that of the box and its other solid tori
are those of the given tube, all thinned. -/
theorem exists_tubeTurn_twistMap [IsManifold (𝓡 3) ∞ M] [T2Space M] {m : ℕ}
    {L₁ : Link (𝓡 3) M m} {a b : Fin m} {Φ : ℝ × ℂ → M} (h : IsBox L₁ a b Φ) (T₀ : Tube L)
    (hc : ∀ t : ℝ, L (Fin.last n) t = Φ (0, 3 * Complex.exp (t * Complex.I)))
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (T : Tube L) (ε : ℝ), 0 < ε ∧ TubeTurn T o 1 (twistMap Φ) ∧
      (∀ t w, T (Fin.last n) (t, w) = Φ (tubeCoord (t, ε • Clasper.discShrink w))) ∧
      ∀ (i : Fin n) t w, T i.castSucc (t, w) = T₀ i.castSucc (t, ε • Clasper.discShrink w) := by
  obtain ⟨C, τ, hC, hτ, hturn, -, -⟩ := h.exists_twistTube
  obtain ⟨T, ε, hε, hT, hrest⟩ := exists_tube_last T₀ τ fun t => (hC t).trans (hc t).symm
  have hout : ∀ x, x ∉ range (L (Fin.last n)) → x ∉ Φ '' crossingCircle := by
    rintro x hx ⟨⟨u, z⟩, ⟨rfl, hz⟩, rfl⟩
    refine hx ⟨Complex.arg z, (hc _).trans (congrArg Φ (Prod.ext rfl ?_))⟩
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz]
    push_cast
    rfl
  refine ⟨T, ε, hε, ⟨h.bijective_twistMap, fun t => ?_, fun t w hw => ?_, fun x hx => ?_,
    fun x hx => h.preservesAt_twistMap o (hout x hx)⟩,
    fun t w => (hT t w).trans (hτ _), hrest⟩
  · have hmem : ((0 : ℝ), 3 * Complex.exp (t * Complex.I)) ∈ crossingCircle :=
      ⟨rfl, by simp [Complex.norm_exp_ofReal_mul_I]⟩
    rw [hc, h.twistMap_apply (core_subset_window (crossingCircle_subset_core hmem)),
      twist_of_mem_crossingCircle hmem]
  · have harg : Complex.arg (ε • Clasper.discShrink w) = Complex.arg w := by
      rw [Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply, smul_smul,
        Complex.real_smul, Complex.arg_real_mul _ (by positivity)]
    have hne : ε • Clasper.discShrink w ≠ 0 :=
      smul_ne_zero hε.ne' fun h0 => hw
        (Clasper.discShrink_injective (h0.trans Clasper.discShrink_zero.symm))
    rw [hT, hT, hturn _ _ hne, harg, Int.cast_one, one_mul]
  · have hev : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (twistMap Φ) y := by
      filter_upwards [(L.range_eq_image_Icc (Fin.last n) ▸ (isCompact_Icc.image
        (L.contMDiff _).continuous).isClosed :
          IsClosed (range (L (Fin.last n)))).isOpen_compl.mem_nhds hx] with y hy
      exact h.contMDiffAt_twistMap (hout y hy)
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint hev (h.mfderiv_twistMap_bijective (hout x hx))

end SeibergWitten.TorsionSide

end
