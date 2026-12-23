/-
The pieces of a tangle of bands with inner cores have inner cores.
-/
import Canon.Lemmas.Links5.Proofs.StatedCut.Preimage
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.CutTangent
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Arc

/-!
# The pieces of a tangle of bands with inner cores

## Main results

* `Links5.IsCutInto.isInner`: bands with inner cores which cross the cuts vertically are cut into
  bands with inner cores.
-/

open Set Canon Skein Filter
open Canon.Skein (FramedPoint thickeningModel arcVelocity endTime)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {S : MarkedSurface} {G : SurfaceGluing S} {k : Fin G.numPieces}

/-- The velocity of a curve in a piece which runs over a curve at constant speed. -/
theorem mfderiv_proj_velocity {g : ℝ → (G.piece k).punctured} {γ : ℝ → S.punctured} {u v t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hg : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) g (Icc 0 1) t₀)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) γ (Icc 0 1) (u + t₀ * (v - u)))
    (hm : MapsTo (fun t => u + t * (v - u)) (Icc (0 : ℝ) 1) (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, G.proj k (g t) = γ (u + t * (v - u))) :
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) (g t₀) (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) g (Icc 0 1) t₀ (1 : ℝ)) :
      EuclideanSpace ℝ (Fin 2)) =
      (v - u) • (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) γ (Icc 0 1) (u + t₀ * (v - u)) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) := by
  have hl : HasDerivAt (fun t : ℝ => u + t * (v - u)) (v - u) t₀ := by
    simpa using ((hasDerivAt_id' t₀).mul_const (v - u)).const_add u
  have h1 := HasMFDerivWithinAt.comp (u := Icc (0 : ℝ) 1) t₀ hγ.hasMFDerivWithinAt
    hl.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt hm
  have h2 := ((G.proj_contMDiff k).mdifferentiableAt (x := g t₀)
    (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t₀ hg.hasMFDerivWithinAt
  have hu := (uniqueDiffOn_Icc zero_lt_one t₀ ht₀).uniqueMDiffWithinAt
  have h3 := mfderivWithin_congr (I := 𝓘(ℝ)) (I' := 𝓡∂ 2) (f₁ := G.proj k ∘ g)
    (f := γ ∘ fun t => u + t * (v - u)) h (h t₀ ht₀)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) γ (Icc 0 1) (u + t₀ * (v - u))
  have h4 : L ((1 : ℝ) • (v - u)) = (v - u) • L 1 := by
    rw [one_smul, ← map_smul, smul_eq_mul, mul_one]
  exact (DFunLike.congr_fun (h2.mfderivWithin hu) (1 : ℝ)).symm.trans
    ((DFunLike.congr_fun h3 (1 : ℝ)).trans
      ((DFunLike.congr_fun (h1.mfderivWithin hu) (1 : ℝ)).trans h4))

/-- **Bands with inner cores are cut into bands with inner cores.** -/
theorem IsCutInto.isInner {n m n₁ m₁ : ℕ} {c : Fin n → ℝ × ℝ → S.punctured × ℝ}
    {a : Fin m → ℝ × ℝ → S.punctured × ℝ} {c₁ : Fin n₁ → ℝ × ℝ → (G.piece k).punctured × ℝ}
    {a₁ : Fin m₁ → ℝ × ℝ → (G.piece k).punctured × ℝ} (h : IsCutInto (G.proj k) c a c₁ a₁)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) c a)
    (hp₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (G.piece k).punctured) c₁ a₁)
    (hi : IsInner c (KRel.clampArc a))
    (hc : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (c i p).1 ∈ G.offCutᶜ →
      IsVerticalCrossing (𝓡∂ 2) G.offCutᶜ (c i) p)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ G.offCutᶜ →
      IsVerticalCrossing (𝓡∂ 2) G.offCutᶜ (a j) p) :
    IsInner c₁ (KRel.clampArc a₁) := by
  refine ⟨fun i t => ?_, fun j t ht => ?_, fun j e h0 => ?_⟩
  · obtain ⟨i', hi'⟩ := h.loop i
    exact congrArg Prod.snd (hi' t 0 (by simp)) ▸ hi.loop_height i' t
  · obtain ⟨b, u, v, hb, huv, hbp⟩ := h.arc j
    have h1 : (a₁ j (t, 0)).2 = (b (u + t * (v - u), 0)).2 :=
      congrArg Prod.snd (hbp (t, 0) ⟨ht, by simp⟩)
    rw [KRel.clampArc_zero, h1]
    rcases hb with ⟨i, rfl⟩ | ⟨j', rfl, hu, hv⟩
    · exact hi.loop_height i _
    · rw [← KRel.clampArc_zero a j']
      refine hi.arc_height j' _ ⟨?_, ?_⟩ <;> nlinarith [ht.1, ht.2]
  · have ht₀ := Canon.Skein.endTime_mem e
    have ht₀' : endTime e ∈ ({0, 1} : Set ℝ) := by cases e <;> simp [endTime]
    have hu := (uniqueDiffOn_Icc zero_lt_one _ ht₀).uniqueMDiffWithinAt
    have hcore : ∀ {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
        {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} {X : Set F},
        IsTangleParam (𝓡∂ 2) X c a → ∀ j, MDifferentiableWithinAt 𝓘(ℝ) thickeningModel
          (fun t => a j (t, 0)) (Icc 0 1) (endTime e) := fun hp j =>
      ((hp.1.2.1 j).comp (f := fun t : ℝ => (t, (0 : ℝ)))
        (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
        fun t ht => ⟨ht, by simp⟩).mdifferentiableOn (by simp) _ ht₀
    have hg := mdifferentiableAt_fst.comp_mdifferentiableWithinAt _ (hcore hp₁ j)
    simp only [KRel.clampArc_zero] at h0
    set g := fun t => (a₁ j (t, 0)).1
    let w : EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ) (𝓡∂ 2) g (Icc 0 1) (endTime e) (1 : ℝ)
    have hw : w 0 = 0 :=
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
        (Canon.Skein.fst_mfderivWithin (hcore hp₁ j) hu)).symm.trans h0
    have hz : (𝓡∂ 2).IsBoundaryPoint (g (endTime e)) := (hp₁.2.1 j _ ht₀' 0 (by simp)).1
    obtain ⟨b, u, v, hb, huv, hbp⟩ := h.arc j
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, G.proj k (g t) = (b (u + t * (v - u), 0)).1 :=
      fun t ht => congrArg Prod.fst (hbp (t, 0) ⟨ht, by simp⟩)
    by_cases hW : G.proj k (g (endTime e)) ∈ G.offCut
    · have hb' := SurfaceGluing.isBoundaryPoint_proj hz hW
      rw [hγ _ ht₀] at hb'
      rcases hb with ⟨i, rfl⟩ | ⟨j', rfl, hu0, hv1⟩
      · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (isInteriorPoint_fst (hp.1.1.2.2.2.2 i _ 0 (by simp))) hb'
      have hm : MapsTo (fun t => u + t * (v - u)) (Icc (0 : ℝ) 1) (Icc 0 1) := fun t ht => by
        constructor <;> nlinarith [ht.1, ht.2]
      have het : u + endTime e * (v - u) = endTime e := by
        have := (hp.1.2.2.2.2.1 j' (u + endTime e * (v - u), 0) ⟨hm ht₀, by simp⟩).1
          (mem_boundary_thickening.2 hb')
        cases e <;> simp [endTime] at this ⊢ <;> rcases this with h | h <;> linarith
      have hd := mdifferentiableAt_fst.comp_mdifferentiableWithinAt _ (hcore hp j')
      have h1 := mfderiv_proj_velocity (γ := fun t => (a j' (t, 0)).1) ht₀ hg (by rwa [het]) hm hγ
      have h2 := Canon.Skein.mfderiv_apply_zero_of_isBoundaryPoint
        ((G.proj_contMDiff k).mdifferentiableAt (by simp)) hz (by rwa [hγ _ ht₀]) w hw
      rw [het] at h1
      let V : EuclideanSpace ℝ (Fin 2) :=
        mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun t => (a j' (t, 0)).1) (Icc 0 1) (endTime e) (1 : ℝ)
      have h3 : (v - u) * V 0 = 0 :=
        (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h1).symm.trans h2
      have h4 := hi.transverse j' e
      simp only [KRel.clampArc_zero] at h4
      exact h4 ((congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0)
        (Canon.Skein.fst_mfderivWithin (hcore hp j') hu)).trans
          ((mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 huv.ne')))
    · have hcr : IsVerticalCrossing (𝓡∂ 2) G.offCutᶜ b (u + endTime e * (v - u), 0) := by
        rw [hγ _ ht₀] at hW
        rcases hb with ⟨i, rfl⟩ | ⟨j', rfl, hu0, hv1⟩
        · exact hc i _ (by simp) hW
        · refine ha j' _ ⟨⟨?_, ?_⟩, by simp⟩ hW <;> nlinarith [ht₀.1, ht₀.2]
      obtain ⟨U, hU, φ, hφ, hWU, d, hd, hder⟩ := hcr.2.2
      replace hU : U ∈ 𝓝 (G.proj k (g (endTime e))) := by rw [hγ _ ht₀]; exact hU
      have hφd := (hφ.contMDiffAt hU).mdifferentiableAt (by simp)
      have h1 := G.mfderiv_mfderiv_proj_eq_zero hz
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb' =>
          disjoint_left.1 (isWallCurve_offCut_compl G).disjoint_boundary hW hb') hφd
        (by
          have h0 : ∀ y ∈ U, y ∉ G.offCut → φ y = 0 := fun y hy hyW => (hWU.subset ⟨hyW, hy⟩).2
          filter_upwards [hU] with y hy hyW
          rw [h0 y hy hyW, h0 _ (mem_of_mem_nhds hU) hW]) w hw
      have hl : HasDerivAt (fun t : ℝ => u + t * (v - u)) (v - u) (endTime e) := by
        simpa using ((hasDerivAt_id' (endTime e)).mul_const (v - u)).const_add u
      have h2 := (hder.comp (endTime e) hl).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
      have h3 := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
        ((hφd.hasMFDerivAt.comp _ ((G.proj_contMDiff k).mdifferentiableAt (x := g (endTime e))
          (by simp)).hasMFDerivAt).comp_hasMFDerivWithinAt _ hg.hasMFDerivWithinAt)
      have h4 : d * (v - u) = 0 := (uniqueDiffOn_Icc zero_lt_one _ ht₀).eq_deriv _
        (h2.congr (fun t ht => congrArg φ (hγ t ht)) (congrArg φ (hγ _ ht₀)))
        (HasDerivWithinAt.congr_deriv (HasFDerivWithinAt.hasDerivWithinAt h3) h1)
      exact mul_ne_zero hd (sub_ne_zero.2 huv.ne') h4

end Links5
