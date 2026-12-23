/-
Families of germs of tangles are pushed to families transverse to the boundary.
-/
import Canon.Bridge.Proofs.Skein.Marked.GoodPush
import Canon.Bridge.Proofs.Skein.Marked.Parts
import Canon.Lemmas.Links5.Proofs.StatedTangle.Basic
import Canon.Lemmas.Skein.Wall.ThinBand
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime

/-!
# Pushing families of germs of tangles

The arcs of a tangle of bands may be tangent to the boundary at their ends.  An inward push of the
surface, run at the parameter `t` of an arc for a time proportional to `t (1 - t)`, makes them
transverse and fixes the ends.

## Main results

* `Links5.exists_pos_forall_isTangleGermFamily_push`: small pushes keep families of germs.
* `Links5.arcVelocity_push_ne_zero`: pushed arcs are transverse to the boundary.
* `Links5.exists_push`: families made transverse.
-/

noncomputable section

open Set Function Skein Skein.MarkedBridge Manifold
open Canon.Skein (arcVelocity endTime thickeningModel)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Bands with the ends of a germ of a tangle, which meet the boundary only there, are a germ of a
tangle when thinner bands form a system. -/
theorem isTangleGerm_of_thinBand {c : Fin n → ℝ × ℝ → F × ℝ} {a a' : Fin m → ℝ × ℝ → F × ℝ}
    (h : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hs : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a' j) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hb : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      a' j (t, s) ∈ thickeningModel.boundary (F × ℝ) ↔ t = 0 ∨ t = 1)
    (he : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s, a' j (t, s) = a j (t, s)) {w : ℝ} (hw : 0 < w)
    (hw' : IsBandSystem thickeningModel (thinBand w c) (thinBand w a')) :
    KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a' := by
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ bandRect := fun t ht => ⟨ht, by simp⟩
  have h0 : ∀ {k : ℕ} (b : Fin k → ℝ × ℝ → F × ℝ) i t, thinBand w b i (t, 0) = b i (t, 0) :=
    fun b i t => by rw [thinBand_apply, mul_zero]
  have hmem : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> simp
  refine ⟨h.closed, hs, fun j t ht => ?_, fun j j' t ht t' ht' e => ?_, fun i s j t ht e => ?_, hb,
    fun j t ht s => ?_, fun j t ht => ?_, fun j j' t ht t' ht' => ?_⟩
  · have hm : MapsTo (widthAffine 0 w) bandRect (Icc (0 : ℝ) 1 ×ˢ univ) :=
      fun p hp => ⟨hp.1, mem_univ _⟩
    have hp : widthAffine 0 w (t, 0) = (t, 0) := by simp
    have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (a' j) (Icc (0 : ℝ) 1 ×ˢ univ)
        (widthAffine 0 w (t, 0)) := (hs j).mdifferentiableOn (by simp) _ (hm (hr t ht))
    have hA := (hasFDerivAt_widthAffine 0 w (t, 0)).hasMFDerivAt.hasMFDerivWithinAt (s := bandRect)
    have hi := hw'.2.2.1 j (t, 0) (hr t ht)
    rw [show thinBand w a' j = a' j ∘ widthAffine 0 w from rfl,
      (hd.hasMFDerivWithinAt.comp _ hA hm).mfderivWithin
        (uniqueDiffOn_bandRect _ (hr t ht)).uniqueMDiffWithinAt, hp] at hi
    refine Injective.of_comp_right (g := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (w • ContinuousLinearMap.snd ℝ ℝ ℝ)) hi fun v => ⟨(v.1, w⁻¹ * v.2), Prod.ext rfl ?_⟩
    exact mul_inv_cancel_left₀ hw.ne' v.2
  · obtain ⟨hj, hp⟩ := hw'.2.2.2.1 j j' (t, 0) (hr t ht) (t', 0) (hr t' ht') (by rwa [h0, h0])
    exact ⟨hj, (Prod.ext_iff.1 hp).1⟩
  · exact disjoint_left.1 hw'.2.2.2.2.2 ⟨i, s, 0, by simp, rfl⟩
      (mem_iUnion.2 ⟨j, (t, 0), hr t ht, by rw [h0, h0, e]⟩)
  · rw [he j t ht, he j t ht]
    exact h.end_vertical j t ht s
  · rw [show (fun s => (a' j (t, s)).2) = fun s => (a j (t, s)).2 from
      funext fun s => congrArg Prod.snd (he j t ht s)]
    exact h.end_upward j t ht
  · rw [he j t ht, he j' t' ht']
    exact h.end_height j j' t ht t' ht'

/-- **Small pushes keep families of germs of tangles**, when the time of the push vanishes at the
ends of the arcs. -/
theorem exists_pos_forall_isTangleGermFamily_push [T2Space F] {C : ℝ → Fin n → ℝ × ℝ → F × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (h : KRel.IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) C A) {V : Set F}
    {Ψ : EuclideanHalfSpace 1 × F → F} (hΨ : IsInwardPush 2 V Ψ) {τ : Fin m → ℝ × ℝ → ℝ}
    (hτ : ∀ j, ContDiff ℝ ∞ (τ j)) (h0 : ∀ j u, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ τ j (u, t))
    (he : ∀ j u t, t = 0 ∨ t = 1 → τ j (u, t) = 0) :
    ∃ κ > 0, ∀ ε : ℝ, |ε| ≤ κ → KRel.IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) C
      fun u j => timedPush Ψ (fun p => ε ^ 2 * τ j (u, p.1)) (A u j) := by
  obtain ⟨w, hw, hthin⟩ := h.exists_pos_forall_isTangleParam_thinBand
  replace hthin := fun u hu => hthin u hu w hw le_rfl
  have hw2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, widthAffine 0 w q.2) :=
    contDiff_fst.prodMk ((contDiff_widthAffine 0 w).comp contDiff_snd)
  obtain ⟨κ, hκ, hsys⟩ := exists_pos_forall_isBandSystem_timedPush hΨ.contMDiff hΨ.zero
    hΨ.isInteriorPoint (C := fun u => thinBand w (C u)) (A := fun u => thinBand w (A u))
    ⟨fun i => (h.contMDiff i).comp hw2.contMDiff,
      fun j => (h.contMDiffOn j).comp hw2.contMDiff.contMDiffOn
        fun q hq => ⟨mem_univ _, hq.2.1, mem_univ _⟩⟩
    (fun u hu => (hthin u hu).1) (T := fun j e p => e.1 ^ 2 * τ j (e.2, p.1))
    (fun j => ((contDiff_fst.fst.pow 2).mul ((hτ j).comp
      (contDiff_fst.snd.prodMk contDiff_snd.fst))).contDiffOn)
    (fun j e p hp => ⟨mul_nonneg (sq_nonneg _) (h0 j _ _ hp.1),
      fun hpe => by rw [he j _ _ hpe, mul_zero]⟩) (fun _ _ p _ => by simp)
  refine ⟨κ, hκ, fun ε hε => ?_⟩
  have hs : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun q : ℝ × ℝ × ℝ =>
      timedPush Ψ (fun p => ε ^ 2 * τ j (q.1, p.1)) (A q.1 j) q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := fun j =>
    contMDiffOn_timedPush hΨ.contMDiff (T := fun (q : ℝ × ℝ × ℝ) p => ε ^ 2 * τ j (q.1, p.1))
      (contDiff_const.mul ((hτ j).comp (contDiff_fst.prodMk contDiff_snd.fst))).contDiffOn
      (fun q hq => mul_nonneg (sq_nonneg _) (h0 j _ _ hq.2.1)) (h.contMDiffOn j)
  refine ⟨h.contMDiff, hs, fun u hu => isTangleGerm_of_thinBand (h.isTangleGerm hu)
    (fun j => (hs j).comp (f := fun p : ℝ × ℝ => (u, p))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp⟩)
    (fun j t ht s => timedPush_mem_boundary_iff hΨ.zero hΨ.isInteriorPoint
      ((h.isTangleGerm hu).mem_boundary_iff j t ht s) fun hte => ?_)
    (fun j t ht s => timedPush_of_eq_zero hΨ.zero _ ?_) hw (hsys ε hε u hu).1⟩
  · rw [he j _ _ hte, mul_zero]
  · show ε ^ 2 * τ j (u, t) = 0
    rw [he j u t ht, mul_zero]

/-- **Pushed arcs are transverse to the boundary** at an end where they were so, or where the push
moves the end point inwards and the time of the push has a derivative. -/
theorem arcVelocity_push_ne_zero {V : Set F} {Ψ : EuclideanHalfSpace 1 × F → F}
    (hΨ : IsInwardPush 2 V Ψ) {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g (Icc (0 : ℝ) 1 ×ˢ univ)) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ τ t) {b : Bool}
    (hb : (𝓡∂ 2).IsBoundaryPoint (g (endTime b, 0)).1) (he : τ (endTime b) = 0)
    (h : (arcVelocity (fun t => g (t, 0)) (endTime b)).1 0 ≠ 0 ∨
      (g (endTime b, 0)).1 ∈ V ∧ deriv τ (endTime b) ≠ 0) :
    (arcVelocity (fun t => timedPush Ψ (fun p => τ p.1) g (t, 0)) (endTime b)).1 0 ≠ 0 := by
  have ht := Canon.Skein.endTime_mem b
  have hp : ((endTime b, 0) : ℝ × ℝ) ∈ bandRect := ⟨ht, by simp⟩
  have hsub : bandRect ⊆ Icc (0 : ℝ) 1 ×ˢ univ := fun p hp => ⟨hp.1, mem_univ _⟩
  have hτ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => τ p.1 := hτ.comp contDiff_fst
  -- the velocities of the cores
  have hvel : ∀ {f : ℝ × ℝ → F × ℝ}, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ f bandRect →
      arcVelocity (fun t => f (t, 0)) (endTime b) = bandVel f (endTime b, 0) := fun {f} hf => by
    have hd : derivWithin (fun t : ℝ => (t, (0 : ℝ))) (Icc 0 1) (endTime b) = (1, 0) :=
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one _ ht)
    rw [arcVelocity_comp hf (γ := fun t => (t, 0)) (by fun_prop) (fun t ht => ⟨ht, by simp⟩) ht, hd,
      one_smul, zero_smul, add_zero]
  have hd : HasDerivAt τ (deriv τ (endTime b)) (endTime b) :=
    (hτ.differentiable (by simp) _).hasDerivAt
  have hfd : fderivWithin ℝ (fun p : ℝ × ℝ => τ p.1) bandRect (endTime b, 0) (1, 0) =
      deriv τ (endTime b) := by
    show fderivWithin ℝ (τ ∘ Prod.fst) bandRect (endTime b, 0) (1, 0) = _
    rw [(hd.comp_hasFDerivAt (endTime b, (0 : ℝ)) hasFDerivAt_fst).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_bandRect _ hp)]
    simp
  have hP : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (timedPush Ψ (fun p => τ p.1) g) bandRect :=
    contMDiffOn_timedPush hΨ.contMDiff (q := id) hτ'.contDiffOn (fun q hq => h0 _ hq.1)
      (hg.mono hsub)
  rw [hvel (hg.mono hsub)] at h
  rw [hvel hP, bandVel_timedPush_normal hΨ.contMDiff hΨ.zero (hg.mono hsub) hτ'.contDiffOn
    (fun q hq => h0 _ hq.1) hp he, hfd]
  -- the signs
  have h1 := bandVel_normal_sign (hg.mono hsub) hp hb
  have h2 : 0 ≤ (1 - 2 * endTime b) * deriv τ (endTime b) := by
    have hmin : IsMinOn τ (Icc 0 1) (endTime b) := fun t ht => by
      show τ (endTime b) ≤ τ t
      rw [he]
      exact h0 t ht
    simpa using hmin.localize.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt
      (y := 1 - 2 * endTime b) (mem_posTangentConeAt_of_segment_subset
        ((convex_Icc 0 1).segment_subset ht (by cases b <;> norm_num [endTime])))
  have h3 := hΨ.normalSpeed_nonneg _ hb
  have hs : 1 - 2 * endTime b ≠ 0 := by cases b <;> norm_num [endTime]
  refine right_ne_zero_of_mul (a := 1 - 2 * endTime b) (ne_of_gt ?_)
  rw [mul_add, ← mul_assoc]
  rcases h with h | ⟨hV, h⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h2 h3) (h1.lt_of_ne' (mul_ne_zero hs h))
  · exact add_pos_of_pos_of_nonneg (mul_pos (h2.lt_of_ne' (mul_ne_zero hs h))
      (hΨ.normalSpeed_pos _ hb hV)) h1

/-- **Families of germs of tangles are made transverse to the boundary**, at the times where the
function `r` is not zero.  The heights do not change, and neither do the other members of the
family. -/
theorem exists_push [T2Space F] {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (h : KRel.IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) C A) {r : ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r) :
    ∃ A' : ℝ → Fin m → ℝ × ℝ → F × ℝ,
      KRel.IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) C A' ∧
      (∀ u j p, (A' u j p).2 = (A u j p).2) ∧ (∀ u, r u = 0 → A' u = A u) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, r u ≠ 0 → ∀ j b,
        (arcVelocity (fun t => A' u j (t, 0)) (endTime b)).1 0 ≠ 0 := by
  have hK : IsCompact (⋃ j, (fun p : ℝ × ℝ => (A p.1 j (p.2, 0)).1) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    isCompact_iUnion fun j => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn <|
      continuous_fst.comp_continuousOn ((h.contMDiffOn j).continuousOn.comp
        (f := fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ))) (by fun_prop)
        fun p hp => ⟨mem_univ _, hp.2, mem_univ _⟩)
  obtain ⟨V, Ψ, -, hV, hΨ⟩ := exists_isInwardPush_of_isCompact (n := 2) hK
  have hpos : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ r u ^ 2 * (t * (1 - t)) := fun u t ht =>
    mul_nonneg (sq_nonneg _) (mul_nonneg ht.1 (sub_nonneg.2 ht.2))
  obtain ⟨κ, hκ, hA⟩ := exists_pos_forall_isTangleGermFamily_push h hΨ
    (τ := fun _ p => r p.1 ^ 2 * (p.2 * (1 - p.2))) (fun _ => by fun_prop) (fun _ => hpos)
    fun _ _ t ht => by rcases ht with rfl | rfl <;> simp
  refine ⟨_, hA κ (abs_of_pos hκ).le, fun _ _ _ => rfl, fun u hu => ?_, fun u hu hru j b => ?_⟩
  · funext j p
    exact timedPush_of_eq_zero hΨ.zero _ (by simp [hu])
  · have hb := Canon.Skein.endTime_mem b
    have he : endTime b = 0 ∨ endTime b = 1 := by cases b <;> simp [endTime]
    refine arcVelocity_push_ne_zero hΨ ((h.isTangleGerm hu).contMDiffOn j)
      (τ := fun t => κ ^ 2 * (r u ^ 2 * (t * (1 - t)))) (by fun_prop)
      (fun t ht => mul_nonneg (sq_nonneg _) (hpos u t ht))
      (mem_boundary_thickening.1 (((h.isTangleGerm hu).mem_boundary_iff j _ hb 0).2 he)) ?_
      (.inr ⟨hV (mem_iUnion.2 ⟨j, (u, endTime b), ⟨hu, hb⟩, rfl⟩), ?_⟩)
    · rcases he with he | he <;> simp [he]
    · have hd : HasDerivAt (fun t => κ ^ 2 * (r u ^ 2 * (t * (1 - t))))
          (κ ^ 2 * (r u ^ 2 * (1 * (1 - endTime b) + endTime b * -1))) (endTime b) :=
        (((hasDerivAt_id _).mul ((hasDerivAt_id _).const_sub 1)).const_mul _).const_mul _
      rw [hd.deriv]
      rcases he with he | he <;> simp [he, hκ.ne', hru]

end Links5
