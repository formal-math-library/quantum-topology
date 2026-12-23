import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Manifold.TangentLine
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Deformations of the framing made linear near the ends of arcs

At an end of an arc a deformation of the framing only scales it, so near the end it stays
independent of the velocity when it is pulled towards the straight one between its first and last
fields.

## Main results

* `Canon.EmbeddedRibbonGraph.CarriesStrand.exists_linearNearEnds`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E'] in
/-- The velocity of a strand is continuous as a tangent vector at its point. -/
lemma continuousOn_velocityLift (T : EmbeddedRibbonGraph κ Coupon J N) (e : T.Strand) :
    ContinuousOn (fun t : ℝ ↦ (⟨T.curve e t, T.velocity e t⟩ : TangentBundle J N))
      (T.domain e) := by
  have h := ((T.contMDiffOn_curve e).continuousOn_tangentMapWithin (by simp)
    (T.uniqueMDiffOn_domain e))
  refine h.comp (f := fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) ?_ fun t ht ↦ ht
  exact ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)).continuousOn

/-- The deformation of the framing of a carried arc may be taken linear near the ends. -/
theorem CarriesStrand.exists_linearNearEnds {f : M → N} {T : EmbeddedRibbonGraph κ Coupon I M}
    {T' : EmbeddedRibbonGraph κ Coupon J N} {i : Fin T.numEdges} {i' : Fin T'.numEdges}
    (h : IntervalReparam) {F : ℝ × ℝ → TangentBundle J N}
    (H : CarriesStrand f T T' (Sum.inr i) (Sum.inr i') h.toFun {0, 1} F) :
    ∃ F', CarriesStrand f T T' (Sum.inr i) (Sum.inr i') h.toFun {0, 1} F' ∧
      ∀ b ∈ ({0, 1} : Set ℝ), ∀ᶠ t in 𝓝[Icc 0 1] b, ∀ u ∈ Icc (0 : ℝ) 1,
        F' (u, t) = lineBetween (F' (0, t)) (F' (1, t)) u := by
  obtain ⟨hcur, hs, hi, hb, ha⟩ := H
  set D : Set ℝ := Icc 0 1
  have h00 : (0 : ℝ) ∈ D := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ D := right_mem_Icc.2 zero_le_one
  have hproj : ∀ u ∈ D, ∀ t ∈ D, (F (u, t)).proj = T'.curve (Sum.inr i') (h.toFun t) :=
    fun u hu t ht ↦ (hi u hu t ht).1
  -- the deformation pulled towards the straight one
  let G : ℝ × ℝ × ℝ → TangentBundle J N := fun p ↦
    lineBetween (F (p.2.1, p.1)) (lineBetween (F (0, p.1)) (F (1, p.1)) p.2.1) p.2.2
  set S : Set (ℝ × ℝ × ℝ) := D ×ˢ (D ×ˢ D)
  have hline : ∀ p ∈ S, ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) J.tangent ∞ G S p := by
    intro p hp
    have hc : ∀ (g : ℝ × ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ g → MapsTo g S (D ×ˢ D) →
        ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) J.tangent ∞ (F ∘ g) S p := fun g hg hm ↦
      (hs _ (hm hp)).comp p (hg.contMDiff _).contMDiffWithinAt hm
    refine contMDiffWithinAt_lineBetween
      (hc (fun q ↦ (q.2.1, q.1)) (by fun_prop) fun q hq ↦ ⟨hq.2.1, hq.1⟩)
      (contMDiffWithinAt_lineBetween (hc (fun q ↦ (0, q.1)) (by fun_prop) fun q hq ↦ ⟨h00, hq.1⟩)
        (hc (fun q ↦ (1, q.1)) (by fun_prop) fun q hq ↦ ⟨h11, hq.1⟩)
        ((contDiff_fst.comp contDiff_snd).contMDiff _).contMDiffWithinAt hp fun q hq ↦
          (hproj 1 h11 q.1 hq.1).trans (hproj 0 h00 q.1 hq.1).symm)
      ((contDiff_snd.comp contDiff_snd).contMDiff _).contMDiffWithinAt hp fun q hq ↦ ?_
    exact (hproj 0 h00 q.1 hq.1).trans (hproj q.2.1 hq.2.1 q.1 hq.1).symm
  have hvel : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ (⟨T'.curve (Sum.inr i') (h.toFun p.1),
      T'.velocity (Sum.inr i') (h.toFun p.1)⟩ : TangentBundle J N)) S :=
    (T'.continuousOn_velocityLift (Sum.inr i')).comp
      (h.smooth.continuous.comp continuous_fst).continuousOn fun p hp ↦ h.mem_Icc hp.1
  -- at the ends all of these are positive multiples of the first field
  have hend : ∀ b ∈ ({0, 1} : Set ℝ), ∀ u ∈ D, ∀ l ∈ D,
      ∃ c : ℝ, 0 < c ∧ ((G (b, u, l)).2 : E') = c • ((F (0, b)).2 : E') := by
    intro b hb' u hu l hl
    obtain ⟨a, ha0, hau⟩ := ha u hu b hb'
    obtain ⟨a₁, ha₁, hau₁⟩ := ha 1 h11 b hb'
    have hc : (0 : ℝ) < (1 - l) * a + l * ((1 - u) + u * a₁) := by
      have h1 : (0 : ℝ) < (1 - u) + u * a₁ := by
        rcases hu.1.eq_or_lt with h' | h'
        · simp [← h']
        · nlinarith [hu.2, mul_pos h' ha₁]
      rcases hl.1.eq_or_lt with h' | h'
      · simpa [← h'] using ha0
      · nlinarith [hl.2, mul_pos h' h1, ha0.le]
    refine ⟨_, hc, ?_⟩
    show ((lineBetween (F (u, b)) (lineBetween (F (0, b)) (F (1, b)) u) l).2 : E') = _
    refine (lineBetween_snd _ _ _).trans ?_
    show ((1 - l) • (show E' from (F (u, b)).2) +
      l • (show E' from (lineBetween (F (0, b)) (F (1, b)) u).2) : E') = _
    rw [hau, show (show E' from (lineBetween (F (0, b)) (F (1, b)) u).2) =
      (1 - u) • (show E' from (F (0, b)).2) + u • (show E' from (F (1, b)).2) from
        lineBetween_snd _ _ _, hau₁]
    have key : ∀ x : E', (1 - l) • (a • x) + l • ((1 - u) • x + u • (a₁ • x)) =
        ((1 - l) * a + l * ((1 - u) + u * a₁)) • x := fun x ↦ by module
    exact key _
  -- near the ends they stay independent of the velocity
  have hnear : ∀ b ∈ ({0, 1} : Set ℝ), ∀ᶠ t in 𝓝 b, ∀ y ∈ D ×ˢ D, t ∈ D →
      LinearIndependent ℝ
        ![(T'.velocity (Sum.inr i') (h.toFun t) : E'), ((G (t, y)).2 : E')] := by
    intro b hb'
    have hbD : b ∈ D := by rcases hb' with rfl | rfl <;> assumption
    suffices h' : ∀ᶠ t in 𝓝 b, ∀ y ∈ D ×ˢ D, (y ∈ D ×ˢ D → t ∈ D → LinearIndependent ℝ
        ![(T'.velocity (Sum.inr i') (h.toFun t) : E'), ((G (t, y)).2 : E')]) from
      h'.mono fun t ht y hy ↦ ht y hy hy
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun y hy ↦ ?_
    have hS : (b, y) ∈ S := ⟨hbD, hy⟩
    obtain ⟨c, hc, hcv⟩ := hend b hb' y.1 hy.1 y.2 hy.2
    have hli : LinearIndependent ℝ
        ![(T'.velocity (Sum.inr i') (h.toFun b) : E'), ((G (b, y)).2 : E')] := by
      rw [show ((G (b, y)).2 : E') = c • ((F (0, b)).2 : E') from hcv]
      refine LinearIndependent.pair_iff.2 fun r s hrs ↦ ?_
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hi 0 h00 b hbD).2 r (s * c)
        (by erw [mul_smul]; exact hrs)
      exact ⟨h1, (mul_eq_zero.1 h2).resolve_right hc.ne'⟩
    have := eventually_linearIndependent_lifts (x := (b, y)) (hvel _ hS)
      (hline _ hS).continuousWithinAt (fun p hp ↦ hproj p.2.1 hp.2.1 p.1 hp.1) hS hli
    filter_upwards [eventually_nhdsWithin_iff.1 this] with p hp hpy hpt using hp ⟨hpt, hpy⟩
  obtain ⟨η₀, hη₀, hη₀g⟩ := Metric.eventually_nhds_iff.1 (hnear 0 (mem_insert _ _))
  obtain ⟨η₁, hη₁, hη₁g⟩ := Metric.eventually_nhds_iff.1 (hnear 1 (Or.inr rfl))
  set η := min (min η₀ η₁) (1 / 4)
  have hη : 0 < η := lt_min (lt_min hη₀ hη₁) (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  let σ := Real.smoothTransition
  let χ : ℝ → ℝ := fun t ↦ σ ((η - t) / (η / 2)) + σ ((t - (1 - η)) / (η / 2))
  have hχs : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).add
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hσ0 : ∀ x ≤ (0 : ℝ), σ (x / (η / 2)) = 0 := fun x hx ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx (half_pos hη).le)
  have hσ1 : ∀ x, η / 2 ≤ x → σ (x / (η / 2)) = 1 := fun x hx ↦
    Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hη)).2 hx)
  have hχ1 : ∀ t, t ≤ η / 2 ∨ 1 - η / 2 ≤ t → χ t = 1 := by
    rintro t (ht | ht)
    · show σ _ + σ _ = 1
      rw [hσ0 (t - (1 - η)) (by linarith), hσ1 _ (by linarith), add_zero]
    · show σ _ + σ _ = 1
      rw [hσ0 (η - t) (by linarith), hσ1 _ (by linarith), zero_add]
  have hχD : ∀ t, χ t ∈ D := fun t ↦ by
    rcases le_total t (1 / 2) with ht | ht
    · show σ _ + σ _ ∈ D
      rw [hσ0 (t - (1 - η)) (by linarith), add_zero]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · show σ _ + σ _ ∈ D
      rw [hσ0 (η - t) (by linarith), zero_add]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ0 : ∀ t, η ≤ t → t ≤ 1 - η → χ t = 0 := fun t ht ht' ↦ by
    show σ _ + σ _ = 0
    rw [hσ0 (η - t) (by linarith), hσ0 (t - (1 - η)) (by linarith), add_zero]
  let F' : ℝ × ℝ → TangentBundle J N := fun p ↦ G (p.2, p.1, χ p.2)
  have hF'0 : ∀ t ∈ D, F' (0, t) = F (0, t) := fun t ht ↦ by
    show lineBetween (F (0, t)) (lineBetween (F (0, t)) (F (1, t)) 0) (χ t) = _
    rw [lineBetween_zero]
    have key : ∀ (c : ℝ) (x : E'), (1 - c) • x + c • x = x := fun c x ↦ by module
    exact Bundle.TotalSpace.ext rfl (heq_of_eq ((lineBetween_snd _ _ _).trans (key _ _)))
  have hF'1 : ∀ t ∈ D, F' (1, t) = F (1, t) := fun t ht ↦ by
    show lineBetween (F (1, t)) (lineBetween (F (0, t)) (F (1, t)) 1) (χ t) = _
    rw [lineBetween_one _ _ ((hproj 1 h11 t ht).trans (hproj 0 h00 t ht).symm)]
    have key : ∀ (c : ℝ) (x : E'), (1 - c) • x + c • x = x := fun c x ↦ by module
    exact Bundle.TotalSpace.ext rfl (heq_of_eq ((lineBetween_snd _ _ _).trans (key _ _)))
  refine ⟨F', ⟨hcur, ?_, fun u hu t ht ↦ ⟨hproj u hu t ht, ?_⟩, fun t ht ↦ ⟨?_, ?_⟩,
    fun u hu t ht ↦ ?_⟩, fun b hb' ↦ ?_⟩
  · intro p hp
    have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ (q.2, q.1, χ q.2) :=
      contDiff_snd.prodMk (contDiff_fst.prodMk (hχs.comp contDiff_snd))
    have hm : MapsTo (fun q : ℝ × ℝ ↦ (q.2, q.1, χ q.2)) (D ×ˢ T.domain (Sum.inr i)) S :=
      fun q hq ↦ ⟨hq.2, hq.1, hχD _⟩
    exact (hline (p.2, p.1, χ p.2) ⟨hp.2, hp.1, hχD _⟩).comp p
      (hg.contMDiff p).contMDiffWithinAt hm
  · rcases lt_or_ge t η with hlt | hge
    · exact hη₀g (y := t) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        linarith [min_le_left (min η₀ η₁) (1 / 4), min_le_left η₀ η₁]) (u, χ t)
        ⟨hu, hχD t⟩ ht
    rcases lt_or_ge (1 - η) t with hlt' | hge'
    · exact hη₁g (y := t) (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.2, min_le_left (min η₀ η₁) (1 / 4), min_le_right η₀ η₁])
        (u, χ t) ⟨hu, hχD t⟩ ht
    · have : F' (u, t) = F (u, t) := by
        show lineBetween (F (u, t)) _ (χ t) = _
        rw [hχ0 t hge hge', lineBetween_zero]
      rw [this]
      exact (hi u hu t ht).2
  · rw [hF'0 t ht]
    exact (hb t ht).1
  · rw [hF'1 t ht]
    exact (hb t ht).2
  · have htD : t ∈ D := by rcases ht with rfl | rfl <;> assumption
    obtain ⟨c, hc, hcv⟩ := hend t ht u hu (χ t) (hχD t)
    rw [hF'0 t htD]
    exact ⟨c, hc, hcv⟩
  · have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] b, t ≤ η / 2 ∨ 1 - η / 2 ≤ t := by
      refine nhdsWithin_le_nhds ?_
      rcases hb' with rfl | rfl
      · exact (eventually_le_nhds (half_pos hη)).mono fun t ht ↦ Or.inl ht
      · exact (eventually_ge_nhds (show 1 - η / 2 < (1 : ℝ) by linarith)).mono
          fun t ht ↦ Or.inr ht
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htD u hu
    rw [hF'0 t htD, hF'1 t htD]
    show lineBetween (F (u, t)) _ (χ t) = _
    rw [hχ1 t ht]
    exact lineBetween_one _ _ ((hproj 0 h00 t htD).trans (hproj u hu t htD).symm)

end Canon.EmbeddedRibbonGraph

end
