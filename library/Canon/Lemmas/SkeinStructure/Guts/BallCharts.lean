/-
Charts of a ball with a given disc or band on its sphere.
-/
import Canon.Lemmas.SkeinStructure.Guts.SphereCaps
import Canon.Lemmas.Topology.BallCuts
import Canon.Lemmas.Topology.BallGluing

/-!
# Charts of a ball from its sphere

The cylinder `D × [-1, 1]` is the closed unit ball of `ℂ × ℝ`.  A ball is carried onto it with a
given disc of its sphere on the bottom, or with a given band on the middle of the side.

## Main results

* `SkeinStructure.Guts.exists_cylinder_homeomorph`: the cylinder `D × I` is that ball.
* `SkeinStructure.Guts.exists_ballChart`: an injective map of the sphere extends to a chart.
* `SkeinStructure.Guts.exists_ballChart_of_disc`, `SkeinStructure.Guts.exists_ballChart_of_band`.
-/

open Set Metric Topology BallCut
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {B T : Set X}

/-- The sphere of the cylinder. -/
theorem mem_sphere_cylinder {p : ℂ × ℝ} :
    p ∈ sphere (0 : ℂ × ℝ) 1 ↔ ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1 ∧ (‖p.1‖ = 1 ∨ |p.2| = 1) := by
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs]
  constructor
  · intro h
    refine ⟨h ▸ le_max_left _ _, h ▸ le_max_right _ _, ?_⟩
    rcases max_choice ‖p.1‖ |p.2| with e | e <;> rw [e] at h <;> tauto
  · rintro ⟨h1, h2, h | h⟩
    · rw [h] at *
      exact max_eq_left h2
    · rw [h] at *
      exact max_eq_right h1

/-- The sphere of a ball is an embedded sphere. -/
theorem exists_sphereParam (hB : IsBallPair (ℂ × ℝ) B T) :
    ∃ ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X, IsEmbedding ι ∧ range ι = B ∩ T := by
  obtain ⟨a, ha⟩ := hB
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq
    (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ × ℝ) (by simp [Complex.finrank_real_complex])
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero])
    (convex_closedBall (0 : ℂ × ℝ) 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : ℂ × ℝ) one_ne_zero])
  simp only [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at he
  let i : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X := fun p =>
    a.symm (e ⟨p, sphere_subset_closedBall p.2⟩)
  refine ⟨i, ?_, Subset.antisymm ?_ fun x hx => ?_⟩
  · exact IsEmbedding.subtypeVal.comp (a.symm.isEmbedding.comp
      (e.isEmbedding.comp (IsEmbedding.inclusion sphere_subset_closedBall)))
  · rintro _ ⟨p, rfl⟩
    refine ⟨(a.symm _).2, (ha _).2 ?_⟩
    rw [a.apply_symm_apply]
    exact (he _).1 (mem_sphere_zero_iff_norm.1 p.2)
  · have hn := (ha ⟨x, hx.1⟩).1 hx.2
    refine ⟨⟨e.symm (a ⟨x, hx.1⟩), mem_sphere_zero_iff_norm.2 ((he _).2 ?_)⟩, ?_⟩
    · rw [e.apply_symm_apply]
      exact hn
    · simp [i]

/-- An injective map from the sphere of the cylinder into the sphere of a ball extends to a
chart of the ball. -/
theorem exists_ballChart (hB : IsBallPair (ℂ × ℝ) B T) {g : ℂ × ℝ → X}
    (hg : ContinuousOn g (sphere 0 1)) (hgi : InjOn g (sphere 0 1))
    (hgm : MapsTo g (sphere 0 1) (B ∩ T)) :
    ∃ c : closedBall (0 : ℂ × ℝ) 1 ≃ₜ B, (∀ p, (c p : X) ∈ T ↔ ‖(p : ℂ × ℝ)‖ = 1) ∧
      ∀ p : closedBall (0 : ℂ × ℝ) 1, ‖(p : ℂ × ℝ)‖ = 1 → (c p : X) = g p := by
  obtain ⟨ι, hι, hιr⟩ := exists_sphereParam hB
  obtain ⟨ι', hι', hι'r⟩ := exists_sphereParam (B := closedBall (0 : ℂ × ℝ) 1)
    (T := {p : ℂ × ℝ | ‖p‖ = 1}) ⟨Homeomorph.refl _, fun _ => Iff.rfl⟩
  have hset : closedBall (0 : ℂ × ℝ) 1 ∩ {p : ℂ × ℝ | ‖p‖ = 1} = sphere 0 1 := by
    ext p
    simp +contextual
  rw [hset] at hι'r
  -- the map between the two spheres is onto
  let f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun q => hι.toHomeomorph.symm ⟨g (ι' q), hιr ▸ hgm (hι'r ▸ mem_range_self q)⟩
  have hιf : ∀ q, ι (f q) = g (ι' q) := fun q =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply _)
  have hfc : Continuous f := hι.toHomeomorph.symm.continuous.comp ((hg.comp_continuous
    hι'.continuous fun q => hι'r ▸ mem_range_self q).subtype_mk _)
  have hfi : Function.Injective f := fun q q' h => hι'.injective
    (hgi (hι'r ▸ mem_range_self q) (hι'r ▸ mem_range_self q') (by rw [← hιf, h, hιf]))
  have hsurj : SurjOn g (sphere 0 1) (B ∩ T) := by
    rw [← hιr]
    rintro _ ⟨q, rfl⟩
    obtain ⟨q', rfl⟩ := surjective_of_injective_sphere hfc hfi q
    exact ⟨ι' q', hι'r ▸ mem_range_self q', (hιf q').symm⟩
  obtain ⟨a, ha⟩ := hB
  let φ : sphere (0 : ℂ × ℝ) 1 → sphere (0 : ℂ × ℝ) 1 := fun p =>
    ⟨a ⟨g p, (hgm p.2).1⟩, mem_sphere_zero_iff_norm.2 ((ha ⟨g p, _⟩).1 (hgm p.2).2)⟩
  have hφc : Continuous φ := (continuous_subtype_val.comp (a.continuous.comp
    ((hg.comp_continuous continuous_subtype_val fun p => p.2).subtype_mk _))).subtype_mk _
  have hφb : Function.Bijective φ := by
    refine ⟨fun p q h => ?_, fun y => ?_⟩
    · have h' : a ⟨g p, (hgm p.2).1⟩ = a ⟨g q, (hgm q.2).1⟩ :=
        Subtype.ext (congrArg Subtype.val h :)
      exact Subtype.ext (hgi p.2 q.2 (congrArg Subtype.val (a.injective h')))
    · obtain ⟨p, hp, hpy⟩ := hsurj (show (a.symm ⟨y, sphere_subset_closedBall y.2⟩ : X) ∈ B ∩ T
        from ⟨(a.symm _).2, (ha _).2 (by
          rw [a.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 y.2)⟩)
      exact ⟨⟨p, hp⟩, Subtype.ext (by simp [φ, hpy])⟩
  let φh : sphere (0 : ℂ × ℝ) 1 ≃ₜ sphere (0 : ℂ × ℝ) 1 :=
    hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφb)
  refine ⟨(Homeomorph.radialExtensionClosedBall φh).trans a.symm, fun p => ?_, fun p hp => ?_⟩
  · rw [ha]
    simp only [Homeomorph.trans_apply, a.apply_symm_apply, Homeomorph.coe_radialExtensionClosedBall]
    rw [Homeomorph.norm_radialExtension]
  · have hk : Homeomorph.radialExtensionClosedBall φh p =
        a ⟨g p, (hgm (mem_sphere_zero_iff_norm.2 hp)).1⟩ := by
      refine Subtype.ext ?_
      rw [Homeomorph.coe_radialExtensionClosedBall]
      exact Homeomorph.radialExtension_of_mem_sphere φh ⟨p, mem_sphere_zero_iff_norm.2 hp⟩
    simp [hk]

/-- An embedded circle in the sphere of a ball and a point off it give a disc with the given rim,
which avoids the connected sets through the point that miss the circle. -/
theorem exists_cap_of_ball (hB : IsBallPair (ℂ × ℝ) B T) {γ : Circle → X} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hγm : ∀ u, γ u ∈ B ∩ T) {o : X} (ho : o ∈ B ∩ T)
    (hoγ : o ∉ range γ) :
    ∃ f : ℂ → X, ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
      MapsTo f (closedBall 0 1) (B ∩ T) ∧ (∀ u : Circle, f u = γ u) ∧
      ∀ C ⊆ B ∩ T, IsPreconnected C → o ∈ C → Disjoint C (range γ) →
        ∀ z ∈ closedBall (0 : ℂ) 1, f z ∉ C := by
  obtain ⟨ι, hι, hιr⟩ := exists_sphereParam hB
  let γ' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun u =>
    hι.toHomeomorph.symm ⟨γ u, hιr ▸ hγm u⟩
  have hιγ : ∀ u, ι (γ' u) = γ u := fun u =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply _)
  obtain ⟨o', rfl⟩ : o ∈ range ι := hιr ▸ ho
  obtain ⟨f, hfc, hfi, hfb, hfC⟩ := exists_cap (γ := γ') (o := o')
    (hι.toHomeomorph.symm.continuous.comp (hγ.subtype_mk _))
    (fun u v h => hinj (by rw [← hιγ, h, hιγ])) (fun ⟨u, hu⟩ => hoγ ⟨u, hu ▸ (hιγ u).symm⟩)
  refine ⟨ι ∘ f, hι.continuous.comp_continuousOn hfc, hι.injective.injOn.comp hfi (mapsTo_univ _ _),
    fun z _ => hιr ▸ mem_range_self _, fun u => by simp [hfb, hιγ],
    fun C hC hCp hoC hCγ z hz hzC => ?_⟩
  refine hfC (ι ⁻¹' C) ?_ hoC ?_ z hz hzC
  · rw [← hι.isInducing.isPreconnected_image, image_preimage_eq_of_subset (hιr ▸ hC)]
    exact hCp
  · rw [disjoint_left]
    rintro q hq ⟨u, rfl⟩
    exact disjoint_left.1 hCγ hq ⟨u, (hιγ u).symm⟩

/-- An embedded disc in the sphere of a ball is the bottom of a chart of the ball. -/
theorem exists_ballChart_of_disc (hB : IsBallPair (ℂ × ℝ) B T) {e : ℂ → X}
    (he : ContinuousOn e (closedBall 0 1)) (hei : InjOn e (closedBall 0 1))
    (hem : MapsTo e (closedBall 0 1) (B ∩ T)) :
    ∃ c : closedBall (0 : ℂ × ℝ) 1 ≃ₜ B, (∀ p, (c p : X) ∈ T ↔ ‖(p : ℂ × ℝ)‖ = 1) ∧
      ∀ p : closedBall (0 : ℂ × ℝ) 1, (p : ℂ × ℝ).2 = -1 → (c p : X) = e (p : ℂ × ℝ).1 := by
  have hcirc : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨f, hfc, hfi, hfm, hfb, hfC⟩ := exists_cap_of_ball hB (γ := fun u => e u)
    (he.comp_continuous continuous_subtype_val hcirc)
    (fun u v h => Circle.coe_injective (hei (hcirc u) (hcirc v) h)) (fun u => hem (hcirc u))
    (hem (ball_subset_closedBall h0)) (by
      rintro ⟨u, hu⟩
      exact Circle.coe_ne_zero u (hei (hcirc u) (ball_subset_closedBall h0) hu))
  have hfe : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∉ e '' ball 0 1 := by
    refine hfC _ (image_subset_iff.2 fun z hz => hem (ball_subset_closedBall hz))
      ((convex_ball (0 : ℂ) 1).isPreconnected.image _ (he.mono ball_subset_closedBall))
      (mem_image_of_mem _ h0) (disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩ ⟨u, hu⟩
    rw [← hei (hcirc u) (ball_subset_closedBall hz) hu, mem_ball_zero_iff, Circle.norm_coe] at hz
    exact lt_irrefl _ hz
  classical
  let g : ℂ × ℝ → X := fun p => if p.2 ≤ -1 then e p.1 else f ((3 / 4 - p.2 / 4 : ℝ) * p.1)
  have hscale : ∀ p : ℂ × ℝ, |p.2| ≤ 1 → ‖((3 / 4 - p.2 / 4 : ℝ) : ℂ) * p.1‖ =
      (3 / 4 - p.2 / 4) * ‖p.1‖ := fun p hp => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(abs_le.1 hp).2])]
  have hin : ∀ p ∈ sphere (0 : ℂ × ℝ) 1,
      ((3 / 4 - p.2 / 4 : ℝ) : ℂ) * p.1 ∈ closedBall (0 : ℂ) 1 := fun p hp => by
    obtain ⟨h1, h2, -⟩ := mem_sphere_cylinder.1 hp
    rw [mem_closedBall_zero_iff, hscale p h2]
    nlinarith [norm_nonneg p.1, (abs_le.1 h2).1, (abs_le.1 h2).2]
  -- on the bottom `g` is the disc, on the rest of the sphere it is the cap
  have hlow : EqOn g (fun p => e p.1) {p | p.2 = -1} := fun p hp => by
    simp [g, (mem_ofPred.1 hp).le]
  have hrest : EqOn g (fun p => f ((3 / 4 - p.2 / 4 : ℝ) * p.1))
      (sphere 0 1 ∩ {p | ‖p.1‖ = 1 ∨ p.2 = 1}) := by
    rintro p ⟨hp, hp'⟩
    by_cases h : p.2 ≤ -1
    · have h2 : p.2 = -1 := le_antisymm h (abs_le.1 (mem_sphere_cylinder.1 hp).2.1).1
      have h1 : ‖p.1‖ = 1 := hp'.resolve_right (by linarith)
      have := hfb ⟨p.1, mem_sphere_zero_iff_norm.2 h1⟩
      simp only [g, if_pos h, h2]
      norm_num
      exact this.symm
    · simp only [g, if_neg h]
  have hsplit : sphere (0 : ℂ × ℝ) 1 =
      sphere 0 1 ∩ {p | p.2 = -1} ∪ sphere 0 1 ∩ {p | ‖p.1‖ = 1 ∨ p.2 = 1} := by
    refine Subset.antisymm (fun p hp => ?_) (union_subset inter_subset_left inter_subset_left)
    obtain ⟨-, -, h | h⟩ := mem_sphere_cylinder.1 hp
    · exact Or.inr ⟨hp, Or.inl h⟩
    · rcases eq_or_eq_neg_of_abs_eq h with h | h
      exacts [Or.inr ⟨hp, Or.inr h⟩, Or.inl ⟨hp, h⟩]
  have hgc : ContinuousOn g (sphere 0 1) := by
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_sphere.inter (isClosed_eq continuous_snd continuous_const))
      (isClosed_sphere.inter ((isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_eq continuous_snd continuous_const)))
    · refine ContinuousOn.congr ?_ (hlow.mono inter_subset_right)
      exact he.comp continuousOn_fst fun p hp =>
        mem_closedBall_zero_iff.2 (mem_sphere_cylinder.1 hp.1).1
    · refine ContinuousOn.congr ?_ hrest
      exact hfc.comp (by fun_prop) fun p hp => hin p hp.1
  have hball : ∀ p ∈ sphere (0 : ℂ × ℝ) 1, ¬p.2 ≤ -1 →
      ((3 / 4 - p.2 / 4 : ℝ) : ℂ) * p.1 ∈ ball (0 : ℂ) 1 := fun p hp h => by
    obtain ⟨h1, h2, -⟩ := mem_sphere_cylinder.1 hp
    rw [mem_ball_zero_iff, hscale p h2]
    nlinarith [norm_nonneg p.1, (abs_le.1 h2).2, lt_of_not_ge h]
  have hcross : ∀ p ∈ sphere (0 : ℂ × ℝ) 1, ∀ q ∈ sphere (0 : ℂ × ℝ) 1,
      p.2 ≤ -1 → ¬q.2 ≤ -1 → e p.1 ≠ f ((3 / 4 - q.2 / 4 : ℝ) * q.1) := by
    intro p hp q hq hp2 hq2 h
    rcases (mem_sphere_cylinder.1 hp).1.lt_or_eq with h1 | h1
    · exact hfe _ (hin q hq) (h ▸ mem_image_of_mem e (mem_ball_zero_iff.2 h1))
    · have h3 := hfb ⟨p.1, mem_sphere_zero_iff_norm.2 h1⟩
      have h4 := hfi (hcirc _) (hin q hq) (h3.trans h)
      exact absurd (mem_ball_zero_iff.1 (h4 ▸ hball q hq hq2)) (by rw [h1]; exact lt_irrefl 1)
  have hgi : InjOn g (sphere 0 1) := by
    intro p hp q hq h
    by_cases hp2 : p.2 ≤ -1 <;> by_cases hq2 : q.2 ≤ -1 <;>
      simp only [g, if_pos, if_neg, hp2, hq2, not_false_iff] at h
    · have hz := hei (mem_closedBall_zero_iff.2 (mem_sphere_cylinder.1 hp).1)
        (mem_closedBall_zero_iff.2 (mem_sphere_cylinder.1 hq).1) h
      have hp3 := (abs_le.1 (mem_sphere_cylinder.1 hp).2.1).1
      have hq3 := (abs_le.1 (mem_sphere_cylinder.1 hq).2.1).1
      exact Prod.ext hz (by linarith)
    · exact absurd h (hcross p hp q hq hp2 hq2)
    · exact absurd h.symm (hcross q hq p hp hq2 hp2)
    · have hm := hfi (hin p hp) (hin q hq) h
      obtain ⟨hp1, hp3, hp4⟩ := mem_sphere_cylinder.1 hp
      obtain ⟨hq1, hq3, hq4⟩ := mem_sphere_cylinder.1 hq
      have hn : (3 / 4 - p.2 / 4) * ‖p.1‖ = (3 / 4 - q.2 / 4) * ‖q.1‖ := by
        rw [← hscale p hp3, ← hscale q hq3, hm]
      have hpq : p.2 = q.2 := by
        have top : ∀ r : ℂ × ℝ, |r.2| ≤ 1 → ¬r.2 ≤ -1 → (‖r.1‖ = 1 ∨ |r.2| = 1) →
            ‖r.1‖ = 1 ∨ r.2 = 1 := fun r _ hr hr' => hr'.imp_right fun h =>
          (eq_or_eq_neg_of_abs_eq h).resolve_right fun h => hr h.le
        have hpl := (abs_le.1 hp3).2
        have hql := (abs_le.1 hq3).2
        rcases top p hp3 hp2 hp4 with hp5 | hp5 <;> rcases top q hq3 hq2 hq4 with hq5 | hq5
        · rw [hp5, hq5] at hn; linarith
        · rw [hp5, hq5] at hn; nlinarith
        · rw [hp5, hq5] at hn; nlinarith
        · rw [hp5, hq5]
      rw [hpq] at hm
      have hne : ((3 / 4 - q.2 / 4 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (by linarith [(abs_le.1 hq3).2])
      exact Prod.ext (mul_left_cancel₀ hne hm) hpq
  obtain ⟨c, hc, hcg⟩ := exists_ballChart hB hgc hgi fun p hp => by
    by_cases h : p.2 ≤ -1
    · simp only [g, if_pos h]
      exact hem (mem_closedBall_zero_iff.2 (mem_sphere_cylinder.1 hp).1)
    · simp only [g, if_neg h]
      exact hfm (hin p hp)
  refine ⟨c, hc, fun p hp => ?_⟩
  have hps : ‖(p : ℂ × ℝ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 p.2) (by
    simp [Prod.norm_def, hp])
  rw [hcg p hps]
  exact hlow hp

/-- A band in the sphere of a ball is the middle of the side of a chart of the ball. -/
theorem exists_ballChart_of_band (hB : IsBallPair (ℂ × ℝ) B T) {β : ℂ × ℝ → X}
    (hβ : ContinuousOn β (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)))
    (hβi : InjOn β (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)))
    (hβm : MapsTo β (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) (B ∩ T)) :
    ∃ c : closedBall (0 : ℂ × ℝ) 1 ≃ₜ B, (∀ p, (c p : X) ∈ T ↔ ‖(p : ℂ × ℝ)‖ = 1) ∧
      ∀ p : closedBall (0 : ℂ × ℝ) 1, ‖(p : ℂ × ℝ).1‖ = 1 → |(p : ℂ × ℝ).2| ≤ 1 / 2 →
        (c p : X) = β p := by
  set W : Set (ℂ × ℝ) := sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2) with hW
  have hmem : ∀ (u : Circle) (h : ℝ), |h| ≤ 1 / 2 → ((u : ℂ), h) ∈ W := fun u h hh =>
    ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), by linarith [(abs_le.1 hh).1],
      by linarith [(abs_le.1 hh).2]⟩
  have hinW : ∀ {p : ℂ × ℝ}, p ∈ W → ‖p.1‖ = 1 ∧ -1 / 2 ≤ p.2 ∧ p.2 ≤ 1 / 2 := fun hp =>
    ⟨mem_sphere_zero_iff_norm.1 hp.1, hp.2.1, hp.2.2⟩
  have hcirc : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
  have hhalf : ∀ s : ℝ, |s| = 1 / 2 → ∃ f : ℂ → X, ContinuousOn f (closedBall 0 1) ∧
      InjOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) (B ∩ T) ∧
      (∀ u : Circle, f u = β (u, s)) ∧
      (∀ C ⊆ B ∩ T, IsPreconnected C → β (((1 : Circle) : ℂ), 0) ∈ C →
        Disjoint C (range fun u : Circle => β (u, s)) → ∀ z ∈ closedBall (0 : ℂ) 1, f z ∉ C) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p ∈ W, p.2 ≠ s → f z ≠ β p := by
    intro s hs
    have hw := fun u => hmem u s hs.le
    have h0 := hmem 1 0 (by norm_num)
    obtain ⟨f, hfc, hfi, hfm, hfb, hfC⟩ := exists_cap_of_ball hB (γ := fun u => β (u, s))
      (hβ.comp_continuous (by fun_prop) hw)
      (fun u v h => Circle.coe_injective (congrArg Prod.fst (hβi (hw u) (hw v) h)))
      (fun u => hβm (hw u)) (hβm h0) (by
        rintro ⟨u, hu⟩
        have := congrArg Prod.snd (hβi (hw u) h0 hu)
        rw [show s = 0 from this] at hs
        norm_num at hs)
    refine ⟨f, hfc, hfi, hfm, hfb, hfC, fun z hz p hp hps h => ?_⟩
    have hI : IsPreconnected (Icc (-1 / 2 : ℝ) (1 / 2) \ {s}) := by
      rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
      · rw [Icc_sdiff_right]
        exact isPreconnected_Ico
      · rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num, Icc_sdiff_left]
        exact isPreconnected_Ioc
    have hsub : sphere (0 : ℂ) 1 ×ˢ (Icc (-1 / 2 : ℝ) (1 / 2) \ {s}) ⊆ W :=
      prod_mono le_rfl sdiff_subset
    refine hfC (β '' (sphere (0 : ℂ) 1 ×ˢ (Icc (-1 / 2 : ℝ) (1 / 2) \ {s})))
      ((image_mono hsub).trans hβm.image_subset) ?_ ⟨(((1 : Circle) : ℂ), 0), ⟨h0.1, h0.2, ?_⟩, rfl⟩
      ?_ z hz (h ▸ mem_image_of_mem β ⟨hp.1, hp.2, hps⟩)
    · refine (IsPreconnected.prod ?_ hI).image _ (hβ.mono hsub)
      exact isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1
    · intro h0s
      have h' : (0 : ℝ) = s := h0s
      rw [← h'] at hs
      norm_num at hs
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ ⟨u, hu⟩
      exact hq.2.2 (congrArg Prod.snd (hβi (hw u) (hsub hq) hu)).symm
  obtain ⟨fp, hpc, hpi, hpm, hpb, -, hpW⟩ := hhalf (1 / 2) (by norm_num)
  obtain ⟨fn, hnc, hni, hnm, hnb, hnC, hnW⟩ := hhalf (-1 / 2) (by norm_num)
  have hpn : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, fp z ≠ fn w := by
    -- the cap at one end lies with the band beyond the rim of the other cap
    intro z hz w hw h
    have hlow : sphere (0 : ℂ) 1 ×ˢ Ioc (-1 / 2 : ℝ) (1 / 2) ⊆ W :=
      prod_mono le_rfl Ioc_subset_Icc_self
    refine hnC (fp '' closedBall 0 1 ∪ β '' (sphere 0 1 ×ˢ Ioc (-1 / 2) (1 / 2)))
      (union_subset hpm.image_subset ((image_mono hlow).trans hβm.image_subset)) ?_
      (Or.inr (mem_image_of_mem _ ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe 1),
        by norm_num, by norm_num⟩)) ?_ w hw (h ▸ Or.inl (mem_image_of_mem fp hz))
    · refine IsPreconnected.union (fp ((1 : Circle) : ℂ)) (mem_image_of_mem _ (hcirc 1)) ?_
        ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ hpc)
        ((IsPreconnected.prod ?_ isPreconnected_Ioc).image _ (hβ.mono hlow))
      · rw [hpb]
        exact mem_image_of_mem _ ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe 1), by norm_num,
          by norm_num⟩
      · exact isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1
    · refine disjoint_left.2 ?_
      rintro _ (⟨x, hx, rfl⟩ | ⟨q, hq, rfl⟩) ⟨u, hu⟩
      · exact hpW x hx _ (hmem u (-1 / 2) (by norm_num)) (by norm_num) hu.symm
      · exact hq.2.1.ne (congrArg Prod.snd (hβi (hmem u (-1 / 2) (by norm_num)) (hlow hq) hu))
  -- the three zones
  set Zp : Set (ℂ × ℝ) := sphere 0 1 ∩ {p | 1 / 2 ≤ p.2} with hZp
  set Zn : Set (ℂ × ℝ) := sphere 0 1 ∩ {p | p.2 ≤ -1 / 2} with hZn
  set Zm : Set (ℂ × ℝ) := sphere 0 1 ∩ {p | p.2 ∈ Icc (-1 / 2) (1 / 2)} with hZm
  classical
  let g : ℂ × ℝ → X := fun p => if 1 / 2 < p.2 then fp ((3 / 2 - p.2 : ℝ) * p.1)
    else if p.2 < -1 / 2 then fn ((3 / 2 + p.2 : ℝ) * p.1) else β p
  have hm : ∀ {p : ℂ × ℝ}, p ∈ sphere (0 : ℂ × ℝ) 1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
      p.1 ∈ sphere (0 : ℂ) 1 := fun {p} hp h => by
    rcases (mem_sphere_cylinder.1 hp).2.2 with h' | h'
    · exact mem_sphere_zero_iff_norm.2 h'
    · exact absurd h' (ne_of_lt (abs_lt.2 h))
  have hscale : ∀ (c : ℝ) (z : ℂ), 0 ≤ c → ‖(c : ℂ) * z‖ = c * ‖z‖ := fun c z hc => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  have hinp : ∀ p ∈ sphere (0 : ℂ × ℝ) 1, 1 / 2 ≤ p.2 →
      ((3 / 2 - p.2 : ℝ) : ℂ) * p.1 ∈ closedBall (0 : ℂ) 1 ∧
        ‖((3 / 2 - p.2 : ℝ) : ℂ) * p.1‖ = (3 / 2 - p.2) * ‖p.1‖ := fun p hp h => by
    obtain ⟨h1, h2, -⟩ := mem_sphere_cylinder.1 hp
    rw [mem_closedBall_zero_iff, hscale _ _ (by linarith [(abs_le.1 h2).2])]
    exact ⟨by nlinarith [norm_nonneg p.1, (abs_le.1 h2).2], rfl⟩
  have hinn : ∀ p ∈ sphere (0 : ℂ × ℝ) 1, p.2 ≤ -1 / 2 →
      ((3 / 2 + p.2 : ℝ) : ℂ) * p.1 ∈ closedBall (0 : ℂ) 1 ∧
        ‖((3 / 2 + p.2 : ℝ) : ℂ) * p.1‖ = (3 / 2 + p.2) * ‖p.1‖ := fun p hp h => by
    obtain ⟨h1, h2, -⟩ := mem_sphere_cylinder.1 hp
    rw [mem_closedBall_zero_iff, hscale _ _ (by linarith [(abs_le.1 h2).1])]
    exact ⟨by nlinarith [norm_nonneg p.1, (abs_le.1 h2).1], rfl⟩
  have hinm : ∀ p ∈ Zm, p ∈ W := fun p hp =>
    ⟨hm hp.1 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩, hp.2⟩
  have eqp : EqOn g (fun p => fp ((3 / 2 - p.2 : ℝ) * p.1)) Zp := fun p hp => by
    rcases (mem_ofPred.1 hp.2).lt_or_eq with h | h
    · simp only [g, if_pos h]
    · have hu := hm hp.1 ⟨by linarith, by linarith⟩
      simp only [g, if_neg h.not_lt, if_neg (show ¬p.2 < -1 / 2 by linarith)]
      rw [← h, show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num, Complex.ofReal_one, one_mul]
      exact ((hpb ⟨p.1, hu⟩).trans (congrArg β
        (show (p.1, (1 : ℝ) / 2) = p from Prod.ext rfl h))).symm
  have eqn : EqOn g (fun p => fn ((3 / 2 + p.2 : ℝ) * p.1)) Zn := fun p hp => by
    have h0 : ¬1 / 2 < p.2 := by linarith [mem_ofPred.1 hp.2]
    rcases (mem_ofPred.1 hp.2).lt_or_eq with h | h
    · simp only [g, if_neg h0, if_pos h]
    · have hu := hm hp.1 ⟨by linarith, by linarith⟩
      simp only [g, if_neg h0, if_neg h.not_lt]
      rw [h, show (3 / 2 + -1 / 2 : ℝ) = 1 by norm_num, Complex.ofReal_one, one_mul]
      exact ((hnb ⟨p.1, hu⟩).trans (congrArg β
        (show (p.1, (-1 : ℝ) / 2) = p from Prod.ext rfl h.symm))).symm
  have eqm : EqOn g β Zm := fun p hp => by
    simp only [g, if_neg hp.2.2.not_gt, if_neg hp.2.1.not_gt]
  have hsplit : sphere (0 : ℂ × ℝ) 1 = Zp ∪ Zn ∪ Zm := by
    refine Subset.antisymm (fun p hp => ?_) (union_subset (union_subset inter_subset_left
      inter_subset_left) inter_subset_left)
    by_cases h1 : 1 / 2 ≤ p.2
    · exact Or.inl (Or.inl ⟨hp, h1⟩)
    · by_cases h2 : p.2 ≤ -1 / 2
      · exact Or.inl (Or.inr ⟨hp, h2⟩)
      · exact Or.inr ⟨hp, by linarith, by linarith⟩
  have hgc : ContinuousOn g (sphere 0 1) := by
    have c1 : IsClosed Zp := isClosed_sphere.inter (isClosed_le continuous_const continuous_snd)
    have c2 : IsClosed Zn := isClosed_sphere.inter (isClosed_le continuous_snd continuous_const)
    rw [hsplit]
    refine ((ContinuousOn.congr ?_ eqp).union_of_isClosed (ContinuousOn.congr ?_ eqn) c1 c2
      ).union_of_isClosed (ContinuousOn.congr ?_ eqm) (c1.union c2)
      (isClosed_sphere.inter (isClosed_Icc.preimage continuous_snd))
    · exact hpc.comp (by fun_prop) fun p hp => (hinp p hp.1 hp.2).1
    · exact hnc.comp (by fun_prop) fun p hp => (hinn p hp.1 hp.2).1
    · exact hβ.mono hinm
  -- injective zone by zone; outside the middle zone the rims are left out
  have hgm : MapsTo g (sphere 0 1) (B ∩ T) := fun p hp => by
    rcases hsplit ▸ hp with (h | h) | h
    · rw [eqp h]; exact hpm (hinp p h.1 h.2).1
    · rw [eqn h]; exact hnm (hinn p h.1 h.2).1
    · rw [eqm h]; exact hβm (hinm p h)
  have hzone : ∀ p ∈ sphere (0 : ℂ × ℝ) 1,
      (p ∈ Zp ∧ 1 / 2 < p.2) ∨ (p ∈ Zn ∧ p.2 < -1 / 2) ∨ p ∈ Zm := fun p hp => by
    by_cases h1 : 1 / 2 < p.2
    · exact Or.inl ⟨⟨hp, h1.le⟩, h1⟩
    · by_cases h2 : p.2 < -1 / 2
      · exact Or.inr (Or.inl ⟨⟨hp, h2.le⟩, h2⟩)
      · exact Or.inr (Or.inr ⟨hp, by linarith, by linarith⟩)
  have pm : ∀ p ∈ Zp, 1 / 2 < p.2 → ∀ q ∈ Zm, g p ≠ g q := by
    intro p hp hlt q hq h
    rw [eqp hp, eqm hq] at h
    dsimp only at h
    obtain ⟨hw, hn⟩ := hinp p hp.1 hp.2
    by_cases hs : q.2 = 1 / 2
    · have hq1 := (hinW (hinm q hq)).1
      have hb := hpb ⟨q.1, mem_sphere_zero_iff_norm.2 hq1⟩
      rw [show ((⟨q.1, mem_sphere_zero_iff_norm.2 hq1⟩ : Circle) : ℂ) = q.1 from rfl] at hb
      have hfix : fp ((3 / 2 - p.2 : ℝ) * p.1) = fp q.1 := by
        rw [h, hb, show (q.1, (1 : ℝ) / 2) = q from Prod.ext rfl hs.symm]
      have := congrArg norm (hpi hw (mem_closedBall_zero_iff.2 hq1.le) hfix)
      rw [hn, hq1] at this
      nlinarith [norm_nonneg p.1, (mem_sphere_cylinder.1 hp.1).1,
        (abs_le.1 (mem_sphere_cylinder.1 hp.1).2.1).1,
        (abs_le.1 (mem_sphere_cylinder.1 hp.1).2.1).2]
    · exact hpW _ hw q (hinm q hq) hs h
  have nm : ∀ p ∈ Zn, p.2 < -1 / 2 → ∀ q ∈ Zm, g p ≠ g q := by
    intro p hp hlt q hq h
    rw [eqn hp, eqm hq] at h
    dsimp only at h
    obtain ⟨hw, hn⟩ := hinn p hp.1 hp.2
    by_cases hs : q.2 = -1 / 2
    · have hq1 := (hinW (hinm q hq)).1
      have hb := hnb ⟨q.1, mem_sphere_zero_iff_norm.2 hq1⟩
      rw [show ((⟨q.1, mem_sphere_zero_iff_norm.2 hq1⟩ : Circle) : ℂ) = q.1 from rfl] at hb
      have hfix : fn ((3 / 2 + p.2 : ℝ) * p.1) = fn q.1 := by
        rw [h, hb, show (q.1, (-1 : ℝ) / 2) = q from Prod.ext rfl hs.symm]
      have := congrArg norm (hni hw (mem_closedBall_zero_iff.2 hq1.le) hfix)
      rw [hn, hq1] at this
      nlinarith [norm_nonneg p.1, (mem_sphere_cylinder.1 hp.1).1,
        (abs_le.1 (mem_sphere_cylinder.1 hp.1).2.1).1,
        (abs_le.1 (mem_sphere_cylinder.1 hp.1).2.1).2]
    · exact hnW _ hw q (hinm q hq) hs h
  have same : ∀ (a b : ℝ) (z w : ℂ) (P Q : Prop), (‖z‖ = 1 ∨ P) → (‖w‖ = 1 ∨ Q) →
      ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → 1 / 2 ≤ a → 1 / 2 ≤ b → (P → a = 1 / 2) → (Q → b = 1 / 2) →
      a * ‖z‖ = b * ‖w‖ → a = b := by
    intro a b z w P Q hz hw hz1 hw1 ha hb hP hQ h
    rcases hz with hz | hz <;> rcases hw with hw | hw
    · rw [hz, hw] at h; linarith
    · rw [hz, hQ hw] at h; rw [hQ hw]; nlinarith
    · rw [hP hz, hw] at h; rw [hP hz]; nlinarith
    · rw [hP hz, hQ hw]
  have hgi : InjOn g (sphere 0 1) := by
    intro p hp q hq h
    obtain ⟨hp1, hp2, hp3⟩ := mem_sphere_cylinder.1 hp
    obtain ⟨hq1, hq2, hq3⟩ := mem_sphere_cylinder.1 hq
    rw [abs_le] at hp2 hq2
    rcases hzone p hp with ⟨zp, lp⟩ | ⟨zp, lp⟩ | zp <;>
      rcases hzone q hq with ⟨zq, lq⟩ | ⟨zq, lq⟩ | zq
    · rw [eqp zp, eqp zq] at h
      have he := hpi (hinp p hp lp.le).1 (hinp q hq lq.le).1 h
      have := same (3 / 2 - p.2) (3 / 2 - q.2) p.1 q.1 (|p.2| = 1) (|q.2| = 1) hp3 hq3 hp1 hq1
        (by linarith) (by linarith) (fun e => by
          rw [abs_of_nonneg (by linarith)] at e; linarith) (fun e => by
          rw [abs_of_nonneg (by linarith)] at e; linarith)
        (by rw [← (hinp p hp lp.le).2, he, (hinp q hq lq.le).2])
      rw [this] at he
      exact Prod.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) he) (by linarith)
    · rw [eqp zp, eqn zq] at h
      exact absurd h (hpn _ (hinp p hp lp.le).1 _ (hinn q hq lq.le).1)
    · exact absurd h (pm p zp lp q zq)
    · rw [eqn zp, eqp zq] at h
      exact absurd h.symm (hpn _ (hinp q hq lq.le).1 _ (hinn p hp lp.le).1)
    · rw [eqn zp, eqn zq] at h
      have he := hni (hinn p hp lp.le).1 (hinn q hq lq.le).1 h
      have := same (3 / 2 + p.2) (3 / 2 + q.2) p.1 q.1 (|p.2| = 1) (|q.2| = 1) hp3 hq3 hp1 hq1
        (by linarith) (by linarith) (fun e => by
          rw [abs_of_nonpos (by linarith)] at e; linarith) (fun e => by
          rw [abs_of_nonpos (by linarith)] at e; linarith)
        (by rw [← (hinn p hp lp.le).2, he, (hinn q hq lq.le).2])
      rw [this] at he
      exact Prod.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) he) (by linarith)
    · exact absurd h (nm p zp lp q zq)
    · exact absurd h.symm (pm q zq lq p zp)
    · exact absurd h.symm (nm q zq lq p zp)
    · rw [eqm zp, eqm zq] at h
      exact hβi (hinm p zp) (hinm q zq) h
  obtain ⟨c, hc, hcg⟩ := exists_ballChart hB hgc hgi hgm
  refine ⟨c, hc, fun p h1 h2 => ?_⟩
  have hps : ‖(p : ℂ × ℝ)‖ = 1 := by
    rw [Prod.norm_def, h1]
    exact max_eq_left (by rw [Real.norm_eq_abs]; linarith)
  rw [hcg p hps]
  exact eqm ⟨mem_sphere_zero_iff_norm.2 hps, by linarith [(abs_le.1 h2).1],
    by linarith [(abs_le.1 h2).2]⟩

/-- The cylinder over the disc is the ball of `ℂ × ℝ`. -/
theorem exists_cylinder_homeomorph :
    ∃ a : closedBall (0 : ℂ) 1 × I ≃ₜ closedBall (0 : ℂ × ℝ) 1,
      (∀ p, (a p : ℂ × ℝ) = ((p.1 : ℂ), 2 * (p.2 : ℝ) - 1)) ∧
      ∀ p, ‖(a p : ℂ × ℝ)‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let f : closedBall (0 : ℂ) 1 × I → closedBall (0 : ℂ × ℝ) 1 := fun p =>
    ⟨((p.1 : ℂ), 2 * (p.2 : ℝ) - 1), mem_closedBall_zero_iff.2 (norm_prod_le_iff.2
      ⟨mem_closedBall_zero_iff.1 p.1.2, abs_le.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩⟩)⟩
  have hf : Continuous f := by fun_prop
  have hinj : Function.Injective f := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (by linarith))
  have hsurj : Function.Surjective f := fun y => by
    have hy := norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 y.2)
    obtain ⟨h1, h2⟩ := abs_le.1 (Real.norm_eq_abs _ ▸ hy.2)
    exact ⟨(⟨y.1.1, mem_closedBall_zero_iff.2 hy.1⟩,
      ⟨(y.1.2 + 1) / 2, by linarith, by linarith⟩),
      Subtype.ext (Prod.ext rfl (show 2 * ((y.1.2 + 1) / 2) - 1 = y.1.2 by ring))⟩
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩),
    fun p => rfl, fun p => ?_⟩
  show ‖((p.1 : ℂ), 2 * (p.2 : ℝ) - 1)‖ = 1 ↔ _
  have hz := mem_closedBall_zero_iff.1 p.1.2
  have ht : |2 * (p.2 : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
  rw [Prod.norm_def, Real.norm_eq_abs]
  refine ⟨fun h => ?_, ?_⟩
  · rcases max_choice ‖(p.1 : ℂ)‖ |2 * (p.2 : ℝ) - 1| with e | e <;> rw [e] at h
    · exact Or.inl h
    · rcases abs_choice (2 * (p.2 : ℝ) - 1) with e' | e' <;> rw [e'] at h
      · exact Or.inr (Or.inr (Subtype.ext (show (p.2 : ℝ) = 1 by linarith)))
      · exact Or.inr (Or.inl (Subtype.ext (show (p.2 : ℝ) = 0 by linarith)))
  · rintro (h | h | h)
    · rw [h]
      exact max_eq_left ht
    all_goals simp [h, hz]
    all_goals norm_num
    all_goals exact hz

end SkeinStructure.Guts

end
