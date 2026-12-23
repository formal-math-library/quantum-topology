/-
Slides along an attached collar.
-/
import Canon.Lemmas.Port.Manifold.Collar
import Canon.Lemmas.Port.Topology.Shrinking

/-!
# Slides along an attached collar

A manifold with an open collar attached contains, over every compact part of the boundary, a
product of an open piece of the boundary with a line, the attached half-line below zero and a
collar inside the manifold above it.  Along these lines the level zero is slid to any height
supported in the compact part, keeping a given closed set of the manifold away from it fixed.

## Main results

* `Manifold3.exists_slide`: the slides.
-/

noncomputable section

open Set Filter Topology Function Port Port.OpenCollarExtension

namespace Manifold3

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- A slide keeps the points below the upper end of its interval below it. -/
theorem slide_lt {r a p q t : ℝ} (hp : p ∈ Ioo r a) (hq : q ∈ Ioo r a) (ht : t < a) :
    slide r a p q t < a := by
  rcases le_total t p with htp | htp
  · exact (slide_le_of_le hp hq htp).trans_lt hq.2
  · rw [slide_of_ge hp htp ht.le]
    exact sub_lt_self _ (div_pos (mul_pos (by linarith) (sub_pos.2 hq.2)) (sub_pos.2 hp.2))

/-- Along a compact part `Z` of the boundary, off a closed set `K`, there are lines through the
attached collar into the manifold, on which the level zero is slid to every small enough height
that vanishes off `Z`: points above the height come from the interior of the manifold, and `K`
stays fixed. -/
theorem exists_slide (h : IsTopologicalManifoldWithBoundary n M) {Z : Set M} (hZ : IsCompact Z)
    (hZb : Z ⊆ manifoldBoundary n M) {K : Set M} (hK : IsClosed K) (hKZ : Disjoint K Z) :
    ∃ a : ℝ, 0 < a ∧ ∀ q : M → ℝ, Continuous q →
      (∀ x ∈ manifoldBoundary n M, x ∉ Z → q x = 0) → (∀ x ∈ manifoldBoundary n M, q x < a) →
      ∃ G : OpenCollarExtension n M ≃ₜ OpenCollarExtension n M,
        (∀ x ∈ K, G (incl n M x) = incl n M x) ∧
        (∀ z : OpenCollarExtension n M, z.1.1 ∉ manifoldBoundary n M →
          ∀ w, G w = z → (∀ x ∈ manifoldBoundary n M, q x ≤ 0) →
            w.1.2 = 0 ∧ w.1.1 ∉ manifoldBoundary n M) ∧
        (∀ z : OpenCollarExtension n M, z.1.1 ∈ manifoldBoundary n M → q z.1.1 < -z.1.2 →
          ∀ w, G w = z → w.1.2 = 0 ∧ w.1.1 ∉ manifoldBoundary n M) := by
  classical
  have := h.t2Space
  obtain ⟨U, c, hU, hZU, hc, hc0, hcb, -⟩ := h.exists_collar hZ
  set T : Set U := (fun x : U => x.1.1) ⁻¹' Z with hTdef
  have hT : IsCompact T := by
    refine (IsInducing.subtypeVal.comp IsInducing.subtypeVal).isCompact_preimage' hZ
      fun x hx => ?_
    exact ⟨⟨⟨x, hZb hx⟩, hZU ⟨x, hZb hx⟩ hx⟩, rfl⟩
  -- the chart along the lines
  have hpos : ∀ s : Iio (1 : ℝ), max s.1 0 ∈ Ico (0 : ℝ) 1 := fun s =>
    ⟨le_max_right _ _, max_lt s.2 one_pos⟩
  have hmem : ∀ q : U × Iio (1 : ℝ), max (-q.2.1) 0 = 0 ∨
      c (q.1, ⟨max q.2.1 0, hpos q.2⟩) ∈ manifoldBoundary n M ∧ 0 ≤ max (-q.2.1) 0 := fun q => by
    rcases le_or_gt 0 q.2.1 with hs | hs
    · exact Or.inl (max_eq_right (neg_nonpos.2 hs))
    · refine Or.inr ⟨?_, le_max_right _ _⟩
      have e0 : (⟨max q.2.1 0, hpos q.2⟩ : Ico (0 : ℝ) 1) = ⟨0, by simp⟩ :=
        Subtype.ext (max_eq_right hs.le)
      rw [e0, hc0]
      exact q.1.1.2
  let θ : U × Iio (1 : ℝ) → OpenCollarExtension n M := fun q =>
    ⟨(c (q.1, ⟨max q.2.1 0, hpos q.2⟩), max (-q.2.1) 0), hmem q⟩
  have hcz : ∀ {z : OpenCollarExtension n M} {u : U × Ico (0 : ℝ) 1}, c u = z.1.1 →
      z.1.2 ≠ 0 → (u.2 : ℝ) = 0 ∧ 0 < z.1.2 := fun {z u} hu hz => by
    rcases z.2 with hz' | ⟨hb, hz'⟩
    · exact absurd hz' hz
    · exact ⟨hcb u (hu ▸ hb), lt_of_le_of_ne hz' (Ne.symm hz)⟩
  have hθrange : range θ = (fun z : OpenCollarExtension n M => z.1.1) ⁻¹' range c := by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact mem_range_self _
    · rintro ⟨u, hu⟩
      have hlt : (u.2 : ℝ) - z.1.2 < 1 := by
        rcases z.2 with hz | ⟨-, hz⟩ <;> linarith [u.2.2.2]
      refine ⟨(u.1, ⟨_, hlt⟩), Subtype.ext ?_⟩
      have hu' : c u = z.1.1 := hu
      rcases eq_or_ne z.1.2 0 with hz | hz
      · refine Prod.ext ?_ ?_
        · refine Eq.trans ?_ hu'
          exact congrArg c (Prod.ext rfl (Subtype.ext (by simp [hz, u.2.2.1])))
        · simp [θ, hz, u.2.2.1]
      · obtain ⟨h1, h2⟩ := hcz hu' hz
        refine Prod.ext ?_ ?_
        · refine Eq.trans ?_ hu'
          exact congrArg c (Prod.ext rfl (Subtype.ext (by simp [h1, h2.le])))
        · simp [θ, h1, h2.le]
  have hθ : IsOpenEmbedding θ := by
    refine ⟨?_, hθrange ▸
      hc.isOpen_range.preimage (continuous_fst.comp continuous_subtype_val)⟩
    rcases isEmpty_or_nonempty (U × Iio (1 : ℝ)) with hemp | hne
    · exact IsEmbedding.of_subsingleton _
    obtain ⟨⟨u₀, -⟩⟩ := hne
    have : Nonempty (U × Ico (0 : ℝ) 1) := ⟨u₀, ⟨0, by simp⟩⟩
    let inv : range θ → U × Iio (1 : ℝ) := fun z =>
      ((hc.isEmbedding.toHomeomorph.symm ⟨z.1.1.1, hθrange.subset z.2⟩).1,
        ⟨min ((hc.isEmbedding.toHomeomorph.symm ⟨z.1.1.1, hθrange.subset z.2⟩).2.1 - z.1.1.2)
          ((hc.isEmbedding.toHomeomorph.symm ⟨z.1.1.1, hθrange.subset z.2⟩).2.1),
          (min_le_right _ _).trans_lt
            (hc.isEmbedding.toHomeomorph.symm ⟨z.1.1.1, hθrange.subset z.2⟩).2.2.2⟩)
    have hinvc : Continuous inv := by
      have hs : Continuous fun z : range θ =>
          hc.isEmbedding.toHomeomorph.symm ⟨z.1.1.1, hθrange.subset z.2⟩ :=
        hc.isEmbedding.toHomeomorph.symm.continuous.comp
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
      exact (continuous_fst.comp hs).prodMk (Continuous.subtype_mk
        ((((continuous_subtype_val.comp continuous_snd).comp hs).sub
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).min
            ((continuous_subtype_val.comp continuous_snd).comp hs)) _)
    have hθc : Continuous θ := by fun_prop
    have hleft : LeftInverse inv (rangeFactorization θ) := fun q => by
      have e1 : hc.isEmbedding.toHomeomorph.symm
          ⟨(θ q).1.1, hθrange.subset (mem_range_self q)⟩ = (q.1, ⟨max q.2.1 0, hpos q.2⟩) :=
        hc.isEmbedding.toHomeomorph.symm_apply_eq.2 rfl
      refine Prod.ext (congrArg (fun p => p.1) e1) (Subtype.ext ?_)
      show min ((hc.isEmbedding.toHomeomorph.symm
        ⟨(θ q).1.1, hθrange.subset (mem_range_self q)⟩).2.1 - max (-q.2.1) 0)
        (hc.isEmbedding.toHomeomorph.symm
          ⟨(θ q).1.1, hθrange.subset (mem_range_self q)⟩).2.1 = q.2.1
      rw [e1]
      rcases le_or_gt 0 q.2.1 with hs | hs
      · simp [hs]
      · simp [hs.le]
    exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_leftInverse hleft hinvc
      (hθc.subtype_mk mem_range_self))
  have hθbd : ∀ u s, (θ (u, s)).1.1 ∈ manifoldBoundary n M ↔ s.1 ≤ 0 := fun u s => by
    refine ⟨fun hb => ?_, fun hs => ?_⟩
    · have := hcb _ hb
      exact le_of_max_le_left this.le
    · show c (u, ⟨max s.1 0, hpos s⟩) ∈ manifoldBoundary n M
      rw [show (⟨max s.1 0, hpos s⟩ : Ico (0 : ℝ) 1) = ⟨0, by simp⟩ from
        Subtype.ext (max_eq_right hs), hc0]
      exact u.1.2
  have hθlow : ∀ u s, (θ (u, s)).1.1 ∈ manifoldBoundary n M →
      (θ (u, s)).1.1 = u.1.1 ∧ (θ (u, s)).1.2 = -s.1 := fun u s hb => by
    have hs := (hθbd u s).1 hb
    refine ⟨?_, max_eq_left (neg_nonneg.2 hs)⟩
    show c (u, ⟨max s.1 0, hpos s⟩) = u.1.1
    rw [show (⟨max s.1 0, hpos s⟩ : Ico (0 : ℝ) 1) = ⟨0, by simp⟩ from
      Subtype.ext (max_eq_right hs), hc0]
  have hoff : ∀ z : OpenCollarExtension n M, z.1.1 ∈ manifoldBoundary n M →
      z ∉ range θ → z.1.1 ∉ Z := fun z hb hz hzZ => by
    refine hz (hθrange.superset ⟨(⟨⟨z.1.1, hb⟩, hZU _ hzZ⟩, ⟨0, by simp⟩), ?_⟩)
    exact hc0 _
  -- a height below which the given set is not met
  obtain ⟨a, ha0, ha1, haK⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ u ∈ T, ∀ t : Ico (0 : ℝ) 1,
      (t : ℝ) ≤ a → c (u, t) ∉ K := by
    have ho : IsOpen {p : U × Ico (0 : ℝ) 1 | c p ∉ K} :=
      hK.isOpen_compl.preimage hc.continuous
    obtain ⟨A, B, -, hB, hTA, h0B, hAB⟩ := generalized_tube_lemma hT
      (isCompact_singleton (x := (⟨0, by simp⟩ : Ico (0 : ℝ) 1))) ho fun p hp => by
        obtain ⟨hp1, hp2⟩ := hp
        show c p ∉ K
        rw [show p = (p.1, ⟨0, by simp⟩) from Prod.ext rfl hp2, hc0]
        exact disjoint_right.1 hKZ hp1
    obtain ⟨B', hB', rfl⟩ := isOpen_induced_iff.1 hB
    obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB' 0 (h0B rfl)
    refine ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun u hu t ht => hAB (mk_mem_prod (hTA hu)
        (hεB ?_))⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
    linarith [ht.trans (min_le_left _ _)]
  refine ⟨a, ha0, fun q hq hq0 hqa => ?_⟩
  let Q : U → ℝ := fun u => q u.1.1
  have hQc : Continuous Q := hq.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hQa : ∀ u, Q u < a := fun u => hqa _ u.1.2
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ u, -R < Q u := by
    obtain ⟨R₀, hR₀⟩ := hT.bddBelow_image hQc.continuousOn
    refine ⟨max (-R₀) 0 + 1, by positivity, fun u => ?_⟩
    by_cases hu : u ∈ T
    · linarith [hR₀ (mem_image_of_mem Q hu), le_max_left (-R₀) 0]
    · rw [show Q u = 0 from hq0 _ u.1.2 hu]
      linarith [le_max_right (-R₀) 0]
  have hp : (0 : ℝ) ∈ Ioo (-R) a := ⟨by linarith, ha0⟩
  have hQ : ∀ u, Q u ∈ Ioo (-R) a := fun u => ⟨hR u, hQa u⟩
  have hlt : ∀ p p', p ∈ Ioo (-R) a → p' ∈ Ioo (-R) a → ∀ s : Iio (1 : ℝ),
      slide (-R) a p p' s.1 < 1 := fun p p' h1 h2 s => by
    rcases lt_or_ge s.1 a with hs | hs
    · exact (slide_lt h1 h2 hs).trans ha1
    · rw [slide_of_notMem h1 (Or.inr hs)]
      exact s.2
  let r : U × Iio (1 : ℝ) ≃ₜ U × Iio (1 : ℝ) :=
    { toFun := fun w => (w.1, ⟨slide (-R) a 0 (Q w.1) w.2.1, hlt _ _ hp (hQ _) w.2⟩)
      invFun := fun w => (w.1, ⟨slide (-R) a (Q w.1) 0 w.2.1, hlt _ _ (hQ _) hp w.2⟩)
      left_inv := fun w => Prod.ext rfl (Subtype.ext (slide_slide hp (hQ _)))
      right_inv := fun w => Prod.ext rfl (Subtype.ext (slide_slide (hQ _) hp))
      continuous_toFun := continuous_fst.prodMk (Continuous.subtype_mk
        (continuous_slide continuous_const (hQc.comp continuous_fst)
          (continuous_subtype_val.comp continuous_snd) fun _ => hp) _)
      continuous_invFun := continuous_fst.prodMk (Continuous.subtype_mk
        (continuous_slide (hQc.comp continuous_fst) continuous_const
          (continuous_subtype_val.comp continuous_snd) fun w => hQ w.1) _) }
  have hI : IsCompact ((Subtype.val : Iio (1 : ℝ) → ℝ) ⁻¹' Icc (-R) a) :=
    IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc
      (by rw [Subtype.range_coe]; exact fun s hs => hs.2.trans_lt ha1)
  obtain ⟨G, hG, hGfix⟩ := exists_homeomorph_extend hθ r (hT.prod hI) fun w hw => by
    by_cases hu : w.1 ∈ T
    · refine Prod.ext rfl (Subtype.ext (slide_of_notMem hp ?_))
      by_contra hs
      rw [not_or, not_le, not_le] at hs
      exact hw ⟨hu, hs.1.le, hs.2.le⟩
    · refine Prod.ext rfl (Subtype.ext ?_)
      show slide (-R) a 0 (q w.1.1.1) w.2.1 = w.2.1
      rw [hq0 _ w.1.1.2 hu, slide_self]
  have hfix : ∀ z, z ∉ range θ → G z = z := fun z hz =>
    hGfix z fun hz' => hz (image_subset_range _ _ hz')
  have hback : ∀ z w, G w = z → z ∉ range θ → w = z := fun z w hw hz =>
    G.injective (hw.trans (hfix z hz).symm)
  -- where points above the height come from
  have hup : ∀ u (s : Iio (1 : ℝ)), Q u < s.1 → ∀ w, G w = θ (u, s) →
      w.1.2 = 0 ∧ w.1.1 ∉ manifoldBoundary n M := fun u s hs w hw => by
    obtain rfl : w = θ (r.symm (u, s)) :=
      G.injective (by rw [hw, hG, r.apply_symm_apply])
    have hpos' : 0 < slide (-R) a (Q u) 0 s.1 := by
      by_contra hle
      have := slide_le_of_le hp (hQ u) (not_lt.1 hle)
      rw [slide_slide (hQ u) hp] at this
      linarith
    exact ⟨max_eq_right (neg_nonpos.2 hpos'.le), fun hb => hpos'.not_ge ((hθbd _ _).1 hb)⟩
  refine ⟨G, fun x hx => hGfix _ ?_, fun z hz w hw hq' => ?_, fun z hz hzq w hw => ?_⟩
  · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, he⟩
    have e1 : c (u, ⟨max s.1 0, hpos s⟩) = x :=
      congrArg (fun z : OpenCollarExtension n M => z.1.1) he
    exact haK u hu _ (max_le hs.2 ha0.le) (by rwa [e1])
  · by_cases hzθ : z ∈ range θ
    · obtain ⟨⟨u, s⟩, rfl⟩ := hzθ
      exact hup u s ((hq' _ u.1.2).trans_lt (not_le.1 fun hs => hz ((hθbd _ _).2 hs))) w hw
    · obtain rfl := hback z w hw hzθ
      exact ⟨(w.2.resolve_right fun hb => hz hb.1), hz⟩
  · by_cases hzθ : z ∈ range θ
    · obtain ⟨⟨u, s⟩, rfl⟩ := hzθ
      obtain ⟨e1, e2⟩ := hθlow u s hz
      rw [e1, e2, neg_neg] at hzq
      exact hup u s hzq w hw
    · have hq0' := hq0 _ hz (hoff z hz hzθ)
      rcases z.2 with hz0 | ⟨-, hz0⟩ <;> linarith

end Manifold3
