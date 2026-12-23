import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FareyDeveloping
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcCrossing

/-!
# Chords of disjoint arcs do not cross

The sheets developed from one dart with either parity of boundary turns develop injectively over
the interior of the surface. So two lifts there of disjoint arcs, or of one arc, one of them
interior, develop to paths across the disc that do not meet, and their chords do not cross.

## Main results

* `Canon.IdealTriangulation.eq_of_devMap_eq`, `Canon.IdealTriangulation.exists_isDiscArc`
* `Canon.IdealTriangulation.not_crosses_of_liftJoins`
-/

noncomputable section

open scoped Manifold Topology Real
open Set Filter Metric

namespace Canon

/-- The doubled area of a triangle of points of the unit circle, by their angles. -/
lemma area_circleExp (α β γ : ℝ) :
    FareyCusp.area (Circle.exp α) (Circle.exp γ) (Circle.exp β) =
      4 * Real.sin ((γ - α) / 2) * Real.sin ((β - γ) / 2) * Real.sin ((β - α) / 2) := by
  have e₁ : FareyCusp.area (Circle.exp α) (Circle.exp γ) (Circle.exp β) =
      Real.sin (γ - α) + Real.sin (β - γ) - Real.sin (β - α) := by
    simp only [FareyCusp.area, Circle.coe_exp, map_sub, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.sin_sub]
    ring
  obtain ⟨x, rfl⟩ : ∃ x, γ = α + 2 * x := ⟨(γ - α) / 2, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, β = α + 2 * x + 2 * y := ⟨(β - α - 2 * x) / 2, by ring⟩
  rw [e₁, show (α + 2 * x - α) / 2 = x by ring, show (α + 2 * x + 2 * y - (α + 2 * x)) / 2 = y by
    ring, show (α + 2 * x + 2 * y - α) / 2 = x + y by ring, show α + 2 * x - α = 2 * x by ring,
    show α + 2 * x + 2 * y - (α + 2 * x) = 2 * y by ring,
    show α + 2 * x + 2 * y - α = 2 * x + 2 * y by ring, Real.sin_add, Real.sin_add,
    Real.cos_two_mul, Real.cos_two_mul, Real.sin_two_mul, Real.sin_two_mul]
  linear_combination (-4 * Real.sin x * Real.cos x) * Real.sin_sq_add_cos_sq y +
    (-4 * Real.sin y * Real.cos y) * Real.sin_sq_add_cos_sq x

/-- A path in the closed disc between two points of the circle on different sides of the chord of
an arc across the disc meets the arc. -/
theorem exists_mem_discArc_of_area_neg {u v : ℝ → ℂ} (hu : IsDiscArc u)
    (hv : ContinuousOn v (Icc 0 1)) (hvm : MapsTo v (Icc 0 1) (closedBall 0 1))
    (hv₀ : ‖v 0‖ = 1) (hv₁ : ‖v 1‖ = 1)
    (h : FareyCusp.area (u 0) (v 0) (u 1) * FareyCusp.area (u 0) (v 1) (u 1) < 0) :
    ∃ s ∈ Icc (0 : ℝ) 1, v s ∈ u '' Icc 0 1 := by
  set α := Complex.arg (u 0)
  have h0 : (Circle.exp α : ℂ) = u 0 := by
    have := Complex.norm_mul_exp_arg_mul_I (u 0)
    rwa [hu.norm_zero, Complex.ofReal_one, one_mul, ← Circle.coe_exp] at this
  have hex : ∀ X : ℂ, ‖X‖ = 1 → ∃ t ∈ Ico α (α + 2 * π), (Circle.exp t : ℂ) = X := by
    intro X hX
    refine ⟨toIcoMod Real.two_pi_pos α X.arg, toIcoMod_mem_Ico _ _ _, ?_⟩
    rw [← self_sub_toIcoDiv_zsmul, Circle.periodic_exp.sub_zsmul_eq]
    have := Complex.norm_mul_exp_arg_mul_I X
    rwa [hX, Complex.ofReal_one, one_mul, ← Circle.coe_exp] at this
  obtain ⟨β, hβ, h1⟩ := hex _ hu.norm_one
  obtain ⟨γ, hγ, e₀⟩ := hex _ hv₀
  obtain ⟨δ, hδ, e₁⟩ := hex _ hv₁
  rw [← h0, ← h1, ← e₀, ← e₁, area_circleExp, area_circleExp] at h
  have hsin : ∀ t ∈ Ico α (α + 2 * π), 0 ≤ Real.sin ((t - α) / 2) := fun t ht =>
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hle : ∀ s ∈ Ico α (α + 2 * π), ∀ t ∈ Ico α (α + 2 * π), s ≤ t →
      0 ≤ Real.sin ((t - s) / 2) ∧ Real.sin ((s - t) / 2) ≤ 0 := fun s hs t ht hst => by
    have := Real.sin_nonneg_of_mem_Icc (x := (t - s) / 2)
      ⟨by linarith, by linarith [hs.1, ht.2]⟩
    refine ⟨this, ?_⟩
    rw [show (s - t) / 2 = -((t - s) / 2) by ring, Real.sin_neg]
    linarith
  set S₁ := Real.sin ((γ - α) / 2)
  set S₂ := Real.sin ((δ - α) / 2)
  set S₃ := Real.sin ((β - α) / 2)
  have hpos : Real.sin ((β - γ) / 2) * Real.sin ((β - δ) / 2) < 0 ∧ 0 < S₁ ∧ 0 < S₂ := by
    have h' : 16 * (S₁ * S₂ * (S₃ * S₃)) *
        (Real.sin ((β - γ) / 2) * Real.sin ((β - δ) / 2)) < 0 := by
      linarith [show (16 * (S₁ * S₂ * (S₃ * S₃)) *
        (Real.sin ((β - γ) / 2) * Real.sin ((β - δ) / 2))) =
        4 * S₁ * Real.sin ((β - γ) / 2) * S₃ * (4 * S₂ * Real.sin ((β - δ) / 2) * S₃) by ring]
    have hA : 0 ≤ 16 * (S₁ * S₂ * (S₃ * S₃)) := mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (hsin γ hγ) (hsin δ hδ)) (mul_self_nonneg _))
    refine ⟨neg_of_mul_neg_right h' hA, (hsin γ hγ).lt_of_ne' fun e => ?_,
      (hsin δ hδ).lt_of_ne' fun e => ?_⟩
    · simp [S₁, e] at h'
    · simp [S₂, e] at h'
  have hlt : ∀ t ∈ Ico α (α + 2 * π), 0 < Real.sin ((t - α) / 2) → α < t := fun t ht hp =>
    ht.1.lt_of_ne fun e => by simp [← e] at hp
  obtain ⟨hneg, h₁, h₂⟩ := hpos
  rcases le_total γ δ with hγδ | hγδ
  · have a₁ : γ < β := by
      by_contra hge
      push Not at hge
      nlinarith [(hle β hβ γ hγ hge).2, (hle β hβ δ hδ (hge.trans hγδ)).2]
    have a₂ : β < δ := by
      by_contra hge
      push Not at hge
      nlinarith [(hle γ hγ β hβ (hγδ.trans hge)).1, (hle δ hδ β hβ hge).1]
    exact exists_mem_discArc_of_separated hu h0 h1 ⟨hlt γ hγ h₁, a₁⟩ ⟨a₂, hδ.2⟩ hv hvm e₀.symm
      e₁.symm
  · have a₁ : δ < β := by
      by_contra hge
      push Not at hge
      nlinarith [(hle β hβ δ hδ hge).2, (hle β hβ γ hγ (hge.trans hγδ)).2]
    have a₂ : β < γ := by
      by_contra hge
      push Not at hge
      nlinarith [(hle δ hδ β hβ (hγδ.trans hge)).1, (hle γ hγ β hβ hge).1]
    have hrev : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨s, hs, hmem⟩ := exists_mem_discArc_of_separated hu h0 h1 ⟨hlt δ hδ h₂, a₁⟩ ⟨a₂, hγ.2⟩
      (hv.comp (by fun_prop) hrev) (hvm.comp hrev) (by simpa using e₁.symm) (by simpa using e₀.symm)
    exact ⟨1 - s, hrev hs, hmem⟩

namespace IdealTriangulation

open ModularWord FareyCusp

variable {S : MarkedSurface} (T : IdealTriangulation S) (d : Fin T.numFaces × Fin 3)
  [TopologicalSpace ModularWord] [DiscreteTopology ModularWord]

/-- On the sheets developed from one dart, whatever the parity of boundary turns, the developing
map takes only one value at each of its values over the interior of the surface. -/
theorem eq_of_devMap_eq {e₀ : ℝ} {x y : T.CrossingSpace T.fareyCocycle}
    (hx : x ∈ devDomain (T.IsNode d)) (hy : y ∈ devDomain (T.IsNode d))
    (hint : (T.crossingProj T.fareyCocycle x).1 ∈ S.interior)
    (h : devMap T.fareyPos e₀ x = devMap T.fareyPos e₀ y) : x = y := by
  obtain ⟨f, z, a, hp, hNa⟩ := hx
  obtain ⟨g, z', b, hq, hNb⟩ := hy
  obtain ⟨c, ha⟩ := T.exists_isUnfoldedNode d hNa
  obtain ⟨c', hb⟩ := T.exists_isUnfoldedNode d hNb
  suffices hc : c' = c by
    subst hc
    exact (T.isStraightTiling_fareyPos d c').injOn_devMap ⟨f, z, a, hp, ha⟩ ⟨g, z', b, hq, hb⟩ h
  rw [devMap_eq hp, devMap_eq hq] at h
  have hside : ∀ (j : Fin T.numFaces) {w : EuclideanSpace ℝ (Fin 2)} {k : Fin 3},
      w ∈ stdTriangleSide k → T.straighten e₀ j w ∈ stdTriangleSide k := by
    intro j w k hw
    rw [← sidePath_image] at hw ⊢
    obtain ⟨t, ht, rfl⟩ := hw
    rw [T.straighten_sidePath e₀ j k (Ioo_subset_Icc_self ht)]
    exact mem_image_of_mem _ ((T.sideProgress_spec j k).2.2.2.2 ht)
  rcases hp.2.2 with ⟨hi, -⟩ | ⟨k, hk, -⟩ <;> rcases hq.2.2 with ⟨hi', -⟩ | ⟨l, hl, -⟩
  · -- two open triangles
    have hmem : ∀ (f : Fin T.numFaces) a z, z ∈ stdTriangleInterior →
        devAffine T.fareyPos f a z ∈ openTriangle (corner a 0) (corner a 1) (corner a 2) := by
      intro f a z hz
      have hp := mem_stdTriangleInterior_iff_coord.1 hz
      simpa [devAffine, cornerPos, fareyPos, Complex.real_smul] using
        mem_openTriangle (sbtw_corner a) (hp 0) (hp 1) (hp 2) (sum_stdTriangleCoord z)
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, b = a * rotGen ^ (k : ℕ) := by
      by_contra! hne
      refine disjoint_left.1 (disjoint_openTriangle hne)
        (hmem f a _ (T.straighten_mem_interior e₀ f hi)) ?_
      have := hmem g b _ (T.straighten_mem_interior e₀ g hi')
      rwa [← show devAffine T.fareyPos f a _ = devAffine T.fareyPos g b _ from h] at this
    have he := (hk ▸ ha.developParity_side k).symm.trans hb
    exact (congrArg Prod.snd he).symm
  · exact absurd h (T.devAffine_ne_of_mem_side f g a b (T.straighten_mem_interior e₀ f hi) l
      (hside g hl))
  · exact absurd h.symm (T.devAffine_ne_of_mem_side g f b a (T.straighten_mem_interior e₀ g hi') k
      (hside f hk))
  · -- two sides
    have hbl := hb.developParity_side l
    rcases T.side_words_eq_of_meet f g a b (hside f hk) (hside g hl) h with e | e
    · rw [e, ha.developParity_side k] at hbl
      exact (congrArg Prod.snd hbl).symm
    · rw [e, TriangleGluing.developParity_mul_flipGen, ha.developParity_side k] at hbl
      have hnb : T.gluing.oppDart (f, k) ≠ (f, k) := fun hself => by
        have hbd := (T.gluing_isBoundaryEdge_iff _).1
          ((T.gluing.oppDart_eq_self_iff (f, k)).1 hself)
        exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hint
          (hbd (hp.2.1 ▸ (T.face_side f k).mapsTo hk))
      simp only [Prod.mk.injEq, if_neg hnb, add_zero] at hbl
      exact hbl.2.symm

/-- The developed path of a lift, with the positions of its cusps at the ends. -/
lemma exists_devPath {a : IdealArc S} {G : ℝ → T.CrossingSpace T.fareyCocycle}
    {c c' : T.Cusp T.fareyCocycle} (h : T.LiftJoins T.fareyCocycle a G c c')
    (hN : ∀ s ∈ Ioo (0 : ℝ) 1, G s ∈ devDomain (T.IsNode d)) :
    ∃ u : ℝ → ℂ, ContinuousOn u (Icc 0 1) ∧ u 0 = circlePoint (T.cuspFarey c) ∧
      u 1 = circlePoint (T.cuspFarey c') ∧ MapsTo u (Ioo 0 1) (ball 0 1) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, u s = devMap T.fareyPos 0 (G s) := by
  classical
  obtain ⟨hG, hp, h₀, h₁⟩ := h
  set P := circlePoint (T.cuspFarey c)
  set Q := circlePoint (T.cuspFarey c')
  let φ := fun s => devMap T.fareyPos 0 (G s)
  let u : ℝ → ℂ := fun s => if s ≤ 0 then P else if 1 ≤ s then Q else φ s
  have huI : ∀ s ∈ Ioo (0 : ℝ) 1, u s = φ s := fun s hs => by
    simp only [u, if_neg (not_le.2 hs.1), if_neg (not_le.2 hs.2)]
  have hcI : ContinuousOn φ (Ioo 0 1) :=
    (continuous_devMap (T := T) (pos := T.fareyPos) (e₀ := 0)).comp_continuousOn hG
  refine ⟨u, ?_, by simp [u, P], by simp [u, Q], fun s hs => ?_, huI⟩
  · intro s hs
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · rw [continuousWithinAt_Icc_iff_Ici zero_lt_one, ← continuousWithinAt_Ioi_iff_Ici,
        ContinuousWithinAt, show u 0 = P by simp [u]]
      refine (tendsto_congr' ?_).2
          (T.tendsto_devMap_fareyPos (γ := a) (e₀ := 0) a.zero_mem ?_ ?_ h₀)
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr using huI r hr
      · exact (a.continuousOn 0 (left_mem_Icc.2 zero_le_one)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩)
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr using hp r hr
    · rw [continuousWithinAt_Icc_iff_Iic zero_lt_one, ← continuousWithinAt_Iio_iff_Iic,
        ContinuousWithinAt, show u 1 = Q by simp [u]]
      refine (tendsto_congr' ?_).2 (T.tendsto_devMap_fareyPos (γ := a) (e₀ := 0) a.one_mem ?_ ?_ h₁)
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using huI r hr
      · exact (a.continuousOn 1 (right_mem_Icc.2 zero_le_one)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLT_of_mem ⟨zero_lt_one, le_rfl⟩)
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using hp r hr
    · exact ((hcI.continuousAt (Ioo_mem_nhds hs'.1 hs'.2)).congr (eventuallyEq_of_mem
        (Ioo_mem_nhds hs'.1 hs'.2) fun r hr => (huI r hr).symm)).continuousWithinAt
  · rw [huI s hs]
    obtain ⟨f, z, b, hpc, hNb⟩ := hN s hs
    obtain ⟨p, hpar⟩ := T.exists_isUnfoldedNode d hNb
    exact (T.isStraightTiling_fareyPos d p).devMap_mem_ball ⟨f, z, b, hpc, hpar⟩

/-- A lift which somewhere lies on the developed sheets lies on them throughout. -/
lemma forall_mem_devDomain_of_liftJoins {γ : ℝ → S.carrier}
    {G : ℝ → T.CrossingSpace T.fareyCocycle} {c c' : T.Cusp T.fareyCocycle}
    (h : T.LiftJoins T.fareyCocycle γ G c c')
    (hN : ∃ s ∈ Ioo (0 : ℝ) 1, G s ∈ devDomain (T.IsNode d)) :
    ∀ s ∈ Ioo (0 : ℝ) 1, G s ∈ devDomain (T.IsNode d) := by
  obtain ⟨s₀, hs₀, f, z, b, hp, hNb⟩ := hN
  obtain ⟨p, hpar⟩ := T.exists_isUnfoldedNode d hNb
  intro s hs
  obtain ⟨g, y, b', hq, hpar'⟩ := (T.isStraightTiling_fareyPos d p).mem_domain_of_isPreconnected
    isPreconnected_Ioo h.1 hs₀ hs ⟨f, z, b, hp, hpar⟩
  exact ⟨g, y, b', hq, hpar'.isNode⟩

/-- A lift of an interior arc joining two different places develops to an arc across the disc. -/
lemma exists_isDiscArc {a : IdealArc S} (ha : a.IsInterior)
    {G : ℝ → T.CrossingSpace T.fareyCocycle} {c c' : T.Cusp T.fareyCocycle}
    (h : T.LiftJoins T.fareyCocycle a G c c')
    (hN : ∃ s ∈ Ioo (0 : ℝ) 1, G s ∈ devDomain (T.IsNode d))
    (hne : T.cuspFarey c ≠ T.cuspFarey c') :
    ∃ u : ℝ → ℂ, IsDiscArc u ∧ u 0 = circlePoint (T.cuspFarey c) ∧
      u 1 = circlePoint (T.cuspFarey c') ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, u s = devMap T.fareyPos 0 (G s) := by
  have hN' := T.forall_mem_devDomain_of_liftJoins d h hN
  obtain ⟨u, huc, hu₀, hu₁, hub, huI⟩ := T.exists_devPath d h hN'
  have hsph : ∀ x : FareyCusp, circlePoint x ∉ ball (0 : ℂ) 1 := fun x hmem => by
    rw [mem_ball_zero_iff, norm_circlePoint] at hmem
    exact lt_irrefl _ hmem
  have hu : IsDiscArc u := by
    refine ⟨huc, ?_, hu₀ ▸ norm_circlePoint _, hu₁ ▸ norm_circlePoint _, hub⟩
    intro s hs t ht he
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs' <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · rfl
    · exact absurd (circlePoint_injective (hu₀.symm.trans (he.trans hu₁))) hne
    · exact absurd (hu₀ ▸ he.symm ▸ hub ht') (hsph _)
    · exact absurd (circlePoint_injective (hu₀.symm.trans (he.symm.trans hu₁))) hne
    · rfl
    · exact absurd (hu₁ ▸ he.symm ▸ hub ht') (hsph _)
    · exact absurd (hu₀ ▸ he ▸ hub hs') (hsph _)
    · exact absurd (hu₁ ▸ he ▸ hub hs') (hsph _)
    · have hG : G s = G t := T.eq_of_devMap_eq d (hN' s hs')
        (hN' t ht')
        ((h.2.1 s hs').symm ▸ ha (mem_image_of_mem _ hs')) (by rw [← huI s hs', ← huI t ht', he])
      exact a.injOn hs' ht' ((h.2.1 s hs').symm.trans (hG ▸ h.2.1 t ht'))
  exact ⟨u, hu, hu₀, hu₁, huI⟩

/-- **Chords of disjoint arcs do not cross**: two lifts on the sheets developed from one dart of
two disjoint arcs, or of one arc, one of them interior, have non-crossing chords. -/
theorem not_crosses_of_liftJoins {a b : IdealArc S} (ha : a.IsInterior)
    (hab : Disjoint a.inner b.inner ∨ b = a) {G G' : ℝ → T.CrossingSpace T.fareyCocycle}
    {c c' e e' : T.Cusp T.fareyCocycle} (h : T.LiftJoins T.fareyCocycle a G c c')
    (h' : T.LiftJoins T.fareyCocycle b G' e e')
    (hN : ∃ s ∈ Ioo (0 : ℝ) 1, G s ∈ devDomain (T.IsNode d))
    (hN' : ∃ s ∈ Ioo (0 : ℝ) 1, G' s ∈ devDomain (T.IsNode d)) :
    ¬Crosses (T.cuspFarey c) (T.cuspFarey c') (T.cuspFarey e) (T.cuspFarey e') := by
  intro hx
  have hne : T.cuspFarey c ≠ T.cuspFarey c' := hx.ne
  obtain ⟨u, hu, hu₀, hu₁, huI⟩ := T.exists_isDiscArc d ha h hN hne
  obtain ⟨v, hvc, hv₀, hv₁, hvb, hvI⟩ :=
    T.exists_devPath d h' (T.forall_mem_devDomain_of_liftJoins d h' hN')
  have hsph : ∀ x : FareyCusp, circlePoint x ∉ ball (0 : ℂ) 1 := fun x hmem => by
    rw [mem_ball_zero_iff, norm_circlePoint] at hmem
    exact lt_irrefl _ hmem
  have hkey : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      devMap T.fareyPos 0 (G s) = devMap T.fareyPos 0 (G' t) → G s = G' t := fun s hs t ht he =>
    T.eq_of_devMap_eq d (T.forall_mem_devDomain_of_liftJoins d h hN s hs)
      (T.forall_mem_devDomain_of_liftJoins d h' hN' t ht)
      ((h.2.1 s hs).symm ▸ ha (mem_image_of_mem _ hs)) he
  have hvm : MapsTo v (Icc 0 1) (closedBall 0 1) := fun s hs => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · simp [hv₀, norm_circlePoint]
    · simp [hv₁, norm_circlePoint]
    · exact ball_subset_closedBall (hvb hs')
  obtain ⟨t, ht, s, hs, hst⟩ := exists_mem_discArc_of_area_neg hu hvc hvm
    (hv₀ ▸ norm_circlePoint _) (hv₁ ▸ norm_circlePoint _) (by
      rw [hu₀, hu₁, hv₀, hv₁, area_circlePoint, area_circlePoint]
      have hn := fun x : FareyCusp => normSq_pos x
      have hlt : (turn (T.cuspFarey c) (T.cuspFarey e) (T.cuspFarey c') : ℝ) *
          turn (T.cuspFarey c) (T.cuspFarey e') (T.cuspFarey c') < 0 := by
        exact_mod_cast crosses_iff_turn.1 hx
      rw [div_mul_div_comm]
      refine div_neg_of_neg_of_pos ?_ (by
        have := hn (T.cuspFarey c); have := hn (T.cuspFarey c'); have := hn (T.cuspFarey e)
        have := hn (T.cuspFarey e'); positivity)
      linarith)
  have hx' : ∀ x, x = T.cuspFarey e ∨ x = T.cuspFarey e' →
      x ≠ T.cuspFarey c ∧ x ≠ T.cuspFarey c' := by
    intro x hxe
    constructor <;> rintro rfl <;> rcases hxe with e₁ | e₁ <;>
      simp [Crosses, ← e₁] at hx
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs' <;>
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
  · exact (hx' _ (.inl rfl)).1 (circlePoint_injective (hv₀.symm.trans (hst.symm.trans hu₀)))
  · exact (hx' _ (.inr rfl)).1 (circlePoint_injective (hv₁.symm.trans (hst.symm.trans hu₀)))
  · exact hsph _ (hu₀ ▸ hst ▸ hvb ht')
  · exact (hx' _ (.inl rfl)).2 (circlePoint_injective (hv₀.symm.trans (hst.symm.trans hu₁)))
  · exact (hx' _ (.inr rfl)).2 (circlePoint_injective (hv₁.symm.trans (hst.symm.trans hu₁)))
  · exact hsph _ (hu₁ ▸ hst ▸ hvb ht')
  · exact hsph _ (hv₀ ▸ hst ▸ hu.mapsTo hs')
  · exact hsph _ (hv₁ ▸ hst ▸ hu.mapsTo hs')
  · have hG := hkey s hs' t ht' (by rw [← huI s hs', ← hvI t ht', hst])
    have hpt : a s = b t := (h.2.1 s hs').symm.trans (hG ▸ h'.2.1 t ht')
    rcases hab with hd | rfl
    · exact disjoint_left.1 hd (mem_image_of_mem _ hs') ⟨t, ht', hpt.symm⟩
    · obtain rfl := b.injOn hs' ht' hpt
      obtain ⟨-, rfl, rfl⟩ := h.eq_of_apply_eq h' hs' hG
      simp [Crosses] at hx

end IdealTriangulation

end Canon

end
