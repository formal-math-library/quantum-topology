/-
A collared smooth family of tangles whose two ends are in generic position can be replaced by a
family with the same ends whose projection is generic except at finitely many event times.
-/
import Canon.Lemmas.Tangle.PertCollar
import Canon.Lemmas.Tangle.DefectJets
import Canon.Lemmas.Tangle.DefectEvents
import Canon.Lemmas.Tangle.DefectFinite

/-!
# Generic families of tangles

Let `F` be a smooth family of tangles with fixed end points and with collars, constant before
the time `0` and after the time `1`, whose members `F 0` and `F 1` have generic projections.
This file perturbs `F` as in `Canon.Lemmas.Tangle.PertFamily`, with a cut-off function that is
positive exactly at the heights away from the collars, and shows that for almost every small
perturbation the new family is generic except at finitely many times strictly between `0` and
`1`, each of which is an event time (`TangleB.exists_generic_family`).

The points of the projection at which something can go wrong (`TangleB.IsSingularPoint`) are
points at which the perturbation is not damped: a point at a height near the top or the bottom
face lies on the vertical part of an arc, in the plane `y = 0`, where the projection is regular,
and every point of the perturbed tangle over the same point of the plane is a point of the plane
`y = 0` as well, hence the same point.  So the perturbation is free at all singular points, and
the jets of the projection there are generic for almost every choice of the coefficients.
-/

open Set Filter Topology Reidemeister.Smooth MeasureTheory
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### The margin of a family -/

/-- The points of a tangle of a family lie strictly between the four side faces of its box. -/
theorem familyCurve_mem_sides (F : ℝ → TangleB a c) (u : ℝ) {k : Fin a ⊕ Fin c} {t : ℝ}
    (ht : t ∈ familyDomain k) :
    0 < (familyCurve F k u t).1 ∧ (familyCurve F k u t).1 < (F u).width ∧
      -1 < (familyCurve F k u t).2.1 ∧ (familyCurve F k u t).2.1 < 1 := by
  cases k with
  | inl i =>
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    rcases eq_or_lt_of_le ht'.1 with h0 | h0
    · obtain ⟨h1, h2, h3, -⟩ := (F u).arc_zero_mem i
      rw [← h0]
      exact ⟨h1, h2, by rw [show (familyCurve F (Sum.inl i) u 0).2.1 = 0 from h3]; norm_num,
        by rw [show (familyCurve F (Sum.inl i) u 0).2.1 = 0 from h3]; norm_num⟩
    · rcases eq_or_lt_of_le ht'.2 with h1 | h1
      · obtain ⟨h2, h3, h4, -⟩ := (F u).arc_one_mem i
        rw [h1]
        exact ⟨h2, h3, by rw [show (familyCurve F (Sum.inl i) u 1).2.1 = 0 from h4]; norm_num,
          by rw [show (familyCurve F (Sum.inl i) u 1).2.1 = 0 from h4]; norm_num⟩
      · obtain ⟨h2, h3, h4, h5, -, -⟩ := (F u).arc_mem_openBox i t ⟨h0, h1⟩
        exact ⟨h2, h3, h4, h5⟩
  | inr j =>
    obtain ⟨h2, h3, h4, h5, -, -⟩ := (F u).circle_mem_openBox j t
    exact ⟨h2, h3, h4, h5⟩

/-- **The margin of a family.**  The points of the members of a smooth family of tangles that is
constant before the time `0` and after the time `1` stay at a positive distance from the four
side faces of the box. -/
theorem exists_family_margin {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hconst0 : ∀ u ≤ 0, F u = F 0) (hconst1 : ∀ u, 1 ≤ u → F u = F 1) :
    ∃ m > 0, ∀ u k, ∀ t ∈ familyDomain k,
      m < (familyCurve F k u t).1 ∧ (familyCurve F k u t).1 < (F 0).width - m ∧
        -1 + m < (familyCurve F k u t).2.1 ∧ (familyCurve F k u t).2.1 < 1 - m := by
  set w := (F 0).width with hw
  -- the distance to the side faces, along each component
  have key : ∀ k : Fin a ⊕ Fin c, ∃ m > 0, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      m ≤ min (min (familyCurve F k z.1 z.2).1 (w - (familyCurve F k z.1 z.2).1))
        (min (1 + (familyCurve F k z.1 z.2).2.1) (1 - (familyCurve F k z.1 z.2).2.1)) := by
    intro k
    have hc : Continuous fun z : ℝ × ℝ => familyCurve F k z.1 z.2 :=
      (hF.contDiff_familyCurve k).continuous
    have hg : Continuous fun z : ℝ × ℝ =>
        min (min (familyCurve F k z.1 z.2).1 (w - (familyCurve F k z.1 z.2).1))
          (min (1 + (familyCurve F k z.1 z.2).2.1) (1 - (familyCurve F k z.1 z.2).2.1)) :=
      (hc.fst.min (continuous_const.sub hc.fst)).min
        ((continuous_const.add hc.snd.fst).min (continuous_const.sub hc.snd.fst))
    have hpos : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        0 < min (min (familyCurve F k z.1 z.2).1 (w - (familyCurve F k z.1 z.2).1))
          (min (1 + (familyCurve F k z.1 z.2).2.1) (1 - (familyCurve F k z.1 z.2).2.1)) := by
      intro z hz
      have hdom : z.2 ∈ familyDomain k := by
        cases k with
        | inl i => exact hz.2
        | inr j => exact mem_univ _
      obtain ⟨h1, h2, h3, h4⟩ := familyCurve_mem_sides F z.1 hdom
      rw [hF.width_eq z.1 0] at h2
      exact lt_min (lt_min h1 (by linarith)) (lt_min (by linarith) (by linarith))
    obtain ⟨m, hm, hle⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le' hg.continuousOn
      hpos
    exact ⟨m, hm, hle⟩
  choose mk hmk hle using key
  obtain ⟨m₀, hm₀, hm₀le⟩ := exists_pos_forall_le_of_finite mk hmk
  refine ⟨m₀ / 2, by positivity, fun u k t ht => ?_⟩
  -- reduce the time to the unit interval
  obtain ⟨u', hu', hFu⟩ := exists_mem_Icc_eq hconst0 hconst1 u
  -- reduce the parameter to the unit interval
  obtain ⟨n, hn⟩ := exists_sub_int_mul_mem_Icc ht
  have hper : familyCurve F k u' (t - n * familyPeriod k) = familyCurve F k u t := by
    have h1 : familyCurve F k u = familyCurve F k u' := by
      cases k with
      | inl i => simp only [familyCurve, hFu]
      | inr j => simp only [familyCurve, hFu]
    rw [h1]
    exact (periodic_familyCurve F k u').sub_int_mul_eq n
  have hb := hle k (u', t - n * familyPeriod k) ⟨hu', hn⟩
  rw [hper] at hb
  have hb' := (hm₀le k).trans hb
  simp only [le_min_iff] at hb'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hb'
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Singular points are not damped -/

section Singular

variable {S D : ℕ} {p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)} {F G : ℝ → TangleB a c}

/-- At a point where a smooth nonnegative cut-off function vanishes the ambient map does not
change the velocity of a curve. -/
theorem deriv_pertMap_comp_of_eq_zero {cut : ℝ × ℝ × ℝ → ℝ} (hcut : ContDiff ℝ ∞ cut)
    (hnn : ∀ q, 0 ≤ cut q) {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (h : cut (γ t) = 0) (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    deriv (fun s => pertMap S D cut p r (γ s)) t = deriv γ t := by
  have h1 : HasFDerivAt (pertVec S D cut p) (fderiv ℝ (pertVec S D cut p) (γ t)) (γ t) :=
    (((contDiff_pertVec_right hcut p).differentiable (by simp)) (γ t)).hasFDerivAt
  rw [fderiv_pertVec_of_eq_zero hcut hnn h] at h1
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q + r • pertVec S D cut p q)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) + r • (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)) (γ t) :=
    (hasFDerivAt_id (γ t)).add (h1.const_smul r)
  have h3 := h2.comp_hasDerivAt t hγ.hasDerivAt
  have h4 : deriv ((fun q : ℝ × ℝ × ℝ => q + r • pertVec S D cut p q) ∘ γ) t = deriv γ t := by
    rw [h3.deriv]
    simp
  exact h4

/-- **Singular points are not damped.**  Let `G` be the perturbation of a collared smooth family
`F` by small coefficients, for the cut-off function of a box that contains all points of the
family at the heights away from the collars.  Then the cut-off function does not vanish at the
points of `F` that correspond to the singular points of the projection of `G`. -/
theorem IsPertFamily.boxCut_ne_zero_of_isSingularPoint {m ζ ε η : ℝ}
    (h : IsPertFamily S D (boxCut m ζ (F 0).width (F 0).height) p F G)
    (hF : IsSmoothFamily F) (hcol : IsCollared F η (2 * ζ)) (hε : ε ≤ ζ / 2)
    (hp : IsSmallPert S D (boxCut m ζ (F 0).width (F 0).height) (F 0).width (F 0).height ε p)
    (hmargin : ∀ u k, ∀ t ∈ familyDomain k,
      m < (familyCurve F k u t).1 ∧ (familyCurve F k u t).1 < (F 0).width - m ∧
        -1 + m < (familyCurve F k u t).2.1 ∧ (familyCurve F k u t).2.1 < 1 - m)
    {u : ℝ} {k : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ familyDomain k)
    (hs : IsSingularPoint G u k t) :
    boxCut m ζ (F 0).width (F 0).height (familyCurve F k u t) ≠ 0 := by
  intro h0
  have hcol' := hcol
  obtain ⟨hη, hη2, hζ2, hbot, htop, hmid, hcirc⟩ := hcol
  have hζ : 0 < ζ := by linarith
  have hheight : (F u).height = (F 0).height := hF.height_eq u 0
  set q := familyCurve F k u t with hq
  -- the point lies at a height near the top or the bottom face
  have hz : q.2.2 ≤ ζ ∨ (F 0).height - ζ ≤ q.2.2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3, h4⟩ := hmargin u k t ht
    exact boxCut_ne_zero_iff.2 ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hcon.1, hcon.2⟩ h0
  -- so it lies on the vertical part of an arc
  have hvert : q.2.1 = 0 ∧ (deriv (familyCurve F k u) t).1 = 0 ∧
      (deriv (familyCurve F k u) t).2.1 = 0 := by
    cases k with
    | inl i =>
      have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      have hd : Differentiable ℝ ((F u).arc i) := ((F u).arc_contDiff i).differentiable (by simp)
      by_cases h1 : t ≤ η
      · have hv := deriv_vertical_of_forall hd hη (hbot u i) ⟨ht'.1, h1⟩
        exact ⟨(hbot u i t ⟨ht'.1, h1⟩).2, hv.1, hv.2⟩
      · by_cases h2 : 1 - η ≤ t
        · have hv := deriv_vertical_of_forall hd (by linarith : 1 - η < 1) (htop u i) ⟨h2, ht'.2⟩
          exact ⟨(htop u i t ⟨h2, ht'.2⟩).2, hv.1, hv.2⟩
        · push Not at h1 h2
          have h3 := hmid u i t ⟨h1.le, h2.le⟩
          rw [hheight] at h3
          have h4 : q.2.2 = ((F u).arc i t).2.2 := rfl
          rcases hz with hz | hz <;> (exfalso; linarith [h3.1, h3.2])
    | inr j =>
      have h3 := hcirc u j t
      rw [hheight] at h3
      have h4 : q.2.2 = ((F u).circle j t).2.2 := rfl
      rcases hz with hz | hz <;> (exfalso; linarith [h3.1, h3.2])
  obtain ⟨hy, hv1, hv2⟩ := hvert
  have hcut := contDiff_boxCut m ζ (F 0).width (F 0).height
  have hGq : familyCurve G k u t = q := (h.curve_eq u k t).trans (pertMap_of_eq_zero h0 p _)
  rcases hs with hs | ⟨k', t', ht', hne, hproj⟩
  · -- the velocity of the projection is the vertical velocity of the arc
    rw [deriv_projCurve] at hs
    have hfun : familyCurve G k u = fun s =>
        pertMap S D (boxCut m ζ (F 0).width (F 0).height) p (damping u) (familyCurve F k u s) :=
      funext (h.curve_eq u k)
    rw [hfun, deriv_pertMap_comp_of_eq_zero hcut (boxCut_nonneg m ζ _ _)
      (differentiable_familyCurve F k u t) h0] at hs
    have h1 : (deriv (familyCurve F k u) t).2.2 = 0 := congrArg Prod.snd hs
    exact deriv_familyCurve_ne_zero F u ht (Prod.ext hv1 (Prod.ext hv2 h1))
  · -- another point over the same point of the plane lies in the plane `y = 0` as well
    apply hne
    set q' := familyCurve F k' u t' with hq'
    set g' := familyCurve G k' u t' with hg'
    have hg'eq : g' = pertMap S D (boxCut m ζ (F 0).width (F 0).height) p (damping u) q' :=
      h.curve_eq u k' t'
    have hx : g'.1 = q.1 := by
      have := congrArg Prod.fst hproj
      rw [projCurve, projCurve, hGq] at this
      exact this
    have hzz : g'.2.2 = q.2.2 := by
      have := congrArg Prod.snd hproj
      rw [projCurve, projCurve, hGq] at this
      exact this
    have hlt : ‖g' - q'‖ < ε := by
      rw [hg'eq]
      exact hp.norm_pertMap_sub_lt (abs_damping_le_one u) (hF.familyCurve_mem_closedBox u ht')
    have hdz : |g'.2.2 - q'.2.2| < ε :=
      lt_of_le_of_lt ((norm_snd_le (g' - q').2).trans (norm_snd_le (g' - q'))) hlt
    rw [abs_sub_lt_iff] at hdz
    have hy' : q'.2.1 = 0 := by
      rcases hcol'.mem_openBox_or u ht' with ⟨-, h1, h2⟩ | h1
      · rw [hheight] at h2
        rcases hz with hz | hz <;> (exfalso; linarith [hdz.1, hdz.2])
      · exact h1
    have hgy : g'.2.1 = 0 := by
      rw [hg'eq, pertMap_snd_fst]
      exact hy'
    rw [hGq]
    exact Prod.ext hx (Prod.ext (hgy.trans hy.symm) hzz)

/-- The families of singular points of the perturbed family at a time strictly between `0` and
`1` are good for the perturbation: the damping function does not vanish at them, the velocities
of the given family do not vanish, and the points of the given family are pairwise distinct. -/
theorem IsPertFamily.goodPts {m ζ ε η : ℝ}
    (h : IsPertFamily S D (boxCut m ζ (F 0).width (F 0).height) p F G)
    (hF : IsSmoothFamily F) (hcol : IsCollared F η (2 * ζ)) (hε : ε ≤ ζ / 2)
    (hp : IsSmallPert S D (boxCut m ζ (F 0).width (F 0).height) (F 0).width (F 0).height ε p)
    (hmargin : ∀ u k, ∀ t ∈ familyDomain k,
      m < (familyCurve F k u t).1 ∧ (familyCurve F k u t).1 < (F 0).width - m ∧
        -1 + m < (familyCurve F k u t).2.1 ∧ (familyCurve F k u t).2.1 < 1 - m)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {n : ℕ} (κ : Fin n → Fin a ⊕ Fin c) (τ : Fin n → ℝ)
    (hmem : ∀ l, τ l ∈ familyDomain (κ l))
    (hne : ∀ l l', l ≠ l' → familyCurve G (κ l) u (τ l) ≠ familyCurve G (κ l') u (τ l'))
    (hs : ∀ l, IsSingularPoint G u (κ l) (τ l)) :
    GoodPts (fun u k t => damping u * boxCut m ζ (F 0).width (F 0).height (familyCurve F k u t))
      (fun u k t => spaceEquiv (familyCurve F k u t)) κ (u, τ) := by
  refine ⟨fun l => ?_, fun l => ?_, fun l l' hll heq => ?_⟩
  · exact mul_ne_zero (fun h0 => (damping_eq_zero_iff u).1 h0 hu)
      (h.boxCut_ne_zero_of_isSingularPoint hF hcol hε hp hmargin (hmem l) (hs l))
  · have h1 : deriv (fun t => spaceEquiv (familyCurve F (κ l) u t)) (τ l) =
        spaceEquiv (deriv (familyCurve F (κ l) u) (τ l)) :=
      (spaceEquiv.hasFDerivAt.comp_hasDerivAt (τ l)
        (differentiable_familyCurve F (κ l) u (τ l)).hasDerivAt).deriv
    show deriv (fun t => spaceEquiv (familyCurve F (κ l) u t)) (τ l) ≠ 0
    rw [h1]
    intro h2
    exact deriv_familyCurve_ne_zero F u (hmem l) (spaceEquiv.map_eq_zero_iff.1 h2)
  · have h1 : familyCurve F (κ l) u (τ l) = familyCurve F (κ l') u (τ l') :=
      spaceEquiv.injective heq
    exact hne l l' hll (by rw [h.curve_eq, h.curve_eq, h1])

end Singular

/-! ### Generic families -/

/-- **Generic families of tangles.**  A smooth family `F` of tangles with fixed end points and
with collars, constant before the time `0` and after the time `1`, whose members `F 0` and `F 1`
have generic projections, can be replaced by a smooth family `G` with fixed end points and with
collars, with `G 0 = F 0` and `G 1 = F 1`, whose members `G u`, `0 ≤ u ≤ 1`, have generic
projections except at finitely many times strictly between `0` and `1`, each of which is an
event time: exactly one nondegenerate cusp, tangency or triple point occurs. -/
theorem exists_generic_family {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hE : HasFixedEnds F) {η ζ : ℝ} (hcol : IsCollared F η ζ)
    (hconst0 : ∀ u ≤ 0, F u = F 0) (hconst1 : ∀ u, 1 ≤ u → F u = F 1)
    (hg0 : (F 0).HasGenericProjection) (hg1 : (F 1).HasGenericProjection) :
    ∃ G : ℝ → TangleB a c, IsSmoothFamily G ∧ HasFixedEnds G ∧ G 0 = F 0 ∧ G 1 = F 1 ∧
      (∃ η' ζ', IsCollared G η' ζ') ∧
      ∃ S : Finset ℝ, (∀ e ∈ S, 0 < e ∧ e < 1) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, u ∉ S → (G u).HasGenericProjection) ∧
        ∀ e ∈ S, IsEventTime G e := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, 42 < S := ⟨43, by norm_num⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, 23 ≤ D := ⟨23, le_refl _⟩
  have hζ : 0 < ζ := hcol.2.2.1
  have hcol2 : IsCollared F η (2 * (ζ / 2)) := by
    rw [mul_div_cancel₀ ζ (two_ne_zero' ℝ)]
    exact hcol
  obtain ⟨m, hm, hmargin⟩ := exists_family_margin hF hconst0 hconst1
  have hcut : ContDiff ℝ ∞ (boxCut m (ζ / 2) (F 0).width (F 0).height) :=
    contDiff_boxCut _ _ _ _
  have hε : 0 < min m (ζ / 4) := lt_min hm (by linarith)
  have hε2 : min m (ζ / 4) ≤ ζ / 2 / 2 := (min_le_right _ _).trans (by linarith)
  -- almost every small perturbation has generic jets at the good families of points
  have hsmall := eventually_isSmallPert (S := S) (D := D) hcut (F 0).width (F 0).height hε
  have hθ : ∀ k : Fin a ⊕ Fin c, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      damping q.1 * boxCut m (ζ / 2) (F 0).width (F 0).height (familyCurve F k q.1 q.2) :=
    fun k => (contDiff_damping.comp contDiff_fst).mul (hcut.comp (hF.contDiff_familyCurve k))
  have hFs : ∀ k : Fin a ⊕ Fin c, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      spaceEquiv (familyCurve F k q.1 q.2) :=
    fun k => spaceEquiv.contDiff.comp (hF.contDiff_familyCurve k)
  have hcs : ∀ k : Fin a ⊕ Fin c, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      planeEquiv (projCurve F k q.1 q.2) :=
    fun k => planeEquiv.contDiff.comp (hF.contDiff_projCurve k)
  have hae := ae_genericJetsOn (S := S) (D := D) hS hD
    (θ := fun u k t => damping u * boxCut m (ζ / 2) (F 0).width (F 0).height (familyCurve F k u t))
    (F := fun u k t => spaceEquiv (familyCurve F k u t))
    (c := fun u k t => planeEquiv (projCurve F k u t)) hθ hFs hcs Measure.addHaar
  obtain ⟨p, hp, hgen⟩ := exists_and_of_eventually_of_ae Measure.addHaar _ hsmall hae
  -- the perturbed family
  obtain ⟨G, hG⟩ := exists_isPertFamily hF hm.le (by positivity : (0 : ℝ) ≤ ζ / 2)
    (min_le_left _ _) ((min_le_right _ _).trans (by linarith)) hp
  have hGs : IsSmoothFamily G := hG.isSmoothFamily hcut hF
  rw [← hG.planeEquiv_projCurve] at hgen
  have hG0 : (G 0).HasGenericProjection := by
    rw [hG.zero_eq]
    exact hg0
  have hG1 : (G 1).HasGenericProjection := by
    rw [hG.one_eq]
    exact hg1
  -- all defects are nondegenerate
  have hnd : ∀ u ∈ Icc (0 : ℝ) 1, HasNondegenerateDefects G u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0]
      exact hG0.hasNondegenerateDefects
    · rcases eq_or_lt_of_le hu.2 with h1 | h1
      · rw [h1]
        exact hG1.hasNondegenerateDefects
      · exact hasNondegenerateDefects_of_genericJetsOn hGs hgen fun n κ τ hmem hne hs =>
          hG.goodPts hF hcol2 hε2 hp hmargin ⟨h0, h1⟩ κ τ hmem hne hs
  have hfin := finite_setOf_not_hasGenericProjection hGs hnd
  refine ⟨G, hGs, hG.hasFixedEnds (by positivity) hF hE, hG.zero_eq, hG.one_eq,
    hG.isCollared hF hcol2 hconst0 hconst1 hε2 hp, hfin.toFinset, fun e he => ?_,
    fun u hu hnot => ?_, fun e he => ?_⟩
  · rw [Set.Finite.mem_toFinset] at he
    obtain ⟨⟨h0, h1⟩, hne⟩ := he
    refine ⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_⟩
    · rintro rfl
      exact hne hG0
    · rintro rfl
      exact hne hG1
  · by_contra hne
    exact hnot (hfin.mem_toFinset.2 ⟨hu, hne⟩)
  · rw [Set.Finite.mem_toFinset] at he
    exact (hnd e he.1).isEventTime he.2

end TangleB
