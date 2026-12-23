import Canon.Other.Proofs.Lemmas.Manifold.EuclideanPlane
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree

/-!
# The crossing of two lines in the plane

Two lines that leave a point along the axes of a coordinate system `g` have, as the difference
`(s, t) ↦ P s - Q (-t)`, a map with the local class of `g`. When the lines are moved and meet only
in a bounded set of parameters, the class on a large circle does not change; so coordinate systems
at the crossings of two pairs of lines which are moved to each other have the same sense.

## Main definitions

* `Canon.crossingDifference`: the difference of two lines.

## Main results

* `Canon.hasLocalClass_crossingDifference`
* `Canon.isOrientationPreservingAt_iff_of_crossings`
-/

noncomputable section

open Set Filter Topology Metric
open scoped unitInterval

namespace Canon

/-- The difference of two lines, the second one run backwards. -/
def crossingDifference (P Q : ℝ → EuclideanPlane) (v : EuclideanPlane) : EuclideanPlane :=
  P (v 0) - Q (-v 1)

theorem continuous_crossingDifference {P Q : ℝ → EuclideanPlane} (hP : Continuous P)
    (hQ : Continuous Q) :
    Continuous (crossingDifference P Q) :=
  (hP.comp (PiLp.continuous_apply 2 _ 0)).sub (hQ.comp (PiLp.continuous_apply 2 _ 1).neg)

private theorem toLp_vecCons_eq_iff {a b c d : ℝ} :
    (!₂[a, b] : EuclideanPlane) = !₂[c, d] ↔ a = c ∧ b = d := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']⟩
  have h' := fun i => congrArg (fun v : EuclideanPlane => v i) h
  exact ⟨by simpa using h' 0, by simpa using h' 1⟩

private theorem continuous_toLp_vecCons {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x => (!₂[a x, b x] : EuclideanPlane) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> assumption)

private theorem eq_zero_of_sign_convex {x y : ℝ} {t : I} (hp : 0 < x → 0 < y) (hn : x < 0 → y < 0)
    (h : (1 - (t : ℝ)) * y + t * x = 0) : x = 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have := hn hx
    rcases t.2.2.lt_or_eq with ht | ht <;> nlinarith [t.2.1]
  · exact hx
  · have := hp hx
    rcases t.2.2.lt_or_eq with ht | ht <;> nlinarith [t.2.1]

/-- A line which leaves `g 0` along the `i`th axis of `g` has a continuous signed coordinate on
that axis near the start. -/
theorem exists_axisCoordinate {g : EuclideanPlane → EuclideanPlane} (hg : IsOpenEmbedding g)
    {P : ℝ → EuclideanPlane}
    (hP : Continuous P) (h0 : P 0 = g 0) (i : Fin 2)
    (hpos : ∀ᶠ s in 𝓝[>] 0, ∃ a > 0, P s = g (EuclideanSpace.single i a))
    (hneg : ∀ᶠ s in 𝓝[<] 0, ∃ a < 0, P s = g (EuclideanSpace.single i a)) :
    ∃ A : ℝ → ℝ, ∀ᶠ s in 𝓝 0, ContinuousAt A s ∧
      P s = g (EuclideanSpace.single i (A s)) ∧ (0 < s → 0 < A s) ∧ (s < 0 → A s < 0) := by
  let e := hg.toOpenPartialHomeomorph
  have hsrc : ∀ v, e.symm (g v) = v := fun v => e.left_inv (by simp [e])
  have key : ∀ s a, P s = g (EuclideanSpace.single i a) → e.symm (P s) i = a := fun s a h => by
    rw [h, hsrc]
    simp
  refine ⟨fun s => e.symm (P s) i, ?_⟩
  have hmem : ∀ᶠ s in 𝓝 0, P s ∈ e.target :=
    hP.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (by simp [e, h0]))
  have hz : ∀ᶠ s in 𝓝 (0 : ℝ), P s = g (EuclideanSpace.single i (e.symm (P s) i)) ∧
      (0 < s → 0 < e.symm (P s) i) ∧ (s < 0 → e.symm (P s) i < 0) := by
    rw [eventually_nhdsWithin_iff] at hpos hneg
    filter_upwards [hpos, hneg] with s hp hn
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · obtain ⟨a, ha, h⟩ := hn hs
      rw [key s a h]
      exact ⟨h, fun h' => absurd h' hs.asymm, fun _ => ha⟩
    · have e0 : EuclideanSpace.single i (0 : ℝ) = 0 := by ext j; simp
      simp [h0, hsrc, e0]
    · obtain ⟨a, ha, h⟩ := hp hs
      rw [key s a h]
      exact ⟨h, fun _ => ha, fun h' => absurd h' hs.asymm⟩
  filter_upwards [hmem, hz] with s hs hs'
  exact ⟨(PiLp.continuous_apply 2 _ i).continuousAt.comp
    ((e.continuousAt_symm hs).comp hP.continuousAt), hs'⟩

/-- Lines along the axes of a coordinate system have, as their difference, a map with its local
class. -/
theorem hasLocalClass_crossingDifference {g : EuclideanPlane → EuclideanPlane}
    (hg : IsOpenEmbedding g) {P Q : ℝ → EuclideanPlane}
    (hP : Continuous P) (hQ : Continuous Q) (hP0 : P 0 = g 0) (hQ0 : Q 0 = g 0)
    (hPp : ∀ᶠ s in 𝓝[>] 0, ∃ a > 0, P s = g (EuclideanSpace.single 0 a))
    (hPn : ∀ᶠ s in 𝓝[<] 0, ∃ a < 0, P s = g (EuclideanSpace.single 0 a))
    (hQp : ∀ᶠ s in 𝓝[>] 0, ∃ a > 0, Q s = g (EuclideanSpace.single 1 a))
    (hQn : ∀ᶠ s in 𝓝[<] 0, ∃ a < 0, Q s = g (EuclideanSpace.single 1 a))
    {F : C(sphere (0 : EuclideanPlane) 1, {v : EuclideanPlane // v ≠ 0})}
        (hF : HasLocalClass g 0 F) :
    HasLocalClass (crossingDifference P Q) 0 F := by
  obtain ⟨A, hA⟩ := exists_axisCoordinate hg hP hP0 0 hPp hPn
  obtain ⟨B, hB⟩ := exists_axisCoordinate hg hQ hQ0 1 hQp hQn
  obtain ⟨ε, hε, hA⟩ := Metric.eventually_nhds_iff.1 hA
  obtain ⟨ε', hε', hB⟩ := Metric.eventually_nhds_iff.1 hB
  filter_upwards [hF, Ioo_mem_nhdsGT (lt_min hε hε')] with r ⟨G, hG, hGF⟩ hr
  obtain ⟨hrε, hrε'⟩ := lt_min_iff.1 hr.2
  have hcoord : ∀ (u : sphere (0 : EuclideanPlane) 1) i, |r * u.1 i| ≤ r := fun u i => by
    have := PiLp.norm_apply_le u.1 i
    rw [mem_sphere_zero_iff_norm.1 u.2, Real.norm_eq_abs] at this
    rw [abs_mul, abs_of_pos hr.1]
    exact mul_le_of_le_one_right hr.1.le this
  let a : sphere (0 : EuclideanPlane) 1 → ℝ := fun u => A (r * u.1 0)
  let b : sphere (0 : EuclideanPlane) 1 → ℝ := fun u => -B (-(r * u.1 1))
  have fa : ∀ u : sphere (0 : EuclideanPlane) 1, ContinuousAt A (r * u.1 0) ∧
      P (r * u.1 0) = g (EuclideanSpace.single 0 (a u)) ∧
      (0 < r * u.1 0 → 0 < a u) ∧ (r * u.1 0 < 0 → a u < 0) := fun u =>
    hA (by simpa [Real.dist_eq] using (hcoord u 0).trans_lt hrε)
  have fb : ∀ u : sphere (0 : EuclideanPlane) 1, ContinuousAt B (-(r * u.1 1)) ∧
      Q (-(r * u.1 1)) = g (EuclideanSpace.single 1 (-b u)) ∧
      (0 < r * u.1 1 → 0 < b u) ∧ (r * u.1 1 < 0 → b u < 0) := fun u => by
    obtain ⟨h1, h2, h3, h4⟩ := hB (show dist (-(r * u.1 1)) 0 < ε' by
      simpa [Real.dist_eq] using (hcoord u 1).trans_lt hrε')
    refine ⟨h1, by simpa [b] using h2, fun h => ?_, fun h => ?_⟩
    · simpa [b] using h4 (by linarith)
    · simpa [b] using h3 (by linarith)
  have hc : ∀ i, Continuous fun u : sphere (0 : EuclideanPlane) 1 => r * u.1 i := fun i =>
    continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
  have hac : Continuous a := continuous_iff_continuousAt.2 fun u =>
    ContinuousAt.comp_of_eq (fa u).1 (hc 0).continuousAt rfl
  have hbc : Continuous b := (continuous_iff_continuousAt.2 fun u =>
    ContinuousAt.comp_of_eq (fb u).1 (hc 1).neg.continuousAt rfl).neg
  have hu : ∀ u : sphere (0 : EuclideanPlane) 1,
      (r * u.1 0 = 0 → r * u.1 1 = 0 → False) := fun u h0 h1 => by
    simp only [mul_eq_zero, hr.1.ne', false_or] at h0 h1
    exact ne_of_mem_sphere u.2 one_ne_zero (PiLp.ext fun i => by fin_cases i <;> simpa)
  have ha0 : ∀ u, a u = 0 → r * u.1 0 = 0 := fun u h => by
    rcases lt_trichotomy (r * u.1 0) 0 with h' | h' | h'
    exacts [absurd h ((fa u).2.2.2 h').ne, h', absurd h ((fa u).2.2.1 h').ne']
  have hb0 : ∀ u, b u = 0 → r * u.1 1 = 0 := fun u h => by
    rcases lt_trichotomy (r * u.1 1) 0 with h' | h' | h'
    exacts [absurd h ((fb u).2.2.2 h').ne, h', absurd h ((fb u).2.2.1 h').ne']
  have hsingle : ∀ x : ℝ, EuclideanSpace.single (0 : Fin 2) x = !₂[x, 0] ∧
      EuclideanSpace.single (1 : Fin 2) x = !₂[0, x] := fun x => by
    constructor <;> ext i <;> fin_cases i <;> simp
  have ht : Continuous fun x : I × sphere (0 : EuclideanPlane) 1 => (x.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have ha' := hac.comp (continuous_snd (X := I))
  have hb' := hbc.comp (continuous_snd (X := I))
  -- along the axes, then in the plane of the coordinates
  let H₁ : ℝ → sphere (0 : EuclideanPlane) 1 → EuclideanPlane := fun t u =>
    g !₂[a u, t * b u] - g !₂[0, (t - 1) * b u]
  have n₁ : ∀ (t : I) u, H₁ t u ≠ 0 := fun t u h => by
    obtain ⟨h1, h2⟩ := toLp_vecCons_eq_iff.1 (hg.injective (sub_eq_zero.1 h))
    exact hu u (ha0 u h1) (hb0 u (by linarith))
  let H₂ : ℝ → sphere (0 : EuclideanPlane) 1 → EuclideanPlane := fun t u =>
    g !₂[(1 - t) * a u + t * (r * u.1 0), (1 - t) * b u + t * (r * u.1 1)] - g !₂[0, 0]
  have n₂ : ∀ (t : I) u, H₂ t u ≠ 0 := fun t u h => by
    obtain ⟨h1, h2⟩ := toLp_vecCons_eq_iff.1 (hg.injective (sub_eq_zero.1 h))
    exact hu u (eq_zero_of_sign_convex (fa u).2.2.1 (fa u).2.2.2 h1)
      (eq_zero_of_sign_convex (fb u).2.2.1 (fb u).2.2.2 h2)
  have c₁ : Continuous fun x : I × sphere (0 : EuclideanPlane) 1 => H₁ x.1 x.2 :=
    (hg.continuous.comp (continuous_toLp_vecCons ha' (ht.mul hb'))).sub
      (hg.continuous.comp (continuous_toLp_vecCons continuous_const
        ((ht.sub continuous_const).mul hb')))
  have c₂ : Continuous fun x : I × sphere (0 : EuclideanPlane) 1 => H₂ x.1 x.2 :=
    (hg.continuous.comp (continuous_toLp_vecCons
      (((continuous_const.sub ht).mul ha').add (ht.mul ((hc 0).comp continuous_snd)))
      (((continuous_const.sub ht).mul hb').add (ht.mul ((hc 1).comp continuous_snd))))).sub
      continuous_const
  let K : ℝ → sphere (0 : EuclideanPlane) 1 → EuclideanPlane := fun s u => H₁ s u
  let D : C(sphere (0 : EuclideanPlane) 1, {v : EuclideanPlane // v ≠ 0}) :=
    ⟨fun u => ⟨H₁ (0 : I) u, n₁ 0 u⟩,
      Continuous.subtype_mk (c₁.comp (Continuous.prodMk_right (0 : I))) _⟩
  let D' : C(sphere (0 : EuclideanPlane) 1, {v : EuclideanPlane // v ≠ 0}) :=
    ⟨fun u => ⟨H₁ (1 : I) u, n₁ 1 u⟩,
      Continuous.subtype_mk (c₁.comp (Continuous.prodMk_right (1 : I))) _⟩
  refine ⟨D, fun u => ?_, (homotopic_of_family (G := D') K c₁ n₁ (fun u => rfl) fun u => rfl).trans
    ((homotopic_of_family (G := G) H₂ c₂ n₂ (fun u => ?_) fun u => ?_).trans hGF)⟩
  · simp only [D, H₁, crossingDifference, zero_add, ContinuousMap.coe_mk, Icc.coe_zero, zero_mul,
      zero_sub, neg_one_mul, PiLp.smul_apply, smul_eq_mul, (fa u).2.1, (fb u).2.1,
      (hsingle _).1, (hsingle _).2]
    simp [hP0, hQ0]
  · simp [D', H₁, H₂]
  · have e : (0 : EuclideanPlane) + r • u.1 = !₂[r * u.1 0, r * u.1 1] := by
      ext i
      fin_cases i <;> simp
    have e0 : (!₂[0, 0] : EuclideanPlane) = 0 := by
      ext i
      fin_cases i <;> simp
    rw [hG u, e]
    simp [H₂, e0]

/-- When the one zero of a continuous map is the origin, all circles about it have its class. -/
theorem homotopic_of_forall_ne {D : EuclideanPlane → EuclideanPlane} (hc : Continuous D)
    (hD0 : D 0 = 0)
    (hne : ∀ v, v ≠ 0 → D v ≠ 0) {F : C(sphere (0 : EuclideanPlane) 1,
        {v : EuclideanPlane // v ≠ 0})}
    (hF : HasLocalClass D 0 F) {R : ℝ} (hR : 0 < R)
    {G : C(sphere (0 : EuclideanPlane) 1, {v : EuclideanPlane // v ≠ 0})}
    (hG : ∀ u : sphere (0 : EuclideanPlane) 1, (G u : EuclideanPlane) = D
        (R • u.1)) : G.Homotopic F := by
  obtain ⟨r, ⟨H, hH, hHF⟩, hr⟩ := (hF.and self_mem_nhdsWithin).exists
  have hr : (0 : ℝ) < r := hr
  refine (homotopic_of_family (fun t u => D (((1 - t) * R + t * r) • u.1))
    (hc.comp (by fun_prop)) (fun t u => hne _ ?_) (fun u => ?_) fun u => ?_).trans hHF
  · refine smul_ne_zero (ne_of_gt ?_) (ne_of_mem_sphere u.2 one_ne_zero)
    rcases t.2.2.lt_or_eq with h | h
    · have := t.2.1; nlinarith
    · simp [h, hr]
  · simp [hG]
  · simp [hH, hD0]

/-- Coordinate systems at the crossings of two pairs of lines, moved to each other meeting only in
a bounded set of parameters, have the same sense. -/
theorem isOrientationPreservingAt_iff_of_crossings {g g' : EuclideanPlane → EuclideanPlane}
    (hg : IsOpenEmbedding g)
    (hg' : IsOpenEmbedding g') {P Q : I → ℝ → EuclideanPlane}
    (hP : Continuous fun x : I × ℝ => P x.1 x.2) (hQ : Continuous fun x : I × ℝ => Q x.1 x.2)
    {C : ℝ} (hbound : ∀ u s t, P u s = Q u t → |s| ≤ C ∧ |t| ≤ C)
    (hone : ∀ u : I, u = 0 ∨ u = 1 → ∀ s t, P u s = Q u t → s = 0 ∧ t = 0)
    (hP0 : P 0 0 = g 0) (hQ0 : Q 0 0 = g 0) (hP1 : P 1 0 = g' 0) (hQ1 : Q 1 0 = g' 0)
    (hPp : ∀ᶠ s in 𝓝[>] 0, ∃ a > 0, P 0 s = g (EuclideanSpace.single 0 a))
    (hPn : ∀ᶠ s in 𝓝[<] 0, ∃ a < 0, P 0 s = g (EuclideanSpace.single 0 a))
    (hQp : ∀ᶠ s in 𝓝[>] 0, ∃ a > 0, Q 0 s = g (EuclideanSpace.single 1 a))
    (hQn : ∀ᶠ s in 𝓝[<] 0, ∃ a < 0, Q 0 s = g (EuclideanSpace.single 1 a))
    (hPp' : ∀ᶠ s in 𝓝[>] 0, ∃ a > 0, P 1 s = g' (EuclideanSpace.single 0 a))
    (hPn' : ∀ᶠ s in 𝓝[<] 0, ∃ a < 0, P 1 s = g' (EuclideanSpace.single 0 a))
    (hQp' : ∀ᶠ s in 𝓝[>] 0, ∃ a > 0, Q 1 s = g' (EuclideanSpace.single 1 a))
    (hQn' : ∀ᶠ s in 𝓝[<] 0, ∃ a < 0, Q 1 s = g' (EuclideanSpace.single 1 a)) :
    IsOrientationPreservingAt g 0 ↔ IsOrientationPreservingAt g' 0 := by
  obtain ⟨F, hF⟩ := exists_hasLocalClass hg.continuous.continuousOn hg.injective.injOn
    (univ_mem (f := 𝓝 (0 : EuclideanPlane)))
  obtain ⟨F', hF'⟩ := exists_hasLocalClass hg'.continuous.continuousOn hg'.injective.injOn
    (univ_mem (f := 𝓝 (0 : EuclideanPlane)))
  have hs : ∀ u, Continuous (P u) ∧ Continuous (Q u) := fun u =>
    ⟨hP.comp (Continuous.prodMk_right u), hQ.comp (Continuous.prodMk_right u)⟩
  have hd := hasLocalClass_crossingDifference hg (hs 0).1 (hs 0).2 hP0 hQ0 hPp hPn hQp hQn hF
  have hd' :=
    hasLocalClass_crossingDifference hg' (hs 1).1 (hs 1).2 hP1 hQ1 hPp' hPn' hQp' hQn' hF'
  have hzero : ∀ u : I, u = 0 ∨ u = 1 → ∀ v, v ≠ 0 → crossingDifference (P u) (Q u) v ≠ 0 :=
    fun u hu v hv h => hv <| by
      obtain ⟨h0, h1⟩ := hone u hu _ _ (sub_eq_zero.1 h)
      exact PiLp.ext fun i => by fin_cases i <;> simp [h0, neg_eq_zero.1 h1]
  set R := 2 * |C| + 1 with hRdef
  have hR : 0 < R := by positivity
  have hn : ∀ (t : I) (u : sphere (0 : EuclideanPlane) 1),
      P t (R * u.1 0) - Q t (-(R * u.1 1)) ≠ 0 := fun t u h => by
    obtain ⟨h0, h1⟩ := hbound t _ _ (sub_eq_zero.1 h)
    have hs := EuclideanSpace.norm_sq_eq u.1
    rw [mem_sphere_zero_iff_norm.1 u.2, Fin.sum_univ_two] at hs
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at hs
    rw [abs_neg] at h1
    have := sq_le_sq.2 (h0.trans (le_abs_self C))
    have := sq_le_sq.2 (h1.trans (le_abs_self C))
    have := abs_nonneg C
    nlinarith [sq_abs C]
  have hcont : Continuous fun x : I × sphere (0 : EuclideanPlane) 1 =>
      P x.1 (R * x.2.1 0) - Q x.1 (-(R * x.2.1 1)) :=
    (hP.comp (continuous_fst.prodMk (continuous_const.mul
      ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd))))).sub
      (hQ.comp (continuous_fst.prodMk (continuous_const.mul
        ((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_snd))).neg))
  let K : I → C(sphere (0 : EuclideanPlane) 1, {v : EuclideanPlane // v ≠ 0}) := fun t =>
    ⟨fun u => ⟨_, hn t u⟩, Continuous.subtype_mk (hcont.comp (Continuous.prodMk_right t)) _⟩
  have hK : ∀ t u, (K t u : EuclideanPlane) = crossingDifference (P t) (Q t)
      (R • u.1) := fun t u => by
    simp [K, crossingDifference]
  have hFF' : F.Homotopic F' := by
    have e := homotopic_of_forall_ne (continuous_crossingDifference (hs 0).1 (hs 0).2)
      (by simp [crossingDifference, hP0, hQ0]) (hzero 0 (.inl rfl)) hd hR (hK 0)
    have e' := homotopic_of_forall_ne (continuous_crossingDifference (hs 1).1 (hs 1).2)
      (by simp [crossingDifference, hP1, hQ1]) (hzero 1 (.inr rfl)) hd' hR (hK 1)
    refine e.symm.trans (ContinuousMap.Homotopic.trans ?_ e')
    exact homotopic_of_family (fun t u =>
      P (projIcc 0 1 zero_le_one t) (R * u.1 0) - Q (projIcc 0 1 zero_le_one t) (-(R * u.1 1)))
      (by simpa only [projIcc_val] using hcont) (fun t u => by simpa using hn t u)
      (fun u => by simp [K]) fun u => by simp [K]
  exact ⟨fun h => hF'.of_homotopic (hFF'.symm.trans (hF.homotopic h)),
    fun h => hF.of_homotopic (hFF'.trans (hF'.homotopic h))⟩

end Canon
