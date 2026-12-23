/-
The zeros of an aligned field lie in a connected set in which nothing moves.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckHeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsidePages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayBarrier

/-!
# The set in which nothing moves

The axes of the handles of an aligned field run from the zeros to the lines behind the pages. Up to
a given distance they lie in a connected open set whose closure meets neither the pages nor the
lines behind the pages on which the fields that follow a disc move.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_barrier`: the lines on which the fields move lie
  in a compact set.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_isOutside`: the connected set exists.
-/

open Complex HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A connected part of an open set lies in a connected open part `U` that contains all connected
parts that meet it. -/
theorem exists_component {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {O V : Set X} (hO : IsOpen O) (hV : IsPreconnected V) (hVO : V ⊆ O) :
    ∃ U ⊆ O, IsOpen U ∧ IsPreconnected U ∧
      ∀ Y : Set X, IsPreconnected Y → Y ⊆ O → ∀ x ∈ Y, x ∈ V → Y ⊆ U := by
  obtain rfl | ⟨x₀, hx₀⟩ := V.eq_empty_or_nonempty
  · exact ⟨∅, empty_subset _, isOpen_empty, isPreconnected_empty, fun Y _ _ x _ hx => hx.elim⟩
  · refine ⟨connectedComponentIn O x₀, connectedComponentIn_subset _ _, hO.connectedComponentIn,
      isPreconnected_connectedComponentIn, fun Y hY hYO x hxY hxV => ?_⟩
    rw [connectedComponentIn_eq (hV.subset_connectedComponentIn hx₀ hVO hxV)]
    exact hY.subset_connectedComponentIn hxY hYO

/-- The points with a time between `s` and `t` form a neighbourhood of each point between them. -/
theorem PlugField.slab_mem_nhds {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
    [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
    (F : PlugField o ι a b c thin T L) (hT : 0 < T) {x : M} {z : ℂ}
    (hz : F.winding x = exp (2 * π / T * z)) {s t : ℝ} (ht : z.im ∈ Ioo s t) :
    F.slab s t ∈ 𝓝 x := by
  have h1 : HasStrictDerivAt (fun z : ℂ => exp (2 * π / T * z)) (exp (2 * π / T * z) *
      (2 * π / T * 1)) z := ((hasStrictDerivAt_id z).const_mul _).cexp
  have h2 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  have h3 : (fun z : ℂ => exp (2 * π / T * z)) '' {z | z.im ∈ Ioo s t} ∈ 𝓝 (F.winding x) := by
    rw [hz, ← h1.map_nhds_eq (by simp [h2, Real.pi_ne_zero])]
    exact Filter.image_mem_map ((isOpen_Ioo.preimage continuous_im).mem_nhds ht)
  filter_upwards [F.contMDiff_winding.continuous.continuousAt.eventually h3] with y ⟨z', hz', hy⟩
  exact F.mem_slab (h := z'.re) (t' := z'.im) (Ioo_subset_Icc_self hz') (by rw [re_add_im, ← hy])

namespace AlignedField

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B)

/-- The points of the axis. -/
private theorem norm_axis {s : ℝ} (hs : 0 ≤ s) : ‖spacePoint (s, 0)‖ = s := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hs, norm_spacePoint_sq, norm_real, Real.norm_of_nonneg hs]
  simp

omit [T2Space M] [CompactSpace M] in
/-- **The barrier.** The lines behind the pages and the outer parts of the axes lie in a compact set
`C`. It does not meet the boxes `K j` about the inner parts of the axes. -/
theorem exists_barrier (hw : 0 < w) (hd : 0 ≤ d) (hδ : 0 < δ) (hμ : 0 < μ)
    (hB : H.radius (d + 1) + 1 ≤ B) {η : ℝ}
    (hη : ∀ j, ∀ p : ℂ × ℝ, p.2 ∈ Ioo 0 (N.delay j) → |p.1.im| ≤ η * N.height j p.2 →
      p ∈ lineDomain δ μ (-δ) (N.delay j)) {r r' : ℝ} (hr0 : 0 < r) (hr : r < r')
    (hr' : r' + 1 ≤ H.tubeLength) : ∃ (C : Set M) (K : Fin g ⊕ Fin g → Set M), IsCompact C ∧
      IsCompact (⋃ j, K j) ∧ C ⊆ (⋃ j, K j)ᶜ ∧ C ⊆ A ∧
      (∀ x ∈ C, ∃ (j : Fin g ⊕ Fin g) (z : ℂ) (t : ℝ), |z.im| < δ ∧ (P j z, t) ∈ F.page.source ∧
        F.page (P j z, t) = x) ∧
      (∀ j, ∀ s ∈ Icc r' (H.radius 1), N.handle j (spacePoint (s, 0)) ∈ C) ∧
      (∀ j, ∀ p : ℂ × ℝ, p.2 ∈ Icc (μ / 32) (N.delay j - μ) → |p.1.im| ≤ η * N.height j p.2 →
        N.line j p ∈ C) ∧
      ∀ j, IsPreconnected (K j) ∧ K j ⊆ (N.handle j).target ∧ ∀ x, x ∈ K j ↔ ∃ p : ℂ × ℝ,
        p.1.re ∈ Icc (-3 / 4) r ∧ |p.1.im| ≤ 1 / 3 ∧ |p.2| ≤ 1 / 3 ∧
          N.handle j (spacePoint p) = x := by
  have hR := strictMono_of_deriv_pos H.deriv_radius_pos
  have hR0 : r' + 1 ≤ H.radius 0 := hr'.trans (H.tubeLength_le_core.trans (H.le_radius 0 le_rfl))
  have hRB : H.radius 1 < B := by
    linarith [hR.monotone (show 1 ≤ d + 1 by linarith)]
  have hsrc {s : ℝ} (hs : s ∈ Ico 0 B) (j : Fin g ⊕ Fin g) :
      spacePoint (s, 0) ∈ (N.handle j).source := by
    rw [(N.isScaled j).source_eq, mem_ball_zero_iff, norm_axis hs.1]
    exact hs.2
  -- the lines on which the fields move, and the ends of the axes
  let W (j : Fin g ⊕ Fin g) : Set (ℂ × ℝ) := {p | p.1.re ∈ Icc 0 w ∧
    |p.1.im| ≤ η * N.height j p.2 ∧ p.2 ∈ Icc (μ / 32) (N.delay j - μ)}
  have hW {j : Fin g ⊕ Fin g} {p : ℂ × ℝ} (hp : p ∈ W j) : p ∈ lineDomain δ μ (-δ) (N.delay j) :=
    hη j p ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩ hp.2.1
  let C : Set M := ⋃ j, (N.line j '' W j ∪
    (fun s : ℝ => N.handle j (spacePoint (s, 0))) '' Icc r' (H.radius 1))
  have hC : IsCompact C := by
    refine isCompact_iUnion fun j => IsCompact.union (IsCompact.image_of_continuousOn ?_ fun p hp =>
      ((N.isLineStrip j).contMDiffAt p (hW hp)).continuousAt.continuousWithinAt)
      (isCompact_Icc.image_of_continuousOn fun s hs => ?_)
    · have h1 : Continuous (N.height j) := (contDiff_neckHeight H.contDiff_stretch).continuous
      refine ((isCompact_Icc.reProdIm (isCompact_Icc (a := -δ) (b := δ))).prod
        isCompact_Icc).of_isClosed_subset ((isClosed_Icc.preimage (f := fun p : ℂ × ℝ => p.1.re)
          (by fun_prop)).inter ((isClosed_le (f := fun p : ℂ × ℝ => |p.1.im|)
            (g := fun p => η * N.height j p.2) (by fun_prop) (by fun_prop)).inter
              (isClosed_Icc.preimage continuous_snd))) fun p hp => ⟨⟨hp.1, abs_le.1 ?_⟩, hp.2.2⟩
      exact (hW hp).2.le.trans (mul_exp_max_le hδ.le hμ _)
    · exact (((N.handle j).continuousAt (hsrc ⟨hr0.le.trans (hr.le.trans hs.1),
        hs.2.trans_lt hRB⟩ j)).comp (f := fun s : ℝ => spacePoint (s, 0))
          (by unfold spacePoint; fun_prop)).continuousWithinAt
  -- the boxes about the axes
  let Q : Set (ℝ × ℝ × ℝ) := Icc (-3 / 4) r ×ˢ Icc (-1 / 3) (1 / 3) ×ˢ Icc (-1 / 3) (1 / 3)
  let f (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := spacePoint (⟨q.1, q.2.1⟩, q.2.2)
  let K (j : Fin g ⊕ Fin g) : Set M := (fun q => N.handle j (f q)) '' Q
  have hQ {q : ℝ × ℝ × ℝ} (hq : q ∈ Q) : ‖f q‖ < H.radius 0 := by
    refine lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_) hR0
    rw [norm_spacePoint_sq, ← normSq_eq_norm_sq, normSq_apply]
    obtain ⟨h1, h2, h3⟩ := hq
    nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hQs {q : ℝ × ℝ × ℝ} (hq : q ∈ Q) (j : Fin g ⊕ Fin g) : f q ∈ (N.handle j).source := by
    rw [(N.isScaled j).source_eq, mem_ball_zero_iff]
    exact (hQ hq).trans ((hR one_pos).trans hRB)
  have hQc (j : Fin g ⊕ Fin g) : ContinuousOn (fun q => N.handle j (f q)) Q := fun q hq =>
    (((N.handle j).continuousAt (hQs hq j)).comp (f := f)
      (by unfold f spacePoint; fun_prop)).continuousWithinAt
  have hK : IsCompact (⋃ j, K j) := isCompact_iUnion fun j =>
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn (hQc j)
  have hKc (j : Fin g ⊕ Fin g) : IsPreconnected (K j) :=
    (isPreconnected_Icc.prod (isPreconnected_Icc.prod isPreconnected_Icc)).image _ (hQc j)
  have hCK : C ⊆ (⋃ j, K j)ᶜ := by
    refine fun x hx hxK => ?_
    obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hxK
    obtain ⟨i, h⟩ := mem_iUnion.1 hx
    obtain rfl | hij := eq_or_ne i j
    · obtain ⟨p, hp, hpq⟩ | ⟨s, hs, hsq⟩ := h
      · exact N.line_notMem i p (hW hp)
          (hpq ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hQ hq).le))
      · have h3 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) ((N.handle i).injOn
          (hsrc ⟨by linarith [hs.1], hs.2.trans_lt hRB⟩ i) (hQs hq i) hsq)
        have h4 : s = q.1 := h3
        linarith [hs.1, hq.1.2]
    · refine disjoint_left.1 (N.disjoint hij) ?_ (Or.inl ((N.handle j).map_source (hQs hq j)))
      obtain ⟨p, hp, hpq⟩ | ⟨s, hs, hsq⟩ := h
      · exact Or.inr (mem_of_eq_of_mem hpq.symm (mem_image_of_mem _ (hW hp)))
      · exact Or.inl (mem_of_eq_of_mem hsq.symm ((N.handle i).map_source
          (hsrc ⟨by linarith [hs.1], hs.2.trans_lt hRB⟩ i)))
  refine ⟨C, K, hC, hK, hCK, iUnion_subset fun j => union_subset ?_ ?_, fun x hx => ?_,
    fun j s hs => mem_iUnion_of_mem j (Or.inr (mem_image_of_mem _ hs)), fun j p ht hp => ?_,
    fun j => ⟨hKc j, ?_, fun x => ⟨?_, ?_⟩⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact N.line_mem j p (hW hp) (by linarith [hp.2.2.1])
  · rintro _ ⟨s, hs, rfl⟩
    exact N.handle_subset j ((N.handle j).map_source (hsrc ⟨by linarith [hs.1],
      hs.2.trans_lt hRB⟩ j))
  · obtain ⟨j, ⟨p, hp, rfl⟩ | ⟨s, hs, rfl⟩⟩ := mem_iUnion.1 hx
    · obtain ⟨t, ht, htp⟩ := N.exists_page_eq_line j p (hW hp)
      exact ⟨j, p.1, t, (hW hp).2.trans_le (mul_exp_max_le hδ.le hμ _), ht, htp⟩
    · obtain ⟨t, ht, hts⟩ := N.exists_page_eq_axis j s ⟨hr0.trans (hr.trans_le hs.1),
        hs.2.trans_lt hRB⟩
      exact ⟨j, 0, t, by simpa using hδ, ht, hts⟩
  · have h1 (k : ℤ) : N.line j p = N.line j (p.1 + k * w, p.2) :=
      ((N.isLineStrip j).eq_iff _ _ (hη j p ⟨by linarith [ht.1], by linarith [ht.2]⟩ hp)
        (hη j _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by simpa using hp))).2 ⟨k, rfl⟩
    refine mem_iUnion_of_mem j (Or.inl ?_)
    rw [h1 (-⌊p.1.re / w⌋)]
    refine mem_image_of_mem _ ⟨?_, by simpa using hp, ht⟩
    have h2 := (le_div_iff₀ hw).1 (Int.floor_le (p.1.re / w))
    have h3 := (div_lt_iff₀ hw).1 (Int.lt_floor_add_one (p.1.re / w))
    have h4 : (p.1 + (-⌊p.1.re / w⌋ : ℤ) * w).re = p.1.re - ⌊p.1.re / w⌋ * w := by
      simp [sub_eq_add_neg]
    rw [h4]
    exact ⟨by linarith, by linarith⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (N.handle j).map_source (hQs hq j)
  · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    rw [neg_div] at h2 h3
    exact ⟨(⟨q.1, q.2.1⟩, q.2.2), h1, abs_le.2 h2, abs_le.2 h3, rfl⟩
  · rintro ⟨p, h1, h2, h3, rfl⟩
    have h4 := abs_le.1 h2
    have h5 := abs_le.1 h3
    rw [← neg_div] at h4 h5
    exact mem_image_of_mem (fun q => N.handle j (f q)) (show (p.1.re, p.1.im, p.2) ∈ Q from
      ⟨h1, h4, h5⟩)

/-- **A connected set in which nothing moves** contains the zeros. It can avoid any compact set `X`
of points of the pages that are not in the boxes about the inner parts of the axes. -/
theorem exists_isOutside [RiemannSurface S] [CompactSpace S] [Nonempty S]
    (hD : IsPlugDiagram a b c T) (hw : 0 < w) (hd : 0 ≤ d) (hδ : 0 < δ) (hμ : 0 < μ)
    (hB : H.radius (d + 1) + 1 ≤ B) (hε : ε ∈ Ioo 0 (1 / 2)) (hμε : μ ≤ ε)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖ ∧
      ∀ z : ℂ, F.winding x = exp (2 * π / T * z) → z.im ∉ Icc (1 + ε / 2) (2 - ε / 2)) {η : ℝ}
    (hη : ∀ j, ∀ p : ℂ × ℝ, p.2 ∈ Ioo 0 (N.delay j) → |p.1.im| ≤ η * N.height j p.2 →
      p ∈ lineDomain δ μ (-δ) (N.delay j)) {r r' : ℝ} (hr0 : 0 < r) (hr : r < r')
    (hr' : r' + 1 ≤ H.tubeLength) {X : Set M} (hX : IsCompact X) (hXF : X ⊆ F.page.target)
    (hXN : ∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-3 / 4) r → |p.1.im| ≤ 1 / 3 → |p.2| ≤ 1 / 3 →
      N.handle j (spacePoint p) ∉ X) :
    ∃ κ > 0, ∃ V, IsPreconnected V ∧ N.IsOutside κ η r r' V ∧ Disjoint V X := by
  have hT0 : 0 < T := by linarith [hD.lt]
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨C, K, hC, hK, hCK, -, hCF, hCa, hCl, hKj⟩ := N.exists_barrier hw hd hδ hμ hB hη hr0 hr hr'
  have hCF : C ⊆ F.page.target := fun x hx => by
    obtain ⟨j, z, t, -, ht, rfl⟩ := hCF x hx
    exact F.page.map_source ht
  have hXK : X ⊆ (⋃ j, K j)ᶜ := fun x hx h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain ⟨p, h1, h2, h3, rfl⟩ := ((hKj j).2.2 x).1 hj
    exact hXN j p h1 h2 h3 hx
  obtain ⟨C', hC', hCC', hC'F⟩ := exists_compact_between (hC.union hX) (F.page.open_target.inter
    hK.isClosed.isOpen_compl) (subset_inter (union_subset hCF hXF) (union_subset hCK hXK))
  obtain ⟨κ₁, hκ₁, V₁, hV₁, hV₁c, hV₁C, hV₁0, hV₁W⟩ := F.exists_isPreconnected_disjoint hD.lt
    hD.closedBall_subset hD.disjoint_lower hD.disjoint_upper
    (FloerAnalysis.dense_compl_iUnion_range hD.isCurveFamily_lower)
    (FloerAnalysis.dense_compl_iUnion_range hD.isCurveFamily_upper)
    (half_pos hε.1) hC' (hC'F.trans inter_subset_left)
  obtain ⟨κ, hκ, hκ1, hκ2⟩ : ∃ κ > 0, 2 * κ ≤ κ₁ ∧ 2 * κ ≤ 1 / 2 :=
    ⟨min κ₁ (1 / 2) / 2, by positivity, by linarith [min_le_left κ₁ (1 / 2)],
      by linarith [min_le_right κ₁ (1 / 2)]⟩
  have hO {x : M} (h1 : 2 * κ < ‖F.winding x‖) (h2 : ∀ z : ℂ, F.winding x = exp (2 * π / T * z) →
      z.im ∉ Icc (1 + ε / 2) (2 - ε / 2)) : x ∉ F.slab (1 + ε / 2) (2 - ε / 2) := fun h => by
    obtain ⟨h', t', ht', hx'⟩ := F.exists_winding_eq hT0 h (norm_pos_iff.1 (by linarith))
    exact h2 _ hx' (by simpa using ht')
  obtain ⟨V, hVO, hV, hVc, hVY⟩ := exists_component
    (((isOpen_lt continuous_const F.contMDiff_winding.continuous.norm).inter
      (F.isCompact_slab (1 + ε / 2) (2 - ε / 2)).isClosed.isOpen_compl).inter
        hC'.isClosed.isOpen_compl) hV₁c fun x hx =>
          have h1 : 2 * κ < ‖F.winding x‖ := hκ1.trans_lt (hV₁W x hx).1
          ⟨⟨h1, hO h1 (hV₁W x hx).2⟩, disjoint_left.1 hV₁C hx⟩
  have hVC {x : M} (hx : x ∈ closure V) : x ∉ C := fun h => by
    obtain ⟨y, hy, hyV⟩ := mem_closure_iff.1 hx _ isOpen_interior (hCC' (.inl h))
    exact (hVO hyV).2 (interior_subset hy)
  have hVκ {x : M} (hx : x ∈ closure V) : κ < ‖F.winding x‖ := by
    have h1 : closure V ⊆ {x | 2 * κ ≤ ‖F.winding x‖} := closure_minimal
      (fun x hx => show 2 * κ ≤ ‖F.winding x‖ from (hVO hx).1.1.le) (isClosed_le continuous_const
        F.contMDiff_winding.continuous.norm)
    exact lt_of_lt_of_le (show κ < 2 * κ by linarith) (h1 hx)
  refine ⟨κ, hκ, V, hVc, ⟨hV, fun j p hp => ?_, fun j s hs h => ?_, fun j p ht hp h => ?_,
    fun x hx => hVκ hx, fun x hx z hz hzI => absurd hzI fun hzI => ?_⟩,
    disjoint_left.2 fun x hx h => (hVO hx).2 (interior_subset (hCC' (.inr h)))⟩
  · have h0 : N.handle j (spacePoint 0) ∈ V₁ := by
      rw [show spacePoint 0 = 0 from norm_eq_zero.1 (norm_axis le_rfl), N.handle_zero]
      obtain i | i := j
      exacts [(hV₁0 i).1, (hV₁0 i).2]
    obtain ⟨hKc, hKs, hKm⟩ := hKj j
    refine hVY (K j) hKc (fun x hx => ?_) _ ((hKm _).2 ⟨0, ⟨by norm_num, hr0.le⟩, by norm_num,
      by norm_num, rfl⟩) h0 ((hKm _).2 ⟨p, ⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hp.2.2.le, rfl⟩)
    obtain ⟨h2, h3⟩ := hH j x (hKs hx)
    exact ⟨⟨hκ2.trans_lt h2, hO (hκ2.trans_lt h2) h3⟩, fun h => (hC'F h).2
      (mem_iUnion_of_mem j hx)⟩
  · exact hVC h (hCa j s hs)
  · exact hVC h (hCl j p ht hp)
  · obtain ⟨y, hyV, hy⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
      (F.slab_mem_nhds hT0 hz ⟨show 1 + ε / 2 < z.im by linarith [hzI.1],
        show z.im < 2 - ε / 2 by linarith [hzI.2]⟩)).exists
    exact (hVO hyV).1.2 hy

end AlignedField

end SeibergWitten.HeegaardPlug
