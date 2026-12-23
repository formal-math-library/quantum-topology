/-
The means of the curvature of the start lines of a rigid surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ZerosNearDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ZerosOnDisc
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedLine

/-!
# The means of the start lines

For large multiples of the moving field of a rigid surface some solutions of the Seiberg-Witten
equations are known: their zeros tend to the surface. Over the pages of the plug this surface is a
holomorphic disc. For fine fields the means of the curvature of these solutions over the pages are
near those of the disc.

## Main definition

* `SeibergWitten.HeegaardPlug.offDisc`: the points over the strip that are not on a disc.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_abs_pageMeans_sub_lt`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open SeibergWitten.MovingPath (scaledPath)
open SeibergWitten.VortexSurface (reverseField)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}

/-- The points over the strip that are not on the disc `u`. -/
def offDisc (c : OpenPartialHomeomorph S ℂ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) : Set (ℂ × S) :=
  {q | (q.1 ∈ verticalStrip 0 1 ∧ q.2 ≠ c.symm 0) ∧ q.2 ∉ points (stripForm u (q.1.re, q.1.im))}

omit [ChartedSpace ℂ S] in
theorem isOpen_offDisc [T2Space S] : IsOpen (offDisc c u) :=
  (((StripDisc.continuousOn_stripForm u).comp (by fun_prop) fun _ hq =>
    ⟨Ioo_subset_Icc_self hq.1, trivial⟩).prodMk continuousOn_snd).isOpen_inter_preimage
      ((isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)).inter
        (isOpen_ne.preimage continuous_snd))
          GenericCurves.isClosed_setOf_snd_mem_points.isOpen_compl

section Surface

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set M} {d : ℝ} {H : Handle w d} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η δ₁ η₁ ε₀ D : ℝ} {C : ℕ → ℝ}
  {v : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {q : ℂ → SymmetricProductSpace S g}
  {x y : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}

/-- **The start lines have no zeros** over the pages in compact sets off the disc. -/
theorem AlignedField.RigidSurface.AreLines.eventually_notMem_smallSet
    {R : N.RigidSurface K κ ℓ C η q v G₁ G₂ x k m n δ₁ η₁ σ₀} {x₁ x₂ : ℝ → MonopoleFloer.Field M}
    {z : ℝ → ℝ → MonopoleFloer.Field M} (h : R.AreLines y ε₀ x₁ x₂ z) (hA : IsClosed A)
    (hFA : F.handles ⊆ A) (hμ : 0 < μ) (hB : H.radius 0 < B) (hε : 0 < ε) {Q : PathSequence o}
    (hQF : ∀ i, Q.field i = F.toExactField)
    (hQ : ∀ i, Q.path i = scaledPath (Q.strength i) (z (Q.strength i)))
    (hQD : ∀ᶠ i in atTop, ∀ s, LargeField.IsPathOn (Q.field i).isFrame
      (fun x => (Q.field i).vector (Q.direction x) x) (Q.field i).field 0 (Q.strength i) D s Aᶜ
        (Q.path i)) {E : Set (ℂ × S)} (hE : IsCompact E) (hEp : ∀ p ∈ E, p.2 ≠ c.symm 0)
    (hEq : ∀ p ∈ E, p.1.re ∈ Ioo ε (1 - ε) ∧ (F.pageMap p).2 ∉ A ∧
      p.2 ∉ points (narrowDisc ε μ q p.1)) :
    ∀ᶠ i in atTop, ∀ p ∈ E, F.pageMap p ∉ Q.smallSet i := by
  obtain ⟨e, he⟩ := h.exists_hasZeroLimit
  have h1 : ∀ᶠ p : ℕ × ℂ × S in atTop ×ˢ 𝓝ˢ E, F.pageMap p.2 ∉ Q.smallSet p.1 := by
    refine hE.mem_prod_nhdsSet_of_forall fun p hp => ?_
    obtain ⟨h2, h3, h4⟩ := hEq p hp
    have h5 : ContinuousAt F.pageMap p :=
      ((Complex.continuous_im.continuousAt.comp continuousAt_fst).sub
        ((F.continuousAt_height (F.long_period ▸ F.long.period_pos) (hEp p hp)).comp
          continuousAt_snd)).prodMk ((F.page.continuousAt (F.mk_mem_source (hEp p hp)
            ⟨by linarith [h2.2], by linarith [h2.1]⟩)).comp
              (f := fun x : ℂ × S => (x.2, 2 - x.1.re)) (by fun_prop))
    exact (tendsto_fst.prodMk (h5.tendsto.comp tendsto_snd)).eventually
      ((PathSequence.isSteadyAt_of_notMem hQF hQD hA hFA h3).eventually_notMem_smallSet hA hFA
        strictMono_id (r := Q.strength) (W := fun i => R.perturbation (Q.strength i))
        (z := fun i => z (Q.strength i)) (fun i => ⟨rfl, hQ i⟩)
        (fun i t x hx => R.perturbation_eq_of_notMem hA hμ hB _ t hx) R.isClosed_zeros
        (fun σ hσ hσ0 => he σ hσ hσ0 Q.strength Q.tendsto_strength)
        (fun h => h4 (R.mem_points_of_mem_zeros hA hμ hB hε h2 (hEp p hp) h3 h)) h3)
  exact h1.curry.mono fun i hi p hp => hi.self_of_nhdsSet p hp

end Surface

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {ε δ : ℕ → ℝ} {δ₀ : ℝ} [T2Space M] [CompactSpace M] (hD : IsPlugDiagram a b c T)
  (hF : IsThinning F)
  (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hA : IsAligning F w A P ν ε δ δ₀)
include hD hF hshort hA

/-- **Compact sets off a disc** are off the narrow discs of fine fields, which do not move there. -/
theorem holds_forall_notMem_narrowDisc [T2Space S] {K : Set (ℂ × S)} (hK : IsCompact K)
    (hKu : K ⊆ offDisc c u) : HoldsForFineFields F w A P ν ε δ fun {n _ H μ B} _ _ =>
      0 < μ ∧ H.radius 0 < B ∧ ∀ q ∈ K, q.1.re ∈ Ioo (ε n) (1 - ε n) ∧
        ((F n).pageMap q).2 ∉ A n ∧
          q.2 ∉ points (narrowDisc (ε n) μ (fun ζ => stripForm u (ζ.re, ζ.im)) q.1) := by
  have h1 : ∀ᶠ e in 𝓝 (0, 0), ∀ q ∈ K, q.1.re ∈ Ioo e.1 (1 - e.1) ∧
      ((q.1 - (e.1 - e.2 : ℝ)) / (1 - 2 * e.1 + 2 * e.2 : ℝ), q.2) ∈ offDisc c u := by
    refine hK.eventually_forall_of_forall_eventually fun q hq => ?_
    have h2 : Tendsto (fun z : (ℝ × ℝ) × ℂ × S => ((z.2.1 - (z.1.1 - z.1.2 : ℝ)) /
        (1 - 2 * z.1.1 + 2 * z.1.2 : ℝ), z.2.2)) (𝓝 ((0, 0), q)) (𝓝 q) := by
      have h3 : ContinuousAt (fun z : (ℝ × ℝ) × ℂ × S => ((z.2.1 - (z.1.1 - z.1.2 : ℝ)) /
          (1 - 2 * z.1.1 + 2 * z.1.2 : ℝ), z.2.2)) ((0, 0), q) :=
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)).prodMk (by fun_prop)
      simpa [ContinuousAt] using h3
    have h3 : Continuous fun z : (ℝ × ℝ) × ℂ × S => z.2.1.re - z.1.1 := by fun_prop
    have h4 : Continuous fun z : (ℝ × ℝ) × ℂ × S => 1 - z.1.1 - z.2.1.re := by fun_prop
    filter_upwards [h2.eventually (isOpen_offDisc.mem_nhds (hKu hq)),
      h3.continuousAt.eventually_const_lt (u := 0) (by simpa using (hKu hq).1.1.1),
      h4.continuousAt.eventually_const_lt (u := 0) (by simpa using (hKu hq).1.1.2)] with z h5 h6 h7
    exact ⟨⟨by linarith, by linarith⟩, h5⟩
  obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine (hA.holds_sizes hF hD hshort he).mono ?_
  rintro n d H μ B η N - ⟨hd, hB, hμ, hε, -, hpage, -, -⟩
  have h3 := h2 (y := (ε n, μ)) (by simp [Prod.dist_eq, abs_of_pos hμ.1,
    abs_of_pos (hμ.1.trans hμ.2), hε, hμ.2.trans hε])
  refine ⟨hμ.1, by linarith [H.strictMono_radius.monotone (by linarith : (0 : ℝ) ≤ d + 1)],
    fun q hq => ⟨(h3 q hq).1, (hpage (q.2, 2 - q.1.re) ?_ ?_).1, (h3 q hq).2.2⟩⟩
  · exact PlugField.mem_page_source_of_mem_Ioo (hKu hq).1.2
      ⟨by linarith [(hKu hq).1.1.2], by linarith [(hKu hq).1.1.1]⟩
  · exact ⟨by linarith [(h3 q hq).1.2], by linarith [(h3 q hq).1.1]⟩

variable [MeasurableSpace M] [BorelSpace M] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]

/-- **The means of the lines near a rigid surface** over the pages are near those of the disc. -/
theorem exists_holds_abs_pageMeans_sub_lt {m : M → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ x, m x ⬝ᵥ m x = 1)
    {x y : SymmetricProductSpace S g}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y u)
    (hu' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u) {i : ℕ}
    (hi : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
      (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) i)
    {C₀ : (S × ℝ → ℝ) → ℝ} (hC : HasVacuumMeans F m C₀) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ {κ ℓ : ℝ}, 0 < κ → 0 < ℓ → ∀ (C : ℕ → ℝ)
      (j : Weight × PageFunction c) {e : ℝ}, 0 < e → ∀ D : ℝ,
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      ∀ (K : ℝ) (v : (y : M) → TangentSpace (𝓡 3) y) (G₁ G₂ : ExactField o) (k l : ℕ) (δ₁ η₁ : ℝ)
        (σ₀ : Option ℂ) (R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm u (ζ.re, ζ.im)) v G₁ G₂
          x k (k + i) l δ₁ η₁ σ₀), direction N.isFrame v = m → (k + i : ℕ) < T →
        ∀ x₁ x₂ z, R.AreLines y ε₀ x₁ x₂ z →
        (∀ᶠ r in atTop, ∀ t₀ t₁, t₀ ≤ t₁ →
          ∫ t in t₀..t₁, fieldNorm N.frame 0 (timeDeriv 1 (z r) t) ^ 2 ≤ D * r) →
        ∀ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
          (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
          (∀ k x, f k x = -N.frame k x) → ∀ᶠ r in atTop,
            |(F n).pageMeans hf (fun x => ∑ k, m x k • f k x) (reverseField (z r)) j -
              discMeans (fun h => C₀ h.1) u 0 j| < e := by
  obtain ⟨ε₁, hε₁, h2⟩ := exists_forall_exists_tendsto_of_notMem hD hF hC
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hfine κ ℓ hκ hℓ C j e he D => ?_⟩
  have := ChartedSpace.locallyCompactSpace ℂ S
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  obtain ⟨K', hK'c, hK'u, hK'⟩ := (isOpen_offDisc (c := c) (u := u)).exists_compact_exhaustion
  refine (exists_const ℕ).1 (exists_holds_of_sequence (fun l => (holds_isNearLabel hD hF hshort hA
    hm hm1 (mem_inter_of_isWhitneyDisk hu).1 (mem_inter_of_isWhitneyDisk hu).2 hu hfine hκ hℓ C).and
      (holds_forall_notMem_narrowDisc hD hF hshort hA (hK'c l) (hK'u l))) fun φ hφ N hN => ?_)
  by_contra! h3
  choose K v G₁ G₂ k l δ₁ η₁ σ₀ R hv hk x₁ x₂ z hz hzD f hf hfN hbad using h3
  -- one label for all fields
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∃ᶠ j in atTop, k j = k₀ := by
    by_contra! h4
    have h5 : ∀ᶠ j in atTop, ∀ l : Fin ⌈T⌉₊, k j ≠ l := eventually_all.2 fun l => h4 l
    obtain ⟨j, hj⟩ := h5.exists
    exact hj ⟨k j, Nat.lt_ceil.2 ((Nat.cast_le.2 (Nat.le_add_right _ _)).trans_lt (hk j))⟩ rfl
  obtain ⟨χ, hχ, h4⟩ := extraction_forall_of_frequently fun l =>
    hk₀.and_eventually ((Finset.range (l + 1)).eventually_all.2 fun l _ => hN l)
  -- the lines of one field
  have h5 (m : ℕ) := exists_seq_forall_of_frequently
    ((hbad (χ m)).and_eventually (hz (χ m)).eventually_isMovingLine)
  choose r hr hrb using h5
  have h6 (m : ℕ) := exists_pathSequence (fun _ => (F (φ (χ m))).toExactField) hm hm1 (hr m)
    (z := fun i => scaledPath (r m i) (z (χ m) (r m i))) fun i =>
      have h7 := (hrb m i).2.2.smooth
      ⟨h7.1, (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (√(r m i))⁻¹)).smul h7.2⟩
  choose Q hQF hQd hQr hQz using h6
  obtain rfl : (fun m => (Q m).strength) = r := funext hQr
  have hQP (m : ℕ) : ∀ᶠ i in atTop, ∀ s, LargeField.IsPathOn ((Q m).field i).isFrame
      (fun x => ((Q m).field i).vector ((Q m).direction x) x) ((Q m).field i).field 0
        ((Q m).strength i) D s (A (φ (χ m)))ᶜ ((Q m).path i) := by
    obtain ⟨-, hμ, hB, -⟩ := (h4 m).2 0 (by simp)
    filter_upwards [(Q m).tendsto_strength.eventually ((hz (χ m)).eventually_isPathOn
      (hv (χ m) ▸ hm) (fun x => hv (χ m) ▸ hm1 x) (hA.isClosed _)
        ((hA.handles_subset _).trans interior_subset) hμ hB (hzD (χ m)))] with i hi s
    simpa only [hQF, hQd, hQz, hv] using hi s
  have hB (m : ℕ) : ∃ᶠ j in atTop, (∀ᶠ t in atBot, IsNearLabel (Q m) (F 0) ε₀ x k₀ j t) ∧
      (∀ᶠ t in atTop, IsNearLabel (Q m) (F 0) ε₀ y (k₀ + i) j t) ∧
        ∀ l ≤ m, ∀ p ∈ K' l, (F 0).pageMap p ∉ (Q m).smallSet j := by
    obtain ⟨R₀, hR₀⟩ := ((h4 m).2 0 (by simp)).1 _ _ _ _ _ _ _ _ _ _ (R (χ m)) (hv _) _ _ _
      (hz _) (Q m) (hQF m) (hQd m) (congrFun (hQz m))
    have h7 : ∀ᶠ i in atTop, ∀ l ∈ Finset.range (m + 1), ∀ p ∈ K' l,
        (F 0).pageMap p ∉ (Q m).smallSet i := by
      refine (Finset.eventually_all _).2 fun l hl => ?_
      obtain ⟨-, hμ, hB, h8⟩ := (h4 m).2 l hl
      simpa only [hF.pageMap_eq] using (hz (χ m)).eventually_notMem_smallSet (hA.isClosed _)
        ((hA.handles_subset _).trans interior_subset) hμ hB (hA.pos_left _) (hQF m)
          (congrFun (hQz m)) (hQP m) (hK'c l) (fun p hp => (hK'u l hp).1.2)
            h8
    refine (hR₀.and h7).frequently.mono fun j ⟨h8, h9⟩ =>
      ⟨?_, ?_, fun l hl => h9 l (Finset.mem_range_succ_iff.2 hl)⟩
    · filter_upwards [eventually_lt_atBot (-R₀)] with t ht
      simpa only [(h4 m).1, hF.isNearLabel_iff] using (h8 t).1 ht
    · filter_upwards [eventually_gt_atTop R₀] with t ht
      simpa only [(h4 m).1, hF.isNearLabel_iff] using (h8 t).2 ht
  -- members of these sequences
  obtain ⟨s, P, rfl, hs, hP⟩ := exists_isStripSequence hD hF hA.toIsShrinking hm hm1 hfine D
    (hφ.comp hχ) hQF hQd hQP hB 0
  obtain ⟨ψ, hψ, h7⟩ := h2 (hφ.comp hχ) hP hε₀ rfl (x := (x, k₀)) (y := (y, k₀ + i)) hu hu'
    (by simpa using hi) ((h4 0).1 ▸ hk (χ 0))
    (fun m => (hs m).1.1.mono fun t ht => ht.congr (hs m).2.2.2.1.1 (hs m).2.2.2.1.2)
    (fun m => (hs m).1.2.1.mono fun t ht => ht.congr (hs m).2.2.2.1.1 (hs m).2.2.2.1.2)
    fun ζ hζ p hp hpu => by
      obtain ⟨E, hE, hpE, hEu⟩ := exists_compact_subset isOpen_offDisc
        (show (ζ, p) ∈ offDisc c u from ⟨⟨hζ, hp⟩, hpu⟩)
      obtain ⟨l, hl⟩ := (hK' E hE hEu).exists
      have h7 := (hP.isBoxAt_pageMap (q := (ζ, p)) ((F _).mk_mem_source hp
        ⟨by linarith [hζ.2], by linarith [hζ.1]⟩)).map_nhds
      rw [hF.pageMap_eq] at h7
      refine eventually_prod_iff.2 ⟨_, eventually_ge_atTop l, _,
        h7 ▸ image_mem_map (mem_interior_iff_mem_nhds.1 hpE), ?_⟩
      rintro m hm _ ⟨q, hq, rfl⟩
      exact (hs m).2.2.2.1.1 ▸ (hs m).1.2.2 l hm q (hl hq)
  obtain ⟨n, h8, h9⟩ := ((tendsto_nhds.1 (h7 (⟨fun t => j.1.1 (-t), j.1.2.1.comp contDiff_neg,
    j.1.2.2.comp_homeomorph (Homeomorph.neg ℝ)⟩, j.2)) e he).and
      ((hφ.comp (hχ.comp hψ)).tendsto_atTop.eventually (hA.toIsShrinking.eventually_pageMeans_eq hF
        hm1 j.2.2.2.1 j.2.2.2.2))).exists
  refine (hrb (ψ n) (s (ψ n))).1.not_gt (lt_of_eq_of_lt ?_ h8)
  rw [← Real.dist_eq]
  refine congrArg₂ dist ?_ ?_
  · refine (h9 (f _) (hf _) (fun l x hx => (hfN _ l x).trans
      (congrArg Neg.neg ((N _).field.frame_eq x hx l))) j subset_rfl _).trans
        ((integral_neg_eq_self _ volume).symm.trans (integral_congr_ae (.of_forall fun t => ?_)))
    have h10 : (P.path (ψ n) t).1 = (z (χ (ψ n)) ((Q (ψ n)).strength (s (ψ n))) t).1 := by
      rw [(hs _).2.2.1, hQz]
    simp only [PlugField.curvature, h10, hP.field_eq, reverseField, oppositeField, neg_neg]
    rfl
  · refine (integral_neg_eq_self _ volume).symm.trans (integral_congr_ae (.of_forall fun t => ?_))
    simp

end SeibergWitten.HeegaardPlug
