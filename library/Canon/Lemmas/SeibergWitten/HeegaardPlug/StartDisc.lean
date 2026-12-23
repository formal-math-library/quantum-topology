/-
The solutions near the surface of a holomorphic disc follow the disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscStart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedFamilies
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LatePages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticArcs
import Canon.Lemmas.SeibergWitten.VortexEnd.EnergyOfLines

/-!
# The start lines follow their disc

Some solutions for large multiples of the moving field of a rigid surface are known: their zeros
tend to the surface. If this is the surface of a holomorphic disc, the solutions follow the disc in
the pages of the plug.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines.isDiscStart`
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace Topology
open SeibergWitten.LargeField (alphaPart)
open SeibergWitten.MovingPath (scaledPath)
open SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A narrow disc as a squeezed one. -/
theorem narrowDisc_eq_squeezedDisc {S : Type*} [TopologicalSpace S] {g : ℕ} (ε μ : ℝ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) :
    narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) = squeezedDisc (ε - μ) u := by
  funext ζ
  have h1 : 1 - 2 * (ε - μ) + 2 * 0 = 1 - 2 * ε + 2 * μ := by ring
  rw [squeezedDisc, narrowDisc, narrowDisc, sub_zero, h1]

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ ε₀ : ℝ} {C : ℕ → ℝ} {v : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {x y : SymmetricProductSpace S g} {k m n : ℕ}
  {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}

theorem AlignedField.RigidSurface.AreLines.eventually_isSmoothFamily {σ₀ : Option ℂ}
    {q : ℂ → SymmetricProductSpace S g}
    {R : N.RigidSurface K κ ℓ C η q v G₁ G₂ x k m n δ₁ η₁ σ₀} (h : R.AreLines y ε₀ x₁ x₂ z) :
    ∀ᶠ r in atTop, IsSmoothFamily (scaledPath r (z r)) := by
  filter_upwards [h.eventually_isMovingLine] with r hr
  exact ⟨hr.2.smooth.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hr.2.smooth.2⟩

variable [RiemannSurface S] {σ₀ : Option ℂ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm u (ζ.re, ζ.im)) v G₁ G₂ x k m n δ₁ η₁ σ₀}
  (h : R.AreLines y ε₀ x₁ x₂ z)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame v))
  (hv0 : ∀ y, direction N.isFrame v y ⬝ᵥ direction N.isFrame v y = 1)
  (hD : IsPlugDiagram a b c T) (hA : IsClosed A) (hFA : F.handles ⊆ A) (hAF : Disjoint A F.middle)
  (hAi : Disjoint A (F.inner ε)) (hAt : ∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
    F.winding y = Complex.exp (2 * Real.pi / T * (t * Complex.I)))
  (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
    F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hκ : 0 < κ) (hℓ : 0 < ℓ)
  (hμ : μ ∈ Ioo 0 ε) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 8)) (hB : H.radius (d + 1) + 1 ≤ B)
  (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
  (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
  (hFt : F.IsThin) (hε₀ : F.IsFine ε₀)
  (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y u)
include h hv hv0 hD hA hFA hAF hAi hAt hF hκ hℓ hμ hd hε hB hH hs hFt hε₀ hu

omit [RiemannSurface S] hD hAF hAt hF hκ hℓ hε hH hs hFt hε₀ hu in
/-- The start lines solve the equations of the plug in its inner part. -/
theorem AlignedField.RigidSurface.AreLines.exists_isPathOn {Q : PathSequence o}
    (hQF : ∀ i, Q.field i = F.toExactField) (hQv : Q.direction = direction N.isFrame v)
    (hQ : ∀ i, Q.path i = scaledPath (Q.strength i) (z (Q.strength i))) :
    ∃ D, ∀ᶠ i in atTop, ∀ S, LargeField.IsPathOn (Q.field i).isFrame
      (fun x => (Q.field i).vector (Q.direction x) x) (Q.field i).field 0 (Q.strength i) D S
        (F.inner ε) (Q.path i) := by
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  obtain ⟨D, hD₁⟩ := h.exists_integral_fieldNorm_le
  refine ⟨D, ?_⟩
  filter_upwards [Q.tendsto_strength.eventually
    (h.eventually_isPathOn hv hv0 hA hFA hμ.1 hB0 hD₁), Q.tendsto_strength.eventually_ge_atTop 0]
    with i h1 h2 S
  rw [hQF, hQv, hQ]
  exact (h1 (max S 1)).mono h2 le_rfl hAi.subset_compl_left (le_max_left S 1) (by simp)

/-- The start lines, as exact lines for the field of the plug. -/
theorem AlignedField.RigidSurface.AreLines.exists_isFieldSequence {Q : PathSequence o}
    (hQF : ∀ i, Q.field i = F.toExactField) (hQv : Q.direction = direction N.isFrame v)
    (hQ : ∀ i, Q.path i = scaledPath (Q.strength i) (z (Q.strength i))) :
    (∃ t₀, ∀ᶠ i in atTop, ∀ t, (t < -t₀ → IsNearLabel Q F ε₀ x k i t) ∧
      (t₀ < t → IsNearLabel Q F ε₀ y m i t)) ∧ ∃ D N₀, ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ),
        (∀ i, N₀ ≤ φ i) → IsFieldSequence F (F.inner ε)ᶜ ε D (Q.comp hφ) := by
  have hxy : ∀ z ∈ ({x, y} : Set (SymmetricProductSpace S g)),
      z ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j) := by
    rintro z (rfl | rfl)
    exacts [(FloerAnalysis.mem_inter_of_isWhitneyDisk hu).1,
      (FloerAnalysis.mem_inter_of_isWhitneyDisk hu).2]
  have hε' : ε < 1 / 2 := by linarith [hε.2]
  obtain ⟨t₀, ht₀⟩ := h.exists_forall_isNearLabel hv hv0 hD hA hAF hAt hF hκ hℓ hμ.1 hd
    ⟨hε.1, by linarith [hε.2]⟩ hB hH hs (hD.exists_abs_im_le hε' hμ.1 hu) Q.tendsto_strength hFt hε₀
    hxy (fun W hW => exists_forall_narrowDisc_mem hμ.1 hε' (by
      simpa using StripDisc.exists_mapsTo_halfStrip_bot hu hW))
    (fun W hW => exists_forall_narrowDisc_mem hμ.1 hε' (by
      simpa using StripDisc.exists_mapsTo_halfStrip_top hu hW)) hQF hQv hQ
  obtain ⟨D, hD₁⟩ := h.exists_isPathOn hv hv0 hA hFA hAi hμ hd hB hQF hQv hQ
  obtain ⟨N₀, hN₀⟩ := exists_forall_isFieldSequence hQF (hAi.mono_left hFA)
    (fun q hq hq2 => (hF q hq hq2).2) hD₁ hD (by linarith [hε.2]) hε₀ (hxy x (by simp))
    (hxy y (by simp)) ht₀
  exact ⟨⟨t₀, ht₀⟩, D, N₀, fun φ hφ hφN => PathSequence.shift_zero (Q.comp hφ) ▸ hN₀ φ hφ 0 hφN⟩

omit hFA hAi hFt hε₀ in
/-- At early and late times the start lines have no zeros near the middle page, off the lines of the
generators. -/
theorem AlignedField.RigidSurface.AreLines.exists_eventually_alphaPart_ne_zero {Z : Set M}
    (hZ : IsCompact Z) (hZF : ∀ p ∈ Z, p ∈ F.middle ∧ F.winding p ≠ 0) (hZx : ∀ p ∈ Z,
      ∀ y' ∈ ({x, y} : Set (SymmetricProductSpace S g)), ∀ q ∈ points y', ∀ t ∈ Ioo 1 2,
        p ≠ F.page (q, t)) :
    ∃ t₀, ∀ᶠ r in atTop, ∀ t, t₀ ≤ |t| → ∀ p ∈ Z, alphaPart (F.field p)
      (direction N.isFrame v p) ((scaledPath r (z r) t).2 p) ≠ 0 := by
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  have hε' : ε < 1 / 2 := by linarith [hε.2]
  have hq := hD.exists_abs_im_le hε' hμ.1 hu
  have key {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {y' : SymmetricProductSpace S g}
      (hyy : y' ∈ ({x, y} : Set (SymmetricProductSpace S g)))
      (hy' : ∀ W ∈ 𝓝 y', ∃ R, ∀ s ∈ Icc ε (1 - ε), ∀ t ≥ R,
        narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ⟨s, ς * t⟩ ∈ W) :
      ∃ t₀, ∀ᶠ r in atTop, ∀ t ≥ t₀, ∀ p ∈ Z, alphaPart (F.field p) (direction N.isFrame v p)
        ((scaledPath r (z r) (ς * t)).2 p) ≠ 0 := by
    obtain ⟨O, hO, hZO, t₀, ht₀⟩ := R.exists_forall_notMem_zeros hD hA hAF hAt hμ.1 hd
      ⟨hε.1, by linarith [hε.2]⟩ hB0 hs hq hς hy' hZ
        fun p hp => ⟨(hZF p hp).1, (hZF p hp).2, hZx p hp y' hyy⟩
    have hς1 : ς * ς = 1 := by obtain rfl | rfl := hς <;> norm_num
    refine ⟨t₀ + 1, eventually_iff_seq_eventually.2 fun r hr => ?_⟩
    have hJ : ∀ t ∈ (ς * ·) '' Ici (t₀ + 1), ∀ p ∈ R.zeros, |t - p.1| ≤ 1 → p.2 ∉ O := by
      rintro _ ⟨t, ht, rfl⟩ p hp h1 h2
      refine ht₀ (ς * p.1) ?_ p.2 h2 (by rwa [← mul_assoc, hς1, one_mul])
      rw [abs_le] at h1
      obtain rfl | rfl := hς <;> linarith [h1.1, h1.2, mem_Ici.1 ht]
    filter_upwards [h.eventually_forall_le_norm_sq hv hv0 hD hA hAF hF hκ hℓ hμ.1 hd
      ⟨hε.1, hε'⟩ hB hH hq hr hZ
      (disjoint_left.2 fun x hx h => disjoint_left.1 hAF h (hZF x hx).1) hO hZO hJ]
      with i hi t ht p hp h0
    have h1 := hi _ ⟨t, ht, rfl⟩ p hp
    rw [h0, norm_zero] at h1
    norm_num at h1
  obtain ⟨t₁, h1⟩ := key (.inr rfl) (y' := x) (by simp) fun W hW =>
    exists_forall_narrowDisc_mem hμ.1 hε' (by
      simpa using StripDisc.exists_mapsTo_halfStrip_bot hu hW)
  obtain ⟨t₂, h2⟩ := key (.inl rfl) (y' := y) (by simp) fun W hW =>
    exists_forall_narrowDisc_mem hμ.1 hε' (by
      simpa using StripDisc.exists_mapsTo_halfStrip_top hu hW)
  refine ⟨max t₁ t₂, (h1.and h2).mono fun r hr t ht => ?_⟩
  obtain h3 | h3 := abs_choice t
  · simpa only [h3, one_mul] using hr.2 |t| ((le_max_right _ _).trans ht)
  · simpa only [h3, neg_one_mul, neg_neg] using hr.1 |t| ((le_max_left _ _).trans ht)

/-- The start lines have no zeros near a compact set of points of the pages off the disc. -/
theorem AlignedField.RigidSurface.AreLines.eventually_alphaPart_ne_zero {W : Set (ℂ × S)}
    (hW : IsCompact W) (hWu : ∀ p ∈ W, p.1.re ∈ Ioo ε (1 - ε) ∧ p.2 ≠ c.symm 0 ∧
      p.2 ∉ points (squeezedDisc (ε - μ) u p.1)) :
    ∀ᶠ r in atTop, ∀ p ∈ W, alphaPart (F.field (F.pageMap p).2)
      (direction N.isFrame v (F.pageMap p).2)
        ((scaledPath r (z r) (F.pageMap p).1).2 (F.pageMap p).2) ≠ 0 := by
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  obtain ⟨E, hE⟩ := h.exists_hasZeroLimit
  refine eventually_of_forall_frequently (G := F.toExactField)
    hv hv0 h.eventually_isSmoothFamily
    fun Q hQF hQv hQ => ?_
  obtain ⟨-, D, N₀, hN₀⟩ := h.exists_isFieldSequence hv hv0 hD hA hFA hAF hAi hAt hF hκ hℓ hμ hd
    hε hB hH hs hFt hε₀ hu hQF hQv hQ
  have hφ : StrictMono (· + N₀) := fun _ _ h => Nat.add_lt_add_right h N₀
  refine hφ.tendsto_atTop.frequently (Eventually.frequently ?_)
  filter_upwards [R.eventually_forall_notMem_smallSet hA hB0 hμ.1
    (fun σ h3 h4 => hE σ h3 h4 Q.strength Q.tendsto_strength) hAi.subset_compl_right
    (hN₀ _ hφ fun i => Nat.le_add_left N₀ i) hφ (fun i => ⟨rfl, hQ _⟩) hε.1 hW
    (by simpa only [narrowDisc_eq_squeezedDisc] using hWu)] with i hi p hp
  have h5 := alphaPart_ne_zero_of_notMem_smallSet ((Q.comp hφ).direction_eq i) (hi p hp)
  change alphaPart ((Q.field _).field _) (Q.direction _) ((Q.path _ _).2 _) ≠ 0 at h5
  rwa [hQF, hQv, hQ] at h5

variable [CompactSpace S]

/-- **The start lines near their ends** have no zeros near the middle page over a set without points
of the disc. -/
theorem AlignedField.RigidSurface.AreLines.eventually_isClear {A₀ : Set S} (hA₀ : IsClosed A₀)
    (hA₁ : Disjoint A₀ (c.symm '' closedBall 0 1)) (hx : ∀ p ∈ points x, p ∉ A₀)
    (hy : ∀ p ∈ points y, p ∉ A₀) {R₀ : ℝ} (hR₀ : ∀ t, R₀ ≤ |t| → ∀ s ∈ Icc (3 / 8 : ℝ) (5 / 8),
      ∀ p ∈ points (squeezedDisc (ε - μ) u (s + t * I)), p ∉ A₀) :
    ∀ᶠ r in atTop, ∀ t, R₀ ≤ |t| →
      F.IsClear (direction N.isFrame v) A₀ (scaledPath r (z r) t) := by
  have hA0 : c.symm 0 ∉ A₀ := fun h => disjoint_left.1 hA₁ h ⟨0, by simp, rfl⟩
  have hsrc : ∀ q ∈ A₀ ×ˢ Icc (11 / 8 : ℝ) (13 / 8), q ∈ F.page.source := fun q hq =>
    F.mk_mem_source (fun h => hA0 (h ▸ hq.1)) ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  obtain ⟨t₀, h1⟩ := h.exists_eventually_alphaPart_ne_zero hv hv0 hD hA hAF hAt hF hκ hℓ hμ hd hε hB
    hH hs hu ((hA₀.isCompact.prod isCompact_Icc).image_of_continuousOn
      (F.page.continuousOn.mono hsrc))
    (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨F.page_mem_middle (hsrc q hq) ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩,
        F.winding_page_ne_zero (hsrc q hq)⟩)
    (by
      rintro _ ⟨q, hq, rfl⟩ y' hy' p hp t ht h2
      have h3 : y' ∈ torus (range ∘ a) ∧ p ∉ A₀ := by
        obtain rfl | rfl := hy'
        exacts [⟨(FloerAnalysis.mem_inter_of_isWhitneyDisk hu).1.1, hx p hp⟩,
          ⟨(FloerAnalysis.mem_inter_of_isWhitneyDisk hu).2.1, hy p hp⟩]
      obtain rfl := F.page.injOn (hsrc q hq) (F.mk_mem_source (hD.ne_basepoint h3.1 hp) ht) h2
      exact h3.2 hq.1)
  -- the times between
  have hT : IsCompact (Icc (-t₀) t₀ ∩ {t | R₀ ≤ |t|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have h2 := h.eventually_alphaPart_ne_zero hv hv0 hD hA hFA hAF hAi hAt hF hκ hℓ hμ hd hε hB hH hs
    hFt hε₀ hu ((isCompact_Icc (a := (3 / 8 : ℝ)) (b := 5 / 8)).reProdIm hT |>.prod hA₀.isCompact)
    fun p ⟨⟨h3, h4⟩, h5⟩ => ⟨⟨by linarith [h3.1, hε.2], by linarith [h3.2, hε.2]⟩,
      fun h => hA0 (h ▸ h5), fun h6 => hR₀ p.1.im h4.2 p.1.re h3 p.2 (by rwa [re_add_im]) h5⟩
  filter_upwards [h1, h2, h.eventually_isSmoothFamily] with r h1 h2 h3 t ht
  refine ⟨h3.2.continuous.comp (Continuous.prodMk_right t), fun p hp s hs => ?_⟩
  obtain h4 | h4 := le_total t₀ |t|
  · exact h1 t h4 _ ⟨(p, s), ⟨hp, hs⟩, rfl⟩
  · have h5 : F.pageMap (⟨2 - s, t⟩, p) = (t, F.page (p, s)) := by
      refine Prod.ext ?_ (congrArg (fun s => F.page (p, s)) (sub_sub_cancel 2 s))
      change t - F.height p = t
      rw [F.height_eq_zero _ fun h => disjoint_left.1 hA₁ hp h, sub_zero]
    have h6 := h2 (⟨2 - s, t⟩, p) ⟨⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, abs_le.1 h4, ht⟩, hp⟩
    rwa [h5] at h6

/-- **The start lines follow their disc** in the pages of the plug. -/
theorem AlignedField.RigidSurface.AreLines.isDiscStart [ConnectedSpace S]
    (hu' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u) (hm : m < T) :
    IsDiscStart F (direction N.isFrame v) x y (squeezedDisc (ε - μ) u)
      fun r => scaledPath r (z r) := by
  refine ⟨fun s hs' K₀ hK hK0 => ?_, fun A₀ hA₀ hA₁ hx hy R₀ hR₀ => h.eventually_isClear hv hv0 hD
    hA hFA hAF hAi hAt hF hκ hℓ hμ hd hε hB hH hs hFt hε₀ hu hA₀ hA₁ hx hy hR₀⟩
  refine followsPoints_of_forall_exists hv hv0 h.eventually_isSmoothFamily
    fun Q hQF hQv hQ => ?_
  obtain ⟨⟨t₀, ht₀⟩, -⟩ := h.exists_isFieldSequence hv hv0 hD hA hFA hAF hAi hAt hF hκ hℓ hμ hd hε
    hB hH hs hFt hε₀ hu hQF hQv hQ
  obtain ⟨D, hD₁⟩ := h.exists_integral_fieldNorm_le
  obtain ⟨hx, hy⟩ := FloerAnalysis.mem_inter_of_isWhitneyDisk hu
  obtain ⟨φ, hφ, N', B', E', h1, hL, h2⟩ := h.exists_hasFieldLimit hu hu' hx hy hm hv hv0 hD hA hFA
    hAi hF hμ hε.2 (by linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)])
    hε₀ hD₁ hQF hQv hQ ht₀
  rw [narrowDisc_eq_squeezedDisc] at h2
  refine ⟨φ, hφ, D, N', fun t _ p hp => ?_⟩
  have hre : (s + t * I : ℂ).re = s := by simp
  have hp0 : p ≠ c.symm 0 := fun h => hK0 (h ▸ hp)
  have hζ : (s + t * I : ℂ).re ∈ Ioo ε (1 - ε) :=
    hre.symm ▸ ⟨by linarith [hs'.1, hε.2], by linarith [hs'.2, hε.2]⟩
  have hpF : (p, 2 - (s + t * I : ℂ).re) ∈ F.page.source :=
    F.mk_mem_source hp0 ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩
  have ht : 2 - (s + t * I : ℂ).re ∈ Ioo (1 + ε) (2 - ε) :=
    ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
  refine ⟨?_, h1.isSteadyAt (h1.isProductAt _ hpF ht).1,
    h1.isBoxAt_pageMap (q := (s + t * I, p)) hpF ht, hL.page (s + t * I, p) hp0 hζ⟩
  rw [(h2 _ hζ).2 p hp0]
  simp [tuplePoints]

end SeibergWitten.HeegaardPlug
