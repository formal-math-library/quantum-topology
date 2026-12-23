/-
The tangle of the cores of given bands, after a small push into the surface.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.EndTime
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.MatchedPush
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.TripleBands
import Canon.Lemmas.Links5.Proofs.StatedTangle.Stack

/-!
# The cores of given bands as a tangle

The class of a tangle of bands is that of the tangle of its framed cores, when these meet the
boundary transversally at heights between `0` and `1`.  A small push into the surface makes them
transverse.

## Main results

* `Links5.exists_coreTangle`: bands with transverse cores.
* `Links5.IsEndTime.exists_pushed_coreTangle`: pushed bands.
-/

open Set Function Manifold Skein Skein.MarkedBridge
open Canon.Skein (FramedPoint TangleClass arcVelocity endTime thickeningModel)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The cores of bands lie in the bands. -/
theorem core_mem_bandSystemSet_arc (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a j (t, 0) ∈ bandSystemSet c a :=
  .inr (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, by norm_num⟩, rfl⟩)

variable [T2Space F]

/-- **Bands with transverse cores** are in the class of the tangle of their framed cores. -/
theorem exists_coreTangle (o : Manifold.Orientation (𝓡∂ 2) F)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hz : ∀ y ∈ bandSystemSet c a, y.2 ∈ Ioo (0 : ℝ) 1)
    (ht : ∀ j b, (arcVelocity (fun t => a j (t, 0)) (endTime b)).1 0 ≠ 0)
    (σ : Fin m → Bool → ℤˣ) :
    ∃ α : Canon.Skein.StatedTangle F,
      tangleClassEquiv o (Quot.mk _ (StatedTangle.ofParam h σ)) = TangleClass.mk α ∧
      α.support = coreSupport c a ∧ α.statedEnds = coreEnds a fun q => σ q.1 q.2 := by
  have hcl : ∀ j t, KRel.clampArc a j (t, 0) = a j (t, 0) := fun j t => by
    rw [KRel.clampArc_apply, KRel.bandClamp_zero]
  have hi : IsInner c (KRel.clampArc a) := by
    refine ⟨fun i t => hz _ (.inl ⟨i, t, 0, by norm_num, rfl⟩), fun j t ht' => ?_, fun j b => ?_⟩
    · rw [hcl]
      exact hz _ (core_mem_bandSystemSet_arc j ht')
    · simp only [hcl]
      exact ht j b
  refine ⟨_, tangleClassEquiv_mk o (thickens_coreTangle h hi σ), ?_, ?_⟩
  · show (⋃ i, range (coreFrame (c i))) ∪ ⋃ j, coreFrame (KRel.clampArc a j) '' Icc 0 1 = _
    simp only [coreFrame_clampArc]
    rfl
  · refine congrArg range (funext fun q => Prod.ext (hcl q.1 (endTime q.2)) rfl)

/-- **Bands pushed into the surface.**  Where the time of a push grows along the bands, or the cores
were transverse, the pushed cores are transverse. -/
theorem IsEndTime.exists_pushed_coreTangle (o : Manifold.Orientation (𝓡∂ 2) F) {T : F × ℝ → ℝ}
    (hT : IsEndTime c a T) (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hz : ∀ y ∈ bandSystemSet c a, y.2 ∈ Ioo (0 : ℝ) 1) {V : Set F}
    {Ψ : EuclideanHalfSpace 1 × F → F} (hΨ : IsInwardPush 2 V Ψ)
    (hV : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ V)
    (ht : ∀ j b, alongVel (fun p => T (a j p)) (endTime b, 0) ≠ 0 ∨
      (arcVelocity (fun t => a j (t, 0)) (endTime b)).1 0 ≠ 0) (σ : Fin m → Bool → ℤˣ) :
    ∃ κ > 0, ∀ ε, 0 < ε → ε ≤ κ → ∃ α : Canon.Skein.StatedTangle F,
      tangleClassEquiv o (Quot.mk _ (StatedTangle.ofParam h σ)) = TangleClass.mk α ∧
      α.support = coreSupport c (fun j => pushPoint Ψ T ε ∘ a j) ∧
      α.statedEnds = coreEnds a fun q => σ q.1 q.2 := by
  obtain ⟨κ, hκ, hp⟩ := hT.exists_pos_forall_isTangleParam h hΨ hV
  refine ⟨κ, hκ, fun ε hε hεκ => ?_⟩
  have hε' : |ε| ≤ κ := by rwa [abs_of_pos hε]
  have hz' : ∀ y ∈ bandSystemSet c fun j => pushPoint Ψ T ε ∘ a j, y.2 ∈ Ioo (0 : ℝ) 1 := by
    rintro y (hy | hy)
    · exact hz y (.inl hy)
    · obtain ⟨j, p, hp', rfl⟩ := mem_iUnion.1 hy
      exact hz (a j p) (.inr (mem_iUnion.2 ⟨j, p, hp', rfl⟩))
  obtain ⟨α, h1, h2, h3⟩ := exists_coreTangle o (hp ε hε') hz'
    (fun j b => hT.transverse h.1 hΨ hV hε.ne' j b (ht j b)) σ
  refine ⟨α, ?_, h2, h3.trans (congrArg range (funext fun q => Prod.ext ?_ rfl))⟩
  · rw [← h1]
    exact congrArg _ (Quot.sound (hT.isotopicB h hΨ hp hε' σ))
  · refine pushPoint_of_eq_zero hΨ ε ?_
    rw [hT.ends q.1 (endTime q.2, 0) ⟨Canon.Skein.endTime_mem q.2, by norm_num⟩
      (by cases q.2 <;> simp [endTime]), mul_zero]

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Short pushes, which rest near a closed set, keep the points of a compact set off it. -/
theorem exists_pos_forall_pushPoint_notMem {T : F × ℝ → ℝ} (hT : Continuous T) {V : Set F}
    {Ψ : EuclideanHalfSpace 1 × F → F} (hΨ : IsInwardPush 2 V Ψ) {C K : Set (F × ℝ)}
    (hC : IsCompact C) (hK : IsClosed K) (h0 : ∀ᶠ y in 𝓝ˢ K, T y = 0) :
    ∃ κ > 0, ∀ ε : ℝ, |ε| ≤ κ → ∀ y ∈ C, y ∉ K → pushPoint Ψ T ε y ∉ K := by
  obtain ⟨O, hO, hKO, hO0⟩ := eventually_nhdsSet_iff_exists.1 h0
  have hcont : Continuous fun p : ℝ × F × ℝ => pushPoint Ψ T p.1 p.2 :=
    (hΨ.contMDiff.continuous.comp ((continuous_halfLineMk.comp ((continuous_fst.pow 2).mul
      (hT.comp continuous_snd))).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  obtain ⟨u, v, hu, -, h0u, hCv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (hC.diff hO) (hK.isOpen_compl.preimage hcont) (by
      rintro ⟨ε, y⟩ ⟨rfl, hy⟩
      show pushPoint Ψ T 0 y ∉ K
      rw [pushPoint_of_eq_zero hΨ 0 (by simp)]
      exact fun h => hy.2 (hKO h))
  obtain ⟨κ, hκ, hκu⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨κ / 2, half_pos hκ, fun ε hε y hy hyK => ?_⟩
  by_cases hyO : y ∈ O
  · rwa [pushPoint_of_eq_zero hΨ ε (by rw [hO0 y hyO, mul_zero])]
  · exact huv (show (ε, y) ∈ u ×ˢ v from ⟨hκu (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith), hCv ⟨hy, hyO⟩⟩)

end Links5
