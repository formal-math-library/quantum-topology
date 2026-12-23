import Canon.Lemmas.Links3.Proofs.Skein.Tangles.ClassEquiv
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Represents

/-!
# Squashed cores beside a closed set

A tangle of bands which leave the boundary transversally is represented by its squashed core, and
the points of the core lie under the bands.  Bands which miss a closed set are pushed into this
position without meeting the set.

## Main results

* `Published3.Links.Tangles.represents_squashedCore`
* `Published3.Links.Tangles.exists_push_disjoint`
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon Canon.Skein Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {X : Set F} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ}

/-- **A tangle of bands is represented by its squashed core.** -/
theorem represents_squashedCore (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hg : ∀ j, IsGood (a j)) (σ : Fin m → Bool → ℤˣ) :
    Represents (squashedCore h hg σ) (Skein.StatedTangle.ofParam h σ) := by
  refine ⟨_, isThickening_coreTangle _ _ _ _ _, (Quot.sound ⟨n, m,
    fun u i => Prod.map id (squash u) ∘ c i, fun u j => Prod.map id (squash u) ∘ a j, σ,
    Skein.TangleStack.isSmoothBandDeformation_push
      (Skein.TangleStack.isSmoothBandDeformation_const h.1) contDiff_squash,
    fun u _ => isTangleParam_squash h u, ?_, rfl⟩ : bandClass _ = bandClass _).symm⟩
  have e : ∀ f : ℝ × ℝ → F × ℝ, Prod.map id (squash 0) ∘ f = f := fun f =>
    funext fun p => Prod.ext rfl (squash_zero _)
  simp only [e]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The last stage of squashing takes the logit of a height back to it. -/
theorem squash_one_log_div {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    squash 1 (Real.log (h / (1 - h))) = h := by
  simp [squash, sigmoid_log_div hh]

/-- The points of a squashed core lie under the bands. -/
theorem exists_of_mem_support_squashedCore
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (hg : ∀ j, IsGood (a j))
    (σ : Fin m → Bool → ℤˣ) {z : FramedPoint F} (hz : z ∈ (squashedCore h hg σ).support) :
    ∃ y ∈ Skein.bandSystemSet c a, Prod.map id (squash 1) y = z.proj := by
  rcases hz with hz | hz
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
    exact ⟨c i (t, 0), .inl ⟨i, t, 0, by simp, rfl⟩, rfl⟩
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hz
    exact ⟨a j (t, 0), .inr (mem_iUnion.2 ⟨j, _, ⟨ht, by norm_num⟩, rfl⟩), rfl⟩

/-- **Bands beside a closed set** are pushed, staying beside it, to bands which leave the boundary
transversally. -/
theorem exists_push_disjoint [T2Space F] (h : Skein.IsTangleParam (𝓡∂ 2) X c a) {K : Set (F × ℝ)}
    (hK : IsClosed K) (hd : Disjoint (Skein.bandSystemSet c a) K) :
    ∃ A : ℝ → Fin m → ℝ × ℝ → F × ℝ, Skein.IsSmoothBandDeformation thickeningModel (fun _ => c) A ∧
      (∀ u ∈ Icc (0 : ℝ) 1, Skein.IsTangleParam (𝓡∂ 2) X c (A u) ∧
        Disjoint (Skein.bandSystemSet c (A u)) K) ∧
      A 0 = a ∧ (∀ u j p, (A u j p).2 = (a j p).2) ∧ ∀ j, IsGood (A 1 j) := by
  obtain ⟨P, hPu, -, hPp, hP0, hPh, hPg⟩ := exists_pushFamilies
    (Skein.TangleStack.isSmoothBandDeformation_const h.1) fun _ _ => h
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hd' := disjoint_union_left.1 hd
  -- the pushed bands stay beside the closed set for a short time
  have hev : ∀ j, ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ p ∈ Skein.bandRect, P δ 0 j p ∉ K := fun j => by
    have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ p ∈ Skein.bandRect, p ∈ Skein.bandRect → P δ 0 j p ∉ K := by
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
        fun p hp => ?_
      have hp0 : P 0 0 j p ∉ K := by
        rw [hP0]
        exact hd'.2.notMem_of_mem_left (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
      filter_upwards [eventually_nhdsWithin_iff.1 (((hPu 0).2 j).continuousOn (0, p)
        ⟨mem_univ _, hp⟩ (hK.isOpen_compl.mem_nhds hp0))] with q hq hq' using hq ⟨mem_univ _, hq'⟩
    filter_upwards [h1] with δ h p hp using h p hp hp
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ Skein.bandRect,
      P (δ * u) 0 j p ∉ K := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hev)
    refine ⟨ε / 2, by positivity, fun u hu => hball _ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hu.1)]
    nlinarith [hu.1, hu.2]
  refine ⟨fun u => P (δ * u) 0, ⟨(hPu 0).1, fun j => ?_⟩, fun u hu => ⟨hPp _ 0 i0, ?_⟩, ?_,
    fun u j p => hPh _ _ _ _, fun j p hp he => hPg _ 0 i0 j p hp he (.inl (by positivity))⟩
  · exact ((hPu 0).2 j).comp (f := fun q : ℝ × ℝ × ℝ => (δ * q.1, q.2))
      (ContDiff.contMDiff (by fun_prop)).contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩
  · refine disjoint_union_left.2 ⟨hd'.1, disjoint_left.2 fun x hx => ?_⟩
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact hδK u hu j p hp
  · show P (δ * 0) 0 = a
    rw [mul_zero]
    exact funext (hP0 0)

end Published3.Links.Tangles
