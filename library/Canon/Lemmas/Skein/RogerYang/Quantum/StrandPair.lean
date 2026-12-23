/-
The number of arcs of a link, and two strands at a puncture in affine parameters.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Local
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Ball

/-!
# Two strands of a link at a puncture

The part of a link over the punctures is the disjoint union of its ends, two for every arc, so
links with the same part over the punctures have as many arcs.  When a link is two standing
strands in an axis ball, it has parameters in which one arc ends and one arc starts along these
strands at constant speeds, in the squashed ball; a band which is straight outside the middle
gives the same joined set in the ball and in the squashed ball.

## Main statements

* `Skein.RogerYang.Quantum.IsLinkParam.arcs_eq_of_inter`, `HasArcsBelow.of_inter`.
* `Skein.RogerYang.Quantum.exists_isStrandPair_squash`: the two strands in affine parameters.
* `Skein.RogerYang.Quantum.join_squash_eq`: the joined set in the squashed ball.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten RibbonSurgery Merge

/-! ### The number of arcs -/

section Count

/-- A preconnected set in a union of finitely many disjoint closed sets lies in one of them. -/
theorem exists_subset_of_preconnected {α β : Type*} [TopologicalSpace α] [Finite β]
    {F : β → Set α} (hF : ∀ b, IsClosed (F b)) (hd : Pairwise fun b b' => Disjoint (F b) (F b'))
    {s : Set α} (hs : IsPreconnected s) (hne : s.Nonempty) (hsub : s ⊆ ⋃ b, F b) :
    ∃ b, s ⊆ F b := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨b, hb⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨b, ?_⟩
  set R : Set α := ⋃ (b') (_ : b' ≠ b), F b'
  have hR : IsClosed R := isClosed_iUnion_of_finite fun b' => isClosed_iUnion_of_finite fun _ =>
    hF b'
  have hcov : s ⊆ F b ∪ R := fun y hy => by
    obtain ⟨b', hb'⟩ := mem_iUnion.1 (hsub hy)
    by_cases e : b' = b
    · exact Or.inl (e ▸ hb')
    · exact Or.inr (mem_iUnion₂.2 ⟨b', e, hb'⟩)
  have hempty : s ∩ (F b ∩ R) = ∅ := eq_empty_of_forall_notMem fun y ⟨_, h1, h2⟩ => by
    obtain ⟨b', hb', hy⟩ := mem_iUnion₂.1 h2
    exact disjoint_left.1 (hd hb') hy h1
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hs (F b) R (hF b) hR hcov hempty with h | h
  · exact h
  · obtain ⟨b', hb', hx'⟩ := mem_iUnion₂.1 (h hx)
    exact (disjoint_left.1 (hd hb') hx' hb).elim

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar}

/-- The end of the arc `i.1` at the time `0` or, for `i.2`, at the time `1`. -/
def endSegment {m : ℕ} (a : Fin m → ℝ × ℝ → Sbar × ℝ) (i : Fin m × Bool) : Set (Sbar × ℝ) :=
  a i.1 '' ((fun s => endFlip i.2 (0, s)) '' Icc (-1 : ℝ) 1)

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

/-- The part of a link over the punctures consists of its ends. -/
theorem iUnion_endSegment (h : IsLinkParam V c a) :
    ⋃ i, endSegment a i = bandSystemSet c a ∩ {p | p.1 ∈ V} := by
  ext x
  constructor
  · rintro hx
    obtain ⟨⟨j, e⟩, _, ⟨s, hs, rfl⟩, rfl⟩ := mem_iUnion.1 hx
    have hm : endFlip e (0, s) ∈ bandRect := mapsTo_endFlip e ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    refine ⟨Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hm⟩),
      (h.2.2.2.2.2.1 j _ hm).2 ?_⟩
    cases e <;> simp [endFlip]
  · rintro ⟨hx | hx, hV⟩
    · exact (h.2.1 x hx hV).elim
    · obtain ⟨j, ⟨t, s⟩, hp, rfl⟩ := mem_iUnion.1 hx
      rcases (h.2.2.2.2.2.1 j _ hp).1 hV with e | e <;> simp only at e <;> subst e
      · exact mem_iUnion.2 ⟨(j, false), mem_image_of_mem _ ⟨s, hp.2, rfl⟩⟩
      · exact mem_iUnion.2 ⟨(j, true), mem_image_of_mem _ ⟨s, hp.2, by simp [endFlip]⟩⟩

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
theorem endSegment_nonempty (a : Fin m → ℝ × ℝ → Sbar × ℝ) (i : Fin m × Bool) :
    (endSegment a i).Nonempty :=
  ((nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)).image _).image _

theorem pairwise_disjoint_endSegment (h : IsLinkParam V c a) :
    Pairwise fun i i' => Disjoint (endSegment a i) (endSegment a i') := by
  rintro ⟨j, e⟩ ⟨j', e'⟩ hne
  rw [disjoint_left]
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨_, ⟨s', hs', rfl⟩, he⟩
  obtain ⟨rfl, hp⟩ := h.2.2.2.2.1 j' j _ (mapsTo_endFlip e' ⟨⟨le_rfl, zero_le_one⟩, hs'⟩)
    _ (mapsTo_endFlip e ⟨⟨le_rfl, zero_le_one⟩, hs⟩) he
  have h1 := congrArg Prod.fst hp
  cases e <;> cases e' <;> simp [endFlip] at h1 hne

theorem isConnected_endSegment (h : IsLinkParam V c a) (i : Fin m × Bool) :
    IsPreconnected (endSegment a i) ∧ IsCompact (endSegment a i) := by
  have hc : Continuous fun s : ℝ => endFlip i.2 (0, s) :=
    (contDiff_endFlip i.2).continuous.comp (continuous_const.prodMk continuous_id)
  have hm : MapsTo (fun s : ℝ => endFlip i.2 (0, s)) (Icc (-1) 1) bandRect := fun s hs =>
    mapsTo_endFlip i.2 ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  have ha : ContinuousOn (a i.1 ∘ fun s : ℝ => endFlip i.2 (0, s)) (Icc (-1) 1) :=
    (h.2.2.1 i.1).continuousOn.comp hc.continuousOn hm
  rw [endSegment, ← image_comp]
  exact ⟨isPreconnected_Icc.image _ ha, isCompact_Icc.image_of_continuousOn ha⟩

/-- **Links with the same part over the punctures have as many arcs.** -/
theorem IsLinkParam.arcs_eq_of_inter [T2Space Sbar] {n' m' : ℕ}
    {c' : Fin n' → ℝ × ℝ → Sbar × ℝ} {a' : Fin m' → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a)
    (h' : IsLinkParam V c' a')
    (e : bandSystemSet c a ∩ {p | p.1 ∈ V} = bandSystemSet c' a' ∩ {p | p.1 ∈ V}) : m = m' := by
  have key : ∀ {m m' n n' : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
      {c' : Fin n' → ℝ × ℝ → Sbar × ℝ} {a' : Fin m' → ℝ × ℝ → Sbar × ℝ}, IsLinkParam V c a →
      IsLinkParam V c' a' → ⋃ i, endSegment a i = ⋃ i, endSegment a' i → m ≤ m' := by
    intro m m' n n' c a c' a' h h' e
    have hf : ∀ i, ∃ i', endSegment a i ⊆ endSegment a' i' := fun i =>
      exists_subset_of_preconnected (fun i' => (isConnected_endSegment h' i').2.isClosed)
        (pairwise_disjoint_endSegment h') (isConnected_endSegment h i).1
        (endSegment_nonempty a i) (e ▸ subset_iUnion (endSegment a) i)
    have hg : ∀ i', ∃ i, endSegment a' i' ⊆ endSegment a i := fun i' =>
      exists_subset_of_preconnected (fun i => (isConnected_endSegment h i).2.isClosed)
        (pairwise_disjoint_endSegment h) (isConnected_endSegment h' i').1
        (endSegment_nonempty a' i') (e ▸ subset_iUnion (endSegment a') i')
    choose f hf using hf
    choose g hg using hg
    have hgf : LeftInverse g f := fun i => by
      by_contra hne
      obtain ⟨x, hx⟩ := endSegment_nonempty a i
      exact disjoint_left.1 (pairwise_disjoint_endSegment h hne) (hg (f i) (hf i hx)) hx
    simpa using Fintype.card_le_of_injective f hgf.injective
  rw [← iUnion_endSegment h, ← iUnion_endSegment h'] at e
  exact le_antisymm (key h h' e) (key h' h e.symm)

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- The bound on the number of arcs depends only on the part over the punctures. -/
theorem HasArcsBelow.of_inter {N : ℕ} {L L' : Link V} (h : HasArcsBelow N L)
    (e : L.1 ∩ {p | p.1 ∈ V} = L'.1 ∩ {p | p.1 ∈ V}) : HasArcsBelow N L' := by
  obtain ⟨n, m, c, a, hm, hP, hL⟩ := h
  obtain ⟨n', m', c', a', hP', hL'⟩ := L'.2
  rw [hL, hL'] at e
  exact ⟨n', m', c', a', IsLinkParam.arcs_eq_of_inter hP hP' e ▸ hm, hP', hL'⟩

end Count

/-! ### The two strands -/

theorem squashLine_neg (t : ℝ) : squashLine (-t) = -squashLine t := by
  rw [squashLine, squashLine, mul_neg, compressLine_neg, neg_div]

/-- The half turn of space about the third axis. -/
def halfTurnAxis (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-p 0, -p 1, p 2]

@[simp]
theorem halfTurnAxis_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : halfTurnAxis p 0 = -p 0 := rfl

@[simp]
theorem halfTurnAxis_apply_one (p : EuclideanSpace ℝ (Fin 3)) : halfTurnAxis p 1 = -p 1 := rfl

@[simp]
theorem halfTurnAxis_apply_two (p : EuclideanSpace ℝ (Fin 3)) : halfTurnAxis p 2 = p 2 := rfl

theorem halfTurnAxis_involutive : Involutive halfTurnAxis := fun p => by
  ext i
  fin_cases i <;> simp [halfTurnAxis]

theorem halfTurnAxis_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} :
    halfTurnAxis p ∈ standardBall ↔ p ∈ standardBall := by
  refine forall_congr' fun i => ?_
  fin_cases i <;> simp

theorem contDiff_halfTurnAxis : ContDiff ℝ ∞ halfTurnAxis := by
  have hk : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [halfTurnAxis] using (hk 0).neg
  · simpa [halfTurnAxis] using (hk 1).neg
  · simpa [halfTurnAxis] using hk 2

theorem preserves_halfTurnAxis :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      halfTurnAxis := by
  intro x
  let c : Fin 3 → ℝ := ![-1, -1, 1]
  have hd : HasFDerivAt halfTurnAxis (fderiv ℝ halfTurnAxis x) x :=
    (contDiff_halfTurnAxis.differentiable (by simp) x).hasFDerivAt
  have hs : ∀ i, HasFDerivAt (fun y => halfTurnAxis y i)
      (c i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
    intro i
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    fin_cases i
    · simpa [c, halfTurnAxis, Pi.neg_def] using hp.fun_neg
    · simpa [c, halfTurnAxis, Pi.neg_def] using hp.fun_neg
    · simpa [c, halfTurnAxis] using hp
  have hf : ∀ i v, fderiv ℝ halfTurnAxis x v i = c i * v i := fun i v => by
    have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd).unique (hs i)
    simpa using DFunLike.congr_fun this v
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, hf, c]

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar}
  {v : Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The two strands in the squashed ball. -/
theorem inter_squash (hφ : Injective φ) {X : Set (Sbar × ℝ)}
    (hset : X ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall)) :
    X ∩ (fun p => φ (squashShift 1 0 p)) '' standardBall =
      (fun p => φ (squashShift 1 0 p)) '' (punctureStrands ∩ standardBall) := by
  have hball : ∀ p ∈ standardBall, squashShift 1 0 p ∈ standardBall := fun p hp =>
    squashShift_mem_standardBall (by simpa using hp 2)
  have hiff : ∀ p, squashShift 1 0 p ∈ punctureStrands ↔ p ∈ punctureStrands := fun p => by
    have h0 : 0 ≤ squashLine (p 0) ↔ 0 ≤ p 0 := by
      conv_lhs => rw [← squashLine_zero]
      exact squashLine_strictMono.le_iff_le
    simp [punctureStrands, squashLine_eq_zero_iff, squashLine_nonpos_iff, h0]
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    obtain ⟨q, ⟨hq, -⟩, e⟩ := hset.subset ⟨hx, mem_image_of_mem φ (hball p hp)⟩
    obtain rfl := hφ e
    exact ⟨p, ⟨(hiff p).1 hq, hp⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hpb⟩, rfl⟩
    exact ⟨(hset.symm.subset (mem_image_of_mem φ ⟨(hiff p).2 hp, hball p hpb⟩)).1,
      p, hpb, rfl⟩

/-- **The two strands in affine parameters.** -/
theorem exists_isStrandPair_squash (hφ : IsAxisBall o V v φ) {L : Link V}
    (hset : L.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall)) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ) (j₁ j₂ : Fin m)
      (c₁ c₂ : ℝ), L.1 = bandSystemSet c a ∧
        IsStrandPair o V v (fun p => φ (squashShift 1 0 p)) c a j₁ j₂ c₁ c₂ := by
  obtain ⟨n, m, c, a, hP, hL⟩ := L.2
  rw [hL] at hset
  have hsub : ∀ h : ℝ, {q : EuclideanSpace ℝ (Fin 3) | q ∈ standardBall ∧ |q 2 - h| < 1 / 2} ⊆
      standardBall := fun _ _ hq => hq.1
  have hinv := halfTurnAxis_involutive
  -- the higher strand
  obtain ⟨a₁, j₁, η₁, c₁, hP₁, hset₁, hc₁, hg₁, -, -⟩ :=
    exists_isEndGerm hφ.isOrientedBall hφ.injective hφ.mem_iff hφ.strictMono_axis hP
      (h := 1) (by norm_num) (by
        refine Subset.antisymm (fun x hx => ?_) ?_
        · obtain ⟨hxL, q, hq, rfl⟩ := hx
          obtain ⟨q', ⟨hq', -⟩, e⟩ := hset.subset ⟨hxL, mem_image_of_mem φ (hsub _ hq)⟩
          obtain rfl := hφ.injective e
          refine mem_image_of_mem φ ⟨?_, hq⟩
          rcases hq' with hu | hl
          · exact hu
          · have := abs_lt.1 hq.2
            linarith [(abs_le.1 hl.2.2).2]
        · rintro _ ⟨q, ⟨hq, hqB⟩, rfl⟩
          exact ⟨(hset.symm.subset (mem_image_of_mem φ ⟨Or.inl hq, hsub _ hqB⟩)).1,
            mem_image_of_mem φ hqB⟩)
  rw [← hset₁] at hset
  -- the lower strand, in the ball after a half turn
  have hball : IsOrientedBall (thickenedOrientation o) fun p => φ (halfTurnAxis p) :=
    ⟨hφ.isOrientedBall.1.comp contDiff_halfTurnAxis.contMDiff,
      fun x => Manifold.Orientation.PreservesAt.comp (f := halfTurnAxis) (g := φ)
        (hφ.isOrientedBall.2.1 (halfTurnAxis x)) (preserves_halfTurnAxis x)
        (hφ.isOrientedBall.1.mdifferentiableAt (by simp))
        (contDiff_halfTurnAxis.contMDiff.mdifferentiableAt (by simp)),
      (hφ.injective.comp hinv.injective).injOn⟩
  have himB : ∀ h : ℝ, (fun p => φ (halfTurnAxis p)) ''
      {q | q ∈ standardBall ∧ |q 2 - h| < 1 / 2} =
        φ '' {q | q ∈ standardBall ∧ |q 2 - h| < 1 / 2} := fun h => by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact mem_image_of_mem φ ⟨halfTurnAxis_mem_standardBall.2 hq.1, by simpa using hq.2⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨halfTurnAxis q, ⟨halfTurnAxis_mem_standardBall.2 hq.1, by simpa using hq.2⟩,
        congrArg φ (hinv q)⟩
  obtain ⟨a₂, j₂, η₂, c₂, hP₂, hset₂, hc₂, hg₂, hend₂, hkeep⟩ :=
    exists_isEndGerm hball (hφ.injective.comp hinv.injective)
      (fun q => by simp [hφ.mem_iff]) (by
        have e : ∀ z : ℝ, halfTurnAxis !₂[0, 0, z] = !₂[0, 0, z] := fun z => by
          ext i
          fin_cases i <;> simp [halfTurnAxis]
        simpa [e] using hφ.strictMono_axis)
      hP₁ (h := -1) (by norm_num) (by
        refine Subset.antisymm (fun x hx => ?_) ?_
        · obtain ⟨hxL, q, hq, rfl⟩ := hx
          obtain ⟨q', ⟨hq', -⟩, e⟩ := hset.subset
            ⟨hxL, mem_image_of_mem φ (halfTurnAxis_mem_standardBall.2 hq.1)⟩
          obtain rfl := hφ.injective e
          refine ⟨q, ⟨?_, hq⟩, rfl⟩
          rcases hq' with hu | ⟨h1, h0, h2⟩
          · have := abs_lt.1 hq.2
            have := abs_le.1 hu.2.2
            simp only [halfTurnAxis_apply_two] at this
            linarith
          · simp only [halfTurnAxis_apply_zero, halfTurnAxis_apply_one,
              halfTurnAxis_apply_two] at h0 h1 h2
            exact ⟨neg_eq_zero.1 h1, by linarith, by rwa [sub_neg_eq_add]⟩
        · rintro _ ⟨q, ⟨⟨h1, h0, h2⟩, hqB⟩, rfl⟩
          refine ⟨(hset.symm.subset (mem_image_of_mem φ
            ⟨Or.inr ⟨by simp [h1], by simpa using h0, by simpa using h2⟩,
              halfTurnAxis_mem_standardBall.2 hqB.1⟩)).1, q, hqB, rfl⟩)
  rw [himB] at hend₂ hkeep
  -- the first germ is outside the box of the second, and is kept
  have hup : ∀ x ∈ Icc (-3 : ℝ) 0, ∀ s ∈ Icc (-1 : ℝ) 1,
      a₁ j₁ (endFlip η₁ (1 + c₁ * x, s)) = φ (squashShift 1 0 !₂[x, 0, 1 + s / 4]) ∧
        a₁ j₁ (endFlip η₁ (1 + c₁ * x, s)) ∉
          φ '' {q | q ∈ standardBall ∧ |q 2 - (-1)| < 1 / 2} := fun x hx s hs => by
    refine ⟨hg₁ x hx s hs, fun ⟨q, hq, e⟩ => ?_⟩
    have e' := congrArg (fun r => r 2) (hφ.injective (e.trans (hg₁ x hx s hs)))
    simp only [squashShift_apply_two] at e'
    have := abs_lt.1 hq.2
    have e'' : q 2 = 1 + s / 4 := by simpa using e'
    linarith [hs.1]
  have hne : j₁ ≠ j₂ ∨ η₁ ≠ η₂ := by
    by_contra hh
    obtain ⟨e1, e2⟩ := not_or.1 hh
    rw [not_not] at e1 e2
    subst e1; subst e2
    obtain ⟨t, ht, hmem⟩ := hend₂
    refine (hup 0 (by norm_num) t ht).2 ?_
    simpa using hmem
  have hkept : ∀ x ∈ Icc (-3 : ℝ) 0, ∀ s ∈ Icc (-1 : ℝ) 1,
      a₂ j₁ (endFlip η₁ (1 + c₁ * x, s)) = φ (squashShift 1 0 !₂[x, 0, 1 + s / 4]) := by
    intro x hx s hs
    obtain ⟨e, hn⟩ := hup x hx s hs
    have hm : ((1 + c₁ * x, s) : ℝ × ℝ) ∈ bandRect :=
      ⟨⟨by nlinarith [hx.1, hc₁.1, hc₁.2], by nlinarith [hx.2, hc₁.1]⟩, hs⟩
    rw [hkeep j₁ _ (mapsTo_endFlip _ hm) ?_ hn, e]
    by_cases hj : j₁ = j₂
    · have hη : η₁ ≠ η₂ := hne.resolve_left (not_not.2 hj)
      refine Or.inr ?_
      revert hη
      cases η₁ <;> cases η₂ <;> simp [endFlip] <;> nlinarith [hx.1, hc₁.1, hc₁.2]
    · exact Or.inl hj
  -- the arcs read from the right ends
  classical
  set r : Fin m → Bool := fun i => if i = j₁ then η₁ else !η₂ with hr
  have hr₁ : r j₁ = η₁ := if_pos rfl
  have hr₂ : r j₂ = !η₂ := by
    by_cases hj : j₂ = j₁
    · have hη : η₁ ≠ η₂ := hne.resolve_left (not_not.2 hj.symm)
      simp only [hr, if_pos hj]
      exact Bool.eq_not.2 hη
    · simp [hr, hj]
  refine ⟨n, m, c, fun i => a₂ i ∘ endFlip (r i), j₁, j₂, c₁, c₂, ?_, hP₂.comp_endFlip r,
    isOrientedBall_comp_squashShift hφ.isOrientedBall hφ.injective one_pos,
    fun p _ => hφ.comp_squash.mem_iff p, ?_, ?_, hc₁, hc₂, fun x hx s hs => ?_,
    fun x hx s hs => ?_⟩
  · rw [bandSystemSet_comp_endFlip, hset₂, hset₁, hL]
  · have e : squashShift 1 0 (0 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 0] := by
      ext i
      fin_cases i <;> simp [squashShift]
    simpa [e] using hφ.fst_axis 0
  · rw [bandSystemSet_comp_endFlip, hset₂]
    exact inter_squash hφ.injective hset
  · rw [comp_apply, hr₁]
    exact hkept x hx s hs
  · have h2 := hg₂ (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ s hs
    rw [comp_apply] at h2 ⊢
    have e : endFlip (r j₂) (c₂ * x, s) = endFlip η₂ (1 + c₂ * -x, s) := by
      rw [hr₂]
      cases η₂ <;> simp [endFlip]
      ring
    rw [e, h2]
    show φ _ = φ _
    refine congrArg φ ?_
    ext i
    fin_cases i <;> simp [squashShift, squashLine_neg, halfTurnAxis]

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- **The joined set in the squashed ball.**  A band which is straight outside the middle square,
and keeps it in the square of half-side `3 / 2`, gives one joined set in both balls. -/
theorem join_squash_eq (hφ : Injective φ) {X : Set (Sbar × ℝ)}
    (hset : X ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall))
    {W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hW : IsInnerBand standardBall W)
    (hmid : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, |W p 0| ≤ 3 / 2 ∧ |W p 1| ≤ 3 / 2) :
    X \ φ '' standardBall ∪ φ '' (W '' (Icc (-3) 3 ×ˢ Icc (-1) 1)) =
      (X \ (fun p => φ (squashShift 1 0 p)) '' standardBall) ∪
        (fun p => φ (squashShift 1 0 p)) '' (W '' (Icc (-3) 3 ×ˢ Icc (-1) 1)) := by
  set R : Set (ℝ × ℝ) := Icc (-3) 3 ×ˢ Icc (-1) 1
  have hball : ∀ p ∈ standardBall, squashShift 1 0 p ∈ standardBall := fun p hp =>
    squashShift_mem_standardBall (by simpa using hp 2)
  have h1 : squashLine 1 = 1 := squashLine_of_abs_le (by norm_num)
  have hm1 : squashLine (-1) = -1 := squashLine_of_abs_le (by norm_num)
  have hh3 : 3 / 2 ≤ squashLine 3 := by
    have h := squashLine_strictMono.monotone (show (3 : ℝ) / 2 ≤ 3 by norm_num)
    rwa [squashLine_of_abs_le (by norm_num)] at h
  -- the squash moves the band along itself
  have hsq : ∀ p ∈ R, squashShift 1 0 (W p) = W (squashLine p.1, p.2) ∧
      ((squashLine p.1, p.2) : ℝ × ℝ) ∈ R := by
    rintro ⟨x, s⟩ hp
    have hx3 := abs_le.1 ((abs_squashLine_lt x).le.trans (show (2 : ℝ) ≤ 3 by norm_num))
    refine ⟨?_, hx3, hp.2⟩
    rcases le_total x (-1) with hx | hx
    · have hx' : squashLine x ≤ -1 := hm1 ▸ squashLine_strictMono.monotone hx
      rw [hW.apply_of_le x s hx, hW.apply_of_le _ s hx']
      ext i
      fin_cases i <;> simp [squashShift]
    rcases le_total 1 x with hx' | hx'
    · have hx'' : 1 ≤ squashLine x := h1 ▸ squashLine_strictMono.monotone hx'
      rw [hW.apply_of_ge x s hx', hW.apply_of_ge _ s hx'']
      ext i
      fin_cases i <;> simp [squashShift]
    · obtain ⟨e0, e1⟩ := hmid (x, s) ⟨⟨hx, hx'⟩, hp.2⟩
      rw [squashShift_of_le e0 e1]
      simp only
      rw [squashLine_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
  -- what lies outside the squashed ball
  have hout : ∀ p ∈ R, W p ∉ squashShift 1 0 '' standardBall → squashLine 3 < |p.1| := by
    rintro ⟨x, s⟩ hp hn
    by_contra hle
    obtain ⟨hl, hr⟩ := abs_le.1 (not_lt.1 hle)
    simp only at hl hr
    obtain ⟨x', hx', rfl⟩ : x ∈ squashLine '' Icc (-3) 3 :=
      intermediate_value_Icc (by norm_num) contDiff_squashLine.continuous.continuousOn
        ⟨by rw [squashLine_neg]; exact hl, hr⟩
    have hp' : ((x', s) : ℝ × ℝ) ∈ R := ⟨hx', hp.2⟩
    exact hn ⟨W (x', s), (hW.mem _ hp').2, (hsq _ hp').1⟩
  have himg : ∀ p ∈ R, φ (W p) ∈ φ '' standardBall := fun p hp =>
    mem_image_of_mem φ (hW.mem p hp).2
  ext y
  constructor
  · rintro (⟨hyX, hy⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · exact Or.inl ⟨hyX, fun ⟨q, hq, e⟩ => hy ⟨_, hball q hq, e⟩⟩
    · by_cases hmem : W p ∈ squashShift 1 0 '' standardBall
      · obtain ⟨q, hq, e⟩ := hmem
        refine Or.inr ?_
        rcases lt_or_ge (squashLine 3) |p.1| with hlt | hle
        · exfalso
          have hq0 : |squashShift 1 0 q 0| ≤ squashLine 3 := by
            rw [squashShift_apply_zero, one_mul, abs_le, ← squashLine_neg]
            exact ⟨squashLine_strictMono.monotone (abs_le.1 (hq 0)).1,
              squashLine_strictMono.monotone (abs_le.1 (hq 0)).2⟩
          rw [e] at hq0
          rcases lt_abs.1 hlt with h | h
          · have hWp : W p = !₂[p.1, 0, -1 + p.2 / 4] := hW.apply_of_ge p.1 p.2 (by linarith)
            rw [hWp] at hq0
            simp at hq0
            linarith [(abs_le.1 hq0).2]
          · have hWp : W p = !₂[p.1, 0, 1 + p.2 / 4] := hW.apply_of_le p.1 p.2 (by linarith)
            rw [hWp] at hq0
            simp at hq0
            linarith [(abs_le.1 hq0).1]
        · obtain ⟨hl, hr⟩ := abs_le.1 hle
          obtain ⟨x', hx', hxe⟩ : p.1 ∈ squashLine '' Icc (-3) 3 :=
            intermediate_value_Icc (by norm_num) contDiff_squashLine.continuous.continuousOn
              ⟨by rw [squashLine_neg]; exact hl, hr⟩
          have hp' : ((x', p.2) : ℝ × ℝ) ∈ R := ⟨hx', hp.2⟩
          exact ⟨W (x', p.2), mem_image_of_mem W hp', congrArg φ (by rw [(hsq _ hp').1, hxe])⟩
      · refine Or.inl ⟨(hset.symm.subset (mem_image_of_mem φ ⟨?_, (hW.mem p hp).2⟩)).1,
          fun ⟨q, hq, e⟩ => hmem ⟨q, hq, hφ e⟩⟩
        obtain ⟨hs1, hs2⟩ := hp.2
        rcases lt_abs.1 (hout p hp hmem) with h | h
        · rw [show W p = !₂[p.1, 0, -1 + p.2 / 4] from hW.apply_of_ge p.1 p.2 (by linarith)]
          exact Or.inr ⟨rfl, by simp; linarith, by simp [abs_le]; constructor <;> linarith⟩
        · rw [show W p = !₂[p.1, 0, 1 + p.2 / 4] from hW.apply_of_le p.1 p.2 (by linarith)]
          exact Or.inl ⟨rfl, by simp; linarith, by simp [abs_le]; constructor <;> linarith⟩
  · rintro (⟨hyX, hy⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · by_cases hb : y ∈ φ '' standardBall
      · refine Or.inr ?_
        obtain ⟨q, ⟨hq, hqB⟩, rfl⟩ := hset.subset ⟨hyX, hb⟩
        have h0 := abs_le.1 (hqB 0)
        have hn : ¬|q 0| ≤ 3 / 2 := fun hle => hy ⟨q, hqB, congrArg φ (squashShift_of_le hle (by
          rcases hq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> norm_num))⟩
        rcases hq with ⟨hy0, hx0, hz⟩ | ⟨hy0, hx0, hz⟩ <;> obtain ⟨hz1, hz2⟩ := abs_le.1 hz
        · have hx : q 0 ≤ -1 := by
            rw [abs_of_nonpos hx0] at hn
            linarith
          refine mem_image_of_mem φ ⟨(q 0, 4 * (q 2 - 1)),
            ⟨h0, ⟨by linarith, by linarith⟩⟩, ?_⟩
          rw [hW.apply_of_le _ _ hx]
          ext i
          fin_cases i <;> simp [hy0]
        · have hx : 1 ≤ q 0 := by
            rw [abs_of_nonneg hx0] at hn
            linarith
          refine mem_image_of_mem φ ⟨(q 0, 4 * (q 2 + 1)),
            ⟨h0, ⟨by linarith, by linarith⟩⟩, ?_⟩
          rw [hW.apply_of_ge _ _ hx]
          ext i
          fin_cases i <;> simp [hy0]
      · exact Or.inl ⟨hyX, hb⟩
    · refine Or.inr ?_
      simp only [(hsq p hp).1]
      exact mem_image_of_mem φ ⟨_, (hsq p hp).2, rfl⟩

end Skein.RogerYang.Quantum

end
