import Canon.Lemmas.Links3.Proofs.Skein.Tangles.StandingPictures
import Canon.Lemmas.Skein.BigonStrip.Sign

/-!
# Parametrised skein triples whose ribbons stand upright

The members of a skein triple of stated tangles have parametrisations which run along each other
outside the ball of the triple; in the ball, their transversals are the standing segments of the
standard pictures, all run through upwards.

## Main result

* `Published3.Links.Tangles.exists_standing_of_isSkeinTriple`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Tangles

open Skein Skein.KRel Skein.Bigon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The members of a skein triple** have parametrisations with the same ends which run along each
other outside a ball, and whose transversals are in the ball the standing segments of the standard
pictures, run through upwards. -/
theorem exists_standing_of_isSkeinTriple [T2Space S] {o : Manifold.Orientation I S}
    {T : Fin 3 → StatedSurfaceTangle I S} (h : StatedTangle.IsSkeinTriple o (T 0) (T 1) (T 2)) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (n m : Fin 3 → ℕ)
      (c : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ) (a : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ)
      (σ : ∀ k, Fin (m k) → Bool → ℤˣ) (hc : ∀ k, IsTangleParam I (I.boundary S) (c k) (a k)),
      IsOrientedBall (thickenedOrientation o) φ ∧
      (∀ k, T k = StatedTangle.ofParam (hc k) (σ k)) ∧
      (∀ k, bandSystemSet (c k) (a k) ∩ φ '' standardBall = φ '' (stdRibbon k ∩ standardBall)) ∧
      (∀ k, bandSystemSet (c 0) (a 0) \ φ '' standardBall =
        bandSystemSet (c k) (a k) \ φ '' standardBall) ∧
      (∀ k, bandEnds (a 0) (σ 0) = bandEnds (a k) (σ k)) ∧
      (∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
        core (c k) (a k) x s ∉ φ '' standardBall →
        (core (c k) (a k) x s).1 ∉ I.boundary S → RunsAlongAt (c k) (a k) (c l) (a l) x s) ∧
      ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim (c k) (a k) x (s, t) ∈ φ '' standardBall →
        ∃ q, (∀ t ∈ Icc (-1 : ℝ) 1, standAt q t ∈ stdRibbon k ∩ standardBall) ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t) = φ (standAt q t) := by
  obtain ⟨φ, hφ, hpar, hp, hA, hB, houtA, houtB, heA, heB⟩ := h
  obtain ⟨n, m, c, a, σ, hc, h0, h1, h2, -, -, htr, hrun, e, he, hst⟩ :=
    StatedTangle.exists_param_runsAlong_standing_of_isSkeinTriple hφ hpar hp hA hB houtA houtB
      heA heB
  have hT : ∀ k, T k = StatedTangle.ofParam (hc k) (σ k) := by
    intro k
    fin_cases k
    exacts [h0, h1, h2]
  have hset : ∀ k, bandSystemSet (c k) (a k) ∩ φ '' standardBall =
      φ '' (stdRibbon k ∩ standardBall) := by
    intro k
    have : (T k).1.1 ∩ φ '' standardBall = φ '' (stdRibbon k ∩ standardBall) := by
      fin_cases k
      exacts [hp, hA, hB]
    rwa [hT] at this
  have hout : ∀ k, bandSystemSet (c 0) (a 0) \ φ '' standardBall =
      bandSystemSet (c k) (a k) \ φ '' standardBall := by
    intro k
    have : (T 0).1.1 \ φ '' standardBall = (T k).1.1 \ φ '' standardBall := by
      fin_cases k
      exacts [rfl, houtA, houtB]
    rwa [hT, hT] at this
  have hends : ∀ k, bandEnds (a 0) (σ 0) = bandEnds (a k) (σ k) := by
    intro k
    have : (T 0).1.2 = (T k).1.2 := by
      fin_cases k
      exacts [rfl, heA, heB]
    rwa [hT, hT] at this
  -- the transversals which meet the ball
  have i0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have key : ∀ {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {k : Fin 3} {x s}
      {q : EuclideanSpace ℝ (Fin 3)}, IsOrientedBall (thickenedOrientation o) ψ →
      bandSystemSet (c k) (a k) ∩ ψ '' standardBall = ψ '' (stdRibbon k ∩ standardBall) →
      s ∈ coreDom (n := n k) (m := m k) x → q ∈ standardBall →
      (∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t) ∈ ψ '' standardBall) →
      (∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t) = ψ (standAt q t)) →
      ∀ t ∈ Icc (-1 : ℝ) 1, standAt q t ∈ stdRibbon k ∩ standardBall := by
    intro ψ k x s q hψ hs hx hq hb hst t ht
    have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, standAt q t ∈ standardBall → standAt q t ∈ stdRibbon k := by
      intro t ht hq
      obtain ⟨p, hp, e⟩ := hs.subset ⟨RibbonSurgery.elim_mem_bandSystemSet hx ht, hb t ht⟩
      rw [← hψ.2.2 hp.2 hq (e.trans (hst t ht))]
      exact hp.1
    have h2 := abs_le.1 (abs_le_of_mem_stdRibbon (hmem 0 i0 (by rwa [standAt_zero])))
    rw [standAt_zero] at h2
    have hball : standAt q t ∈ standardBall := by
      intro i
      fin_cases i
      · exact hq 0
      · exact hq 1
      · refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [Fin.reduceFinMk, standAt_apply_two] <;>
          linarith [ht.1, ht.2]
    exact ⟨hmem t ht hball, hball⟩
  have hcore : ∀ {k : Fin 3} {x s}, core (c k) (a k) x s = Sum.elim (c k) (a k) x (s, 0) := by
    rintro k (i | j) s <;> rfl
  rcases (abs_eq zero_le_one).1 he with rfl | rfl
  · refine ⟨φ, n, m, c, a, σ, hc, hφ, hT, hset, hout, hends, hrun, fun k x s hs t ht hb => ?_⟩
    have hb' := htr k x s hs t ht hb
    obtain ⟨q, hq, -, hqt⟩ := hst k x s hs (hcore ▸ hb' 0 i0)
    have e : ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t) = φ (standAt q t) :=
      fun t ht => by rw [hqt t ht, one_mul, standAt]
    exact ⟨q, key hφ (hset k) hs hq hb' e, e⟩
  · have hball : (φ ∘ KCF.crossingSwap) '' standardBall = φ '' standardBall := by
      rw [image_comp, KCF.image_crossingSwap_standardBall]
    have hφ' : IsOrientedBall (thickenedOrientation o) (φ ∘ KCF.crossingSwap) :=
      hφ.comp_euclidean KCF.isOrientedBall_crossingSwap KCF.image_crossingSwap_standardBall.subset
    have hset' : ∀ k, bandSystemSet (c k) (a k) ∩ (φ ∘ KCF.crossingSwap) '' standardBall =
        (φ ∘ KCF.crossingSwap) '' (stdRibbon k ∩ standardBall) := fun k => by
      rw [hball, image_comp, image_crossingSwap_stdRibbon_inter]
      exact hset k
    refine ⟨φ ∘ KCF.crossingSwap, n, m, c, a, σ, hc, hφ', hT, hset', by rwa [hball], hends,
      by rwa [hball], fun k x s hs t ht hb => ?_⟩
    rw [hball] at hb
    have hb' := htr k x s hs t ht hb
    obtain ⟨q, hq, -, hqt⟩ := hst k x s hs (hcore ▸ hb' 0 i0)
    have e : ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t) =
        (φ ∘ KCF.crossingSwap) (standAt (KCF.crossingSwap q) t) := fun t ht => by
      rw [hqt t ht, Function.comp_apply]
      congr 1
      ext i
      fin_cases i
      · simp [KCF.crossingSwap]
      · simp [KCF.crossingSwap]
      · simp [KCF.crossingSwap]
        ring
    exact ⟨_, key hφ' (hset' k) hs (KCF.crossingSwap_mem_standardBall hq) (by rwa [hball]) e, e⟩

end Published3.Links.Tangles
