/-
A crossing away from a top pair of ends, resolved there.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Resolutions
import Canon.Lemmas.Skein.Wall.TripleParam

/-!
# A crossing and a top pair

Let a crossing lie in a ball off the punctures and let two ends meet at a puncture.  A motion
fixing the ball makes the two highest ends standard strands of a puncture ball disjoint from it.
Resolved there, the crossing and its two smoothings give two crossing triples with an arc less,
so the three combinations of resolutions satisfy the crossing relation of smaller degree.

## Main result

* `Skein.RogerYang.Quantum.exists_crossing_resolutions`.
-/

open scoped Manifold ContDiff
open Set Function Skein.RibbonSurgery Skein.RogerYang.Straighten Skein.RogerYang.Merge

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R]

/-- Two sets that differ inside `K` only, changed alike inside a set `B` disjoint from `K`, still
differ inside `K` only, as before. -/
theorem inter_eq_and_sdiff_eq {α : Type*} {B K P A L L' : Set α} (hd : Disjoint B K)
    (hP : L \ B = P \ B) (hA : L' \ B = A \ B) (hin : P ∩ B = A ∩ B) (hK : L \ K = L' \ K) :
    P ∩ K = L ∩ K ∧ A ∩ K = L' ∩ K ∧ P \ K = A \ K := by
  simp only [Set.ext_iff, mem_sdiff, mem_inter_iff] at *
  have h5 := disjoint_left.1 hd
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
  all_goals
    have := hP y
    have := hA y
    have := hin y
    have := hK y
    have := @h5 y
    grind

variable {v : Sbar} {φ ψ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
  {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A strip of arcs read from other ends is a strip. -/
theorem isArcCrossStrip_comp_endFlip (f : Fin m → Bool) (h : IsArcCrossStrip a ψ σ) :
    IsArcCrossStrip (fun k => a k ∘ endFlip (f k)) ψ σ := by
  obtain ⟨j, t₀, w, e, hw, he, hσ⟩ := h
  cases hf : f j
  · exact ⟨j, t₀, w, e, hw, he, fun t ht s hs => by simpa [hf, endFlip] using hσ t ht s hs⟩
  · refine ⟨j, 1 - t₀, -w, e, neg_ne_zero.2 hw, he, fun t ht s hs => ?_⟩
    obtain ⟨h0, h1, h2⟩ := hσ t ht s hs
    refine ⟨by linarith, by linarith, ?_⟩
    simp only [comp_apply]
    simp only [hf, endFlip]
    rw [show 1 - (1 - t₀ + -w * t) = t₀ + w * t by ring]
    exact h2

/-- The ribbons of a crossing lie in the standard ball. -/
theorem ribbon_mem_standardBall {x s : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    overRibbon (x, s) ∈ standardBall ∧ underRibbon (x, s) ∈ standardBall := by
  have h0 := Real.smoothTransition.nonneg (1 - x * x)
  have h1 := Real.smoothTransition.le_one (1 - x * x)
  constructor <;> intro k <;> fin_cases k <;>
    simp [overRibbon, underRibbon, hill, abs_le] <;> constructor <;>
      linarith [hx.1, hx.2, hs.1, hs.2]

/-- **A crossing resolved at a pair of strands away from it** is a crossing. -/
theorem isCrossingTriple_of_resolution (hψ : IsOrientedBall (thickenedOrientation o) ψ)
    (hoff : ∀ p ∈ standardBall, (ψ p).1 ∉ V) {j₁ j₂ : Fin m} {c₁ c₂ : ℝ}
    (hsp : IsStrandPair o V v φ c a j₁ j₂ c₁ c₂)
    (hd : Disjoint (φ '' standardBall) (ψ '' standardBall))
    (hover : IsCrossStrip c ψ overRibbon ∨ IsArcCrossStrip a ψ overRibbon)
    (hunder : IsCrossStrip c ψ underRibbon ∨ IsArcCrossStrip a ψ underRibbon)
    {L LA LB : Link V} (hL : L.1 = bandSystemSet c a)
    (hball : L.1 ∩ ψ '' standardBall = ψ '' (ribbonCrossing ∩ standardBall))
    (hA : LA.1 ∩ ψ '' standardBall = ψ '' (ribbonASmoothing ∩ standardBall))
    (hB : LB.1 ∩ ψ '' standardBall = ψ '' (ribbonBSmoothing ∩ standardBall))
    (hdA : L.1 \ ψ '' standardBall = LA.1 \ ψ '' standardBall)
    (hdB : L.1 \ ψ '' standardBall = LB.1 \ ψ '' standardBall) {e : ℝ} (he : |e| = 1)
    {P A B : Link V}
    (hP : P.1 ∩ φ '' standardBall = φ '' (punctureResolution e ∩ standardBall))
    (hA' : A.1 ∩ φ '' standardBall = φ '' (punctureResolution e ∩ standardBall))
    (hB' : B.1 ∩ φ '' standardBall = φ '' (punctureResolution e ∩ standardBall))
    (hdP : L.1 \ φ '' standardBall = P.1 \ φ '' standardBall)
    (hdA' : LA.1 \ φ '' standardBall = A.1 \ φ '' standardBall)
    (hdB' : LB.1 \ φ '' standardBall = B.1 \ φ '' standardBall) :
    IsCrossingTriple o P A B := by
  obtain ⟨eP, eA, eAd⟩ := inter_eq_and_sdiff_eq hd hdP hdA' (hP.trans hA'.symm) hdA
  obtain ⟨-, eB, eBd⟩ := inter_eq_and_sdiff_eq hd hdP hdB' (hP.trans hB'.symm) hdB
  obtain ⟨n', m', c', a', hP', -, hset, hstrip⟩ :=
    hsp.exists_isLinkParam_band (isInnerBand_resBand he)
  have key : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, σ (t, s) ∈ standardBall) →
      (IsCrossStrip c ψ σ ∨ IsArcCrossStrip a ψ σ) →
        IsCrossStrip c' ψ σ ∨ IsArcCrossStrip a' ψ σ := by
    intro σ hσb hσ
    rcases hσ with ⟨i, t₀, w, ε, hw, hε, hi⟩ | ⟨j, t₀, w, ε, hw, hε, hj⟩
    · obtain ⟨k, t₁, w₁, hw₁, hk⟩ := hstrip ψ σ ε hε (Or.inl ⟨i, t₀, w, hw, hi⟩)
      exact isCrossStrip_or_of_strip hw₁ hε hk
    · obtain ⟨k, t₁, w₁, hw₁, hk⟩ := hstrip ψ σ ε hε (Or.inr (Or.inr ⟨j, t₀, w, hw,
        fun t ht s hs => ⟨⟨(hj t ht s hs).1, (hj t ht s hs).2.1⟩, (hj t ht s hs).2.2,
          disjoint_right.1 hd (mem_image_of_mem ψ (hσb t ht s hs))⟩⟩))
      exact isCrossStrip_or_of_strip hw₁ hε hk
  refine ⟨ψ, hψ, hoff, ⟨n', m', c', a', hP', ?_,
    key _ (fun t ht s hs => (ribbon_mem_standardBall ht hs).1) hover,
    key _ (fun t ht s hs => (ribbon_mem_standardBall ht hs).2) hunder⟩,
    eP.trans hball, eA.trans hA, eB.trans hB, eAd, eBd⟩
  rw [hset, ← punctureResolution_inter_standardBall he, ← hL, hdP, ← hP, sdiff_union_inter]

/-- **A crossing and a top pair.**  Where two ends meet, a crossing triple has top resolutions
whose combination lies in the span of the relations of smaller degree. -/
theorem exists_crossing_resolutions (hV : V.Finite) (s : Rˣ) (u : V → Rˣ) (v : V)
    {Lp LA LB : Link V} (h : IsCrossingTriple o Lp LA LB) (hv : 1 < endsIn Lp {v.1}) {N : ℕ}
    (hN : HasArcsBelow (N + 2) Lp) :
    ∃ Pl Pr Al Ar Bl Br, IsTopResolution o v.1 Lp Pl Pr ∧ IsTopResolution o v.1 LA Al Ar ∧
      IsTopResolution o v.1 LB Bl Br ∧
      resolution s Pl Pr - ((s ^ 2 : Rˣ) : R) • resolution s Al Ar -
          ((s⁻¹ ^ 2 : Rˣ) : R) • resolution s Bl Br ∈
        Submodule.span R (relatorsBelow o R s u (N + 1)) := by
  obtain ⟨ψ, hψ, hoff, ⟨n, m, c, a, hP, hL, hover, hunder⟩, hball, hA, hB, hdA, hdB⟩ := h
  obtain ⟨q, q', hne, hq, hq'⟩ : ∃ q q' : Fin m × Bool, q ≠ q' ∧
      endPoint (a q.1) q.2 = v.1 ∧ endPoint (a q'.1) q'.2 = v.1 := by
    rw [endsIn_eq hP hL (singleton_subset_iff.2 v.2)] at hv
    obtain ⟨k, k', hne⟩ := (Finite.one_lt_card_iff_nontrivial.1 hv).exists_pair_ne
    exact ⟨k.1, k'.1, fun e => hne (Subtype.ext e), k.2, k'.2⟩
  set K := ψ '' standardBall
  have hK : IsCompact K :=
    (isCompact_centredCube (r := 3) (by norm_num)).image hψ.1.continuous
  have hKv : ∀ y, (v.1, y) ∉ K := fun y ⟨p, hp, e⟩ => hoff p hp (by rw [e]; exact v.2)
  obtain ⟨Ξ, L', Pl, Pr, φ, hΞ, hfix, hL', hφ, hd, htop, ⟨e1, e2, e3, e4, e5⟩, -, -,
    f, j₁, j₂, c₁, c₂, hsp⟩ := exists_topTriple o hV v.2 hP hL hne hq hq' hK hKv
  have hinj : Injective (Ξ 1) := (Ξ 1).injective
  have hKimg : Ξ 1 '' K = K := (image_congr fun x hx => hfix 1 x hx).trans (image_id' K)
  have hin : ∀ X : Set (Sbar × ℝ), Ξ 1 '' X ∩ K = Ξ 1 '' (X ∩ K) ∧
      Ξ 1 '' X \ K = Ξ 1 '' (X \ K) := fun X => by
    rw [image_inter hinj, image_sdiff hinj, hKimg]
    exact ⟨rfl, rfl⟩
  have hfixK : ∀ S ⊆ K, Ξ 1 '' S = S := fun S hS =>
    (image_congr fun x hx => hfix 1 x (hS hx)).trans (image_id' S)
  -- the moved smoothings
  have hmove : ∀ {X : Link V} {P : Set (EuclideanSpace ℝ (Fin 3))},
      X.1 ∩ K = ψ '' (P ∩ standardBall) → Lp.1 \ K = X.1 \ K →
      ∃ (X' Xl Xr : Link V), LinkClass.mk X' = LinkClass.mk X ∧
        IsBallTriple o v.1 φ X' Xl Xr ∧ IsTop v.1 φ X' ∧
        X'.1 ∩ K = ψ '' (P ∩ standardBall) ∧ L'.1 \ K = X'.1 \ K := by
    intro X P hX hdX
    obtain ⟨X', hX', hmk, -⟩ := hΞ.exists_link X
    have hdiff : L'.1 \ K = X'.1 \ K := by rw [hL', hX', (hin _).2, (hin _).2, hdX]
    have hstr : X'.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall) := by
      rw [← e1]
      ext y
      have h1 := Set.ext_iff.1 hdiff y
      have h5 : y ∈ φ '' standardBall → y ∉ K := fun h => disjoint_left.1 hd h
      simp only [mem_sdiff, mem_inter_iff] at *
      tauto
    obtain ⟨Xl, Xr, hT⟩ := exists_isBallTriple hV hφ hstr
    refine ⟨X', Xl, Xr, hmk.symm, hT, fun y hy => htop y ?_, ?_, hdiff⟩
    · exact (hdiff.symm.subset ⟨hy, hKv y⟩).1
    · rw [hX', (hin _).1, hX, hfixK _ (image_mono inter_subset_right)]
  obtain ⟨LA', Al, Ar, hmA, ⟨-, a1, a2, a3, a4, a5⟩, htA, hA', hdA'⟩ := hmove hA hdA
  obtain ⟨LB', Bl, Br, hmB, ⟨-, b1, b2, b3, b4, b5⟩, htB, hB', hdB'⟩ := hmove hB hdB
  obtain ⟨L'', hL'', hmk, -⟩ := hΞ.exists_link Lp
  obtain rfl : L'' = L' := Subtype.ext (hL''.trans hL'.symm)
  have hset : L''.1 = bandSystemSet (fun i => Ξ 1 ∘ c i)
      (fun k => (Ξ 1 ∘ a k) ∘ endFlip (f k)) := by
    rw [bandSystemSet_comp_endFlip, TangleStack.bandSystemSet_comp, hL', hL]
  have hball' : L''.1 ∩ K = ψ '' (ribbonCrossing ∩ standardBall) := by
    rw [hL', (hin _).1, hball, hfixK _ (image_mono inter_subset_right)]
  -- the strips of the moved crossing
  have hstrip : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ r ∈ Icc (-1 : ℝ) 1, σ (t, r) ∈ standardBall) →
      (IsCrossStrip c ψ σ ∨ IsArcCrossStrip a ψ σ) →
        IsCrossStrip (fun i => Ξ 1 ∘ c i) ψ σ ∨
          IsArcCrossStrip (fun k => Ξ 1 ∘ a k ∘ endFlip (f k)) ψ σ := by
    intro σ hσb hσ
    have hfixσ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ r ∈ Icc (-1 : ℝ) 1, Ξ 1 (ψ (σ (t, r))) = ψ (σ (t, r)) :=
      fun t ht r hr => hfix 1 _ (mem_image_of_mem ψ (hσb t ht r hr))
    rcases hσ with ⟨i, t₀, w, ε, hw, hε, hi⟩ | ⟨j, t₀, w, ε, hw, hε, hj⟩
    · exact Or.inl ⟨i, t₀, w, ε, hw, hε, fun t ht r hr => by
        simp only [comp_apply]
        rw [hi t ht r hr, hfixσ t ht r hr]⟩
    · exact Or.inr (isArcCrossStrip_comp_endFlip (a := fun k => Ξ 1 ∘ a k) f
        ⟨j, t₀, w, ε, hw, hε, fun t ht r hr => ⟨(hj t ht r hr).1, (hj t ht r hr).2.1, by
          simp only [comp_apply]
          rw [(hj t ht r hr).2.2, hfixσ t ht r hr]⟩⟩)
  have hover' := hstrip _ (fun t ht r hr => (ribbon_mem_standardBall ht hr).1) hover
  have hunder' := hstrip _ (fun t ht r hr => (ribbon_mem_standardBall ht hr).2) hunder
  have htl : IsCrossingTriple o Pl Al Bl := isCrossingTriple_of_resolution hψ hoff hsp hd hover'
    hunder' hset hball' hA' hB' hdA' hdB' abs_one e2 a2 b2 e4 a4 b4
  have htr : IsCrossingTriple o Pr Ar Br := isCrossingTriple_of_resolution hψ hoff hsp hd hover'
    hunder' hset hball' hA' hB' hdA' hdB' (by simp) e3 a3 b3 e5 a5 b5
  have hT : IsTopResolution o v.1 Lp Pl Pr :=
    ⟨φ, L'', hmk.symm, ⟨hφ, e1, e2, e3, e4, e5⟩, htop⟩
  refine ⟨Pl, Pr, Al, Ar, Bl, Br, hT, ?_, ?_, ?_⟩
  · exact ⟨φ, LA', hmA, ⟨hφ, a1, a2, a3, a4, a5⟩, htA⟩
  · exact ⟨φ, LB', hmB, ⟨hφ, b1, b2, b3, b4, b5⟩, htB⟩
  obtain ⟨hl, hr⟩ := hT.hasArcsBelow hN
  have hrel : ∀ {P A B : Link V}, IsCrossingTriple o P A B → HasArcsBelow (N + 1) P →
      Finsupp.single (LinkClass.mk P) (1 : R) -
          ((s ^ 2 : Rˣ) : R) • Finsupp.single (LinkClass.mk A) 1 -
          ((s⁻¹ ^ 2 : Rˣ) : R) • Finsupp.single (LinkClass.mk B) 1 ∈
        Submodule.span R (relatorsBelow o R s u (N + 1)) := fun {P A B} hT' hP' =>
    Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨P, A, B, hT', hP', rfl⟩)))
  convert Submodule.add_mem _ (Submodule.smul_mem _ (s : R) (hrel htl hl))
    (Submodule.smul_mem _ ((s⁻¹ : Rˣ) : R) (hrel htr hr)) using 1
  simp only [resolution]
  module

end Skein.RogerYang.Quantum
