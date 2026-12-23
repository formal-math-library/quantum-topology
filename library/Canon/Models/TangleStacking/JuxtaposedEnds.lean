import Canon.Models.TangleStacking.JuxtaposedRow

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A labelled point of a tangle assembled from moved flags of `T₀` (and other flags), whose
constant flag is a moved flag of `T₀`, is a moved point of `T₀`. -/
theorem exists_of_const_mem_image {T₀ : RibbonTangle Lab} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {p : ℝ × ℝ × ℝ} {l : Lab} (hq : ((fun _ : I => p), l) ∈ flagMap m '' ⋃ c, T₀.flagsOf c) :
    ∃ x₀, p = m (T₀.toFun x₀) ∧ l = T₀.label (compOf x₀) := by
  obtain ⟨q₀, hq₀, e⟩ := hq
  obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq₀
  refine ⟨γ 0, (congrFun (congrArg Prod.fst e) 0).symm, ?_⟩
  rw [compOf_of_mem_forwardPaths hγ 0]
  exact (congrArg Prod.snd e).symm

/-- Every point of a juxtaposition is a placed point of one of the two factors. -/
theorem juxt_point_cases {A B AB : RibbonTangle Lab} {f₁ f₂ : ℝ × ℝ → ℝ}
    (hAB : AB.IsAssembledFrom ((flagMap (fun p => (f₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A.flagsOf c) ∪ (flagMap (fun p => (f₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B.flagsOf c)))
    (z : (Fin AB.bands × I × I) ⊕ (Fin AB.annuli × Circle × I)) :
    (∃ x, AB.toFun z = (f₁ ((A.toFun x).1, (A.toFun x).2.2), (A.toFun x).2.1, (A.toFun x).2.2))
      ∨ ∃ x, AB.toFun z =
        (f₂ ((B.toFun x).1, (B.toFun x).2.2), (B.toFun x).2.1, (B.toFun x).2.2) := by
  rcases const_mem_of_isAssembledFrom hAB z with h | h
  · obtain ⟨x, hx, -⟩ := exists_of_const_mem_image h
    exact Or.inl ⟨x, hx⟩
  · obtain ⟨x, hx, -⟩ := exists_of_const_mem_image h
    exact Or.inr ⟨x, hx⟩

/-- At a height `h` where `A`, `B` and `A ⊗ B` are rows of `nA`, `nB` and `nA + nB` end segments,
the map of `A` keeps each segment and the map of `B` carries segment `k` onto segment `nA + k`,
fixing the endpoints. -/
theorem juxt_row_at {A B AB : RibbonTangle Lab} {f₁ f₂ : ℝ × ℝ → ℝ} {g : C(ℝ, ℝ)}
    (hf₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁) (hf₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂)
    (hp₁ : ∀ p, 0 < fderiv ℝ f₁ p (1, 0)) (hp₂ : ∀ p, 0 < fderiv ℝ f₂ p (1, 0))
    (hs₁ : ∀ x, f₁ ((A.toFun x).1, (A.toFun x).2.2) < g (A.toFun x).2.2)
    (hs₂ : ∀ x, g (B.toFun x).2.2 < f₂ ((B.toFun x).1, (B.toFun x).2.2))
    (hAB : AB.IsAssembledFrom ((flagMap (fun p => (f₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A.flagsOf c) ∪ (flagMap (fun p => (f₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B.flagsOf c)))
    {nA nB : ℕ} {h : ℝ}
    (hArow : ∀ x, (A.toFun x).2.2 = h → InRow nA (A.toFun x).1 ∧ (A.toFun x).2.1 = 0)
    (hBrow : ∀ x, (B.toFun x).2.2 = h → InRow nB (B.toFun x).1 ∧ (B.toFun x).2.1 = 0)
    (hABrow : ∀ z, (AB.toFun z).2.2 = h → InRow (nA + nB) (AB.toFun z).1)
    (hAex : ∀ (k : Fin nA) (x₁ : ℝ), InSeg k x₁ → ∃ x, A.toFun x = (x₁, 0, h))
    (hBex : ∀ (k : Fin nB) (x₁ : ℝ), InSeg k x₁ → ∃ x, B.toFun x = (x₁, 0, h))
    (hABex : ∀ (k : Fin (nA + nB)) (x₁ : ℝ), InSeg k x₁ → ∃ z, AB.toFun z = (x₁, 0, h)) :
    (∀ k : Fin nA, (∀ x, InSeg k x → InSeg k (f₁ (x, h))) ∧
      f₁ ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 ∧ f₁ ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4) ∧
    ∀ k : Fin nB, (∀ y, InSeg k y → InSeg (nA + k) (f₂ (y, h))) ∧
      f₂ ((k : ℝ) - 1 / 4, h) = ((nA + k : ℕ) : ℝ) - 1 / 4 ∧
      f₂ ((k : ℝ) + 1 / 4, h) = ((nA + k : ℕ) : ℝ) + 1 / 4 := by
  have ptA := exists_point_of_placed (T₂ := A) (T := AB) fun q hq => hAB.1 (Or.inl hq)
  have ptB := exists_point_of_placed (T₂ := B) (T := AB) fun q hq => hAB.1 (Or.inr hq)
  refine juxtaposed_row_facts (a := fun x => f₁ (x, h)) (b := fun x => f₂ (x, h))
    (strictMono_level hf₁ hp₁ h) (hf₁.continuous.comp (continuous_id.prodMk continuous_const))
    (strictMono_level hf₂ hp₂ h) (hf₂.continuous.comp (continuous_id.prodMk continuous_const))
    ?_ ?_ ?_ ?_
  · rintro x ⟨k, hk⟩
    obtain ⟨X, hX⟩ := hAex k x hk
    obtain ⟨z, hz⟩ := ptA X
    rw [hX] at hz
    have := hABrow z (by rw [hz])
    rwa [hz] at this
  · rintro y ⟨k, hk⟩
    obtain ⟨Y, hY⟩ := hBex k y hk
    obtain ⟨z, hz⟩ := ptB Y
    rw [hY] at hz
    have := hABrow z (by rw [hz])
    rwa [hz] at this
  · rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    obtain ⟨X, hX⟩ := hAex k x hk
    obtain ⟨Y, hY⟩ := hBex l y hl
    have h1 := hs₁ X
    have h2 := hs₂ Y
    rw [hX] at h1
    rw [hY] at h2
    exact h1.trans h2
  · rintro w ⟨k, hk⟩
    obtain ⟨z, hz⟩ := hABex k w hk
    rcases juxt_point_cases hAB z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [hz] at hx
      have hh : (A.toFun x).2.2 = h := (congrArg (fun p => p.2.2) hx).symm
      refine Or.inl ⟨(A.toFun x).1, (hArow x hh).1, ?_⟩
      have := (congrArg Prod.fst hx).symm
      rw [hh] at this
      exact this
    · rw [hz] at hx
      have hh : (B.toFun x).2.2 = h := (congrArg (fun p => p.2.2) hx).symm
      refine Or.inr ⟨(B.toFun x).1, (hBrow x hh).1, ?_⟩
      have := (congrArg Prod.fst hx).symm
      rw [hh] at this
      exact this

/-- Near the top plane of a juxtaposition the map of the left factor keeps each top segment, and
the map of the right factor carries top segment `k` onto segment `nA + k`. -/
theorem juxt_row_high {A B AB : RibbonTangle Lab} {f₁ f₂ : ℝ × ℝ → ℝ} {g : C(ℝ, ℝ)}
    (hf₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁) (hf₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂)
    (hp₁ : ∀ p, 0 < fderiv ℝ f₁ p (1, 0)) (hp₂ : ∀ p, 0 < fderiv ℝ f₂ p (1, 0))
    (hs₁ : ∀ x, f₁ ((A.toFun x).1, (A.toFun x).2.2) < g (A.toFun x).2.2)
    (hs₂ : ∀ x, g (B.toFun x).2.2 < f₂ ((B.toFun x).1, (B.toFun x).2.2))
    (hAB : AB.IsAssembledFrom ((flagMap (fun p => (f₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A.flagsOf c) ∪ (flagMap (fun p => (f₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B.flagsOf c)))
    (hABt : AB.target = A.target ++ B.target) {ε : ℝ} (hAε : StraightAt A ε)
    (hBε : StraightAt B ε) (hABε : StraightAt AB ε) (hε : ε ≤ 1 / 2) {h : ℝ} (hh : 1 - ε < h)
    (h1 : h ≤ 1) :
    (∀ k : Fin A.target.length, (∀ x, InSeg k x → InSeg k (f₁ (x, h))) ∧
      f₁ ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 ∧ f₁ ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4) ∧
    ∀ k : Fin B.target.length, (∀ y, InSeg k y → InSeg (A.target.length + k) (f₂ (y, h))) ∧
      f₂ ((k : ℝ) - 1 / 4, h) = ((A.target.length + k : ℕ) : ℝ) - 1 / 4 ∧
      f₂ ((k : ℝ) + 1 / 4, h) = ((A.target.length + k : ℕ) : ℝ) + 1 / 4 := by
  have hlen : AB.target.length = A.target.length + B.target.length := by
    rw [hABt, List.length_append]
  exact juxt_row_at hf₁ hf₂ hp₁ hp₂ hs₁ hs₂ hAB
    (fun x hx => inRow_of_high hAε hε x (by rw [hx]; exact hh))
    (fun x hx => inRow_of_high hBε hε x (by rw [hx]; exact hh))
    (fun z hz => by
      have := (inRow_of_high hABε hε z (by rw [hz]; exact hh)).1
      rwa [hlen] at this)
    (fun k x₁ hk => exists_of_high hAε hε k hk hh h1)
    (fun k x₁ hk => exists_of_high hBε hε k hk hh h1)
    (fun k x₁ hk => exists_of_high hABε hε (Fin.cast hlen.symm k) hk hh h1)

/-- Near the bottom plane of a juxtaposition the map of the left factor keeps each bottom
segment, and the map of the right factor carries bottom segment `k` onto segment `nA + k`. -/
theorem juxt_row_low {A B AB : RibbonTangle Lab} {f₁ f₂ : ℝ × ℝ → ℝ} {g : C(ℝ, ℝ)}
    (hf₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁) (hf₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂)
    (hp₁ : ∀ p, 0 < fderiv ℝ f₁ p (1, 0)) (hp₂ : ∀ p, 0 < fderiv ℝ f₂ p (1, 0))
    (hs₁ : ∀ x, f₁ ((A.toFun x).1, (A.toFun x).2.2) < g (A.toFun x).2.2)
    (hs₂ : ∀ x, g (B.toFun x).2.2 < f₂ ((B.toFun x).1, (B.toFun x).2.2))
    (hAB : AB.IsAssembledFrom ((flagMap (fun p => (f₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A.flagsOf c) ∪ (flagMap (fun p => (f₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B.flagsOf c)))
    (hABs : AB.source = A.source ++ B.source) {ε : ℝ} (hAε : StraightAt A ε)
    (hBε : StraightAt B ε) (hABε : StraightAt AB ε) (hε : ε ≤ 1 / 2) {h : ℝ} (h0 : 0 ≤ h)
    (hh : h < ε) :
    (∀ k : Fin A.source.length, (∀ x, InSeg k x → InSeg k (f₁ (x, h))) ∧
      f₁ ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 ∧ f₁ ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4) ∧
    ∀ k : Fin B.source.length, (∀ y, InSeg k y → InSeg (A.source.length + k) (f₂ (y, h))) ∧
      f₂ ((k : ℝ) - 1 / 4, h) = ((A.source.length + k : ℕ) : ℝ) - 1 / 4 ∧
      f₂ ((k : ℝ) + 1 / 4, h) = ((A.source.length + k : ℕ) : ℝ) + 1 / 4 := by
  have hlen : AB.source.length = A.source.length + B.source.length := by
    rw [hABs, List.length_append]
  exact juxt_row_at hf₁ hf₂ hp₁ hp₂ hs₁ hs₂ hAB
    (fun x hx => inRow_of_low hAε hε x (by rw [hx]; exact hh))
    (fun x hx => inRow_of_low hBε hε x (by rw [hx]; exact hh))
    (fun z hz => by
      have := (inRow_of_low hABε hε z (by rw [hz]; exact hh)).1
      rwa [hlen] at this)
    (fun k x₁ hk => exists_of_low hAε hε k hk h0 hh)
    (fun k x₁ hk => exists_of_low hBε hε k hk h0 hh)
    (fun k x₁ hk => exists_of_low hABε hε (Fin.cast hlen.symm k) hk h0 hh)

end TangleStacking
