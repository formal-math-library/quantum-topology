/-
One arc of an arc system of a triangulated surface is an Elementary Case of the quantum trace.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcParam

/-!
# A single arc of an arc system is an Elementary Case

The Elementary Cases of Bonahon and Wong prescribe the quantum trace of a vertical arc of an
ideal triangle that turns around a corner, read from the side `k + 1` to the side `k`, and of a
vertical arc that returns to the side it left, read from its higher end, which has to come first
along the side.  The stated tangle of an arc system with one arc is such an arc: a corner arc is
read in the direction in which it is given or in the reverse direction, and a returning arc is
read from its higher end, provided that this end comes first along the side.

## Main results

* `Skein.StatedTangle.IsVerticalArc.symm`: a vertical arc may be read in either direction.
* `Skein.isVerticalArc_arcSystemTangle`: the stated tangle of an arc system with one arc is a
  vertical arc from the point over the start of the arc to the point over its end.
* `Skein.IsQuantumTrace.exists_isElementaryValue_arcSystemTangle`: the Elementary Cases
  prescribe a value for the stated tangle of one arc.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Reverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- **A vertical arc may be read in either direction**: a vertical arc from `p₁` to `p₂` with
the labels `ε₁`, `ε₂` is a vertical arc from `p₂` to `p₁` with the labels `ε₂`, `ε₁`. -/
theorem StatedTangle.IsVerticalArc.symm {T : StatedTangle I X L} {p₁ p₂ : S × ℝ} {ε₁ ε₂ : L}
    (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) : T.IsVerticalArc p₂ p₁ ε₂ ε₁ := by
  obtain ⟨a, ha, hT, hv, hm, hinj, rfl, rfl⟩ := h
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (1 : ℝ) - t ∈ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun p => a (1 - p.1, p.2), isTangleParam_reverse ha, ?_, ?_, ?_, ?_, by simp, by simp⟩
  · rw [hT]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [bandSystemSet]
      rw [arcBandSet_reverse]
    · simp only
      rw [bandEnds_reverse]
      congr 1
      funext j b
      cases b <;> rfl
  · intro t ht s hs
    exact hv (1 - t) (hmem t ht) s hs
  · intro t ht
    exact hm (1 - t) (hmem t ht)
  · intro t ht t' ht' e
    have := hinj (hmem t ht) (hmem t' ht') e
    linarith

end Reverse

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : Surface.IdealTriangulation S F E}
  {f : Fin 1 → F} {x : Fin 1 → ℝ → Fin 3 → ℝ} {η : Fin 1 → ℝ → ℝ} {r : ℝ}

/-- The vertical bands of an arc system with one arc are the band of that arc. -/
theorem arcBands_fin_one (lam : Surface.IdealTriangulation S F E) (f : Fin 1 → F)
    (x : Fin 1 → ℝ → Fin 3 → ℝ) (η : Fin 1 → ℝ → ℝ) (r : ℝ) :
    arcBands lam f x η r = fun _ : Fin 1 => verticalBand (lam.arcCurve (f 0) (x 0)) (η 0) r := by
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

/-- A point of an arc of an arc system at which the coordinate `k + 2` vanishes is the point of
the side `k` of the face of the arc whose parameter is its coordinate `k + 1`. -/
theorem IsArcSystem.isSidePoint_arcCurve (hx : IsArcSystem lam f x) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {k : Fin 3} (hk : x 0 τ (k + 2) = 0) :
    lam.IsSidePoint (f 0) k (x 0 τ (k + 1)) (lam.arcCurve (f 0) (x 0) τ) :=
  ⟨⟨x 0 τ, (hx.isFaceArc 0).mem τ hτ⟩, hk, rfl,
    (lam.arcCurve_of_mem (f 0) ((hx.isFaceArc 0).mem τ hτ)).symm⟩

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **The stated tangle of one arc is a vertical arc**, from the point over the start of the
arc, at the height of the start, with the state of the start, to the point over the end of the
arc. -/
theorem isVerticalArc_arcSystemTangle (hx : IsArcSystem lam f x) (hη : IsArcParam lam f x η r)
    (σ : Fin 1 → Bool → ℤˣ) :
    (arcSystemTangle hη σ).IsVerticalArc (lam.arcCurve (f 0) (x 0) 0, η 0 0)
      (lam.arcCurve (f 0) (x 0) 1, η 0 1) (σ 0 false) (σ 0 true) := by
  have ea := arcBands_fin_one lam f x η r
  have eσ : σ = fun _ b => bif b then σ 0 true else σ 0 false := by
    funext j b
    obtain rfl : j = 0 := Subsingleton.elim _ _
    cases b <;> rfl
  have hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (lam.arcCurve (f 0) (x 0)) (η 0) r) := ea ▸ hη.2.2
  refine ⟨verticalBand (lam.arcCurve (f 0) (x 0)) (η 0) r, hp, ?_, fun t _ s _ => rfl,
    fun t _ s _ s' _ hss' => ?_, ?_, by simp, by simp⟩
  · refine Prod.ext ?_ ?_
    · show bandSystemSet (fun i : Fin 0 => i.elim0) (arcBands lam f x η r) = _
      rw [ea]
    · show bandEnds (arcBands lam f x η r) σ =
        bandEnds (fun _ : Fin 1 => verticalBand (lam.arcCurve (f 0) (x 0)) (η 0) r)
          (fun _ b => bif b then σ 0 true else σ 0 false)
      rw [ea]
      exact congrArg _ eσ
  · have := mul_lt_mul_of_pos_left hss' hη.2.1
    simpa using this
  · intro t ht t' ht' e
    exact (hx.isFaceArc 0).injOn_faceCurve lam.sideLeTwo ht ht' (lam.toHomeomorph.injective e)

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ} {o : Manifold.Orientation (𝓡∂ 2) S} [Fintype F]

/-- **One arc is an Elementary Case.**  The stated tangle of a single arc, whose higher end
comes first along the side if both ends lie on one side, has a value prescribed by the
Elementary Cases: a corner arc is read from the side `k + 1` to the side `k`, in the direction
of its parametrisation or in the reverse one, and a returning arc from its higher end. -/
theorem exists_isElementaryValue_arcSystemTangle (_h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) {f : Fin 1 → F}
    {x : Fin 1 → ℝ → Fin 3 → ℝ} (hx : IsArcSystem lam f x) {η : Fin 1 → ℝ → ℝ} {r : ℝ}
    (hη : IsArcParam lam f x η r)
    (hret : ∀ k : Fin 3, x 0 0 (k + 2) = 0 → x 0 1 (k + 2) = 0 →
      (η 0 0 < η 0 1 ↔ x 0 1 (k + 1) < x 0 0 (k + 1)))
    (σ : Fin 1 → Bool → ℤˣ) :
    ∃ y : ChekhovFock R w lam.side, IsElementaryValue w lam (f 0) (arcSystemTangle hη σ) y := by
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hadd : ∀ j : Fin 3, j + 1 + 2 = j := by decide
  have hcases : ∀ a b : Fin 3, a = b ∨ a = b + 1 ∨ b = a + 1 := by decide
  have hthree : ∀ i j : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 1 + 1 := by decide
  have hsum3 : ∀ (v : Fin 3 → ℝ) (j : Fin 3),
      v j + v (j + 1) + v (j + 1 + 1) = v 0 + v 1 + v 2 := by
    intro v j
    fin_cases j
    · rfl
    · show v 1 + v 2 + v 0 = v 0 + v 1 + v 2
      ring
    · show v 2 + v 0 + v 1 = v 0 + v 1 + v 2
      ring
  obtain ⟨j₀, hj₀⟩ := ((hx.isFaceArc 0).eq_zero_iff 0 h0mem).2 (Or.inl rfl)
  obtain ⟨j₁, hj₁⟩ := ((hx.isFaceArc 0).eq_zero_iff 1 h1mem).2 (Or.inr rfl)
  have hk₀ : x 0 0 (j₀ + 1 + 2) = 0 := by rw [hadd]; exact hj₀
  have hk₁ : x 0 1 (j₁ + 1 + 2) = 0 := by rw [hadd]; exact hj₁
  have hva := isVerticalArc_arcSystemTangle hx hη σ
  rcases hcases (j₀ + 1) (j₁ + 1) with hk | hk | hk
  · -- a returning arc
    rw [← hk] at hk₁
    have hne : η 0 0 ≠ η 0 1 :=
      IsArcParam.arcEndHeight_ne hside hx hη (p := (0, false)) (q := (0, true))
        (fun e => Bool.false_ne_true (congrArg Prod.snd e)) ⟨_, hk₀, rfl⟩ ⟨_, hk₁, rfl⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨_, _, _, _, _, j₀ + 1, hva.symm, Or.inr ⟨hlt, ⟨_, _,
        hx.isSidePoint_arcCurve h1mem hk₁, hx.isSidePoint_arcCurve h0mem hk₀,
        (hret _ hk₀ hk₁).1 hlt⟩, rfl⟩⟩
    · have hle : x 0 0 (j₀ + 1 + 1) ≤ x 0 1 (j₀ + 1 + 1) :=
        not_lt.1 fun hc => (lt_asymm hlt) ((hret _ hk₀ hk₁).2 hc)
      have hne' : x 0 0 (j₀ + 1 + 1) ≠ x 0 1 (j₀ + 1 + 1) := by
        intro heq
        have e₁ : x 0 1 j₀ = 0 := by
          have := hk₁
          rwa [hadd] at this
        have s₀ := (hsum3 (x 0 0) j₀).trans ((hx.isFaceArc 0).sum_eq 0)
        have s₁ := (hsum3 (x 0 1) j₀).trans ((hx.isFaceArc 0).sum_eq 1)
        have hxx : x 0 0 = x 0 1 := by
          funext i
          rcases hthree i j₀ with rfl | rfl | rfl
          · rw [hj₀, e₁]
          · linarith
          · exact heq
        exact zero_ne_one ((hx.isFaceArc 0).injOn h0mem h1mem hxx)
      exact ⟨_, _, _, _, _, j₀ + 1, hva, Or.inr ⟨hlt, ⟨_, _,
        hx.isSidePoint_arcCurve h0mem hk₀, hx.isSidePoint_arcCurve h1mem hk₁,
        lt_of_le_of_ne hle hne'⟩, rfl⟩⟩
  · -- a corner arc from the side `k + 1` to the side `k`
    rw [hk] at hk₀
    exact ⟨_, _, _, _, _, j₁ + 1, hva, Or.inl ⟨hx.arcCurve_mem_edgeSet (p := (0, false))
      ⟨_, hk₀, rfl⟩, hx.arcCurve_mem_edgeSet (p := (0, true)) ⟨_, hk₁, rfl⟩, rfl⟩⟩
  · -- a corner arc from the side `k` to the side `k + 1`, read in the reverse direction
    rw [hk] at hk₁
    exact ⟨_, _, _, _, _, j₀ + 1, hva.symm, Or.inl ⟨hx.arcCurve_mem_edgeSet (p := (0, true))
      ⟨_, hk₁, rfl⟩, hx.arcCurve_mem_edgeSet (p := (0, false)) ⟨_, hk₀, rfl⟩, rfl⟩⟩

end IsQuantumTrace

end Skein
