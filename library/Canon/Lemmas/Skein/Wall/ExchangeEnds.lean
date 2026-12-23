/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ExchangeNear
import Canon.Lemmas.Skein.Wall.HeightOrder
import Canon.Lemmas.Skein.Wall.HeightVertical
import Canon.Lemmas.Skein.Wall.IsChain

/-!
# The two sides of an exchange of heights on the wall

Let a family of germs of tangles, vertical at the wall, have one transversal coincidence of the
heights of two wall points at the time `u₀` (`Skein.KRel.IsWallHeightExchange`), and let `φ` be
a change of heights (`Skein.KRel.IsFibreHeightChange`) of the germ at the time `u₀` which keeps
the order of the heights of its wall points over each component of the wall.  If `φ` puts the
two followed wall points in the order which they have before the event, the germ changed by `φ`
is joined to the beginning of the family by a chain of families in good position and vertical at
the wall; if it puts them in the order which they have after the event, it is joined to the end
of the family.

The chain has three families: the given family up to a time just before the event; the germs
`(x, z) ↦ (x, z + t b x)` of the germs of the family, where `b` is a bump function around the
base point of the first followed wall point and the shift `t` grows from `0` while the time runs
to `u₀`; and the straight line from this shift to `φ` at the time `u₀`
(`Skein.KRel.IsFibreHeightChange.exists_isTangleGermFamily_isCoreGood`).

## Main results

* `Skein.KRel.IsChain.reverse`: a chain run backwards.
* `Skein.KRel.IsWallHeightExchange.reverse`: a family with an exchange of heights, run
  backwards.
* `Skein.KRel.IsWallHeightExchange.isChain_left_of_bump`,
  `Skein.KRel.IsWallHeightExchange.isChain_right_of_bump`: the two chains, from a bump function
  whose shifts keep the heights of the wall points distinct near the event.
* `Skein.KRel.IsWallHeightExchange.isChain_left`,
  `Skein.KRel.IsWallHeightExchange.isChain_right`: the two chains, with the bump function of
  `Skein.KRel.IsWallHeightExchange.exists_bump`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}

omit [TopologicalSpace S] in
/-- **A chain run backwards.**  If the families satisfying `P` run backwards satisfy `P`, a chain
from one germ to another gives a chain from the second to the first. -/
theorem IsChain.reverse
    {P : (ℝ → Fin n → ℝ × ℝ → S × ℝ) → (ℝ → Fin m → ℝ × ℝ → S × ℝ) → Prop}
    {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsChain P c c' a a')
    (hP : ∀ K L, P K L → P (fun u => K (1 - u)) fun u => L (1 - u)) :
    IsChain P c' c a' a := by
  refine h.induction_on (R := fun x y => IsChain P x c y a) (IsChain.refl P c a)
    fun K L hKL hc => ?_
  have h1 : IsChain P (K 1) (K 0) (L 1) (L 0) := by
    simpa using IsChain.single (hP K L hKL)
  exact h1.trans hc

/-- The shift of the heights by a multiple of a smooth function on the surface which vanishes on
the boundary is a change of heights. -/
theorem isFibreHeightChange_add_mul {b : S → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b)
    (hb0 : ∀ x ∈ I.boundary S, b x = 0) (t : ℝ) :
    IsFibreHeightChange I fun x z => z + t * b x := by
  refine ⟨?_, fun x z => ?_, fun x hx z => ?_⟩
  · exact contMDiff_snd.add (contMDiff_const.mul (hb.comp contMDiff_fst))
  · have h : deriv (fun z : ℝ => z + t * b x) z = 1 := by simp
    rw [h]
    exact one_pos
  · simp [hb0 x hx]

/-- A function which vanishes at a point where its derivative is not zero has, just before that
point, the sign opposite to that of the derivative. -/
theorem exists_pos_forall_mul_deriv_neg {δ : ℝ → ℝ} {u₀ : ℝ} (h0 : δ u₀ = 0)
    (hD : deriv δ u₀ ≠ 0) : ∃ ε > 0, ∀ u ∈ Ioo (u₀ - ε) u₀, δ u * deriv δ u₀ < 0 := by
  have hd : HasDerivAt δ (deriv δ u₀) u₀ := (differentiableAt_of_deriv_ne_zero hD).hasDerivAt
  have ht : Tendsto (fun u => slope δ u₀ u * deriv δ u₀) (𝓝[≠] u₀)
      (𝓝 (deriv δ u₀ * deriv δ u₀)) := (hasDerivAt_iff_tendsto_slope.1 hd).mul_const _
  have hpos : ∀ᶠ u in 𝓝[<] u₀, 0 < slope δ u₀ u * deriv δ u₀ :=
    (ht.eventually (lt_mem_nhds (mul_self_pos.2 hD))).filter_mono
      (nhdsWithin_mono _ fun _ h => ne_of_lt h)
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hpos
  refine ⟨u₀ - l, sub_pos.2 hl, fun u hu => ?_⟩
  have hu' : u ∈ Ioo l u₀ := ⟨by linarith [hu.1], hu.2⟩
  have h1 : 0 < slope δ u₀ u * deriv δ u₀ := hsub hu'
  rw [slope_def_field, h0, sub_zero] at h1
  have h2 : u - u₀ < 0 := sub_neg.2 hu.2
  by_contra h3
  have h4 : δ u / (u - u₀) * deriv δ u₀ = δ u * deriv δ u₀ / (u - u₀) := by ring
  rw [h4] at h1
  exact absurd h1 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (not_lt.1 h3) h2.le))

/-- An affine function of `t` without zeros `t ≠ 0` in `[-τ, τ]` has at the times of this
interval the sign of its value at `0`, if this is not zero. -/
theorem mul_add_mul_pos_of_forall_ne {a b τ t₁ : ℝ} (ht₁ : |t₁| ≤ τ)
    (h : ∀ t : ℝ, |t| ≤ τ → t ≠ 0 → a + t * b ≠ 0) (ha : a ≠ 0) : 0 < a * (a + t₁ * b) := by
  by_contra hneg
  have hneg : a * (a + t₁ * b) ≤ 0 := not_lt.1 hneg
  have ha2 : 0 < a * a := mul_self_pos.2 ha
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [mul_zero, add_zero] at hneg
    exact absurd ha2 (not_lt.2 hneg)
  have hab : a * a ≤ -(t₁ * b) * a := by linarith
  -- `|a| ≤ |t₁| |b|`
  have h1 : |a| * |a| ≤ |t₁| * |b| * |a| := by
    calc |a| * |a| = a * a := abs_mul_abs_self a
      _ ≤ -(t₁ * b) * a := hab
      _ ≤ |-(t₁ * b) * a| := le_abs_self _
      _ = |t₁| * |b| * |a| := by rw [abs_mul, abs_neg, abs_mul]
  have h2 : |a| ≤ |t₁| * |b| := le_of_mul_le_mul_right h1 (abs_pos.2 ha)
  refine h (-a / b) ?_ (div_ne_zero (neg_ne_zero.2 ha) hb) (by field_simp; ring)
  rw [abs_div, abs_neg, div_le_iff₀ (abs_pos.2 hb)]
  exact h2.trans (mul_le_mul_of_nonneg_right ht₁ (abs_nonneg b))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- **The event run backwards.**  A family with an exchange of heights on the wall at the time
`u₀`, run backwards, has an exchange of heights on the wall at the time `1 - u₀`. -/
theorem IsWallHeightExchange.reverse {o : Manifold.Orientation I S} {W : Set S}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ}
    (hev : IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂) :
    IsWallHeightExchange o W (fun u => C (1 - u)) (fun u => A (1 - u)) (1 - u₀) k₁ k₂
      (fun u => σ₁ (1 - u)) fun u => σ₂ (1 - u) := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩
  have hsub : ContDiff ℝ ∞ fun u : ℝ => 1 - u := contDiff_const.sub contDiff_id
  refine ⟨⟨sub_pos.2 hev.mem.2, sub_lt_self _ hev.mem.1⟩, fun u hu hne => ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact hev.good _ (hmem u hu) fun h => hne (by linarith)
  · simpa only [sub_sub_cancel] using hev.transverse
  · exact ⟨hev.contDiff.1.comp hsub, hev.contDiff.2.comp hsub⟩
  · exact fun u hu => hev.wall _ (hmem u hu)
  · simpa only [sub_sub_cancel] using hev.ne
  · simpa only [sub_sub_cancel] using hev.component
  · simpa only [sub_sub_cancel] using hev.height_eq
  · have h := deriv_comp_const_sub
      (fun u => (core (C u) (A u) k₁ (σ₁ u)).2 - (core (C u) (A u) k₂ (σ₂ u)).2) 1 (1 - u₀)
    simp only [sub_sub_cancel] at h
    rw [h]
    exact neg_ne_zero.2 hev.speed
  · simpa only [sub_sub_cancel] using hev.unique

/-- **Before the event, from a bump function.**  Let `b` be a smooth function on the surface,
zero on the boundary, equal to `1` at the base point of the first followed wall point and to `0`
at the base point of the second at the time of the event, such that for the times `u` within `η`
of `u₀` and the shifts `|t| ≤ τ` the germ `(x, z) ↦ (x, z + t b x)` of the germ at the time `u`
has distinct heights on the wall unless `t` is the difference of the two followed heights.  Then
a change of heights of the germ at the time of the event which keeps the order of the heights of
the wall points over each component of the wall and puts the two followed wall points in the
order they have before the event is joined to the beginning of the family by a chain of families
in good position and vertical at the wall. -/
theorem IsWallHeightExchange.isChain_left_of_bump {o : Manifold.Orientation I S} {W : Set S}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) C A)
    {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ}
    (hev : IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂)
    (hvert : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u))
    {b : S → ℝ} {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (hb : ContMDiff I 𝓘(ℝ) ∞ b)
    (hb0 : ∀ x ∈ I.boundary S, b x = 0)
    (hb1 : b (core (C u₀) (A u₀) k₁ (σ₁ u₀)).1 = 1)
    (hb2 : b (core (C u₀) (A u₀) k₂ (σ₂ u₀)).1 = 0)
    (hN : ∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ η → ∀ t : ℝ, |t| ≤ τ →
      t ≠ (core (C u) (A u) k₂ (σ₂ u)).2 - (core (C u) (A u) k₁ (σ₁ u)).2 →
      HasDistinctWallHeights W (fun i q => heightMap (fun x z => z + t * b x) (C u i q))
        (fun j q => heightMap (fun x z => z + t * b x) (A u j q)))
    {φ : S → ℝ → ℝ} (hφ : IsFibreHeightChange I φ)
    (hord : ∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
      (core (C u₀) (A u₀) k s).1 ∈ W → (core (C u₀) (A u₀) k' s').1 ∈ W →
      connectedComponentIn W (core (C u₀) (A u₀) k s).1 =
        connectedComponentIn W (core (C u₀) (A u₀) k' s').1 →
      (core (C u₀) (A u₀) k s).2 < (core (C u₀) (A u₀) k' s').2 →
      (heightMap φ (core (C u₀) (A u₀) k s)).2 < (heightMap φ (core (C u₀) (A u₀) k' s')).2)
    (hsign : ((heightMap φ (core (C u₀) (A u₀) k₁ (σ₁ u₀))).2 -
        (heightMap φ (core (C u₀) (A u₀) k₂ (σ₂ u₀))).2) *
      deriv (fun u => (core (C u) (A u) k₁ (σ₁ u)).2 - (core (C u) (A u) k₂ (σ₂ u)).2) u₀ < 0) :
    IsChain (fun K L => IsTangleGermFamily I (I.boundary S) K L ∧
        (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K u) (L u)) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (K u) (L u))
      (C 0) (fun i q => heightMap φ (C u₀ i q)) (A 0) (fun j q => heightMap φ (A u₀ j q)) := by
  set P : (ℝ → Fin n → ℝ × ℝ → S × ℝ) → (ℝ → Fin m → ℝ × ℝ → S × ℝ) → Prop := fun K L =>
    IsTangleGermFamily I (I.boundary S) K L ∧ (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K u) (L u)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (K u) (L u) with hP
  have hu₀ : u₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hev.mem
  have hg₀ : IsTangleGerm I (I.boundary S) (C u₀) (A u₀) := hG.isTangleGerm hu₀
  -- the difference of the two followed heights, and its speed
  set δ : ℝ → ℝ := fun u =>
    (core (C u) (A u) k₁ (σ₁ u)).2 - (core (C u) (A u) k₂ (σ₂ u)).2 with hδ
  have hδ0 : δ u₀ = 0 := sub_eq_zero.2 hev.height_eq
  have hD : deriv δ u₀ ≠ 0 := hev.speed
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_forall_mul_deriv_neg hδ0 hD
  -- a time `u₁` just before the event
  obtain ⟨ρ, hρ, hρε, hρη, hρu⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < ε ∧ ρ ≤ η ∧ ρ ≤ u₀ :=
    ⟨min (ε / 2) (min η u₀), lt_min (half_pos hε) (lt_min hη hev.mem.1),
      (min_le_left _ _).trans_lt (half_lt_self hε), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the shift of the first followed point, of the sign which it has before the event
  obtain ⟨t₁, ht₁D, ht₁τ⟩ : ∃ t₁ : ℝ, t₁ * deriv δ u₀ < 0 ∧ |t₁| ≤ τ := by
    refine ⟨-(τ / |deriv δ u₀|) * deriv δ u₀, ?_, ?_⟩
    · have h1 : 0 < τ / |deriv δ u₀| := div_pos hτ (abs_pos.2 hD)
      have h2 : 0 < deriv δ u₀ * deriv δ u₀ := mul_self_pos.2 hD
      nlinarith
    · rw [abs_mul, abs_neg, abs_div, abs_abs, abs_of_pos hτ, div_mul_cancel₀ _ (abs_pos.2 hD).ne']
  have ht₁0 : t₁ ≠ 0 := by
    rintro rfl
    simp at ht₁D
  have hshift : ∀ t : ℝ, IsFibreHeightChange I fun x z => z + t * b x :=
    isFibreHeightChange_add_mul hb hb0
  -- first family: the given one up to the time `u₀ - ρ`
  have hmaps₁ : MapsTo (fun u : ℝ => u * (u₀ - ρ)) (Icc 0 1) (Icc 0 1) := by
    intro u hu
    have h1 : 0 ≤ u₀ - ρ := sub_nonneg.2 hρu
    have h2 : u₀ - ρ ≤ 1 := by linarith [hu₀.2]
    exact ⟨mul_nonneg hu.1 h1, by nlinarith [hu.1, hu.2]⟩
  have hF₁ : P (fun u => C (u * (u₀ - ρ))) fun u => A (u * (u₀ - ρ)) := by
    refine ⟨hG.comp (contDiff_id.mul contDiff_const) hmaps₁, fun u hu => ?_,
      fun u hu => hvert _ (hmaps₁ hu)⟩
    refine hev.good _ (hmaps₁ hu) (ne_of_lt ?_)
    have h1 : 0 ≤ u₀ - ρ := sub_nonneg.2 hρu
    nlinarith [hu.1, hu.2]
  -- second family: the shift grows while the time runs from `u₀ - ρ` to `u₀`
  have hmaps₂ : MapsTo (fun v : ℝ => u₀ - ρ + v * ρ) (Icc 0 1) (Icc 0 1) := by
    intro v hv
    have h1 : 0 ≤ v * ρ := mul_nonneg hv.1 hρ.le
    have h2 : v * ρ ≤ ρ := by nlinarith [hv.1, hv.2]
    exact ⟨by linarith, by linarith [hu₀.2]⟩
  have hF₂ : P (fun v i q => heightMap (fun x z => z + v * t₁ * b x) (C (u₀ - ρ + v * ρ) i q))
      fun v j q => heightMap (fun x z => z + v * t₁ * b x) (A (u₀ - ρ + v * ρ) j q) := by
    refine ⟨?_, fun v hv => ⟨?_, ?_⟩, fun v hv => ?_⟩
    · have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          fun q : ℝ × S × ℝ => q.2.2 + q.1 * t₁ * b q.2.1 :=
        (contMDiff_snd.comp contMDiff_snd).add
          ((contMDiff_fst.mul contMDiff_const).mul (hb.comp (contMDiff_fst.comp contMDiff_snd)))
      exact (hG.comp (τ := fun v : ℝ => u₀ - ρ + v * ρ)
        (contDiff_const.add (contDiff_id.mul contDiff_const)) hmaps₂).heightMap
        (f := fun v x z => z + v * t₁ * b x) hsm fun v _ => hshift _
    · have htr : IsCoreTransverse o W (C (u₀ - ρ + v * ρ)) (A (u₀ - ρ + v * ρ)) := by
        by_cases h : u₀ - ρ + v * ρ = u₀
        · rw [h]
          exact hev.transverse
        · exact (hev.good _ (hmaps₂ hv) h).1
      exact htr.heightMap _
    · have h1 : 0 ≤ v * ρ := mul_nonneg hv.1 hρ.le
      have h2 : v * ρ ≤ ρ := by nlinarith [hv.1, hv.2]
      refine hN _ (hmaps₂ hv) ?_ _ ?_ fun heq => ?_
      · rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      · rw [abs_mul, abs_of_nonneg hv.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hv.2).trans ht₁τ
      · -- the shift is never the difference of the two followed heights
        have hδv : δ (u₀ - ρ + v * ρ) = -(v * t₁) := by
          rw [hδ]
          dsimp only
          linarith
        have h3 : 0 ≤ -(v * t₁) * deriv δ u₀ := by nlinarith [hv.1]
        rcases hv.2.lt_or_eq with hv1 | rfl
        · have h4 : δ (u₀ - ρ + v * ρ) * deriv δ u₀ < 0 :=
            hεδ _ ⟨by linarith, by nlinarith⟩
          rw [hδv] at h4
          exact absurd h4 (not_lt.2 h3)
        · rw [one_mul, sub_add_cancel, hδ0, one_mul] at hδv
          exact ht₁0 (by linarith)
    · exact IsVerticalAtWall.heightMap (hG.isTangleGerm (hmaps₂ hv)) (hvert _ (hmaps₂ hv))
        (hshift _)
  -- third family: from the shift to the given change of heights, at the time of the event
  have hdist : ∀ t : ℝ, |t| ≤ τ → t ≠ 0 → ∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k,
      ∀ s' ∈ coreDom (n := n) (m := m) k', (core (C u₀) (A u₀) k s).1 ∈ W →
      (core (C u₀) (A u₀) k' s').1 ∈ W →
      connectedComponentIn W (core (C u₀) (A u₀) k s).1 =
        connectedComponentIn W (core (C u₀) (A u₀) k' s').1 →
      ¬SameParam k k' s s' →
      (core (C u₀) (A u₀) k s).2 - (core (C u₀) (A u₀) k' s').2 +
        t * (b (core (C u₀) (A u₀) k s).1 - b (core (C u₀) (A u₀) k' s').1) ≠ 0 := by
    intro t ht ht0 k k' s hs s' hs' hw hw' hcomp hne heq
    have h := hN u₀ hu₀ (by simpa using hη.le) t ht (by rwa [← hev.height_eq, sub_self])
    refine hne (h k k' s hs s' hs' ?_ ?_ ?_ ?_)
    · rwa [core_heightMap]
    · rwa [core_heightMap]
    · rwa [core_heightMap, core_heightMap]
    · rw [core_heightMap, core_heightMap]
      simp only [heightMap_snd]
      linarith
  have hsame : ∀ {k k' : Fin n ⊕ Fin m} {s s' : ℝ}, SameParam k k' s s' →
      core (C u₀) (A u₀) k s = core (C u₀) (A u₀) k' s' := fun h => h.core_eq hg₀
  have hF : 0 < t₁ * ((heightMap φ (core (C u₀) (A u₀) k₁ (σ₁ u₀))).2 -
      (heightMap φ (core (C u₀) (A u₀) k₂ (σ₂ u₀))).2) := by
    have h1 := mul_pos_of_neg_of_neg ht₁D hsign
    have h2 : 0 < deriv δ u₀ * deriv δ u₀ := mul_self_pos.2 hD
    refine (mul_pos_iff_of_pos_left h2).1 ?_
    calc 0 < _ := h1
      _ = _ := by ring
  simp only [heightMap_snd] at hF
  rw [hev.height_eq] at hF
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦfam, hΦgood⟩ :=
    IsFibreHeightChange.exists_isTangleGermFamily_isCoreGood (o := o) (W := W) hg₀
      hev.transverse (hshift t₁) hφ (by
        intro k k' s hs s' hs' hw hw' hcomp hne
        simp only [heightMap_snd]
        rcases eq_or_ne (core (C u₀) (A u₀) k s).2 (core (C u₀) (A u₀) k' s').2 with heq | hneq
        · rcases hev.unique k k' s hs s' hs' hw hw' hcomp heq with h | ⟨h, h'⟩ | ⟨h, h'⟩
          · exact absurd h hne
          · rw [hsame h, hsame h', hb1, hb2, hev.height_eq]
            calc 0 < _ := hF
              _ = _ := by ring
          · rw [hsame h, hsame h', hb1, hb2, hev.height_eq]
            calc 0 < _ := hF
              _ = _ := by ring
        · have ha : (core (C u₀) (A u₀) k s).2 - (core (C u₀) (A u₀) k' s').2 ≠ 0 :=
            sub_ne_zero.2 hneq
          have h1 := mul_add_mul_pos_of_forall_ne ht₁τ
            (fun t ht ht0 => hdist t ht ht0 k k' s hs s' hs' hw hw' hcomp hne) ha
          have h2 : 0 < ((core (C u₀) (A u₀) k s).2 - (core (C u₀) (A u₀) k' s').2) *
              (φ (core (C u₀) (A u₀) k s).1 (core (C u₀) (A u₀) k s).2 -
                φ (core (C u₀) (A u₀) k' s').1 (core (C u₀) (A u₀) k' s').2) := by
            rcases hneq.lt_or_gt with hlt | hgt
            · exact mul_pos_of_neg_of_neg (sub_neg.2 hlt)
                (sub_neg.2 (hord k k' s hs s' hs' hw hw' hcomp hlt))
            · exact mul_pos (sub_pos.2 hgt)
                (sub_pos.2 (hord k' k s' hs' s hs hw' hw hcomp.symm hgt))
          refine (mul_pos_iff_of_pos_left (mul_self_pos.2 ha)).1 ?_
          calc 0 < _ := mul_pos h1 h2
            _ = _ := by ring)
  have hF₃ : P (fun u i q => heightMap (Φ u) (C u₀ i q))
      fun u j q => heightMap (Φ u) (A u₀ j q) :=
    ⟨hΦfam, hΦgood, fun u _ => IsVerticalAtWall.heightMap hg₀ (hvert u₀ hu₀) (hΦ u)⟩
  -- the chain
  have hid : ∀ p : S × ℝ, heightMap (fun _ z => z) p = p := fun p => rfl
  have h₁ : IsChain P (C 0) (C (u₀ - ρ)) (A 0) (A (u₀ - ρ)) := by
    simpa only [zero_mul, one_mul] using IsChain.single hF₁
  have h₂ : IsChain P (C (u₀ - ρ)) (fun i q => heightMap (fun x z => z + t₁ * b x) (C u₀ i q))
      (A (u₀ - ρ)) fun j q => heightMap (fun x z => z + t₁ * b x) (A u₀ j q) := by
    simpa only [hid, zero_mul, add_zero, one_mul, sub_add_cancel] using IsChain.single hF₂
  have h₃ : IsChain P (fun i q => heightMap (fun x z => z + t₁ * b x) (C u₀ i q))
      (fun i q => heightMap φ (C u₀ i q))
      (fun j q => heightMap (fun x z => z + t₁ * b x) (A u₀ j q))
      fun j q => heightMap φ (A u₀ j q) := by
    simpa only [hΦ0, hΦ1] using IsChain.single hF₃
  exact (h₁.trans h₂).trans h₃

/-- **After the event, from a bump function.**  With a bump function as in
`Skein.KRel.IsWallHeightExchange.isChain_left_of_bump`, a change of heights of the germ at the
time of the event which keeps the order of the heights of the wall points over each component of
the wall and puts the two followed wall points in the order they have after the event is joined
to the end of the family by a chain of families in good position and vertical at the wall. -/
theorem IsWallHeightExchange.isChain_right_of_bump {o : Manifold.Orientation I S} {W : Set S}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) C A)
    {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ}
    (hev : IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂)
    (hvert : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u))
    {b : S → ℝ} {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (hb : ContMDiff I 𝓘(ℝ) ∞ b)
    (hb0 : ∀ x ∈ I.boundary S, b x = 0)
    (hb1 : b (core (C u₀) (A u₀) k₁ (σ₁ u₀)).1 = 1)
    (hb2 : b (core (C u₀) (A u₀) k₂ (σ₂ u₀)).1 = 0)
    (hN : ∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ η → ∀ t : ℝ, |t| ≤ τ →
      t ≠ (core (C u) (A u) k₂ (σ₂ u)).2 - (core (C u) (A u) k₁ (σ₁ u)).2 →
      HasDistinctWallHeights W (fun i q => heightMap (fun x z => z + t * b x) (C u i q))
        (fun j q => heightMap (fun x z => z + t * b x) (A u j q)))
    {φ : S → ℝ → ℝ} (hφ : IsFibreHeightChange I φ)
    (hord : ∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
      (core (C u₀) (A u₀) k s).1 ∈ W → (core (C u₀) (A u₀) k' s').1 ∈ W →
      connectedComponentIn W (core (C u₀) (A u₀) k s).1 =
        connectedComponentIn W (core (C u₀) (A u₀) k' s').1 →
      (core (C u₀) (A u₀) k s).2 < (core (C u₀) (A u₀) k' s').2 →
      (heightMap φ (core (C u₀) (A u₀) k s)).2 < (heightMap φ (core (C u₀) (A u₀) k' s')).2)
    (hsign : 0 < ((heightMap φ (core (C u₀) (A u₀) k₁ (σ₁ u₀))).2 -
        (heightMap φ (core (C u₀) (A u₀) k₂ (σ₂ u₀))).2) *
      deriv (fun u => (core (C u) (A u) k₁ (σ₁ u)).2 - (core (C u) (A u) k₂ (σ₂ u)).2) u₀) :
    IsChain (fun K L => IsTangleGermFamily I (I.boundary S) K L ∧
        (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K u) (L u)) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (K u) (L u))
      (fun i q => heightMap φ (C u₀ i q)) (C 1) (fun j q => heightMap φ (A u₀ j q)) (A 1) := by
  have hmem : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩
  have hsub : ContDiff ℝ ∞ fun u : ℝ => 1 - u := contDiff_const.sub contDiff_id
  -- the family run backwards has its event at the time `1 - u₀`, with the opposite speed
  have hder := deriv_comp_const_sub
    (fun u => (core (C u) (A u) k₁ (σ₁ u)).2 - (core (C u) (A u) k₂ (σ₂ u)).2) 1 (1 - u₀)
  simp only [sub_sub_cancel] at hder
  have h := hev.reverse.isChain_left_of_bump (hG.comp hsub hmem) (fun u hu => hvert _ (hmem hu))
    hη hτ hb hb0 (by simpa only [sub_sub_cancel] using hb1)
    (by simpa only [sub_sub_cancel] using hb2)
    (fun u hu hu' => hN _ (hmem hu) (by
      rw [abs_sub_comm] at hu'
      have h1 : 1 - u - u₀ = 1 - u₀ - u := by ring
      rwa [h1])) hφ
    (by simpa only [sub_sub_cancel] using hord)
    (by
      rw [hder]
      simp only [sub_sub_cancel]
      rw [mul_neg]
      exact neg_lt_zero.2 hsign)
  simp only [sub_zero, sub_sub_cancel] at h
  exact h.reverse fun K L hKL => ⟨hKL.1.comp hsub hmem, fun u hu => hKL.2.1 _ (hmem hu),
    fun u hu => hKL.2.2 _ (hmem hu)⟩

/-- **Before the event.**  A change of heights of the germ at the time of the event
which keeps the order of the heights of the wall points over each component of the wall and
puts the two followed wall points in the order they have before the event is joined to the
beginning of the family by a chain of families in good position. -/
theorem IsWallHeightExchange.isChain_left [T2Space S] (hE : Module.finrank ℝ E = 2)
    {o : Manifold.Orientation I S} {W : Set S} (hW : IsWallCurve I W)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) C A)
    {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ}
    (hev : IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂)
    (hvert : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u))
    {φ : S → ℝ → ℝ} (hφ : IsFibreHeightChange I φ)
    (hord : ∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
      (core (C u₀) (A u₀) k s).1 ∈ W → (core (C u₀) (A u₀) k' s').1 ∈ W →
      connectedComponentIn W (core (C u₀) (A u₀) k s).1 =
        connectedComponentIn W (core (C u₀) (A u₀) k' s').1 →
      (core (C u₀) (A u₀) k s).2 < (core (C u₀) (A u₀) k' s').2 →
      (heightMap φ (core (C u₀) (A u₀) k s)).2 < (heightMap φ (core (C u₀) (A u₀) k' s')).2)
    (hsign : ((heightMap φ (core (C u₀) (A u₀) k₁ (σ₁ u₀))).2 -
        (heightMap φ (core (C u₀) (A u₀) k₂ (σ₂ u₀))).2) *
      deriv (fun u => (core (C u) (A u) k₁ (σ₁ u)).2 - (core (C u) (A u) k₂ (σ₂ u)).2) u₀ < 0) :
    IsChain (fun K L => IsTangleGermFamily I (I.boundary S) K L ∧
        (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K u) (L u)) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (K u) (L u))
      (C 0) (fun i q => heightMap φ (C u₀ i q)) (A 0) (fun j q => heightMap φ (A u₀ j q)) := by
  obtain ⟨b, η, τ, hη, hτ, hb, hb0, hb1, hb2, hN⟩ := hev.exists_bump hE hW hG
  exact hev.isChain_left_of_bump hG hvert hη hτ hb hb0 hb1 hb2 hN hφ hord hsign

/-- **After the event.**  The same with the order after the event and the end of the
family. -/
theorem IsWallHeightExchange.isChain_right [T2Space S] (hE : Module.finrank ℝ E = 2)
    {o : Manifold.Orientation I S} {W : Set S} (hW : IsWallCurve I W)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) C A)
    {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ}
    (hev : IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂)
    (hvert : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u))
    {φ : S → ℝ → ℝ} (hφ : IsFibreHeightChange I φ)
    (hord : ∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
      (core (C u₀) (A u₀) k s).1 ∈ W → (core (C u₀) (A u₀) k' s').1 ∈ W →
      connectedComponentIn W (core (C u₀) (A u₀) k s).1 =
        connectedComponentIn W (core (C u₀) (A u₀) k' s').1 →
      (core (C u₀) (A u₀) k s).2 < (core (C u₀) (A u₀) k' s').2 →
      (heightMap φ (core (C u₀) (A u₀) k s)).2 < (heightMap φ (core (C u₀) (A u₀) k' s')).2)
    (hsign : 0 < ((heightMap φ (core (C u₀) (A u₀) k₁ (σ₁ u₀))).2 -
        (heightMap φ (core (C u₀) (A u₀) k₂ (σ₂ u₀))).2) *
      deriv (fun u => (core (C u) (A u) k₁ (σ₁ u)).2 - (core (C u) (A u) k₂ (σ₂ u)).2) u₀) :
    IsChain (fun K L => IsTangleGermFamily I (I.boundary S) K L ∧
        (∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K u) (L u)) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (K u) (L u))
      (fun i q => heightMap φ (C u₀ i q)) (C 1) (fun j q => heightMap φ (A u₀ j q)) (A 1) := by
  obtain ⟨b, η, τ, hη, hτ, hb, hb0, hb1, hb2, hN⟩ := hev.exists_bump hE hW hG
  exact hev.isChain_right_of_bump hG hvert hη hτ hb hb0 hb1 hb2 hN hφ hord hsign

end Skein.KRel
