import Canon.Lemmas.Skein.ChebyshevFrobenius.CellMove
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellEnds
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellSign

/-!
# A cell from a strip picture

If a family of bands meets an oriented ball exactly in the image of an embedded strip which
stays in the open cube except at its two ends, and the two flat ends of the strip are affine
lengthwise pieces of bands of the family, then the two ends lie on one band, with the same
transverse sign, and the family passes once through the ball: `Skein.KCF.isCell_of_isStripOn`
(with the entry and exit parameters), `Skein.KCF.isCell_of_strip`.  Nothing is assumed on the
parametrisation of the bands inside the ball; the parameters of the band which lie in the ball
are found by connectedness (`Skein.KCF.isCell_of_strip_of_sign`, in which the equality of the
transverse signs at the two ends is a hypothesis), and the signs agree by
`Skein.KCF.sign_eq_of_strip`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] in
/-- A closed condition on the values of a continuous map which, wherever it holds on a
preconnected set, holds at all nearby points, holds at all points of the set or at none. -/
theorem forall_mem_or_forall_notMem_of_eventually {X : Type*} [TopologicalSpace X] {F : X → M}
    (hF : Continuous F) {C : Set M} (hC : IsClosed C) {A : Set X} (hA : IsPreconnected A)
    (hint : ∀ q ∈ A, F q ∈ C → ∀ᶠ q' in 𝓝 q, F q' ∈ C) :
    (∀ q ∈ A, F q ∈ C) ∨ ∀ q ∈ A, F q ∉ C := by
  have hv : IsOpen (F ⁻¹' C)ᶜ := (hC.preimage hF).isOpen_compl
  have hd : Disjoint (interior (F ⁻¹' C)) (F ⁻¹' C)ᶜ :=
    disjoint_compl_right.mono_left interior_subset
  have hcov : A ⊆ interior (F ⁻¹' C) ∪ (F ⁻¹' C)ᶜ := fun q hq => by
    by_cases h : F q ∈ C
    · exact Or.inl (mem_interior_iff_mem_nhds.2 (hint q hq h))
    · exact Or.inr h
  rcases hA.subset_or_subset isOpen_interior hv hd hcov with h | h
  · exact Or.inl fun q hq => (interior_subset (h hq) : q ∈ F ⁻¹' C)
  · exact Or.inr fun q hq => h hq

/-- If a family of bands meets the oriented ball `γ` exactly in the image of an embedded strip
`S` which stays in the open cube except at its two ends, and the two flat ends of the strip are
affine lengthwise pieces of bands of the family (a priori of two bands, with unrelated speeds),
then the two ends lie on one band and the family passes once through the cell `γ`, from the
parameter `a₀ - 3 * w₀` to a translate by an integer of `a₁ + 3 * w₁`; here the equality of the
two transverse signs is a hypothesis, asked only for the piece of the band `i₀` between two
parameters which is the image of the strip, with its flat entry and its flat exit.

The image of the strip is connected and the bands are pairwise disjoint compact sets, so the
whole picture lies on the band `i₀`.  Read that band in the coordinate `u` along its core which
vanishes at the entry parameter `p₀ = a₀ - 3 w₀` and grows into the ball.  The parameters whose
points lie in the ball form a closed set with period `1`, open away from the lines `u ∈ ℤ`
(entry) and `u ∈ u₁ + ℤ` (exit, `0 < u₁ < 1`): the image of the open cube is open.  It contains
the beginning of `(0, u₁)` and misses the end of `(u₁, 1)`, so it is the union of the translates
of `[0, u₁] × [-1, 1]`.  The exit window lies in it, so the exit speed points the same way as
the entry speed, and the two windows are disjoint. -/
theorem isCell_of_strip_of_sign (hb : IsBandFamily I b) {γ : EuclideanSpace ℝ (Fin 3) → M}
    (hγ : IsOrientedBall o γ) {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsStripOn 1 S ℓ)
    (hin : ∀ t ∈ Ioo (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ k, |S (t, s) k| < 3)
    (hset : bandSet b ∩ γ '' standardBall = γ '' (S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    {i₀ i₁ : Fin n} {a₀ w₀ e₀ a₁ w₁ e₁ : ℝ} (hw₀ : w₀ ≠ 0) (he₀ : |e₀| = 1) (hw₁ : w₁ ≠ 0)
    (hentry : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (a₀ + w₀ * t, e₀ * s) = γ !₂[t, s / 4, 0])
    (hexit : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (a₁ + w₁ * t, e₁ * s) = γ !₂[t, s / 4, 0])
    (he₁ : |e₁| = 1)
    (hsign : ∀ p₀ p₁ : ℝ, 0 < w₀ * (p₁ - p₀) → 0 < w₁ * (p₁ - p₀) → |p₁ - p₀| < 1 →
      (∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
        b i₀ (p₀ + w₀ * (t + 3), e₀ * s) = γ !₂[t, s / 4, 0]) →
      (∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b i₀ (p₁ + w₁ * (t - 3), e₁ * s) = γ !₂[t, s / 4, 0]) →
      b i₀ '' (uIcc p₀ p₁ ×ˢ Icc (-1 : ℝ) 1) =
        γ '' (S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) → e₀ = e₁) :
    i₁ = i₀ ∧ e₁ = e₀ ∧
      ∃ k : ℤ, IsCell I o b γ i₀ (a₀ - 3 * w₀) w₀ (a₁ + 3 * w₁ + k) w₁ e₀ := by
  have hball : IsCompact standardBall := by
    have h : standardBall =
        (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' (Set.pi univ fun _ => Icc (-3) 3) := by
      ext p
      constructor
      · intro h k _
        exact abs_le.mp (h k)
      · intro h k
        exact abs_le.mpr (h k (mem_univ k))
    rw [h]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hCc : IsClosed (γ '' standardBall) := (hball.image hγ.1.continuous).isClosed
  have hconn : IsPreconnected (γ '' (S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) :=
    ((isPreconnected_Icc.prod isPreconnected_Icc).image _
      hS.contDiff.continuous.continuousOn).image _ hγ.1.continuous.continuousOn
  have hinj : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ t' ∈ Icc (-3 : ℝ) 3, ∀ σ ∈ Icc (-1 : ℝ) 1,
      ∀ σ' ∈ Icc (-1 : ℝ) 1, γ (S (t, σ)) = γ (S (t', σ')) → t = t' ∧ σ = σ' :=
    fun t ht t' ht' σ hσ σ' hσ' h => hS.inj t ht t' ht' σ σ' (abs_le.2 hσ) (abs_le.2 hσ')
      (hγ.2.2 (hS.mem t ht σ (abs_le.2 hσ)) (hS.mem t' ht' σ' (abs_le.2 hσ')) h)
  have hSC : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ σ ∈ Icc (-1 : ℝ) 1, γ (S (t, σ)) ∈ γ '' standardBall :=
    fun t ht σ hσ => ⟨_, hS.mem t ht σ (abs_le.2 hσ), rfl⟩
  have hes : ∀ {e : ℝ}, |e| = 1 → ∀ σ ∈ Icc (-1 : ℝ) 1, |e * σ| ≤ 1 := fun he σ hσ => by
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hσ
  -- the two ends of the strip on the bands
  have hent : ∀ x ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (-1 : ℝ) 1,
      b i₀ (a₀ - 3 * w₀ + w₀ * x, e₀ * σ) = γ (S (x - 3, σ)) := fun x hx σ hσ => by
    rw [hS.flat (x - 3) σ (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]),
      ← hentry (x - 3) ⟨by linarith [hx.1], by linarith [hx.2]⟩ σ hσ]
    congr 2
    ring
  have hext : ∀ x ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (-1 : ℝ) 1,
      b i₁ (a₁ + 3 * w₁ - w₁ * x, e₁ * σ) = γ (S (3 - x, σ)) := fun x hx σ hσ => by
    rw [hS.flat (3 - x) σ (by rw [abs_of_nonneg (by linarith [hx.2])]; linarith [hx.2]),
      ← hexit (3 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ σ hσ]
    congr 2
    ring
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h0s : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the whole picture lies on the band `i₀`
  have hE : ∀ j τ s, |s| ≤ 1 → b j (τ, s) ∈ γ '' standardBall → j = i₀ := by
    intro j τ s hs hmem
    by_contra hne
    have hK : ∀ j' : Fin n, IsClosed (b j' '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := fun j' =>
      ((isCompact_Icc.prod isCompact_Icc).image (hb.1 j').continuous).isClosed
    have hK₂ : IsClosed (⋃ j' ∈ {j' : Fin n | j' ≠ i₀},
        b j' '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      (Set.toFinite _).isClosed_biUnion fun j' _ => hK j'
    have hred : ∀ (j' : Fin n) (τ' s' : ℝ), |s'| ≤ 1 →
        b j' (τ', s') ∈ b j' '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun j' τ' s' hs' => by
      refine ⟨(Int.fract τ', s'),
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hs'⟩, ?_⟩
      have h := hb.apply_add_int j' (Int.fract τ') s' ⌊τ'⌋
      rw [Int.fract_add_floor] at h
      exact h.symm
    have hcov : γ '' (S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ⊆
        b i₀ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
          ⋃ j' ∈ {j' : Fin n | j' ≠ i₀}, b j' '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      rw [← hset]
      rintro x ⟨⟨j', τ', s', hs', rfl⟩, -⟩
      by_cases hj' : j' = i₀
      · subst hj'
        exact Or.inl (hred _ τ' s' hs')
      · exact Or.inr (mem_biUnion (show j' ∈ {j' : Fin n | j' ≠ i₀} from hj')
          (hred j' τ' s' hs'))
    have h1 : (γ '' (S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∩
        b i₀ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)).Nonempty := by
      refine ⟨b i₀ (a₀ - 3 * w₀ + w₀ * 0, e₀ * 0), ?_, hred i₀ _ _ (by simp)⟩
      rw [hent 0 h01 0 h0s]
      exact ⟨_, ⟨(0 - 3, 0), ⟨⟨by norm_num, by norm_num⟩, h0s⟩, rfl⟩, rfl⟩
    have h2 : (γ '' (S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∩
        ⋃ j' ∈ {j' : Fin n | j' ≠ i₀}, b j' '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)).Nonempty := by
      refine ⟨b j (τ, s), ?_, mem_biUnion (show j ∈ {j' : Fin n | j' ≠ i₀} from hne)
        (hred j τ s hs)⟩
      rw [← hset]
      exact ⟨⟨j, τ, s, hs, rfl⟩, hmem⟩
    obtain ⟨x, -, hx₁, hx₂⟩ := isPreconnected_closed_iff.1 hconn _ _ (hK i₀) hK₂ hcov h1 h2
    obtain ⟨⟨τ₁, s₁⟩, ⟨-, hs₁⟩, rfl⟩ := hx₁
    obtain ⟨j', hj', ⟨τ₂, s₂⟩, ⟨-, hs₂⟩, h⟩ := mem_iUnion₂.1 hx₂
    exact hj' (hb.2.2.2.1 j' i₀ τ₂ s₂ τ₁ s₁ (abs_le.2 hs₂) (abs_le.2 hs₁) h).1
  have hi : i₀ = i₁ := by
    refine (hE i₁ (a₁ + 3 * w₁ - w₁ * 0) (e₁ * 0) (by simp) ?_).symm
    rw [hext 0 h01 0 h0s]
    exact hSC _ ⟨by norm_num, by norm_num⟩ 0 h0s
  subst hi
  -- the direction of the entry speed, and the coordinate `u` along the band
  obtain ⟨d, hd, hdw⟩ : ∃ d : ℝ, |d| = 1 ∧ d * w₀ = |w₀| := by
    rcases lt_or_gt_of_ne hw₀ with h | h
    · exact ⟨-1, by norm_num, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, by norm_num, by rw [abs_of_pos h]; ring⟩
  have hdd : d * d = 1 := by
    rcases (abs_eq (zero_le_one' ℝ)).1 hd with h | h <;> rw [h] <;> norm_num
  have hdint : ∀ k : ℤ, ∃ m : ℤ, d * (k : ℝ) = m := fun k => by
    rcases (abs_eq (zero_le_one' ℝ)).1 hd with h | h
    · exact ⟨k, by rw [h, one_mul]⟩
    · exact ⟨-k, by rw [h]; push_cast; ring⟩
  have hw₀pos : 0 < |w₀| := abs_pos.2 hw₀
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℝ, p₀ = a₀ - 3 * w₀ := ⟨_, rfl⟩
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : ℝ, v₁ = d * (a₁ + 3 * w₁ - p₀) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → M, F = fun q => b i₀ (p₀ + d * q.1, q.2) := ⟨_, rfl⟩
  have hFc : Continuous F := by
    rw [hF]
    exact (hb.1 i₀).continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk continuous_snd)
  have hFper : ∀ (u s : ℝ) (k : ℤ), F (u + k, s) = F (u, s) := fun u s k => by
    obtain ⟨m, hm⟩ := hdint k
    rw [hF]
    show b i₀ (p₀ + d * (u + k), s) = b i₀ (p₀ + d * u, s)
    rw [show p₀ + d * (u + k) = p₀ + d * u + m by rw [← hm]; ring]
    exact hb.apply_add_int i₀ _ s m
  have hFfr : ∀ u s : ℝ, F (u, s) = F (Int.fract u, s) := fun u s => by
    have h := hFper (Int.fract u) s ⌊u⌋
    rwa [Int.fract_add_floor] at h
  have hFb : ∀ τ s : ℝ, F (d * (τ - p₀), s) = b i₀ (τ, s) := fun τ s => by
    rw [hF]
    show b i₀ (p₀ + d * (d * (τ - p₀)), s) = b i₀ (τ, s)
    rw [← mul_assoc, hdd, one_mul, add_sub_cancel]
  -- the two windows in the coordinate `u`
  have hFin : ∀ x ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (-1 : ℝ) 1,
      F (|w₀| * x, e₀ * σ) = γ (S (x - 3, σ)) := fun x hx σ hσ => by
    rw [← hent x hx σ hσ, hF]
    show b i₀ (p₀ + d * (|w₀| * x), e₀ * σ) = _
    rw [← hdw, show d * (d * w₀ * x) = d * d * (w₀ * x) by ring, hdd, one_mul, hp₀]
  have hFex : ∀ x ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (-1 : ℝ) 1,
      F (v₁ - d * w₁ * x, e₁ * σ) = γ (S (3 - x, σ)) := fun x hx σ hσ => by
    rw [← hext x hx σ hσ, hF]
    show b i₀ (p₀ + d * (v₁ - d * w₁ * x), e₁ * σ) = _
    rw [hv₁, show d * (d * (a₁ + 3 * w₁ - p₀) - d * w₁ * x) =
      d * d * (a₁ + 3 * w₁ - p₀ - w₁ * x) by ring, hdd, one_mul]
    congr 2
    ring
  -- just before the entry the core is outside the ball
  obtain ⟨ε₀, hε₀, hout⟩ := exists_forall_notMem_of_entry hb hγ hS hset hw₀ he₀ hentry
  have hFout : ∀ u : ℝ, -ε₀ < u → u < 0 → F (u, 0) ∉ γ '' standardBall := fun u hu hu0 => by
    rw [hF]
    refine hout (p₀ + d * u) ?_ ?_
    · rw [show p₀ + d * u - (a₀ - 3 * w₀) = d * u by rw [hp₀]; ring, abs_mul, hd, one_mul,
        abs_lt]
      constructor <;> linarith
    · rw [show (a₀ - 3 * w₀ - (p₀ + d * u)) * w₀ = -u * (d * w₀) by rw [hp₀]; ring, hdw]
      exact mul_pos (by linarith) hw₀pos
  -- a parameter in the ball is interior, or lies on one of the two families of lines
  have hFloc : ∀ u s : ℝ, |s| ≤ 1 → F (u, s) ∈ γ '' standardBall →
      (∀ᶠ q in 𝓝 (u, s), F q ∈ γ '' standardBall) ∨ (∃ k : ℤ, u = k) ∨
        ∃ k : ℤ, u = v₁ + k := by
    intro u s hs hmem
    have hFu : F (u, s) = b i₀ (p₀ + d * u, s) := by rw [hF]
    have hmem' : F (u, s) ∈ bandSet b ∩ γ '' standardBall :=
      ⟨⟨i₀, p₀ + d * u, s, hs, hFu.symm⟩, hmem⟩
    rw [hset] at hmem'
    obtain ⟨-, ⟨⟨t, σ⟩, ⟨ht, hσ⟩, rfl⟩, hq⟩ := hmem'
    have ht : t ∈ Icc (-3 : ℝ) 3 := ht
    have hσ : σ ∈ Icc (-1 : ℝ) 1 := hσ
    rcases eq_or_lt_of_le ht.1 with h3 | h3
    · right; left
      have h := hent 0 h01 σ hσ
      rw [show (0 : ℝ) - 3 = t by rw [← h3]; norm_num, hq, hFu, mul_zero, add_zero, ← hp₀] at h
      obtain ⟨-, -, k, hk⟩ := hb.2.2.2.1 i₀ i₀ p₀ (e₀ * σ) (p₀ + d * u) s (hes he₀ σ hσ) hs h
      obtain ⟨m, hm⟩ := hdint k
      refine ⟨m, ?_⟩
      rw [← hm, show (k : ℝ) = d * u by linarith, ← mul_assoc, hdd, one_mul]
    · rcases eq_or_lt_of_le ht.2 with h3' | h3'
      · right; right
        have h := hext 0 h01 σ hσ
        rw [show (3 : ℝ) - 0 = t by rw [h3']; norm_num, hq, hFu, mul_zero, sub_zero] at h
        obtain ⟨-, -, k, hk⟩ := hb.2.2.2.1 i₀ i₀ (a₁ + 3 * w₁) (e₁ * σ) (p₀ + d * u) s
          (hes he₁ σ hσ) hs h
        obtain ⟨m, hm⟩ := hdint k
        refine ⟨m, ?_⟩
        rw [← hm, hv₁, show (k : ℝ) = d * u - (a₁ + 3 * w₁ - p₀) by linarith,
          show d * (a₁ + 3 * w₁ - p₀) + d * (d * u - (a₁ + 3 * w₁ - p₀)) = d * d * u by ring,
          hdd, one_mul]
      · left
        have hev := eventually_mem_image_standardBall hb hγ (j := i₀) (q := (p₀ + d * u, s))
          (hin t ⟨h3, h3'⟩ σ hσ) (hFu.symm.trans hq.symm)
        have hφ : Continuous fun q : ℝ × ℝ => (p₀ + d * q.1, q.2) :=
          (continuous_const.add (continuous_const.mul continuous_fst)).prodMk continuous_snd
        have := (hφ.tendsto (u, s)).eventually hev
        rw [hF]
        exact this
  -- the exit line is not an entry line
  have hv₁Z : ∀ k : ℤ, v₁ ≠ k := by
    intro k hk
    have h1 := hFex 0 h01 0 h0s
    have h2 := hFin 0 h01 0 h0s
    rw [mul_zero, mul_zero, sub_zero] at h1
    rw [mul_zero, mul_zero] at h2
    have h3 : F (v₁, 0) = F (0, 0) := by
      rw [hk]
      have := hFper 0 0 k
      rwa [zero_add] at this
    rw [h1, h2] at h3
    have := (hinj (3 - 0) ⟨by norm_num, by norm_num⟩ (0 - 3) ⟨by norm_num, by norm_num⟩ 0 h0s 0
      h0s h3).1
    norm_num at this
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℝ, u₁ = Int.fract v₁ := ⟨_, rfl⟩
  have hv₁u : v₁ = u₁ + ⌊v₁⌋ := by rw [hu₁, Int.fract_add_floor]
  have hu₁0 : 0 < u₁ := by
    rcases (Int.fract_nonneg v₁).lt_or_eq with h | h
    · rwa [hu₁]
    · have h' := Int.fract_add_floor v₁
      rw [← h, zero_add] at h'
      exact absurd h'.symm (hv₁Z ⌊v₁⌋)
  have hu₁1 : u₁ < 1 := by
    rw [hu₁]
    exact Int.fract_lt_one v₁
  -- no line crosses the two open pieces
  have hline : ∀ u : ℝ, (0 < u ∧ u < u₁) ∨ (u₁ < u ∧ u < 1) →
      (¬ ∃ k : ℤ, u = k) ∧ ¬ ∃ k : ℤ, u = v₁ + k := by
    intro u hu
    constructor
    · rintro ⟨k, hk⟩
      have h1 : (0 : ℝ) < k := by rw [← hk]; rcases hu with h | h <;> linarith [h.1]
      have h2 : (k : ℝ) < 1 := by rw [← hk]; rcases hu with h | h <;> linarith [h.2]
      have h1' : (0 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    · rintro ⟨k, hk⟩
      have hk' : ((⌊v₁⌋ + k : ℤ) : ℝ) = u - u₁ := by
        push_cast
        linarith
      rcases hu with h | h
      · have h1 : (-1 : ℝ) < ((⌊v₁⌋ + k : ℤ) : ℝ) := by rw [hk']; linarith [h.1]
        have h2 : ((⌊v₁⌋ + k : ℤ) : ℝ) < 0 := by rw [hk']; linarith [h.2]
        have h1' : (-1 : ℤ) < ⌊v₁⌋ + k := by exact_mod_cast h1
        have h2' : ⌊v₁⌋ + k < 0 := by exact_mod_cast h2
        omega
      · have h1 : (0 : ℝ) < ((⌊v₁⌋ + k : ℤ) : ℝ) := by rw [hk']; linarith [h.1]
        have h2 : ((⌊v₁⌋ + k : ℤ) : ℝ) < 1 := by rw [hk']; linarith [h.2]
        have h1' : (0 : ℤ) < ⌊v₁⌋ + k := by exact_mod_cast h1
        have h2' : ⌊v₁⌋ + k < 1 := by exact_mod_cast h2
        omega
  have hclopen : ∀ a c : ℝ, (∀ u ∈ Ioo a c, (0 < u ∧ u < u₁) ∨ (u₁ < u ∧ u < 1)) →
      (∀ q ∈ Ioo a c ×ˢ Icc (-1 : ℝ) 1, F q ∈ γ '' standardBall) ∨
        ∀ q ∈ Ioo a c ×ˢ Icc (-1 : ℝ) 1, F q ∉ γ '' standardBall := by
    intro a c hac
    refine forall_mem_or_forall_notMem_of_eventually hFc hCc
      (isPreconnected_Ioo.prod isPreconnected_Icc) ?_
    rintro ⟨u, s⟩ ⟨hu, hs⟩ hmem
    rcases hFloc u s (abs_le.2 hs) hmem with h | h | h
    · exact h
    · exact absurd h (hline u (hac u hu)).1
    · exact absurd h (hline u (hac u hu)).2
  -- the piece `(0, u₁)` lies in the ball
  have hA : ∀ u ∈ Ioo 0 u₁, ∀ s ∈ Icc (-1 : ℝ) 1, F (u, s) ∈ γ '' standardBall := by
    rcases hclopen 0 u₁ fun u hu => Or.inl hu with h | h
    · exact fun u hu s hs => h (u, s) ⟨hu, hs⟩
    · exfalso
      have hx0 : 0 < min 1 (u₁ / (2 * |w₀|)) := lt_min one_pos (by positivity)
      have hx1 : min 1 (u₁ / (2 * |w₀|)) ≤ 1 := min_le_left _ _
      have hxu : |w₀| * min 1 (u₁ / (2 * |w₀|)) ≤ u₁ / 2 := by
        calc |w₀| * min 1 (u₁ / (2 * |w₀|)) ≤ |w₀| * (u₁ / (2 * |w₀|)) := by
              gcongr
              exact min_le_right _ _
          _ = u₁ / 2 := by field_simp
      refine h (|w₀| * min 1 (u₁ / (2 * |w₀|)), e₀ * 0)
        ⟨⟨mul_pos hw₀pos hx0, by linarith⟩, by rw [mul_zero]; exact h0s⟩ ?_
      rw [hFin _ ⟨hx0.le, hx1⟩ 0 h0s]
      exact hSC _ ⟨by linarith, by linarith⟩ 0 h0s
  -- the piece `(u₁, 1)` misses the ball
  have hB : ∀ u ∈ Ioo u₁ 1, ∀ s ∈ Icc (-1 : ℝ) 1, F (u, s) ∉ γ '' standardBall := by
    rcases hclopen u₁ 1 fun u hu => Or.inr hu with h | h
    · exfalso
      have hδ0 : 0 < min (ε₀ / 2) ((1 - u₁) / 2) := lt_min (by positivity) (by linarith)
      have hδ1 : min (ε₀ / 2) ((1 - u₁) / 2) ≤ ε₀ / 2 := min_le_left _ _
      have hδ2 : min (ε₀ / 2) ((1 - u₁) / 2) ≤ (1 - u₁) / 2 := min_le_right _ _
      have h1 := h (1 - min (ε₀ / 2) ((1 - u₁) / 2), 0) ⟨⟨by linarith, by linarith⟩, h0s⟩
      have h2 := hFper (-min (ε₀ / 2) ((1 - u₁) / 2)) 0 1
      rw [show -min (ε₀ / 2) ((1 - u₁) / 2) + ((1 : ℤ) : ℝ) = 1 - min (ε₀ / 2) ((1 - u₁) / 2) by
        push_cast; ring] at h2
      rw [h2] at h1
      exact hFout _ (by linarith) (by linarith) h1
    · exact fun u hu s hs => h (u, s) ⟨hu, hs⟩
  have hA' : ∀ u ∈ Icc 0 u₁, ∀ s ∈ Icc (-1 : ℝ) 1, F (u, s) ∈ γ '' standardBall := by
    intro u hu s hs
    have hsub : Ioo 0 u₁ ×ˢ Icc (-1 : ℝ) 1 ⊆ F ⁻¹' (γ '' standardBall) :=
      fun q hq => hA q.1 hq.1 q.2 hq.2
    have hcl := closure_minimal hsub (hCc.preimage hFc)
    rw [closure_prod_eq, closure_Ioo hu₁0.ne, isClosed_Icc.closure_eq] at hcl
    exact hcl ⟨hu, hs⟩
  have hchar : ∀ u s : ℝ, s ∈ Icc (-1 : ℝ) 1 →
      (F (u, s) ∈ γ '' standardBall ↔ Int.fract u ≤ u₁) := by
    intro u s hs
    rw [hFfr u s]
    constructor
    · intro h
      by_contra hlt
      exact hB (Int.fract u) ⟨not_le.1 hlt, Int.fract_lt_one u⟩ s hs h
    · intro h
      exact hA' _ ⟨Int.fract_nonneg u, h⟩ s hs
  -- the exit speed points the same way as the entry speed
  have hdne : d ≠ 0 := fun h => by
    rw [h, abs_zero] at hd
    exact zero_ne_one hd
  have hdw₁ : 0 < d * w₁ := by
    by_contra hneg
    have hneg' : d * w₁ < 0 := lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero hdne hw₁)
    obtain ⟨x, hx0, hx1, hxy⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ -(d * w₁) * x ≤ (1 - u₁) / 2 := by
      refine ⟨min 1 ((1 - u₁) / (2 * -(d * w₁))),
        lt_min one_pos (div_pos (by linarith) (by linarith)), min_le_left _ _, ?_⟩
      calc -(d * w₁) * min 1 ((1 - u₁) / (2 * -(d * w₁)))
          ≤ -(d * w₁) * ((1 - u₁) / (2 * -(d * w₁))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
        _ = (1 - u₁) / 2 := by
            have : -(d * w₁) ≠ 0 := by linarith
            field_simp
    have hy0 : 0 < -(d * w₁) * x := mul_pos (by linarith) hx0
    have h2 : F (v₁ - d * w₁ * x, e₁ * 0) ∈ γ '' standardBall := by
      rw [hFex x ⟨hx0.le, hx1⟩ 0 h0s]
      exact hSC _ ⟨by linarith, by linarith⟩ 0 h0s
    rw [mul_zero] at h2
    have h3 := (hchar _ 0 h0s).1 h2
    have h4 : Int.fract (v₁ - d * w₁ * x) = u₁ + -(d * w₁) * x := by
      rw [show v₁ - d * w₁ * x = u₁ + -(d * w₁) * x + ⌊v₁⌋ by linarith, Int.fract_add_intCast]
      exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rw [h4] at h3
    linarith
  -- the two windows are disjoint
  have hbound : |w₀| + d * w₁ < u₁ := by
    by_contra hge
    have hge' : u₁ ≤ |w₀| + d * w₁ := not_lt.1 hge
    have hsum : 0 < |w₀| + d * w₁ := add_pos hw₀pos hdw₁
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = u₁ / (|w₀| + d * w₁) := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by
      rw [hx]
      exact (div_pos hu₁0 hsum).le
    have hx1 : x ≤ 1 := by
      rw [hx]
      exact (div_le_one hsum).2 hge'
    have hxx : |w₀| * x + d * w₁ * x = u₁ := by
      rw [← add_mul, hx]
      field_simp
    have h1 := hFin x ⟨hx0, hx1⟩ 0 h0s
    have h2 := hFex x ⟨hx0, hx1⟩ 0 h0s
    rw [mul_zero] at h1 h2
    have h3 : F (v₁ - d * w₁ * x, 0) = F (|w₀| * x, 0) := by
      rw [← hFper (|w₀| * x) 0 ⌊v₁⌋]
      congr 2
      linarith
    rw [h3, h1] at h2
    have := (hinj (x - 3) ⟨by linarith, by linarith⟩ (3 - x) ⟨by linarith, by linarith⟩ 0 h0s 0
      h0s h2).1
    linarith
  -- the cell
  have hw₁abs : |w₁| = d * w₁ := by
    rw [← abs_of_pos hdw₁, abs_mul, hd, one_mul]
  have hdv : d * v₁ = a₁ + 3 * w₁ - p₀ := by
    rw [hv₁, ← mul_assoc, hdd, one_mul]
  have h0 : 0 < w₀ * (p₀ + d * u₁ - p₀) := by
    rw [show w₀ * (p₀ + d * u₁ - p₀) = d * w₀ * u₁ by ring, hdw]
    exact mul_pos hw₀pos hu₁0
  have h1 : 0 < w₁ * (p₀ + d * u₁ - p₀) := by
    rw [show w₁ * (p₀ + d * u₁ - p₀) = d * w₁ * u₁ by ring]
    exact mul_pos hdw₁ hu₁0
  have habs : |p₀ + d * u₁ - p₀| = u₁ := by
    rw [add_sub_cancel_left, abs_mul, hd, one_mul, abs_of_pos hu₁0]
  have hentry' : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (p₀ + w₀ * (t + 3), e₀ * s) = γ !₂[t, s / 4, 0] := fun t ht s hs => by
    rw [← hentry t ht s hs, hp₀]
    congr 2
    ring
  obtain ⟨m, hdu⟩ : ∃ m : ℤ, d * u₁ = a₁ + 3 * w₁ - p₀ + m := by
    obtain ⟨m, hm⟩ := hdint (-⌊v₁⌋)
    refine ⟨m, ?_⟩
    have h1 : u₁ = v₁ + ((-⌊v₁⌋ : ℤ) : ℝ) := by
      push_cast
      linarith
    rw [h1, mul_add, hdv, hm]
  have hexit' : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (p₀ + d * u₁ + w₁ * (t - 3), e₁ * s) = γ !₂[t, s / 4, 0] := fun t ht s hs => by
    rw [← hexit t ht s hs, ← hb.apply_add_int i₀ (a₁ + w₁ * t) (e₁ * s) m]
    congr 2
    linarith
  have hmemI : ∀ y ∈ Icc 0 u₁, p₀ + d * y ∈ uIcc p₀ (p₀ + d * u₁) := by
    intro y hy
    rw [mem_uIcc]
    rcases (abs_eq (zero_le_one' ℝ)).1 hd with h | h
    · left
      rw [h]
      constructor <;> linarith [hy.1, hy.2]
    · right
      rw [h]
      constructor <;> linarith [hy.1, hy.2]
  have hmemI' : ∀ τ ∈ uIcc p₀ (p₀ + d * u₁), d * (τ - p₀) ∈ Icc 0 u₁ := by
    intro τ hτ
    rw [mem_uIcc] at hτ
    rcases (abs_eq (zero_le_one' ℝ)).1 hd with h | h
    · rw [h] at hτ ⊢
      rcases hτ with hτ | hτ
      · constructor <;> linarith [hτ.1, hτ.2]
      · exfalso
        linarith [hτ.1, hτ.2]
    · rw [h] at hτ ⊢
      rcases hτ with hτ | hτ
      · exfalso
        linarith [hτ.1, hτ.2]
      · constructor <;> linarith [hτ.1, hτ.2]
  have hinter : bandSet b ∩ γ '' standardBall =
      b i₀ '' (uIcc p₀ (p₀ + d * u₁) ×ˢ Icc (-1 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨⟨j, τ, s, hs, rfl⟩, hmem⟩
      have hj := hE j τ s hs hmem
      rw [hj] at hmem ⊢
      have hs' : s ∈ Icc (-1 : ℝ) 1 := abs_le.1 hs
      have h1 : Int.fract (d * (τ - p₀)) ≤ u₁ := (hchar _ s hs').1 (by rw [hFb]; exact hmem)
      refine ⟨(p₀ + d * Int.fract (d * (τ - p₀)), s),
        ⟨hmemI _ ⟨Int.fract_nonneg _, h1⟩, hs'⟩, ?_⟩
      rw [← hFb τ s, hFfr (d * (τ - p₀)) s, hF]
    · rintro ⟨⟨τ, s⟩, ⟨hτ, hs⟩, rfl⟩
      refine ⟨⟨i₀, τ, s, abs_le.2 hs, rfl⟩, ?_⟩
      rw [← hFb τ s]
      exact hA' _ (hmemI' τ hτ) s hs
  have hsign : e₀ = e₁ := hsign p₀ (p₀ + d * u₁) h0 h1
    (by rw [habs]; exact hu₁1) hentry' hexit' (by rw [← hinter, hset])
  refine ⟨rfl, hsign.symm, m, ?_⟩
  rw [show a₁ + 3 * w₁ + (m : ℝ) = p₀ + d * u₁ by linarith, ← hp₀]
  refine ⟨hb, hγ, he₀, h0, h1, by rw [habs]; exact hu₁1,
    by rw [habs, hw₁abs]; exact hbound, hentry', ?_, hinter⟩
  rw [hsign]
  exact hexit'

/-- A cell from the set alone.  If a family of bands meets the oriented ball `γ` exactly in the
image of an embedded strip `S₀` which stays in the open cube except at its two ends, and the two
flat ends of the strip are affine lengthwise pieces of bands of the family (a priori of two
bands, with unrelated speeds and signs), then the two ends lie on one band, with the same
transverse sign, and the ball is a cell of the family: the family meets it in the piece of that
band between the entry parameter `a₀ - 3 * w₀` and a translate by an integer of the exit
parameter `a₁ + 3 * w₁`. -/
theorem isCell_of_isStripOn (hb : IsBandFamily I b) {γ : EuclideanSpace ℝ (Fin 3) → M}
    (hγ : IsOrientedBall o γ) {S₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS₀ : IsStripOn 1 S₀ ℓ)
    (hopen : ∀ t s, |t| < 3 → |s| ≤ 1 → ∀ k, |S₀ (t, s) k| < 3)
    (hset : bandSet b ∩ γ '' standardBall = γ '' (S₀ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    {i₀ i₁ : Fin n} {a₀ w₀ e₀ a₁ w₁ e₁ : ℝ} (hw₀ : w₀ ≠ 0) (he₀ : |e₀| = 1) (hw₁ : w₁ ≠ 0)
    (he₁ : |e₁| = 1)
    (hentry : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (a₀ + w₀ * t, e₀ * s) = γ !₂[t, s / 4, 0])
    (hexit : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (a₁ + w₁ * t, e₁ * s) = γ !₂[t, s / 4, 0]) :
    i₁ = i₀ ∧ e₁ = e₀ ∧
      ∃ k : ℤ, IsCell I o b γ i₀ (a₀ - 3 * w₀) w₀ (a₁ + 3 * w₁ + k) w₁ e₀ :=
  have hin : ∀ t ∈ Ioo (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ k, |S₀ (t, s) k| < 3 :=
    fun t ht s hs => hopen t s (abs_lt.2 ht) (abs_le.2 hs)
  isCell_of_strip_of_sign hb hγ hS₀ hin hset hw₀ he₀ hw₁ hentry hexit he₁
    fun _ _ h0 h1 hlt hen hex hp => sign_eq_of_strip hb hγ hS₀ hin he₀ he₁ h0 h1 hlt hen hex hp

/-- If a family of bands meets the oriented ball `γ` exactly in the image of an embedded strip
`S` which stays in the open cube except at its two ends, and the two flat ends of the strip are
affine lengthwise pieces of bands of the family (a priori of two bands, with unrelated speeds
and signs), then the family passes once through the cell `γ`: the two ends lie on one band, the
family meets the ball in the piece of that band between the entry and the exit parameter, and
the transverse signs at the two ends agree. -/
theorem isCell_of_strip (hb : IsBandFamily I b) {γ : EuclideanSpace ℝ (Fin 3) → M}
    (hγ : IsOrientedBall o γ) {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsStripOn 1 S ℓ)
    (hin : ∀ t ∈ Ioo (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ k, |S (t, s) k| < 3)
    (hset : bandSet b ∩ γ '' standardBall = γ '' (S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    {i₀ i₁ : Fin n} {a₀ w₀ e₀ a₁ w₁ e₁ : ℝ} (hw₀ : w₀ ≠ 0) (he₀ : |e₀| = 1) (hw₁ : w₁ ≠ 0)
    (he₁ : |e₁| = 1)
    (hentry : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (a₀ + w₀ * t, e₀ * s) = γ !₂[t, s / 4, 0])
    (hexit : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (a₁ + w₁ * t, e₁ * s) = γ !₂[t, s / 4, 0]) :
    ∃ p₀ p₁ : ℝ, IsCell I o b γ i₀ p₀ w₀ p₁ w₁ e₀ :=
  let ⟨_, _, _, h⟩ := isCell_of_isStripOn hb hγ hS
    (fun t s ht hs => hin t (abs_lt.1 ht) s (abs_le.1 hs)) hset hw₀ he₀ hw₁ he₁ hentry hexit
  ⟨_, _, h⟩

end Skein.KCF
