/-
A lifted simple closed curve from two arcs.
-/
import Canon.Lemmas.Skein.Punctured.Basic

/-!
# A lifted simple closed curve from two arcs

Two smooth arcs `A` on `[a, b]` and `B` on `[b, a + L]` of the plane which agree near `b`, and
such that `B` near `a + L` is the translate of `A` near `a` by an integer vector `w`, fit together
to a curve `Γ` with `Γ (σ + 1) = Γ σ + w`.  If the arcs are immersed, avoid the lattice and have
no coincidences modulo the lattice, `Γ` is the lift of a simple closed curve of the punctured
torus.

## Main results

* `Skein.Punctured.exists_isPLoop_of_pieces`: the curve made of the two arcs.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

/-- The curve made of two arcs `A` and `B`: on the `k`-th period, `k = ⌊σ⌋`, it is the translate
by `k • W` of `A u` if `u < b` and of `B u` otherwise, where `u = a + L * (σ - k)`. -/
def piecesCurve (A B : ℝ → ℝ × ℝ) (W : ℝ × ℝ) (a b L : ℝ) (σ : ℝ) : ℝ × ℝ :=
  (if a + L * (σ - ⌊σ⌋) < b then A (a + L * (σ - ⌊σ⌋)) else B (a + L * (σ - ⌊σ⌋))) +
    ((⌊σ⌋ : ℤ) : ℝ) • W

/-- The curve made of two arcs advances by `W` in one turn. -/
theorem piecesCurve_add_one (A B : ℝ → ℝ × ℝ) (W : ℝ × ℝ) (a b L : ℝ) (σ : ℝ) :
    piecesCurve A B W a b L (σ + 1) = piecesCurve A B W a b L σ + W := by
  simp only [piecesCurve, Int.floor_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub,
    add_smul, one_smul, add_assoc]

/-- Near a parameter whose point lies on the first arc, the end `b` included and the end `a`
excluded, the curve made of two arcs is a translate of the first arc. -/
theorem piecesCurve_eventuallyEq_left {A B : ℝ → ℝ × ℝ} (W : ℝ × ℝ) {a b L : ℝ}
    (hb : A =ᶠ[𝓝 b] B) {σ : ℝ} (h0 : (⌊σ⌋ : ℝ) < σ) (h1 : a + L * (σ - ⌊σ⌋) ≤ b) :
    piecesCurve A B W a b L =ᶠ[𝓝 σ]
      fun τ => A (a + L * (τ - ⌊σ⌋)) + ((⌊σ⌋ : ℤ) : ℝ) • W := by
  have hfl : ∀ᶠ τ in 𝓝 σ, ⌊τ⌋ = ⌊σ⌋ := by
    filter_upwards [Ioo_mem_nhds h0 (Int.lt_floor_add_one σ)] with τ hτ
    exact Int.floor_eq_iff.2 ⟨hτ.1.le, hτ.2⟩
  have hP : ∀ᶠ x in 𝓝 (a + L * (σ - ⌊σ⌋)), (if x < b then A x else B x) = A x := by
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h]
      filter_upwards [hb] with x hx
      split_ifs
      · rfl
      · exact hx.symm
    · filter_upwards [eventually_lt_nhds h] with x hx
      rw [if_pos hx]
  have hg : Continuous fun τ : ℝ => a + L * (τ - ⌊σ⌋) := by fun_prop
  filter_upwards [hfl, hg.continuousAt.eventually hP] with τ hτ hτ'
  simp only [piecesCurve, hτ]
  rw [hτ']

/-- Near a parameter whose point lies on the second arc, the end `b` included, the curve made of
two arcs is a translate of the second arc. -/
theorem piecesCurve_eventuallyEq_right {A B : ℝ → ℝ × ℝ} (W : ℝ × ℝ) {a b L : ℝ}
    (hb : A =ᶠ[𝓝 b] B) {σ : ℝ} (h0 : (⌊σ⌋ : ℝ) < σ) (h1 : b ≤ a + L * (σ - ⌊σ⌋)) :
    piecesCurve A B W a b L =ᶠ[𝓝 σ]
      fun τ => B (a + L * (τ - ⌊σ⌋)) + ((⌊σ⌋ : ℤ) : ℝ) • W := by
  have hfl : ∀ᶠ τ in 𝓝 σ, ⌊τ⌋ = ⌊σ⌋ := by
    filter_upwards [Ioo_mem_nhds h0 (Int.lt_floor_add_one σ)] with τ hτ
    exact Int.floor_eq_iff.2 ⟨hτ.1.le, hτ.2⟩
  have hP : ∀ᶠ x in 𝓝 (a + L * (σ - ⌊σ⌋)), (if x < b then A x else B x) = B x := by
    rcases eq_or_lt_of_le h1 with h | h
    · rw [← h]
      filter_upwards [hb] with x hx
      split_ifs
      · exact hx
      · rfl
    · filter_upwards [eventually_gt_nhds h] with x hx
      rw [if_neg (not_lt.2 hx.le)]
  have hg : Continuous fun τ : ℝ => a + L * (τ - ⌊σ⌋) := by fun_prop
  filter_upwards [hfl, hg.continuousAt.eventually hP] with τ hτ hτ'
  simp only [piecesCurve, hτ]
  rw [hτ']

/-- Near an integer parameter, the curve made of two arcs is a translate of the first arc, if
the second arc continues the translate of the first one there. -/
theorem piecesCurve_eventuallyEq_intCast {A B : ℝ → ℝ × ℝ} {W : ℝ × ℝ} {a b L : ℝ}
    (hab : a < b) (hbL : b < a + L)
    (ha : (fun u => B (u + L)) =ᶠ[𝓝 a] fun u => A u + W) (k : ℤ) :
    piecesCurve A B W a b L =ᶠ[𝓝 (k : ℝ)] fun τ => A (a + L * (τ - k)) + (k : ℝ) • W := by
  have hg : Continuous fun τ : ℝ => a + L * (τ - k) := by fun_prop
  have hgt : Filter.Tendsto (fun τ : ℝ => a + L * (τ - k)) (𝓝 (k : ℝ)) (𝓝 a) := by
    have h := hg.tendsto (k : ℝ)
    simpa using h
  have e1 : ∀ᶠ τ in 𝓝 (k : ℝ), a + L * (τ - k) < b := hgt.eventually (eventually_lt_nhds hab)
  have e2 : ∀ᶠ τ in 𝓝 (k : ℝ), b < a + L * (τ - k) + L :=
    hgt.eventually ((continuous_add_const L).continuousAt.eventually (eventually_gt_nhds hbL))
  have e3 : ∀ᶠ τ in 𝓝 (k : ℝ), B (a + L * (τ - k) + L) = A (a + L * (τ - k)) + W :=
    hgt.eventually ha
  filter_upwards [e1, e2, e3, Ioo_mem_nhds (sub_one_lt (k : ℝ)) (lt_add_one (k : ℝ))]
    with τ h1 h2 h3 hτ
  rcases le_or_gt (k : ℝ) τ with hk | hk
  · have hfl : ⌊τ⌋ = k := Int.floor_eq_iff.2 ⟨hk, hτ.2⟩
    simp only [piecesCurve, hfl]
    rw [if_pos h1]
  · have hfl : ⌊τ⌋ = k - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; exact hτ.1.le, by push_cast; linarith⟩
    have hu : a + L * (τ - ((k - 1 : ℤ) : ℝ)) = a + L * (τ - k) + L := by push_cast; ring
    simp only [piecesCurve, hfl]
    rw [hu, if_neg (not_lt.2 h2.le), h3]
    push_cast
    rw [sub_smul, one_smul]
    abel

/-- **A lifted simple closed curve from two arcs.**  Let `A`, `B` be smooth curves of the plane
with `A = B` near `b` and `B (u + L) = A u + w` for `u` near `a`, where `a < b < a + L`.  If `A`
on `[a, b]` and `B` on `[b, a + L]` have non-vanishing velocity and avoid the lattice, and the
points of `A` on `[a, b)` and of `B` on `[b, a + L)` are pairwise distinct modulo the lattice,
then there is a lifted simple closed curve `Γ` advancing by `w` each of whose points is a
translate by a multiple of `w` of a point of one of the two arcs, and which passes through each
point `A u`, `a < u < b`, with the velocity `L • deriv A u`. -/
theorem exists_isPLoop_of_pieces {A B : ℝ → ℝ × ℝ} {w : ℤ × ℤ} {a b L : ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hab : a < b) (hbL : b < a + L)
    (hb : A =ᶠ[𝓝 b] B)
    (ha : (fun u => B (u + L)) =ᶠ[𝓝 a] fun u => A u + ((w.1 : ℝ), (w.2 : ℝ)))
    (hA' : ∀ u ∈ Icc a b, deriv A u ≠ 0) (hB' : ∀ u ∈ Icc b (a + L), deriv B u ≠ 0)
    (hAoff : ∀ u ∈ Icc a b, A u ∉ lattice) (hBoff : ∀ u ∈ Icc b (a + L), B u ∉ lattice)
    (hAA : ∀ u ∈ Ico a b, ∀ u' ∈ Ico a b, A u - A u' ∈ lattice → u = u')
    (hBB : ∀ u ∈ Ico b (a + L), ∀ u' ∈ Ico b (a + L), B u - B u' ∈ lattice → u = u')
    (hAB : ∀ u ∈ Ico a b, ∀ u' ∈ Ico b (a + L), A u - B u' ∉ lattice) :
    ∃ Γ : ℝ → ℝ × ℝ, IsPLoop Γ w ∧
      (∀ σ, ∃ (k : ℤ) (u : ℝ),
        (u ∈ Ico a b ∧ Γ σ = A u + (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ))) ∨
        (u ∈ Ico b (a + L) ∧ Γ σ = B u + (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)))) ∧
      ∀ u ∈ Ioo a b, ∃ σ, Γ σ = A u ∧ deriv Γ σ = L • deriv A u := by
  have hL : 0 < L := by linarith
  set W : ℝ × ℝ := ((w.1 : ℝ), (w.2 : ℝ)) with hW
  have hWmem : ∀ k : ℤ, (k : ℝ) • W ∈ lattice := fun k => ⟨(k * w.1, k * w.2), by simp [hW]⟩
  -- the parameter on the arcs lies in `[a, a + L)`
  have hu0 : ∀ σ : ℝ, a ≤ a + L * (σ - ⌊σ⌋) := fun σ =>
    le_add_of_nonneg_right (mul_nonneg hL.le (sub_nonneg.2 (Int.floor_le σ)))
  have hu1 : ∀ σ : ℝ, a + L * (σ - ⌊σ⌋) < a + L := fun σ => by
    have h := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one σ)) hL
    linarith
  -- the value of the curve
  have hval : ∀ σ : ℝ,
      (a + L * (σ - ⌊σ⌋) < b ∧ piecesCurve A B W a b L σ =
        A (a + L * (σ - ⌊σ⌋)) + ((⌊σ⌋ : ℤ) : ℝ) • W) ∨
      (b ≤ a + L * (σ - ⌊σ⌋) ∧ piecesCurve A B W a b L σ =
        B (a + L * (σ - ⌊σ⌋)) + ((⌊σ⌋ : ℤ) : ℝ) • W) := by
    intro σ
    rcases lt_or_ge (a + L * (σ - ⌊σ⌋)) b with h | h
    · exact Or.inl ⟨h, by simp only [piecesCurve, if_pos h]⟩
    · exact Or.inr ⟨h, by simp only [piecesCurve, if_neg (not_lt.2 h)]⟩
  -- the curve near a parameter
  have hloc : ∀ σ : ℝ,
      (a + L * (σ - ⌊σ⌋) ≤ b ∧ piecesCurve A B W a b L =ᶠ[𝓝 σ]
        fun τ => A (a + L * (τ - ⌊σ⌋)) + ((⌊σ⌋ : ℤ) : ℝ) • W) ∨
      (b ≤ a + L * (σ - ⌊σ⌋) ∧ piecesCurve A B W a b L =ᶠ[𝓝 σ]
        fun τ => B (a + L * (τ - ⌊σ⌋)) + ((⌊σ⌋ : ℤ) : ℝ) • W) := by
    intro σ
    rcases eq_or_lt_of_le (Int.floor_le σ) with h0 | h0
    · have hz : σ - ⌊σ⌋ = 0 := by linarith
      have h := piecesCurve_eventuallyEq_intCast hab hbL ha ⌊σ⌋
      have hσ : 𝓝 ((⌊σ⌋ : ℤ) : ℝ) = 𝓝 σ := by rw [h0]
      rw [hσ] at h
      exact Or.inl ⟨by rw [hz, mul_zero, add_zero]; exact hab.le, h⟩
    · rcases le_total (a + L * (σ - ⌊σ⌋)) b with h1 | h1
      · exact Or.inl ⟨h1, piecesCurve_eventuallyEq_left W hb h0 h1⟩
      · exact Or.inr ⟨h1, piecesCurve_eventuallyEq_right W hb h0 h1⟩
  -- the velocity of a reparametrised and translated arc
  have hder : ∀ F : ℝ → ℝ × ℝ, ContDiff ℝ ∞ F → ∀ (σ : ℝ) (k : ℤ) (c : ℝ × ℝ),
      HasDerivAt (fun τ => F (a + L * (τ - k)) + c) (L • deriv F (a + L * (σ - k))) σ := by
    intro F hF σ k c
    have hg : HasDerivAt (fun τ : ℝ => a + L * (τ - k)) L σ := by
      simpa using (((hasDerivAt_id σ).sub_const (k : ℝ)).const_mul L).const_add a
    have hF' : HasDerivAt F (deriv F (a + L * (σ - k))) (a + L * (σ - k)) :=
      (hF.differentiable (by simp)).differentiableAt.hasDerivAt
    exact (hF'.scomp σ hg).add_const c
  -- translates by multiples of `W` do not matter modulo the lattice
  have key : ∀ (p p' : ℝ × ℝ) (k k' : ℤ),
      p + (k : ℝ) • W - (p' + (k' : ℝ) • W) ∈ lattice → p - p' ∈ lattice := by
    intro p p' k k' h
    have h2 : p - p' = p + (k : ℝ) • W - (p' + (k' : ℝ) • W) - ((k : ℝ) • W - (k' : ℝ) • W) := by
      abel
    rw [h2]
    exact lattice.sub_mem h (lattice.sub_mem (hWmem k) (hWmem k'))
  refine ⟨piecesCurve A B W a b L, ⟨?_, fun s => piecesCurve_add_one A B W a b L s, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · -- smoothness
    refine contDiff_iff_contDiffAt.2 fun σ => ?_
    have hg : ContDiff ℝ ∞ fun τ : ℝ => a + L * (τ - ⌊σ⌋) := by fun_prop
    rcases hloc σ with ⟨-, h⟩ | ⟨-, h⟩
    · exact ((hA.comp hg).add contDiff_const).contDiffAt.congr_of_eventuallyEq h
    · exact ((hB.comp hg).add contDiff_const).contDiffAt.congr_of_eventuallyEq h
  · -- the velocity does not vanish
    intro σ
    rcases hloc σ with ⟨h1, h⟩ | ⟨h1, h⟩
    · rw [h.deriv_eq, (hder A hA σ ⌊σ⌋ _).deriv]
      exact smul_ne_zero hL.ne' (hA' _ ⟨hu0 σ, h1⟩)
    · rw [h.deriv_eq, (hder B hB σ ⌊σ⌋ _).deriv]
      exact smul_ne_zero hL.ne' (hB' _ ⟨h1, (hu1 σ).le⟩)
  · -- the curve avoids the lattice
    intro σ hmem
    rcases hval σ with ⟨h1, h⟩ | ⟨h1, h⟩
    · rw [h] at hmem
      exact hAoff _ ⟨hu0 σ, h1.le⟩ ((lattice.add_mem_cancel_right (hWmem _)).1 hmem)
    · rw [h] at hmem
      exact hBoff _ ⟨h1, (hu1 σ).le⟩ ((lattice.add_mem_cancel_right (hWmem _)).1 hmem)
  · -- coincidences modulo the lattice
    intro σ σ' hmem
    have huu : a + L * (σ - ⌊σ⌋) = a + L * (σ' - ⌊σ'⌋) := by
      rcases hval σ with ⟨h1, h⟩ | ⟨h1, h⟩ <;> rcases hval σ' with ⟨h1', h'⟩ | ⟨h1', h'⟩ <;>
        rw [h, h'] at hmem
      · exact hAA _ ⟨hu0 σ, h1⟩ _ ⟨hu0 σ', h1'⟩ (key _ _ _ _ hmem)
      · exact absurd (key _ _ _ _ hmem) (hAB _ ⟨hu0 σ, h1⟩ _ ⟨h1', hu1 σ'⟩)
      · have h3 := lattice.neg_mem (key _ _ _ _ hmem)
        rw [neg_sub] at h3
        exact absurd h3 (hAB _ ⟨hu0 σ', h1'⟩ _ ⟨h1, hu1 σ⟩)
      · exact hBB _ ⟨h1, hu1 σ⟩ _ ⟨h1', hu1 σ'⟩ (key _ _ _ _ hmem)
    have hfr : σ - ⌊σ⌋ = σ' - ⌊σ'⌋ := mul_left_cancel₀ hL.ne' (add_left_cancel huu)
    refine ⟨⌊σ'⌋ - ⌊σ⌋, ?_⟩
    push_cast
    linarith
  · -- each point is a translate of a point of one of the arcs
    intro σ
    rcases hval σ with ⟨h1, h⟩ | ⟨h1, h⟩
    · exact ⟨⌊σ⌋, _, Or.inl ⟨⟨hu0 σ, h1⟩, h⟩⟩
    · exact ⟨⌊σ⌋, _, Or.inr ⟨⟨h1, hu1 σ⟩, h⟩⟩
  · -- the curve passes through the points of the first arc
    intro u hu
    have hσ0 : 0 < (u - a) / L := div_pos (sub_pos.2 hu.1) hL
    have hσ1 : (u - a) / L < 1 := by
      rw [div_lt_one hL]
      linarith [hu.2]
    have hfl : ⌊(u - a) / L⌋ = 0 := Int.floor_eq_iff.2 ⟨by simpa using hσ0.le, by simpa using hσ1⟩
    have hLσ : a + L * ((u - a) / L - ((⌊(u - a) / L⌋ : ℤ) : ℝ)) = u := by
      rw [hfl, Int.cast_zero, sub_zero, mul_div_cancel₀ _ hL.ne']
      ring
    refine ⟨(u - a) / L, ?_, ?_⟩
    · rcases hval ((u - a) / L) with ⟨h1, h⟩ | ⟨h1, h⟩
      · rw [h, hLσ, hfl, Int.cast_zero, zero_smul, add_zero]
      · rw [hLσ] at h1
        exact absurd hu.2 (not_lt.2 h1)
    · have h0 : ((⌊(u - a) / L⌋ : ℤ) : ℝ) < (u - a) / L := by rw [hfl]; simpa using hσ0
      have h := piecesCurve_eventuallyEq_left W hb h0 (by rw [hLσ]; exact hu.2.le)
      rw [h.deriv_eq, (hder A hA _ _ _).deriv, hLσ]

end Skein.Punctured
