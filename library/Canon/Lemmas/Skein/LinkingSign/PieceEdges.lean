/-
The push-off sign of a family of bands glued from pieces.
-/
import Canon.Lemmas.FundamentalGroup.CocycleSeg
import Canon.Lemmas.FundamentalGroup.CocycleTransport
import Canon.Lemmas.Skein.FrameSign.NecklaceCore
import Canon.Lemmas.Skein.LinkingSign.Defs

/-!
# The push-off sign of a necklace of pieces

A family of bands glued from pieces (`Skein.PieceGluing.bandMap`) has one band for each cycle of
the permutation `ν` that sends each piece to the next one, and each band runs through the pieces
of its cycle.  The closed curve of a band at a level `t` is therefore made of the curves of its
pieces at that level, and the product over the bands of the values of a cocycle on these closed
curves is the product over the pieces of its values on the curves of the pieces.  For the level
`t = 1` and a cocycle on the paths off the centre lines this computes the push-off sign.

## Main results

* `Skein.PieceGluing.segOn_eq_prod_range`: the value of a cocycle on a level curve of the band
  of a chain of pieces is the product of its values on the level curves of the pieces.
* `Skein.PieceGluing.prod_segOn_eq_prod`: the product of the values on the level curves of the
  bands of a necklace is the product of the values on the level curves of the pieces.
* `Skein.IsBandFamily.pushOffSign_toPathTransport`: the push-off sign with respect to the path
  transport of a cocycle, as a product of values on the upper edges.
* `Skein.IsBandFamily.pushOffSign_eq_prod_pieces`: the push-off sign of a necklace of pieces.
* `Skein.PieceGluing.coreSet_eq_iUnion_image`: the centre lines of a necklace of pieces are the
  centre lines of the pieces.
-/

open Set Function VanKampen

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace PieceGluing

variable {V : Type*} [TopologicalSpace V] {P : Type*} {R : P → ℝ × ℝ → V} {ℓ : P → ℝ}
  (ν : Equiv.Perm P) {A : Type*} [CommGroup A] {U : Set V} {Ψ : ∀ a b : V, Path a b → A}

/-- **The value on a level curve of the band of a chain of pieces.**  Let `β` be a band which is
the band of a chain of pieces on the closed strip, and let the curve `s ↦ β (s, t)` at a level
`t` of the closed strip be continuous on a period and lie in `U`.  The value of a cocycle inside
`U` on a period of this curve is the product of its values on the curves at the level `t` of the
pieces of the chain. -/
theorem segOn_eq_prod_range (hΨ : IsCocycleOn U Ψ) {ρ : ℝ} (hρ : 0 < ρ) {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ p, m ≤ ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) (p₀ : P)
    (hK : 0 < minimalPeriod ν p₀) {β : ℝ × ℝ → V}
    (hβ : ∀ s t, |t| ≤ 1 → β (s, t) = bandMap R ℓ ν p₀ (s, t)) {t : ℝ} (ht : |t| ≤ 1)
    (hF : ContinuousOn (fun s => β (s, t)) (Icc 0 1)) (hU : ∀ s ∈ Icc (0 : ℝ) 1, β (s, t) ∈ U) :
    segOn Ψ (fun s => β (s, t)) 0 1 = ∏ k ∈ Finset.range (minimalPeriod ν p₀),
      segOn Ψ (fun x => R (ν^[k] p₀) (x, t)) 0 (ℓ (ν^[k] p₀)) := by
  have hℓ : ∀ p, 0 < ℓ p := fun p => hm0.trans_le (hm p)
  have hmono := offset_strictMono ν hℓ p₀
  set K := minimalPeriod ν p₀ with hKdef
  set Λ := offset ℓ ν p₀ K with hΛdef
  have hΛ : 0 < Λ := by
    have := hmono hK
    rwa [offset_zero] at this
  have hle : ∀ k, offset ℓ ν p₀ k / Λ ≤ offset ℓ ν p₀ (k + 1) / Λ := fun k =>
    div_le_div_of_nonneg_right (hmono (Nat.lt_succ_self k)).le hΛ.le
  have ha0 : offset ℓ ν p₀ 0 / Λ = 0 := by rw [offset_zero, zero_div]
  have haK : offset ℓ ν p₀ K / Λ = 1 := div_self hΛ.ne'
  have hmem : ∀ k, k ≤ K → offset ℓ ν p₀ k / Λ ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨div_nonneg (offset_nonneg ν hℓ p₀ k) hΛ.le, (div_le_one hΛ).2 (hmono.monotone hk)⟩
  have hFU : MapsTo (fun s => β (s, t)) (Icc 0 1) U := fun s hs => hU s hs
  -- on the interval of the `k`-th piece the curve of the band is the curve of the piece
  have hpiece : ∀ k, k < K → ∀ y, 0 ≤ y → y ≤ ℓ (ν^[k] p₀) →
      β ((offset ℓ ν p₀ k + y) / Λ, t) = R (ν^[k] p₀) (y, t) := by
    intro k hk y hy0 hy
    rw [hβ _ _ ht]
    exact bandMap_of_piece_closed ν hρ hm0 hm hjoin p₀ hk hy0 hy ht
  -- the rule of Chasles along the subdivision
  have hchasles : ∀ j, j ≤ K → segOn Ψ (fun s => β (s, t)) 0 (offset ℓ ν p₀ j / Λ) =
      ∏ k ∈ Finset.range j,
        segOn Ψ (fun s => β (s, t)) (offset ℓ ν p₀ k / Λ) (offset ℓ ν p₀ (k + 1) / Λ) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [ha0, hΨ.segOn_self (hU 0 (left_mem_Icc.2 zero_le_one)), Finset.prod_range_zero]
    | succ j ih =>
      intro hj
      rw [Finset.prod_range_succ, ← ih (Nat.le_of_succ_le hj)]
      exact (hΨ.segOn_mul_segOn ordConnected_Icc hF hFU (left_mem_Icc.2 zero_le_one)
        (hmem j (Nat.le_of_succ_le hj)) (hmem (j + 1) hj)).symm
  have h1 := hchasles K le_rfl
  rw [haK] at h1
  rw [h1]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk : k < K := Finset.mem_range.1 hk
  have hsub : Icc (offset ℓ ν p₀ k / Λ) (offset ℓ ν p₀ (k + 1) / Λ) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (hmem k hk.le).1 (hmem (k + 1) hk).2
  have hmaps : MapsTo (fun x : ℝ => (offset ℓ ν p₀ k + x) / Λ) (Icc 0 (ℓ (ν^[k] p₀)))
      (Icc (offset ℓ ν p₀ k / Λ) (offset ℓ ν p₀ (k + 1) / Λ)) := by
    intro x hx
    rw [offset_succ]
    exact ⟨div_le_div_of_nonneg_right (by linarith [hx.1]) hΛ.le,
      div_le_div_of_nonneg_right (by linarith [hx.2]) hΛ.le⟩
  -- the curve of the `k`-th piece is continuous on its segment and lies in `U`
  have hGeq : ∀ x ∈ Icc 0 (ℓ (ν^[k] p₀)),
      R (ν^[k] p₀) (x, t) = β ((offset ℓ ν p₀ k + x) / Λ, t) := fun x hx =>
    (hpiece k hk x hx.1 hx.2).symm
  have hG : ContinuousOn (fun x => R (ν^[k] p₀) (x, t)) (Icc 0 (ℓ (ν^[k] p₀))) := by
    have hc : ContinuousOn (fun x : ℝ => β ((offset ℓ ν p₀ k + x) / Λ, t))
        (Icc 0 (ℓ (ν^[k] p₀))) :=
      hF.comp (by fun_prop) fun x hx => hsub (hmaps hx)
    exact hc.congr hGeq
  have hGU : MapsTo (fun x => R (ν^[k] p₀) (x, t)) (Icc 0 (ℓ (ν^[k] p₀))) U := by
    intro x hx
    change R (ν^[k] p₀) (x, t) ∈ U
    rw [hGeq x hx]
    exact hU _ (hsub (hmaps hx))
  have hθ : MapsTo (fun s : ℝ => -offset ℓ ν p₀ k + Λ * s)
      (uIcc (offset ℓ ν p₀ k / Λ) (offset ℓ ν p₀ (k + 1) / Λ)) (Icc 0 (ℓ (ν^[k] p₀))) := by
    intro s hs
    rw [uIcc_of_le (hle k)] at hs
    have hs1 := (div_le_iff₀ hΛ).1 hs.1
    have hs2 := (le_div_iff₀ hΛ).1 hs.2
    rw [offset_succ] at hs2
    exact ⟨by linarith, by linarith⟩
  have e1 : -offset ℓ ν p₀ k + Λ * (offset ℓ ν p₀ k / Λ) = 0 := by
    field_simp
    ring
  have e2 : -offset ℓ ν p₀ k + Λ * (offset ℓ ν p₀ (k + 1) / Λ) = ℓ (ν^[k] p₀) := by
    rw [offset_succ]
    field_simp
    ring
  have h3 : segOn Ψ (fun s => β (s, t)) (offset ℓ ν p₀ k / Λ) (offset ℓ ν p₀ (k + 1) / Λ) =
      segOn Ψ (fun s => R (ν^[k] p₀) (-offset ℓ ν p₀ k + Λ * s, t))
        (offset ℓ ν p₀ k / Λ) (offset ℓ ν p₀ (k + 1) / Λ) := by
    refine segOn_congr Ψ fun s hs => ?_
    have hs' := hθ hs
    have h4 := hpiece k hk _ hs'.1 hs'.2
    have h5 : (offset ℓ ν p₀ k + (-offset ℓ ν p₀ k + Λ * s)) / Λ = s := by
      field_simp
      ring
    rw [h5] at h4
    exact h4
  rw [h3, hΨ.segOn_comp (F := fun x => R (ν^[k] p₀) (x, t)) ordConnected_Icc hG hGU
    (by fun_prop) hθ, e1, e2]

/-- **The values on the level curves of a necklace of pieces.**  Let finitely many pieces `R p`,
of lengths `ℓ p`, each continued by the piece `R (ν p)`, be given, with bands `b i` which are the
bands of the chains of pieces starting at points `rep i`, one in each cycle of `ν`, and let the
curves of the bands at a level `t` of the closed strip be continuous on a period and lie in `U`.
The product over the bands of the values of a cocycle inside `U` on the periods of these curves
is the product over the pieces of its values on the curves of the pieces at the level `t`. -/
theorem prod_segOn_eq_prod [Fintype P] (hΨ : IsCocycleOn U Ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) {n : ℕ}
    (rep : Fin n → P) (hrep1 : ∀ p, ∃ j k, ν^[k] (rep j) = p)
    (hrep2 : ∀ j j' k k', ν^[k] (rep j) = ν^[k'] (rep j') → j = j') {b : Fin n → ℝ × ℝ → V}
    (hb : ∀ i s t, |t| ≤ 1 → b i (s, t) = bandMap R ℓ ν (rep i) (s, t)) {t : ℝ} (ht : |t| ≤ 1)
    (hF : ∀ i, ContinuousOn (fun s => b i (s, t)) (Icc 0 1))
    (hU : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, b i (s, t) ∈ U) :
    ∏ i, segOn Ψ (fun s => b i (s, t)) 0 1 = ∏ p, segOn Ψ (fun x => R p (x, t)) 0 (ℓ p) := by
  classical
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p, m ≤ ℓ p := by
    rcases isEmpty_or_nonempty P with hP | hP
    · exact ⟨1, one_pos, fun p => isEmptyElim p⟩
    · obtain ⟨p₁, -, hp₁⟩ := Finset.exists_min_image Finset.univ ℓ Finset.univ_nonempty
      exact ⟨ℓ p₁, hℓ p₁, fun p => hp₁ p (Finset.mem_univ p)⟩
  rw [← prod_prod_range_minimalPeriod ν rep hrep1 hrep2
    fun p => segOn Ψ (fun x => R p (x, t)) 0 (ℓ p)]
  exact Finset.prod_congr rfl fun i _ =>
    segOn_eq_prod_range ν hΨ hρ hm0 hm hjoin (rep i) (minimalPeriod_pos ν (rep i)) (hb i) ht
      (hF i) (hU i)

omit [TopologicalSpace V] in
/-- Every point of a piece of a necklace of pieces, at a parameter of its closed interval and at
a level of the closed strip, is a point of one of the bands of the necklace at the same
level. -/
theorem exists_band_eq_piece [Finite P] {ρ : ℝ} (hρ : 0 < ρ) (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) {n : ℕ}
    (rep : Fin n → P) (hrep1 : ∀ p, ∃ j k, ν^[k] (rep j) = p) {b : Fin n → ℝ × ℝ → V}
    (hb : ∀ i s t, |t| ≤ 1 → b i (s, t) = bandMap R ℓ ν (rep i) (s, t)) (p : P) {y : ℝ}
    (hy0 : 0 ≤ y) (hy : y ≤ ℓ p) {t : ℝ} (ht : |t| ≤ 1) : ∃ i s, b i (s, t) = R p (y, t) := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p, m ≤ ℓ p := by
    obtain ⟨p₁, -, hp₁⟩ := Finset.exists_min_image Finset.univ ℓ ⟨p, Finset.mem_univ p⟩
    exact ⟨ℓ p₁, hℓ p₁, fun p => hp₁ p (Finset.mem_univ p)⟩
  obtain ⟨i, k, rfl⟩ := hrep1 p
  obtain ⟨s, h⟩ := exists_bandMap_eq_iterate (R := R) ν hρ hm0 hm hjoin (rep i)
    (minimalPeriod_pos ν (rep i)) k hy0 hy ht
  exact ⟨i, s, by rw [hb i s t ht, h]⟩

omit [TopologicalSpace V] in
/-- The centre lines of a necklace of pieces are the centre lines of the pieces. -/
theorem coreSet_eq_iUnion_image [Finite P] {ρ : ℝ} (hρ : 0 < ρ) (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) {n : ℕ}
    (rep : Fin n → P) (hrep1 : ∀ p, ∃ j k, ν^[k] (rep j) = p) {b : Fin n → ℝ × ℝ → V}
    (hb : ∀ i s t, |t| ≤ 1 → b i (s, t) = bandMap R ℓ ν (rep i) (s, t)) :
    coreSet b = ⋃ p, (fun x => R p (x, 0)) '' Icc 0 (ℓ p) := by
  classical
  have := Fintype.ofFinite P
  ext x
  simp only [coreSet, mem_ofPred_eq, mem_iUnion, mem_image, mem_Icc]
  constructor
  · rintro ⟨i, s, rfl⟩
    obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p, m ≤ ℓ p := by
      obtain ⟨p₁, -, hp₁⟩ := Finset.exists_min_image Finset.univ ℓ
        ⟨rep i, Finset.mem_univ (rep i)⟩
      exact ⟨ℓ p₁, hℓ p₁, fun p => hp₁ p (Finset.mem_univ p)⟩
    obtain ⟨k, -, y, hy0, hy, -, h1⟩ := bandMap_eq_piece (R := R) ν hm0 hm (rep i)
      (minimalPeriod_pos ν (rep i)) s 0
    exact ⟨_, y, ⟨hy0, hy.le⟩, by rw [hb i s 0 (by simp), h1]⟩
  · rintro ⟨p, y, ⟨hy0, hy⟩, rfl⟩
    exact exists_band_eq_piece ν hρ hℓ hjoin rep hrep1 hb p hy0 hy (by simp)

end PieceGluing

namespace IsBandFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {b : Fin n → ℝ × ℝ → M}

/-- The push-off sign of a family of bands with respect to the path transport of a cocycle on
the paths off the centre lines is the product of the values of the cocycle on the upper edges of
the bands. -/
theorem pushOffSign_toPathTransport (hb : IsBandFamily I b) {Ψ : ∀ a b : M, Path a b → ℤˣ}
    (hΨ : IsCocycleOn (coreSet b)ᶜ Ψ) :
    hb.pushOffSign hΨ.toPathTransport = ∏ i, segOn Ψ (fun s => b i (s, 1)) 0 1 := by
  unfold pushOffSign
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hΨ.toPathTransport_toFun]
  exact (segOn_zero_one_eq Ψ ((hb.edgeLoop i).map continuous_subtype_val) fun t => rfl).symm

/-- **The push-off sign of a necklace of pieces.**  Let the family of bands `b` be glued from
finitely many pieces `R p`, of lengths `ℓ p`, each continued by the piece `R (ν p)`: the band
`b i` is on the closed strip the band of the chain of pieces starting at `rep i`, one in each
cycle of `ν`.  The push-off sign of `b` with respect to the path transport of a cocycle on the
paths off the centre lines is the product over the pieces of the values of the cocycle on the
upper edges of the pieces. -/
theorem pushOffSign_eq_prod_pieces (hb : IsBandFamily I b) {Ψ : ∀ a b : M, Path a b → ℤˣ}
    (hΨ : IsCocycleOn (coreSet b)ᶜ Ψ) {P : Type*} [Fintype P] {R : P → ℝ × ℝ → M} {ℓ : P → ℝ}
    (ν : Equiv.Perm P) {ρ : ℝ} (hρ : 0 < ρ) (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t))
    (rep : Fin n → P) (hrep1 : ∀ p, ∃ j k, ν^[k] (rep j) = p)
    (hrep2 : ∀ j j' k k', ν^[k] (rep j) = ν^[k'] (rep j') → j = j')
    (hbR : ∀ i s t, |t| ≤ 1 → b i (s, t) = PieceGluing.bandMap R ℓ ν (rep i) (s, t)) :
    hb.pushOffSign hΨ.toPathTransport = ∏ p, segOn Ψ (fun x => R p (x, 1)) 0 (ℓ p) := by
  rw [hb.pushOffSign_toPathTransport hΨ]
  refine PieceGluing.prod_segOn_eq_prod ν hΨ hρ hℓ hjoin rep hrep1 hrep2 hbR (by simp)
    (fun i => ?_) fun i s _ => hb.notMem_coreSet i s (by simp) one_ne_zero
  exact ((hb.1 i).continuous.comp (by fun_prop)).continuousOn

/-- A point of a piece of a necklace of pieces which is not on the centre line of the piece is
on no centre line of the bands of the necklace. -/
theorem piece_notMem_coreSet (hb : IsBandFamily I b) {P : Type*} [Finite P]
    {R : P → ℝ × ℝ → M} {ℓ : P → ℝ} (ν : Equiv.Perm P) {ρ : ℝ} (hρ : 0 < ρ) (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t))
    (rep : Fin n → P) (hrep1 : ∀ p, ∃ j k, ν^[k] (rep j) = p)
    (hbR : ∀ i s t, |t| ≤ 1 → b i (s, t) = PieceGluing.bandMap R ℓ ν (rep i) (s, t)) (p : P)
    {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ ℓ p) {t : ℝ} (ht : |t| ≤ 1) (ht0 : t ≠ 0) :
    R p (y, t) ∉ coreSet b := by
  obtain ⟨i, s, h⟩ := PieceGluing.exists_band_eq_piece ν hρ hℓ hjoin rep hrep1 hbR p hy0 hy ht
  rw [← h]
  exact hb.notMem_coreSet i s ht ht0

end IsBandFamily

end Skein
