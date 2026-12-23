/-
The crossing number of the closed runs at a saddle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandRoute
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.FootStrip
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SaddleChord
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SaddleSide

/-!
# The crossing number at a saddle

Just above a saddle the arcs `k` and `k + 1` pass the ends of the segment across. Their chord is
not on the side of the meridian discs, as they differ in parity, so a map to the circle of the
level off the knot counts the crossings of the foot strip: a closed run of least length through
`k` or `k + 1` winds once, in one direction or the other, and one through neither not at all.

## Main results

* `Manifold3.SeifertIsotopy.IsStripSide.exists_saddleDegree`
-/

open Set Function Filter Topology Port Surface Bruschlinsky AlgebraicTopology
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ}
  {U U' : Set M} {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ} {q q' t₀ t₀' : ℤ}

/-- **The crossing number at a saddle.** At the levels just above a saddle a map to the circle of
the level off the knot has unit degree on the least closed runs of the two arcs at the saddle and
degree zero on closed runs of cycles that contain neither; the side pushed into is the one whose
faces have Euler characteristic zero, the other one that of the meridian discs. -/
theorem IsStripSide.exists_saddleDegree (hS : IsStripSide a U Φ ψ δ q t₀)
    (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀') (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (B : IsBandMap γ α a) (hUU : Disjoint U U') (hcompl : U ∪ U' = (a '' strip)ᶜ) {z₀ : ℝ × ℝ}
    {v₀ v₁ rad : ℝ} {ch : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hB : IsMorseBox (h ∘ a) v₀ v₁ z₀ ch 1 (-1) rad)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z₀) ≠ 0) :
    ∃ κ > 0, ∀ r ∈ Ioo (0 : ℝ) κ, ∀ {ta : ℝ}, ta = h (a z₀) + r ^ 2 →
      ∀ {n : ℕ} [NeZero n] [CompactSpace {y : M // h y = ta}]
        [ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y : M // h y = ta}] {τ : ℤ} {θ θ' : ℤ → ℝ}
        {w : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = ta}}
        {cc : ZMod n → C(I, {y : M // h y = ta})} (G : IsBandGraph γ a h ta τ θ θ' w P cc)
        {e₁ e₂ : ℤ} (he : ∀ i, θ' i + δ = θ (i + e₁)), (∀ i, θ' i + δ' = θ (i + e₂)) →
        IsArcGraph P cc → Even (τ + e₁) → Even (τ + e₂) → Even n →
        (∀ (l : ℤ) (y : {y : M // h y = ta}),
          IsAdjacentFace ⟨Subtype.val, continuous_subtype_val⟩ Φ
            (IsStripSide.liftArc ψ G.family.arc) l (connectedComponentIn (graph P cc)ᶜ y) →
          eulerCharacteristic ↥(connectedComponentIn (graph P cc)ᶜ y) = 0) →
        IsMeridianDiscSide ⟨Subtype.val, continuous_subtype_val⟩ (graph P cc) Φ'
          (IsStripSide.liftArc ψ' G.family.arc) (τ + e₂) n →
      ∀ {k m : ℤ} {sgn : ℝ}, |sgn| = 1 →
        ch.symm (sgn * r, 0) + (0, (m : ℝ)) ∈ w k '' Icc (-1) 1 →
        ch.symm (-sgn * r, 0) + (0, (m : ℝ)) ∈ w (k + 1) '' Icc (-1) 1 →
      ∀ {Θ : ℝ → M → M} {c c' d d' t : ℝ} {η : I} (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
        (hta : ta ∈ Icc c' d'), ta ∈ Icc c d →
        (∀ x, h (Φ (coverMap x)) = ta → pushDomain h Φ c d η ∈ 𝓝 x) →
      ∃ f : C(LevelOff h γ t, Circle),
        (∀ k' : ℕ, 0 < k' → (∀ i : ℕ, i < k' → (n : ℤ) ∣ i * (τ + e₁) → i = 0) →
          ∀ jc : ℤ, (k' : ℤ) * (τ + e₁) = n * jc → ∀ l ∈ ({k, k + 1} : Set ℤ),
          ∀ el : (hp.isPushed hS G he hta).base l =
            (hp.isPushed hS G he hta).base (l + k' * (τ + e₁)),
          IsUnit (Multiplicative.toAdd (loopDegree ((hp.isPushed hS G he hta).base l) f
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              (((hp.isPushed hS G he hta).run l k').cast rfl el)))))) ∧
        ∀ l : ℤ, (∀ i : ℕ, ¬(n : ℤ) ∣ l + i * (τ + e₁) - k ∧
            ¬(n : ℤ) ∣ l + i * (τ + e₁) - (k + 1)) →
          ∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * (τ + e₁) = n * jc →
          ∀ el : (hp.isPushed hS G he hta).base l =
            (hp.isPushed hS G he hta).base (l + k' * (τ + e₁)),
          loopDegree ((hp.isPushed hS G he hta).base l) f
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              (((hp.isPushed hS G he hta).run l k').cast rfl el))) = 1 := by
  have hz₀ : |z₀.1| ≤ 1 := (hB.inside z₀ hB.center_mem).le
  obtain ⟨κ, hκ, V, V', hV, hr'⟩ := exists_saddleChord hh B hB hreg hS.isOpen hS'.isOpen hUU
    hcompl (hS.band_subset_closure (mem_image_of_mem a hz₀))
    (hS'.band_subset_closure (mem_image_of_mem a hz₀))
  refine ⟨κ, hκ, fun r hr {ta} hta_eq {n} _ _ _ {τ θ θ' w P cc} G {e₁ e₂} he he' hP heven heven'
    hn hzero hd {k m sgn} hsgn hmem hmem' {Θ c c' d d' t η} hp hta hta₀ hdom => ?_⟩
  subst hta_eq
  obtain ⟨⟨H, -, hHlev, hHside, hHone, hHends, hHin, -, hHor⟩, D, hD, hDp⟩ := hr' r hr
  have hs := hS.isGraphSide hS' G B hh.continuous hUU hcompl he
  have hs' := hS'.isGraphSide hS G B hh.continuous hUU.symm (by rw [union_comm]; exact hcompl) he'
  have hends : ∀ v ∈ P, ∃ l, cc l 0 = v := fun v hv =>
    (G.exists_start B hv).elim fun i hi => ⟨_, hi⟩
  obtain ⟨c₀, hn2⟩ := hn
  have hodd : ∀ u : ℤ, Even u → ¬(n : ℤ) ∣ u + 1 ∧ ¬(n : ℤ) ∣ u - 1 := by
    rintro u ⟨v, rfl⟩
    constructor <;> rintro ⟨w', hw'⟩ <;> rw [hn2, Nat.cast_add, add_mul] at hw' <;> omega
  -- the two arcs in the order of the coordinate
  have hreflect : ∃ l₁ l₂ : ℤ, ((l₁ = k ∧ l₂ = k + 1) ∨ (l₁ = k + 1 ∧ l₂ = k)) ∧
      ch.symm (-r, 0) + (0, (m : ℝ)) ∈ w l₁ '' Icc (-1) 1 ∧
      ch.symm (r, 0) + (0, (m : ℝ)) ∈ w l₂ '' Icc (-1) 1 := by
    rcases (abs_eq zero_le_one).1 hsgn with rfl | rfl
    · exact ⟨k + 1, k, Or.inr ⟨rfl, rfl⟩, by simpa using hmem', by simpa using hmem⟩
    · exact ⟨k, k + 1, Or.inl ⟨rfl, rfl⟩, by simpa using hmem, by simpa using hmem'⟩
  obtain ⟨l₁, l₂, hl, hm₁, hm₂⟩ := hreflect
  have hin₁ : |(ch.symm (-r, 0)).1| < 1 := by simpa using hHin 0
  have hin₂ : |(ch.symm (r, 0)).1| < 1 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hHin 1
  have htime : ∀ {l : ℤ} {z : ℝ × ℝ}, |z.1| < 1 → z + (0, (m : ℝ)) ∈ w l '' Icc (-1) 1 →
      ∃ s : I, 0 < s ∧ s < 1 ∧ w l (2 * (s : ℝ) - 1) = z + (0, (m : ℝ)) ∧
        (cc l s : M) = a z := by
    rintro l z hz ⟨y, hy, he⟩
    have h1 : y ≠ -1 := fun h => by
      have := (G.family.arc l).start
      rw [← h, he] at this
      simp at this
      linarith
    have h2 : y ≠ 1 := fun h => by
      have := (G.family.arc l).finish
      rw [← h, he] at this
      simp at this
      linarith
    let s : I := ⟨(y + 1) / 2, by constructor <;> linarith [hy.1, hy.2]⟩
    have hys : 2 * (s : ℝ) - 1 = y := by simp [s]; ring
    refine ⟨s, show (0 : ℝ) < (y + 1) / 2 by linarith [lt_of_le_of_ne hy.1 (Ne.symm h1)],
      show (y + 1) / 2 < (1 : ℝ) by linarith [lt_of_le_of_ne hy.2 h2], by rw [hys, he], ?_⟩
    rw [G.arcs, hys, he, band_add_int B]
  obtain ⟨s₁, hs₁0, hs₁1, hw₁, hc₁⟩ := htime hin₁ hm₁
  obtain ⟨s₂, hs₂0, hs₂1, hw₂, hc₂⟩ := htime hin₂ hm₂
  -- the chord is on the first side
  have hodd' : ¬Even (l₂ - l₁) := by
    rintro ⟨u, hu⟩
    omega
  obtain ⟨rfl, rfl⟩ : V = U ∧ V' = U' := by
    refine hV.resolve_right fun hV' => hodd' ?_
    obtain ⟨rfl, rfl⟩ := hV'
    let z : Path (w l₁ (2 * (s₁ : ℝ) - 1)) (w l₂ (2 * (s₂ : ℝ) - 1)) :=
      { toFun := fun s => ch.symm (r * (2 * (s : ℝ) - 1), 0) + (0, (m : ℝ))
        continuous_toFun := by
          refine Continuous.add ?_ continuous_const
          refine ch.continuousOn_symm.comp_continuous (by fun_prop) fun s => ?_
          have hrect : ((r * (2 * (s : ℝ) - 1), (0 : ℝ)) : ℝ × ℝ) ∈ D.source := by
            rw [hD]
            refine ⟨⟨?_, ?_⟩, by linarith [hr.1], hr.1⟩ <;>
              nlinarith [s.2.1, s.2.2, hr.1, mul_nonneg hr.1.le s.2.1,
                mul_le_mul_of_nonneg_left s.2.2 hr.1.le]
          exact (hDp _ hrect).1
        source' := by simp [hw₁]
        target' := by simp [hw₂, show (2 : ℝ) - 1 = 1 by norm_num] }
    refine hS'.even_sub_of_chord hS G B hh.continuous hUU.symm
      (by rw [union_comm]; exact hcompl) he' hP hd heven' ⟨c₀, hn2⟩ z
      (fun s => by simpa [z] using hHin s) H hHlev hHside
      (fun s => (hHone s).trans (band_add_int B _ m).symm) (fun u => ?_) fun u s => ?_
    · rw [hw₁, hw₂, band_add_int B, band_add_int B]
      exact hHends u
    · exact (hHor u s).imp_right fun he => he.trans (band_add_int B _ m).symm
  have hne : (l₁ : ZMod n) ≠ l₂ := fun he => by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
    obtain ⟨h1, h2⟩ := hodd 0 Even.zero
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1 (by simpa using he)
    · exact h2 (by simpa using he)
  -- the face beside
  obtain ⟨y, -, hfl⟩ := hs.exists_isAdjacentFace hP IsEmbedding.subtypeVal hends l₁
  have hnot : ∀ l, ¬IsAdjacentFace ⟨Subtype.val, continuous_subtype_val⟩ Φ'
      (IsStripSide.liftArc ψ' G.family.arc) l (connectedComponentIn (graph P cc)ᶜ y) :=
    fun l hl' => by
      have h1 := (hd l l y y hl' hl').1
      rw [hzero l₁ y hfl] at h1
      exact absurd h1 (by norm_num)
  have hsrc : ∀ x : ℝ, |x| = r → ((x, 0) : ℝ × ℝ) ∈ D.source := fun x hx => by
    rw [hD]
    refine ⟨abs_lt.1 ?_, by linarith [hr.1], hr.1⟩
    rw [hx]
    linarith [hr.1]
  have hsq : ∀ x : ℝ, |x| = r → ((x, 0) : ℝ × ℝ).1 ^ 2 = r ^ 2 + ((x, 0) : ℝ × ℝ).2 ^ 2 :=
    fun x hx => by
      show x ^ 2 = r ^ 2 + 0 ^ 2
      rw [← sq_abs x, hx]
      ring
  have hrr : |r| = r := abs_of_pos hr.1
  have hb₁ : D (-r, 0) = cc l₁ s₁ := Subtype.ext
    (((hDp _ (hsrc _ (by rwa [abs_neg]))).2.1 (hsq _ (by rwa [abs_neg]))).trans hc₁.symm)
  have hb₂ : D (r, 0) = cc l₂ s₂ :=
    Subtype.ext (((hDp _ (hsrc _ hrr)).2.1 (hsq _ hrr)).trans hc₂.symm)
  obtain ⟨Γ, L, Γ', Gs, gain, hΓL, hΓΓ', hΓc, hΓG, hgain, hg₁, hg₂, hg0, hfl₂⟩ :=
    exists_footCrossing hs hs' hP IsEmbedding.subtypeVal hends hUU hr.1 D hD
      (fun p hp' hlt => (hDp p hp').2.2.1 hlt) (fun p hp' hlt => (hDp p hp').2.2.2 hlt)
      ⟨hs₁0, hs₁1⟩ ⟨hs₂0, hs₂1⟩ hb₁ hb₂ hne rfl hfl hnot
  set hp' := hp.isPushed hS G he hta
  obtain ⟨ρ, hρ⟩ := hp'.exists_levelMap hta₀ fun y hy => (G.vertices y).1 hy
  have hsupp : ∀ l : ℤ, gain l ≠ 0 → IsAdjacentFace ⟨Subtype.val, continuous_subtype_val⟩ Φ
      (IsStripSide.liftArc ψ G.family.arc) l (connectedComponentIn (graph P cc)ᶜ y) := by
    intro l hl0
    have hcyc : ∀ {l' : ℤ}, IsAdjacentFace ⟨Subtype.val, continuous_subtype_val⟩ Φ
        (IsStripSide.liftArc ψ G.family.arc) l' (connectedComponentIn (graph P cc)ᶜ y) →
        (l : ZMod n) = l' → IsAdjacentFace ⟨Subtype.val, continuous_subtype_val⟩ Φ
        (IsStripSide.liftArc ψ G.family.arc) l (connectedComponentIn (graph P cc)ᶜ y) := by
      intro l' hl' he''
      obtain ⟨u, hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 he''.symm
      have := hs.isAdjacentFace_cycle hP IsEmbedding.subtypeVal hends hl' 0 u
      rwa [show l' + 0 * (τ + e₁) + u * n = l by rw [mul_comm u]; linarith] at this
    by_cases h1 : (l : ZMod n) = l₁
    · exact hcyc hfl h1
    by_cases h2 : (l : ZMod n) = l₂
    · exact hcyc hfl₂ h2
    exact absurd (hg0 _ h1 h2) hl0
  have hdeg := fun (l : ℤ) (k' : ℕ) (jc : ℤ) (hk : (k' : ℤ) * (τ + e₁) = n * jc) el =>
    hp'.loopDegree_run_crossing hp.off hs hP hends hta₀ hdom hρ rfl Γ L Γ' hΓL hΓΓ' hΓc Gs hΓG
      gain hgain hsupp (l := l) (k := k') hk el
  -- the gains are those at the two arcs
  have hgu : IsUnit (gain ((k : ℤ) : ZMod n)) ∧ IsUnit (gain ((k + 1 : ℤ) : ZMod n)) := by
    simp only [Int.isUnit_iff]
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hg₁, hg₂⟩, ⟨hg₂, hg₁⟩]
  have hzero' : ∀ l : ℤ, ¬(n : ℤ) ∣ l - k → ¬(n : ℤ) ∣ l - (k + 1) → gain (l : ZMod n) = 0 := by
    intro l h1 h2
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine hg0 _ ?_ ?_ <;>
      rw [ne_eq, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub] <;> assumption
  refine ⟨Γ.comp ρ, fun k' hk' hmin jc hk l hlk el => ?_, fun l hl0 k' jc hk el => ?_⟩
  · rw [hdeg l k' jc hk el, toAdd_ofAdd, Finset.sum_eq_single 0]
    · rcases hlk with rfl | rfl
      · simpa using hgu.1
      · simpa using hgu.2
    · intro i hi hi0
      have hev : Even ((i : ℤ) * (τ + e₁)) := heven.mul_left _
      rcases hlk with rfl | rfl
      · refine hzero' _ (fun hdvd => hi0 (hmin i (Finset.mem_range.1 hi) ?_)) ?_
        · simpa using hdvd
        · rw [show l + (i : ℤ) * (τ + e₁) - (l + 1) = (i : ℤ) * (τ + e₁) - 1 by ring]
          exact (hodd _ hev).2
      · refine hzero' _ ?_ fun hdvd => hi0 (hmin i (Finset.mem_range.1 hi) ?_)
        · rw [show k + 1 + (i : ℤ) * (τ + e₁) - k = (i : ℤ) * (τ + e₁) + 1 by ring]
          exact (hodd _ hev).1
        · simpa using hdvd
    · exact fun h0 => absurd (Finset.mem_range.2 hk') h0
  · rw [hdeg l k' jc hk el, Finset.sum_eq_zero fun i _ => hzero' _ (hl0 i).1 (hl0 i).2, ofAdd_zero]

end Manifold3.SeifertIsotopy

end
