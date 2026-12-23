/-
A puncture triple and a top resolution of the same link give congruent combinations.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.NextEnd
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Resolutions
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Straight
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle

/-!
# Resolutions below the top

The next end above a pair of strands at a puncture makes three strands with it, so the resolutions
of the pair and those of the pair of the next end and its higher strand differ by crossing
relations.  Repeated, a pair is exchanged for a highest one.

## Main statements

* `Skein.RogerYang.Quantum.exists_middleStep`: the pair exchanged for the next higher one.
* `Skein.RogerYang.Quantum.exists_isTopResolution_of_isPunctureTriple`: for a highest one.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten Merge

/-- The heights which read two of three heights as `±1`, within `(-3 / 2, 11 / 4)`. -/
theorem exists_pairHeights :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, 0 < deriv g z) ∧ (∀ z, |z| ≤ 3 / 2 → g z = z + 1) ∧
      ∀ z, g z ∈ Ioo (-(3 / 2) : ℝ) (11 / 4) := by
  have hε : (0 : ℝ) < 1 / 3 := by norm_num
  refine ⟨fun z => 1 + compressLine (1 / 3) (2 * z) / 2,
    contDiff_const.add (((contDiff_compressLine _).comp (contDiff_const.mul contDiff_id)).div_const
      2), fun z => ?_, fun z hz => ?_, fun z => ?_⟩
  · have hd := (((contDiff_compressLine (1 / 3)).differentiable (by simp) (2 * z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul 2)).div_const 2 |>.const_add 1
    rw [show deriv (fun z => 1 + compressLine (1 / 3) (2 * z) / 2) z = _ from hd.deriv]
    have := deriv_compressLine_pos hε (2 * z)
    linarith
  · dsimp only
    rw [compressLine_of_abs_le hε (show |2 * z| ≤ 3 by rw [abs_mul, abs_two]; linarith)]
    ring
  · obtain ⟨a, b⟩ := abs_lt.1 (abs_compressLine_lt hε (2 * z))
    constructor <;> linarith

/-- Heights for three strands: `z + 1` below, a given segment around `2`, and `hi` at `3`. -/
theorem exists_threeHeights {μ w hi : ℝ} (hw : 0 < w) (hlo : 3 < μ - w) (hhi : μ + w < hi) :
    ∃ T : ℝ → ℝ, ContDiff ℝ ∞ T ∧ (∀ z, 0 < deriv T z) ∧ (∀ z ≤ 1 / 4, T z = z + 1) ∧
      (∀ z ∈ Icc (7 / 4 : ℝ) (9 / 4), T z = μ + 4 * w * (z - 2)) ∧ T 3 = hi := by
  have haff : ∀ a b : ℝ, 0 < a → TangleB.IsIncrDiffeo fun z => a * z + b := fun a b ha =>
    ⟨(contDiff_const.mul contDiff_id).add contDiff_const, fun z => by
      rw [show deriv (fun z => a * z + b) z = _ from
        (((hasDerivAt_id z).const_mul a).add_const b).deriv]
      simpa using ha,
      fun y => ⟨(y - b) / a, by field_simp; ring⟩⟩
  obtain ⟨T₁, hT₁, hl₁, hr₁⟩ := (haff 1 1 one_pos).exists_glue
    (haff (4 * w) (μ - 8 * w) (by linarith)) (a := 1 / 4) (b := 7 / 4) (by norm_num) (by linarith)
  have h94 : T₁ (9 / 4) = μ + w := by rw [hr₁ _ (by norm_num)]; ring
  obtain ⟨T, hT, hl, hr⟩ := hT₁.exists_glue (haff 1 (hi - 3) one_pos) (a := 9 / 4) (b := 3)
    (by norm_num) (by rw [h94]; linarith)
  refine ⟨T, hT.1, hT.2.1, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · rw [hl z (by linarith), hl₁ z hz, one_mul]
  · rw [hl z hz.2, hr₁ z hz.1]
    ring
  · rw [hr 3 le_rfl]
    ring

theorem upperPair_mem_threeStrands_iff {g : ℝ → ℝ} (hm : StrictMono g)
    (hg : ∀ z, |z| ≤ 3 / 2 → g z = z + 1) (hgv : ∀ z, g z ∈ Ioo (-(3 / 2) : ℝ) (11 / 4))
    (p : EuclideanSpace ℝ (Fin 3)) : upperPair g p ∈ threeStrands ↔ p ∈ punctureStrands := by
  have key : ∀ e d : ℝ, |e| = 1 → d = e + 1 → (|g (p 2) - d| ≤ 1 / 4 ↔ |p 2 - e| ≤ 1 / 4) := by
    intro e d he hd
    obtain ⟨he1, he2⟩ := abs_le.1 he.le
    have e1 := hg (e - 1 / 4) (abs_le.2 ⟨by linarith, by linarith⟩)
    have e2 := hg (e + 1 / 4) (abs_le.2 ⟨by linarith, by linarith⟩)
    simp only [abs_le]
    constructor <;> rintro ⟨u1, u2⟩
    · have h1 := hm.le_iff_le.1 (show g (e - 1 / 4) ≤ g (p 2) by linarith)
      have h2 := hm.le_iff_le.1 (show g (p 2) ≤ g (e + 1 / 4) by linarith)
      exact ⟨by linarith, by linarith⟩
    · have h1 := hm.monotone (show e - 1 / 4 ≤ p 2 by linarith)
      have h2 := hm.monotone (show p 2 ≤ e + 1 / 4 by linarith)
      exact ⟨by linarith, by linarith⟩
  have hno : ¬|g (p 2) + 2| ≤ 1 / 4 := fun h => by linarith [(abs_le.1 h).2, (hgv (p 2)).1]
  have k1 := key 1 2 abs_one (by norm_num)
  have k2 := key (-1) 0 (by simp) (by norm_num)
  simp only [sub_zero, sub_neg_eq_add] at k2
  simp only [threeStrands, punctureStrands, upperPair, mem_union, mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hno, k1, k2, and_false, or_false]

theorem lowerPair_mem_threeStrands_iff {g : ℝ → ℝ} (hm : StrictMono g)
    (hg : ∀ z, |z| ≤ 3 / 2 → g z = z + 1) (hgv : ∀ z, g z ∈ Ioo (-(3 / 2) : ℝ) (11 / 4))
    (p : EuclideanSpace ℝ (Fin 3)) : lowerPair g p ∈ threeStrands ↔ p ∈ punctureStrands := by
  have key : ∀ e d : ℝ, |e| = 1 → d = e - 1 →
      (|-g (-p 2) - d| ≤ 1 / 4 ↔ |p 2 - e| ≤ 1 / 4) := by
    intro e d he hd
    obtain ⟨he1, he2⟩ := abs_le.1 he.le
    have e1 := hg (-e - 1 / 4) (abs_le.2 ⟨by linarith, by linarith⟩)
    have e2 := hg (-e + 1 / 4) (abs_le.2 ⟨by linarith, by linarith⟩)
    simp only [abs_le]
    constructor <;> rintro ⟨u1, u2⟩
    · have h1 := hm.le_iff_le.1 (show g (-e - 1 / 4) ≤ g (-p 2) by linarith)
      have h2 := hm.le_iff_le.1 (show g (-p 2) ≤ g (-e + 1 / 4) by linarith)
      exact ⟨by linarith, by linarith⟩
    · have h1 := hm.monotone (show -e - 1 / 4 ≤ -p 2 by linarith)
      have h2 := hm.monotone (show -p 2 ≤ -e + 1 / 4 by linarith)
      exact ⟨by linarith, by linarith⟩
  have hno : ¬|-g (-p 2) - 2| ≤ 1 / 4 := fun h => by linarith [(abs_le.1 h).1, (hgv (-p 2)).1]
  have k1 := key 1 0 abs_one (by norm_num)
  have k2 := key (-1) (-2) (by simp) (by norm_num)
  simp only [sub_zero, sub_neg_eq_add] at k1 k2
  simp only [threeStrands, punctureStrands, lowerPair, mem_union, mem_ofPred_eq, neg_eq_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hno, k1, k2, and_false,
    false_or, neg_nonneg, neg_nonpos]

/-- The content of a ball within a ball. -/
theorem inter_subball {M : Type*} {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : InjOn φ standardBall)
    {U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hU : MapsTo U standardBall standardBall) {X : Set M}
    {P Q : Set (EuclideanSpace ℝ (Fin 3))} (hPQ : ∀ p, U p ∈ P ↔ p ∈ Q)
    (hX : X ∩ φ '' standardBall = φ '' (P ∩ standardBall)) :
    X ∩ (φ ∘ U) '' standardBall = (φ ∘ U) '' (Q ∩ standardBall) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hx, p, hp, rfl⟩
    obtain ⟨q, ⟨hq, hqb⟩, e⟩ := hX.subset ⟨hx, mem_image_of_mem φ (hU hp)⟩
    rw [hφ hqb (hU hp) e] at hq
    exact ⟨p, ⟨(hPQ p).1 hq, hp⟩, rfl⟩
  · rintro _ ⟨p, ⟨hp, hpb⟩, rfl⟩
    exact ⟨(hX.symm.subset (mem_image_of_mem φ ⟨(hPQ p).2 hp, hU hpb⟩)).1, p, hpb, rfl⟩

theorem image_inter_of_fixed {M : Type*} {f : M → M} (hf : Injective f) {B X : Set M}
    (hB : ∀ x ∈ B, f x = x) :
    f '' X ∩ B = X ∩ B ∧ f '' X \ B = f '' (X \ B) := by
  have himg : f '' B = B := (image_congr hB).trans (image_id B)
  refine ⟨?_, by rw [image_sdiff hf, himg]⟩
  conv_lhs => rw [← himg, ← image_inter hf]
  exact (image_congr fun x hx => hB x hx.2).trans (image_id _)

theorem straightBall_heights {M : Type*} (φ₀ : EuclideanSpace ℝ (Fin 3) → M × ℝ) (k : ℝ)
    (h u : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    straightBall φ₀ k h !₂[p 0, p 1, u (p 2)] = straightBall φ₀ k (h ∘ u) p := by
  simp [straightBall, chartBall, axisTurn, axisSquash]

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar}

/-- **The pair below exchanged for the next higher one.** -/
theorem exists_middleStep [SigmaCompactSpace Sbar] (hV : V.Finite) (R : Type*) [CommRing R]
    (s : Rˣ) (H : Holes V) (v : V) {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
    {Lp Ll Lr : Link V} (hT : IsBallTriple o v.1 φ Lp Ll Lr) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ} (hP : IsLinkParam V c a)
    (hL : Lp.1 = bandSystemSet c a) (hne : endsAbove a v.1 (φ !₂[0, 0, 3]).2 ≠ ∅) {N : ℕ}
    (hN : HasArcsBelow (N + 2) Lp) :
    ∃ (φ' : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (L' Xl Xr : Link V)
      (c' : Fin n → ℝ × ℝ → Sbar × ℝ) (a' : Fin m → ℝ × ℝ → Sbar × ℝ),
      IsBallTriple o v.1 φ' L' Xl Xr ∧ IsLinkParam V c' a' ∧ L'.1 = bandSystemSet c' a' ∧
      LinkClass.mk L' = LinkClass.mk Lp ∧
      (endsAbove a' v.1 (φ' !₂[0, 0, 3]).2).card < (endsAbove a v.1 (φ !₂[0, 0, 3]).2).card ∧
      resolution s Ll Lr - resolution s Xl Xr ∈
        Submodule.span R (crossingRelatorsBelow o R s (N + 1)) := by
  set χ := H.chart v with hχdef
  have hχ : IsEndChart V χ v.1 := H.isEndChart v
  obtain ⟨σ, r, hr0, hball⟩ := exists_isBaseBall o hχ v.2
  obtain ⟨φ₀, hb⟩ := hball r ⟨hr0, le_rfl⟩
  have hσ : σ ≠ 0 := hb.sign_ne_zero
  -- the triple in straight balls
  obtain ⟨L₂, c₂, a₂, hP₂, hL₂, eL₂, hends, hfree, hsmall⟩ :=
    exists_straightTriple H v hb hT hP hL
  have hab : endsAbove a₂ v.1 3 = endsAbove a v.1 (φ !₂[0, 0, 3]).2 := by
    ext q
    obtain ⟨he, hh⟩ := hends q
    simp [mem_endsAbove, he, hh]
  rw [← hab] at hne ⊢
  -- the next end made straight
  rw [hL₂] at hfree
  obtain ⟨Ξ, q, μ, w, δ, hi, hΞ, hlow, hlo, hhi, hst, hiso, hcard⟩ :=
    exists_straightNext hP₂ v.2 hχ (ζ := (σ : ℂ)) (Complex.ofReal_ne_zero.2 hσ) hfree hne
  have hP₃ : IsLinkParam V (fun i => Ξ 1 ∘ c₂ i) (fun j => Ξ 1 ∘ a₂ j) :=
    IsLinkParam.comp_motion hP₂ hΞ 1
  obtain ⟨L', hL', eL', -⟩ := hΞ.exists_link L₂
  have hL'set : L'.1 = bandSystemSet (fun i => Ξ 1 ∘ c₂ i) fun j => Ξ 1 ∘ a₂ j := by
    rw [hL', hL₂, TangleStack.bandSystemSet_comp]
  obtain ⟨T, hTs, hTd, hTlow, hTseg, hT3⟩ := exists_threeHeights hst.2.2.1 hlo hhi
  have hTm := strictMono_of_deriv_pos hTd
  obtain ⟨ε, hε, havoid⟩ := exists_box_avoid hP₃ hχ v.2 (j₁ := q.1) (j₂ := q.1) (e₁ := q.2)
    (e₂ := q.2) hst.1.1 hst.1.1 (lo := 3) (hi := hi) fun k p hp hpv hpy =>
      Or.inl (hiso k p hp hpv hpy)
  -- a small scale
  have htend : ∀ c₀ b : ℝ, 0 < b → ∀ᶠ k in 𝓝[>] (0 : ℝ), k * c₀ < b := fun c₀ b hb' => by
    refine mem_of_superset (nhdsWithin_le_nhds ?_) fun k hk => hk
    exact (isOpen_lt (continuous_id.mul continuous_const) continuous_const).mem_nhds (by simpa)
  obtain ⟨k, hk0, ⟨hk38, X, Y, hXY, eX, eY⟩, hkε, hkδ⟩ := (eventually_mem_nhdsWithin.and
    (hsmall.and ((htend (7 * r) ε hε).and (htend (3 * r) δ hst.1.1)))).exists
  replace hk0 : 0 < k := mem_Ioi.1 hk0
  have hk : k ∈ Ioc 0 (3 / 8) := ⟨hk0, hk38⟩
  have hid : ContDiff ℝ ∞ (id : ℝ → ℝ) := contDiff_id
  obtain ⟨⟨-, hBa⟩, -, -⟩ :=
    hb.isPunctureBall_straightBall hχ v.2 hk hid (h := id) fun z => by simp
  set B := straightBall φ₀ k id with hBdef
  have hfixB : ∀ x ∈ B '' standardBall, Ξ 1 x = x := by
    rintro _ ⟨p, hp, rfl⟩
    refine hlow 1 _ ?_
    rw [hBdef, (hb.straightBall_apply hk (hp 0) (hp 1)).2]
    exact (le_abs_self _).trans (hp 2)
  -- the triple moved
  obtain ⟨-, hBp, hBl, hBr, hBl', hBr'⟩ := hXY
  obtain ⟨X', hX', eX', -⟩ := hΞ.exists_link X
  obtain ⟨Y', hY', eY', -⟩ := hΞ.exists_link Y
  have hfx := fun S : Set (Sbar × ℝ) =>
    image_inter_of_fixed (f := ⇑(Ξ 1)) (Ξ 1).injective (X := S) hfixB
  have hL'B : L'.1 ∩ B '' standardBall = B '' (punctureStrands ∩ standardBall) := by
    rw [hL', (hfx _).1, hBp]
  have hX'B : X'.1 = L'.1 \ B '' standardBall ∪
      B '' (punctureResolution 1 ∩ standardBall) := by
    rw [← hBl, ← (hfx X.1).1, hL', (hfx L₂.1).2, hBl', ← (hfx X.1).2, ← hX']
    exact (sdiff_union_inter _ _).symm
  have hY'B : Y'.1 = L'.1 \ B '' standardBall ∪
      B '' (punctureResolution (-1) ∩ standardBall) := by
    rw [← hBr, ← (hfx Y.1).1, hL', (hfx L₂.1).2, hBr', ← (hfx Y.1).2, ← hY']
    exact (sdiff_union_inter _ _).symm
  -- the three strands
  obtain ⟨-, -, hΦa⟩ := hb.isPunctureBall_straightBall hχ v.2 hk hTs hTd
  set Φ := straightBall φ₀ k T ∘ halfTurnAxis with hΦdef
  have hval : ∀ p ∈ standardBall, (⟨k * r * (σ * -p 0), k * r * -p 1⟩ : ℂ) ∈ χ.target ∧
      Φ p = (χ.symm ⟨k * r * (σ * -p 0), k * r * -p 1⟩, T (p 2)) := fun p hp => by
    have := hb.straightBall_apply hk (h := T) (p := halfTurnAxis p) (by simpa using hp 0)
      (by simpa using hp 1)
    simpa [hΦdef] using this
  have hT0 : T (-3) = -2 := by rw [hTlow _ (by norm_num)]; norm_num
  have hBΦ : ∀ p ∈ standardBall, T (p 2) ≤ 3 →
      B !₂[-p 0, -p 1, T (p 2)] = Φ p ∧
        (!₂[-p 0, -p 1, T (p 2)] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun p hp h3 => by
    have h2 : -2 ≤ T (p 2) := hT0 ▸ hTm.monotone (abs_le.1 (hp 2)).1
    refine ⟨?_, fun i => ?_⟩
    · rw [hBdef, (hb.straightBall_apply hk (by simpa using hp 0) (by simpa using hp 1)).2,
        (hval p hp).2]
      simp
    · fin_cases i
      · simpa using hp 0
      · simpa using hp 1
      · simpa [abs_le] using And.intro (show (-3 : ℝ) ≤ T (p 2) by linarith) h3
  have h94 : T (9 / 4) = μ + w := by rw [hTseg _ (by norm_num)]; ring
  have h74 : T (7 / 4) = μ - w := by rw [hTseg _ (by norm_num)]; ring
  have hthree : L'.1 ∩ Φ '' standardBall = Φ '' (threeStrands ∩ standardBall) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, p, hp, rfl⟩
      refine ⟨p, ⟨?_, hp⟩, rfl⟩
      rcases le_or_gt (T (p 2)) 3 with h3 | h3
      · obtain ⟨e, hqb⟩ := hBΦ p hp h3
        obtain ⟨q', ⟨hq', -⟩, e'⟩ := hL'B.subset ⟨hx, e ▸ mem_image_of_mem B hqb⟩
        rw [hBa.injective (e'.trans e.symm)] at hq'
        rcases hq' with ⟨h1, h0, hz⟩ | ⟨h1, h0, hz⟩ <;> simp [abs_le] at h1 h0 hz
        · have t1 := hTlow (-(1 / 4)) (by norm_num)
          have t2 := hTlow (1 / 4) le_rfl
          have u1 := hTm.le_iff_le.1 (show T (-(1 / 4)) ≤ T (p 2) by linarith)
          have u2 := hTm.le_iff_le.1 (show T (p 2) ≤ T (1 / 4) by linarith)
          exact Or.inl (Or.inr ⟨h1, h0, abs_le.2 ⟨by linarith, u2⟩⟩)
        · have t1 := hTlow (-(9 / 4)) (by norm_num)
          have t2 := hTlow (-(7 / 4)) (by norm_num)
          have u1 := hTm.le_iff_le.1 (show T (-(9 / 4)) ≤ T (p 2) by linarith)
          have u2 := hTm.le_iff_le.1 (show T (p 2) ≤ T (-(7 / 4)) by linarith)
          exact Or.inr ⟨h1, h0, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · obtain ⟨ht, e⟩ := hval p hp
        have hz : ‖(⟨k * r * (σ * -p 0), k * r * -p 1⟩ : ℂ)‖ < ε := by
          refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
          have hkr : 0 ≤ k * r := (mul_pos hk0 hr0).le
          simp only [abs_mul, abs_neg, hb.abs_sign, abs_of_pos hk0, abs_of_pos hr0, one_mul]
          linarith [mul_le_mul_of_nonneg_left (hp 0) hkr,
            mul_le_mul_of_nonneg_left (hp 1) hkr, mul_pos hk0 hr0]
        obtain ⟨hcn, har⟩ := havoid _ (T (p 2)) hz
          ⟨h3.le, hT3 ▸ hTm.monotone (abs_le.1 (hp 2)).2⟩
        rw [hL'set, e] at hx
        rcases hx with hx | hx
        · exact absurd hx hcn
        obtain ⟨j, pp, hpp, e'⟩ := mem_iUnion.1 hx
        obtain ⟨hj, hlt⟩ : j = q.1 ∧ (endFlip q.2 pp).1 < δ := (har j pp hpp e').elim id id
        subst hj
        have hm := mapsTo_endFlip q.2 hpp
        obtain ⟨ht', e''⟩ := hst.2.2.2 (endFlip q.2 pp) ⟨⟨hm.1.1, hlt.le⟩, hm.2⟩
        simp only [comp_apply, endFlip_endFlip] at e' e''
        rw [e'] at e''
        have hfst := χ.symm.injOn ht ht' (congrArg Prod.fst e'')
        have hsnd : T (p 2) = μ + w * (endFlip q.2 pp).2 := congrArg Prod.snd e''
        simp [straightFst, Complex.ext_iff, hr0.ne', hk0.ne'] at hfst
        obtain ⟨h0, h1⟩ := hfst
        have u1 : 7 / 4 ≤ p 2 := hTm.le_iff_le.1 (by rw [h74]; nlinarith [hm.2.1, hst.2.2.1])
        have u2 : p 2 ≤ 9 / 4 := hTm.le_iff_le.1 (by rw [h94]; nlinarith [hm.2.2, hst.2.2.1])
        refine Or.inl (Or.inl ⟨h1, ?_, abs_le.2 ⟨by linarith, by linarith⟩⟩)
        have hkey : k * r * -p 0 = (endFlip q.2 pp).1 :=
          mul_right_cancel₀ hσ (by linear_combination h0)
        by_contra hcon
        nlinarith [hm.1.1, not_le.1 hcon, mul_pos hk0 hr0]
    · rintro _ ⟨p, ⟨hp3, hp⟩, rfl⟩
      refine ⟨?_, p, hp, rfl⟩
      have hcase : (p 1 = 0 ∧ p 0 ≤ 0 ∧ |p 2 - 2| ≤ 1 / 4) ∨
          ((!₂[-p 0, -p 1, p 2 + 1] : EuclideanSpace ℝ (Fin 3)) ∈ punctureStrands ∧
            p 2 ≤ 1 / 4) := by
        rcases hp3 with (h | ⟨h1, h0, hz⟩) | ⟨h1, h0, hz⟩
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨by simpa using h1, by simpa using h0, by simpa using hz⟩,
            (abs_le.1 hz).2⟩
        · refine Or.inr ⟨Or.inr ⟨by simpa using h1, by simpa using h0, ?_⟩,
            by linarith [(abs_le.1 hz).2]⟩
          simpa [add_assoc, one_add_one_eq_two] using hz
      rcases hcase with ⟨h1, h0, hz⟩ | ⟨hs', hz⟩
      · obtain ⟨z1, z2⟩ := abs_le.1 hz
        have hm : ((k * r * -p 0, 4 * (p 2 - 2)) : ℝ × ℝ) ∈ endRect δ :=
          ⟨⟨mul_nonneg (mul_pos hk0 hr0).le (by linarith), by
            nlinarith [abs_le.1 (hp 0), mul_pos hk0 hr0]⟩, by linarith, by linarith⟩
        obtain ⟨ht', e⟩ := hst.2.2.2 _ hm
        have hin : endFlip q.2 (k * r * -p 0, 4 * (p 2 - 2)) ∈ bandRect :=
          mapsTo_endFlip q.2 (endRect_subset_bandRect hst.1.2.le hm)
        rw [(hval p hp).2, hL'set]
        refine Or.inr (mem_iUnion.2 ⟨q.1, _, hin, e.trans (Prod.ext (congrArg χ.symm ?_) ?_)⟩)
        · apply Complex.ext <;> simp [straightFst, h1]
          ring
        · simp only [straightSnd]
          rw [hTseg _ ⟨by linarith, by linarith⟩]
          ring
      · have h3 : T (p 2) ≤ 3 := by rw [hTlow _ hz]; linarith
        obtain ⟨e, hqb⟩ := hBΦ p hp h3
        rw [hTlow _ hz] at e hqb
        rw [← e]
        exact (hL'B.symm.subset (mem_image_of_mem B ⟨hs', hqb⟩)).1
  -- the two pairs
  obtain ⟨g, hgs, hgd, hg, hgv⟩ := exists_pairHeights
  have hgm := strictMono_of_deriv_pos hgd
  have hUmap : MapsTo (upperPair g) standardBall standardBall ∧
      MapsTo (lowerPair g) standardBall standardBall := by
    constructor <;> intro p hp i <;> fin_cases i
    · simpa [upperPair] using hp 0
    · simpa [upperPair] using hp 1
    · simp [upperPair, abs_le]
      constructor <;> linarith [(hgv (p 2)).1, (hgv (p 2)).2]
    · simpa [lowerPair] using hp 0
    · simpa [lowerPair] using hp 1
    · simp [lowerPair, abs_le]
      constructor <;> linarith [(hgv (-p 2)).1, (hgv (-p 2)).2]
  have hTg : ContDiff ℝ ∞ (T ∘ g) ∧ ∀ z, 0 < deriv (T ∘ g) z := ⟨hTs.comp hgs, fun z => by
    rw [deriv_comp z (hTs.differentiable (by simp) _) (hgs.differentiable (by simp) _)]
    exact mul_pos (hTd _) (hgd z)⟩
  set g' : ℝ → ℝ := fun z => -g (-z) with hg'
  have hTg' : ContDiff ℝ ∞ (T ∘ g') ∧ ∀ z, 0 < deriv (T ∘ g') z := by
    have hs' : ContDiff ℝ ∞ g' := (hgs.comp contDiff_neg).neg
    refine ⟨hTs.comp hs', fun z => ?_⟩
    have hd' := ((hgs.differentiable (by simp) (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg).neg
    rw [deriv_comp z (hTs.differentiable (by simp) _) (hs'.differentiable (by simp) _),
      show deriv g' z = _ from hd'.deriv]
    simpa using mul_pos (hTd _) (hgd (-z))
  have hup : Φ ∘ upperPair g = straightBall φ₀ k (T ∘ g) ∘ halfTurnAxis := by
    funext p
    simp only [hΦdef, comp_apply, ← straightBall_heights φ₀ k T g]
    congr 1
  have hdown : Φ ∘ lowerPair g = straightBall φ₀ k (T ∘ g') := by
    funext p
    simp only [hΦdef, comp_apply, ← straightBall_heights φ₀ k T g']
    congr 1
    ext i
    fin_cases i <;> simp [lowerPair, halfTurnAxis, hg']
  obtain ⟨-, hU₁, hU₂⟩ := hb.isPunctureBall_straightBall hχ v.2 hk hTg.1 hTg.2
  obtain ⟨⟨-, hW₂⟩, -, -⟩ := hb.isPunctureBall_straightBall hχ v.2 hk hTg'.1 hTg'.2
  rw [← hup] at hU₁ hU₂
  rw [← hdown] at hW₂
  have hinjΦ := hΦa.injective.injOn (s := standardBall)
  have hcU := inter_subball hinjΦ hUmap.1
    (upperPair_mem_threeStrands_iff hgm hg hgv) hthree
  have hcW := inter_subball hinjΦ hUmap.2
    (lowerPair_mem_threeStrands_iff hgm hg hgv) hthree
  obtain ⟨Xl, Xr, h12⟩ := exists_isBallTriple hV hU₁ hcU
  obtain ⟨-, hUp, hUl, hUr, hUl', hUr'⟩ := id h12
  -- the lower pair has the given classes
  have hagree : ∀ P : Set (EuclideanSpace ℝ (Fin 3)), (∀ p ∈ P, |p 2| ≤ 5 / 4) →
      (Φ ∘ lowerPair g) '' (P ∩ standardBall) = B '' (P ∩ standardBall) := fun P hP' => by
    refine image_congr fun p ⟨hp, hpb⟩ => ?_
    obtain ⟨z1, z2⟩ := abs_le.1 (hP' p hp)
    rw [hdown, hBdef, (hb.straightBall_apply hk (hpb 0) (hpb 1)).2,
      (hb.straightBall_apply hk (hpb 0) (hpb 1)).2]
    simp only [comp_apply, hg', id, hg _ (abs_le.2 ⟨by linarith, by linarith⟩ : |-p 2| ≤ 3 / 2)]
    rw [hTlow _ (by linarith)]
    ring_nf
  have hres : ∀ e : ℝ, ∀ p ∈ punctureResolution e, |p 2| ≤ 5 / 4 := fun e p hp => by
    obtain ⟨z1, z2⟩ := abs_le.1 hp.2
    have := Real.smoothTransition.nonneg ((p 0 + 1) / 2)
    have := Real.smoothTransition.le_one ((p 0 + 1) / 2)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hstr : ∀ p ∈ punctureStrands, |p 2| ≤ 5 / 4 := by
    rintro p (⟨-, -, h⟩ | ⟨-, -, h⟩) <;> obtain ⟨z1, z2⟩ := abs_le.1 h <;>
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hout : L'.1 \ B '' standardBall = L'.1 \ (Φ ∘ lowerPair g) '' standardBall := by
    rw [← sdiff_self_inter, hL'B, ← hagree _ hstr, ← hcW, sdiff_self_inter]
  rw [hout, ← hagree _ (hres _)] at hX'B hY'B
  have h23 : IsAxisTriple o v.1 (Φ ∘ lowerPair g) L' X' Y' :=
    ⟨hW₂, hcW, by rw [hX'B]; exact union_image_inter.1, by rw [hY'B]; exact union_image_inter.1,
      by rw [hX'B]; exact union_image_inter.2.symm, by rw [hY'B]; exact union_image_inter.2.symm⟩
  -- the arcs
  have eLp : LinkClass.mk L' = LinkClass.mk Lp := eL'.symm.trans eL₂
  have hNr : HasArcsBelow (N + 1) Xr ∧ HasArcsBelow (N + 1) Y' := by
    obtain ⟨-, c12, -⟩ := resolution_counts_of_isPunctureTriple ⟨_, h12⟩
    obtain ⟨-, c23, -⟩ := resolution_counts_of_isAxisTriple h23
    have := arcCount_eq_of_mk_eq eLp
    rw [hasArcsBelow_iff] at hN
    constructor <;> rw [hasArcsBelow_iff] <;> omega
  have hmem := resolution_middle_sub_top_mem hV R s hΦa hthree hg hgv
    ⟨hU₂, hUp, hUl, hUr, hUl', hUr'⟩ h23 hNr.1 hNr.2
  refine ⟨_, L', Xl, Xr, _, _, h12, hP₃, hL'set, eLp, hcard _ ?_, ?_⟩
  · rw [← h94, hup, comp_apply, show halfTurnAxis !₂[0, 0, 3] = !₂[0, 0, 3] by
      ext i; fin_cases i <;> simp [halfTurnAxis],
      (hb.straightBall_apply hk (by simp) (by simp)).2]
    refine hTm.monotone ?_
    have := hgm.monotone (show (3 / 2 : ℝ) ≤ 3 by norm_num)
    rw [hg _ (by norm_num)] at this
    simp only [Matrix.cons_val]
    linarith
  · have e : resolution (R := R) s Ll Lr = resolution s X' Y' := by
      simp only [resolution, ← eX, ← eY, eX', eY']
    rw [e]
    simpa using Submodule.neg_mem _ hmem

/-- **Every puncture triple has the combination of a top resolution.** -/
theorem exists_isTopResolution_of_isPunctureTriple [SigmaCompactSpace Sbar] (hV : V.Finite)
    {R : Type*} [CommRing R] (s : Rˣ) (u : V → Rˣ) (v : V) {Lp Ll Lr : Link V}
    (hT : IsPunctureTriple o v.1 Lp Ll Lr) {N : ℕ} (hN : HasArcsBelow (N + 2) Lp) :
    ∃ Xl Xr, IsTopResolution o v.1 Lp Xl Xr ∧
      resolution s Ll Lr - resolution s Xl Xr ∈
        Submodule.span R (relatorsBelow o R s u (N + 1)) := by
  obtain ⟨H⟩ := Holes.nonempty hV
  obtain ⟨φ, hT⟩ := hT
  obtain ⟨n, m, c, a, hP, hL⟩ := Lp.2
  suffices h : ∀ (M : ℕ) (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (L Kl Kr : Link V)
      (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ),
      IsBallTriple o v.1 φ L Kl Kr → IsLinkParam V c a → L.1 = bandSystemSet c a →
      HasArcsBelow (N + 2) L → (endsAbove a v.1 (φ !₂[0, 0, 3]).2).card = M →
      ∃ Xl Xr, IsTopResolution o v.1 L Xl Xr ∧ resolution s Kl Kr - resolution s Xl Xr ∈
        Submodule.span R (relatorsBelow o R s u (N + 1)) from
    h _ φ Lp Ll Lr c a hT hP hL hN rfl
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro φ L Kl Kr c a hT hP hL hN hM
    by_cases h0 : endsAbove a v.1 (φ !₂[0, 0, 3]).2 = ∅
    · refine ⟨Kl, Kr, ⟨φ, L, rfl, hT, fun y hy => ?_⟩, by simp⟩
      rw [hL] at hy
      refine height_le_of_endsAbove_eq_empty hP v.2 ?_ h0 hy
      have hB := hT.1
      have he : ((v : Sbar), (φ !₂[0, 0, 3]).2) = φ !₂[0, 0, 3] := by
        obtain ⟨ψ, hψh, -, hψ, hval, -⟩ := hB.2
        refine Prod.ext ?_ rfl
        simpa [hval] using hψ.symm
      rw [he, ← hL]
      exact top_notMem_of_strands hB.1.2.2 hT.2.1
    · obtain ⟨φ', L', Kl', Kr', c', a', hT', hP', hL', e, hlt, hmem⟩ :=
        exists_middleStep hV R s H v hT hP hL h0 hN
      have hN' : HasArcsBelow (N + 2) L' := by
        rw [hasArcsBelow_iff] at hN ⊢
        rwa [arcCount_eq_of_mk_eq e]
      obtain ⟨Xl, Xr, htop, hX⟩ :=
        ih _ (hM ▸ hlt) φ' L' Kl' Kr' c' a' hT' hP' hL' hN' rfl
      refine ⟨Xl, Xr, htop.congr e, ?_⟩
      rw [← sub_add_sub_cancel (resolution s Kl Kr) (resolution s Kl' Kr') (resolution s Xl Xr)]
      exact Submodule.add_mem _
        (Submodule.span_mono (crossingRelatorsBelow_subset o R s u (N + 1)) hmem) hX

end Skein.RogerYang.Quantum
