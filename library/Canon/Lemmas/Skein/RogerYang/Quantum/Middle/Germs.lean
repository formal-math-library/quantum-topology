/-
The joins of two of three strands at a puncture, with the pieces which will cross.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.StrandPair
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Strips
import Canon.Lemmas.Skein.RogerYang.Span.Merge.JoinLink
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# Joining two of three strands

Three strands at a puncture have parameters in which the three ends run at constant speeds in the
squashed ball.  In them the join of the upper two strands, and the join of the lower two, is a
link which has over `-3 / 16 ≤ x ≤ -1 / 16` two pieces at constant speed: the piece of the join
and the piece of the third strand.

## Main statements

* `Skein.RogerYang.Quantum.Middle.exists_threeGerms`: the three ends in affine parameters.
* `Skein.RogerYang.Quantum.Middle.exists_loose_param`, `exists_loose_param_flipOver`: the two
  joins.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum.Middle

open Straighten RibbonSurgery Merge

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-! ### The three ends -/

/-- A germ outside the box `S` survives a change of parameters which keeps the points outside
`S` away from one end, and that end is another one. -/
theorem keep_germ {M : Type*} {m : ℕ} {a a' : Fin m → ℝ × ℝ → M} {j j' : Fin m} {η η' : Bool}
    {c₀ : ℝ} (hc : c₀ ∈ Ioo 0 (1 / 6)) {F : ℝ × ℝ → M} {S : Set M}
    (hg : ∀ x ∈ Icc (-3 : ℝ) 0, ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (endFlip η (1 + c₀ * x, s)) = F (x, s) ∧ F (x, s) ∉ S)
    (hend : ∃ t ∈ Icc (-1 : ℝ) 1, a j' (endFlip η' (1, t)) ∈ S)
    (hkeep : ∀ i, ∀ p ∈ bandRect, (i ≠ j' ∨ (endFlip η' p).1 ≤ 3 / 4) → a i p ∉ S →
      a' i p = a i p) :
    (j = j' → η ≠ η') ∧
      ∀ x ∈ Icc (-3 : ℝ) 0, ∀ s ∈ Icc (-1 : ℝ) 1,
        a' j (endFlip η (1 + c₀ * x, s)) = F (x, s) := by
  have hne : j = j' → η ≠ η' := by
    rintro rfl rfl
    obtain ⟨t, ht, hm⟩ := hend
    obtain ⟨e, hn⟩ := hg 0 (by norm_num) t ht
    rw [mul_zero, add_zero] at e
    exact hn (e ▸ hm)
  refine ⟨hne, fun x hx s hs => ?_⟩
  obtain ⟨e, hn⟩ := hg x hx s hs
  have hm : ((1 + c₀ * x, s) : ℝ × ℝ) ∈ bandRect :=
    ⟨⟨by nlinarith [hx.1, hc.1, hc.2], by nlinarith [hx.2, hc.1]⟩, hs⟩
  rw [hkeep j _ (mapsTo_endFlip _ hm) ?_ (e.symm ▸ hn), e]
  by_cases hj : j = j'
  · refine Or.inr ?_
    have hη := hne hj
    revert hη
    cases η <;> cases η' <;> simp [endFlip] <;> nlinarith [hx.1, hc.1, hc.2]
  · exact Or.inl hj

/-- **The ends of three strands in affine parameters.** -/
theorem exists_threeGerms (hφ : IsAxisBall o V v φ) {Lp : Link V}
    (hLp : Lp.1 ∩ φ '' standardBall = φ '' (threeStrands ∩ standardBall)) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ)
      (jt jm jb : Fin m) (ηt ηm ηb : Bool) (ct cm cb : ℝ),
      IsLinkParam V c a ∧ Lp.1 = bandSystemSet c a ∧
      ct ∈ Ioo 0 (1 / 6) ∧ cm ∈ Ioo 0 (1 / 6) ∧ cb ∈ Ioo 0 (1 / 6) ∧
      (jt = jm → ηt ≠ ηm) ∧ (jm = jb → ηm ≠ ηb) ∧
      ∀ x ∈ Icc (-3 : ℝ) 0, ∀ s ∈ Icc (-1 : ℝ) 1,
        a jt (endFlip ηt (1 + ct * x, s)) = φ (squashShift 1 0 !₂[x, 0, 2 + s / 4]) ∧
        a jm (endFlip ηm (1 + cm * x, s)) = φ (squashShift 1 0 !₂[-x, 0, s / 4]) ∧
        a jb (endFlip ηb (1 + cb * x, s)) = φ (squashShift 1 0 !₂[x, 0, -2 + s / 4]) := by
  obtain ⟨n, m, c, a, hP, hL⟩ := Lp.2
  rw [hL] at hLp
  set B : ℝ → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun h => {q | q ∈ standardBall ∧ |q 2 - h| < 1 / 2} with hB
  have hinv := halfTurnAxis_involutive
  have hout : ∀ {h h' : ℝ} {x : ℝ} {s : ℝ}, 1 ≤ |h - h'| → s ∈ Icc (-1 : ℝ) 1 →
      φ (squashShift 1 0 !₂[x, 0, h + s / 4]) ∉ φ '' B h' := by
    rintro h h' x s hh hs ⟨q, hq, e⟩
    have e' := congrArg (fun r => r 2) (hφ.injective e)
    simp at e'
    obtain ⟨h1, h2⟩ := abs_lt.1 hq.2
    rcases le_abs.1 hh with h3 | h3 <;> linarith [hs.1, hs.2]
  have hslab : ∀ h, h = 2 ∨ h = -2 → bandSystemSet c a ∩ φ '' B h =
      φ '' ({q | q 1 = 0 ∧ q 0 ≤ 0 ∧ |q 2 - h| ≤ 1 / 4} ∩ B h) := by
    intro h hh
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, q, hq, rfl⟩
      obtain ⟨q', ⟨hq', -⟩, e⟩ := hLp.subset ⟨hx, mem_image_of_mem φ hq.1⟩
      obtain rfl := hφ.injective e
      refine mem_image_of_mem φ ⟨?_, hq⟩
      obtain ⟨h1, h2⟩ := abs_lt.1 hq.2
      rcases hq' with (h' | h') | h' <;> have h3 := abs_le.1 h'.2.2 <;>
        rcases hh with rfl | rfl <;>
        first
          | exact ⟨h'.1, h'.2.1, by rw [abs_le]; constructor <;> linarith⟩
          | (exfalso; linarith)
    · rintro _ ⟨q, ⟨hq, hqB⟩, rfl⟩
      refine ⟨(hLp.symm.subset (mem_image_of_mem φ ⟨?_, hqB.1⟩)).1, mem_image_of_mem φ hqB⟩
      rcases hh with rfl | rfl
      · exact Or.inl (Or.inl hq)
      · refine Or.inr ⟨hq.1, hq.2.1, ?_⟩
        rw [← sub_neg_eq_add]
        exact hq.2.2
  obtain ⟨a₁, jt, ηt, ct, hP₁, hset₁, hct, hgt, -, -⟩ :=
    exists_isEndGerm hφ.isOrientedBall hφ.injective hφ.mem_iff hφ.strictMono_axis hP
      (h := 2) (by norm_num) (hslab 2 (Or.inl rfl))
  -- the middle strand, in the ball after a half turn
  have hball : IsOrientedBall (thickenedOrientation o) fun p => φ (halfTurnAxis p) :=
    ⟨hφ.isOrientedBall.1.comp contDiff_halfTurnAxis.contMDiff,
      fun x => Manifold.Orientation.PreservesAt.comp (f := halfTurnAxis) (g := φ)
        (hφ.isOrientedBall.2.1 (halfTurnAxis x)) (preserves_halfTurnAxis x)
        (hφ.isOrientedBall.1.mdifferentiableAt (by simp))
        (contDiff_halfTurnAxis.contMDiff.mdifferentiableAt (by simp)),
      (hφ.injective.comp hinv.injective).injOn⟩
  have himB : (fun p => φ (halfTurnAxis p)) '' B 0 = φ '' B 0 := by
    ext x
    constructor <;> rintro ⟨q, hq, rfl⟩
    · exact mem_image_of_mem φ ⟨halfTurnAxis_mem_standardBall.2 hq.1, by simpa using hq.2⟩
    · exact ⟨halfTurnAxis q, ⟨halfTurnAxis_mem_standardBall.2 hq.1, by simpa using hq.2⟩,
        congrArg φ (hinv q)⟩
  obtain ⟨a₂, jm, ηm, cm, hP₂, hset₂, hcm, hgm, hendm, hkeepm⟩ :=
    exists_isEndGerm hball (hφ.injective.comp hinv.injective) (fun q => by simp [hφ.mem_iff])
      (by
        have e : ∀ z : ℝ, halfTurnAxis !₂[0, 0, z] = !₂[0, 0, z] := fun z => by
          ext i
          fin_cases i <;> simp [halfTurnAxis]
        simpa [e] using hφ.strictMono_axis)
      hP₁ (h := 0) (by norm_num) (by
        rw [hset₁]
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨hx, q, hq, rfl⟩
          obtain ⟨q', ⟨hq', -⟩, e⟩ := hLp.subset
            ⟨hx, mem_image_of_mem φ (halfTurnAxis_mem_standardBall.2 hq.1)⟩
          obtain rfl := hφ.injective e
          refine ⟨q, ⟨?_, hq⟩, rfl⟩
          obtain ⟨h1, h2⟩ := abs_lt.1 hq.2
          rcases hq' with (h' | h') | h' <;> obtain ⟨k1, k0, k2⟩ := h' <;>
            simp only [halfTurnAxis_apply_zero, halfTurnAxis_apply_one,
              halfTurnAxis_apply_two] at k0 k1 k2 <;> have h3 := abs_le.1 k2
          · exfalso; linarith
          · exact ⟨neg_eq_zero.1 k1, by linarith, by simpa using k2⟩
          · exfalso; linarith
        · rintro _ ⟨q, ⟨⟨h1, h0, h2⟩, hqB⟩, rfl⟩
          exact ⟨(hLp.symm.subset (mem_image_of_mem φ
            ⟨Or.inl (Or.inr ⟨by simp [h1], by simpa using h0, by simpa using h2⟩),
              halfTurnAxis_mem_standardBall.2 hqB.1⟩)).1, q, hqB, rfl⟩)
  rw [himB] at hendm hkeepm
  obtain ⟨hne₁, htm⟩ := keep_germ hct
    (F := fun p => φ (squashShift 1 0 !₂[p.1, 0, 2 + p.2 / 4]))
    (fun x hx s hs => ⟨hgt x hx s hs, hout (by norm_num) hs⟩) hendm hkeepm
  have hm : ∀ x ∈ Icc (-3 : ℝ) 0, ∀ s ∈ Icc (-1 : ℝ) 1,
      a₂ jm (endFlip ηm (1 + cm * x, s)) = φ (squashShift 1 0 !₂[-x, 0, s / 4]) := by
    intro x hx s hs
    refine (hgm x hx s hs).trans (congrArg φ ?_)
    ext i
    fin_cases i <;> simp [squashShift, squashLine_neg, halfTurnAxis]
  -- the lowest strand
  obtain ⟨a₃, jb, ηb, cb, hP₃, hset₃, hcb, hgb, hendb, hkeepb⟩ :=
    exists_isEndGerm hφ.isOrientedBall hφ.injective hφ.mem_iff hφ.strictMono_axis hP₂
      (h := -2) (by norm_num) (by rw [hset₂, hset₁]; exact hslab (-2) (Or.inr rfl))
  obtain ⟨-, htb⟩ := keep_germ hct
    (F := fun p => φ (squashShift 1 0 !₂[p.1, 0, 2 + p.2 / 4]))
    (fun x hx s hs => ⟨htm x hx s hs, hout (by norm_num) hs⟩) hendb hkeepb
  obtain ⟨hne₂, hmb⟩ := keep_germ hcm
    (F := fun p => φ (squashShift 1 0 !₂[-p.1, 0, 0 + p.2 / 4]))
    (fun x hx s hs => ⟨by rw [hm x hx s hs, zero_add], hout (by norm_num) hs⟩) hendb hkeepb
  exact ⟨n, m, c, a₃, jt, jm, jb, ηt, ηm, ηb, ct, cm, cb, hP₃,
    by rw [hset₃, hset₂, hset₁, hL], hct, hcm, hcb, hne₁, hne₂,
    fun x hx s hs => ⟨htb x hx s hs, (hmb x hx s hs).trans (by simp only [zero_add]),
      hgb x hx s hs⟩⟩

/-! ### Joining two of them -/

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The link meets a smaller ball in the two strands of it. -/
theorem inter_smallBall {P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : Injective φ) (hPb : MapsTo P standardBall standardBall) {X : Set (Sbar × ℝ)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hd : Disjoint (P '' standardBall) S)
    (hX : X ∩ φ '' standardBall = φ '' (P '' (punctureStrands ∩ standardBall) ∪ S)) :
    X ∩ (φ ∘ P) '' standardBall = (φ ∘ P) '' (punctureStrands ∩ standardBall) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hx, q, hq, rfl⟩
    obtain ⟨r, hr | hr, e⟩ := hX.subset ⟨hx, mem_image_of_mem φ (hPb hq)⟩
    · obtain ⟨q', hq', rfl⟩ := hr
      exact ⟨q', hq', e⟩
    · exact absurd (hφ e ▸ hr) (disjoint_left.1 hd (mem_image_of_mem P hq))
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨(hX.symm.subset (mem_image_of_mem φ (Or.inl (mem_image_of_mem P hq)))).1,
      mem_image_of_mem _ hq.2⟩

omit [T2Space Sbar] in
/-- **Two of three strands joined, with two pieces at constant speed.** -/
theorem exists_join_strips {P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {χ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
    {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    {j₁ j₂ j₃ : Fin m} {c₁ c₂ u w t w' e : ℝ} (hφ : IsAxisBall o V v φ)
    (hP : IsAxisBall o V v (φ ∘ P)) (hPb : MapsTo P standardBall standardBall)
    (hd : Disjoint (P '' standardBall) S) (hS : S ⊆ standardBall)
    (hX : bandSystemSet c a ∩ φ '' standardBall =
      φ '' (P '' (punctureStrands ∩ standardBall) ∪ S))
    (h : IsLinkParam V c a) (hc₁ : c₁ ∈ Ioo 0 (1 / 6)) (hc₂ : c₂ ∈ Ioo 0 (1 / 6))
    (hup : ∀ x ∈ Icc (-3 : ℝ) 0, ∀ s ∈ Icc (-1 : ℝ) 1,
      a j₁ (1 + c₁ * x, s) = φ (P (squashShift 1 0 !₂[x, 0, 1 + s / 4])))
    (hlow : ∀ x ∈ Icc (0 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      a j₂ (c₂ * x, s) = φ (P (squashShift 1 0 !₂[x, 0, -1 + s / 4])))
    (he : |e| = 1) (hw : w ≠ 0) (hw' : w' ≠ 0)
    (hover : ∀ x ∈ Icc (-(3 / 16) : ℝ) (-(1 / 16)), ∀ s ∈ Icc (-1 : ℝ) 1,
      |u + w * x| ≤ 3 / 4 ∧ φ (P (squashShift 1 0 (resBand (-1) (u + w * x, e * s)))) =
        χ !₂[x, -hill x, upperHeight x + s / 4])
    (hunder : ∀ x ∈ Icc (-(3 / 16) : ℝ) (-(1 / 16)), ∀ s ∈ Icc (-1 : ℝ) 1,
      t + w' * x ∈ Icc (0 : ℝ) 1 ∧ a j₃ (t + w' * x, e * s) = χ !₂[x, 0, -2 + s / 4] ∧
        χ !₂[x, 0, -2 + s / 4] ∈ φ '' S) :
    ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → Sbar × ℝ) (a' : Fin m' → ℝ × ℝ → Sbar × ℝ),
      IsLinkParam V c' a' ∧
      bandSystemSet c' a' ∩ φ '' standardBall =
        φ '' (P '' (resBand (-1) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∪ S) ∧
      bandSystemSet c' a' \ φ '' standardBall = bandSystemSet c a \ φ '' standardBall ∧
      HasLooseStrips χ e c' a' := by
  have hset := inter_smallBall hφ.injective hPb hd hX
  set ψ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ := fun p => (φ ∘ P) (squashShift 1 0 p) with hψdef
  have hψ : IsAxisBall o V v ψ := hP.comp_squash
  have hpair : IsStrandPair o V v ψ c a j₁ j₂ c₁ c₂ :=
    ⟨h, hψ.isOrientedBall, fun p _ => hψ.mem_iff p, by
      rw [show (0 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 0] by ext i; fin_cases i <;> simp]
      exact hψ.fst_axis 0, inter_squash hP.injective hset, hc₁, hc₂, hup, hlow⟩
  have hW : IsInnerBand standardBall (resBand (-1)) := isInnerBand_resBand (by simp)
  obtain ⟨n', m', c', a', hP', -, hset', hpieces⟩ := hpair.exists_isLinkParam_band hW
  rw [← join_squash_eq hP.injective hset hW fun p hp => by
    have hh : |hill p.1| ≤ 1 := by
      rw [abs_of_nonneg (hill_nonneg _)]
      exact hill_le_one _
    simp only [resBand]
    simp
    exact ⟨(abs_le.2 hp.1).trans (by norm_num), hh.trans (by norm_num)⟩] at hset'
  set R : Set (ℝ × ℝ) := Icc (-3) 3 ×ˢ Icc (-1) 1
  have hWb : resBand (-1) '' R ⊆ standardBall := image_subset_iff.2 fun p hp => (hW.mem p hp).1
  have hψball : ψ '' standardBall ⊆ φ '' (P '' standardBall) := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem φ (mem_image_of_mem P
      (squashShift_mem_standardBall (by simpa using hp 2)))
  refine ⟨n', m', c', a', hP', ?_, ?_, ?_⟩
  · rw [hset', image_comp φ P (resBand (-1) '' R), image_comp φ P standardBall,
      union_inter_distrib_right, image_union φ]
    have h1 : φ '' (P '' (resBand (-1) '' R)) ⊆ φ '' standardBall :=
      image_mono ((image_mono hWb).trans hPb.image_subset)
    rw [inter_eq_left.2 h1, union_comm]
    congr 1
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨⟨hx, hn⟩, hb⟩
      obtain ⟨r, hr | hr, rfl⟩ := hX.subset ⟨hx, hb⟩
      · exact absurd (mem_image_of_mem φ ((image_mono inter_subset_right) hr)) hn
      · exact mem_image_of_mem φ hr
    · rintro _ ⟨r, hr, rfl⟩
      refine ⟨⟨(hX.symm.subset (mem_image_of_mem φ (Or.inr hr))).1, fun ⟨q, hq, e'⟩ => ?_⟩,
        mem_image_of_mem φ (hS hr)⟩
      exact disjoint_left.1 hd hq (hφ.injective e' ▸ hr)
  · rw [hset', image_comp φ P (resBand (-1) '' R), image_comp φ P standardBall,
      union_sdiff_distrib, sdiff_eq_empty.2
        (image_mono ((image_mono hWb).trans hPb.image_subset)), union_empty, sdiff_sdiff,
      union_eq_right.2 (image_mono hPb.image_subset)]
  · have hx : ∀ t ∈ Icc (-3 : ℝ) 3,
        -(1 / 8) + t / 48 ∈ Icc (-(3 / 16) : ℝ) (-(1 / 16)) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨ko, so, wo, hwo, ho⟩ := hpieces χ
      (fun p => !₂[-(1 / 8) + p.1 / 48, -hill (-(1 / 8) + p.1 / 48),
        upperHeight (-(1 / 8) + p.1 / 48) + p.2 / 4]) e he
      (Or.inr (Or.inl ⟨u - w / 8, w / 48, div_ne_zero hw (by norm_num), fun t ht s hs => by
        rw [show u - w / 8 + w / 48 * t = u + w * (-(1 / 8) + t / 48) by ring]
        exact hover _ (hx t ht) s hs⟩))
    obtain ⟨ku, su, wu, hwu, hu⟩ := hpieces χ
      (fun p => !₂[-(1 / 8) + p.1 / 48, 0, -2 + p.2 / 4]) e he
      (Or.inr (Or.inr ⟨j₃, t - w' / 8, w' / 48, div_ne_zero hw' (by norm_num),
        fun x hx' s hs => by
          rw [show t - w' / 8 + w' / 48 * x = t + w' * (-(1 / 8) + x / 48) by ring]
          obtain ⟨h1, h2, r, hr, h3⟩ := hunder _ (hx x hx') s hs
          refine ⟨h1, h2, fun hb => ?_⟩
          obtain ⟨_, ⟨q, hq, rfl⟩, e'⟩ := hψball hb
          exact disjoint_left.1 hd (mem_image_of_mem P hq)
            (hφ.injective (h3.trans e'.symm) ▸ hr)⟩))
    refine ⟨ko, ku, so + wo * 6, wo * 48, su + wu * 6, wu * 48,
      mul_ne_zero hwo (by norm_num), mul_ne_zero hwu (by norm_num), fun x hx' s hs => ?_⟩
    have ht : 48 * x + 6 ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    have e₁ : -(1 / 8) + (48 * x + 6) / 48 = x := by ring
    obtain ⟨a1, a2⟩ := ho _ ht s hs
    obtain ⟨b1, b2⟩ := hu _ ht s hs
    rw [show so + wo * 6 + wo * 48 * x = so + wo * (48 * x + 6) by ring,
      show su + wu * 6 + wu * 48 * x = su + wu * (48 * x + 6) by ring]
    simp only [e₁] at a2 b2
    exact ⟨⟨a1, a2⟩, b1, b2⟩

/-! ### The two joins -/

theorem sideStrand_inter_eq_band {h : ℝ} (hh : |h| ≤ 11 / 4) :
    sideStrand h ∩ standardBall = band (Icc (-3) 0) id (fun _ => 0) fun _ => h := by
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  ext p
  rw [mem_band]
  constructor
  · rintro ⟨⟨hy, hx, hz⟩, hp⟩
    exact ⟨p 0, ⟨(abs_le.1 (hp 0)).1, hx⟩, rfl, hy, hz⟩
  · rintro ⟨x, hx, e0, e1, e2⟩
    refine ⟨⟨e1, e0 ▸ hx.2, e2⟩, fun k => ?_⟩
    obtain ⟨z1, z2⟩ := abs_le.1 e2
    fin_cases k <;> simp [abs_le]
    · simp only [id] at e0
      constructor <;> linarith [hx.1, hx.2]
    · simp [e1]
    · constructor <;> linarith

theorem image_upperPair_resBand {g : ℝ → ℝ} (hg : ∀ z, |z| ≤ 3 / 2 → g z = z + 1) :
    upperPair g '' (resBand (-1) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) =
      band (Icc (-3) 3) id (fun x => -hill x) upperHeight := by
  have key : ∀ x, ∀ s ∈ Icc (-1 : ℝ) 1, upperPair g (resBand (-1) (x, s)) =
      !₂[x, -hill x, upperHeight x + s / 4] := fun x s hs => by
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_resHeight_le x)
    simp only [upperPair, resBand]
    simp
    rw [hg _ (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩), resHeight, upperHeight]
    ring
  rw [image_image]
  ext p
  constructor
  · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    exact ⟨(x, s / 4), ⟨hx, by linarith [hs.1], by linarith [hs.2]⟩, (key x s hs).symm⟩
  · rintro ⟨⟨x, σ⟩, ⟨hx, hσ⟩, rfl⟩
    have hs : 4 * σ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    refine ⟨(x, 4 * σ), ⟨hx, hs⟩, (key x _ hs).trans ?_⟩
    simp

/-- The half turn about the first axis carries a band to the band over the turned curve. -/
theorem image_band_flipOver (T : Set ℝ) (x y z : ℝ → ℝ) :
    flipOver '' band T x y z = band T x (fun t => -y t) fun t => -z t := by
  rw [image_eq_preimage_of_inverse flipOver_flipOver flipOver_flipOver]
  ext p
  rw [mem_preimage, mem_band, mem_band]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  simp only [flipOver]
  simp [neg_eq_iff_eq_neg]
  intro _ _
  rw [← abs_neg]
  ring_nf

theorem image_lowerPair_resBand {g : ℝ → ℝ} (hg : ∀ z, |z| ≤ 3 / 2 → g z = z + 1) :
    lowerPair g '' (resBand (-1) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) =
      flipOver '' band (Icc (-3) 3) id (fun x => -hill x) upperHeight := by
  have key : ∀ x, ∀ s ∈ Icc (-1 : ℝ) 1, lowerPair g (resBand (-1) (x, s)) =
      flipOver !₂[-x, -hill (-x), upperHeight (-x) + -s / 4] := fun x s hs => by
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_resHeight_le x)
    simp only [lowerPair, resBand, flipOver]
    simp [hill_neg]
    rw [hg _ (abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩), resHeight, upperHeight,
      show (-x + 1) / 2 = 1 - (x + 1) / 2 by ring, Real.smoothTransition_one_sub]
    ring
  rw [image_image, band, image_image]
  ext p
  constructor
  · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    exact ⟨(-x, -s / 4), ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, by linarith [hs.2],
      by linarith [hs.1]⟩, (key x s hs).symm⟩
  · rintro ⟨⟨x, σ⟩, ⟨hx, hσ⟩, rfl⟩
    have hs : -(4 * σ) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    refine ⟨(-x, -(4 * σ)), ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, hs⟩,
      (key (-x) _ hs).trans ?_⟩
    simp

/-- The choice of flips which reads one end forwards and another one backwards. -/
theorem exists_flips {m : ℕ} {j j' : Fin m} {η η' : Bool} (h : j = j' → η ≠ η') :
    ∃ r : Fin m → Bool, r j = η ∧ r j' = !η' := by
  refine ⟨fun i => if i = j then η else !η', if_pos rfl, ?_⟩
  rcases eq_or_ne j' j with rfl | hne
  · simp only [if_true]
    exact Bool.eq_not.2 (h rfl)
  · exact if_neg hne

theorem endFlip_endFlip_eq (b b' : Bool) (p : ℝ × ℝ) :
    endFlip b (endFlip b' p) = endFlip (b != b') p := by
  cases b <;> cases b' <;> simp [endFlip]

/-- A germ read by an affine parameter. -/
theorem endFlip_affine (b : Bool) (c₀ : ℝ) :
    ∃ t w : ℝ, (c₀ ≠ 0 → w ≠ 0) ∧ ∀ x s, endFlip b (1 + c₀ * x, s) = (t + w * x, s) := by
  cases b
  · exact ⟨1, c₀, id, fun x s => rfl⟩
  · exact ⟨0, -c₀, neg_ne_zero.2, fun x s => by simp [endFlip]⟩

variable {Lp : Link V} {g : ℝ → ℝ}

/-- **The join of the upper two of three strands**, with the two pieces which will cross. -/
theorem exists_loose_param (hφ : IsAxisBall o V v φ)
    (hLp : Lp.1 ∩ φ '' standardBall = φ '' (threeStrands ∩ standardBall))
    (hg : ∀ z, |z| ≤ 3 / 2 → g z = z + 1) (hgv : ∀ z, g z ∈ Ioo (-(3 / 2) : ℝ) (11 / 4))
    (hu : IsAxisBall o V v (φ ∘ upperPair g)) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ),
      IsLinkParam V c a ∧ bandSystemSet c a ∩ φ '' standardBall = φ '' loose ∧
      bandSystemSet c a \ φ '' standardBall = Lp.1 \ φ '' standardBall ∧
      HasLooseStrips φ 1 c a := by
  obtain ⟨n, m, c, a, jt, jm, jb, ηt, ηm, ηb, ct, cm, cb, hP, hL, hct, hcm, hcb, hne, -, hgerm⟩ :=
    exists_threeGerms hφ hLp
  obtain ⟨r, hr, hr'⟩ := exists_flips hne
  have hL' : Lp.1 = bandSystemSet c fun i => a i ∘ endFlip (r i) := by
    rw [bandSystemSet_comp_endFlip, hL]
  rw [hL'] at hLp ⊢
  have hPb : MapsTo (upperPair g) standardBall standardBall := fun p hp k => by
    have := hgv (p 2)
    fin_cases k
    · simpa [upperPair] using hp 0
    · simpa [upperPair] using hp 1
    · simp [upperPair, abs_le]
      constructor <;> linarith [this.1, this.2]
  have hd : Disjoint (upperPair g '' standardBall) (sideStrand (-2) ∩ standardBall) := by
    rw [disjoint_left]
    rintro _ ⟨p, -, rfl⟩ ⟨⟨-, -, hz⟩, -⟩
    simp [upperPair, abs_le] at hz
    linarith [(hgv (p 2)).1, hz.2]
  have hthree : threeStrands ∩ standardBall =
      upperPair g '' (punctureStrands ∩ standardBall) ∪ (sideStrand (-2) ∩ standardBall) := by
    refine Subset.antisymm ?_ ?_
    · rintro p ⟨hp, hb⟩
      rcases hp with (⟨h1, h0, h2⟩ | ⟨h1, h0, h2⟩) | ⟨h1, h0, h2⟩
      · obtain ⟨z1, z2⟩ := abs_le.1 h2
        refine Or.inl ⟨!₂[p 0, 0, p 2 - 1], ⟨Or.inl ⟨rfl, h0, ?_⟩, fun k => ?_⟩, ?_⟩
        · simp [abs_le]; constructor <;> linarith
        · fin_cases k
          · simpa using hb 0
          · simp
          · simp [abs_le]; constructor <;> linarith
        · ext k
          fin_cases k <;> simp [upperPair, h1]
          rw [hg _ (abs_le.2 ⟨by linarith, by linarith⟩)]
          ring
      · obtain ⟨z1, z2⟩ := abs_le.1 h2
        refine Or.inl ⟨!₂[p 0, 0, p 2 - 1], ⟨Or.inr ⟨rfl, h0, ?_⟩, fun k => ?_⟩, ?_⟩
        · simp [abs_le]; constructor <;> linarith
        · fin_cases k
          · simpa using hb 0
          · simp
          · simp [abs_le]; constructor <;> linarith
        · ext k
          fin_cases k <;> simp [upperPair, h1]
          rw [hg _ (abs_le.2 ⟨by linarith, by linarith⟩)]
          ring
      · exact Or.inr ⟨⟨h1, h0, by rw [sub_neg_eq_add]; exact h2⟩, hb⟩
    · rintro _ (⟨p, ⟨hp, hb⟩, rfl⟩ | ⟨⟨h1, h0, h2⟩, hb⟩)
      · refine ⟨?_, hPb hb⟩
        rcases hp with ⟨h1, h0, h2⟩ | ⟨h1, h0, h2⟩ <;> obtain ⟨z1, z2⟩ := abs_le.1 h2
        · refine Or.inl (Or.inl ⟨by simpa [upperPair] using h1,
            by simpa [upperPair] using h0, ?_⟩)
          simp [upperPair]
          rw [hg _ (abs_le.2 ⟨by linarith, by linarith⟩), abs_le]
          constructor <;> linarith
        · refine Or.inl (Or.inr ⟨by simpa [upperPair] using h1,
            by simpa [upperPair] using h0, ?_⟩)
          simp [upperPair]
          rw [hg _ (abs_le.2 ⟨by linarith, by linarith⟩), abs_le]
          constructor <;> linarith
      · exact ⟨Or.inr ⟨h1, h0, by rw [← sub_neg_eq_add]; exact h2⟩, hb⟩
  have hsq : ∀ (x y z : ℝ), upperPair g (squashShift 1 0 !₂[x, y, z]) =
      squashShift 1 0 !₂[x, y, g z] := fun x y z => by
    ext k
    fin_cases k <;> simp [upperPair, squashShift]
  obtain ⟨t, w, hw, htw⟩ := endFlip_affine (r jb != ηb) cb
  obtain ⟨n', m', c', a', hP', hin, hout, hstrips⟩ := exists_join_strips (χ := φ)
    (j₁ := jt) (j₂ := jm) (j₃ := jb) (u := 0) (w := 1) (t := t) (w' := w) (e := 1)
    hφ hu hPb hd inter_subset_right (hthree ▸ hLp) (hP.comp_endFlip r) hct hcm
    (fun x hx s hs => by
      rw [comp_apply, hr, (hgerm x hx s hs).1, hsq,
        hg _ (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
      congr 1
      ext k
      fin_cases k <;> simp
      ring)
    (fun x hx s hs => by
      have h := (hgerm (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ s hs).2.1
      rw [comp_apply, hr', hsq, hg _ (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
      have e : endFlip (!ηm) (cm * x, s) = endFlip ηm (1 + cm * -x, s) := by
        cases ηm <;> simp [endFlip]
        ring
      rw [e, h]
      congr 1
      ext k
      fin_cases k <;> simp)
    (by simp) one_ne_zero (hw hcb.1.ne') (fun x hx s hs => by
      rw [zero_add, one_mul, one_mul]
      obtain ⟨r1, r2⟩ := abs_le.1 (abs_resHeight_le x)
      have hx' : |x| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨hx', ?_⟩
      rw [resBand, hsq, hg _ (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩),
        squashShift_of_le (by simpa using hx'.trans (by norm_num))
          (by simp [abs_of_nonneg (hill_nonneg x)]; linarith [hill_le_one x])]
      simp only [resHeight, upperHeight, neg_one_mul]
      congr 1
      ext k
      fin_cases k <;> simp
      ring)
    (fun x hx s hs => by
      rw [one_mul]
      have hx0 : x ∈ Icc (-3 : ℝ) 0 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hm : endFlip (r jb != ηb) (1 + cb * x, s) ∈ bandRect := mapsTo_endFlip _
        ⟨⟨by nlinarith [hx0.1, hcb.1, hcb.2], by nlinarith [hx0.2, hcb.1]⟩, hs⟩
      rw [htw] at hm
      have e : φ (squashShift 1 0 !₂[x, 0, -2 + s / 4]) = φ !₂[x, 0, -2 + s / 4] :=
        congrArg φ (squashShift_of_le
          (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2]) (by norm_num))
      refine ⟨hm.1, ?_, mem_image_of_mem φ ?_⟩
      · rw [comp_apply, ← htw, endFlip_endFlip_eq,
          show (r jb != (r jb != ηb)) = ηb by cases r jb <;> cases ηb <;> rfl,
          (hgerm x hx0 s hs).2.2, e]
      · rw [sideStrand_inter_eq_band (by norm_num)]
        exact mem_band.2 ⟨x, hx0, by simp, by simp, by
          simp [abs_le]; constructor <;> linarith [hs.1, hs.2]⟩)
  refine ⟨n', m', c', a', hP', ?_, hout, hstrips⟩
  rw [hin, image_upperPair_resBand hg, sideStrand_inter_eq_band (by norm_num), loose]

/-- **The join of the lower two of three strands**, upside down. -/
theorem exists_loose_param_flipOver (hφ : IsAxisBall o V v φ)
    (hLp : Lp.1 ∩ φ '' standardBall = φ '' (threeStrands ∩ standardBall))
    (hg : ∀ z, |z| ≤ 3 / 2 → g z = z + 1) (hgv : ∀ z, g z ∈ Ioo (-(3 / 2) : ℝ) (11 / 4))
    (hl : IsAxisBall o V v (φ ∘ lowerPair g)) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ),
      IsLinkParam V c a ∧ bandSystemSet c a ∩ φ '' standardBall = φ '' (flipOver '' loose) ∧
      bandSystemSet c a \ φ '' standardBall = Lp.1 \ φ '' standardBall ∧
      HasLooseStrips (φ ∘ flipOver) (-1) c a := by
  obtain ⟨n, m, c, a, jt, jm, jb, ηt, ηm, ηb, ct, cm, cb, hP, hL, hct, hcm, hcb, -, hne, hgerm⟩ :=
    exists_threeGerms hφ hLp
  obtain ⟨r, hr, hr'⟩ := exists_flips hne
  have hL' : Lp.1 = bandSystemSet c fun i => a i ∘ endFlip (r i) := by
    rw [bandSystemSet_comp_endFlip, hL]
  rw [hL'] at hLp ⊢
  have hPb : MapsTo (lowerPair g) standardBall standardBall := fun p hp k => by
    have := hgv (-(p 2))
    fin_cases k
    · simpa [lowerPair] using hp 0
    · simpa [lowerPair] using hp 1
    · simp [lowerPair, abs_le]
      constructor <;> linarith [this.1, this.2]
  have hd : Disjoint (lowerPair g '' standardBall) (sideStrand 2 ∩ standardBall) := by
    rw [disjoint_left]
    rintro _ ⟨p, -, rfl⟩ ⟨⟨-, -, hz⟩, -⟩
    simp [lowerPair, abs_le] at hz
    linarith [(hgv (-(p 2))).1, hz.1]
  have hthree : threeStrands ∩ standardBall =
      lowerPair g '' (punctureStrands ∩ standardBall) ∪ (sideStrand 2 ∩ standardBall) := by
    refine Subset.antisymm ?_ ?_
    · rintro p ⟨hp, hb⟩
      rcases hp with (⟨h1, h0, h2⟩ | ⟨h1, h0, h2⟩) | ⟨h1, h0, h2⟩
      · exact Or.inr ⟨⟨h1, h0, h2⟩, hb⟩
      all_goals
        obtain ⟨z1, z2⟩ := abs_le.1 h2
        refine Or.inl ⟨!₂[-p 0, 0, p 2 + 1], ⟨?_, fun k => ?_⟩, ?_⟩
        rotate_left
        · fin_cases k
          · simpa using hb 0
          · simp
          · simp [abs_le]; constructor <;> linarith
        · ext k
          fin_cases k <;> simp [lowerPair, h1]
          rw [hg _ (abs_le.2 ⟨by linarith, by linarith⟩)]
          ring
      · exact Or.inl ⟨rfl, by simp; linarith, by simp [abs_le]; constructor <;> linarith⟩
      · exact Or.inr ⟨rfl, by simp; linarith, by simp [abs_le]; constructor <;> linarith⟩
    · rintro _ (⟨p, ⟨hp, hb⟩, rfl⟩ | ⟨⟨h1, h0, h2⟩, hb⟩)
      · refine ⟨?_, hPb hb⟩
        rcases hp with ⟨h1, h0, h2⟩ | ⟨h1, h0, h2⟩ <;> obtain ⟨z1, z2⟩ := abs_le.1 h2
        · refine Or.inl (Or.inr ⟨by simpa [lowerPair] using h1,
            by simpa [lowerPair] using h0, ?_⟩)
          simp [lowerPair]
          rw [hg _ (abs_le.2 ⟨by linarith, by linarith⟩), abs_le]
          constructor <;> linarith
        · refine Or.inr ⟨by simpa [lowerPair] using h1, by simpa [lowerPair] using h0, ?_⟩
          simp [lowerPair]
          rw [hg _ (abs_le.2 ⟨by linarith, by linarith⟩), abs_le]
          constructor <;> linarith
      · exact ⟨Or.inl (Or.inl ⟨h1, h0, h2⟩), hb⟩
  have hsq : ∀ (x y z : ℝ), lowerPair g (squashShift 1 0 !₂[x, y, z]) =
      squashShift 1 0 !₂[-x, -y, -g (-z)] := fun x y z => by
    ext k
    fin_cases k <;> simp [lowerPair, squashShift, squashLine_neg]
  obtain ⟨t, w, hw, htw⟩ := endFlip_affine (r jt != ηt) ct
  obtain ⟨n', m', c', a', hP', hin, hout, hstrips⟩ := exists_join_strips (χ := φ ∘ flipOver)
    (j₁ := jm) (j₂ := jb) (j₃ := jt) (u := 0) (w := -1) (t := t) (w' := w) (e := -1)
    hφ hl hPb hd inter_subset_right (hthree ▸ hLp) (hP.comp_endFlip r) hcm hcb
    (fun x hx s hs => by
      rw [comp_apply, hr, (hgerm x hx s hs).2.1, hsq,
        hg _ (abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)]
      congr 1
      ext k
      fin_cases k <;> simp)
    (fun x hx s hs => by
      have h := (hgerm (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ s hs).2.2
      rw [comp_apply, hr', hsq, hg _ (abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)]
      have e : endFlip (!ηb) (cb * x, s) = endFlip ηb (1 + cb * -x, s) := by
        cases ηb <;> simp [endFlip]
        ring
      rw [e, h]
      congr 1
      ext k
      fin_cases k <;> simp
      ring)
    (by simp) (by norm_num) (hw hct.1.ne') (fun x hx s hs => by
      rw [zero_add, neg_one_mul, neg_one_mul]
      obtain ⟨r1, r2⟩ := abs_le.1 (abs_resHeight_le (-x))
      have hx' : |-x| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
      refine ⟨hx', ?_⟩
      simp only [resBand]
      rw [hsq, hg _ (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩), neg_neg]
      rw [squashShift_of_le (by simpa using (abs_neg x ▸ hx').trans (by norm_num))
        (by simp [abs_of_nonneg (hill_nonneg _)]; linarith [hill_le_one (-x)])]
      simp only [comp_apply, flipOver, resHeight, upperHeight, neg_one_mul, hill_neg]
      congr 1
      ext k
      fin_cases k <;> simp
      rw [show (-x + 1) / 2 = 1 - (x + 1) / 2 by ring, Real.smoothTransition_one_sub]
      ring)
    (fun x hx s hs => by
      rw [neg_one_mul]
      have hs' : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hx0 : x ∈ Icc (-3 : ℝ) 0 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hm : endFlip (r jt != ηt) (1 + ct * x, -s) ∈ bandRect := mapsTo_endFlip _
        ⟨⟨by nlinarith [hx0.1, hct.1, hct.2], by nlinarith [hx0.2, hct.1]⟩, hs'⟩
      rw [htw] at hm
      have e : φ (squashShift 1 0 !₂[x, 0, 2 + -s / 4]) =
          (φ ∘ flipOver) !₂[x, 0, -2 + s / 4] := by
        rw [squashShift_of_le (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2])
          (by norm_num)]
        refine congrArg φ ?_
        ext k
        fin_cases k <;> simp [flipOver]
        ring
      refine ⟨hm.1, ?_, mem_image_of_mem φ ?_⟩
      · rw [comp_apply, ← htw, endFlip_endFlip_eq,
          show (r jt != (r jt != ηt)) = ηt by cases r jt <;> cases ηt <;> rfl,
          (hgerm x hx0 _ hs').1, e]
      · rw [sideStrand_inter_eq_band (by norm_num)]
        exact mem_band.2 ⟨x, hx0, by simp [flipOver], by simp [flipOver], by
          simp [flipOver, abs_le]; constructor <;> linarith [hs.1, hs.2]⟩)
  refine ⟨n', m', c', a', hP', ?_, hout, hstrips⟩
  rw [hin, image_lowerPair_resBand hg, sideStrand_inter_eq_band (by norm_num), loose,
    image_union flipOver]
  congr 2
  rw [image_band_flipOver]
  simp [neg_neg]

end Skein.RogerYang.Quantum.Middle
