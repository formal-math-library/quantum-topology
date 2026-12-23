/-
An isotopy of the boundary map inserted into a collar.
-/
import Canon.Lemmas.Manifold.CollarTwist
import Mathlib.Topology.UnitInterval

/-!
# Inserting an isotopy into a collar

A homeomorphism of compact spaces with collars, whose map of the bottoms is the start of a family
`G` of bijections, is changed to one that runs through `G` in a thin part `t ≤ ε` of the collars:
it is the end of the family for `t ≤ ε / 2`, and unchanged away from the part `t ≤ 3ε`.

## Main results

* `Manifold.exists_homeomorph_collarInsertion`
-/

open Set Function Filter Manifold unitInterval
open Topology

noncomputable section

namespace Manifold

section Twist

variable {N W : Type*} [TopologicalSpace N] [CompactSpace N] [TopologicalSpace W] [T2Space W]
  {c : EuclideanHalfSpace 1 × N → W} {φ : ℝ → ℝ}

/-- The twist of a collar over a compact space by a continuous function that is the identity far
out is continuous. -/
theorem continuous_collarTwist (hc : IsOpenEmbedding c) (hφ : Continuous φ) {R : ℝ}
    (hR : ∀ t, R ≤ t → φ t = t) : Continuous (collarTwist c φ) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    refine hc.continuousAt_iff.1 ((hc.continuous.comp (((continuous_halfLineMk.comp (hφ.comp
      continuous_halfLineCoord)).comp continuous_fst).prodMk continuous_snd)).congr
        fun r => ?_).continuousAt
    exact (collarTwist_apply hc.injective φ r).symm
  · refine continuousAt_id.congr ?_
    filter_upwards [(isClosed_image_halfLineCoord_le hc.continuous R).isOpen_compl.mem_nhds
      fun ⟨q, _, h⟩ => hw ⟨q, h⟩] with x hx
    exact (collarTwist_of_notMem_image hc.injective hR hx).symm

end Twist

/-- The stretch that carries `[0, ∞)` onto `[ε, ∞)` and rests from `3ε` on. -/
def stretchPos (ε r : ℝ) : ℝ := max r (ε + 2 / 3 * r)

/-- The inverse of the stretch, `0` below `ε`. -/
def unstretchPos (ε s : ℝ) : ℝ := max 0 (min s (3 / 2 * (s - ε)))

theorem stretchPos_of_le {ε r : ℝ} (h : 3 * ε ≤ r) : stretchPos ε r = r :=
  max_eq_left (by linarith)

theorem unstretchPos_of_le {ε s : ℝ} (hε : 0 ≤ ε) (h : 3 * ε ≤ s) : unstretchPos ε s = s := by
  rw [unstretchPos, min_eq_left (by linarith), max_eq_right (by linarith)]

theorem le_stretchPos {ε r : ℝ} (hr : 0 ≤ r) : ε ≤ stretchPos ε r :=
  le_trans (by linarith) (le_max_right _ _)

theorem unstretchPos_stretchPos {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r) :
    unstretchPos ε (stretchPos ε r) = r := by
  rcases le_or_gt (3 * ε) r with h | h
  · rw [stretchPos_of_le h, unstretchPos_of_le hε h]
  · rw [stretchPos, max_eq_right (by linarith), unstretchPos,
      min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

theorem stretchPos_unstretchPos {ε s : ℝ} (hε : 0 ≤ ε) (hs : ε ≤ s) :
    stretchPos ε (unstretchPos ε s) = s := by
  rcases le_or_gt (3 * ε) s with h | h
  · rw [unstretchPos_of_le hε h, stretchPos_of_le h]
  · rw [unstretchPos, min_eq_right (by linarith), max_eq_right (by linarith), stretchPos,
      max_eq_right (by linarith)]
    ring

variable {B B' X X' : Type*} [TopologicalSpace B] [CompactSpace B] [TopologicalSpace B']
  [CompactSpace B'] [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X']
  [T2Space X'] {c : EuclideanHalfSpace 1 × B → X} {c' : EuclideanHalfSpace 1 × B' → X'}

/-- **Inserting an isotopy into a collar.** -/
theorem exists_homeomorph_collarInsertion (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    (F : X ≃ₜ X') (G : I → B → B') (hG : Continuous (uncurry G)) (hGb : ∀ s, Bijective (G s))
    (hF : ∀ y, F (c (halfLineMk 0, y)) = c' (halfLineMk 0, G 0 y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : X ≃ₜ X',
      (∀ q, halfLineCoord q.1 ≤ ε / 2 → Φ (c q) = c' (q.1, G 1 q.2)) ∧
      ∀ x ∉ c '' {q | halfLineCoord q.1 ≤ 3 * ε},
        F x ∉ c' '' {q | halfLineCoord q.1 ≤ 3 * ε} → Φ x = F x := by
  let χ : EuclideanHalfSpace 1 → I := fun p =>
    projIcc 0 1 zero_le_one (2 * (ε - halfLineCoord p) / ε)
  have hχ : Continuous χ := continuous_projIcc.comp
    ((continuous_const.mul (continuous_const.sub continuous_halfLineCoord)).div_const ε)
  have hχε : ∀ p, halfLineCoord p = ε → χ p = 0 := fun p hp => by
    simp only [χ, hp, sub_self, mul_zero, zero_div]
    exact projIcc_left zero_le_one
  set S := collarTwist c (unstretchPos ε) with hS
  set P := collarTwist c' (stretchPos ε) with hP
  have hSc : Continuous S := continuous_collarTwist hc
    (continuous_const.max (continuous_id.min (continuous_const.mul
      (continuous_id.sub continuous_const)))) fun t => unstretchPos_of_le hε.le
  have hPc : Continuous P := continuous_collarTwist hc'
    (continuous_id.max (continuous_const.add (continuous_const.mul continuous_id)))
    fun t => stretchPos_of_le
  let h : EuclideanHalfSpace 1 × B → X' := fun q =>
    if halfLineCoord q.1 ≤ ε then c' (q.1, G (χ q.1) q.2) else P (F (S (c q)))
  have hout : ∀ q, ε ≤ halfLineCoord q.1 → h q = P (F (S (c q))) := by
    intro q hq
    rcases eq_or_lt_of_le hq with he | hlt
    · rw [show h q = c' (q.1, G (χ q.1) q.2) from if_pos he.ge, hχε _ he.symm, hS,
        collarTwist_apply hc.injective]
      have h0 : halfLineMap (unstretchPos ε) q.1 = halfLineMk 0 := by
        rw [halfLineMap, ← he, unstretchPos, sub_self, mul_zero, min_eq_right hε.le, max_self]
      rw [h0, hF, hP, collarTwist_apply hc'.injective, halfLineMap_mk _ le_rfl, stretchPos]
      simp only [mul_zero, add_zero, max_eq_right hε.le]
      exact congrArg c' (Prod.ext (by rw [he, halfLineMk_coord]) rfl)
    · exact if_neg (not_le.2 hlt)
  have hhc : Continuous h := by
    refine Continuous.if_le ?_ (hPc.comp (F.continuous.comp (hSc.comp hc.continuous)))
      (continuous_halfLineCoord.comp continuous_fst) continuous_const fun q hq => ?_
    · exact hc'.continuous.comp (continuous_fst.prodMk
        (hG.comp ((hχ.comp continuous_fst).prodMk continuous_snd)))
    · rw [← hout q hq.ge, show h q = c' (q.1, G (χ q.1) q.2) from if_pos hq.le]
  let Φ : X → X' := extend c h (P ∘ F ∘ S)
  have hΦc : ∀ q, Φ (c q) = h q := hc.injective.extend_apply h _
  set A : Set X := c '' {q | halfLineCoord q.1 < ε} with hA
  have hΦout : ∀ x ∉ A, Φ x = P (F (S x)) := fun x hx => by
    by_cases hx' : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx'
      rw [hΦc, hout q (not_lt.1 fun hlt => hx ⟨q, hlt, rfl⟩)]
    · exact extend_apply' h _ x fun ⟨q, hq⟩ => hx' ⟨q, hq⟩
  have hΦcont : Continuous Φ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      exact hc.continuousAt_iff.1 (hhc.congr fun r => (hΦc r).symm).continuousAt
    · refine (hPc.comp (F.continuous.comp hSc)).continuousAt.congr ?_
      filter_upwards [(isClosed_image_halfLineCoord_le hc.continuous ε).isOpen_compl.mem_nhds
        fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩] with y hy
      exact (hΦout y fun ⟨q, hq, he⟩ => hy ⟨q, show halfLineCoord q.1 ≤ ε from le_of_lt hq, he⟩).symm
  have hPinj : Injective P := injective_collarTwist hc'.injective
    (fun t ht => hε.le.trans (le_stretchPos ht)) fun r hr s hs hrs => by
      rw [← unstretchPos_stretchPos hε.le hr, hrs, unstretchPos_stretchPos hε.le hs]
  have hP0 : stretchPos ε 0 = ε := by rw [stretchPos, mul_zero, add_zero, max_eq_right hε.le]
  have hPrange : range P = (c' '' {q | halfLineCoord q.1 < ε})ᶜ := by
    rw [hP, range_collarTwist hc'.injective (hP0.symm ▸ hε.le)
      (fun t ht => hP0.symm ▸ le_stretchPos ht) fun s hs =>
        ⟨unstretchPos ε s, le_max_left _ _, stretchPos_unstretchPos hε.le (hP0 ▸ hs)⟩, hP0]
  have hSP : ∀ x ∉ A, collarTwist c (stretchPos ε) (S x) = x := fun x hx => by
    rw [hS, collarTwist_collarTwist hc.injective (ψ := unstretchPos ε) fun t _ => le_max_left _ _]
    by_cases hx' : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx'
      refine collarTwist_apply_of_eq hc.injective ?_
      exact stretchPos_unstretchPos hε.le (not_lt.1 fun hlt => hx ⟨q, hlt, rfl⟩)
    · exact collarTwist_of_notMem_range hx' _
  have hPS : ∀ x, S (collarTwist c (stretchPos ε) x) = x := fun x => by
    rw [hS, collarTwist_collarTwist hc.injective (ψ := stretchPos ε)
        fun t ht => hε.le.trans (le_stretchPos ht),
      collarTwist_congr hc.injective (φ := unstretchPos ε ∘ stretchPos ε) (ψ := id)
        fun t ht => unstretchPos_stretchPos hε.le ht,
      collarTwist_id hc.injective]
    rfl
  have hnotA : ∀ x, collarTwist c (stretchPos ε) x ∉ A := fun x => by
    have h : collarTwist c (stretchPos ε) x ∈
        (c '' {q | halfLineCoord q.1 < stretchPos ε 0})ᶜ := by
      rw [← range_collarTwist hc.injective (hP0.symm ▸ hε.le)
        (fun t ht => hP0.symm ▸ le_stretchPos ht) fun s hs =>
          ⟨unstretchPos ε s, le_max_left _ _, stretchPos_unstretchPos hε.le (hP0 ▸ hs)⟩]
      exact mem_range_self x
    rwa [hP0] at h
  have hlow : ∀ q, halfLineCoord q.1 < ε → Φ (c q) = c' (q.1, G (χ q.1) q.2) := fun q hq => by
    rw [hΦc]
    exact if_pos hq.le
  have hb : Bijective Φ := by
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · obtain ⟨q, hq, rfl⟩ := hx
        obtain ⟨r, hr, rfl⟩ := hy
        rw [hlow q hq, hlow r hr] at hxy
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc'.injective hxy)
        dsimp only at h1 h2
        rw [h1] at h2
        exact congrArg c (Prod.ext h1 ((hGb _).1 h2))
      · obtain ⟨q, hq, rfl⟩ := hx
        rw [hlow q hq, hΦout y hy] at hxy
        exact absurd ⟨_, hq, hxy⟩ (hPrange.subset (mem_range_self (F (S y))))
      · obtain ⟨r, hr, rfl⟩ := hy
        rw [hlow r hr, hΦout x hx] at hxy
        exact absurd ⟨_, hr, hxy.symm⟩ (hPrange.subset (mem_range_self (F (S x))))
      · rw [hΦout x hx, hΦout y hy] at hxy
        rw [← hSP x hx, ← hSP y hy, F.injective (hPinj hxy)]
    · by_cases hz : z ∈ c' '' {q | halfLineCoord q.1 < ε}
      · obtain ⟨q, hq, rfl⟩ := hz
        obtain ⟨y, hy⟩ := (hGb (χ q.1)).2 q.2
        exact ⟨c (q.1, y), by rw [hlow (q.1, y) hq, hy]⟩
      · obtain ⟨w, hw⟩ := hPrange.superset hz
        exact ⟨collarTwist c (stretchPos ε) (F.symm w),
          by rw [hΦout _ (hnotA _), hPS, F.apply_symm_apply, hw]⟩
  refine ⟨(show Continuous (Equiv.ofBijective Φ hb) from hΦcont).homeoOfEquivCompactToT2,
    fun q hq => ?_, fun x hx hFx => ?_⟩
  · show Φ (c q) = _
    rw [hlow q (by linarith)]
    have : χ q.1 = 1 := projIcc_of_right_le zero_le_one (by rw [le_div_iff₀ hε]; linarith)
    rw [this]
  · show Φ x = _
    rw [hΦout x fun ⟨q, hq, he⟩ => hx ⟨q, show halfLineCoord q.1 ≤ 3 * ε by
        have : halfLineCoord q.1 < ε := hq
        linarith, he⟩,
      hS, collarTwist_of_notMem_image hc.injective (fun t => unstretchPos_of_le hε.le) hx, hP,
      collarTwist_of_notMem_image hc'.injective (fun t => stretchPos_of_le) hFx]

end Manifold
