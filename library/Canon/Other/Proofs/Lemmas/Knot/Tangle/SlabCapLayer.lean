import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapCup
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabField
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabFlip
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabFramedPoints

/-!
# Layers with one turn

Graphs over the level and one arc with both ends on the bottom, in a gap of the graphs, make a slab
band of arcs with the numbering of a cap with further strands, provided their fronts are embedded
and disjoint.

## Main definitions

* `Canon.IsCapLayer`, `Canon.capLayerEnds`, `Canon.layerPath`

## Main results

* `Canon.IsCapLayer.isSlabBand`
* `Canon.IsCapLayer.reverse`
-/

noncomputable section

open scoped ContDiff
open Set Function Sum Canon.PlanarMatching

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- The numbering of the ends of `n` graphs and an arc at the bottom positions `i`, `i + 1`. -/
def capLayerEnds (i : Fin (n + 1)) : Fin (n + 1) × Fin 2 ≃ Fin (n + 2) ⊕ Fin n where
  toFun p := Fin.lastCases (inl (skipEquiv i (inl p.2)))
    (fun j => if p.2 = 0 then inl (skipEquiv i (inr j)) else inr j) p.1
  invFun := Sum.elim
    (fun x => Sum.elim (fun s => (Fin.last n, s)) (fun j => (j.castSucc, 0)) ((skipEquiv i).symm x))
    fun j => (j.castSucc, 1)
  left_inv := by
    rintro ⟨c, b⟩
    induction c using Fin.lastCases with
    | last => simp
    | cast j => fin_cases b <;> simp
  right_inv := by
    rintro (x | j)
    · obtain ⟨s | j, rfl⟩ := (skipEquiv i).surjective x <;> simp
    · simp

variable {i : Fin (n + 1)}

@[simp] lemma capLayerEnds_last (b : Fin 2) :
    capLayerEnds i (Fin.last n, b) = inl (skipEquiv i (inl b)) := by
  simp [capLayerEnds]

@[simp] lemma capLayerEnds_graph_zero (j : Fin n) :
    capLayerEnds i (j.castSucc, 0) = inl (skipEquiv i (inr j)) := by
  simp [capLayerEnds]

@[simp] lemma capLayerEnds_graph_one (j : Fin n) : capLayerEnds i (j.castSucc, 1) = inr j := by
  simp [capLayerEnds]

/-- The graphs `Q` followed by the arc `g`, as components of a band of arcs. -/
def layerPath (Q : Fin n → ℝ → E) (g : ℝ → E) : Fin (n + 1) ⊕ Fin 0 → ℝ → E :=
  Sum.elim (Fin.lastCases g Q) Fin.elim0

@[simp] lemma layerPath_last (Q : Fin n → ℝ → E) (g : ℝ → E) :
    layerPath Q g (inl (Fin.last n)) = g := by
  simp [layerPath]

@[simp] lemma layerPath_graph (Q : Fin n → ℝ → E) (g : ℝ → E) (j : Fin n) :
    layerPath Q g (inl j.castSucc) = Q j := by
  simp [layerPath]

/-- The framed points of a layer. -/
lemma slabFramedPoints_layerPath (Q V : Fin n → ℝ → E) (g U : ℝ → E) :
    slabFramedPoints (layerPath Q g) (layerPath V U) =
      (⋃ j, (fun z => (Q j z, V j z)) '' Icc 0 1) ∪ (fun t => (g t, U t)) '' Icc 0 1 := by
  ext x
  simp only [slabFramedPoints, mem_iUnion, mem_image, mem_union]
  constructor
  · rintro ⟨c | c, t, ht, rfl⟩
    · induction c using Fin.lastCases with
      | last => exact .inr ⟨t, ht, by simp⟩
      | cast j => exact .inl ⟨j, t, ht, by simp⟩
    · exact c.elim0
  · rintro (⟨j, t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨inl j.castSucc, t, ht, by simp⟩
    · exact ⟨inl (Fin.last n), t, ht, by simp⟩

/-- A tangent of unit vertical part misses a vector whose horizontal part along it lies in the half
plane of the ends. -/
lemma linearIndependent_graph {v w : E} (hv : v 2 = 1)
    (hw : w 1 - w 2 * v 1 < w 0 - w 2 * v 0) : LinearIndependent ℝ ![v, w] := by
  refine LinearIndependent.pair_iff.2 fun x y he => ?_
  have e0 := congrArg (fun u : E => u 0) he
  have e1 := congrArg (fun u : E => u 1) he
  have e2 := congrArg (fun u : E => u 2) he
  simp [hv] at e0 e1 e2
  have hy : y = 0 := by
    by_contra hy
    have hx : x = -(y * w 2) := by linarith
    subst hx
    have f0 : w 0 - w 2 * v 0 = 0 := mul_left_cancel₀ hy (by linarith)
    have f1 : w 1 - w 2 * v 1 = 0 := mul_left_cancel₀ hy (by linarith)
    linarith
  subst hy
  exact ⟨by linarith, rfl⟩

/-- Graphs `Q` over the level and an arc `g` with both ends on the bottom in the gap `i` of the
graphs, with embedded and disjoint fronts. -/
structure IsCapLayer (i : Fin (n + 1)) (Q : Fin n → ℝ → E) (g : ℝ → E) : Prop where
  contDiff : ∀ j, ContDiff ℝ ∞ (Q j)
  apply_two : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1, Q j z 2 = z
  strictMono : ∀ z ∈ Icc (0 : ℝ) 1, StrictMono fun j => Q j z 0
  smooth : ContDiffOn ℝ ∞ g (Icc 0 1)
  end_two : ∀ b : Fin 2, g ((b : ℕ) : ℝ) 2 = 0
  mem_slab : ∀ t ∈ Ioo (0 : ℝ) 1, g t 2 ∈ Ioo (0 : ℝ) 1
  transverse : ∀ b : Fin 2, 0 < endDir b * derivWithin g (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ) 2
  injOn : InjOn (fun t => (g t 0, g t 2)) (Icc 0 1)
  immersed : ∀ t ∈ Icc (0 : ℝ) 1, frontProjection (derivWithin g (Icc 0 1) t) ≠ 0
  ne_graph : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, g t 0 ≠ Q j (g t 2) 0
  gap : ∀ j : Fin n, (j : ℕ) < i ↔ Q j 0 0 < g 0 0

namespace IsCapLayer

variable {Q : Fin n → ℝ → E} {g : ℝ → E}

lemma mem_Icc (h : IsCapLayer i Q g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g t 2 ∈ Icc (0 : ℝ) 1 := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
  · have := h.end_two 0
    simp at this
    simp [this]
  · have := h.end_two 1
    simp at this
    simp [this]
  · exact Ioo_subset_Icc_self (h.mem_slab t ht')

/-- Each graph stays on one side of the arc. -/
lemma gap_iff (h : IsCapLayer i Q g) (j : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (j : ℕ) < i ↔ Q j (g t 2) 0 < g t 0 := by
  rw [h.gap j]
  have h0 : g 0 2 = 0 := by simpa using h.end_two 0
  set d : ℝ → ℝ := fun s => g s 0 - Q j (g s 2) 0
  have hd : ContinuousOn d (Icc 0 1) :=
    ((PiLp.continuous_apply 2 _ 0).comp_continuousOn h.smooth.continuousOn).sub
      (((PiLp.continuous_apply 2 _ 0).comp (h.contDiff j).continuous).comp_continuousOn
        ((PiLp.continuous_apply 2 _ 2).comp_continuousOn h.smooth.continuousOn))
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, d s ≠ 0 := fun s hs => sub_ne_zero.2 (h.ne_graph j s hs)
  have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, 0 < d a → 0 < d b := by
    intro a ha b hb hpos
    rcases lt_or_gt_of_ne (hne b hb) with hlt | hgt
    · obtain ⟨s, hs, hs0⟩ := isPreconnected_Icc.intermediate_value hb ha hd
        (show (0 : ℝ) ∈ Icc (d b) (d a) from ⟨hlt.le, hpos.le⟩)
      exact absurd hs0 (hne s hs)
    · exact hgt
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · exact sub_pos.1 (key 0 hI t ht (show 0 < g 0 0 - Q j (g 0 2) 0 by rw [h0]; linarith))
  · have := sub_pos.1 (key t ht 0 hI (sub_pos.2 hlt))
    rwa [h0] at this

/-- The fronts of a layer meet nowhere. -/
lemma front_eq_imp (h : IsCapLayer i Q g) (c d : Fin (n + 1)) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (e0 : layerPath Q g (inl c) s 0 = layerPath Q g (inl d) t 0)
    (e2 : layerPath Q g (inl c) s 2 = layerPath Q g (inl d) t 2) : c = d ∧ s = t := by
  induction c using Fin.lastCases with
  | last =>
    induction d using Fin.lastCases with
    | last =>
      simp only [layerPath_last] at e0 e2
      exact ⟨rfl, h.injOn hs ht (Prod.ext e0 e2)⟩
    | cast k =>
      simp only [layerPath_last, layerPath_graph, h.apply_two k t ht] at e0 e2
      exact absurd (e2 ▸ e0) (h.ne_graph k s hs)
  | cast j =>
    induction d using Fin.lastCases with
    | last =>
      simp only [layerPath_last, layerPath_graph, h.apply_two j s hs] at e0 e2
      exact absurd (e2.symm ▸ e0.symm) (h.ne_graph j t ht)
    | cast k =>
      simp only [layerPath_graph, h.apply_two _ _ hs, h.apply_two _ _ ht] at e0 e2
      subst e2
      exact ⟨congrArg Fin.castSucc ((h.strictMono s hs).injective e0), rfl⟩

/-- The velocity of a graph. -/
lemma derivWithin_graph (h : IsCapLayer i Q g) (j : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (Q j) (Icc 0 1) t = deriv (Q j) t ∧ deriv (Q j) t 2 = 1 := by
  have hu := uniqueDiffOn_Icc_zero_one t ht
  have hd := ((h.contDiff j).differentiable (by simp) t).hasDerivAt
  refine ⟨hd.hasDerivWithinAt.derivWithin hu, ?_⟩
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
    ).hasDerivWithinAt (s := Icc 0 1)
  exact ((h1.congr (fun z hz => (h.apply_two j z hz).symm) (h.apply_two j t ht).symm).derivWithin
    hu).symm.trans ((hasDerivAt_id t).hasDerivWithinAt.derivWithin hu)

/-- The fronts of a layer are immersed. -/
lemma front_immersed (h : IsCapLayer i Q g) (c : Fin (n + 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    frontProjection (derivWithin (layerPath Q g (inl c)) (Icc 0 1) t) ≠ 0 := by
  induction c using Fin.lastCases with
  | last => simpa using h.immersed t ht
  | cast j =>
    intro h0
    have h2 : derivWithin (Q j) (Icc 0 1) t 2 = 0 := by
      simpa [frontProjection_apply] using congrArg Prod.snd h0
    rw [(h.derivWithin_graph j ht).1, (h.derivWithin_graph j ht).2] at h2
    exact one_ne_zero h2

/-- **A layer with one turn is a slab band**, for fields off the tangents that are horizontal and
in the half plane of the ends there. -/
theorem isSlabBand (h : IsCapLayer i Q g) (hlr : g 0 0 < g 1 0) {V : Fin n → ℝ → E} {U : ℝ → E}
    (hV : ∀ j, ContDiff ℝ ∞ (V j)) (hV2 : ∀ j, ∀ b : Fin 2, V j ((b : ℕ) : ℝ) 2 = 0)
    (hVh : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1,
      V j z 1 - V j z 2 * deriv (Q j) z 1 < V j z 0 - V j z 2 * deriv (Q j) z 0)
    (hU : ContDiffOn ℝ ∞ U (Icc 0 1))
    (hUi : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![derivWithin g (Icc 0 1) t, U t])
    (hUe : ∀ b : Fin 2, U ((b : ℕ) : ℝ) 2 = 0 ∧ U ((b : ℕ) : ℝ) 1 < U ((b : ℕ) : ℝ) 0) :
    IsSlabBand (capLayerEnds i) (layerPath Q g) (layerPath V U) := by
  have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  exact
  { smooth := by
      rintro (c | c)
      · induction c using Fin.lastCases with
        | last => simpa [slabTimes] using h.smooth
        | cast j => simpa [slabTimes] using (h.contDiff j).contDiffOn
      · exact c.elim0
    smooth_field := by
      rintro (c | c)
      · induction c using Fin.lastCases with
        | last => simpa [slabTimes] using hU
        | cast j => simpa [slabTimes] using (hV j).contDiffOn
      · exact c.elim0
    periodic := fun c => c.elim0
    periodic_field := fun c => c.elim0
    independent := by
      rintro (c | c) t ht
      · induction c using Fin.lastCases with
        | last => simpa [slabTimes] using hUi t ht
        | cast j =>
          simp only [layerPath_graph, slabTimes, Sum.elim_inl]
          rw [(h.derivWithin_graph j ht).1]
          exact linearIndependent_graph (h.derivWithin_graph j ht).2 (hVh j t ht)
      · exact c.elim0
    eq_imp := by
      rintro (c | c) (d | d) s hs t ht he <;> (try exact c.elim0) <;> (try exact d.elim0)
      obtain ⟨rfl, rfl⟩ := h.front_eq_imp c d hs ht (by rw [he]) (by rw [he])
      exact ⟨rfl, .inl rfl⟩
    arc_mem_slab := fun c t ht => by
      induction c using Fin.lastCases with
      | last => simpa using h.mem_slab t ht
      | cast j => simpa [h.apply_two j t (Ioo_subset_Icc_self ht)] using ht
    circle_mem_slab := fun c => c.elim0
    end_height := fun c b => by
      induction c using Fin.lastCases with
      | last => simp [h.end_two b, tangleBoundaryPoint_two]
      | cast j =>
        rw [layerPath_graph, h.apply_two j _ (hb b), tangleBoundaryPoint_two]
        fin_cases b <;> simp
    bottom_strictMono := fun x y hxy => by
      obtain ⟨u, rfl⟩ := (skipEquiv i).surjective x
      obtain ⟨w, rfl⟩ := (skipEquiv i).surjective y
      simp only [Fin.lt_def] at hxy
      have h0 : ∀ b : Fin 2, ∀ j : Fin n, (j : ℕ) < i ↔ Q j 0 0 < g ((b : ℕ) : ℝ) 0 :=
        fun b j => by simpa [h.end_two b] using h.gap_iff j (hb b)
      have hne : ∀ b : Fin 2, ∀ j : Fin n, g ((b : ℕ) : ℝ) 0 ≠ Q j 0 0 := fun b j => by
        simpa [h.end_two b] using h.ne_graph j _ (hb b)
      rcases u with s | j <;> rcases w with s' | k <;>
        simp only [skipEquiv_inl, skipEquiv_inr] at hxy <;>
        simp [capLayerEnds]
      · fin_cases s <;> fin_cases s' <;> simp at hxy ⊢
        exact hlr
      · refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (hne s k)
        have := (h0 s k).2 hlt
        rw [if_pos this] at hxy
        omega
      · refine (h0 s' j).1 (not_le.1 fun hle => ?_)
        rw [if_neg (not_lt.2 hle)] at hxy
        omega
      · refine h.strictMono 0 (left_mem_Icc.2 zero_le_one) ?_
        rw [Fin.lt_def]
        split_ifs at hxy <;> omega
    top_strictMono := fun x y hxy => by
      simpa [capLayerEnds] using h.strictMono 1 (right_mem_Icc.2 zero_le_one) hxy
    transverse := fun c b => by
      induction c using Fin.lastCases with
      | last => simpa [faceSign] using h.transverse b
      | cast j =>
        rw [layerPath_graph, (h.derivWithin_graph j (hb b)).1, (h.derivWithin_graph j (hb b)).2]
        fin_cases b <;> norm_num [faceSign, endDir]
    end_field := fun c b => by
      induction c using Fin.lastCases with
      | last => simpa using hUe b
      | cast j =>
        simpa [hV2 j b] using hVh j _ (hb b) }

/-- The velocity of the arc run backwards. -/
lemma derivWithin_comp_one_sub (h : IsCapLayer i Q g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun s => g (1 - s)) (Icc 0 1) t = -derivWithin g (Icc 0 1) (1 - t) := by
  have hm : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 := (h.smooth.differentiableOn (by simp) _ (hm ht)).hasDerivWithinAt.scomp t
    (((hasDerivAt_id t).const_sub 1).hasDerivWithinAt) hm
  exact (h1.derivWithin (uniqueDiffOn_Icc_zero_one t ht)).trans (by simp)

/-- The arc of a layer may be run backwards. -/
theorem reverse (h : IsCapLayer i Q g) : IsCapLayer i Q fun s => g (1 - s) := by
  have hm : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact
  { h with
    smooth := h.smooth.comp (contDiff_const.sub contDiff_id).contDiffOn hm
    end_two := fun b => by
      have h0 := h.end_two 0
      have h1 := h.end_two 1
      fin_cases b <;> simp at h0 h1 ⊢ <;> assumption
    mem_slab := fun t ht => h.mem_slab _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    transverse := fun b => by
      rw [h.derivWithin_comp_one_sub (by fin_cases b <;> simp)]
      have h0 := h.transverse 0
      have h1 := h.transverse 1
      fin_cases b <;> simp [endDir] at h0 h1 ⊢ <;> linarith
    injOn := fun s hs t ht he => by
      simpa using h.injOn (hm hs) (hm ht) he
    immersed := fun t ht h0 => h.immersed _ (hm ht) (by
      simpa [h.derivWithin_comp_one_sub ht, Prod.ext_iff] using h0)
    ne_graph := fun j t ht => h.ne_graph j _ (hm ht)
    gap := fun j => by
      have := h.gap_iff j (right_mem_Icc.2 (zero_le_one (α := ℝ)))
      rw [show g 1 2 = 0 by simpa using h.end_two 1] at this
      simpa using this }

end IsCapLayer

end Canon
