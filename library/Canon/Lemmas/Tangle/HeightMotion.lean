/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.ImmersedMotion
import Canon.Lemmas.Tangle.MorseBridge
import Canon.Lemmas.Tangle.MorseWordPieces
import Canon.Lemmas.Tangle.ProductFreeIsotopy
import Canon.Lemmas.Tangle.XShearIsotopy
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Motions of the heights

A tangle moves when its heights are rescaled, without a cusp.  So the nodes of its diagram can be
moved to the lower half or to the upper half of the box.

## Main results

* `TangleB.movesIn_rescale`: the rescalings of the heights.
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- A rescaling keeps the projection immersed. -/
theorem IsProjImmersed.rescale {S : TangleB a c} (h : S.IsProjImmersed) {f g : ℝ → ℝ}
    (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (S.rescale f g hf hg hf0 hg0).IsProjImmersed := by
  rw [isProjImmersed_iff_forall_orientedCarrier, orientedCarrier_rescale]
  rintro _ ⟨q, hq, rfl⟩
  exact (proj_ne_zero_iff _).2 (((proj_ne_zero_iff _).1
    (isProjImmersed_iff_forall_orientedCarrier.1 h q hq)).imp (mul_ne_zero (hf.deriv_pos _).ne')
      (mul_ne_zero (hg.deriv_pos _).ne'))

/-- **The heights of a tangle with vertical ends may be rescaled** by a motion. -/
theorem movesIn_rescale {S : TangleB a c} (hv : S.HasVerticalEnds) (hi : S.IsProjImmersed)
    {f g : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hh : f S.height = g S.height) :
    MovesIn (openBox S.width (f S.height))
      (S.rescale (fun x => x) f isIncrDiffeo_id hf rfl hf0).orientedCarrier
      (S.rescale (fun x => x) g isIncrDiffeo_id hg rfl hg0).orientedCarrier := by
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hu u : 0 ≤ σ u ∧ σ u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hG u : IsIncrDiffeo fun z => (1 - σ u) * f z + σ u * g z := hf.lerp hg (hu u).1 (hu u).2
  have hG0 u : (1 - σ u) * f 0 + σ u * g 0 = 0 := by rw [hf0, hg0, mul_zero, mul_zero, add_zero]
  have hGh u : (1 - σ u) * f S.height + σ u * g S.height = f S.height := by rw [← hh]; ring
  let F : ℝ → TangleB a c := fun u => S.rescale (fun x => x) _ isIncrDiffeo_id (hG u) rfl (hG0 u)
  have hsm {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      ((γ q.2).1, (γ q.2).2.1, (1 - σ q.1) * f (γ q.2).2.2 + σ q.1 * g (γ q.2).2.2) := by
    have hz : ContDiff ℝ ∞ fun q : ℝ × ℝ => (γ q.2).2.2 := hγ.snd.snd.comp contDiff_snd
    have hσ' : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 := hσ.comp contDiff_fst
    exact (hγ.fst.comp contDiff_snd).prodMk ((hγ.snd.fst.comp contDiff_snd).prodMk
      (((contDiff_const.sub hσ').mul (hf.contDiff.comp hz)).add (hσ'.mul (hg.contDiff.comp hz))))
  have hF : IsSmoothFamily F := .of_forall (fun _ => rfl) (fun u => (hGh u).trans (hGh 0).symm)
    (fun i => hsm (S.arc_contDiff i)) fun j => hsm (S.circle_contDiff j)
  have hend (u : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ endLines S.width S.height) :
      (1 - σ u) * f p.2.2 + σ u * g p.2.2 = f p.2.2 := by
    rcases hp.2.2.2 with h | h
    · rw [h, hG0, hf0]
    · rw [h, hGh]
  have hE : HasFixedEnds F := .of_forall
    (fun u i => Prod.ext rfl (Prod.ext rfl ((hend u (S.arc_zero_mem i)).trans
      (hend 0 (S.arc_zero_mem i)).symm)))
    (fun u i => Prod.ext rfl (Prod.ext rfl ((hend u (S.arc_one_mem i)).trans
      (hend 0 (S.arc_one_mem i)).symm)))
  obtain ⟨G, -, -, hG', -, η, ζ, c1, c2, c3, c4, c5, c6, c7⟩ :=
    exists_isCollared_family (F := fun _ => S) (.of_forall (fun _ => rfl) (fun _ => rfl)
      (fun i => (S.arc_contDiff i).comp contDiff_snd) fun j => (S.circle_contDiff j).comp
        contDiff_snd) (fun _ _ => ⟨rfl, rfl⟩) hv hv
  replace c4 := c4 0
  replace c5 := c5 0
  replace c6 := c6 0
  replace c7 := c7 0
  rw [hG' 0 le_rfl] at c4 c5 c6 c7
  have hζ : 0 < min (min (f ζ) (g ζ)) (min (f S.height - f (S.height - ζ))
      (g S.height - g (S.height - ζ))) := by
    have hlt : S.height - ζ < S.height := by linarith
    exact lt_min (lt_min (hf0 ▸ hf.strictMono c3) (hg0 ▸ hg.strictMono c3))
      (lt_min (sub_pos.2 (hf.strictMono hlt)) (sub_pos.2 (hg.strictMono hlt)))
  set ζ' := min (min (f ζ) (g ζ)) (min (f S.height - f (S.height - ζ))
      (g S.height - g (S.height - ζ)))
  have hz (u : ℝ) {z : ℝ} (h1 : ζ ≤ z) (h2 : z ≤ S.height - ζ) :
      ζ' ≤ (1 - σ u) * f z + σ u * g z ∧
        (1 - σ u) * f z + σ u * g z ≤ (1 - σ u) * f S.height + σ u * g S.height - ζ' := by
    have a1 : ζ' ≤ f z :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (hf.strictMono.monotone h1))
    have a2 : ζ' ≤ g z :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (hg.strictMono.monotone h1))
    have b1 : ζ' ≤ f S.height - f z := ((min_le_right _ _).trans (min_le_left _ _)).trans
      (sub_le_sub_left (hf.strictMono.monotone h2) _)
    have b2 : ζ' ≤ g S.height - g z := ((min_le_right _ _).trans (min_le_right _ _)).trans
      (sub_le_sub_left (hg.strictMono.monotone h2) _)
    obtain ⟨u1, u2⟩ := hu u
    constructor <;> nlinarith
  have key := hF.movesIn hE (η := η) (ζ := ζ') ⟨c1, c2, hζ, fun u => c4, fun u => c5,
    fun u i t ht => hz u (c6 i t ht).1 (c6 i t ht).2, fun u j t => hz u (c7 j t).1 (c7 j t).2⟩
    fun u _ => hi.rescale isIncrDiffeo_id (hG u) rfl (hG0 u)
  have e {k l : ℝ → ℝ} (h : k = l) (hk : IsIncrDiffeo k) (hk0 : k 0 = 0) (hl : IsIncrDiffeo l)
      (hl0 : l 0 = 0) : S.rescale (fun x => x) k isIncrDiffeo_id hk rfl hk0 =
        S.rescale (fun x => x) l isIncrDiffeo_id hl rfl hl0 := by
    subst h
    rfl
  rw [show F 0 = _ from e (l := f) (by simp [σ]) _ _ hf hf0,
    show F 1 = _ from e (l := g) (by simp [σ]) _ _ hg hg0] at key
  exact key

/-! ### Halves of the box -/

/-- All nodes of a diagram lie above some level, and below another one. -/
theorem IsMorseWord.exists_cut {S : TangleB a c} {W : List (Slab RibbonCat.sig)}
    (h : S.IsMorseWord W) (b : Bool) : ∃ r ∈ Ioo 0 S.height,
      S.IsWordIn 0 S.width 0 r [] (if b then [] else W) ∧
        S.IsWordIn 0 S.width r S.height [] (if b then W else []) := by
  obtain ⟨zs, ws, hs, hmem, hF, rfl, hreg⟩ := h
  cases b
  · obtain ⟨r, h1, h2⟩ := Order.exists_between_finsets (insert 0 zs.toFinset) {S.height} (by
      simpa using ⟨S.height_pos, fun z hz => (hmem z hz).2⟩)
    simp only [Finset.mem_insert, List.mem_toFinset, forall_eq_or_imp, Finset.mem_singleton,
      forall_eq] at h1 h2
    exact ⟨r, ⟨h1.1, h2⟩, ⟨zs, ws, hs, fun z hz => ⟨(hmem z hz).1, h1.2 z hz⟩, hF, rfl,
      fun z hz => hreg z ⟨hz.1, hz.2.trans h2.le⟩⟩, [], [], .nil, by simp, .nil, rfl, fun z hz _ =>
        hreg z ⟨h1.1.le.trans hz.1, hz.2⟩ fun h => (h1.2 z h).not_ge hz.1⟩
  · obtain ⟨r, h1, h2⟩ := Order.exists_between_finsets {0} (insert S.height zs.toFinset) (by
      simpa using ⟨S.height_pos, fun z hz => (hmem z hz).1⟩)
    simp only [Finset.mem_insert, List.mem_toFinset, forall_eq_or_imp, Finset.mem_singleton,
      forall_eq] at h1 h2
    exact ⟨r, ⟨h1, h2.1⟩, ⟨[], [], .nil, by simp, .nil, rfl, fun z hz _ =>
      hreg z ⟨hz.1, hz.2.trans h2.1.le⟩ fun h => (h2.2 z h).not_ge hz.2⟩, zs, ws, hs,
        fun z hz => ⟨h2.2 z hz, (hmem z hz).2⟩, hF, rfl,
          fun z hz => hreg z ⟨h1.le.trans hz.1, hz.2⟩⟩

/-- **The nodes of a diagram move to the lower half of the box**, and to the upper half. -/
theorem IsMorseWord.exists_halves {S : TangleB a c} {W : List (Slab RibbonCat.sig)}
    (h : S.IsMorseWord W) (hv : S.HasVerticalEnds) : ∃ T : Bool → TangleB a c,
      (∀ b, (T b).HasVerticalEnds ∧ (T b).width = S.width ∧ (T b).height = 2 ∧
        (T b).botWord = S.botWord ∧ (T b).topWord = S.topWord ∧ (T b).IsMorseWord W) ∧
      (∀ b b', MovesIn (openBox S.width 2) (T b).orientedCarrier (T b').orientedCarrier) ∧
      (∀ b, (T b).IsWordIn 0 (T b).width 0 1 [] (if b then [] else W) ∧
        (T b).IsWordIn 0 (T b).width 1 2 [] (if b then W else [])) ∧
      (T true).IsLevelWord 0 (T true).width 1 S.botWord ∧
        (T false).IsLevelWord 0 (T false).width 1 S.topWord := by
  have key (b : Bool) : ∃ g : ℝ → ℝ, ∃ (hg : IsIncrDiffeo g) (hg0 : g 0 = 0), g S.height = 2 ∧
      (S.rescale (fun x => x) g isIncrDiffeo_id hg rfl hg0).IsWordIn 0 S.width 0 1 []
        (if b then [] else W) ∧
      (S.rescale (fun x => x) g isIncrDiffeo_id hg rfl hg0).IsWordIn 0 S.width 1 2 []
        (if b then W else []) := by
    obtain ⟨r, hr, h1, h2⟩ := h.exists_cut b
    obtain ⟨g, hg, hg0, hm⟩ := exists_isIncrDiffeo_map_eq [r, S.height] [1, 2] 0 rfl
      (by simpa using ⟨⟨hr.1, S.height_pos⟩, hr.2⟩) (by norm_num)
    obtain ⟨hg1, hg2⟩ : g r = 1 ∧ g S.height = 2 := by simpa using hm
    have hw {z z' : ℝ} {V : List (Slab RibbonCat.sig)} (h : S.IsWordIn 0 S.width z z' [] V) :=
      IsWordIn.of_isLevelMap (X := fun _ x => x) (g := g) h hg.strictMono hg.surjective
        (fun z _ => S.isLevelMap_rescale isIncrDiffeo_id hg rfl (hg0 0 le_rfl) z) (fun _ _ => rfl)
        (fun _ _ => rfl) fun _ _ _ _ _ _ ht => ht.rescale isIncrDiffeo_id hg rfl (hg0 0 le_rfl)
    refine ⟨g, hg, hg0 0 le_rfl, hg2, ?_, ?_⟩
    · simpa only [hg0 0 le_rfl, hg1] using hw h1
    · simpa only [hg1, hg2] using hw h2
  choose g hg hg0 hgh h1 h2 using key
  have hi : S.IsProjImmersed := fun j hj => h.proj_ne_zero hj
  have e b : S.IsRescaling (S.rescale (fun x => x) (g b) isIncrDiffeo_id (hg b) rfl (hg0 b)) :=
    ⟨_, _, isRescalingVia_rescale S isIncrDiffeo_id (hg b) rfl (hg0 b)⟩
  have hb b := (h.rescale isIncrDiffeo_id (hg b) rfl (hg0 b)).isLevelWord_botWord
  have ht b := (h.rescale isIncrDiffeo_id (hg b) rfl (hg0 b)).isLevelWord_topWord
  refine ⟨fun b => S.rescale (fun x => x) (g b) isIncrDiffeo_id (hg b) rfl (hg0 b), fun b =>
    ⟨hv.rescale _ _ _ _, rfl, hgh b, (e b).botWord_eq.symm, (e b).topWord_eq.symm,
      h.rescale _ _ _ _⟩, fun b b' => ?_, fun b => ⟨h1 b, h2 b⟩, ?_, ?_⟩
  · have := movesIn_rescale hv hi (hg b) (hg b') (hg0 b) (hg0 b') ((hgh b).trans (hgh b').symm)
    rwa [hgh b] at this
  · obtain ⟨l, hl⟩ := (h1 true).exists_levelWord zero_le_one le_rfl
      (one_le_two.trans_eq (hgh true).symm)
    rw [(e true).botWord_eq, (hb true).unique (hl 0 ⟨le_rfl, zero_le_one⟩)]
    exact hl 1 ⟨zero_le_one, le_rfl⟩
  · obtain ⟨l, hl⟩ := (h2 false).exists_levelWord one_le_two zero_le_one (hgh false).ge
    have := hl 2 ⟨one_le_two, le_rfl⟩
    rw [← hgh false] at this
    rw [(e false).topWord_eq, (ht false).unique this]
    exact hl 1 ⟨le_rfl, one_le_two⟩

section Tensor

variable {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}

/-- Strands on the left of a part of a diagram. -/
theorem IsTensor.isWordIn_addLeft (h : IsTensor T₁ T₂ T) {z z' : ℝ} (h01 : z ≤ z') (h0 : 0 ≤ z)
    (h1 : z' ≤ T.height) {l : List Bool} (hl : T₁.IsLevelWord 0 T₁.width z l)
    (h₁ : T₁.IsWordIn 0 T₁.width z z' [] []) {W : List (Slab RibbonCat.sig)}
    (h₂ : T₂.IsWordIn 0 T₂.width z z' [] W) :
    T.IsWordIn 0 T.width z z' [] (W.map (Slab.addLeft l)) := by
  have e₁ (p v : ℝ × ℝ × ℝ) (hp : p.1 ≤ T₁.width) :
      (p, v) ∈ T₁.orientedCarrier ↔ (p + (0, 0, 0), v) ∈ T.orientedCarrier := by
    rw [show p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = p from add_zero p]
    exact (h.mem_orientedCarrier_iff_of_le hp).symm
  have H₁ := h₁.of_orientedCarrier_window (S := T) (dx := 0) (dz := 0) T₁.width_pos.le h0
    (h1.trans_eq h.height_left) fun p v _ hp _ _ => e₁ p v hp
  have H₂ := h₂.of_orientedCarrier_window (S := T) (dx := T₁.width) (dz := 0) T₂.width_pos.le h0
    (h1.trans_eq h.height_right) fun p v hp _ _ _ => (h.add_mem_orientedCarrier_iff hp).symm
  have H₃ := hl.of_orientedCarrier_window (S := T) (dx := 0) (dz := 0) T₁.width_pos.le
    fun p v _ hp _ => e₁ p v hp
  simp only [add_zero, zero_add] at H₁ H₂ H₃
  rw [add_comm, ← h.width_eq] at H₂
  exact H₂.addLeft H₁ H₃ T₁.width_pos (by rw [h.width_eq]; linarith [T₂.width_pos]) h01 h0 h1

/-- Strands on the right of a part of a diagram. -/
theorem IsTensor.isWordIn_addRight (h : IsTensor T₁ T₂ T) {z z' : ℝ} (h01 : z ≤ z') (h0 : 0 ≤ z)
    (h1 : z' ≤ T.height) {l : List Bool} (hl : T₂.IsLevelWord 0 T₂.width z l)
    (h₂ : T₂.IsWordIn 0 T₂.width z z' [] []) {W : List (Slab RibbonCat.sig)}
    (h₁ : T₁.IsWordIn 0 T₁.width z z' [] W) :
    T.IsWordIn 0 T.width z z' [] (W.map (Slab.addRight l)) := by
  have H₁ := h₁.of_orientedCarrier_window (S := T) (dx := 0) (dz := 0) T₁.width_pos.le h0
    (h1.trans_eq h.height_left) fun p v _ hp _ _ => by
      rw [show p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = p from add_zero p]
      exact (h.mem_orientedCarrier_iff_of_le hp).symm
  have H₂ := h₂.of_orientedCarrier_window (S := T) (dx := T₁.width) (dz := 0) T₂.width_pos.le h0
    (h1.trans_eq h.height_right) fun p v hp _ _ _ => (h.add_mem_orientedCarrier_iff hp).symm
  have H₃ := hl.of_orientedCarrier_window (S := T) (dx := T₁.width) (dz := 0) T₂.width_pos.le
    fun p v hp _ _ => (h.add_mem_orientedCarrier_iff hp).symm
  simp only [add_zero, zero_add] at H₁ H₂ H₃
  rw [add_comm, ← h.width_eq] at H₂ H₃
  exact H₁.addRight H₂ H₃ T₁.width_pos (by rw [h.width_eq]; linarith [T₂.width_pos]) h01 h0 h1

end Tensor

end TangleB
