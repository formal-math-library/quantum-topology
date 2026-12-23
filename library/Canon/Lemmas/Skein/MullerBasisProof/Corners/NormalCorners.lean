/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Corners.CornerRank
import Canon.Lemmas.Skein.MullerBasisProof.Corners.CutThrough
import Canon.Lemmas.Skein.MullerBasisProof.Normal.Closing
import Canon.Lemmas.Skein.MullerBasisProof.Normal.Member

/-!
# Which arcs of a diagram go around a fan

Let the closing of a diagram be normalised within the surface.  The ranks of the ends of the arcs
on a boundary side, from the cusp which the side leaves, are read off their numbers.  An arc is
homotopic with fixed ends to a path around the fan of this cusp if and only if its rank is less
than the corner numbers along the fan, and then its other end is on the last side of the fan, with
the number equal to this rank.

## Main statements

* `Surface.ClosurePattern.IsClosing.sideRank_add_number`: the rank of an end.
* `Surface.ClosurePattern.IsFanInput.exists_fanPath_iff`: the arcs around a fan.
-/

universe u t

open scoped Manifold ContDiff unitInterval
open Set Skein

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization IdealTriangulation

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} {P : ClosurePattern side₀}
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e}
  {n₀ m₀ N : ℕ} {e : Fin m₀ × Bool ≃ P.End} {c : Fin n₀ → ℝ → IdealRealization side₀}
  {γ : Fin m₀ → ℝ → IdealRealization side₀} {U : Fin N → ℝ → IdealRealization P.side}
  {β : P.StrandArc → ℝ → ModelTriangle.{u}}

/-- **The rank of an end.**  When the numbers increase against the direction of the sides, the
rank of an end among the points of the closing on its side and its number add up to one less
than the number of the ends on the side. -/
theorem IsClosing.sideRank_add_number (hC : P.IsClosing e c γ U β)
    (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    (hmono : ∀ q q' : Fin m₀ × Bool, (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
      P.sidePos hsurj (Label.old (side₀ (e q).1.1.1 (e q).1.1.2))
          (P.incl (γ q'.1 (endParam q'.2))) <
        P.sidePos hsurj (Label.old (side₀ (e q).1.1.1 (e q).1.1.2))
          (P.incl (γ q.1 (endParam q.2))))
    (q : Fin m₀ × Bool) {X : idealTriangle} (hX : (X : Fin 3 → ℝ) ((e q).1.1.2 + 2) = 0)
    (hXe : IdealRealization.mk side₀ (e q).1.1.1 X = γ q.1 (endParam q.2)) :
    (P.triangulation hsurj).sideRank (⋃ i, range (U i)) (Sum.inl (e q).1.1.1) (e q).1.1.2
        ((X : Fin 3 → ℝ) ((e q).1.1.2 + 1)) + (e q).2 + 1 = P.num (e q).1 ∧
      ((P.triangulation hsurj).sideParams (⋃ i, range (U i)) (Sum.inl (e q).1.1.1)
        (e q).1.1.2).ncard = P.num (e q).1 := by
  classical
  set b := (e q).1 with hb
  set C := ⋃ i, range (U i) with hCdef
  set A := (P.triangulation hsurj).sideParams C (Sum.inl b.1.1) b.1.2 with hA
  have hIb : ∀ s : Bool, endParam s ∈ Icc (0 : ℝ) 1 := fun s => by cases s <;> simp [endParam]
  let pos : Fin (P.num b) → ℝ := fun j =>
    P.sidePos hsurj (Label.old (side₀ b.1.1 b.1.2))
      (P.incl (γ (e.symm ⟨b, j⟩).1 (endParam (e.symm ⟨b, j⟩).2)))
  have hanti : StrictAnti pos := by
    intro i j hij
    have h := hmono (e.symm ⟨b, i⟩) (e.symm ⟨b, j⟩)
      (by rw [e.apply_symm_apply, e.apply_symm_apply])
      (by rw [e.apply_symm_apply, e.apply_symm_apply]; exact hij)
    rw [e.apply_symm_apply] at h
    exact h
  have hcard : A.ncard = P.num b := by
    rw [hA, ncard_sideParams]
    exact hC.ncard_inter_edgeSet_old hsurj b
  have hmem : ∀ j, pos j ∈ A := by
    intro j
    obtain ⟨Y, hY, hYe⟩ := hC.mem_sideSet (e.symm ⟨b, j⟩)
    rw [e.apply_symm_apply] at hY hYe
    refine ⟨P.incl (γ (e.symm ⟨b, j⟩).1 (endParam (e.symm ⟨b, j⟩).2)), ?_, Y, hY, ?_, ?_⟩
    · exact hC.preimage_incl.ge (Or.inr (mem_iUnion.2 ⟨_, _, hIb _, rfl⟩))
    · simp only [pos, ← hYe, P.sidePos_incl_mk hsurj b hY]
    · rw [← hYe]
      rfl
  have hfin : A.Finite := finite_of_ncard_pos (by
    rw [hcard]
    exact lt_of_le_of_lt (Nat.zero_le _) (e q).2.2)
  have hrange : range pos = A := eq_of_subset_of_ncard_le (range_subset_iff.2 hmem)
    (by rw [hcard, ncard_range_of_injective hanti.injective, Nat.card_fin]) hfin
  have hq : pos (e q).2 = (X : Fin 3 → ℝ) (b.1.2 + 1) := by
    have heq : e.symm ⟨b, (e q).2⟩ = q := e.symm_apply_apply q
    simp only [pos, heq, ← hXe]
    exact P.sidePos_incl_mk hsurj b hX
  refine ⟨?_, hcard⟩
  have hrank : A ∩ Iio (pos (e q).2) = pos '' (Ioi (e q).2) := by
    ext τ
    constructor
    · rintro ⟨hτ, hlt⟩
      obtain ⟨j, rfl⟩ := hrange.ge hτ
      exact ⟨j, hanti.lt_iff_gt.1 hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hmem j, hanti hj⟩
  rw [sideRank, ← hA, ← hq, hrank, ncard_image_of_injective _ hanti.injective,
    show Ioi (e q).2 = ↑(Finset.Ioi (e q).2) by simp, ncard_coe_finset, Fin.card_Ioi]
  have := (e q).2.2
  omega

variable {n₁ : ℕ} {c' : Fin n₁ → ℝ → IdealRealization side₀}
  {γ' : Fin m₀ → ℝ → IdealRealization side₀}

/-- **The arcs around a fan.**  Let the normal system `U` close arcs `γ'` which run with constant
speed in it and are homotopic with fixed ends to those of a fan input `γ`, and let `x` be its
corner numbers.  An arc, read from an end with rank `r` on the side which leaves a cusp, is
homotopic with fixed ends to a path around the fan of the cusp exactly when `r` is less than the
corner numbers of the fan; then its other end has the number `r` on the last side of the fan. -/
theorem IsFanInput.exists_fanPath_iff {c₂ : Fin n₀ → ℝ → IdealRealization side₀}
    (hin : P.IsFanInput hsurj c γ e) (hC : P.IsClosing e c₂ γ' U β)
    (hn : (P.triangulation hsurj).IsNormalSystem U)
    (hend : ∀ k b, γ' k (endParam b) = γ k (endParam b)) (q : Fin m₀ × Bool)
    (haff : ∃ (i : Fin N) (s₀ d : ℝ), d ≠ 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, P.incl (γ' q.1 x) = U i (s₀ + x * d))
    (hhom : ∃ G : ℝ × ℝ → IdealRealization side₀,
      ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, G (0, x) = γ q.1 x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, G (1, x) = γ' q.1 x) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G (u, 0) = γ q.1 0 ∧ G (u, 1) = γ q.1 1)
    {x : P.Face → Fin 3 → ℕ}
    (hx : ∀ f k, ((P.triangulation hsurj).sideParams (⋃ i, range (U i)) f k).ncard =
      x f k + x f (k + 1))
    {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}
    (hfan : IsBoundaryFan hs₀.out c₀ n a k) (hb : (e q).1.1 = (a 0, k 0)) {r : ℕ}
    (hr : r + (e q).2 + 1 = P.num (e q).1) :
    ((∀ i < n, r < x (Sum.inl (a i)) (k i)) →
      (∃ (g : ℝ → IdealRealization side₀) (h₁ h₂ : C(I, IdealRealization side₀)),
        IsFanPath side₀ n a k g ∧ (∀ s : I, h₁ s = g s) ∧ (∀ s : I, h₂ s = arcEnd γ q s) ∧
          h₁.HomotopicRel h₂ {0, 1}) ∧
      (e (q.1, !q.2)).1.1 = (a (n - 1), k (n - 1) + 2) ∧ ((e (q.1, !q.2)).2 : ℕ) = r ∧
      ∃ T : Set (IdealRealization P.side), T.Finite ∧ T.ncard ≤ n + 1 ∧
        P.incl '' (γ' q.1 '' Icc 0 1) ∩ ⋃ l, (P.triangulation hsurj).edgeSet l ⊆ T) ∧
    ∀ (g : ℝ → IdealRealization side₀) (h₁ h₂ : C(I, IdealRealization side₀)),
      IsFanPath side₀ n a k g → (∀ s : I, h₁ s = g s) → (∀ s : I, h₂ s = arcEnd γ q s) →
        h₁.HomotopicRel h₂ {0, 1} → ∀ i < n, r < x (Sum.inl (a i)) (k i) := by
  classical
  have := Fintype.ofFinite P.Face
  have hlam := IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)
  have hIb : ∀ s : Bool, endParam s ∈ Icc (0 : ℝ) 1 := fun s => by cases s <;> simp [endParam]
  -- the path read from the end `q`, as an affine part of a curve of the system
  set g := arcEnd γ' q with hgdef
  obtain ⟨i, s₁, d, hd, hU⟩ : ∃ (i : Fin N) (s₁ d : ℝ), d ≠ 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, P.incl (g x) = U i (s₁ + x * d) := by
    obtain ⟨i, s₀, d, hd, hU⟩ := haff
    obtain ⟨j, _ | _⟩ := q
    · exact ⟨i, s₀, d, hd, fun x hx => hU x hx⟩
    · refine ⟨i, s₀ + d, -d, neg_ne_zero.2 hd, fun x hx => ?_⟩
      exact (hU (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).trans
        (congrArg (U i) (by ring))
  obtain ⟨ε, hε, hεd⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * d := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have harc : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → (if q.2 then 1 - x else x) ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    split_ifs
    · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · exact hx
  have hbd : ∀ x ∈ Icc (0 : ℝ) 1, (g x ∈ (𝓡∂ 2).boundary (IdealRealization side₀) ↔
      x = 0 ∨ x = 1) := by
    intro x hx
    rw [hgdef, arcEnd, hC.isLoopArcSystem.mem_boundary_iff q.1 _ (harc x hx)]
    split_ifs <;> constructor <;> rintro (h | h) <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  have hg0 : g 0 = γ' q.1 (endParam q.2) := by
    obtain ⟨j, _ | _⟩ := q <;> simp [hgdef, arcEnd, endParam]
  have hg1 : g 1 = γ' q.1 (endParam !q.2) := by
    obtain ⟨j, _ | _⟩ := q <;> simp [hgdef, arcEnd, endParam]
  obtain ⟨X, hX, hXe⟩ := hC.mem_sideSet q
  have hedge : ∃ l, U i s₁ ∈ (P.triangulation hsurj).edgeSet l := by
    refine ⟨P.side (Sum.inl (e q).1.1.1) (e q).1.1.2, ?_⟩
    have h0 := hU 0 (left_mem_Icc.2 zero_le_one)
    rw [zero_mul, add_zero] at h0
    rw [← h0, hg0, ← hXe, incl_mk]
    exact (P.triangulation hsurj).faceMap_mem_edgeSet (f := Sum.inl (e q).1.1.1) hX
  obtain ⟨m, t, f, A, B, y, hcut, hAB, hF, ht0⟩ :=
    hn.exists_isCutStructure_through hlam i hε hedge
  have ht : t 0 < t 0 + ε * d := lt_add_of_pos_right _ hεd
  have hgδ : ∀ s ∈ Icc (0 : ℝ) 1, P.incl (g s) = U i (ε * (t 0 + s * (t 0 + ε * d - t 0))) := by
    intro s hs
    rw [hU s hs, ht0, add_sub_cancel_left, mul_add, ← mul_assoc, hεε, one_mul,
      show ε * (s * (ε * d)) = (ε * ε) * (s * d) by ring, hεε, one_mul]
  have hint : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∉ (𝓡∂ 2).boundary (IdealRealization side₀) :=
    fun s hs h => by
      rcases (hbd s (Ioo_subset_Icc_self hs)).1 h with h' | h'
      · exact hs.1.ne' h'
      · exact hs.2.ne h'
  have hbd1 := (hbd 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)
  -- the first piece starts on the side of `q`, at the end `q`
  obtain ⟨N', f₀, Y, -, hf₀, hch, -, -, hfst, -⟩ :=
    exists_isCrossingChain_of_isCutStructure (hsurj := hsurj) hcut ht hgδ hbd1 hint
  have hY := hch.eq_mk 0 N'.zero_le 0 ⟨hch.start.le, (hch.time_mem (i := 0 + 1) (by omega)).1⟩
  obtain ⟨ef, eX⟩ := eq_of_mk_eq_mk_of_isBoundarySide hs₀.out hX (e q).1.2
    (g := f₀ 0) (y := Y 0 0) (by rw [hXe, ← hg0, hY])
  rw [eX] at hfst
  have hA0 : A 0 = (e q).1.1.2 := side_unique X.2 hfst hX
  have hf0 : f 0 = Sum.inl (e q).1.1.1 := by
    have := hf₀ 0 N'.zero_le
    rw [ef] at this
    exact_mod_cast this
  have hy0 : y 0 (t 0) = (X : Fin 3 → ℝ) := by
    obtain ⟨hm, hz⟩ := hcut.lift 0 (t 0) ⟨le_rfl, (hcut.strictMono (by norm_num)).le⟩
    have h0 := hgδ 0 (left_mem_Icc.2 zero_le_one)
    rw [zero_mul, add_zero, hg0, ← hXe, incl_mk] at h0
    rw [← h0, hf0] at hz
    have hsame := (mk_eq_mk_iff (P.sideLeTwo_side hs₀.out)).1
      (show IdealRealization.mk P.side (Sum.inl (e q).1.1.1) ⟨_, hm⟩ = _ from hz)
    rcases hsame with ⟨-, h'⟩ | ⟨l, l', hne, hl, hm0, hm1, -, -⟩
    · exact congrArg Subtype.val h'
    · obtain rfl : l = A 0 := side_unique hm hm0 (hcut.start 0)
      rw [hA0] at hne hl
      obtain rfl : l' = (e q).1.1.2 := side_unique X.2 hm1 hX
      exact absurd rfl hne
  -- the ranks
  have hmono : ∀ p p' : Fin m₀ × Bool, (e p).1 = (e p').1 → ((e p).2 : ℕ) < (e p').2 →
      P.sidePos hsurj (Label.old (side₀ (e p).1.1.1 (e p).1.1.2))
          (P.incl (γ' p'.1 (endParam p'.2))) <
        P.sidePos hsurj (Label.old (side₀ (e p).1.1.1 (e p).1.1.2))
          (P.incl (γ' p.1 (endParam p.2))) := fun p p' h h' => by
    rw [hend, hend]
    exact hin.sidePos_lt h h'
  obtain ⟨hb₁, hb₂⟩ := Prod.mk.inj (Prod.mk.eta.trans hb : ((e q).1.1.1, (e q).1.1.2) = (a 0, k 0))
  have hrk : (P.triangulation hsurj).sideRank (⋃ i, range (U i)) (f 0) (A 0)
      (y 0 (t 0) (A 0 + 1)) = r := by
    have := (hC.sideRank_add_number hsurj hmono q hX hXe).1
    rw [hf0, hy0, hA0]
    omega
  have hsub : range (fun s => U i (ε * s)) ⊆ ⋃ i, range (U i) := by
    rintro _ ⟨s, rfl⟩
    exact mem_iUnion.2 ⟨i, mem_range_self _⟩
  have hfin : ∀ f k, ((P.triangulation hsurj).sideParams (⋃ i, range (U i)) f k).Finite := by
    choose m' t' f' a' b' y' hcs using fun i => (hn.isEdgeTransverse i).exists_isCutStructure hlam
      (hn.contMDiff i) (hn.periodic i) (hn.exists_mem_edgeSet i)
    exact fun f k => IsNormalSystem.finite_sideParams hcs f k
  have h0 : (f 0, A 0) = (Sum.inl (a 0), k 0) := by rw [hf0, hA0, hb₁, hb₂]
  -- the homotopy, read from the end `q`
  obtain ⟨G, hG, hG0, hG1, hGe⟩ := hhom
  have hcont : ∀ u ∈ Icc (0 : ℝ) 1,
      Continuous fun s : I => G (u, if q.2 then 1 - (s : ℝ) else s) := fun u hu =>
    hG.comp_continuous (continuous_const.prodMk (Continuous.if_const _ (by fun_prop) (by fun_prop)))
      fun s => ⟨hu, harc s s.2⟩
  let k₁ : C(I, IdealRealization side₀) :=
    ⟨fun s => G (1, if q.2 then 1 - (s : ℝ) else s), hcont 1 (right_mem_Icc.2 zero_le_one)⟩
  let k₀ : C(I, IdealRealization side₀) :=
    ⟨fun s => G (0, if q.2 then 1 - (s : ℝ) else s), hcont 0 (left_mem_Icc.2 zero_le_one)⟩
  have hk₁ : ∀ s : I, k₁ s = g s := fun s => hG1 _ (harc s s.2)
  have hk₀ : ∀ s : I, k₀ s = arcEnd γ q s := fun s => hG0 _ (harc s s.2)
  have hends : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s : I, s ∈ ({0, 1} : Set I) →
      G (u, if q.2 then 1 - (s : ℝ) else s) = k₁ s := by
    intro u hu s hs
    obtain ⟨e0, e1⟩ := hGe u hu
    obtain ⟨e0', e1'⟩ := hGe 1 (right_mem_Icc.2 zero_le_one)
    rcases hs with rfl | rfl <;> cases hq : q.2 <;> simp [k₁, hq, e0, e1, e0', e1']
  have hk : k₁.HomotopicRel k₀ {0, 1} :=
    ⟨{ toFun := fun p : I × I => G ((σ p.1 : I), if q.2 then 1 - (p.2 : ℝ) else p.2)
       continuous_toFun := hG.comp_continuous
          (((continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_fst))).prodMk
            (Continuous.if_const _ (by fun_prop) (by fun_prop))) fun p => ⟨(σ p.1).2, harc _ p.2.2⟩
       map_zero_left := fun s => by simp [k₁]
       map_one_left := fun s => by simp [k₀]
       prop' := fun u s hs => hends _ (σ u).2 s hs }⟩
  refine ⟨fun hlt => ?_, fun g' h₁ h₂ hg' e₁ e₂ hh => ?_⟩
  · obtain ⟨hfp, htn, Z, hZ, hgZ, hrZ⟩ := isFanPath_of_rank_lt (hsurj := hsurj) hcut
      hsub hfin hF hx ht hgδ hbd1 hint hfan h0 hrk hlt
    refine ⟨⟨g, k₁, k₀, hfp, hk₁, hk₀, hk⟩, ?_⟩
    obtain ⟨Z', hZ', hZe'⟩ := hC.mem_sideSet (q.1, !q.2)
    rw [← hg1] at hZe'
    have hlast : (e (q.1, !q.2)).1.1 = (a (n - 1), k (n - 1) + 2) := by
      have hmem : g 1 ∈ sideSet (⟨(a (n - 1), k (n - 1) + 2), hfan.last⟩ : BoundarySide side₀) :=
        ⟨Z, hZ, hgZ.symm⟩
      exact congrArg Subtype.val (eq_of_mem_sideSet ⟨Z', hZ', hZe'⟩ hmem)
    refine ⟨hlast, ?_, ?_⟩
    swap
    · -- the points on the edges are among the ends of the pieces
      have hsub : P.incl '' (γ' q.1 '' Icc 0 1) ∩ ⋃ l, (P.triangulation hsurj).edgeSet l ⊆
          (fun j : ℕ => U i (ε * t j)) '' Iic n := by
        rintro _ ⟨⟨_, ⟨s, hs, rfl⟩, rfl⟩, hl⟩
        obtain ⟨u, hu, hus⟩ : ∃ u ∈ Icc (0 : ℝ) 1, g u = γ' q.1 s := by
          refine ⟨_, harc s hs, ?_⟩
          obtain ⟨j, _ | _⟩ := q <;> simp [hgdef, arcEnd]
        rw [← hus, hgδ u hu] at hl ⊢
        obtain ⟨j, hj⟩ := (hcut.mem_edgeSet_iff _).1 (mem_iUnion.1 hl)
        have h0 : t 0 ≤ t j := by
          rw [hj]
          nlinarith [hu.1]
        have h1 : t j ≤ t (n : ℤ) := by
          rw [hj, htn]
          nlinarith [hu.2]
        obtain ⟨j', rfl⟩ := Int.eq_ofNat_of_zero_le (hcut.strictMono.le_iff_le.1 h0)
        refine ⟨j', ?_, ?_⟩
        · exact_mod_cast hcut.strictMono.le_iff_le.1 h1
        · exact congrArg (fun z => U i (ε * z)) hj
      refine ⟨_, (finite_Iic n).image _, (ncard_image_le (finite_Iic n)).trans ?_, hsub⟩
      rw [← Finset.coe_Iic, ncard_coe_finset, Nat.card_Iic]
    obtain ⟨e1, e2⟩ := Prod.mk.inj
      (Prod.mk.eta.trans hlast : ((e (q.1, !q.2)).1.1.1, (e (q.1, !q.2)).1.1.2) = _)
    obtain ⟨hs1, hs2⟩ := hC.sideRank_add_number hsurj hmono (q.1, !q.2) (X := Z)
      (by rw [e2]; exact hZ) (by rw [e1, ← hg1]; exact hgZ.symm)
    rw [e1, e2] at hs1 hs2
    omega
  · exact rank_lt_of_isFanPath (hsurj := hsurj) hcut hAB hsub hfin hF hx ht hgδ hbd1 hint
      hfan h0 hrk hg' e₁ hk₁
      (hh.trans (by
        rw [show h₂ = k₀ from ContinuousMap.ext fun s => (e₂ s).trans (hk₀ s).symm]
        exact hk.symm))

end Surface.ClosurePattern
