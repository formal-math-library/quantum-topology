/-
The discs of a normal surface with two sides.
-/
import Canon.Lemmas.NormalEfficiency.PieceSigns
import Canon.Lemmas.NormalEfficiency.TruncatedInclusion
import Canon.Lemmas.NormalSurface.Gluing.CompatibleCoordinates
import Canon.Lemmas.NormalSurface.Gluing.CoordinateEquations
import Canon.Lemmas.NormalSurface.Gluing.Isotopy
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutSurface
import Canon.Manifold3.TwoSided

/-!
# Normal surfaces with two sides

Let a normal surface have two sides: near it the space falls into two open sets, and every point of
the surface is a limit of both.  Then each disc of the surface has one of them on either side of it,
and next to an arc the sides of the two discs there are the same.  So the discs have sides that
agree across the arcs.

## Main results

* `ComparisonTheorems.NormalEfficiency.isCoorientable_of_sides`: the sides of the discs.
* `ComparisonTheorems.NormalEfficiency.isCoorientable_of_isTwoSided`: the same for a two-sided normal
  surface of a triangulated space.
-/

open Set Topology NormalSurface NormalSurfaces TetrahedralGluing

namespace ComparisonTheorems.NormalEfficiency

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {S : Set g.space} {t : τ}

/-- The coordinates of a surface without octagons can be put in flat position. -/
theorem isFlatCoordinates (h : g.HasPieceCoordinates S x)
    (hoct : ∀ t k, 7 ≤ k.val → x (t, k) = 0) : IsFlatCoordinates g x :=
  ⟨fun f b => g.arcSum_eq_of_hasPieceCoordinates h f b, h.isCompatible g fun t =>
    (Finset.sum_eq_zero fun (k : Fin 3) _ =>
      hoct t (k.natAdd 7) (Nat.le_add_right 7 k)).trans_le zero_le_one,
    hoct⟩

/-- Near the points inside a tetrahedron the space is the tetrahedron. -/
theorem exists_isOpen_of_ne_zero (g : TetrahedralGluing τ) (t : τ)
    {W : Set (stdSimplex ℝ (Fin 4))} (hW : IsOpen W)
    (h0 : ∀ y ∈ W, ∀ i, (y : Fin 4 → ℝ) i ≠ 0) :
    ∃ O : Set g.space, IsOpen O ∧ ∀ u y, toSpace g u y ∈ O ↔ u = t ∧ y ∈ W := by
  obtain ⟨O, hO⟩ := g.exists_tetrahedronPart_eq (fun u => {y | u = t ∧ y ∈ W}) fun u a y hy =>
    iff_of_false (fun h => h0 _ h.2 (g.vertexMap (u, a) a) (by rw [permPoint_apply, hy]))
      fun h => h0 _ h.2 a hy
  refine ⟨O, ?_, fun u y => Set.ext_iff.1 (hO u) y⟩
  rw [← (isQuotientMap_quot_mk (r := g.Glued)).isOpen_preimage, isOpen_sigma_iff]
  intro u
  show IsOpen (g.tetrahedronPart u O)
  rw [hO]
  by_cases h : u = t <;> simp [h, hW]

/-- Across a type of flat discs every level near them is taken, in every face that they cut. -/
theorem exists_discLevel_eq (hx : IsFlatCoordinates g x) {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) {r : ℝ} (hr : |r| < 1 / 2)
    (y : stdSimplex ℝ (Fin 4)) (hu : 0 < ∑ i ∈ separatedCorners k, (y : Fin 4 → ℝ) i)
    (hv : 0 < ∑ i ∈ (separatedCorners k)ᶜ, (y : Fin 4 → ℝ) i) :
    ∃ z : stdSimplex ℝ (Fin 4), discLevel x t k z - (j + 1) = r ∧
      ∀ i, (z : Fin 4 → ℝ) i = 0 ↔ (y : Fin 4 → ℝ) i = 0 := by
  have hc := mem_Ioo_of_near hj hr
  have hs := hx.isLevelSplit t k
  have hd := hs.moveDet_pos (coord_nonneg y) hu hv
  refine ⟨⟨levelMove (separatedCorners k) (discWeight x t k) (j + 1 + r) y,
    hs.levelMove_mem (coord_nonneg y) hu hv (Ioo_subset_Icc_self hc)⟩, ?_, fun i => ?_⟩
  · rw [discLevel_eq_sum]
    exact (congrArg (· - ((j : ℝ) + 1)) (hs.sum_levelMove (coord_nonneg y) hu hv)).trans
      (add_sub_cancel_left _ _)
  · show levelMove _ _ _ y i = 0 ↔ _
    rw [levelMove, mul_eq_zero, or_iff_left]
    split_ifs
    · refine (div_pos (sub_pos.2 ((mul_lt_mul_of_pos_right hc.2 hv).trans_le ?_)) hd).ne'
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hs.le j (Finset.mem_compl.1 hj)) (coord_nonneg y j)
    · exact (div_pos (sub_pos.2 ((Finset.sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos
        (coord_nonneg y j) (hs.nonpos j hj)).trans_lt (mul_pos hc.1 hu))) hd).ne'

/-- The sign of a signed number. -/
theorem signedBy_pos_iff {e : ZMod 2} {r : ℝ} (hr : r ≠ 0) :
    0 < signedBy e r ↔ (e = 0 ↔ 0 < r) := by
  unfold signedBy
  split_ifs with h
  · simp [h]
  · simp [h, hr.le_iff_lt]

section

variable (hx : IsFlatCoordinates g x) {A B : Set g.space} (hA : IsOpen A) (hB : IsOpen B)
  (hAB : Disjoint A B) (hSA : Disjoint A (flatSurface x g)) (hSB : Disjoint B (flatSurface x g))
  (hcA : flatSurface x g ⊆ closure A) (hcB : flatSurface x g ⊆ closure B)
  (hn : A ∪ B ∪ flatSurface x g ∈ 𝓝ˢ (flatSurface x g))

include hx hA hB hAB hSA hSB hcA hcB hn

/-- **A flat disc has one of the open sets on either side.** -/
theorem exists_side {k : Fin 7} {j : ℕ} (hj : j < x (t, k.castLE (by norm_num))) :
    ∃ (ν : ZMod 2) (η : ℝ), 0 < η ∧ ∀ y : stdSimplex ℝ (Fin 4), discLevel x t k y - (j + 1) ≠ 0 →
      |discLevel x t k y - (j + 1)| < η →
        (toSpace g t y ∈ A ↔ 0 < signedBy ν (discLevel x t k y - (j + 1))) := by
  have hl : Continuous fun y : stdSimplex ℝ (Fin 4) => discLevel x t k y - (j + 1) :=
    (continuous_discLevel x t k).sub continuous_const
  have hm : Continuous (toSpace g t) :=
    continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)))
  have hF : ∀ y : stdSimplex ℝ (Fin 4), |discLevel x t k y - (j + 1)| < 1 / 2 →
      (toSpace g t y ∈ flatSurface x g ↔ discLevel x t k y - (j + 1) = 0) := fun y hy => by
    refine (Set.ext_iff.1 (hx.tetrahedronPart_flatSurface t) y).trans
      ⟨?_, fun h => ⟨k, j, hj, h⟩⟩
    rintro ⟨k', j', hj', h'⟩
    replace h' : discLevel x t k' y - (j' + 1) = 0 := h'
    obtain ⟨rfl, rfl⟩ := hx.eq_of_near hj' hj (by rw [h']; norm_num) hy
    exact h'
  obtain ⟨U, hU, hFU, hUn⟩ := mem_nhdsSet_iff_exists.1 hn
  obtain ⟨η, hη, hηU⟩ := ((hU.preimage hm).isClosed_compl.isCompact).exists_forall_le'
    hl.abs.continuousOn fun y hy => abs_pos.2 fun h0 =>
      hy (hFU ((hF y (by rw [h0]; norm_num)).2 h0))
  have hcov : ∀ y : stdSimplex ℝ (Fin 4), discLevel x t k y - (j + 1) ≠ 0 →
      |discLevel x t k y - (j + 1)| < min η (1 / 2) → toSpace g t y ∈ A ∪ B := fun y h0 hy =>
    (hUn (by_contra fun h => absurd (hηU y h) (not_le.2 (hy.trans_le (min_le_left _ _))))
      ).resolve_right fun h => h0 ((hF y (hy.trans_le (min_le_right _ _))).1 h)
  -- the two strips along the disc
  have habs : ∀ {e : ZMod 2} {y : stdSimplex ℝ (Fin 4)},
      signedBy e (discLevel x t k y - (j + 1)) ∈ Ioo 0 (min η (1 / 2)) →
        discLevel x t k y - (j + 1) ≠ 0 ∧ |discLevel x t k y - (j + 1)| < min η (1 / 2) :=
    fun {e y} h => by
      rw [← abs_signedBy e, abs_of_pos h.1, ← abs_pos, ← abs_signedBy e, abs_of_pos h.1]
      exact h
  have hside : ∀ e : ZMod 2, (toSpace g t '' {y | signedBy e (discLevel x t k y - (j + 1)) ∈
      Ioo 0 (min η (1 / 2))} ⊆ A) ∨ (toSpace g t '' {y | signedBy e (discLevel x t k y - (j + 1)) ∈
      Ioo 0 (min η (1 / 2))} ⊆ B) := fun e => by
    refine IsPreconnected.subset_or_subset hA hB hAB ?_ (IsPreconnected.image ?_ _ hm.continuousOn)
    · rintro _ ⟨y, hy, rfl⟩
      exact hcov y (habs hy).1 (habs hy).2
    · rw [← IsInducing.subtypeVal.isPreconnected_image]
      refine Convex.isPreconnected ?_
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ u v hu hv huv
      refine ⟨⟨_, convex_stdSimplex ℝ (Fin 4) y.2 z.2 hu hv huv⟩, ?_, rfl⟩
      have h := convex_Ioo (𝕜 := ℝ) 0 (min η (1 / 2)) hy hz hu hv huv
      refine (congrArg (· ∈ Ioo (0 : ℝ) (min η (1 / 2))) ?_).mp h
      have hsum : discLevel x t k (u • (y : Fin 4 → ℝ) + v • (z : Fin 4 → ℝ)) =
          u * discLevel x t k y + v * discLevel x t k z := by
        simp only [discLevel_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
          Finset.sum_add_distrib, Finset.mul_sum]
      show u * signedBy e _ + v * signedBy e _ =
        signedBy e (discLevel x t k (u • (y : Fin 4 → ℝ) + v • (z : Fin 4 → ℝ)) - (j + 1))
      rw [hsum]
      unfold signedBy
      split_ifs
      · linear_combination (-(j : ℝ) - 1) * huv
      · linear_combination ((j : ℝ) + 1) * huv
  -- a point of the disc inside the tetrahedron, and points of both open sets near it
  obtain ⟨m, hpos⟩ : ∃ m : stdSimplex ℝ (Fin 4), ∀ i, 0 < (m : Fin 4 → ℝ) i :=
    ⟨⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num⟩, fun _ => one_div_pos.2 four_pos⟩
  obtain ⟨y₀, hy₀, h0⟩ := exists_discLevel_eq hx hj (r := 0) (by norm_num) m
    (Finset.sum_pos (fun i _ => hpos i)
      ((by decide : ∀ k : Fin 7, (separatedCorners k).Nonempty) k))
    (Finset.sum_pos (fun i _ => hpos i)
      ((by decide : ∀ k : Fin 7, (separatedCorners k)ᶜ.Nonempty) k))
  obtain ⟨O, hO, hOW⟩ := exists_isOpen_of_ne_zero g t
    (W := {y | (∀ i, (y : Fin 4 → ℝ) i ≠ 0) ∧ |discLevel x t k y - (j + 1)| < min η (1 / 2)})
    (by
      simp only [ofPred_and, ofPred_forall]
      exact (isOpen_iInter_of_finite fun i => isOpen_ne_fun
        ((continuous_apply i).comp continuous_subtype_val) continuous_const).inter
          (isOpen_lt hl.abs continuous_const)) fun y hy => hy.1
  have hpt : ∀ C : Set g.space, Disjoint C (flatSurface x g) → flatSurface x g ⊆ closure C →
      ∃ (e : ZMod 2) (y : stdSimplex ℝ (Fin 4)), signedBy e (discLevel x t k y - (j + 1)) ∈
        Ioo 0 (min η (1 / 2)) ∧ toSpace g t y ∈ C := fun C hC hcC => by
    obtain ⟨z, hzO, hzC⟩ := mem_closure_iff.1
      (hcC ((hF y₀ (by rw [hy₀]; norm_num)).2 hy₀)) O hO ((hOW t y₀).2 ⟨rfl, fun i hi => by
        exact (hpos i).ne' ((h0 i).1 hi), by rw [hy₀, abs_zero]; exact lt_min hη one_half_pos⟩)
    induction z using Quot.ind with
    | _ p =>
      obtain ⟨u, y⟩ := p
      obtain ⟨rfl, -, hy⟩ := (hOW u y).1 hzO
      have hne : discLevel x u k y - (j + 1) ≠ 0 := fun h =>
        Set.disjoint_left.1 hC hzC ((hF y (hy.trans_le (min_le_right _ _))).2 h)
      refine ⟨if 0 < discLevel x u k y - (j + 1) then 0 else 1, y, ?_, hzC⟩
      have hpos : 0 < signedBy (if 0 < discLevel x u k y - (j + 1) then 0 else 1)
          (discLevel x u k y - (j + 1)) := by
        rw [signedBy_pos_iff hne]
        split_ifs with h <;> simp [h]
      exact ⟨hpos, by rwa [← abs_of_pos hpos, abs_signedBy]⟩
  obtain ⟨e, y₁, hy₁, hA₁⟩ := hpt A hSA hcA
  obtain ⟨e', y₂, hy₂, hB₂⟩ := hpt B hSB hcB
  have heA := (hside e).resolve_right fun h =>
    Set.disjoint_left.1 hAB hA₁ (h (mem_image_of_mem _ hy₁))
  have heB := (hside e').resolve_left fun h =>
    Set.disjoint_left.1 hAB (h (mem_image_of_mem _ hy₂)) hB₂
  have hee : e ≠ e' := by
    rintro rfl
    exact Set.disjoint_left.1 hAB hA₁ (heB (mem_image_of_mem _ hy₁))
  refine ⟨e, min η (1 / 2), lt_min hη one_half_pos, fun y hy0 hy => ⟨fun hyA => ?_, fun h =>
    heA (mem_image_of_mem _ ⟨h, by rwa [← abs_of_pos h, abs_signedBy]⟩)⟩⟩
  by_contra h
  refine Set.disjoint_left.1 hAB hyA (heB (mem_image_of_mem _ ?_))
  have hpos : 0 < signedBy e' (discLevel x t k y - (j + 1)) := by
    rw [signedBy_pos_iff hy0] at h ⊢
    have := (by decide : ∀ e e' : ZMod 2, e ≠ e' → (e' = 0 ↔ ¬e = 0)) e e' hee
    tauto
  exact ⟨hpos, by rwa [← abs_of_pos hpos, abs_signedBy]⟩

/-- The flat discs have sides that agree across the arcs. -/
theorem isCoorientable_of_flat_sides : g.IsCoorientable x := by
  choose! ν η hη hν using fun (t : τ) (k : Fin 7) (j : ℕ)
    (hj : j < x (t, k.castLE (by norm_num))) =>
      exists_side hx hA hB hAB hSA hSB hcA hcB hn hj
  have h7 : ∀ {p : τ × Fin 10 × ℕ}, p.2.2 < x (p.1, p.2.1) → p.2.1.val < 7 := fun {p} hp => by
    by_contra h
    rw [hx.octagon _ _ (not_lt.1 h)] at hp
    exact absurd hp (Nat.not_lt_zero _)
  refine ⟨fun p => if h : p.2.1.val < 7 then ν p.1 ⟨p.2.1, h⟩ p.2.2 else 0,
    fun ⟨t, k, j⟩ ⟨u, k', j'⟩ a b n hab hp hu hq => ?_⟩
  obtain rfl : u = (g.partner (t, a)).1 := hu
  obtain ⟨k, rfl⟩ : ∃ l : Fin 7, l.castLE (by norm_num) = k := ⟨⟨k, h7 hp.1⟩, rfl⟩
  obtain ⟨k', rfl⟩ : ∃ l : Fin 7, l.castLE (by norm_num) = k' := ⟨⟨k', h7 hq.1⟩, rfl⟩
  simp only [dif_pos (h7 hp.1), dif_pos (h7 hq.1)]
  -- a point of the face near the arc
  obtain ⟨⟨c, hcG, hca⟩, d, hdG, hda⟩ := (by decide : ∀ (k : Fin 7) (a b : Fin 4),
    arcNumber (k.castLE (Nat.le_add_right 7 3)) a b = 1 → (∃ c ∈ separatedCorners k, c ≠ a) ∧
      ∃ d ∈ (separatedCorners k)ᶜ, d ≠ a) k a b hp.2.1
  obtain ⟨m, hma, hm⟩ : ∃ m : stdSimplex ℝ (Fin 4), (m : Fin 4 → ℝ) a = 0 ∧
      ∀ i, i ≠ a → 0 < (m : Fin 4 → ℝ) i :=
    ⟨⟨fun i => if i = a then 0 else 1 / 3, fun i => by dsimp only; split_ifs <;> norm_num, by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        (by decide : ∀ a : Fin 4, (Finset.univ.filter fun i => ¬i = a).card = 3) a]
      norm_num⟩, if_pos rfl, fun i hi => (one_div_pos.2 three_pos).trans_eq (if_neg hi).symm⟩
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < min (1 / 2) (min (η t k j)
      (η (g.partner (t, a)).1 k' j')) :=
    exists_between (lt_min one_half_pos (lt_min (hη _ _ _ hp.1) (hη _ _ _ hq.1)))
  have hr' := lt_min_iff.1 hr
  obtain ⟨y, hy, hy0⟩ := exists_discLevel_eq hx hp.1 (r := r) (by rw [abs_of_pos hr0]; exact hr'.1)
    m (Finset.sum_pos' (fun i _ => coord_nonneg m i) ⟨c, hcG, hm c hca⟩)
    (Finset.sum_pos' (fun i _ => coord_nonneg m i) ⟨d, hdG, hm d hda⟩)
  have hya := (hy0 a).2 hma
  have hlev := hx.discLevel_partner hab.symm hp hq hya
  have h1 := hν t k j hp.1 y (by rw [hy]; exact hr0.ne')
    (by rw [hy, abs_of_pos hr0]; exact (lt_min_iff.1 hr'.2).1)
  have h2 := hν _ k' j' hq.1 (permPoint (g.vertexMap (t, a)) y)
    (by rw [hlev, ← abs_pos, abs_signedBy, hy, abs_pos]; exact hr0.ne')
    (by rw [hlev, abs_signedBy, hy, abs_of_pos hr0]; exact (lt_min_iff.1 hr'.2).2)
  rw [show toSpace g (g.partner (t, a)).1 (permPoint (g.vertexMap (t, a)) y) = toSpace g t y from
    (Quot.sound ((g.glued_iff _ _).2 ⟨a, hya, rfl, rfl⟩)).symm, h1, hlev, signedBy_signedBy, hy,
    signedBy_pos_iff hr0.ne', signedBy_pos_iff hr0.ne'] at h2
  simp only [hr0, iff_true] at h2
  exact (by decide : ∀ u v c d : ZMod 2, (u = 0 ↔ v + (c + d) = 0) → u + d = v + c) _ _ _ _ h2

end

/-- **A normal surface with two sides has discs with sides that agree across the arcs**: `A` and `B`
are the two sides. -/
theorem isCoorientable_of_sides (h : g.HasPieceCoordinates S x)
    (hoct : ∀ t k, 7 ≤ k.val → x (t, k) = 0) {A B : Set g.space} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hSA : Disjoint A S) (hSB : Disjoint B S) (hcA : S ⊆ closure A)
    (hcB : S ⊆ closure B) (hn : A ∪ B ∪ S ∈ 𝓝ˢ S) : g.IsCoorientable x := by
  have hx := isFlatCoordinates h hoct
  obtain ⟨H, -, -, hS, -⟩ :=
    h.isNormallyIsotopic (Retriangulate.hasPieceCoordinates_flatSurface hx)
  obtain ⟨U, hU, hSU, hUn⟩ := mem_nhdsSet_iff_exists.1 hn
  have hi := (H 1).injective
  refine isCoorientable_of_flat_sides hx ((H 1).isOpenMap A hA) ((H 1).isOpenMap B hB)
    ((disjoint_image_iff hi).2 hAB) ?_ ?_ ?_ ?_ (mem_nhdsSet_iff_exists.2 ⟨H 1 '' U,
      (H 1).isOpenMap U hU, ?_, ?_⟩) <;> rw [← hS]
  · exact (disjoint_image_iff hi).2 hSA
  · exact (disjoint_image_iff hi).2 hSB
  · exact (image_mono hcA).trans ((H 1).image_closure A).subset
  · exact (image_mono hcB).trans ((H 1).image_closure B).subset
  · exact image_mono hSU
  · rw [← image_union, ← image_union]
    exact image_mono hUn

/-- A normal surface with a product neighbourhood has discs with sides that agree. -/
theorem isCoorientable_of_isEmbedding (h : g.HasPieceCoordinates S x)
    (hoct : ∀ t k, 7 ≤ k.val → x (t, k) = 0) {Z : Type*} [TopologicalSpace Z]
    {c : Z × Icc (-1 : ℝ) 1 → g.space} (hc : IsEmbedding c) (hS : ∀ p, c p ∈ S ↔ (p.2 : ℝ) = 0)
    (hn : range c ∈ 𝓝ˢ S) : g.IsCoorientable x := by
  obtain ⟨U, hU, hSU, hUc⟩ := mem_nhdsSet_iff_exists.1 hn
  have hcoe : Continuous fun p : Z × Icc (-1 : ℝ) 1 => (p.2 : ℝ) := by fun_prop
  obtain ⟨A, hA, hA'⟩ := hc.isInducing.isOpen_iff.1 (isOpen_lt continuous_const hcoe)
  obtain ⟨B, hB, hB'⟩ := hc.isInducing.isOpen_iff.1 (isOpen_lt hcoe continuous_const)
  replace hA' (p : Z × Icc (-1 : ℝ) 1) : c p ∈ A ↔ 0 < (p.2 : ℝ) := Set.ext_iff.1 hA' p
  replace hB' (p : Z × Icc (-1 : ℝ) 1) : c p ∈ B ↔ (p.2 : ℝ) < 0 := Set.ext_iff.1 hB' p
  have hcl : ∀ {O : Set g.space} {s : Set (Icc (-1 : ℝ) 1)}, ⟨0, by norm_num⟩ ∈ closure s →
      (∀ p : Z × Icc (-1 : ℝ) 1, p.2 ∈ s → c p ∈ O) → S ⊆ closure (U ∩ O) :=
    fun {O s} h0 hO w hw => by
      obtain ⟨⟨z, r⟩, rfl⟩ := hUc (hSU hw)
      obtain rfl : r = ⟨0, by norm_num⟩ := Subtype.ext ((hS _).1 hw)
      refine hU.inter_closure ⟨hSU hw, map_mem_closure (s := univ ×ˢ s) hc.continuous ?_
        fun p hp => hO p hp.2⟩
      rw [closure_prod_eq]
      exact ⟨subset_closure (mem_univ z), h0⟩
  refine isCoorientable_of_sides h hoct (hU.inter hA) (hU.inter hB) (Set.disjoint_left.2 ?_)
    (Set.disjoint_left.2 ?_) (Set.disjoint_left.2 ?_) (hcl (s := Ioi ⟨0, by norm_num⟩) ?_ ?_)
    (hcl (s := Iio ⟨0, by norm_num⟩) ?_ ?_)
    (mem_nhdsSet_iff_exists.2 ⟨U, hU, hSU, fun z hz => ?_⟩)
  · rintro z ⟨hz, h1⟩ ⟨-, h2⟩
    obtain ⟨p, rfl⟩ := hUc hz
    exact lt_asymm ((hA' p).1 h1) ((hB' p).1 h2)
  · rintro z ⟨hz, h1⟩ h2
    obtain ⟨p, rfl⟩ := hUc hz
    exact ((hA' p).1 h1).ne' ((hS p).1 h2)
  · rintro z ⟨hz, h1⟩ h2
    obtain ⟨p, rfl⟩ := hUc hz
    exact ((hB' p).1 h1).ne ((hS p).1 h2)
  · rw [closure_Ioi' ⟨⟨1, by norm_num⟩, show (0 : ℝ) < 1 from one_pos⟩]
    exact self_mem_Ici
  · exact fun p hp => (hA' p).2 hp
  · rw [closure_Iio' ⟨⟨-1, by norm_num⟩, show (-1 : ℝ) < 0 by norm_num⟩]
    exact self_mem_Iic
  · exact fun p hp => (hB' p).2 hp
  · obtain ⟨p, rfl⟩ := hUc hz
    rcases lt_trichotomy (p.2 : ℝ) 0 with hr | hr | hr
    · exact .inl (.inr ⟨hz, (hB' _).2 hr⟩)
    · exact .inr ((hS p).2 hr)
    · exact .inl (.inl ⟨hz, (hA' _).2 hr⟩)

open TuraevViro

/-- **A two-sided normal surface of a triangulated space**, which keeps off the cut corners, has
discs with sides that agree across the arcs. -/
theorem isCoorientable_of_isTwoSided {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {g : TetrahedralGluing T.Tet} (hg : T.HasSamePairings g) (N : T.NormalSurface) {S : Set M}
    (h : g.HasPieceCoordinates (inclusion hg '' S) N.pieceCoordinates)
    (hlt : ∀ t, ∀ y ∈ g.tetrahedronPart t (inclusion hg '' S), ∀ a, T.ideal t a →
      (y : Fin 4 → ℝ) a < 2 / 3) (hS : Manifold3.IsTwoSided S) :
    g.IsCoorientable N.pieceCoordinates := by
  obtain ⟨c, hc, h0, hn, -⟩ := hS
  obtain ⟨V, hV, hSV, hVc⟩ := mem_nhdsSet_iff_exists.1 hn
  have hι := isClosedEmbedding_inclusion hg
  obtain ⟨O, hO, rfl⟩ := hι.isInducing.isOpen_iff.1 hV
  obtain ⟨W, hW⟩ := g.exists_tetrahedronPart_eq
    (fun t => {y | ∀ a, T.ideal t a → (y : Fin 4 → ℝ) a < 2 / 3}) fun t a y hy => by
      refine (g.vertexMap (t, a)).forall_congr_right.symm.trans (forall_congr' fun b => ?_)
      rw [permPoint_apply]
      rcases eq_or_ne b a with rfl | hb
      · simp [hy]
      · rw [ideal_vertexMap_iff hg t hb]
  refine isCoorientable_of_isEmbedding h (pieceCoordinates_eq_zero N) (hι.isEmbedding.comp hc)
    (fun p => ?_) (mem_nhdsSet_iff_exists.2 ⟨O ∩ W, hO.inter ?_, ?_, ?_⟩)
  · refine hι.injective.mem_set_image.trans ⟨fun hp => ?_, fun hp => ?_⟩
    · rw [hc.injective (h0 ⟨_, hp⟩ ⟨0, by norm_num⟩ rfl).symm]
    · rw [show c p = _ from h0 p.1 p.2 hp]
      exact p.1.2
  · rw [← (isQuotientMap_quot_mk (r := g.Glued)).isOpen_preimage, isOpen_sigma_iff]
    intro t
    show IsOpen (g.tetrahedronPart t W)
    rw [hW]
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun _ =>
      isOpen_lt ((continuous_apply a).comp continuous_subtype_val) continuous_const
  · rintro _ ⟨m, hm, rfl⟩
    refine ⟨hSV hm, ?_⟩
    obtain ⟨t, y, rfl⟩ := exists_homeo_mk_eq T m
    rw [inclusion_homeo]
    have := mem_image_of_mem (inclusion hg) hm
    rw [inclusion_homeo] at this
    exact (Set.ext_iff.1 (hW t) ⟨y, y.2.1⟩).2 (hlt t _ this)
  · rintro z ⟨hzO, hzW⟩
    obtain ⟨W', hW'⟩ := exists_image_inclusion_eq hg (S := W) fun t y hy a ha =>
      ((Set.ext_iff.1 (hW t) y).1 hy a ha).le
    obtain ⟨m, -, rfl⟩ := hW'.superset hzW
    obtain ⟨p, hp⟩ := hVc hzO
    exact ⟨p, congrArg (inclusion hg) hp⟩

end ComparisonTheorems.NormalEfficiency
