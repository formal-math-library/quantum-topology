import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Film
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Fold
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Transport

/-!
# Rounding the corners of a cut

For a thin cut in a collar that keeps the level a homeomorphism carries the children together onto
the outer pattern of the cornered cut, with edge, sutures, filled sutures and level. It moves
points in the collar alone: over each line it straightens the suture and folds the edge.

Original definition: the rounding in the level argument for the genus bound in zero surgery.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_isTransport_children`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Within the wall a point is tied to the circle of the rim below it. -/
theorem exists_parallel_iff (hφ : P.IsSheet φ) {γ : ℝ} (hγ : 0 < γ) (hγw : γ ≤ C.width ^ 2 / 64)
    {l : P.rim φ} {u : Ioo (-1 : ℝ) 1} (hu : |u.1| ≤ C.wall γ) :
    (∃ y ∈ connectedComponentIn {p ∈ P.edge | cutGauge φ p ≤ γ} (C.window (l, u)).1,
      P.IsParallelToFilled φ y) ↔ P.IsParallelToFilled φ l.1 := by
  set S := {p ∈ P.edge | cutGauge φ p ≤ γ}
  have hw := C.width_pos
  let ι : P.rim φ × Ioo (-1 : ℝ) 1 → N := fun v => (C.window v).1
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp C.isOpenEmbedding_window.isEmbedding
  constructor
  · rintro ⟨y, hy, hpar⟩
    set D := connectedComponentIn S (C.window (l, u)).1
    have hDr : D ⊆ range ι := fun p hp => by
      obtain ⟨hpe, hpg⟩ := connectedComponentIn_subset _ _ hp
      obtain ⟨v, hv⟩ : (⟨p, hpe⟩ : P.edge) ∈ range C.window := by_contra fun hn => by
        have h1 := C.le_cutGauge_edge hn
        nlinarith [pow_pos hw 2, show cutGauge φ p ≤ γ from hpg]
      exact ⟨v, congrArg Subtype.val hv⟩
    have hpre : IsPreconnected (ι ⁻¹' D) :=
      hι.toIsInducing.isPreconnected_image.1
        (by rw [image_preimage_eq_of_subset hDr]; exact isPreconnected_connectedComponentIn)
    have hmem : (C.window (l, u)).1 ∈ S :=
      ⟨(C.window (l, u)).2, (C.gauge_window_le_iff hγ hγw hφ l u).2 hu⟩
    have hsub := ((hpre.image (fun v => (v.1).1)
      (continuous_subtype_val.comp continuous_fst).continuousOn)).subset_connectedComponentIn
        (x := l.1) ⟨(l, u), mem_connectedComponentIn hmem, rfl⟩ (F := P.rim φ)
        fun _ ⟨v, _, hv⟩ => hv ▸ v.1.2
    refine (hpar.of_mem_component (y := l.1) ?_)
    have hy' : y ∈ (fun v : P.rim φ × Ioo (-1 : ℝ) 1 => (v.1).1) '' (ι ⁻¹' D) :=
      ⟨(⟨y, hpar.1⟩, ⟨0, by norm_num⟩), by
        show ι _ ∈ D
        rw [show ι (⟨y, hpar.1⟩, ⟨0, by norm_num⟩) = y from C.window_zero _]
        exact hy, rfl⟩
    rw [← connectedComponentIn_eq (hsub hy')]
    exact mem_connectedComponentIn l.2
  · intro hl
    set J : Set (Ioo (-1 : ℝ) 1) := {v | |v.1| ≤ C.wall γ}
    have hJ : IsPreconnected J := by
      rw [← IsInducing.subtypeVal.isPreconnected_image,
        show Subtype.val '' J = Icc (-C.wall γ) (C.wall γ) from ?_]
      · exact isPreconnected_Icc
      refine Set.ext fun x => ⟨fun ⟨v, hv, e⟩ => e ▸ abs_le.1 hv, fun hx => ?_⟩
      have h8 := (C.wall_pos_lt hγ hγw).2
      exact ⟨⟨x, by linarith [hx.1], by linarith [hx.2]⟩, show |x| ≤ C.wall γ from abs_le.2 hx, rfl⟩
    have hsub := (hJ.image (fun v => ι (l, v))
      ((hι.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
        ).subset_connectedComponentIn ⟨u, hu, rfl⟩ (F := S) fun _ ⟨v, hv, e⟩ =>
          e ▸ ⟨(C.window (l, v)).2, (C.gauge_window_le_iff hγ hγw hφ l v).2 hv⟩
    exact ⟨l.1, hsub ⟨⟨0, by norm_num⟩,
      show |(0 : ℝ)| ≤ _ by rw [abs_zero]; exact (C.wall_pos_lt hγ hγw).1.le, C.window_zero l⟩, hl⟩

namespace Bounds.IsThin

variable {B : C.Bounds} {c ε : ℝ}

/-- **Rounding.** A homeomorphism that keeps the level carries the children of a thin cut together
onto the outer pattern of the cornered cut. -/
theorem exists_isTransport_children {z : N → ℝ} {r : ℝ} (hφ : P.IsSheet φ)
    (hC : KeepsLevel C z r) (hB : B.IsThin c ε) (hthin : ∀ δ ∈ Ioc 0 ε, B.IsThin c δ) {n : ℕ}
    (Q : Fin n → Piece N) (hQ : ∀ i, P.IsChildOfWidth φ ε (Q i))
    (hcover : ⋃ i, (Q i).side = {x | 0 ≤ P.cutHeight φ ε x}) :
    ∃ f g : N → N, Pattern.IsTransport
      ⟨⋃ i, (Q i).side, ⋃ i, (Q i).edge, ⋃ i, (Q i).sutures, ⋃ i, (Q i).filled⟩
      (P.cornerCut φ c ε false) (z ⁻¹' {r}) (z ⁻¹' {r}) f g := by
  classical
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨id, id, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, continuousOn_id,
      continuousOn_id, fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩
  obtain ⟨η, hG⟩ := hB.exists_isGraph hφ
  obtain ⟨θ, hθc, hθb, hθ1, hθfix, hθz, hθl, hθgap⟩ := hG.exists_straighten hC
  obtain ⟨Φ, hΦc, hΦi, hΦimg, hΦz, hΦl, hΦ1, hΦwall, hΦbot, hΦsut⟩ := hG.exists_fold hC
  have hε := hB.width_pos
  have hc := hB.height_pos
  have hd := C.depth_pos
  have hw := C.width_pos
  have hγ : 0 < ε / c := div_pos hε hc
  set k := c / C.depth with hk
  have hk0 : 0 < k := div_pos hc hd
  have hk8 : k ≤ 1 / 8 := hB.height_div_le
  have hkd : C.depth * k = c := mul_div_cancel₀ _ hd.ne'
  set D : Set P.edge := {x | ε / c ≤ cutGauge φ x.1}
  have hgc : Continuous fun y => cutGauge φ y := (contMDiff_cutGauge hφ.contMDiff).continuous
  have : CompactSpace P.edge := isCompact_iff_compactSpace.1 P.isCompact_edge
  have hDc : IsCompact D :=
    (isClosed_le continuous_const (hgc.comp continuous_subtype_val)).isCompact
  set I : Set (P.edge × ℝ) := D ×ˢ Icc (0 : ℝ) 1
  have hIc : IsCompact I := hDc.prod isCompact_Icc
  -- the gauge over the collar
  have hgz : ∀ (x : P.edge) (t : Ioo (-1 : ℝ) 1), 0 ≤ t.1 →
      x ∈ range C.window ∧ cutGauge φ (C.collar (x, t)) = cutGauge φ x.1 ∨
      x ∉ range C.window ∧ ε / c < cutGauge φ (C.collar (x, t)) ∧ ε / c < cutGauge φ x.1 := by
    intro x t ht
    by_cases hxw : x ∈ range C.window
    · exact Or.inl ⟨hxw, by simp only [cutGauge, C.apply_collar_of_mem hxw ht]⟩
    · refine Or.inr ⟨hxw, lt_of_lt_of_le ?_ (C.gauge_collar x t hxw ht), hB.div_lt_cutGauge hxw⟩
      nlinarith [hB.div_le_width, pow_pos hw 2]
  have hgD : ∀ x ∈ D, ∀ t : Ioo (-1 : ℝ) 1, 0 ≤ t.1 → ε / c ≤ cutGauge φ (C.collar (x, t)) :=
    fun x hx t ht => (hgz x t ht).elim (fun h => h.2.symm ▸ hx) fun h => h.2.1.le
  have hgiff : ∀ x : P.edge, ∀ t : Ioo (-1 : ℝ) 1, 0 ≤ t.1 →
      (cutGauge φ (C.collar (x, t)) ≤ ε / c ↔ cutGauge φ x.1 ≤ ε / c) ∧
      (cutGauge φ (C.collar (x, t)) = ε / c ↔ cutGauge φ x.1 = ε / c) := fun x t ht => by
    rcases hgz x t ht with ⟨-, e⟩ | ⟨-, h1, h2⟩
    · rw [e]; exact ⟨Iff.rfl, Iff.rfl⟩
    · exact ⟨iff_of_false h1.not_ge h2.not_ge, iff_of_false h1.ne' h2.ne'⟩
  -- the two coordinates
  have hηI : ∀ x ∈ D, 0 < (η x).1 ∧ (η x).1 ≤ k := fun x hx =>
    ⟨(hG.isOnCut x hx).pos, by rw [hk, le_div_iff₀' hd]; exact (hG.isOnCut x hx).le⟩
  have hup : ∀ x ∈ D, ∀ t : Ioo (-1 : ℝ) 1, t.1 ∈ Icc 0 (2 * k) →
      (0 ≤ P.cutHeight φ ε (C.collar (x, t)) ↔ (η x).1 ≤ t.1) ∧
      (P.cutHeight φ ε (C.collar (x, t)) = 0 ↔ t.1 = (η x).1) := by
    intro x hx t ht
    obtain ⟨hη0, hηk⟩ := hηI x hx
    have hval : ∀ u : Ioo (-1 : ℝ) 1, P.cutHeight φ ε (C.collar (x, u)) =
        cutGauge φ (C.collar (x, u)) * (C.depth * u) -
          cutGauge φ (C.collar (x, η x)) * (C.depth * η x) := fun u => by
      rw [(hG.isOnCut x hx).eq, cutHeight, C.height_collar]
    have h2c : ∀ u : Ioo (-1 : ℝ) 1, u.1 ≤ 2 * k → C.depth * u ≤ 2 * c := fun u hu => by
      nlinarith [mul_le_mul_of_nonneg_left hu hd.le]
    rw [hval]
    rcases lt_trichotomy t.1 (η x).1 with hlt | heq | hlt
    · have := hB.mul_height_lt hx ht.1 hlt (h2c _ (by linarith))
      exact ⟨iff_of_false (by linarith) hlt.not_ge, iff_of_false (by linarith) hlt.ne⟩
    · obtain rfl : t = η x := Subtype.ext heq
      simp
    · have := hB.mul_height_lt hx hη0.le hlt (h2c _ ht.2)
      exact ⟨iff_of_true (by linarith) hlt.le, iff_of_false (by linarith) hlt.ne'⟩
  let tη : P.edge × ℝ → ℝ := fun v => (η v.1).1 + v.2 * (2 * k - (η v.1).1)
  have htη : ∀ v ∈ I, (η v.1).1 ≤ tη v ∧ tη v ∈ Icc 0 (2 * k) ∧
      (middle (tη v)).1 = tη v := fun v hv => by
    obtain ⟨hη0, hηk⟩ := hηI v.1 hv.1
    have h1 : 0 ≤ v.2 * (2 * k - (η v.1).1) := mul_nonneg hv.2.1 (by linarith)
    have h2 : v.2 * (2 * k - (η v.1).1) ≤ 2 * k - (η v.1).1 :=
      mul_le_of_le_one_left (by linarith) hv.2.2
    refine ⟨le_add_of_nonneg_right h1, ⟨by simp only [tη]; linarith, by simp only [tη]; linarith⟩,
      middle_eq (abs_le.2 ⟨by simp only [tη]; linarith, by simp only [tη]; linarith⟩)⟩
  let κ : P.edge × ℝ → N := fun v => C.collar (v.1, middle (tη v))
  let μ : P.edge × ℝ → N := fun v => C.collar (Φ (θ (v.2, v.1), v.2))
  have hθD : ∀ τ, ∀ x ∈ D, θ (τ, x) ∈ D := fun τ x hx => by
    by_contra hn
    have hlt : cutGauge φ (θ (τ, x)).1 < ε / c := not_le.1 hn
    have := (hθb τ).1 (a₁ := θ (τ, x)) (a₂ := x) (hθfix τ _ hlt.le)
    rw [this] at hlt
    exact hlt.not_ge hx
  have hθI : MapsTo (fun v : P.edge × ℝ => (θ (v.2, v.1), v.2)) I I :=
    fun v hv => ⟨hθD _ _ hv.1, hv.2⟩
  have hκc : ContinuousOn κ I := by
    have h1 : ContinuousOn (fun v : P.edge × ℝ => (η v.1).1) I :=
      continuous_subtype_val.comp_continuousOn
        (hG.continuousOn.comp continuous_fst.continuousOn fun v hv => hv.1)
    exact C.isOpenEmbedding_collar.continuous.comp_continuousOn
      (continuous_fst.continuousOn.prodMk (continuous_middle.comp_continuousOn
        (h1.add (continuous_snd.continuousOn.mul (continuousOn_const.sub h1)))))
  have hμc : ContinuousOn μ I :=
    C.isOpenEmbedding_collar.continuous.comp_continuousOn (hΦc.comp
      ((hθc.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd).continuousOn hθI)
  have hκi : InjOn κ I := fun v hv w hw he => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding_collar.injective he)
    have e3 := congrArg Subtype.val e2
    simp only at e1
    simp only [(htη v hv).2.2, (htη w hw).2.2, tη] at e3
    rw [e1] at e3
    refine Prod.ext e1 (mul_right_cancel₀ ?_ (add_left_cancel e3))
    linarith [(hηI w.1 hw.1).2]
  have hμi : InjOn μ I := fun v hv w hw he => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1
      (hΦi (hθI hv) (hθI hw) (C.isOpenEmbedding_collar.injective he))
    simp only at e1 e2
    rw [e2] at e1
    exact Prod.ext ((hθb w.2).1 e1) e2
  set K := κ '' I
  set K' := μ '' I
  have hKc : IsCompact K := hIc.image_of_continuousOn hκc
  have hK' : K' = C.collar '' (D ×ˢ {t : Ioo (-1 : ℝ) 1 | (t : ℝ) ∈ Icc 0 (2 * k)}) := by
    rw [← hΦimg, image_image]
    refine subset_antisymm (image_subset_iff.2 fun v hv => ⟨_, hθI hv, rfl⟩) ?_
    rintro _ ⟨⟨y, τ⟩, ⟨hy, hτ⟩, rfl⟩
    obtain ⟨x, hx⟩ := (hθb τ).2 y
    simp only at hx
    refine ⟨(x, τ), ⟨?_, hτ⟩, by simp only [μ, hx]⟩
    by_contra hn
    have hlt : cutGauge φ x.1 < ε / c := not_le.1 hn
    rw [hθfix τ x hlt.le] at hx
    exact hn (hx ▸ hy)
  have hKin : ∀ x ∈ D, ∀ t : Ioo (-1 : ℝ) 1, t.1 ∈ Icc (η x).1 (2 * k) →
      C.collar (x, t) ∈ K := fun x hx t ht => by
    obtain ⟨hη0, hηk⟩ := hηI x hx
    have hden : 0 < 2 * k - (η x).1 := by linarith
    have hv : ((x, (t.1 - (η x).1) / (2 * k - (η x).1)) : P.edge × ℝ) ∈ I :=
      ⟨hx, div_nonneg (by linarith [ht.1]) hden.le, (div_le_one hden).2 (by linarith [ht.2])⟩
    refine ⟨_, hv, congrArg C.collar (Prod.ext rfl (Subtype.ext ?_))⟩
    rw [(htη _ hv).2.2]
    simp only [tη, div_mul_cancel₀ _ hden.ne']
    ring
  set R : Set N :=
    {y | c ≤ P.height y ∧ ε ≤ cutGauge φ y * P.height y ∧
      (2 * c ≤ P.height y ∨ cutGauge φ y ≤ ε / c)}
  have hRc : IsClosed R :=
    (isClosed_le continuous_const P.continuous_height).inter
      ((isClosed_le continuous_const (hgc.mul P.continuous_height)).inter
        ((isClosed_le continuous_const P.continuous_height).union
          (isClosed_le hgc continuous_const)))
  set S : Set N := {x | 0 ≤ P.cutHeight φ ε x}
  have hKS : ∀ v ∈ I, κ v ∈ S := fun v hv => by
    obtain ⟨h1, h2, h3⟩ := htη v hv
    exact (hup v.1 hv.1 (middle (tη v)) (by rw [h3]; exact h2)).1.2 (by rw [h3]; exact h1)
  have hSeq : S = K ∪ R := by
    refine subset_antisymm (fun y hy => ?_) (union_subset ?_ ?_)
    · have hy' : ε ≤ cutGauge φ y * P.height y := sub_nonneg.1 hy
      have hh : 0 < P.height y :=
        pos_of_mul_pos_right (lt_of_lt_of_le hε hy') (Complex.normSq_nonneg _)
      rcases le_or_gt (2 * c) (P.height y) with h2 | h2
      · exact Or.inr ⟨by linarith, hy', Or.inl h2⟩
      obtain ⟨⟨x, t⟩, rfl⟩ := C.mem_range_collar y hh.le (by linarith [hB.height_lt_depth])
      rw [C.height_collar] at hh h2
      have ht : t.1 ∈ Icc 0 (2 * k) := ⟨(pos_of_mul_pos_right hh hd.le).le, by nlinarith⟩
      by_cases hx : x ∈ D
      · exact Or.inl (hKin x hx t ⟨(hup x hx t ht).1.1 hy, ht.2⟩)
      · have hg := ((hgiff x t ht.1).1).2 (not_le.1 hx).le
        refine Or.inr ⟨?_, hy', Or.inr hg⟩
        by_contra hlt
        rw [C.height_collar] at hlt hy'
        rw [le_div_iff₀ hc] at hg
        nlinarith [mul_lt_mul_of_pos_left (not_le.1 hlt) (pos_of_mul_pos_left
          (lt_of_lt_of_le hε hy') hh.le)]
    · rintro _ ⟨v, hv, rfl⟩
      exact hKS v hv
    · exact fun y hy => sub_nonneg.2 hy.2.1
  let f : N → N := fun y => if h : y ∈ K then μ h.choose else y
  have hfκ : ∀ v ∈ I, f (κ v) = μ v := fun v hv => by
    have h : κ v ∈ K := mem_image_of_mem κ hv
    simp only [f, dif_pos h]
    exact congrArg μ (hκi h.choose_spec.1 hv h.choose_spec.2)
  have hfR : ∀ y ∈ R, f y = y := fun y hy => by
    by_cases hK : y ∈ K
    · obtain ⟨v, hv, rfl⟩ := hK
      rw [hfκ v hv]
      obtain ⟨h1, h2, h3⟩ := htη v hv
      obtain ⟨hη0, hηk⟩ := hηI v.1 hv.1
      rcases hy.2.2 with hh | hh
      · have hv2 : v.2 = 1 := by
          simp only [κ, C.height_collar, h3, tη] at hh
          refine le_antisymm hv.2.2 (le_of_mul_le_mul_right ?_
            (by linarith : 0 < 2 * k - (η v.1).1))
          have := le_of_mul_le_mul_left (show C.depth * (2 * k) ≤
            C.depth * ((η v.1).1 + v.2 * (2 * k - (η v.1).1)) by linarith) hd
          linarith
        simp only [μ, κ, hv2, hθ1]
        obtain ⟨e1, e2⟩ := hΦ1 v.1 hv.1
        refine congrArg C.collar (Prod.ext e1 (Subtype.ext ?_))
        rw [e2, h3]
        simp only [tη, hv2]
        ring
      · have hgx : cutGauge φ v.1.1 = ε / c :=
          le_antisymm (((hgiff v.1 _ (h3.symm ▸ h2.1)).1).1 hh) hv.1
        have hηk' : (η v.1).1 = k := by
          obtain ⟨-, e⟩ := (hG.isOnCut v.1 hv.1).depth_mul_eq hε
            (by_contra fun hxw => (hB.div_lt_cutGauge hxw).ne' hgx)
          rw [hgx, div_div_cancel₀ hε.ne', ← hkd] at e
          exact mul_left_cancel₀ hd.ne' e
        simp only [μ, κ, hθfix v.2 v.1 hgx.le]
        obtain ⟨e1, e2⟩ := hΦwall v.1 v.2 hgx hv.2
        refine congrArg C.collar (Prod.ext e1 (Subtype.ext ?_))
        rw [e2, h3]
        simp only [tη, hηk']
        ring
    · simp only [f, dif_neg hK]
  have hScl : IsClosed S :=
    isClosed_le continuous_const (P.continuous_cutHeight hφ.contMDiff.continuous ε)
  have hSs : IsCompact S := P.isCompact_side.of_isClosed_subset hScl fun y hy =>
    (pos_of_mul_pos_right (lt_of_lt_of_le hε (sub_nonneg.1 (show 0 ≤ P.cutHeight φ ε y from hy)))
      (Complex.normSq_nonneg _)).le
  have hfc : ContinuousOn f S := by
    rw [hSeq]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hfR) hKc.isClosed hRc
    rcases isEmpty_or_nonempty (P.edge × ℝ) with hE | hE
    · rw [show K = ∅ from image_eq_empty.2 (eq_empty_of_isEmpty I)]
      exact continuousOn_empty _
    refine (hμc.comp (continuousOn_invFunOn hIc hκc hκi) fun y hy =>
      invFunOn_mem hy).congr fun y hy => ?_
    obtain ⟨v, hv, rfl⟩ := hy
    rw [hfκ v hv, comp_apply, hκi.leftInvOn_invFunOn hv]
  have hK'R : ∀ y ∈ K', y ∈ R → y ∈ K := fun y hy hyR => by
    rw [hK'] at hy
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hy
    exact hKin x hx t ⟨(hup x hx t ht).1.1 (sub_nonneg.2 hyR.2.1), ht.2⟩
  have hfi : InjOn f S := by
    rw [hSeq]
    have hKK : InjOn f K := by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ he
      rw [hfκ v hv, hfκ w hw] at he
      rw [hμi hv hw he]
    have hx : ∀ a ∈ K, ∀ b ∈ R, f a = f b → a = b := fun a ha b hb he => by
      rw [hfR b hb] at he
      have hbK : b ∈ K := hK'R b (by
        obtain ⟨v, hv, rfl⟩ := ha
        exact ⟨v, hv, (hfκ v hv).symm.trans he⟩) hb
      exact hKK ha hbK (he.trans (hfR b hb).symm)
    rintro a (ha | ha) b (hb | hb) he
    exacts [hKK ha hb he, hx a ha b hb he, (hx b hb a ha he.symm).symm,
      by rwa [hfR a ha, hfR b hb] at he]
  -- the target
  have hside' : (P.cornerCut φ c ε false).side = K' ∪ R := by
    ext y
    rw [mem_cornerCut_side_false]
    constructor
    · rintro ⟨hy0, hy⟩
      by_cases hR : y ∈ R
      · exact Or.inr hR
      have hlt : P.height y < 2 * c := not_le.1 fun h2 =>
        hR ⟨by linarith, by rwa [max_eq_left (by linarith)] at hy, Or.inl h2⟩
      obtain ⟨⟨x, t⟩, rfl⟩ := C.mem_range_collar y hy0 (by linarith [hB.height_lt_depth])
      rw [C.height_collar] at hy0 hlt hy
      have ht : t.1 ∈ Icc 0 (2 * k) := ⟨nonneg_of_mul_nonneg_right hy0 hd, by nlinarith⟩
      refine Or.inl (hK' ▸ ⟨(x, t), ⟨?_, ht⟩, rfl⟩)
      by_contra hx
      rcases le_or_gt (C.depth * t) c with hle | hgt
      · rw [max_eq_right hle, ← div_le_iff₀ hc] at hy
        rcases hgz x t ht.1 with ⟨-, e⟩ | ⟨-, -, e⟩
        · exact hx (show ε / c ≤ cutGauge φ x.1 by rw [← e]; exact hy)
        · exact hx e.le
      · refine hR ⟨by rw [C.height_collar]; exact hgt.le, ?_,
          Or.inr (((hgiff x t ht.1).1).2 (not_le.1 hx).le)⟩
        rwa [max_eq_left hgt.le, ← C.height_collar x t] at hy
    · rintro (hy | hy)
      · rw [hK'] at hy
        obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hy
        refine ⟨C.height_nonneg x ht.1, ?_⟩
        have := hgD x hx t ht.1
        rw [div_le_iff₀ hc] at this
        exact this.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Complex.normSq_nonneg _))
      · exact ⟨hc.le.trans hy.1, by rw [max_eq_left hy.1]; exact hy.2.1⟩
  have hmaps : f '' S = (P.cornerCut φ c ε false).side := by
    rw [hside', hSeq, image_union, image_congr (fun y hy => hfR y hy : ∀ y ∈ R, f y = id y)]
    simp only [image_id']
    congr 1
    rw [image_image]
    exact image_congr hfκ
  refine ⟨f, invFunOn f S, ?_⟩
  have hedge : ∀ i, (Q i).edge = (Q i).side ∩ {x | P.cutHeight φ ε x = 0} := fun i => (hQ i).edge_eq
  have hedgeU : (⋃ i, (Q i).edge) = S ∩ {x | P.cutHeight φ ε x = 0} := by
    simp only [hedge, ← iUnion_inter, hcover, S]
  have hsutU : (⋃ i, (Q i).sutures) = (⋃ i, (Q i).edge) ∩ {x | P.cutSign φ x = 0} := by
    simp only [fun i => (hQ i).sutures_eq, ← iUnion_inter]
  have hfillU : ∀ x ∈ ⋃ i, (Q i).edge, (x ∈ ⋃ i, (Q i).filled ↔ P.cutSign φ x = 0 ∧
      ∃ y ∈ closure (connectedComponentIn (P.sutureFilm φ ε) x),
        y ∈ P.filled ∨ P.IsParallelToFilled φ y) := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    constructor
    · intro hf
      obtain ⟨j, hj⟩ := mem_iUnion.1 hf
      have hjs := (Q j).filled_subset hj
      exact ⟨(((hQ j).2.2.2.1 x hjs.1).2).1 hjs.2, ((hQ j).2.2.2.2 x hjs).1 hj⟩
    · rintro ⟨h0, hy⟩
      have hs : x ∈ (Q i).sutures := by rw [(hQ i).sutures_eq]; exact ⟨hi, h0⟩
      exact mem_iUnion.2 ⟨i, ((hQ i).2.2.2.2 x hs).2 hy⟩
  have hcopy : ∀ x ∈ D, ∀ t : Ioo (-1 : ℝ) 1, t.1 ∈ Icc 0 (2 * k) →
      (cutGauge φ (C.collar (x, t)) * max (P.height (C.collar (x, t))) c = ε ↔
        cutGauge φ x.1 = ε / c ∧ t.1 ≤ k) := fun x hx t ht => by
    have hg := hgD x hx t ht.1
    rw [C.height_collar]
    rcases le_or_gt t.1 k with hle | hgt
    · rw [max_eq_right (by nlinarith), ← eq_div_iff hc.ne', (hgiff x t ht.1).2,
        and_iff_left hle]
    · rw [max_eq_left (by nlinarith)]
      refine iff_of_false (fun e => ?_) fun e => hgt.not_ge e.2
      rw [div_le_iff₀ hc] at hg
      have hgp : 0 < cutGauge φ (C.collar (x, t)) := lt_of_lt_of_le hγ (hgD x hx t ht.1)
      nlinarith [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hgt hd) hgp]
  have hsubE : ∀ y, y ∈ (P.cornerCut φ c ε false).edge ↔
      y ∈ (P.cornerCut φ c ε false).side ∧
        (P.height y = 0 ∨ cutGauge φ y * max (P.height y) c = ε) := fun y => by
    refine ⟨fun hy => hy.elim (fun hh => ⟨hh.2, Or.inl hh.1⟩) fun hh =>
      ⟨⟨hh.1, hh.2.ge⟩, Or.inr hh.2⟩, fun hy => hy.2.elim (fun hh => Or.inl ⟨hh, hy.1⟩)
      fun hh => Or.inr ⟨hy.1.1, hh⟩⟩
  -- on the bottom
  have hbottom : ∀ v ∈ I, κ v ∈ (⋃ i, (Q i).edge) ↔ v.2 = 0 := fun v hv => by
    obtain ⟨h1, h2, h3⟩ := htη v hv
    rw [hedgeU]
    refine (and_iff_right (hKS v hv)).trans ?_
    show P.cutHeight φ ε (κ v) = 0 ↔ _
    rw [(hup v.1 hv.1 (middle (tη v)) (by rw [h3]; exact h2)).2, h3]
    simp only [tη, add_eq_left, mul_eq_zero]
    exact or_iff_left (by linarith [(hηI v.1 hv.1).2])
  have himg : ∀ v ∈ I, (Φ (θ (v.2, v.1), v.2)).1 ∈ D ∧
      ((Φ (θ (v.2, v.1), v.2)).2 : ℝ) ∈ Icc 0 (2 * k) := fun v hv =>
    (hΦimg ▸ mem_image_of_mem Φ (hθI hv) :)
  have hnoR : ∀ y ∈ ⋃ i, (Q i).edge, y ∈ R → P.cutSign φ y ≠ 0 ∧ P.height y ≠ 0 :=
    fun y hy hyR => by
      rw [hedgeU] at hy
      refine ⟨fun h0 => ?_, (hc.trans_le hyR.1).ne'⟩
      have := hB.cutSign_mul_im_neg hφ hy.2 (by linarith [hyR.1])
      rw [h0, zero_mul] at this
      exact lt_irrefl _ this
  -- sutures on the bottom
  have hκ0 : ∀ x : P.edge, (x, (0 : ℝ)) ∈ I → κ (x, 0) = C.collar (x, η x) := fun x hx => by
    refine congrArg C.collar (Prod.ext rfl (Subtype.ext ?_))
    rw [(htη _ hx).2.2]
    simp only [tη, zero_mul, add_zero]
  have hbot : ∀ x : P.edge, (x, (0 : ℝ)) ∈ I →
      (μ (x, 0) ∈ (P.cornerCut φ c ε false).sutures ↔ P.cutSign φ (κ (x, 0)) = 0) ∧
      (μ (x, 0) ∈ (P.cornerCut φ c ε false).filled ↔
        P.cutSign φ (κ (x, 0)) = 0 ∧
          ∃ y ∈ closure (connectedComponentIn (P.sutureFilm φ ε) (κ (x, 0))),
            y ∈ P.filled ∨ P.IsParallelToFilled φ y) := fun x hx => by
    obtain ⟨hyD, hyt⟩ := himg (x, 0) hx
    rw [hκ0 x hx, (hG.isOnCut x hx.1).cutSign_eq_zero_iff hε, hθgap x hx.1,
      ← hΦsut _ (hθD 0 x hx.1)]
    set y := (Φ (θ (0, x), 0)).1
    set t := (Φ (θ (0, x), 0)).2
    have hy : μ (x, 0) = C.collar (y, t) := rfl
    have hht : P.height (C.collar (y, t)) = 0 ↔ t.1 = 0 := by
      rw [C.height_collar, mul_eq_zero, or_iff_right hd.ne']
    have hyside : C.collar (y, t) ∈ (P.cornerCut φ c ε false).side := by
      rw [hside', ← hy]
      exact Or.inl (mem_image_of_mem μ hx)
    have h00 : t.1 = 0 → C.collar (y, t) = y.1 := fun e => by
      rw [show t = ⟨0, by norm_num⟩ from Subtype.ext e, C.collar_zero]
    have hsw : ∀ p : Prop, (C.collar (y, t) ∈ P.edge ∩
        (P.side ∩ {x | cutGauge φ x * max (P.height x) c = ε}) ∧ p) ↔
        (t.1 = 0 ∧ cutGauge φ y.1 = ε / c ∧ p) := fun p => by
      constructor
      · rintro ⟨⟨he, -, hcp⟩, hp⟩
        have e := hht.1 he
        exact ⟨e, ((hcopy y hyD t hyt).1 hcp).1, hp⟩
      · rintro ⟨e, hg, hp⟩
        exact ⟨⟨hht.2 e, hyside.1, (hcopy y hyD t hyt).2 ⟨hg, by linarith⟩⟩, hp⟩
    have hsut : C.collar (y, t) ∈ (P.cornerCut φ c ε false).sutures ↔
        t.1 = 0 ∧ (P.sign y.1 = 0 ∨
          cutGauge φ y.1 = ε / c ∧ 0 ≤ P.sign y.1 * (φ y.1).im) := by
      show (_ ∈ P.sutures ∧ _ ∈ (P.cornerCut φ c ε false).side) ∨ (_ ∧ _) ↔ _
      rw [hsw]
      simp only [cond_false, one_mul]
      constructor
      · rintro (⟨⟨he, hs⟩, -⟩ | ⟨e, hg, hs⟩)
        · have e := hht.1 he
          rw [h00 e] at hs
          exact ⟨e, Or.inl hs⟩
        · rw [h00 e] at hs
          exact ⟨e, Or.inr ⟨hg, hs⟩⟩
      · rintro ⟨e, hs | ⟨hg, hs⟩⟩
        · exact Or.inl ⟨⟨hht.2 e, by rwa [h00 e]⟩, hyside⟩
        · exact Or.inr ⟨e, hg, by rwa [h00 e]⟩
    rw [hy]
    refine ⟨hsut, ?_⟩
    show (_ ∈ P.filled ∧ _ ∈ (P.cornerCut φ c ε false).side) ∨ (_ ∧ _) ↔ _
    rw [hsw]
    simp only [cond_false, one_mul]
    have hcrit : P.cutGap φ ε (C.collar (x, η x)) = 0 →
        ((∃ w ∈ closure (connectedComponentIn (P.sutureFilm φ ε) (C.collar (x, η x))),
          w ∈ P.filled ∨ P.IsParallelToFilled φ w) ↔ y ∈ C.filledLines) := fun h0 => by
      rw [hG.filled_iff hthin hx.1 h0, hΦl, hθl]
    have hwin : cutGauge φ y.1 = ε / c → ∀ p : N → Prop, (∀ w, p w ↔ P.IsParallelToFilled φ w) →
        ((∃ w ∈ connectedComponentIn {q ∈ P.edge | cutGauge φ q ≤ ε / c} y.1, p w) ↔
          y ∈ C.filledLines) := fun hg p hp => by
      have hyw : y ∈ range C.window := by_contra fun hn => (hB.div_lt_cutGauge hn).ne' hg
      obtain ⟨⟨l, u⟩, hlu⟩ := hyw
      simp only [hp]
      rw [← hlu] at hg ⊢
      rw [exists_parallel_iff hφ hγ hB.div_le_width
        ((C.gauge_window_eq_iff hγ hB.div_le_width hφ l u).1 hg).le,
        C.window_mem_filledLines_iff hφ]
    constructor
    · rintro (⟨hf, -⟩ | ⟨e, hg, hs, hpar⟩)
      · have hs := P.filled_subset hf
        have e := hht.1 hs.1
        rw [h00 e] at hs hf
        refine ⟨⟨e, Or.inl hs.2⟩, (hcrit ?_).2
          (Or.inl ⟨⟨y.1, hs⟩, ⟨0, by norm_num⟩, hf, Subtype.ext (C.band_zero _)⟩)⟩
        rw [hθgap x hx.1, ← hΦsut _ (hθD 0 x hx.1)]
        exact ⟨e, Or.inl hs.2⟩
      · rw [h00 e] at hs hpar
        refine ⟨⟨e, Or.inr ⟨hg, hs.le⟩⟩, (hcrit ?_).2 ((hwin hg _ fun _ => Iff.rfl).1 hpar)⟩
        rw [hθgap x hx.1, ← hΦsut _ (hθD 0 x hx.1)]
        exact ⟨e, Or.inr ⟨hg, hs.le⟩⟩
    · rintro ⟨⟨e, hs⟩, hcr⟩
      have hfl : y ∈ C.filledLines := (hcrit (by
        rw [hθgap x hx.1, ← hΦsut _ (hθD 0 x hx.1)]
        exact ⟨e, hs⟩)).1 hcr
      rw [h00 e]
      by_cases hs0 : P.sign y.1 = 0
      · refine Or.inl ⟨?_, h00 e ▸ hyside⟩
        rcases hfl with ⟨p, s, hp, he⟩ | ⟨l, s, hl, he⟩
        · have hs' : s.1 = 0 := by
            rw [← he, C.sign_band, mul_eq_zero, or_iff_right C.margin_pos.ne'] at hs0
            exact hs0
          rwa [← he, show s = ⟨0, by norm_num⟩ from Subtype.ext hs', C.band_zero]
        · rw [← he, C.sign_window_eq_zero_iff] at hs0
          exact absurd hs0 (hl.sign_ne_zero)
      · obtain ⟨hg, hs⟩ := hs.resolve_left hs0
        refine Or.inr ⟨e, hg, lt_of_le_of_ne hs fun h00' => ?_, (hwin hg _ fun _ => Iff.rfl).2 hfl⟩
        rcases mul_eq_zero.1 h00'.symm with h' | h'
        · exact hs0 h'
        · have hyw : y ∈ range C.window := by_contra fun hn => (hB.div_lt_cutGauge hn).ne' hg
          obtain ⟨⟨l, u⟩, hlu⟩ := hyw
          rw [← hlu, C.im_window, mul_eq_zero, or_iff_right hw.ne'] at h'
          rw [← hlu, C.gauge_window_eq_iff hγ hB.div_le_width hφ, h', abs_zero] at hg
          exact (C.wall_pos_lt hγ hB.div_le_width).1.ne hg
  refine
    { edge_subset := iUnion_mono fun i => fun x (hx : (Q i).height x = 0) => hx.ge
      edge_subset' := fun y hy => ((hsubE y).1 hy).1
      continuousOn := ?_, continuousOn_inv := ?_, mapsTo := ?_, mapsTo_inv := ?_
      leftInvOn := ?_, rightInvOn := ?_, mem_edge := fun x hx => ?_
      mem_sutures := fun x hx => ?_, mem_filled := fun x hx => ?_, mem_level := fun x hx => ?_ }
  · show ContinuousOn f (⋃ i, (Q i).side)
    rw [hcover]; exact hfc
  · rw [← hmaps]; exact continuousOn_invFunOn hSs hfc hfi
  · show MapsTo f (⋃ i, (Q i).side) _
    rw [hcover]; exact hmaps ▸ mapsTo_image f S
  · show MapsTo _ _ (⋃ i, (Q i).side)
    rw [hcover]; exact fun y hy => invFunOn_mem (hmaps.symm ▸ hy :)
  · show LeftInvOn _ f (⋃ i, (Q i).side)
    rw [hcover]; exact hfi.leftInvOn_invFunOn
  · exact fun y hy => invFunOn_eq (hmaps.symm ▸ hy :)
  all_goals
    simp only at hx ⊢
  · rw [hcover] at hx
    have hx' : x ∈ K ∪ R := hSeq ▸ hx
    rcases hx' with ⟨v, hv, rfl⟩ | hR
    · rw [hfκ v hv, hbottom v hv, hsubE]
      obtain ⟨hyD, hyt⟩ := himg v hv
      have hside : μ v ∈ (P.cornerCut φ c ε false).side :=
        hside' ▸ Or.inl (mem_image_of_mem μ hv)
      rw [and_iff_right hside]
      simp only [μ]
      rw [← Prod.mk.eta (p := Φ (θ (v.2, v.1), v.2)), hcopy _ hyD _ hyt, C.height_collar,
        mul_eq_zero, or_iff_right hd.ne']
      exact hΦbot _ _ (hθD _ _ hv.1) hv.2
    · rw [hfR x hR, hsubE, hedgeU]
      have hside : x ∈ (P.cornerCut φ c ε false).side := hside' ▸ Or.inr hR
      refine (and_iff_right hside).trans ?_
      rw [max_eq_left hR.1, or_iff_right (hc.trans_le hR.1).ne']
      exact ⟨fun e => ⟨hx, sub_eq_zero.2 e⟩, fun e => sub_eq_zero.1 e.2⟩
  · have hxS : x ∈ K ∪ R := hSeq ▸ (hedgeU ▸ hx).1
    rw [hsutU]
    rcases hxS with ⟨v, hv, rfl⟩ | hR
    · obtain ⟨x₀, τ⟩ := v
      obtain rfl : τ = 0 := (hbottom _ hv).1 hx
      rw [hfκ _ hv, (hbot x₀ hv).1]
      exact (and_iff_right hx).symm
    · obtain ⟨h1, h2⟩ := hnoR x hx hR
      rw [hfR x hR]
      exact iff_of_false (fun hs => hs.elim (fun hs => h2 hs.1.1) fun hs => h2 hs.1.1)
        fun hs => h1 hs.2
  · have hxS : x ∈ K ∪ R := hSeq ▸ (hedgeU ▸ hx).1
    rw [hfillU x hx]
    rcases hxS with ⟨v, hv, rfl⟩ | hR
    · obtain ⟨x₀, τ⟩ := v
      obtain rfl : τ = 0 := (hbottom _ hv).1 hx
      rw [hfκ _ hv, (hbot x₀ hv).2]
    · obtain ⟨h1, h2⟩ := hnoR x hx hR
      rw [hfR x hR]
      exact iff_of_false (fun hs => hs.elim (fun hs => h2 (P.filled_subset hs.1).1)
        fun hs => h2 hs.1.1) fun hs => h1 hs.1
  · rw [hcover] at hx
    have hx' : x ∈ K ∪ R := hSeq ▸ hx
    rcases hx' with ⟨v, hv, rfl⟩ | hR
    · rw [hfκ v hv]
      show z (μ v) = r ↔ z (κ v) = r
      simp only [μ, κ]
      rw [← Prod.mk.eta (p := Φ (θ (v.2, v.1), v.2)), hC.collar, hC.collar, hΦz, hθz]
    · rw [hfR x hR]

end Bounds.IsThin

end Canon.Sutured.CutCollar

end
