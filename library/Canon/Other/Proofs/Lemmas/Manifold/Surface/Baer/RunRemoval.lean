import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.FreeRun
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.RunPush
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.StripLowering

/-!
# Removing a run

A run with a free shadow is moved into a thin strip over its segment of the circle and lowered
below the circle, so the curve loses two crossings. As a shortest run has a free shadow, a curve
with a run can always be simplified.

## Main results

* `Canon.Necklace.Frame.exists_fewer_of_free`: a run with a free shadow can be removed;
* `Canon.Necklace.exists_fewer_of_isRun`: a curve with a run can lose two crossings.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {n : ℕ} {N : Necklace F n}

namespace Frame

variable {i : ZMod n} {Φ : N.Frame i} {J : Set (ZMod n)} {β : SimpleClosedCurve (𝓡 2) F}
  {l m : ℕ} {t : ℕ → ℝ} {a b : ℝ} {s : ℕ → ℝ}

omit [T2Space F] in
/-- The quarters of the pieces are on the side of the frame. -/
theorem side_eq_above {j : ℕ} {z : F} (hz : z ∈ N.quarter (Φ.piece j)) :
    N.side (N.plane i) z = Φ.above := by
  have h := N.eq_of_mem_quarter (N.mem_quarter_side (N.notMem_graph_of_mem_quarter hz)) hz
  cases hp : N.plane i <;> simp [piece, sides, hp, Prod.ext_iff] at h ⊢ <;> tauto

/-- Below a thin strip over the segment of a run the rest of the curve only passes its ends. -/
theorem IsShadow.exists_strip (h : Φ.IsShadow β l m t a b s) (hβ : N.IsPosition (N.cores J) β)
    (hba : b < a + 1) (hfree : ∀ x ∈ Ioo a b, Φ.band (x, 0) ∉ range β) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ((l : ℝ) - 1) / 2 < a - 2 * δ ∧ a + 2 * δ < (l : ℝ) / 2 ∧
      (((l + m : ℕ) : ℝ) - 1) / 2 < b - 2 * δ ∧ b + 2 * δ < ((l + m : ℕ) : ℝ) / 2 ∧
      b + 2 * δ < a - 2 * δ + 1 ∧
      ∀ x ∈ Icc (a - 2 * δ) (b + 2 * δ), ∀ y ∈ Icc (0 : ℝ) ε,
        Φ.band (x, y) ∉ β '' Ioo (max (t 0) (t (m + 1))) (min (t 0) (t (m + 1)) + 1) := by
  have hb := Φ.isCircleBand.isAnnularBand
  have ha' := h.mem_a
  have hb' := h.mem_b
  set u := min (t 0) (t (m + 1))
  set v := max (t 0) (t (m + 1))
  have hvu : v < u + 1 := by
    have := h.abs_sub_lt_one hba
    rw [abs_lt] at this
    rcases le_total (t 0) (t (m + 1)) with e | e <;>
      simp only [u, v, min_eq_left, min_eq_right, max_eq_left, max_eq_right, e] <;> linarith
  -- the width
  have key : ∀ {c d : ℝ}, c < d → ∀ᶠ δ in 𝓝[>] (0 : ℝ), c + 4 * δ < d := fun hcd =>
    nhdsWithin_le_nhds (((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 _
      (by simp)).eventually (gt_mem_nhds hcd))
  have hpts : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ {x ∈ Icc (a - 1) (b + 1) | Φ.band (x, 0) ∈ range β},
      x ∈ Icc (a - 2 * δ) (b + 2 * δ) → x ∈ Icc a b := by
    refine (finite_band_mem_range hβ Φ _ _).eventually_all.2 fun x _ => ?_
    rcases lt_or_ge x a with e | e
    · filter_upwards [key e, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ) hx
      linarith [hx.1]
    rcases lt_or_ge b x with e' | e'
    · filter_upwards [key e', self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ) hx
      linarith [hx.2]
    exact .of_forall fun _ _ => ⟨e, e'⟩
  obtain ⟨δ, hδ, h₁, h₂, h₃, h₄, h₅, hS⟩ := (eventually_mem_nhdsWithin.and ((key ha'.1).and
    ((key ha'.2).and ((key hb'.1).and ((key hb'.2).and ((key hba).and hpts)))))).exists
  have hδ0 : 0 < δ := hδ
  have haxis : ∀ x ∈ Icc (a - 2 * δ) (b + 2 * δ), Φ.band (x, 0) ∈ range β → x = a ∨ x = b := by
    intro x hx hr
    obtain ⟨h1, h2⟩ := hS x ⟨⟨by linarith [hx.1, h.lt], by linarith [hx.2, h.lt]⟩, hr⟩ hx
    by_contra hne
    rw [not_or] at hne
    exact hfree x ⟨h1.lt_of_ne' hne.1, h2.lt_of_ne hne.2⟩ hr
  -- next to the ends
  have hsub : ∀ k ≤ m, uIcc (t k) (t (k + 1)) ⊆ Icc u v := fun k hk => by
    have hmem : ∀ q ≤ m + 1, t q ∈ Icc u v := fun q hq => by
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      rcases hq.eq_or_lt with rfl | hlt
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
      exact Ioo_subset_Icc_self (h.mem_uIoo hq0 (by omega))
    exact uIcc_subset_Icc (hmem k (by omega)) (hmem (k + 1) (by omega))
  have hends : ∀ T, T = t 0 ∨ T = t (m + 1) → ∀ᶠ τ in 𝓝 T,
      τ ∈ Icc u v ∨ ∃ x y, β τ = Φ.band (x, y) ∧ y < 0 := by
    intro T hT
    have h0 : ∀ᶠ τ in 𝓝 (t 0), τ ∈ Icc u v ∨ ∃ x y, β τ = Φ.band (x, y) ∧ y < 0 :=
      (Φ.eventually_outside (h.isPiece (Nat.zero_le m)) h.crossing_first ha' h.eq_a one_pos).mono
        fun τ hτ => hτ.imp (hsub 0 (Nat.zero_le m) ·) fun ⟨x, y, e, hy, _⟩ => ⟨x, y, e, hy⟩
    have h1 : ∀ᶠ τ in 𝓝 (t (m + 1)), τ ∈ Icc u v ∨ ∃ x y, β τ = Φ.band (x, y) ∧ y < 0 :=
      (Φ.eventually_outside (h.isPiece (le_refl m)).symm h.crossing_last hb' h.eq_b one_pos).mono
        fun τ hτ => hτ.imp (fun e => hsub m le_rfl (by rwa [uIcc_comm])) fun ⟨x, y, e, hy, _⟩ =>
          ⟨x, y, e, hy⟩
    rcases hT with rfl | rfl
    exacts [h0, h1]
  obtain ⟨η₀, hη₀, hη₀'⟩ := Metric.eventually_nhds_iff.1 (hends u (min_choice _ _))
  obtain ⟨η₁, hη₁, hη₁'⟩ := Metric.eventually_nhds_iff.1 (hends v (max_choice _ _))
  set η := min (min (η₀ / 2) (η₁ / 2)) ((u + 1 - v) / 4)
  have hη : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hη' : η ≤ η₀ / 2 ∧ η ≤ η₁ / 2 ∧ η ≤ (u + 1 - v) / 4 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have huv : u ≤ v := min_le_max
  have hnear : ∀ τ ∈ Ioo v (u + 1), τ ∈ Icc (v + η) (u + 1 - η) ∨
      ∃ x y, β τ = Φ.band (x, y) ∧ y < 0 := by
    intro τ hτ
    by_cases h1 : τ < v + η
    · refine .inr ((hη₁' ?_).resolve_left fun e => hτ.1.not_ge e.2)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.1, hη'.2.1]
    by_cases h2 : u + 1 - η < τ
    · refine .inr ?_
      have := (hη₀' (show dist (τ - 1) u < η₀ by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.2, hη'.1])).resolve_left
          fun e => by linarith [hτ.2, e.1]
      rwa [β.periodic.sub_eq] at this
    exact .inl ⟨not_lt.1 h1, not_lt.1 h2⟩
  -- the height
  set R := β '' Icc (v + η) (u + 1 - η)
  obtain ⟨A, B, -, hB, hA, h0B, hAB⟩ := generalized_tube_lemma
    (isCompact_Icc (a := a - 2 * δ) (b := b + 2 * δ)) (isCompact_singleton (x := (0 : ℝ)))
    (((isCompact_Icc.image β.contMDiff_toFun.continuous).isClosed.isOpen_compl (s := R)).preimage
      hb.contMDiff.continuous) (by
      rintro ⟨x, y⟩ ⟨hx, rfl⟩ ⟨τ, hτ, e⟩
      obtain ⟨T, hT, hTe⟩ : ∃ T ∈ Icc u v, β T = β τ := by
        rcases haxis x hx ⟨τ, e⟩ with rfl | rfl
        · exact ⟨t 0, ⟨min_le_left _ _, le_max_left _ _⟩, h.eq_a.trans e.symm⟩
        · exact ⟨t (m + 1), ⟨min_le_right _ _, le_max_right _ _⟩, h.eq_b.trans e.symm⟩
      obtain ⟨z, hz⟩ := β.injective_mod T τ hTe
      have h1 : (0 : ℝ) < z := by linarith [hτ.1, hT.2]
      have h2 : (z : ℝ) < 1 := by linarith [hτ.2, hT.1]
      have h1' : (0 : ℤ) < z := by exact_mod_cast h1
      have h2' : z < 1 := by exact_mod_cast h2
      omega)
  obtain ⟨ε, hε, hεB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hB.mem_nhds (h0B rfl))
  refine ⟨δ, ε, hδ0, hε, by linarith, by linarith, by linarith, by linarith, by linarith,
    fun x hx y hy ⟨τ, hτ, e⟩ => ?_⟩
  rcases hnear τ hτ with hτ' | ⟨x', y', e', hy'⟩
  · exact hAB (mk_mem_prod (hA hx) (hεB (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]; exact hy.2)))
      ⟨τ, hτ', e⟩
  · obtain ⟨hyy, -⟩ := hb.injective_mod (x, y) (x', y') (e.symm.trans e')
    simp only at hyy
    linarith [hy.1]

variable [IsManifold (𝓡 2) ∞ F]

/-- **A run with a free shadow can be removed.** -/
theorem exists_fewer_of_free (hβ : N.IsPosition (N.cores J) β)
    (hP : ∀ τ, β τ ∈ N.cores J → ∃ k, β τ = N.vertex k) (h : Φ.IsShadow β l m t a b s)
    (hba : b < a + 1) (hfree : ∀ x ∈ Ioo a b, Φ.band (x, 0) ∉ range β)
    (hfree' : ∀ k, 1 ≤ k → k ≤ m → ∀ r ∈ Ico 0 (s k),
      Φ.arc (decide (Even (l + k))) (r, 0) ∉ range β) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, Reaches (N.cores J) β γ ∧ N.IsPosition (N.cores J) γ ∧
      N.crossingCount (N.cores J) γ + 2 ≤ N.crossingCount (N.cores J) β := by
  have hb := Φ.isCircleBand.isAnnularBand
  obtain ⟨δ, ε, hδ, hε, h₁, h₂, h₃, h₄, h₅, hrest⟩ := h.exists_strip hβ hba hfree
  have hsh : Φ.IsFreeShadow J β l m t a b s := ⟨h, hβ, hP, hba, hfree, hfree'⟩
  set O : Set F := Φ.band '' (Ioo (a - δ) (b + δ) ×ˢ Ioo (-ε) ε)
  have hO : IsOpen O := hb.isLocalDiffeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
  have hband : ∀ x ∈ Icc a b, Φ.band (x, 0) ∈ O := fun x hx =>
    mem_image_of_mem _ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, hε⟩⟩
  obtain ⟨ρ, hρ, hρO⟩ : ∃ ρ > 0, ∀ k, 1 ≤ k → k ≤ m → ∀ r : ℝ, |r| < ρ →
      Φ.arc (decide (Even (l + k))) (r, 0) ∈ O := by
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ k ∈ Icc 1 m, Φ.arc (decide (Even (l + k))) (r, 0) ∈ O := by
      refine (Set.finite_Icc 1 m).eventually_all.2 fun k hk => ?_
      refine ((Φ.isCircleBand_arc _).isAnnularBand.contMDiff.continuous.comp
        (Continuous.prodMk_left (0 : ℝ))).continuousAt.preimage_mem_nhds (hO.mem_nhds ?_)
      show Φ.arc (decide (Even (l + k))) (0, 0) ∈ O
      rw [Φ.arc_even_zero]
      have h6 : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk.1
      have h7 : ((k : ℕ) : ℝ) ≤ (m : ℕ) := by exact_mod_cast hk.2
      push_cast at h₃
      exact hband _ ⟨by push_cast; linarith [h.mem_a.2], by push_cast; linarith⟩
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ρ, hρ, fun k h1 h2 r hr => hρ' (by rwa [Real.dist_eq, sub_zero]) k ⟨h1, h2⟩⟩
  obtain ⟨γ₁, s₁, hγ₁, hsh₁, hc₁, hs₁, hfix₁⟩ := hsh.exists_slide (half_pos hρ)
  have harc : ∀ k, 1 ≤ k → k ≤ m → ∀ r ∈ Icc 0 (s₁ k),
      Φ.arc (decide (Even (l + k))) (r, 0) ∈ O := fun k h1 h2 r hr =>
    hρO k h1 h2 r (by rw [abs_of_nonneg hr.1]; linarith [hr.2, hs₁ k h1 h2])
  obtain ⟨γ₂, hγ₂, hsh₂, hc₂, hO₂, hfix₂⟩ := hsh₁.exists_push_pieces hO hband harc
  have huv : min (t 0) (t (m + 1)) < max (t 0) (t (m + 1)) := min_lt_max.2 fun e => by
    obtain ⟨-, z, hz⟩ := hb.injective_mod (a, 0) (b, 0) (h.eq_a.symm.trans (e ▸ h.eq_b))
    simp only at hz
    have h6 : (0 : ℝ) < z := by linarith [h.lt]
    have h7 : (z : ℝ) < 1 := by linarith
    have h6' : (0 : ℤ) < z := by exact_mod_cast h6
    have h7' : z < 1 := by exact_mod_cast h7
    omega
  have hvu : max (t 0) (t (m + 1)) < min (t 0) (t (m + 1)) + 1 := by
    have := h.abs_sub_lt_one hba
    rw [← max_sub_min_eq_abs] at this
    linarith
  have hcr₀ := hsh₂.toIsShadow.crossing_first
  have hcr₁ := hsh₂.toIsShadow.crossing_last
  obtain ⟨γ, hγ, hpos, hle⟩ := Φ.exists_fewer_of_strip hsh₂.isPosition hsh₂.vertex_of_mem huv hvu
    (by rcases min_choice (t 0) (t (m + 1)) with e | e <;> rw [e] <;>
      first | exact hcr₀ | exact hcr₁)
    (by rcases max_choice (t 0) (t (m + 1)) with e | e <;> rw [e] <;>
      first | exact hcr₀ | exact hcr₁)
    h.lt hδ hε h₅
    (by
      rcases le_total (t 0) (t (m + 1)) with e | e
      · rw [min_eq_left e, max_eq_right e]; exact .inl ⟨hsh₂.eq_a, hsh₂.eq_b⟩
      · rw [min_eq_right e, max_eq_left e]; exact .inr ⟨hsh₂.eq_b, hsh₂.eq_a⟩)
    (fun τ hτ => by
      obtain ⟨hτO, hside, hni⟩ : γ₂ τ ∈ O ∧ N.side (N.plane i) (γ₂ τ) = Φ.above ∧
          γ₂ τ ∉ N.core i := by
        rcases exists_eq_or_mem_uIoo (Ioo_subset_Icc_self hτ) with ⟨k, hk, rfl⟩ | ⟨k, hk, hin⟩
        · have hk0 : k ≠ 0 := fun e => left_notMem_uIoo (e ▸ hτ : t 0 ∈ uIoo (t 0) (t (m + 1)))
          have hkm : k ≠ m + 1 := fun e =>
            right_notMem_uIoo (e ▸ hτ : t (m + 1) ∈ uIoo (t 0) (t (m + 1)))
          have h8 := hsh₂.mem_s k (by omega) (by omega)
          rw [hsh₂.eq_s k (by omega) (by omega)]
          refine ⟨harc k (by omega) (by omega) _ ⟨h8.1.le, le_rfl⟩, Φ.side_arc _ _ h8, fun hm => ?_⟩
          rw [← hsh₂.eq_s k (by omega) (by omega)] at hm
          have := congrArg N.plane
            ((hsh₂.toIsShadow.crossing_middle (by omega) (by omega)).mem_core_iff.1 hm)
          rw [Φ.plane_nbr] at this
          exact Bool.not_ne_self _ this.symm
        · have hq := hsh₂.isRun.mapsTo k hk hin
          exact ⟨hO₂ k hk hin, side_eq_above hq,
            fun hm => N.notMem_graph_of_mem_quarter hq (mem_iUnion.2 ⟨i, hm⟩)⟩
      obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, e⟩ := hτO
      rw [← e] at hside hni
      exact ⟨x, Ioo_subset_Icc_self hx, y, ⟨Φ.pos_of_side
        (fun h0 => hni (h0 ▸ Φ.isCircleBand.apply_mem_core x)) hside, hy.2.le⟩, e.symm⟩)
    (fun x hx y hy ⟨τ, hτ, e⟩ => hrest x hx y hy ⟨τ, hτ, by
      have hout : ∀ z : ℤ, τ + z ∉ uIoo (t 0) (t (m + 1)) := fun z hz => by
        have h6 : (z : ℝ) < 0 := by linarith [hτ.1, hz.2]
        have h7 : (-1 : ℝ) < z := by linarith [hτ.2, hz.1]
        have h6' : z < 0 := by exact_mod_cast h6
        have h7' : -1 < z := by exact_mod_cast h7
        omega
      rwa [hfix₂ τ hout, hfix₁ τ hout] at e⟩)
    (fun x hx y => h.band_notMem_cores hP ⟨by linarith [hx.1], by linarith [hx.2]⟩ y)
    (fun x hx => by
      rcases hx with hx | hx <;> obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
      · exact (sin_neg_iff (k := l) ⟨by linarith, by linarith⟩).1
      · exact (sin_neg_iff (k := l + m) ⟨by linarith, by linarith⟩).1)
  exact ⟨γ, (hγ₁.trans hγ₂).trans hγ, hpos, by rw [← hc₁, ← hc₂]; exact hle⟩

end Frame

variable [IsManifold (𝓡 2) ∞ F]

/-- **A curve with a run can lose two crossings.** -/
theorem exists_fewer_of_isRun {J : Set (ZMod n)} {β : SimpleClosedCurve (𝓡 2) F}
    (hβ : N.IsPosition (N.cores J) β) (hP : ∀ τ, β τ ∈ N.cores J → ∃ k, β τ = N.vertex k)
    (hex : ∃ (i : ZMod n) (Φ : N.Frame i) (l m : ℕ) (t : ℕ → ℝ), Φ.IsRun β l m t) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, Reaches (N.cores J) β γ ∧ N.IsPosition (N.cores J) γ ∧
      N.crossingCount (N.cores J) γ + 2 ≤ N.crossingCount (N.cores J) β := by
  obtain ⟨_, _, _, _, _, _, _, _, h, hba, hfree, hfree'⟩ := exists_free_run hβ hP hex
  exact Frame.exists_fewer_of_free hβ hP h hba hfree hfree'

end Canon.Necklace

end
