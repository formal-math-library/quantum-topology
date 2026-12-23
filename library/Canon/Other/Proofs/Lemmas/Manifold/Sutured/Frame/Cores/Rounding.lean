import Canon.Other.Proofs.Lemmas.Manifold.FlowSpeed
import Canon.Other.Proofs.Lemmas.Manifold.KeepingFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The corner of two sides rounded

Let two regular functions on a compact manifold be independent at their common zeros. A flow
raises both at unit speed near their zeros, and it can keep a third function near a compact part of
the zeros of the second on which that is independent of them. A smoothed minimum of the two,
shifted a little, then rises at unit speed near its zeros as well, so it is the function of a
compact side, and the flow carries the edge of the meet of the two sides to the edge of the new
one.

Route: the minimum of two numbers smoothed by a profile of their difference commutes with adding
the same number to both, and is the minimum where they differ by more than the width.

## Main definitions

* `Canon.roundedMeet`, `Canon.IsRaisingFlow`

## Main results

* `Canon.exists_isRaisingFlow`
* `Canon.IsRaisingFlow.roundedMeet_apply`
* `Canon.IsRaisingFlow.exists_edge_homeomorph`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The minimum of two numbers, smoothed where they differ by less than `δ`. -/
private def softMin (δ a b : ℝ) : ℝ := a - (a - b) * Real.smoothTransition ((a - b) / δ)

variable {δ a b t L : ℝ}

private theorem softMin_add (δ a b t : ℝ) : softMin δ (a + t) (b + t) = softMin δ a b + t := by
  simp only [softMin, add_sub_add_right_eq_sub]
  ring

private theorem softMin_of_le (hδ : 0 < δ) (h : a ≤ b) : softMin δ a b = a := by
  rw [softMin, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hδ.le), mul_zero, sub_zero]

private theorem softMin_of_add_le (hδ : 0 < δ) (h : b + δ ≤ a) : softMin δ a b = b := by
  rw [softMin, Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith)), mul_one]
  ring

private theorem min_le_softMin (hδ : 0 < δ) (a b : ℝ) : min a b ≤ softMin δ a b := by
  rcases le_total a b with h | h
  · simp [softMin_of_le hδ h, h]
  · rw [min_eq_right h, softMin]
    nlinarith [Real.smoothTransition.le_one ((a - b) / δ)]

private theorem softMin_le_left (hδ : 0 < δ) (a b : ℝ) : softMin δ a b ≤ a := by
  rcases le_total a b with h | h
  · rw [softMin_of_le hδ h]
  · rw [softMin]
    nlinarith [Real.smoothTransition.nonneg ((a - b) / δ)]

private theorem softMin_le_right (hδ : 0 < δ) (a b : ℝ) : softMin δ a b ≤ b + δ := by
  rcases le_total (b + δ) a with h | h
  · rw [softMin_of_add_le hδ h]
    linarith
  · exact (softMin_le_left hδ a b).trans h

/-- Below the level the smoothed minimum does not see what is cut off above it. -/
private theorem softMin_min (hδ : 0 < δ)
    (h : softMin δ a b < L - δ ∨ softMin δ (min a L) (min b L) < L - δ) :
    softMin δ (min a L) (min b L) = softMin δ a b := by
  have h1 : min a b < L - δ ∨ min (min a L) (min b L) < L - δ :=
    h.imp (min_le_softMin hδ a b).trans_lt (min_le_softMin hδ _ _).trans_lt
  have h2 : min a b < L - δ := h1.elim id fun h' => by
    simp only [min_lt_iff] at h' ⊢
    rcases h' with (h' | h') | (h' | h')
    exacts [.inl h', absurd h' (by linarith), .inr h', absurd h' (by linarith)]
  rcases lt_or_ge a L with ha | ha <;> rcases lt_or_ge b L with hb | hb
  · rw [min_eq_left ha.le, min_eq_left hb.le]
  · have : a < L - δ := (min_lt_iff.1 h2).resolve_right (by linarith)
    rw [min_eq_left ha.le, min_eq_right hb, softMin_of_le hδ ha.le,
      softMin_of_le hδ (ha.le.trans hb)]
  · have : b < L - δ := (min_lt_iff.1 h2).resolve_left (by linarith)
    rw [min_eq_right ha, min_eq_left hb.le, softMin_of_add_le hδ (by linarith),
      softMin_of_add_le hδ (by linarith)]
  · exact absurd h2 (not_lt.2 ((sub_le_self L hδ.le).trans (le_min ha hb)))

/-- What vanishes only inside an open set is small only inside it. -/
private theorem exists_pos_forall_mem {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {q : X → ℝ} (hq : Continuous q) (hq0 : ∀ x, 0 ≤ q x) {J : Set X} (hJ : IsOpen J)
    (h : ∀ x, q x = 0 → x ∈ J) : ∃ τ > 0, ∀ x, q x ≤ τ → x ∈ J := by
  obtain ⟨m, hm, hle⟩ := hJ.isClosed_compl.isCompact.exists_forall_le' (a := (0 : ℝ))
    hq.continuousOn fun x hx => (hq0 x).lt_of_ne' fun h0 => hx (h x h0)
  exact ⟨m / 2, half_pos hm, fun x hx => by_contra fun hxJ => by linarith [hle x hxJ]⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {f g d : N → ℝ} {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)} {τ : ℝ} {x : N}

/-- The meet of the sides `δ ≤ f` and `-δ ≤ g` with its corner rounded. -/
def roundedMeet (δ : ℝ) (f g : N → ℝ) (x : N) : ℝ := softMin δ (f x - δ) (g x + δ)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem roundedMeet_le_left (hδ : 0 < δ) (f g : N → ℝ) (x : N) :
    roundedMeet δ f g x ≤ f x - δ :=
  softMin_le_left hδ _ _

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem roundedMeet_le_right (hδ : 0 < δ) (f g : N → ℝ) (x : N) :
    roundedMeet δ f g x ≤ g x + 2 * δ :=
  (softMin_le_right hδ _ _).trans_eq (by ring)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem min_le_roundedMeet (hδ : 0 < δ) (f g : N → ℝ) (x : N) :
    min (f x - δ) (g x + δ) ≤ roundedMeet δ f g x :=
  min_le_softMin hδ _ _

theorem contMDiff_roundedMeet (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (δ : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (roundedMeet δ f g) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => softMin δ (p.1 - δ) (p.2 + δ) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 - δ := contDiff_fst.sub contDiff_const
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 - δ - (p.2 + δ) :=
      h1.sub (contDiff_snd.add contDiff_const)
    exact h1.sub (h2.mul (Real.smoothTransition.contDiff.comp (h2.div_const δ)))
  exact h.contMDiff.comp (hf.prodMk_space hg)

variable [IsManifold (𝓡 3) ∞ N]

/-- A flow that raises two functions at unit speed where they are small. -/
structure IsRaisingFlow (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (f g : N → ℝ) (τ : ℝ) :
    Prop where
  isFlow : IsFlowOf Φ X
  pos : 0 < τ
  contMDiff_left : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f
  contMDiff_right : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g
  rises_left : ∀ y, |f y| < τ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (X y) = (1 : ℝ)
  rises_right : ∀ y, |g y| < τ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y (X y) = (1 : ℝ)

/-- A flow raises both functions near their zeros and keeps a third near a compact part of the
zeros of the second. -/
theorem exists_isRaisingFlow [T2Space N] [CompactSpace N] (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ d)
    (hrf : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hrg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    (hfg : ∀ x, f x = 0 → g x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x))
    {C : Set N} (hC : IsCompact C)
    (hgd : ∀ x ∈ C, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y, d y)) x))
    (hfgd : ∀ x ∈ C, f x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((f y, g y), d y)) x)) :
    ∃ (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) (V : Set N),
      IsRaisingFlow Φ X f g τ ∧ IsOpen V ∧ C ⊆ V ∧
        ∀ y ∈ V, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) d y (X y) = (0 : ℝ) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hfc := hf.continuous.abs
  have hgc := hg.continuous.abs
  obtain ⟨τ₁, hτ₁, hJ₁⟩ := exists_pos_forall_mem (hfc.max hgc)
    (fun x => le_max_of_le_left (abs_nonneg _))
    (J := {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x)})
    (isOpen_iff_mem_nhds.2 fun x hx => Sutured.eventually_surjective_mfderiv_prod hf hg hx)
    fun x hx => hfg x (abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans_eq hx) (abs_nonneg _)))
      (abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans_eq hx) (abs_nonneg _)))
  obtain ⟨τ₂, hτ₂, hJ₂⟩ := exists_pos_forall_mem hfc (fun x => abs_nonneg _)
    (J := {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0})
    (isOpen_iff_mem_nhds.2 fun x hx => eventually_mfderiv_ne_zero hf hx)
    fun x hx => hrf x (abs_eq_zero.1 hx)
  obtain ⟨τ₃, hτ₃, hJ₃⟩ := exists_pos_forall_mem hgc (fun x => abs_nonneg _)
    (J := {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0})
    (isOpen_iff_mem_nhds.2 fun x hx => eventually_mfderiv_ne_zero hg hx)
    fun x hx => hrg x (abs_eq_zero.1 hx)
  -- a compact neighbourhood of the part on which the third function is kept
  set G : N → (ℝ × ℝ) × ℝ := fun y => ((f y, g y), d y)
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ G := (hf.prodMk_space hg).prodMk_space hd
  set J₄ := {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y, d y)) x)} ∩
    ({x | f x ≠ 0} ∪ {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) G x)})
  have hJ₄ : IsOpen J₄ :=
    (isOpen_iff_mem_nhds.2 fun x hx => Sutured.eventually_surjective_mfderiv_prod hg hd hx).inter
      ((isOpen_ne_fun hf.continuous continuous_const).union
        (isOpen_iff_mem_nhds.2 fun x hx => eventually_surjective_mfderiv hG hx))
  obtain ⟨L, hL, hCL, hLJ⟩ := exists_compact_between hC hJ₄ fun x hx =>
    ⟨hgd x hx, (em (f x = 0)).elim (fun h => .inr (hfgd x hx h)) .inl⟩
  obtain ⟨τ₄, hτ₄, hJ₄'⟩ : ∃ τ₄ > 0, ∀ y ∈ L, |f y| ≤ τ₄ →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) G y) :=
    (((exists_pos_surjective_mfderiv hG hL hfc fun y hy h => (hLJ hy).2.elim
      (fun h' => absurd (abs_nonpos_iff.1 h) h') id).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists.imp fun τ₄ h => ⟨h.2, h.1⟩
  set τ := min (min τ₁ τ₄) (min τ₂ τ₃)
  have h₁ : τ ≤ τ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : τ ≤ τ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : τ ≤ τ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have h₄ : τ ≤ τ₄ := (min_le_left _ _).trans (min_le_right _ _)
  have hdiff : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q y := fun hq y => (hq y).mdifferentiableAt (by simp)
  set Q : (y : N) → Set (TangentSpace (𝓡 3) y) := fun y =>
    {v | (|f y| ≤ τ → mvfderiv (𝓡 3) f y v = 1) ∧ (|g y| ≤ τ → mvfderiv (𝓡 3) g y v = 1) ∧
      (y ∈ L → mvfderiv (𝓡 3) d y v = 0)}
  have hQ : ∀ y, Convex ℝ (Q y) := fun y v hv w hw s t _ _ hst => by
    simp only [Q, mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hv hw ⊢
    exact ⟨fun h => by rw [hv.1 h, hw.1 h, mul_one, mul_one, hst],
      fun h => by rw [hv.2.1 h, hw.2.1 h, mul_one, mul_one, hst],
      fun h => by rw [hv.2.2 h, hw.2.2 h, mul_zero, mul_zero, add_zero]⟩
  obtain ⟨Φ, X, V, hΦ, -, hCV, hX⟩ := exists_flow_mem_of_local
    ((((isClosed_le hfc continuous_const).union (isClosed_le hgc continuous_const)).isCompact :
      IsCompact ({x | |f x| ≤ τ} ∪ {x | |g x| ≤ τ})).union hL) Q hQ fun x hx => by
    by_cases hxL : x ∈ L
    · by_cases hxf : |f x| ≤ τ
      · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
          hG.contMDiffOn (mem_univ x) (hJ₄' x hxL (hxf.trans h₄))
          ((((1 : ℝ), (1 : ℝ)), (0 : ℝ)))
        refine ⟨U, Y, hU, hxU, hY, fun y hy => ?_⟩
        have e := (Sutured.mfderiv_pair_apply ((hdiff hf y).prodMk_space (hdiff hg y)) (hdiff hd y)
          (Y y)).symm.trans (hYv y hy)
        have e' := (Sutured.mfderiv_pair_apply (hdiff hf y) (hdiff hg y) (Y y)).symm.trans
          (congrArg Prod.fst e)
        exact ⟨fun _ => congrArg Prod.fst e', fun _ => congrArg Prod.snd e',
          fun _ => congrArg Prod.snd e⟩
      · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
          (hg.prodMk_space hd).contMDiffOn (mem_univ x) (hLJ hxL).1 ((1 : ℝ), (0 : ℝ))
        refine ⟨U ∩ {y | τ < |f y|}, Y, hU.inter (isOpen_lt continuous_const hfc),
          ⟨hxU, not_le.1 hxf⟩, hY.mono inter_subset_left, fun y hy => ?_⟩
        have e := (Sutured.mfderiv_pair_apply (hdiff hg y) (hdiff hd y) (Y y)).symm.trans
          (hYv y hy.1)
        exact ⟨fun h => absurd h (not_le.2 hy.2), fun _ => congrArg Prod.fst e,
          fun _ => congrArg Prod.snd e⟩
    obtain ⟨U, Y, hU, hxU, hY, hYv⟩ : ∃ (U : Set N) (Y : (y : N) → TangentSpace (𝓡 3) y),
        IsOpen U ∧ x ∈ U ∧
        ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) U ∧
        ∀ y ∈ U, (|f y| ≤ τ → mvfderiv (𝓡 3) f y (Y y) = 1) ∧
          (|g y| ≤ τ → mvfderiv (𝓡 3) g y (Y y) = 1) := by
      by_cases hxf : |f x| ≤ τ <;> by_cases hxg : |g x| ≤ τ
      · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
          (hf.prodMk_space hg).contMDiffOn (mem_univ x)
          (hJ₁ x (max_le (hxf.trans h₁) (hxg.trans h₁))) ((1 : ℝ), (1 : ℝ))
        refine ⟨U, Y, hU, hxU, hY, fun y hy => ?_⟩
        have e := (Sutured.mfderiv_pair_apply (hdiff hf y) (hdiff hg y) (Y y)).symm.trans
          (hYv y hy)
        exact ⟨fun _ => congrArg Prod.fst e, fun _ => congrArg Prod.snd e⟩
      · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ :=
          exists_local_field_mfderiv_eq_one isOpen_univ hf.contMDiffOn (mem_univ x)
            (hJ₂ x (hxf.trans h₂))
        exact ⟨U ∩ {y | τ < |g y|}, Y, hU.inter (isOpen_lt continuous_const hgc),
          ⟨hxU, not_le.1 hxg⟩, hY.mono inter_subset_left,
          fun y hy => ⟨fun _ => hYv y hy.1, fun h => absurd h (not_le.2 hy.2)⟩⟩
      · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ :=
          exists_local_field_mfderiv_eq_one isOpen_univ hg.contMDiffOn (mem_univ x)
            (hJ₃ x (hxg.trans h₃))
        exact ⟨U ∩ {y | τ < |f y|}, Y, hU.inter (isOpen_lt continuous_const hfc),
          ⟨hxU, not_le.1 hxf⟩, hY.mono inter_subset_left,
          fun y hy => ⟨fun h => absurd h (not_le.2 hy.2), fun _ => hYv y hy.1⟩⟩
      · exact absurd hx (not_or.2 ⟨not_or.2 ⟨hxf, hxg⟩, hxL⟩)
    exact ⟨U ∩ Lᶜ, Y, hU.inter hL.isClosed.isOpen_compl, ⟨hxU, hxL⟩, hY.mono inter_subset_left,
      fun y hy => ⟨(hYv y hy.1).1, (hYv y hy.1).2, fun h => absurd h hy.2⟩⟩
  refine ⟨Φ, X, τ, interior L, ⟨hΦ, lt_min (lt_min hτ₁ hτ₄) (lt_min hτ₂ hτ₃), hf, hg,
    fun y hy => (hX y (hCV (.inl (.inl hy.le)))).1 hy.le,
    fun y hy => (hX y (hCV (.inl (.inr hy.le)))).2.1 hy.le⟩, isOpen_interior, hCL,
    fun y hy => (hX y (hCV (.inr (interior_subset hy)))).2.2 (interior_subset hy)⟩

/-- Along a flow that raises a function at unit speed near its zeros it grows linearly, as far as
it is small. -/
private theorem min_flow (hΦ : IsFlowOf Φ X) {u : N → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) 
    (hd : ∀ y, |u y| < τ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y (X y) = (1 : ℝ)) {x : N} {t : ℝ}
    (hx : -τ / 8 ≤ u x) (ht : |t| < τ / 8) :
    min (u (Φ t x)) (τ / 4) = min (u x + t) (τ / 4) := by
  have hτ : 0 < τ := by linarith [abs_nonneg t]
  have hlin : ∀ z s, |u z| < τ / 2 → |s| ≤ τ / 4 → u (Φ s z) = u z + s := fun z s hz hs => by
    have h := map_curve_eq_add_smul (v := (1 : ℝ)) (hΦ.isIntegralCurve z) hu.continuous
      (isOpen_lt hu.continuous.abs continuous_const : IsOpen {y | |u y| < τ})
      (fun y hy => ⟨(hu y).mdifferentiableAt (by simp), hd y hy⟩)
      (a := -(τ / 4)) (b := τ / 4) (t₀ := 0) ⟨by linarith, by linarith⟩
      (fun r hr e => by
        show |u (Φ r z)| < τ
        rw [e, hΦ.map_zero, sub_zero, smul_eq_mul, mul_one, abs_lt]
        constructor <;> linarith [hr.1, hr.2, (abs_lt.1 hz).1, (abs_lt.1 hz).2])
      s (abs_le.1 hs)
    simpa [hΦ.map_zero] using h
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  rcases lt_or_ge (u x) (τ / 2) with hsmall | hlarge
  · rw [hlin x t (abs_lt.2 ⟨by linarith, hsmall⟩) (by linarith)]
  rw [min_eq_right (by linarith : τ / 4 ≤ u x + t), min_eq_right]
  by_contra! hlt
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ uIcc 0 t, u (Φ r x) = τ / 4 := by
    refine intermediate_value_uIcc (f := fun r => u (Φ r x)) (hu.continuous.comp
      (hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
        (mem_uIcc.2 (.inr ⟨hlt.le, ?_⟩))
    rw [hΦ.map_zero]
    linarith
  have hr0 : |r| ≤ |t| := by
    rcases mem_uIcc.1 hr with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [abs_of_nonneg a1]; exact a2.trans (le_abs_self t)
    · rw [abs_of_nonpos a2]; exact (neg_le_neg a1).trans (neg_le_abs t)
  have h := hlin (Φ r x) (-r) (by rw [hr', abs_of_pos (by linarith)]; linarith)
    (by rw [abs_neg]; linarith)
  rw [← hΦ.map_add, neg_add_cancel, hΦ.map_zero, hr'] at h
  linarith [(abs_le.1 hr0).1, (abs_le.1 hr0).2, abs_lt.1 ht]

namespace IsRaisingFlow

variable (h : IsRaisingFlow Φ X f g τ)
include h

/-- The first function grows linearly as far as it is small. -/
theorem min_left (hx : -τ / 8 ≤ f x) (ht : |t| < τ / 8) :
    min (f (Φ t x)) (τ / 4) = min (f x + t) (τ / 4) :=
  min_flow h.isFlow h.contMDiff_left h.rises_left hx ht

/-- The second function grows linearly as far as it is small. -/
theorem min_right (hx : -τ / 8 ≤ g x) (ht : |t| < τ / 8) :
    min (g (Φ t x)) (τ / 4) = min (g x + t) (τ / 4) :=
  min_flow h.isFlow h.contMDiff_right h.rises_right hx ht

/-- A bound on the first function carried along. -/
theorem le_left {a : ℝ} (hx : -τ / 8 ≤ f x) (ht : |t| < τ / 8) (ha : a ≤ f x + t)
    (haτ : a ≤ τ / 4) : a ≤ f (Φ t x) :=
  ((h.min_left hx ht).symm ▸ le_min ha haτ : a ≤ min (f (Φ t x)) (τ / 4)).trans (min_le_left _ _)

/-- A bound on the second function carried along. -/
theorem le_right {a : ℝ} (hx : -τ / 8 ≤ g x) (ht : |t| < τ / 8) (ha : a ≤ g x + t)
    (haτ : a ≤ τ / 4) : a ≤ g (Φ t x) :=
  ((h.min_right hx ht).symm ▸ le_min ha haτ : a ≤ min (g (Φ t x)) (τ / 4)).trans (min_le_left _ _)

/-- Where the second function stays small it grows linearly. -/
theorem apply_right (hx : -τ / 8 ≤ g x) (ht : |t| < τ / 8) (hlt : g x + t < τ / 4) :
    g (Φ t x) = g x + t := by
  have e := h.min_right hx ht
  rw [min_eq_left hlt.le] at e
  rcases le_total (g (Φ t x)) (τ / 4) with h' | h'
  · rwa [min_eq_left h'] at e
  · rw [min_eq_right h'] at e
    linarith

omit h in
private theorem min_min_eq (a b c : ℝ) : min (min a b) c = min (min a c) (min b c) := by
  rw [min_min_min_comm, min_self]

/-- Where the smaller of the two functions stays small it grows linearly. -/
theorem min_apply (hxf : -τ / 8 ≤ f x) (hxg : -τ / 8 ≤ g x) (ht : |t| < τ / 8)
    (hlt : min (f x) (g x) + t < τ / 4) :
    min (f (Φ t x)) (g (Φ t x)) = min (f x) (g x) + t := by
  have e : min (min (f (Φ t x)) (g (Φ t x))) (τ / 4) = min (min (f x) (g x) + t) (τ / 4) := by
    rw [show min (f x) (g x) + t = min (f x + t) (g x + t) from (min_add_add_right _ _ _).symm,
      min_min_eq, min_min_eq (f x + t), h.min_left hxf ht, h.min_right hxg ht]
  rw [min_eq_left hlt.le] at e
  rcases le_total (min (f (Φ t x)) (g (Φ t x))) (τ / 4) with h' | h'
  · rwa [min_eq_left h'] at e
  · rw [min_eq_right h'] at e
    linarith

variable (hδ : 0 < δ)
include hδ

/-- The rounded corner grows linearly as far as it is small. -/
theorem roundedMeet_apply (hxf : -τ / 8 ≤ f x) (hxg : -τ / 8 ≤ g x) (ht : |t| < τ / 8)
    (hlt : roundedMeet δ f g x + t < τ / 4 - 2 * δ) :
    roundedMeet δ f g (Φ t x) = roundedMeet δ f g x + t := by
  set L := τ / 4 - δ
  have cut : ∀ {u v c : ℝ}, L ≤ c → min u c = min v c → min u L = min v L :=
    fun {u v c} hc e => by rw [← min_eq_right hc, ← min_assoc, e, min_assoc]
  have ea : min (f (Φ t x) - δ) L = min (f x - δ + t) L := by
    have e := congrArg (· - δ) (h.min_left hxf ht)
    simp only [← min_sub_sub_right] at e
    rw [show f x - δ + t = f x + t - δ by ring]
    exact e
  have eb : min (g (Φ t x) + δ) L = min (g x + δ + t) L := by
    have e := congrArg (· + δ) (h.min_right hxg ht)
    simp only [← min_add_add_right] at e
    rw [show g x + δ + t = g x + t + δ by ring]
    exact cut (by simp only [L]; linarith) e
  have he : softMin δ (f x - δ + t) (g x + δ + t) = roundedMeet δ f g x + t :=
    softMin_add δ _ _ t
  have hlt' : softMin δ (f x - δ + t) (g x + δ + t) < L - δ := by
    rw [he]
    simp only [L]
    linarith
  have h1 := softMin_min hδ (a := f x - δ + t) (b := g x + δ + t) (L := L) (.inl hlt')
  rw [← ea, ← eb, he] at h1
  exact (softMin_min hδ (.inr (h1 ▸ he ▸ hlt'))).symm.trans h1

variable (hδτ : δ ≤ τ / 64)
include hδτ

/-- The field raises the rounded corner at unit speed on its zeros. -/
theorem mfderiv_roundedMeet (hx : roundedMeet δ f g x = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (roundedMeet δ f g) x (X x) = (1 : ℝ) := by
  have h1 := roundedMeet_le_left hδ f g x
  have h2 := roundedMeet_le_right hδ f g x
  have hline : (fun t => roundedMeet δ f g (Φ t x)) =ᶠ[𝓝 0] fun t => t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    rw [h.roundedMeet_apply hδ (by linarith) (by linarith) (by linarith)
      (by linarith [le_abs_self t]), hx, zero_add]
  have hd := hasDerivAt_map_curve (h.isFlow.isIntegralCurve x) (G := roundedMeet δ f g) (t := 0)
    (((contMDiff_roundedMeet h.contMDiff_left h.contMDiff_right δ) _).mdifferentiableAt
      (by simp)) rfl
  have e := hd.unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hline)
  rwa [h.isFlow.map_zero] at e

/-- The zeros of the rounded corner are regular. -/
theorem roundedMeet_regular (hx : roundedMeet δ f g x = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (roundedMeet δ f g) x ≠ 0 := fun h0 =>
  (zero_ne_one : (0 : ℝ) ≠ 1)
    ((DFunLike.congr_fun h0 (X x)).symm.trans (h.mfderiv_roundedMeet hδ hδτ hx))

/-- The edge of the meet of the two sides is homeomorphic to that of the rounded corner, by moves
within `0 ≤ f`. -/
theorem exists_edge_homeomorph :
    ∃ (e : {x | min (f x) (g x) = 0} ≃ₜ {x | roundedMeet δ f g x = 0}) (H : ℝ × N → N),
      Continuous H ∧ ∀ y : {x | roundedMeet δ f g x = 0}, H (0, y) = y ∧
        H (1, y) = e.symm y ∧ ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f (H (s, y)) := by
  set k := roundedMeet δ f g
  set m : N → ℝ := fun x => min (f x) (g x)
  have hk : Continuous k :=
    (contMDiff_roundedMeet h.contMDiff_left h.contMDiff_right δ).continuous
  have hmc : Continuous m := h.contMDiff_left.continuous.min h.contMDiff_right.continuous
  have hcont : ∀ u : N → ℝ, Continuous u → Continuous fun x => Φ (u x) x := fun u hu =>
    h.isFlow.contMDiff.continuous.comp (hu.prodMk continuous_id)
  have hback : ∀ s z, Φ (-s) (Φ s z) = z := fun s z => by
    rw [← h.isFlow.map_add, neg_add_cancel, h.isFlow.map_zero]
  have hA : ∀ {x}, m x = 0 → 0 ≤ f x ∧ 0 ≤ g x ∧ -δ ≤ k x ∧ k x ≤ 2 * δ := fun {x} hx => by
    have h1 : 0 ≤ f x := hx.ge.trans (min_le_left _ _)
    have h2 : 0 ≤ g x := hx.ge.trans (min_le_right _ _)
    refine ⟨h1, h2,
      (le_min (by linarith) (by linarith)).trans (min_le_roundedMeet hδ f g x), ?_⟩
    rcases le_total (f x) (g x) with h' | h'
    · linarith [roundedMeet_le_left hδ f g x, (min_eq_left h').symm.trans hx]
    · linarith [roundedMeet_le_right hδ f g x, (min_eq_right h').symm.trans hx]
  have hB : ∀ {y}, k y = 0 → δ ≤ f y ∧ -(2 * δ) ≤ g y ∧ -(2 * δ) ≤ m y ∧ m y ≤ δ :=
    fun {y} hy => by
    have h1 := roundedMeet_le_left hδ f g y
    have h2 := roundedMeet_le_right hδ f g y
    refine ⟨by linarith, by linarith, le_min (by linarith) (by linarith), ?_⟩
    rcases min_le_iff.1 ((min_le_roundedMeet hδ f g y).trans_eq hy) with h' | h'
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hK : ∀ {x t}, -τ / 8 ≤ f x → -τ / 8 ≤ g x → |t| < τ / 8 → k x + t < τ / 4 - 2 * δ →
      k (Φ t x) = k x + t := fun hxf hxg ht hlt => h.roundedMeet_apply hδ hxf hxg ht hlt
  have hto : ∀ x, m x = 0 → k (Φ (-k x) x) = 0 ∧ m (Φ (-k x) x) = -k x := fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := hA hx
    have ht : |-k x| < τ / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
    exact ⟨by rw [hK (by linarith) (by linarith) ht (by linarith), add_neg_cancel],
      (h.min_apply (by linarith) (by linarith) ht
        (show m x + -k x < τ / 4 by linarith)).trans (by rw [show min (f x) (g x) = 0 from hx,
          zero_add])⟩
  have hfrom : ∀ y, k y = 0 → m (Φ (-m y) y) = 0 ∧ k (Φ (-m y) y) = -m y := fun y hy => by
    obtain ⟨h1, h2, h3, h4⟩ := hB hy
    have ht : |-m y| < τ / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
    exact ⟨(h.min_apply (by linarith) (by linarith) ht
        (show m y + -m y < τ / 4 by linarith)).trans (add_neg_cancel (m y)),
      by rw [hK (by linarith) (by linarith) ht (by linarith), hy, zero_add]⟩
  let e : {x | m x = 0} ≃ₜ {x | k x = 0} :=
    { toFun := fun x => ⟨Φ (-k x) x, (hto x x.2).1⟩
      invFun := fun y => ⟨Φ (-m y) y, (hfrom y y.2).1⟩
      left_inv := fun x => Subtype.ext (by simp only [(hto x x.2).2, hback])
      right_inv := fun y => Subtype.ext (by simp only [(hfrom y y.2).2, hback])
      continuous_toFun := ((hcont _ hk.neg).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((hcont _ hmc.neg).comp continuous_subtype_val).subtype_mk _ }
  refine ⟨e, fun p => Φ (p.1 * -m p.2) p.2, h.isFlow.contMDiff.continuous.comp
    ((continuous_fst.mul (hmc.comp continuous_snd).neg).prodMk continuous_snd), fun y => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hB y.2
  refine ⟨by simp [h.isFlow.map_zero], congrArg (Φ · (y : N)) (one_mul _), fun s hs => ?_⟩
  have hs' : |s * -m y| ≤ 2 * δ := by
    rw [abs_mul, abs_of_nonneg hs.1, abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (abs_le.2 ⟨h3, by linarith⟩)
  refine h.le_left (by linarith) (by linarith) ?_ (by linarith [h.pos])
  rcases le_total 0 (m y) with hm | hm
  · nlinarith [hs.1, hs.2, min_le_left (f y) (g y)]
  · nlinarith [hs.1]

end IsRaisingFlow

end Canon

end
