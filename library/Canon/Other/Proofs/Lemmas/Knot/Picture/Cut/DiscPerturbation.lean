import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CalmOutside

/-!
# General position of a motion inside a disc

A motion that rests outside a disc crosses the rim of a larger disc always at the same ends. Small
perturbations keep one crossing in a window round each end, the order of the ends round the rim,
and the side of everything else, so the motion has one in general position with these properties.

## Main definitions

* `Canon.CurveFamily.HasRimWindows`.

## Main results

* `Canon.CurveFamily.exists_hasRimWindows`.
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon.CurveFamily

variable (G : CurveFamily) {c : ℝ × ℝ} {r : ℝ}

theorem continuous_sqDist (c : ℝ × ℝ) (i : Fin G.numComponents) : Continuous (G.sqDist c i) := by
  have := (G.contDiff_plane i).continuous
  unfold sqDist
  fun_prop

theorem hasDerivAt_sqDist (c : ℝ × ℝ) (i : Fin G.numComponents) (τ s : ℝ) :
    HasDerivAt (fun u => G.sqDist c i (τ, u)) (2 * G.radialSpeed c i (τ, s)) s := by
  have h := G.hasDerivAt_plane i τ s
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  refine (((h₁.sub_const c.1).pow 2).add ((h₂.sub_const c.2).pow 2)).congr_deriv ?_
  simp [radialSpeed]
  ring

theorem sqDist_add_int (c : ℝ × ℝ) (i : Fin G.numComponents) (τ s : ℝ) (k : ℤ) :
    G.sqDist c i (τ, s + k) = G.sqDist c i (τ, s) := by
  simp [sqDist, G.plane_add_int]

theorem radialSpeed_add_int (c : ℝ × ℝ) (i : Fin G.numComponents) (τ s : ℝ) (k : ℤ) :
    G.radialSpeed c i (τ, s + k) = G.radialSpeed c i (τ, s) := by
  simp [radialSpeed, G.plane_add_int, G.partialParam_add_int]

/-- The sign of a flag. -/
abbrev flagSign (b : Bool) : ℝ := if b then 1 else -1

/-- Where the radial speed has one sign the distance from the place is strictly monotone. -/
theorem injOn_sqDist {a b τ : ℝ} {i : Fin G.numComponents} {flag : Bool}
    (h : ∀ s ∈ Icc a b, 0 < flagSign flag * G.radialSpeed c i (τ, s)) :
    StrictMonoOn (fun s => flagSign flag * G.sqDist c i (τ, s)) (Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
    (fun s _ =>
      ((G.hasDerivAt_sqDist c i τ s).const_mul (flagSign flag)).continuousAt.continuousWithinAt)
    (fun s _ => ((G.hasDerivAt_sqDist c i τ s).const_mul (flagSign flag)).hasDerivWithinAt)
    fun s hs => by nlinarith [h s (interior_subset hs)]

/-- Windows round the ends `(comp j, t j)` over a circle: at all times the moving link runs through
each in the direction of the flag and meets nothing there, and outside them it stays on the side
of the circle where it started; no event lies off the open disc. -/
structure HasRimWindows (c : ℝ × ℝ) (r : ℝ) {k : ℕ} (comp : Fin k → Fin G.numComponents)
    (t : Fin k → ℝ) (η : ℝ) (flag : Fin k → Bool) : Prop where
  pos : 0 < η
  on_rim : ∀ j, G.sqDist c (comp j) (0, t j) = r ^ 2
  disjoint : ∀ j j', ∀ s ∈ Icc (t j - η) (t j + η), ∀ u ∈ Icc (t j' - η) (t j' + η),
    SameParam (comp j, s) (comp j', u) → j = j' ∧ s = u
  speed : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j, ∀ s ∈ Icc (t j - η) (t j + η),
    0 < flagSign (flag j) * G.radialSpeed c (comp j) (τ, s)
  side : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s,
    (∀ j, ∀ u ∈ Ioo (t j - η) (t j + η), ¬SameParam (comp j, u) (i, s)) →
      G.sqDist c i (τ, s) ≠ r ^ 2 ∧
        (G.sqDist c i (τ, s) < r ^ 2 ↔ G.sqDist c i (0, s) < r ^ 2)
  alone : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j, ∀ s ∈ Icc (t j - η) (t j + η),
    ∀ q : Fin G.numComponents × ℝ,
      G.plane (comp j) (τ, s) = G.plane q.1 (τ, q.2) → SameParam (comp j, s) q
  calm : G.IsCalmOutside c r

namespace HasRimWindows

variable {G} {k : ℕ} {comp : Fin k → Fin G.numComponents} {t : Fin k → ℝ} {η τ : ℝ}
  {flag : Fin k → Bool} (h : G.HasRimWindows c r comp t η flag) (hτ : τ ∈ Icc (0 : ℝ) 1)
include h hτ

/-- Every point over the circle is in a window. -/
theorem exists_window {i : Fin G.numComponents} {s : ℝ} (hs : G.sqDist c i (τ, s) = r ^ 2) :
    ∃ j, ∃ u ∈ Ioo (t j - η) (t j + η), SameParam (comp j, u) (i, s) := by
  by_contra! hno
  exact (h.side τ hτ i s hno).1 hs

theorem strictMonoOn (j : Fin k) :
    StrictMonoOn (fun s => flagSign (flag j) * G.sqDist c (comp j) (τ, s))
      (Icc (t j - η) (t j + η)) :=
  G.injOn_sqDist (h.speed τ hτ j)

/-- In each window the circle is crossed once. -/
theorem existsUnique_crossing (j : Fin k) :
    ∃! s, s ∈ Ioo (t j - η) (t j + η) ∧ G.sqDist c (comp j) (τ, s) = r ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hη := h.pos
  have hl : t j - η ∈ Icc (t j - η) (t j + η) := ⟨le_rfl, by linarith⟩
  have hm : t j ∈ Icc (t j - η) (t j + η) := ⟨by linarith, by linarith⟩
  have hu : t j + η ∈ Icc (t j - η) (t j + η) := ⟨by linarith, le_rfl⟩
  -- an endpoint of a window lies in no window
  have hend : ∀ s ∈ ({t j - η, t j + η} : Set ℝ), ∀ j', ∀ u ∈ Ioo (t j' - η) (t j' + η),
      ¬SameParam (comp j', u) (comp j, s) := fun s hs j' u hu' hsame => by
    obtain ⟨rfl, rfl⟩ := h.disjoint j' j u (Ioo_subset_Icc_self hu') s
      (by rcases hs with rfl | rfl <;> assumption) hsame
    simp only [mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with e | e <;> linarith [hu'.1, hu'.2, e]
  obtain ⟨hl₁, hl₂⟩ := h.side τ hτ (comp j) _ (hend (t j - η) (.inl rfl))
  obtain ⟨hu₁, hu₂⟩ := h.side τ hτ (comp j) _ (hend (t j + η) (.inr rfl))
  have m₁ := h.strictMonoOn h0 j hl hm (by linarith)
  have m₂ := h.strictMonoOn h0 j hm hu (by linarith)
  simp only [h.on_rim] at m₁ m₂
  have hlt : flagSign (flag j) * G.sqDist c (comp j) (τ, t j - η) < flagSign (flag j) * r ^ 2 ∧
      flagSign (flag j) * r ^ 2 < flagSign (flag j) * G.sqDist c (comp j) (τ, t j + η) := by
    cases hf : flag j <;> simp only [hf, flagSign, Bool.false_eq_true, if_true, if_false, one_mul,
      neg_one_mul, neg_lt_neg_iff] at m₁ m₂ ⊢
    · exact ⟨lt_of_le_of_ne (not_lt.1 fun e => (hl₂.1 e).not_gt m₁) hl₁.symm,
        hu₂.2 m₂⟩
    · exact ⟨hl₂.2 m₁, lt_of_le_of_ne (not_lt.1 fun e => (hu₂.1 e).not_gt m₂) hu₁.symm⟩
  obtain ⟨s, hs, he⟩ := intermediate_value_Ioo (by linarith)
    (((G.continuous_sqDist c (comp j)).comp (continuous_const.prodMk continuous_id)).const_mul
      (flagSign (flag j))).continuousOn hlt
  have hne : flagSign (flag j) ≠ 0 := by cases flag j <;> norm_num [flagSign]
  refine ⟨s, ⟨hs, mul_left_cancel₀ hne he⟩, fun s' ⟨hs', he'⟩ => ?_⟩
  refine (h.strictMonoOn hτ j).injOn (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self hs) ?_
  simpa [he'] using he.symm

omit hτ in
/-- The moving link crosses the circle cleanly. -/
theorem crossesCleanly : G.CrossesCleanly c r := by
  refine ⟨fun τ hτ i s hs h0 => ?_, fun τ hτ i s hs q hq => ?_⟩ <;>
    obtain ⟨j, u, hu, hij, n, hn⟩ := h.exists_window hτ hs <;>
    dsimp only at hij hn <;> subst hij hn
  · have := h.speed τ hτ j u (Ioo_subset_Icc_self hu)
    rw [← G.radialSpeed_add_int c (comp j) τ u n, h0, mul_zero] at this
    exact this.false
  · rw [G.plane_add_int] at hq
    exact SameParam.trans (q := (comp j, u)) ⟨rfl, -n, by simp⟩
      (h.alone τ hτ j u (Ioo_subset_Icc_self hu) q hq)

/-- A component over the disc at the start stays over it. -/
theorem exists_le {i : Fin G.numComponents} (h0 : ∃ s, G.sqDist c i (0, s) ≤ r ^ 2) :
    ∃ s, G.sqDist c i (τ, s) ≤ r ^ 2 := by
  obtain ⟨s, hs⟩ := h0
  by_cases hw : ∀ j, ∀ u ∈ Ioo (t j - η) (t j + η), ¬SameParam (comp j, u) (i, s)
  · obtain ⟨-, hside⟩ := h.side τ hτ i s hw
    refine ⟨s, (hside.2 (hs.lt_of_ne ?_)).le⟩
    exact (h.side 0 ⟨le_rfl, zero_le_one⟩ i s hw).1
  · push Not at hw
    obtain ⟨j, u, -, hij, -⟩ := hw
    dsimp only at hij
    subst hij
    obtain ⟨x, ⟨-, hx⟩, -⟩ := h.existsUnique_crossing hτ j
    exact ⟨x, hx.le⟩

end HasRimWindows

/-- A property near a point holds on all small windows round it. -/
private theorem eventually_forall_window {P : ℝ → Prop} {x : ℝ} (h : ∀ᶠ s in 𝓝 x, P s) :
    ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (x - ζ) (x + ζ), P s := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with ζ hζ s hs
  exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hζ.2])

/-- The parameters of a component outside all open windows of a radius. -/
private def outsideWindows {N k : ℕ} (comp : Fin k → Fin N) (t : Fin k → ℝ) (w : ℝ) (i : Fin N) :
    Set ℝ :=
  {s | ∀ j, ∀ u ∈ Ioo (t j - w) (t j + w), ¬SameParam (comp j, u) (i, s)}

private theorem isClosed_outsideWindows {N k : ℕ} (comp : Fin k → Fin N) (t : Fin k → ℝ) (w : ℝ)
    (i : Fin N) : IsClosed (outsideWindows comp t w i) := by
  have : outsideWindows comp t w i = (⋃ (j : Fin k) (_ : comp j = i) (n : ℤ),
      (fun s : ℝ => s - n) ⁻¹' Ioo (t j - w) (t j + w))ᶜ := by
    ext s
    simp only [outsideWindows, SameParam, mem_compl_iff, mem_iUnion, mem_preimage, exists_prop,
      not_exists, not_and, Set.mem_ofPred_eq]
    exact ⟨fun h j hj n hs => h j _ hs hj n (by ring),
      fun h j u hu hj n hn => h j hj n (by subst hn; simpa using hu)⟩
  rw [this]
  exact (isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_iUnion fun n =>
    isOpen_Ioo.preimage (continuous_sub_right _)).isClosed_compl

private theorem fract_mem_outsideWindows {N k : ℕ} {comp : Fin k → Fin N} {t : Fin k → ℝ}
    {w s : ℝ} {i : Fin N} (h : s ∈ outsideWindows comp t w i) :
    Int.fract s ∈ outsideWindows comp t w i := fun j u hu hsame =>
  h j u hu (hsame.trans ⟨rfl, ⌊s⌋, (Int.fract_add_floor s).symm⟩)

/-- A moving link that runs through windows of twice the radius near given angles, in the given
directions, and keeps the sides outside them has rim windows and rim lists in the given order. -/
private theorem hasRimWindows_of {G : CurveFamily} {k : ℕ} {comp : Fin k → Fin G.numComponents}
    {t θ : Fin k → ℝ} {η δ α : ℝ} {flag : Fin k → Bool} (hr : 0 < r) (hη : 0 < η)
    (hgap : ∀ a b, a < b → θ a + 2 * δ < θ b) (hon : ∀ j, G.sqDist c (comp j) (0, t j) = r ^ 2)
    (hwin : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j, ∀ s ∈ Icc (t j - 2 * η) (t j + 2 * η),
      (IsOffRay c α (G.plane (comp j) (τ, s)) ∧
        rayAngle c α (G.plane (comp j) (τ, s)) ∈ Ioo (θ j - δ) (θ j + δ)) ∧
      0 < flagSign (flag j) * G.radialSpeed c (comp j) (τ, s))
    (hside : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, s ∈ outsideWindows comp t η i →
      0 < (G.sqDist c i (τ, s) - r ^ 2) * (G.sqDist c i (0, s) - r ^ 2))
    (hcalm : G.IsCalmOutside c r)
    (halone : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j i, ∀ s ∈ Icc (t j - η) (t j + η), ∀ u ∈ Icc (0 : ℝ) 1,
      u ∈ outsideWindows comp t (2 * η) i → G.plane (comp j) (τ, s) ≠ G.plane i (τ, u)) :
    G.HasRimWindows c r comp t η flag ∧
      ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1) (s : Fin k → ℝ), (∀ j, s j ∈ Icc (t j - η) (t j + η) ∧
        G.sqDist c (comp j) (τ, s j) = r ^ 2) →
        (G.link hτ).IsRimList c r fun j => ((G.link hτ).curve (comp j) (s j), flag j) := by
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsub : ∀ {x s : ℝ}, s ∈ Icc (x - η) (x + η) → s ∈ Icc (x - 2 * η) (x + 2 * η) :=
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have hdisj : ∀ j j', ∀ s ∈ Icc (t j - 2 * η) (t j + 2 * η), ∀ u ∈ Icc (t j' - 2 * η)
      (t j' + 2 * η), ∀ τ ∈ Icc (0 : ℝ) 1,
      G.plane (comp j) (τ, s) = G.plane (comp j') (τ, u) → j = j' ∧ s = u :=
    fun j j' s hs u hu τ hτ h => by
      have ha := (hwin τ hτ j s hs).1.2
      have hb := (hwin τ hτ j' u hu).1.2
      rw [← h] at hb
      obtain rfl : j = j' := by
        rcases lt_trichotomy j j' with hl | hl | hl
        · linarith [hgap _ _ hl, ha.2, hb.1]
        · exact hl
        · linarith [hgap _ _ hl, hb.2, ha.1]
      exact ⟨rfl, (G.injOn_sqDist fun x hx => (hwin τ hτ j x hx).2).injOn hs hu
        (congrArg (fun P : ℝ × ℝ => flagSign (flag j) * ((P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2)) h)⟩
  have hwindows : G.HasRimWindows c r comp t η flag := by
    refine ⟨hη, hon, fun j j' s hs u hu hsame => hdisj j j' s (hsub hs) u (hsub hu) 0 hI
      (plane_eq_of_sameParam hsame 0).symm, fun τ hτ j s hs => (hwin τ hτ j s (hsub hs)).2,
      fun τ hτ i s hs => ?_, fun τ hτ j s hs q hq => ?_, hcalm⟩
    · have key := hside τ hτ i (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
        (fract_mem_outsideWindows hs)
      rw [← G.sqDist_add_int c i 0 _ ⌊s⌋, ← G.sqDist_add_int c i τ _ ⌊s⌋,
        Int.fract_add_floor] at key
      refine ⟨fun h => by rw [h, sub_self, zero_mul] at key; exact key.false, ?_⟩
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos key with ⟨a, b⟩ | ⟨a, b⟩
      · exact iff_of_false (sub_pos.1 a).not_gt (sub_pos.1 b).not_gt
      · exact iff_of_true (sub_neg.1 a) (sub_neg.1 b)
    · obtain ⟨i, u⟩ := q
      dsimp only at hq
      by_cases hu : u ∈ outsideWindows comp t (2 * η) i
      · refine absurd ?_ (halone τ hτ j i s hs (Int.fract u)
          ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩ (fract_mem_outsideWindows hu))
        rw [hq, ← G.plane_add_int i τ (Int.fract u) ⌊u⌋, Int.fract_add_floor]
      · simp only [outsideWindows, Set.mem_ofPred_eq, not_forall, not_not] at hu
        obtain ⟨j', v, hv, hsame⟩ := hu
        obtain ⟨rfl, rfl⟩ := hdisj j j' s (hsub hs) v (Ioo_subset_Icc_self hv) τ hτ
          (hq.trans (plane_eq_of_sameParam hsame τ))
        exact hsame
  refine ⟨hwindows, fun τ hτ s hs => ⟨fun j => ⟨comp j, s j, rfl, ?_, ?_⟩, fun i u hu => ?_,
    fun j => rayAngle c α (G.plane (comp j) (τ, s j)), fun a b hab => ?_, fun a b => ?_,
    fun j => ?_⟩⟩
  · rw [radialSpeed_link]
    exact right_ne_zero_of_mul (hwindows.speed τ hτ j _ (hs j).1).ne'
  · rw [radialSpeed_link]
    have := hwindows.speed τ hτ j _ (hs j).1
    rcases hb : flag j with _ | _ <;> simp only [hb, flagSign] at this ⊢
    · simp only [Bool.false_eq_true, if_false, false_iff, not_lt] at this ⊢
      linarith
    · simpa using this
  · replace hu : G.sqDist c i (τ, u) = r ^ 2 :=
      (congrArg (fun P : ℝ × ℝ => (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2)
        (congrFun (link_shadow hτ i) u)).symm.trans hu
    obtain ⟨j, v, hv, hsame⟩ := hwindows.exists_window hτ (i := i) (s := u) hu
    obtain rfl : v = s j := by
      refine (hwindows.existsUnique_crossing hτ j).unique ⟨hv, ?_⟩ ⟨?_, (hs j).2⟩
      · rw [sqDist, ← plane_eq_of_sameParam hsame τ]
        exact hu
      · obtain ⟨j', v', hv', hsame'⟩ := hwindows.exists_window hτ (hs j).2
        obtain ⟨rfl, rfl⟩ :=
          hwindows.disjoint j' j v' (Ioo_subset_Icc_self hv') (s j) (hs j).1 hsame'
        exact hv'
    obtain ⟨hi, n, hn⟩ := hsame
    dsimp only at hi hn
    subst hi hn
    exact ⟨j, ((G.link hτ).curve_add_int _ _ _).symm⟩
  · have ha := (hwin τ hτ a _ (hsub (hs a).1)).1.2
    have hb := (hwin τ hτ b _ (hsub (hs b).1)).1.2
    show rayAngle c α _ < rayAngle c α _
    linarith [hgap a b hab, ha.2, hb.1]
  · linarith [(hwin τ hτ a _ (hsub (hs a).1)).1.1.rayAngle_mem.1,
      (hwin τ hτ b _ (hsub (hs b).1)).1.1.rayAngle_mem.2]
  · show ((G.link hτ).shadow (comp j) (s j)) =
      circlePlanePoint c r (rayAngle c α (G.plane (comp j) (τ, s j)))
    rw [link_shadow]
    have h := circlePlanePoint_rayAngle c α (G.plane (comp j) (τ, s j))
    have hsq : ((G.plane (comp j) (τ, s j)).1 - c.1) ^ 2 +
        ((G.plane (comp j) (τ, s j)).2 - c.2) ^ 2 = r ^ 2 := (hs j).2
    rw [hsq, Real.sqrt_sq hr.le] at h
    exact h.symm

/-- A motion resting outside a disc, generic at both ends, has one in general position with the
same two ends that keeps windows round the ends over the rim of a larger disc and their order
round it. -/
theorem exists_hasRimWindows (F : CurveFamily)
    (h₀ : (F.link ⟨le_rfl, zero_le_one⟩).IsGeneric) (h₁ : (F.link ⟨zero_le_one, le_rfl⟩).IsGeneric)
    {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hlt : r₁ < r)
    (hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s, F.plane i (0, s) ∉ openRoundDisc c r₁ →
      F.plane i (τ, s) = F.plane i (0, s))
    (hin : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s, F.plane i (0, s) ∈ openRoundDisc c r₁ →
      F.plane i (τ, s) ∈ openRoundDisc c r₁)
    {k : ℕ} {e : Fin k → PictureEnd}
    (he : (F.link (τ := 0) ⟨le_rfl, zero_le_one⟩).IsRimList c r e) :
    ∃ G : CurveFamily, G.IsInGeneralPosition ∧
      G.link ⟨le_rfl, zero_le_one⟩ = F.link ⟨le_rfl, zero_le_one⟩ ∧
      G.link ⟨zero_le_one, le_rfl⟩ = F.link ⟨zero_le_one, le_rfl⟩ ∧
      ∃ (comp : Fin k → Fin G.numComponents) (t : Fin k → ℝ) (η : ℝ),
        G.HasRimWindows c r comp t η (fun j => (e j).2) ∧
        (∀ j, (G.link (τ := 0) ⟨le_rfl, zero_le_one⟩).curve (comp j) (t j) = (e j).1) ∧
        ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1) (s : Fin k → ℝ), (∀ j, s j ∈ Icc (t j - η) (t j + η) ∧
          G.sqDist c (comp j) (τ, s j) = r ^ 2) →
          (G.link hτ).IsRimList c r fun j => ((G.link hτ).curve (comp j) (s j), (e j).2) := by
  classical
  have hr : 0 < r := hr₁.trans_lt hlt
  have hr2 : r₁ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hlt hr₁ two_ne_zero
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hinj := he.injective_shadow hr
  obtain ⟨he₁, he₂, θ, hmono, hspan, hθ⟩ := he
  choose comp t hcurve hne hflag using he₁
  change Fin k → Fin F.numComponents at comp
  have hP₀ : ∀ i s, F.plane i (0, s) =
      ((F.link hI).curve i s 0, (F.link hI).curve i s 1) := fun i s =>
    (congrFun (link_shadow hI i) s).symm
  have hpt : ∀ j, F.plane (comp j) (0, t j) = circlePlanePoint c r (θ j) := fun j => by
    rw [hP₀, hcurve, hθ]
    rfl
  have hon : ∀ j, F.sqDist c (comp j) (0, t j) = r ^ 2 := fun j => by
    rw [sqDist, hpt, sqDist_circlePlanePoint]
  -- every point over the circle at the start is an end
  have hcov : ∀ i s, F.sqDist c i (0, s) = r ^ 2 → ∃ j, SameParam (comp j, t j) (i, s) :=
    fun i s hs => by
      obtain ⟨j, hj⟩ := he₂ i s
        ((congrArg (fun P : ℝ × ℝ => (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2)
          (congrFun (link_shadow hI i) s)).trans hs)
      exact ⟨j, (F.link hI).eq_imp _ _ _ _ ((hcurve j).trans hj)⟩
  -- an end shares its shadow with nothing
  have hone : ∀ j i s, F.plane (comp j) (0, t j) = F.plane i (0, s) →
      SameParam (comp j, t j) (i, s) := fun j i s hs => by
    obtain ⟨j', hj'⟩ := hcov i s (by rw [sqDist, ← hs]; exact hon j)
    obtain rfl : j' = j := hinj (by
      have := plane_eq_of_sameParam (F := F) hj' 0
      rw [← hs, hP₀, hP₀, hcurve, hcurve] at this
      exact this.symm)
    exact hj'
  have hspeed₀ : ∀ j, 0 < flagSign (e j).2 * F.radialSpeed c (comp j) (0, t j) := fun j => by
    rw [← F.radialSpeed_link hI]
    rcases hb : (e j).2 with _ | _
    · simpa [flagSign] using lt_of_le_of_ne
        (not_lt.1 fun h => by simpa [hb] using (hflag j).2 h) (hne j)
    · simpa [flagSign] using (hflag j).1 hb
  -- an angle avoiding all ends and room round each
  obtain ⟨α, hα⟩ : ∃ α, ∀ j, θ j ∈ Ioo α (α + 2 * π) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, fun j => j.elim0⟩
    have hlast := hspan ⟨0, hk⟩ ⟨k - 1, by omega⟩
    refine ⟨(θ ⟨k - 1, by omega⟩ - 2 * π + θ ⟨0, hk⟩) / 2, fun j => ?_⟩
    have e₁ := hmono.monotone (show (⟨0, hk⟩ : Fin k) ≤ j from Nat.zero_le _)
    have e₂ := hmono.monotone (show j ≤ (⟨k - 1, by omega⟩ : Fin k) from
      Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt j.isLt))
    constructor <;> linarith
  obtain ⟨δ, hgap, hδ⟩ : ∃ δ : ℝ, (∀ a b, a < b → θ a + 2 * δ < θ b) ∧ 0 < δ := by
    have : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a b, a < b → θ a + 2 * δ < θ b :=
      eventually_all.2 fun a => eventually_all.2 fun b => by
        by_cases hab : a < b
        · refine eventually_nhdsWithin_of_eventually_nhds ?_
          have hc : Tendsto (fun δ : ℝ => θ a + 2 * δ) (𝓝 0) (𝓝 (θ a)) := by
            have hc : Continuous fun δ : ℝ => θ a + 2 * δ := by fun_prop
            simpa using hc.tendsto 0
          exact (hc.eventually (gt_mem_nhds (hmono hab))).mono fun _ h _ => h
        · exact Eventually.of_forall fun _ h => absurd h hab
    exact (this.and self_mem_nhdsWithin).exists
  set U : Fin k → Set (ℝ × ℝ) :=
    fun j => {P | IsOffRay c α P ∧ rayAngle c α P ∈ Ioo (θ j - δ) (θ j + δ)} with hU
  have hUopen : ∀ j, IsOpen (U j) := fun j => isOpen_iff_mem_nhds.2 fun P hP =>
    inter_mem ((isOpen_isOffRay c α).mem_nhds hP.1)
      (hP.1.contDiffAt.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hP.2))
  have hUmem : ∀ j, F.plane (comp j) (0, t j) ∈ U j := fun j => by
    obtain ⟨h₁, h₂⟩ := rayAngle_circlePlanePoint (c := c) hr (hα j)
    rw [hpt]
    exact ⟨h₁, by rw [h₂]; constructor <;> linarith⟩
  have hUdisj : ∀ {j j' P}, P ∈ U j → P ∈ U j' → j = j' := fun {j j' P} hP hP' => by
    rcases lt_trichotomy j j' with h | h | h
    · linarith [hgap _ _ h, hP.2.2, hP'.2.1]
    · exact h
    · linarith [hgap _ _ h, hP'.2.2, hP.2.1]
  -- the properties of the windows at the start hold near the ends
  have hclose : ∀ j, ∀ᶠ s in 𝓝 (t j), r₁ ^ 2 < F.sqDist c (comp j) (0, s) ∧
      0 < flagSign (e j).2 * F.radialSpeed c (comp j) (0, s) ∧
      F.plane (comp j) (0, s) ∈ U j ∧ ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
        F.plane (comp j) (0, s) = F.plane i (0, u) → SameParam (comp j, s) (i, u) := fun j => by
    have hcp := (F.contDiff_plane (comp j)).continuous
    have hc₁ : Continuous fun s => F.sqDist c (comp j) (0, s) :=
      (F.continuous_sqDist c _).comp (continuous_const.prodMk continuous_id)
    have hc₂ : Continuous fun s => flagSign (e j).2 * F.radialSpeed c (comp j) (0, s) := by
      have := (contDiff_partialParam (F.contDiff_plane (comp j))).continuous
      unfold radialSpeed
      fun_prop
    have hpos := hc₂.continuousAt.eventually (lt_mem_nhds (hspeed₀ j))
    refine (hc₁.continuousAt.eventually (lt_mem_nhds (hr2.trans_eq (hon j).symm))).and
      (hpos.and (((hcp.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually
        ((hUopen j).mem_nhds (hUmem j))).and ?_))
    refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
      fun u₀ _ => ?_
    by_cases heq : F.plane (comp j) (0, t j) = F.plane i (0, u₀)
    · obtain ⟨hi, n, hn⟩ := hone j i u₀ heq
      dsimp only at hi hn
      subst hi hn
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpos
      have hlim : Tendsto (fun z : ℝ × ℝ => (z.1, z.2 - (n : ℝ))) (𝓝 (t j, t j + n))
          (𝓝 (t j, t j)) := by
        have : Continuous fun z : ℝ × ℝ => (z.1, z.2 - (n : ℝ)) := by fun_prop
        simpa using this.tendsto (t j, t j + n)
      filter_upwards [hlim.eventually (prod_mem_nhds (Metric.closedBall_mem_nhds _ (half_pos hε))
        (Metric.closedBall_mem_nhds _ (half_pos hε)))] with z hz hz'
      simp only [Real.closedBall_eq_Icc] at hz
      have := (F.injOn_sqDist (c := c) (a := t j - ε / 2) (b := t j + ε / 2) (τ := 0)
        (i := comp j) (flag := (e j).2) fun s hs => hball (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])).injOn hz.1 hz.2 (by
        show _ * _ = _ * _
        rw [← F.sqDist_add_int c _ 0 (z.2 - n) n, sub_add_cancel, sqDist, sqDist, hz'])
      exact ⟨rfl, n, by simp only at this ⊢; linarith⟩
    · have hq : Continuous fun z : ℝ × ℝ => F.plane (comp j) (0, z.1) - F.plane i (0, z.2) :=
        (hcp.comp (continuous_const.prodMk continuous_fst)).sub
          ((F.contDiff_plane i).continuous.comp (continuous_const.prodMk continuous_snd))
      filter_upwards [(hq.continuousAt (x := (t j, u₀))).eventually_ne (sub_ne_zero.2 heq)]
        with z hz hz'
      exact absurd (sub_eq_zero.2 hz') hz
  obtain ⟨ζ, hwin, hζ, hζ'⟩ := ((eventually_all.2 fun j => eventually_forall_window (hclose j)).and
    (Ioo_mem_nhdsGT one_half_pos)).exists
  obtain ⟨η, rfl⟩ : ∃ η, ζ = 2 * η := ⟨ζ / 2, by ring⟩
  have hη : 0 < η := by linarith
  have hsub : ∀ {x s : ℝ}, s ∈ Icc (x - η) (x + η) → s ∈ Icc (x - 2 * η) (x + 2 * η) :=
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  -- the moving link at all times
  have hsame : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j, ∀ s ∈ Icc (t j - 2 * η) (t j + 2 * η),
      F.plane (comp j) (τ, s) = F.plane (comp j) (0, s) ∧
      F.radialSpeed c (comp j) (τ, s) = F.radialSpeed c (comp j) (0, s) := fun τ hτ j s hs => by
    have hev : ∀ᶠ x in 𝓝 s, F.plane (comp j) (τ, x) = F.plane (comp j) (0, x) :=
      ((((F.continuous_sqDist c _).comp (continuous_const.prodMk continuous_id)).continuousAt
        (x := s)).eventually (lt_mem_nhds (hwin j s hs).1)).mono
          fun x hx => hrest τ hτ _ x fun hm => (lt_asymm (show F.sqDist c _ _ < _ from hm) hx)
    have hd : partialParam (F.plane (comp j)) (τ, s) = partialParam (F.plane (comp j)) (0, s) := by
      rw [← (F.hasDerivAt_plane _ τ s).deriv, ← (F.hasDerivAt_plane _ 0 s).deriv]
      exact Filter.EventuallyEq.deriv_eq hev
    exact ⟨hev.self_of_nhds, by rw [radialSpeed, radialSpeed, hev.self_of_nhds, hd]⟩
  have hside₀ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ outsideWindows comp t η i,
      0 < (F.sqDist c i (τ, s) - r ^ 2) * (F.sqDist c i (0, s) - r ^ 2) := fun τ hτ i s hs => by
    have hne : F.sqDist c i (0, s) ≠ r ^ 2 := fun h0 => by
      obtain ⟨j, hj⟩ := hcov i s h0
      exact hs j _ ⟨by linarith, by linarith⟩ hj
    by_cases hm : F.plane i (0, s) ∈ openRoundDisc c r₁
    · exact mul_pos_of_neg_of_neg
        (sub_neg.2 ((show F.sqDist c i (τ, s) < _ from hin τ hτ i s hm).trans hr2))
        (sub_neg.2 ((show F.sqDist c i (0, s) < _ from hm).trans hr2))
    · rw [sqDist, hrest τ hτ i s hm]
      exact mul_self_pos.2 (sub_ne_zero.2 hne)
  -- the properties of small perturbations
  have E₁ : ∀ᶠ p in 𝓝 (0 : F.Coefficients), ∀ j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ
      Icc (t j - 2 * η) (t j + 2 * η), F.perturbedPlane p (comp j) z ∈ U j ∧
        0 < flagSign (e j).2 * (((F.perturbedPlane p (comp j) z).1 - c.1) *
          (partialParam (F.perturbedPlane p (comp j)) z).1 +
          ((F.perturbedPlane p (comp j) z).2 - c.2) *
          (partialParam (F.perturbedPlane p (comp j)) z).2) :=
    eventually_all.2 fun j => (isCompact_Icc.prod isCompact_Icc
      ).eventually_forall_of_forall_eventually fun ⟨τ, s⟩ ⟨hτ, hs⟩ => by
      have hc := F.continuous_perturbedPlane (comp j)
      have hd := F.continuous_partialParam_perturbedPlane (comp j)
      refine ((hc.continuousAt (x := ((0 : F.Coefficients), τ, s))).eventually
        ((hUopen j).mem_nhds ?_)).and
        ((continuous_const.mul (((hc.fst.sub continuous_const).mul hd.fst).add
          ((hc.snd.sub continuous_const).mul hd.snd))).continuousAt.eventually (lt_mem_nhds ?_))
      · show F.perturbedPlane 0 (comp j) (τ, s) ∈ U j
        rw [F.perturbedPlane_zero, (hsame τ hτ j s hs).1]
        exact (hwin j s hs).2.2.1
      · have := (hwin j s hs).2.1
        rw [← (hsame τ hτ j s hs).2] at this
        simpa [radialSpeed, F.perturbedPlane_zero] using this
  have E₂ : ∀ᶠ p in 𝓝 (0 : F.Coefficients), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ
      (Icc (0 : ℝ) 1 ∩ outsideWindows comp t η i), 0 < (((F.perturbedPlane p i z).1 - c.1) ^ 2 +
        ((F.perturbedPlane p i z).2 - c.2) ^ 2 - r ^ 2) * (F.sqDist c i (0, z.2) - r ^ 2) :=
    eventually_all.2 fun i => (isCompact_Icc.prod (isCompact_Icc.inter_right
      (isClosed_outsideWindows comp t η i))
      ).eventually_forall_of_forall_eventually fun ⟨τ, s⟩ ⟨hτ, _, hs⟩ => by
      have hc := F.continuous_perturbedPlane i
      have h0 : Continuous fun q : F.Coefficients × ℝ × ℝ => F.sqDist c i (0, q.2.2) :=
        (F.continuous_sqDist c i).comp (by fun_prop)
      refine (((((hc.fst.sub continuous_const).pow 2).add
        ((hc.snd.sub continuous_const).pow 2)).sub continuous_const).mul
        (h0.sub continuous_const)).continuousAt.eventually (lt_mem_nhds ?_)
      simpa [sqDist, F.perturbedPlane_zero] using hside₀ τ hτ i s hs
  have E₃ : ∀ᶠ p in 𝓝 (0 : F.Coefficients), ∀ j i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ
      (Icc (t j - η) (t j + η) ×ˢ (Icc (0 : ℝ) 1 ∩ outsideWindows comp t (2 * η) i)),
      F.perturbedPlane p (comp j) (z.1, z.2.1) ≠ F.perturbedPlane p i (z.1, z.2.2) :=
    eventually_all.2 fun j => eventually_all.2 fun i => (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.inter_right (isClosed_outsideWindows comp t (2 * η) i)))
      ).eventually_forall_of_forall_eventually
      fun ⟨τ, s, u⟩ ⟨hτ, hs, hu, huW⟩ => by
      have hc : Continuous fun q : F.Coefficients × ℝ × ℝ × ℝ =>
          F.perturbedPlane q.1 (comp j) (q.2.1, q.2.2.1) -
            F.perturbedPlane q.1 i (q.2.1, q.2.2.2) :=
        ((F.continuous_perturbedPlane (comp j)).comp
          (f := fun q : F.Coefficients × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.1)) (by fun_prop)).sub
          ((F.continuous_perturbedPlane i).comp
            (f := fun q : F.Coefficients × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.2)) (by fun_prop))
      refine (hc.continuousAt.eventually_ne ?_).mono fun q hq h => hq (sub_eq_zero.2 h)
      obtain ⟨hout, -, -, halone⟩ := hwin j s (hsub hs)
      simp only [F.perturbedPlane_zero, sub_ne_zero]
      intro h
      rw [(hsame τ hτ j s (hsub hs)).1] at h
      have hu0 : F.plane i (0, u) ∉ openRoundDisc c r₁ := fun hm => hout.not_gt (by
        have := hin τ hτ i u hm
        rwa [← h] at this)
      rw [hrest τ hτ i u hu0] at h
      exact huW j s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (halone i u hu h)
  have E₄ := eventually_isCalmOutside (F.isCalmOutside_of_rest hr2 h₀ hrest hin)
  obtain ⟨p, hadm, ⟨hp₁, hp₂, hp₃, hp₄⟩, hGP⟩ :=
    F.exists_perturb_isInGeneralPosition (E₁.and (E₂.and (E₃.and E₄))) h₀ h₁
  have hl₀ := F.link_perturb_zero p hadm
  have hG0 : ∀ i s, F.perturbedPlane p i (0, s) = F.plane i (0, s) := fun i s => by
    simp [perturbedPlane, perturbPlane, perturbDeriv]
  obtain ⟨hwindows, hlists⟩ := hasRimWindows_of (G := F.perturb p hadm) (comp := comp) (t := t)
    (flag := fun j => (e j).2) (θ := θ) (α := α) hr hη hgap
    (fun j => (congrArg (fun P : ℝ × ℝ => (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2) (hG0 _ _)).trans
      (hon j))
    (fun τ hτ j s hs => hp₁ j (τ, s) ⟨hτ, hs⟩)
    (fun τ hτ i s hs hW => by
      have := hp₂ i (τ, s) ⟨hτ, hs, hW⟩
      rw [show (F.perturb p hadm).sqDist c i (0, s) = F.sqDist c i (0, s) from
        congrArg (fun P : ℝ × ℝ => (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2) (hG0 _ _)]
      exact this)
    (hp₄ hadm) (fun τ hτ j i s hs u hu hW => hp₃ j i (τ, s, u) ⟨hτ, hs, hu, hW⟩)
  refine ⟨F.perturb p hadm, hGP, hl₀, F.link_perturb_one p hadm, comp, t, η, hwindows,
    fun j => ?_, hlists⟩
  rw [← hcurve j]
  show !₂[_, _, _] = !₂[_, _, _]
  rw [show (F.perturb p hadm).plane (comp j) (0, t j) = F.plane (comp j) (0, t j) from hG0 _ _]
  rfl

end Canon.CurveFamily

end
