import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.StraightBand
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.StripSurgery

/-!
# The two curves of a surgery along a free interval

A curve crosses a second one at the ends of an interval of the second which it does not meet
otherwise. Its two arcs between these crossings close up along the interval, next to the second
curve, to two curves with at most one common point. Each crosses the second curve at most once
more often than its arc does, and each further curve as often as its arc and the interval do.

## Main results

* `Canon.exists_arcPair`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {e : ℝ × ℝ → F} {w : ℝ}

/-- The images of two independent vectors under the differential of a band span the plane. -/
lemma IsBandOn.span_mfderiv_pair (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w) {q : ℝ × ℝ}
    (hq : q ∈ strip w) {p p' : ℝ × ℝ} (h : p.1 * p'.2 - p.2 * p'.1 ≠ 0) :
    Submodule.span ℝ {(mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q p : EuclideanSpace ℝ (Fin 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q p'} = ⊤ :=
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q
  (span_image_pair_eq_top_iff (D := D) (he.bijective_mfderiv q hq) p p').2 h

/-- A curve running along a fibre of a band has the speed of the fibre. -/
lemma IsBandOn.velocity_fibre (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    {c : SimpleClosedCurve (𝓡 2) F} {φ σ T : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : ∀ l, |l| < w → c (φ + σ * l) = e (T, l)) {l : ℝ} (hl : |l| < w) :
    c.velocity (φ + σ * l) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (T, l) (0, σ) : EuclideanSpace ℝ (Fin 2)) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hl' : σ * (φ + σ * l - φ) = l := by rw [add_sub_cancel_left, ← mul_assoc, hσσ, one_mul]
  have hd : HasDerivAt (fun s => ((T, σ * (s - φ)) : ℝ × ℝ)) (0, σ) (φ + σ * l) :=
    (hasDerivAt_const _ T).prodMk
      (by simpa using ((hasDerivAt_id (φ + σ * l)).sub_const φ).const_mul σ)
  have hev : c.toFun =ᶠ[𝓝 (φ + σ * l)] e ∘ fun s => ((T, σ * (s - φ)) : ℝ × ℝ) := by
    have hc : Continuous fun s : ℝ => |σ * (s - φ)| := by fun_prop
    filter_upwards [(hc.tendsto (φ + σ * l)).eventually
      (gt_mem_nhds (show |σ * (φ + σ * l - φ)| < w by rwa [hl']))] with s hs
    refine Eq.trans ?_ (h _ hs)
    rw [← mul_assoc, hσσ, one_mul, add_sub_cancel]
  have := he.mfderiv_comp_path hd (show |σ * (φ + σ * l - φ)| < w by rwa [hl']) hev
  rw [hl'] at this
  exact this

/-- In a window of length less than one a graph over the core has no double points. -/
lemma IsBandOn.eq_of_apply_eq (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w) {u u' T T' l l' : ℝ}
    (hu : |u - u'| < 1) (hT : T ∈ uIoo u u') (hT' : T' ∈ uIoo u u') (hl : |l| < w)
    (hl' : |l'| < w) (h : e (T, l) = e (T', l')) : T = T' ∧ l = l' := by
  obtain ⟨h2, m, hm⟩ := he.injective_mod (T, l) hl (T', l') hl' h
  refine ⟨?_, h2⟩
  obtain ⟨hT₁, hT₂⟩ := hT
  obtain ⟨hT₁', hT₂'⟩ := hT'
  have hlen : max u u' - min u u' < 1 := by rwa [max_sub_min_eq_abs, abs_sub_comm]
  have h0 : m = 0 := int_eq_zero_of_abs_lt
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  simpa [h0] using hm.symm

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- The two arcs of a curve between the ends of a free interval close up to two curves. -/
theorem exists_arcPair (o : ManifoldOrientation (𝓡 2) F) (he : IsBandOn (EuclideanSpace ℝ (Fin 2))
      e w) {U : Set F} (heU : e '' strip w ⊆ U) {α : SimpleClosedCurve (𝓡 2) F}
    (hcore : ∀ t, e (t, 0) = α t) {ι : Type*} [Finite ι] {c : ι → SimpleClosedCurve (𝓡 2) F}
    (ht : ∀ i, α.IsTransverse (c i))
    (hsep : ∀ i i', i ≠ i' → Disjoint ((c i).range ∩ (c i').range) α.range)
    (hmem : ∀ i t l, |l| < w → (e (t, l) ∈ (c i).range ↔ α t ∈ (c i).range))
    (hfib : ∀ i t φ, c i φ = α t →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ l, |l| < w → c i (φ + σ * l) = e (t, l))
    {j : ι} (hjU : (c j).range ⊆ U) (htj : ∀ i, i ≠ j → (c j).IsTransverse (c i))
    {u₀ u₁ φ₀ φ₁ : ℝ} (hu : u₀ < u₁) (hu' : u₁ < u₀ + 1) (hφ : φ₀ < φ₁) (hφ' : φ₁ < φ₀ + 1)
    (h₀ : c j φ₀ = α u₀) (h₁ : c j φ₁ = α u₁) (hfree : ∀ t ∈ Ioo u₀ u₁, α t ∉ (c j).range) :
    ∃ δ₀ δ₁ : SimpleClosedCurve (𝓡 2) F, δ₀.range ⊆ U ∧ δ₁.range ⊆ U ∧ δ₀.IsTransverse δ₁ ∧
      (δ₀.range ∩ δ₁.range).ncard ≤ 1 ∧ Disjoint (δ₀.range ∩ δ₁.range) α.range ∧
      ∀ p ∈ [(δ₀, φ₀, φ₁), (δ₁, φ₁, φ₀ + 1)],
        p.1.IsTransverse α ∧
        (α.range ∩ p.1.range).ncard ≤ (α.range ∩ (c j).toFun '' Ioo p.2.1 p.2.2).ncard + 1 ∧
        ∀ i, i ≠ j → p.1.IsTransverse (c i) ∧ Disjoint (p.1.range ∩ (c i).range) α.range ∧
          ((c i).range ∩ p.1.range).ncard = ((c i).range ∩ (c j).toFun '' Ioo p.2.1 p.2.2).ncard +
            (Ioo u₀ u₁ ∩ α.toFun ⁻¹' (c i).range).ncard := by
  classical
  obtain ⟨σ₀, hσ₀, hz₀⟩ := hfib j u₀ φ₀ h₀
  obtain ⟨σ₁, hσ₁, hz₁⟩ := hfib j u₁ φ₁ h₁
  have hz₀' : ∀ l, |l| < w → c j (φ₀ + 1 + σ₀ * l) = e (u₀, l) := fun l hl => by
    rw [add_right_comm, (c j).periodic]; exact hz₀ l hl
  obtain ⟨ν, hν0, hν2, hν⟩ := exists_transition_window
  set Z := Ioo u₀ u₁ ∩ ⋃ i, α.toFun ⁻¹' (c i).range with hZdef
  have hZ : Z.Finite := by
    rw [hZdef, inter_iUnion]
    exact finite_iUnion fun i => (finite_crossings o (ht i).symm u₀ u₁).subset
      (inter_subset_inter_left _ Ioo_subset_Icc_self)
  -- the places where the two curves may cross the core
  set d := u₁ - u₀
  have hd : 0 < d := sub_pos.2 hu
  have hI : (Ioo (u₀ + d * (1 / 2 - ν)) (u₀ + d * (1 / 2 + ν))).Infinite :=
    Ioo_infinite (by nlinarith)
  obtain ⟨T₀, hT₀I, hT₀Z⟩ := hI.exists_notMem_finite hZ
  obtain ⟨T₁, hT₁I, hT₁Z⟩ := hI.exists_notMem_finite (hZ.insert T₀)
  rw [mem_insert_iff, not_or] at hT₁Z
  obtain ⟨r, hr, hrw, hrA, hrB⟩ : ∃ r, 0 < r ∧ 2 * r < w ∧ 2 * r < φ₁ - φ₀ ∧
      2 * r < φ₀ + 1 - φ₁ := by
    refine ⟨min w (min (φ₁ - φ₀) (φ₀ + 1 - φ₁)) / 3, ?_, ?_, ?_, ?_⟩
    · have := he.pos
      have := lt_min (sub_pos.2 hφ) (sub_pos.2 hφ')
      positivity
    all_goals
      linarith [he.pos, lt_min (sub_pos.2 hφ) (sub_pos.2 hφ'),
        min_le_left w (min (φ₁ - φ₀) (φ₀ + 1 - φ₁)), min_le_right w (min (φ₁ - φ₀) (φ₀ + 1 - φ₁)),
        min_le_left (φ₁ - φ₀) (φ₀ + 1 - φ₁), min_le_right (φ₁ - φ₀) (φ₀ + 1 - φ₁),
        lt_min he.pos (lt_min (sub_pos.2 hφ) (sub_pos.2 hφ'))]
  -- the coefficients of the two graphs
  set a : ℝ := if σ₁ = σ₀ then 1 else 0 with ha
  set b₀ : ℝ := if σ₁ = σ₀ then -((T₀ - u₁) / (u₀ - u₁)) else 1 with hb₀
  set b₁ : ℝ := if σ₁ = σ₀ then -((T₁ - u₀) / (u₁ - u₀)) else 1 with hb₁
  have hwin : ∀ T ∈ Ioo (u₀ + d * (1 / 2 - ν)) (u₀ + d * (1 / 2 + ν)),
      |(T - u₁) / (u₀ - u₁) - 1 / 2| < ν ∧ |(T - u₀) / (u₁ - u₀) - 1 / 2| < ν := fun T hT => by
    rw [show (T - u₁) / (u₀ - u₁) - 1 / 2 = -((T - u₀) / d - 1 / 2) by
      rw [show u₀ - u₁ = -d by simp only [d]; ring]
      field_simp
      simp only [d]
      ring, abs_neg, and_self, abs_lt]
    constructor
    · have := hT.1
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hd]
      linarith
    · have := hT.2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]
      linarith
  have hneg : σ₁ ≠ σ₀ → σ₁ = -σ₀ := fun h => by
    rcases hσ₀ with h₀ | h₀ <;> rcases hσ₁ with h₁ | h₁ <;>
      first | exact absurd (h₁.trans h₀.symm) h | linarith
  have hab₀ : σ₁ = -σ₀ ∧ a = 0 ∧ b₀ = 1 ∨ σ₁ = σ₀ ∧ a = 1 ∧ |b₀ + 1 / 2| < ν := by
    by_cases h : σ₁ = σ₀
    · refine .inr ⟨h, if_pos h, ?_⟩
      rw [hb₀, if_pos h, ← abs_neg, neg_add, neg_neg, ← sub_eq_add_neg]
      exact (hwin T₀ hT₀I).1
    · exact .inl ⟨hneg h, if_neg h, if_neg h⟩
  have hab₁ : σ₀ = -σ₁ ∧ a = 0 ∧ b₁ = 1 ∨ σ₀ = σ₁ ∧ a = 1 ∧ |b₁ + 1 / 2| < ν := by
    by_cases h : σ₁ = σ₀
    · refine .inr ⟨h.symm, if_pos h, ?_⟩
      rw [hb₁, if_pos h, ← abs_neg, neg_add, neg_neg, ← sub_eq_add_neg]
      exact (hwin T₁ hT₁I).2
    · exact .inl ⟨by rw [hneg h, neg_neg], if_neg h, if_neg h⟩
  have hfree' : ∀ T ∈ uIoo u₀ u₁, ∀ l, |l| < w → e (T, l) ∉ (c j).range := fun T hT l hl h =>
    hfree T (by rwa [uIoo_of_lt hu] at hT) ((hmem j T l hl).1 h)
  have hd0 : |u₀ - u₁| < 1 := by rw [abs_sub_comm, abs_of_pos hd]; simp only [d]; linarith
  have hd1 : |u₁ - u₀| < 1 := abs_sub_comm u₀ u₁ ▸ hd0
  obtain ⟨δ₀, g₀, g₀', hU₀, hr₀, hg₀, hv₀⟩ := exists_arcLoop he heU hjU hr hrw hrA hφ' hu.ne hd0
    hσ₀ hσ₁ hz₀ hz₁ hfree' hν hν2 hab₀
  obtain ⟨δ₁, g₁, g₁', hU₁, hr₁, hg₁, hv₁⟩ := exists_arcLoop he heU hjU hr hrw hrB
    (by linarith) hu.ne' hd1 hσ₁ hσ₀ hz₁ hz₀' (uIoo_comm u₀ u₁ ▸ hfree') hν hν2 hab₁
  -- what holds of either curve
  have key : ∀ {φ φ' u u' σ σ' b Tz : ℝ} {δ : SimpleClosedCurve (𝓡 2) F} {g g' : ℝ → ℝ},
      uIoo u u' = Ioo u₀ u₁ → φ < φ' → φ' ≤ φ + 1 → 2 * r < φ' - φ →
      c j φ = α u → c j φ' = α u' → (σ = 1 ∨ σ = -1) → (σ' = 1 ∨ σ' = -1) →
      (∀ l, |l| < w → c j (φ + σ * l) = e (u, l)) →
      (∀ l, |l| < w → c j (φ' + σ' * l) = e (u', l)) →
      (σ' = -σ ∧ a = 0 ∧ b = 1 ∨
        σ' = σ ∧ a = 1 ∧ b = -((Tz - u') / (u - u')) ∧ |b + 1 / 2| < ν) →
      Tz ∈ Ioo u₀ u₁ → Tz ∉ Z →
      δ.range = (c j).toFun '' Icc (φ + r / 2) (φ' - r / 2) ∪
        (fun T => e (T, g T)) '' uIoo u u' →
      (∀ T ∈ uIoo u u', |g T| < w ∧
        (0 < a * ((T - u') / (u - u')) + b → 0 < σ * g T) ∧
        (a * ((T - u') / (u - u')) + b < 0 → σ * g T < 0) ∧
        (|(T - u') / (u - u') - 1 / 2| < ν →
          σ * g T = r / 4 * (a * ((T - u') / (u - u')) + b) ∧
            σ * g' T = r / 4 * a / (u - u'))) →
      (∀ s, (∃ t ∈ Icc (φ + r / 2) (φ' - r / 2),
          δ s = c j t ∧ δ.velocity s = (c j).velocity t) ∨
        ∃ T ∈ uIoo u u', ∃ k : ℝ, k ≠ 0 ∧ δ s = e (T, g T) ∧ δ.velocity s =
          (k • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (T, g T) (1, g' T) : EuclideanSpace ℝ (Fin 2))) →
      δ.IsTransverse α ∧
        (α.range ∩ δ.range).ncard ≤ (α.range ∩ (c j).toFun '' Ioo φ φ').ncard + 1 ∧
        ∀ i, i ≠ j → δ.IsTransverse (c i) ∧ Disjoint (δ.range ∩ (c i).range) α.range ∧
          ((c i).range ∩ δ.range).ncard = ((c i).range ∩ (c j).toFun '' Ioo φ φ').ncard +
            (Ioo u₀ u₁ ∩ α.toFun ⁻¹' (c i).range).ncard := by
    intro φ φ' u u' σ σ' b Tz δ g g' huIoo hlt hle hrlt hcu hcu' hσ hσ' hfu hfu' hab hTz hTzZ hrng
      hg hv
    rw [huIoo] at hrng hg hv
    have hu01 : |u₀ - u₁| < 1 := hd0
    have hIoo : ∀ {T : ℝ}, T ∈ Ioo u₀ u₁ → T ∈ uIoo u₀ u₁ := fun hT => by rwa [uIoo_of_lt hu]
    -- the zeros of the graph
    have hzero : ∀ T ∈ Ioo u₀ u₁, g T = 0 → T = Tz ∧ g' T ≠ 0 := fun T hT h0 => by
      obtain ⟨-, hp, hn, hwn⟩ := hg T hT
      rw [h0, mul_zero] at hp hn hwn
      rcases hab with ⟨-, ha', rfl⟩ | ⟨-, ha', hb, hb2⟩
      · exact absurd (hp (by rw [ha']; simp)) (lt_irrefl 0)
      · rw [ha'] at hp hn hwn
        set x := (T - u') / (u - u') with hx
        have hK : x + b = 0 := by
          rcases lt_trichotomy (1 * x + b) 0 with h | h | h
          · exact absurd (hn h) (lt_irrefl 0)
          · linarith
          · exact absurd (hp h) (lt_irrefl 0)
        have huu : u - u' ≠ 0 := sub_ne_zero.2 fun h => by
          rw [h, uIoo_self] at huIoo
          exact (huIoo ▸ hTz : Tz ∈ (∅ : Set ℝ))
        have hTT : T = Tz := by
          have : (T - u') / (u - u') = (Tz - u') / (u - u') := by
            rw [← hx]; linarith
          rw [div_left_inj' huu] at this
          linarith
        refine ⟨hTT, fun hg0 => ?_⟩
        have := (hwn (by rwa [show x - 1 / 2 = -(b + 1 / 2) by linarith, abs_neg])).2
        rw [hg0, mul_zero] at this
        exact absurd this (div_ne_zero (by positivity) huu).symm
    -- an end of the open arc is a fibre off the core and off the further curves
    have harc : ∀ S : Set F, (∀ T l, (T = u ∨ T = u') → 0 < |l| → |l| < w → e (T, l) ∉ S) →
        S ∩ (c j).toFun '' Ioo φ φ' = S ∩ (c j).toFun '' Icc (φ + r / 2) (φ' - r / 2) := by
      intro S hS
      refine subset_antisymm ?_ (inter_subset_inter_right _
        (image_mono (Icc_subset_Ioo (by linarith) (by linarith))))
      rintro _ ⟨hxS, t, htI, rfl⟩
      refine ⟨hxS, t, ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩, rfl⟩
      · refine hS u (σ * (t - φ)) (.inl rfl) ?_ ?_ ?_
        · rw [abs_pos]; rcases hσ with rfl | rfl <;> simp <;> linarith [htI.1]
        · rcases hσ with rfl | rfl <;>
            simp only [one_mul, neg_mul, abs_neg, abs_lt] <;> constructor <;> linarith [htI.1]
        · rw [← hfu _ (by rcases hσ with rfl | rfl <;>
            simp only [one_mul, neg_mul, abs_neg, abs_lt] <;> constructor <;> linarith [htI.1])]
          rcases hσ with rfl | rfl <;> simpa using hxS
      · refine hS u' (σ' * (t - φ')) (.inr rfl) ?_ ?_ ?_
        · rw [abs_pos]; rcases hσ' with rfl | rfl <;> simp <;> linarith [htI.2]
        · rcases hσ' with rfl | rfl <;>
            simp only [one_mul, neg_mul, abs_neg, abs_lt] <;> constructor <;> linarith [htI.2]
        · rw [← hfu' _ (by rcases hσ' with rfl | rfl <;>
            simp only [one_mul, neg_mul, abs_neg, abs_lt] <;> constructor <;> linarith [htI.2])]
          rcases hσ' with rfl | rfl <;> simpa using hxS
    have hends : ∀ T, (T = u ∨ T = u') → α T ∈ (c j).range := fun T hT => by
      rcases hT with rfl | rfl
      exacts [⟨φ, hcu⟩, ⟨φ', hcu'⟩]
    have harcα := harc α.range fun T l _ hl0 hl ⟨x, hx⟩ => by
      have := (he.injective_mod (x, 0) (mk_zero_mem_strip he.pos x) (T, l) hl
        ((hcore x).trans hx)).1
      exact hl0.ne' (by simpa using this.symm)
    have harci : ∀ i, i ≠ j → (c i).range ∩ (c j).toFun '' Ioo φ φ' =
        (c i).range ∩ (c j).toFun '' Icc (φ + r / 2) (φ' - r / 2) := fun i hi =>
      harc _ fun T l hT _ hl h =>
        disjoint_left.1 (hsep i j hi) ⟨(hmem i T l hl).1 h, hends T hT⟩ ⟨T, rfl⟩
    refine ⟨fun s x hsx => ?_, ?_, fun i hi => ⟨fun s x hsx => ?_, ?_, ?_⟩⟩
    · -- transversality to the core
      rcases hv s with ⟨t, -, hst, hvel⟩ | ⟨T, hT, k, hk, hst, hvel⟩
      · rw [hvel]
        exact (ht j).symm t x (hst.symm.trans hsx)
      · obtain ⟨h2, m, hm⟩ := he.injective_mod (T, g T) (hg T hT).1 (x, 0)
          (mk_zero_mem_strip he.pos x) (hst.symm.trans (hsx.trans (hcore x).symm))
        dsimp only at h2 hm
        rw [hvel, hm, α.velocity_add_int, he.velocity_core hcore T]
        refine (SimpleClosedCurve.span_smul_pair (E := EuclideanSpace ℝ (Fin 2)) hk _ _).trans ?_
        rw [h2]
        refine he.span_mfderiv_pair (mk_zero_mem_strip he.pos T) ?_
        simpa using (hzero T hT h2).2
    · -- crossings with the core
      rw [hrng, inter_union_distrib_left, ← harcα]
      refine (ncard_union_le _ _).trans (add_le_add_right ?_ _)
      refine (ncard_le_ncard (t := {e (Tz, g Tz)}) ?_ (finite_singleton _)).trans
        (ncard_singleton _).le
      rintro _ ⟨⟨x, hx⟩, T, hT, rfl⟩
      obtain ⟨h2, -⟩ := he.injective_mod (x, 0) (mk_zero_mem_strip he.pos x) (T, g T) (hg T hT).1
        ((hcore x).trans hx)
      simp [(hzero T hT h2.symm).1]
    · -- transversality to a further curve
      rcases hv s with ⟨t, -, hst, hvel⟩ | ⟨T, hT, k, hk, hst, hvel⟩
      · rw [hvel]
        exact htj i hi t x (hst.symm.trans hsx)
      · obtain ⟨hgw, -⟩ := hg T hT
        obtain ⟨φi, hφi⟩ := (hmem i T _ hgw).1 ⟨x, hsx.symm.trans hst⟩
        obtain ⟨σi, hσi, hci⟩ := hfib i T φi hφi
        obtain ⟨m, rfl⟩ := (c i).injective_mod (φi + σi * g T) x
          ((hci _ hgw).trans (hst.symm.trans hsx))
        rw [hvel, (c i).velocity_add_int, he.velocity_fibre hσi hci hgw]
        refine (SimpleClosedCurve.span_smul_pair (E := EuclideanSpace ℝ (Fin 2)) hk _ _).trans
          (he.span_mfderiv_pair hgw ?_)
        rcases hσi with rfl | rfl <;> simp
    · rw [hrng, union_inter_distrib_right, disjoint_union_left]
      refine ⟨(hsep j i hi.symm).mono_left (inter_subset_inter_left _ (image_subset_range _ _)),
        disjoint_left.2 ?_⟩
      rintro _ ⟨⟨T, hT, rfl⟩, hin⟩ ⟨x, hx⟩
      obtain ⟨hgw, -⟩ := hg T hT
      obtain ⟨h2, -⟩ := he.injective_mod (x, 0) (mk_zero_mem_strip he.pos x) (T, g T) hgw
        ((hcore x).trans hx)
      obtain rfl := (hzero T hT h2.symm).1
      exact hTzZ ⟨hT, mem_iUnion.2 ⟨i, (hmem i T _ hgw).1 hin⟩⟩
    · rw [hrng, inter_union_distrib_left, harci i hi]
      have hset : (c i).range ∩ (fun T => e (T, g T)) '' Ioo u₀ u₁ =
          (fun T => e (T, g T)) '' (Ioo u₀ u₁ ∩ α.toFun ⁻¹' (c i).range) := by
        ext p
        constructor
        · rintro ⟨hp, T, hT, rfl⟩
          exact ⟨T, ⟨hT, (hmem i T _ (hg T hT).1).1 hp⟩, rfl⟩
        · rintro ⟨T, ⟨hT, hp⟩, rfl⟩
          exact ⟨(hmem i T _ (hg T hT).1).2 hp, T, hT, rfl⟩
      have hfin : (Ioo u₀ u₁ ∩ α.toFun ⁻¹' (c i).range).Finite :=
        (finite_crossings o (ht i).symm u₀ u₁).subset
          (inter_subset_inter_left _ Ioo_subset_Icc_self)
      rw [ncard_union_eq ?_ (((finite_inter_range o (htj i hi)).subset fun p hp =>
        ⟨image_subset_range _ _ hp.2, hp.1⟩)) (hset ▸ hfin.image _), hset]
      · refine congrArg _ (InjOn.ncard_image fun T hT T' hT' h => ?_)
        exact (he.eq_of_apply_eq hu01 (hIoo hT.1) (hIoo hT'.1) (hg T hT.1).1 (hg T' hT'.1).1 h).1
      · rw [disjoint_left]
        rintro _ ⟨-, hp⟩ ⟨-, T, hT, rfl⟩
        exact hfree' T (hIoo hT) _ (hg T hT).1 (image_subset_range _ _ hp)
  have hIu : ∀ {T}, T ∈ Ioo (u₀ + d * (1 / 2 - ν)) (u₀ + d * (1 / 2 + ν)) → T ∈ Ioo u₀ u₁ :=
    fun hT => ⟨by nlinarith [hT.1], by
      have : u₀ + d = u₁ := add_sub_cancel u₀ u₁
      nlinarith [hT.2]⟩
  have hu1 : uIoo u₁ u₀ = Ioo u₀ u₁ := uIoo_of_gt hu
  have k₀ := key (uIoo_of_lt hu) hφ hφ'.le hrA h₀ h₁ hσ₀ hσ₁ hz₀ hz₁
    (b := b₀) (Tz := T₀) (hab₀.imp_right fun h => ⟨h.1, h.2.1, if_pos h.1, h.2.2⟩)
    (hIu hT₀I) hT₀Z hr₀ hg₀ hv₀
  have k₁ := key hu1 hφ' (by linarith) hrB h₁ (((c j).periodic φ₀).trans h₀) hσ₁ hσ₀ hz₁ hz₀'
    (b := b₁) (Tz := T₁) (hab₁.imp_right fun h => ⟨h.1, h.2.1, if_pos h.1.symm, h.2.2⟩)
    (hIu hT₁I) hT₁Z.2 hr₁ hg₁ hv₁
  -- the two curves meet on their graphs only, above or below the middle of the two zeros
  rw [uIoo_of_lt hu] at hr₀ hg₀ hv₀
  rw [hu1] at hr₁ hg₁ hv₁
  set Tm := (T₀ + T₁) / 2
  have hcross : ∀ T ∈ Ioo u₀ u₁, g₀ T = g₁ T →
      T = Tm ∧ g₀ T ≠ 0 ∧ g₁' T - g₀' T ≠ 0 := fun T hT hgg => by
    obtain ⟨-, hp₀, hn₀, hw₀⟩ := hg₀ T hT
    obtain ⟨-, hp₁, hn₁, hw₁⟩ := hg₁ T hT
    rw [← hgg] at hp₁ hn₁ hw₁
    by_cases h : σ₁ = σ₀
    · simp only [ha, hb₀, hb₁, if_pos h, one_mul] at hp₀ hn₀ hw₀ hp₁ hn₁ hw₁
      rw [h] at hp₁ hn₁ hw₁
      rw [show (T - u₁) / (u₀ - u₁) + -((T₀ - u₁) / (u₀ - u₁)) = (T₀ - T) / d by
          rw [show u₀ - u₁ = -d by simp only [d]; ring]; field_simp; ring] at hp₀ hn₀ hw₀
      rw [show (T - u₀) / (u₁ - u₀) + -((T₁ - u₀) / (u₁ - u₀)) = (T - T₁) / d by
          simp only [d]; ring] at hp₁ hn₁ hw₁
      have h0 : T₀ - T = 0 → σ₀ * g₀ T = 0 := fun h => by
        have := (hw₀ (hwin T (by rwa [← sub_eq_zero.1 h])).1).1
        rw [this, h]; simp
      have h1 : T - T₁ = 0 → σ₀ * g₀ T = 0 := fun h => by
        have := (hw₁ (hwin T (by rwa [sub_eq_zero.1 h])).2).1
        rw [this, h]; simp
      have hdiv : ∀ {x}, (0 < x / d ↔ 0 < x) ∧ (x / d < 0 ↔ x < 0) := fun {x} =>
        ⟨div_pos_iff_of_pos_right hd, by rw [div_lt_iff₀ hd, zero_mul]⟩
      simp only [hdiv] at hp₀ hn₀ hp₁ hn₁
      have hne : T₀ ≠ T₁ := fun h => hT₁Z.1 h.symm
      have hbetween : T ∈ Ioo (min T₀ T₁) (max T₀ T₁) := by
        rcases lt_trichotomy (T₀ - T) 0 with ha' | ha' | ha' <;>
          rcases lt_trichotomy (T - T₁) 0 with hb' | hb' | hb'
        all_goals first
          | exact ⟨(min_le_left _ _).trans_lt (by linarith),
              (lt_of_lt_of_le (by linarith) (le_max_right _ _))⟩
          | exact ⟨(min_le_right _ _).trans_lt (by linarith),
              (lt_of_lt_of_le (by linarith) (le_max_left _ _))⟩
          | exact absurd (show T₀ = T₁ by linarith) hne
          | linarith [hn₀ ha', hp₁ hb']
          | linarith [hn₀ ha', h1 hb']
          | linarith [h0 ha', hn₁ hb']
          | linarith [h0 ha', hp₁ hb']
          | linarith [hp₀ ha', hn₁ hb']
          | linarith [hp₀ ha', h1 hb']
      have hTI : T ∈ Ioo (u₀ + d * (1 / 2 - ν)) (u₀ + d * (1 / 2 + ν)) :=
        ⟨lt_of_le_of_lt (le_min hT₀I.1.le hT₁I.1.le) hbetween.1,
          lt_of_lt_of_le hbetween.2 (max_le hT₀I.2.le hT₁I.2.le)⟩
      obtain ⟨e₀, d₀⟩ := hw₀ (hwin T hTI).1
      obtain ⟨e₁, d₁⟩ := hw₁ (hwin T hTI).2
      have hr4 : r / 4 ≠ 0 := by positivity
      have hmid : T₀ - T = T - T₁ := by
        have := mul_left_cancel₀ hr4 (e₀.symm.trans e₁)
        rwa [div_left_inj' hd.ne'] at this
      refine ⟨by simp only [Tm]; linarith, fun h0' => hne ?_, fun hdd => ?_⟩
      · rw [h0', mul_zero, eq_comm, mul_eq_zero, or_iff_right hr4, div_eq_zero_iff,
          or_iff_left hd.ne'] at e₀
        linarith
      · rw [sub_eq_zero.1 hdd, d₀, show u₀ - u₁ = -d by simp only [d]; ring] at d₁
        field_simp at d₁
        rw [show u₁ - u₀ = d from rfl, div_self hd.ne'] at d₁
        linarith
    · simp only [ha, hb₀, hb₁, if_neg h, zero_mul, zero_add, zero_lt_one, forall_const] at hp₀ hp₁
      rw [hneg h, neg_mul] at hp₁
      linarith
  have hsub : δ₀.range ∩ δ₁.range ⊆ {e (Tm, g₀ Tm)} := by
    rw [hr₀, hr₁]
    rintro p ⟨⟨t, ht₀, rfl⟩ | ⟨T, hT, rfl⟩, ⟨s, hs, hst⟩ | ⟨T', hT', hTT'⟩⟩
    · have := (c j).injOn_Ico φ₀ ⟨by linarith [hs.1], by linarith [hs.2]⟩
        ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ hst
      exact absurd this (by intro h; linarith [ht₀.2, hs.1])
    · exact absurd ⟨t, hTT'.symm⟩ (hfree' T' (by rwa [uIoo_of_lt hu]) _ (hg₁ T' hT').1)
    · exact absurd ⟨s, hst⟩ (hfree' T (by rwa [uIoo_of_lt hu]) _ (hg₀ T hT).1)
    · obtain ⟨rfl, hgg⟩ := he.eq_of_apply_eq hd0 (by rwa [uIoo_of_lt hu])
        (by rwa [uIoo_of_lt hu]) (hg₁ T' hT').1 (hg₀ T hT).1 hTT'
      simp [(hcross T' hT hgg.symm).1]
  refine ⟨δ₀, δ₁, hU₀, hU₁, fun s x hsx => ?_, ?_, disjoint_left.2 fun p hp ⟨x, hx⟩ => ?_, ?_⟩
  · rcases hv₀ s with ⟨t, ht₀, hs₀, -⟩ | ⟨T, hT, k, hk, hs₀, hvel₀⟩ <;>
      rcases hv₁ x with ⟨t', ht', hs₁, hvel₁⟩ | ⟨T', hT', k', hk', hs₁, hvel₁⟩
    · have := (c j).injOn_Ico φ₀ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
        ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ (hs₀.symm.trans (hsx.trans hs₁))
      exact absurd this (by intro h; linarith [ht₀.2, ht'.1])
    · exact absurd ⟨t, hs₀.symm.trans (hsx.trans hs₁)⟩
        (hfree' T' (by rwa [uIoo_of_lt hu]) _ (hg₁ T' hT').1)
    · exact absurd ⟨t', hs₁.symm.trans (hsx.symm.trans hs₀)⟩
        (hfree' T (by rwa [uIoo_of_lt hu]) _ (hg₀ T hT).1)
    · obtain ⟨rfl, hgg⟩ := he.eq_of_apply_eq hd0 (by rwa [uIoo_of_lt hu])
        (by rwa [uIoo_of_lt hu]) (hg₀ T hT).1 (hg₁ T' hT').1 (hs₀.symm.trans (hsx.trans hs₁))
      rw [hvel₀, hvel₁, ← hgg]
      refine (SimpleClosedCurve.span_smul_pair (E := EuclideanSpace ℝ (Fin 2)) hk _ _).trans ?_
      refine (congrArg (Submodule.span ℝ) (Set.pair_comm (α := EuclideanSpace ℝ (Fin 2)) _ _)).trans
        ((SimpleClosedCurve.span_smul_pair (E := EuclideanSpace ℝ (Fin 2)) hk' _ _).trans ?_)
      refine (congrArg (Submodule.span ℝ) (Set.pair_comm (α := EuclideanSpace ℝ (Fin 2)) _ _)).trans
        ?_
      exact he.span_mfderiv_pair (hg₀ T hT).1 (by simpa using (hcross T hT hgg).2.2)
  · exact (ncard_le_ncard hsub (finite_singleton _)).trans (ncard_singleton _).le
  · obtain rfl : p = e (Tm, g₀ Tm) := by simpa using hsub hp
    rcases (hr₀ ▸ hp.1) with ⟨t, -, h⟩ | ⟨T, hT, h⟩
    · rcases (hr₁ ▸ hp.2) with ⟨t', -, h'⟩ | ⟨T', hT', h'⟩
      · obtain ⟨h2, -⟩ := he.injective_mod (x, 0) (mk_zero_mem_strip he.pos x) (Tm, g₀ Tm)
          (hg₀ Tm (hIu (by constructor <;> simp only [Tm] <;>
            linarith [hT₀I.1, hT₀I.2, hT₁I.1, hT₁I.2]))).1 ((hcore x).trans hx)
        have hTm : Tm ∈ Ioo u₀ u₁ := hIu (by constructor <;> simp only [Tm] <;>
          linarith [hT₀I.1, hT₀I.2, hT₁I.1, hT₁I.2])
        exact hfree' Tm (by rwa [uIoo_of_lt hu]) _ (hg₀ Tm hTm).1 ⟨t, h⟩
      · exact hfree' T' (by rwa [uIoo_of_lt hu]) _ (hg₁ T' hT').1 ⟨t, h.trans h'.symm⟩
    · rcases (hr₁ ▸ hp.2) with ⟨t', -, h'⟩ | ⟨T', hT', h'⟩
      · exact hfree' T (by rwa [uIoo_of_lt hu]) _ (hg₀ T hT).1 ⟨t', h'.trans h.symm⟩
      · obtain ⟨rfl, hgg⟩ := he.eq_of_apply_eq hd0 (by rwa [uIoo_of_lt hu])
          (by rwa [uIoo_of_lt hu]) (hg₁ T' hT').1 (hg₀ T hT).1 (h'.trans h.symm)
        obtain ⟨h2, -⟩ := he.injective_mod (x, 0) (mk_zero_mem_strip he.pos x) (T', g₀ T')
          (hg₀ T' hT').1 ((hcore x).trans (hx.trans h.symm))
        exact (hcross T' hT hgg.symm).2.1 h2.symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    exacts [k₀, k₁]

end Canon

end
