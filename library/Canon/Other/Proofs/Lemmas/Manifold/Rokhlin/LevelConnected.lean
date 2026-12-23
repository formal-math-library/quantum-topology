import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelTime
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Connected levels

In a connected manifold a regular level of a function with a gradient-like field is connected if
the critical points below it have co-index at least two and those above it index at least two: a
locally constant function on the level is carried along the orbits to the points reaching it,
and extends over the rest, which near each critical point lie in a subspace of codimension two.

## Main results

* `Canon.IsGradientLike.isPreconnected_level`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ}

/-- The vectors with a non-zero coordinate of positive rate form a preconnected set, if there are
two such coordinates. -/
theorem isPreconnected_positiveRate {i : ℕ} (hi : i + 2 ≤ n) :
    IsPreconnected {y : EuclideanSpace ℝ (Fin n) | ∃ l : Fin n, i ≤ (l : ℕ) ∧ y l ≠ 0} := by
  let s : {l : Fin n // i ≤ (l : ℕ)} × Bool → Set (EuclideanSpace ℝ (Fin n)) :=
    fun q => {y | if q.2 then 0 < y q.1.1 else y q.1.1 < 0}
  have hs : {y : EuclideanSpace ℝ (Fin n) | ∃ l : Fin n, i ≤ (l : ℕ) ∧ y l ≠ 0} = ⋃ q, s q := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, s]
    constructor
    · rintro ⟨l, hl, hy⟩
      rcases hy.lt_or_gt with h | h
      · exact ⟨(⟨l, hl⟩, false), by simpa using h⟩
      · exact ⟨(⟨l, hl⟩, true), by simpa using h⟩
    · rintro ⟨⟨⟨l, hl⟩, b⟩, h⟩
      exact ⟨l, hl, by cases b <;> simp at h <;> linarith⟩
  rw [hs]
  refine IsPreconnected.iUnion_of_reflTransGen (fun q => ?_) fun q q' => ?_
  · rcases q with ⟨l, _ | _⟩
    · exact ((convex_Iio (0 : ℝ)).linear_preimage
        (EuclideanSpace.proj l.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap).isPreconnected
    · exact ((convex_Ioi (0 : ℝ)).linear_preimage
        (EuclideanSpace.proj l.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap).isPreconnected
  · have hmeet : ∀ (a b : {l : Fin n // i ≤ (l : ℕ)}) (p r : Bool), a ≠ b →
        (s (a, p) ∩ s (b, r)).Nonempty := fun a b p r hab => by
      refine ⟨EuclideanSpace.single a.1 (if p then 1 else -1) +
        EuclideanSpace.single b.1 (if r then 1 else -1), ?_, ?_⟩ <;>
        have hne : a.1 ≠ b.1 := fun e => hab (Subtype.ext e) <;>
        cases p <;> cases r <;> simp [s, hne, hne.symm]
    obtain ⟨a, p⟩ := q
    obtain ⟨b, r⟩ := q'
    by_cases hab : a = b
    · subst hab
      obtain ⟨c, hc⟩ : ∃ c : {l : Fin n // i ≤ (l : ℕ)}, c ≠ a := by
        by_cases h : (a.1 : ℕ) = i
        · exact ⟨⟨⟨i + 1, by omega⟩, by simp⟩, fun e => by
            have := congrArg (fun l : {l : Fin n // i ≤ (l : ℕ)} => (l.1 : ℕ)) e
            simp at this; omega⟩
        · exact ⟨⟨⟨i, by omega⟩, le_rfl⟩, fun e => h (by rw [← e])⟩
      exact (Relation.ReflTransGen.single (hmeet a c p true hc.symm)).tail (hmeet c a true r hc)
    · exact Relation.ReflTransGen.single (hmeet a b p r hab)

variable {X : Type*} [TopologicalSpace X]

/-- The points near which a function on an open set `R` is constant and `R` is dense. -/
private def goodSet (R : Set X) (g : X → Bool) : Set X :=
  {z | ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ closure R ∧ ∃ b, ∀ y ∈ U ∩ R, g y = b}

private theorem isOpen_goodSet (R : Set X) (g : X → Bool) : IsOpen (goodSet R g) :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨U, hU, hz, h⟩ =>
    ⟨U, fun _ hy => ⟨U, hU, hy, h⟩, hU, hz⟩

private theorem subset_goodSet {R : Set X} {g : X → Bool} (hR : IsOpen R) (hg : ContinuousOn g R) :
    R ⊆ goodSet R g := fun z hz =>
  ⟨R ∩ g ⁻¹' {g z}, hg.isOpen_inter_preimage hR (isOpen_discrete _), ⟨hz, rfl⟩,
    fun _ hy => subset_closure hy.1, g z, fun _ hy => hy.1.2⟩

/-- A function that is locally constant on `R` extends to a locally constant function on the
good set. -/
private theorem exists_extension (R : Set X) (g : X → Bool) :
    ∃ g' : X → Bool, ContinuousOn g' (goodSet R g) ∧ ∀ z ∈ goodSet R g ∩ R, g' z = g z := by
  classical
  refine ⟨fun z => if h : z ∈ goodSet R g then h.choose_spec.2.2.2.choose else true,
    fun z hz => ?_, fun z ⟨hz, hzR⟩ => ?_⟩
  · obtain ⟨U, hU, hzU, hUR, b, hb⟩ := hz
    have key : ∀ y ∈ U, (if h : y ∈ goodSet R g then h.choose_spec.2.2.2.choose else true) = b := by
      intro y hy
      have hy' : y ∈ goodSet R g := ⟨U, hU, hy, hUR, b, hb⟩
      rw [dif_pos hy']
      obtain ⟨hV, hyV, hVR, -⟩ := hy'.choose_spec
      have hspec := hy'.choose_spec.2.2.2.choose_spec
      obtain ⟨w, hw, hwR⟩ := mem_closure_iff.1 (hUR hy) _ (hU.inter hV) ⟨hy, hyV⟩
      rw [← hspec w ⟨hw.2, hwR⟩]
      exact hb w ⟨hw.1, hwR⟩
    refine ((continuousAt_const (y := b)).congr ?_).continuousWithinAt
    exact eventually_of_mem (hU.mem_nhds hzU) fun y hy => (key y hy).symm
  · simp only [dif_pos hz]
    exact (hz.choose_spec.2.2.2.choose_spec z ⟨hz.choose_spec.2.1, hzR⟩).symm

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X] [T2Space X]
  {f : X → ℝ} {v : X → EuclideanSpace ℝ (Fin n)} {φ : ℝ → X → X} {c : ℝ}

omit [T2Space X] in
/-- The good set is invariant if the function is. -/
private theorem mem_goodSet_of_flow (hφ : IsFlowOf φ v) {g : X → Bool}
    (hg : ∀ x ∈ levelReach f φ c, ∀ t, g (φ t x) = g x) {z : X} {t : ℝ}
    (hz : φ t z ∈ goodSet (levelReach f φ c) g) : z ∈ goodSet (levelReach f φ c) g := by
  obtain ⟨U, hU, hzU, hUR, b, hb⟩ := hz
  refine ⟨φ t ⁻¹' U, hU.preimage (hφ.contMDiff_time t).continuous, hzU, fun y hy => ?_, b,
    fun y hy => ?_⟩
  · have hpre : φ t ⁻¹' levelReach f φ c = levelReach f φ c :=
      ext fun w => hφ.flow_mem_levelReach_iff t
    rw [← hpre]
    exact (hφ.timeDiffeo t).toHomeomorph.preimage_closure _ ▸ hUR hy
  · rw [← hg y hy.2 t]
    exact hb _ ⟨hy.1, (hφ.flow_mem_levelReach_iff t).2 hy.2⟩

namespace IsGradientLike

variable (h : IsGradientLike f v) (hφ : IsFlowOf φ v) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
  (hc : ∀ p, IsCriticalPoint (𝓡 n) f p → f p ≠ c)
  (hinj : InjOn f {p | IsCriticalPoint (𝓡 n) f p})
  (hfin : {p | IsCriticalPoint (𝓡 n) f p}.Finite)
  (hK : ∀ x, IsCompact (f ⁻¹' uIcc (f x) c))

include h hφ hf hc hinj hfin hK in
/-- A function locally constant along the orbits reaching the level extends over the sublevel. -/
private theorem mem_goodSet_of_le {g : X → Bool} (hgc : ContinuousOn g (levelReach f φ c))
    (hg : ∀ x ∈ levelReach f φ c, ∀ t, g (φ t x) = g x)
    (hindex : ∀ p i, ∀ χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)),
      IsMorseChart f p i χ → f p < c → i + 2 ≤ n) {x : X} (hx : f x ≤ c) :
    x ∈ goodSet (levelReach f φ c) g := by
  set R := levelReach f φ c
  set Gd := goodSet R g
  have hR : IsOpen R := h.isOpen_levelReach hφ hf hc
  have hcrit : ∀ p, IsCriticalPoint (𝓡 n) f p → f p < c → p ∈ Gd := by
    by_contra! hbad
    obtain ⟨p, ⟨hp, hpc, hpG⟩, hmax⟩ := Set.exists_max_image
      {q | IsCriticalPoint (𝓡 n) f q ∧ f q < c ∧ q ∉ Gd} f (hfin.subset fun q hq => hq.1)
      (let ⟨q, h1, h2, h3⟩ := hbad; ⟨q, h1, h2, h3⟩)
    obtain ⟨i, χ, hχ, hlin⟩ := h.2.2 p hp
    have hchart : IsLinearChart v p i χ := ⟨hχ.1, hχ.2.1, hχ.2.2.1, hlin⟩
    have hi := hindex p i χ hχ hpc
    obtain ⟨r, hr0, hr⟩ := exists_coordBox_subset
      (χ.open_target.mem_nhds (hχ.2.2.1 ▸ χ.map_source hχ.2.1))
    set ε := r / (2 * (n + 1))
    have hε : 0 < ε := by positivity
    have hεr : ε ≤ r := div_le_self hr0.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    -- a ball in the chart where the height is below the level
    have hcont : ContinuousAt (fun y => f (χ.symm y)) 0 := by
      rw [← hχ.2.2.1]
      exact hf.continuous.continuousAt.comp (χ.continuousAt_symm (χ.map_source hχ.2.1))
    have hnear : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
        y ∈ χ.target ∧ y ∈ coordBox ε ∧ f (χ.symm y) < c := by
      refine (χ.open_target.eventually_mem (hχ.2.2.1 ▸ χ.map_source hχ.2.1)).and
        (Filter.Eventually.and (coordBox_mem_nhds hε) (hcont.eventually_lt_const ?_))
      show f (χ.symm 0) < c
      rwa [← hχ.2.2.1, χ.left_inv hχ.2.1]
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
    set U := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin n)) ρ
    have hUc : Continuous U := OpenPartialHomeomorph.continuous_univBall _ _
    have hUs : U.source = univ := OpenPartialHomeomorph.univBall_source _ _
    have hUt : U.target = ball 0 ρ := OpenPartialHomeomorph.univBall_target _ hρ
    -- the points of the ball with a growing coordinate are good
    have hpos : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
        (∃ l : Fin n, i ≤ (l : ℕ) ∧ y l ≠ 0) → χ.symm y ∈ Gd := by
      rintro y hy ⟨l, hl, hly⟩
      obtain ⟨hyt, hyb, hyc⟩ := hball y hy
      rcases h.mem_levelReach_or_tendsto_atTop hφ hf hinj hyc.le
        ((uIcc_of_le hyc.le) ▸ hK (χ.symm y)) with hreach | ⟨q, hq, hqI, hlim⟩
      · exact subset_goodSet hR hgc hreach
      have hqc : f q < c := hqI.2.lt_of_ne (hc q hq)
      -- the orbit rises above the critical value
      obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun k : Fin n => i ≤ (k : ℕ)) (fun k => |y k|) ⟨l, by simp [hl]⟩
      rw [Finset.mem_filter] at hk
      have hkpos : 0 < |y k| := (abs_pos.2 hly).trans_le (hkmax l (by simp [hl]))
      set s := Real.log (r / |y k|)
      have hexp : Real.exp s = r / |y k| := Real.exp_log (div_pos hr0 hkpos)
      have hsign : ∀ j : Fin n, (morseSign i j : ℝ) = if (j : ℕ) < i then -1 else 1 := fun j => rfl
      have hneg : ∀ j : Fin n, (j : ℕ) < i → |linFlow i s y j| ≤ ε := fun j hj => by
        rw [linFlow_apply, abs_mul, Real.abs_exp, hsign, if_pos hj]
        refine le_trans ?_ (hyb j)
        refine mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
        have : 0 ≤ s := Real.log_nonneg (by
          rw [le_div_iff₀ hkpos, one_mul]; exact (hyb k).trans hεr)
        linarith
      have hval : ∀ j : Fin n, i ≤ (j : ℕ) → |linFlow i s y j| = r / |y k| * |y j| := fun j hj => by
        rw [linFlow_apply, abs_mul, Real.abs_exp, hsign, if_neg (by omega), one_mul, hexp]
      have hmem : linFlow i s y ∈ coordBox r := fun j => by
        rcases lt_or_ge (j : ℕ) i with hj | hj
        · exact (hneg j hj).trans hεr
        · rw [hval j hj, div_mul_eq_mul_div, div_le_iff₀ hkpos]
          exact mul_le_mul_of_nonneg_left (hkmax j (by simp [hj])) hr0.le
      have hflow := hchart.flow_symm hφ h.1 hr (fun j => (hyb j).trans hεr) hmem
      have hup : f p < f (φ s (χ.symm y)) := by
        rw [hflow, hχ.2.2.2 _ (χ.map_target (hr hmem)), χ.right_inv (hr hmem)]
        refine lt_add_of_pos_right _ ?_
        set z := linFlow i s y
        have h1 : ∀ j, -ε ^ 2 ≤ morseSign i j * z j ^ 2 := fun j => by
          rcases lt_or_ge (j : ℕ) i with hj | hj
          · rw [hsign, if_pos hj, neg_one_mul, neg_le_neg_iff, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hneg j hj) 2
          · rw [hsign, if_neg (by omega), one_mul]
            linarith [sq_nonneg (z j), sq_nonneg ε]
        have h2 : morseSign i k * z k ^ 2 = r ^ 2 := by
          rw [hsign, if_neg (by omega), one_mul, ← sq_abs, hval k hk.2,
            div_mul_cancel₀ _ hkpos.ne']
        have h3 : (n : ℝ) * ε ^ 2 < r ^ 2 := by
          rw [show ε = r / (2 * (n + 1)) from rfl, div_pow, ← mul_div_assoc,
            div_lt_iff₀ (by positivity)]
          have hn : (n : ℝ) < (2 * (n + 1)) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          linarith [mul_lt_mul_of_pos_left hn (sq_pos_of_pos hr0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), h2]
        have h4 := Finset.card_nsmul_le_sum (Finset.univ.erase k)
          (fun j => morseSign i j * z j ^ 2) (-ε ^ 2) fun j _ => h1 j
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h4
        have h5 : ((n - 1 : ℕ) : ℝ) * ε ^ 2 ≤ n * ε ^ 2 := by
          gcongr; exact Nat.sub_le n 1
        linarith
      have hfq : f p < f q := hup.trans_le
        ((h.monotone_height hφ hf _).ge_of_tendsto ((hf.continuous.tendsto q).comp hlim) s)
      have hqG : q ∈ Gd := by_contra fun hqG => (hmax q ⟨hq, hqc, hqG⟩).not_gt hfq
      obtain ⟨t, ht⟩ := (hlim.eventually ((isOpen_goodSet R g).eventually_mem hqG)).exists
      exact mem_goodSet_of_flow hφ hg ht
    obtain ⟨g', hg'c, hg'⟩ := exists_extension R g
    set S := {y : EuclideanSpace ℝ (Fin n) | ∃ l : Fin n, i ≤ (l : ℕ) ∧ y l ≠ 0}
    have hUb : ∀ y, U y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ := fun y =>
      hUt ▸ U.map_source (hUs ▸ mem_univ y)
    have hUS : ∀ y, U y ∈ S ↔ y ∈ S := fun y => by
      obtain ⟨a, ha, e⟩ : ∃ a : ℝ, a ≠ 0 ∧ U y = a • y := by
        refine ⟨ρ * (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹, by positivity, ?_⟩
        simp [U, OpenPartialHomeomorph.univBall, hρ, OpenPartialHomeomorph.univUnitBall,
          smul_smul]
      simp [e, S, ha]
    have hj : ContinuousOn (fun y => g' (χ.symm (U y))) S := by
      refine hg'c.comp ((χ.continuousOn_symm.comp hUc.continuousOn fun y _ =>
        (hball _ (hUb y)).1)) fun y hy => hpos _ (hUb y) ((hUS y).2 hy)
    have hconst : ∀ a ∈ S, ∀ b ∈ S, g' (χ.symm (U a)) = g' (χ.symm (U b)) := fun a ha b hb =>
      (isPreconnected_positiveRate hi).constant hj ha hb
    obtain ⟨l₀, hl₀⟩ : ∃ l : Fin n, i ≤ (l : ℕ) := ⟨⟨i, by omega⟩, le_rfl⟩
    have hdense : Dense S := Dense.mono (s₁ := {y : EuclideanSpace ℝ (Fin n) | y l₀ ≠ 0})
      (fun y (hy : y l₀ ≠ 0) => ⟨l₀, hl₀, hy⟩) (fun y => by
        refine mem_closure_of_tendsto (f := fun t : ℝ => y + t • EuclideanSpace.single l₀ (1 : ℝ))
          (b := 𝓝[≠] (0 : ℝ)) ?_ ?_
        · exact ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 y
            (by simp)).mono_left nhdsWithin_le_nhds
        · by_cases h0 : y l₀ = 0
          · filter_upwards [self_mem_nhdsWithin] with t ht using by simpa [h0] using ht
          · have : Tendsto (fun t : ℝ => (y + t • EuclideanSpace.single l₀ (1 : ℝ)) l₀) (𝓝[≠] 0)
                (𝓝 (y l₀)) := by
              refine ((Continuous.tendsto' ?_ 0 (y l₀) (by simp))).mono_left nhdsWithin_le_nhds
              fun_prop
            exact this.eventually_ne h0)
    set V := χ.source ∩ χ ⁻¹' ball 0 ρ
    have hV : IsOpen V := χ.isOpen_inter_preimage isOpen_ball
    have hVrep : ∀ z ∈ V, χ.symm (U (U.symm (χ z))) = z := fun z hz => by
      rw [U.right_inv (hUt ▸ hz.2), χ.left_inv hz.1]
    have hcl : V ⊆ closure R := fun z hz => by
      rw [← hVrep z hz]
      have hc' : ContinuousAt (fun y => χ.symm (U y)) (U.symm (χ z)) :=
        (χ.continuousAt_symm (hball _ (hUb _)).1).comp hUc.continuousAt
      have h1 : χ.symm (U (U.symm (χ z))) ∈ closure ((fun y => χ.symm (U y)) '' S) :=
        mem_closure_image hc' (hdense _)
      refine (closure_mono ?_ |>.trans closure_closure.subset) h1
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨W, -, hW, hWR, -⟩ := hpos _ (hUb y) ((hUS y).2 hy)
      exact hWR hW
    obtain ⟨a₀, ha₀⟩ := hdense.nonempty
    refine hpG ⟨V, hV, ⟨hχ.2.1, by simp [hχ.2.2.1, hρ]⟩, hcl, g' (χ.symm (U a₀)), fun z hz => ?_⟩
    have hzG : z ∈ Gd := subset_goodSet hR hgc hz.2
    rw [← hg' z ⟨hzG, hz.2⟩]
    by_contra hne
    -- nearby points of the dense set would take both values
    have hev : ∀ᶠ y in 𝓝 (U.symm (χ z)), g' (χ.symm (U y)) = g' z := by
      have hc' : Tendsto (fun y => χ.symm (U y)) (𝓝 (U.symm (χ z))) (𝓝 z) := by
        have := ((χ.continuousAt_symm (hball _ (hUb (U.symm (χ z)))).1).comp
          hUc.continuousAt).tendsto
        rwa [comp_apply, hVrep z hz.1] at this
      exact hc'.eventually ((hg'c.continuousAt ((isOpen_goodSet R g).mem_nhds hzG)).eventually
        ((isOpen_discrete {g' z}).eventually_mem rfl))
    obtain ⟨y, hy, hyS⟩ := (mem_closure_iff_frequently.1 (hdense (U.symm (χ z)))).and_eventually hev
      |>.exists
    exact hne (hyS.symm.trans (hconst y hy a₀ ha₀))
  rcases h.mem_levelReach_or_tendsto_atTop hφ hf hinj hx ((uIcc_of_le hx) ▸ hK x) with
    hreach | ⟨q, hq, hqI, hlim⟩
  · exact subset_goodSet hR hgc hreach
  · obtain ⟨t, ht⟩ := (hlim.eventually ((isOpen_goodSet R g).eventually_mem
      (hcrit q hq (hqI.2.lt_of_ne (hc q hq))))).exists
    exact mem_goodSet_of_flow hφ hg ht

include h hφ hf hc hinj hfin hK in
/-- A regular level is connected in a connected manifold if the critical points below it have
co-index at least two and those above index at least two. -/
theorem isPreconnected_level [PreconnectedSpace X]
    (hlow : ∀ p i, ∀ χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)),
      IsMorseChart f p i χ → f p < c → i + 2 ≤ n)
    (hhigh : ∀ p i, ∀ χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)),
      IsMorseChart f p i χ → c < f p → 2 ≤ i) :
    IsPreconnected (f ⁻¹' {c}) := by
  refine isPreconnected_of_forall_constant fun g₀ hg₀ a ha b hb => ?_
  set R := levelReach f φ c
  set g : X → Bool := fun x => g₀ (φ (levelTime f φ c x) x)
  have hgc : ContinuousOn g R := hg₀.comp
    (hφ.continuous.comp_continuousOn ((h.contMDiffOn_levelTime hφ hf hc).continuousOn.prodMk
      continuousOn_id)) fun x hx => apply_levelTime hx
  have hg : ∀ x ∈ R, ∀ t, g (φ t x) = g x := fun x hx t => by
    simp only [g, h.levelTime_flow hφ hf hc hx, ← hφ.map_add, sub_add_cancel]
  have hlevel : ∀ x, f x = c → g x = g₀ x := fun x hx => by
    simp only [g, h.levelTime_eq hφ hf hc (t := 0) (by rwa [hφ.map_zero]), hφ.map_zero]
  have hall : ∀ x, x ∈ goodSet R g := fun x => by
    rcases le_total (f x) c with hx | hx
    · exact h.mem_goodSet_of_le hφ hf hc hinj hfin hK hgc hg hlow hx
    have hR' : levelReach (fun z => -f z) (fun t => φ (-t)) (-c) = R := by
      ext z
      exact ⟨fun ⟨t, ht⟩ => ⟨-t, neg_injective ht⟩, fun ⟨t, ht⟩ => ⟨-t, by simp [ht]⟩⟩
    have hset : {p | IsCriticalPoint (𝓡 n) (fun z => -f z) p} =
        {p | IsCriticalPoint (𝓡 n) f p} := ext fun p => isCriticalPoint_neg_iff
    rw [← hR']
    refine h.neg.mem_goodSet_of_le hφ.reverse hf.neg
      (fun p hp e => hc p (isCriticalPoint_neg_iff.1 hp) (neg_injective e))
      (by rw [hset]; exact fun p hp q hq e => hinj hp hq (neg_injective e)) (by rwa [hset])
      (fun z => ?_) (by rwa [hR']) (fun z hz t => hg z (hR' ▸ hz) (-t)) (fun p i χ hχ hp => ?_)
      (neg_le_neg hx)
    · convert hK z using 1
      ext w
      simp only [mem_preimage, mem_uIcc, neg_le_neg_iff]
      tauto
    · have hχ' : IsMorseChart f p (n - i) (χ.transHomeomorph (revCoords n).toHomeomorph) := by
        obtain ⟨hat, hp', h0, hv⟩ := hχ
        refine ⟨transHomeomorph_revCoords_mem_maximalAtlas hat, hp', by simp [h0], fun w hw => ?_⟩
        have h1 : f w = f p - ∑ l, morseSign i l * χ w l ^ 2 := by
          have := hv w hw
          linarith
        simp only [OpenPartialHomeomorph.transHomeomorph_apply, comp_apply]
        rw [h1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        rw [← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [revCoords_apply, morseSign_sub]
      have := hhigh p _ _ hχ' (neg_lt_neg_iff.1 hp)
      omega
  obtain ⟨g', hg'c, hg'⟩ := exists_extension R g
  have hg'u : Continuous g' := continuousOn_univ.1 (hg'c.mono fun x _ => hall x)
  have hconst := PreconnectedSpace.constant ‹_› hg'u (x := a) (y := b)
  rwa [hg' a ⟨hall a, hφ.mem_levelReach ha⟩, hg' b ⟨hall b, hφ.mem_levelReach hb⟩,
    hlevel a ha, hlevel b hb] at hconst

end IsGradientLike

end Canon

end
