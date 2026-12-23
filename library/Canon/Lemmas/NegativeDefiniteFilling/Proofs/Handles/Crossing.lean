/-
Crossing one critical value in a band.
-/
import Canon.Lemmas.NegativeDefiniteFilling.Handles.Selection
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.Handles.BandBelow
import Canon.Lemmas.HandleCalculus.Proofs.Morse.OrderedValues
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Crossing one critical value

Let the band contain one critical point with a value between two levels.  A small cube in linear
Morse coordinates about it is a tube about the piece of the ascending disc inside it, and off that
disc it lies below the lower level: orbits leaving the cube backwards are too low to return.  The
lower part and the cube are a deformation retract of the upper part.  So the upper part has the
homology of the lower with one tube added.

## Main results

* `FloerAnalysis.exists_crossing_tube`: the tube.
* `FloerAnalysis.isHandleStep_bandBelow`: the effect on homology.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Canon
open CategoryTheory AlgebraicTopology

noncomputable section

namespace FloerAnalysis

/-- A pair of coordinate vectors, of the first `i` and of the other coordinates, as one vector. -/
private def joinCoords {n : ℕ} (i : ℕ) (hi : i ≤ n) :
    (Fin i → ℝ) × (Fin (n - i) → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 fun l =>
    if h : (l : ℕ) < i then z.1 ⟨l, h⟩ else z.2 ⟨l - i, by omega⟩
  invFun y := (fun k => y ⟨k, by omega⟩, fun k => y ⟨i + k, by omega⟩)
  left_inv z := by
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simp
    · simp [show ¬(i + (k : ℕ) < i) by omega]
  right_inv y := by
    ext l
    by_cases h : (l : ℕ) < i
    · simp [h]
    · simp [h, show i + ((l : ℕ) - i) = l by omega]
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun l => by
    split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd
  continuous_invFun := by fun_prop

private theorem joinCoords_apply_neg {n i : ℕ} (hi : i ≤ n) (z : (Fin i → ℝ) × (Fin (n - i) → ℝ))
    {l : Fin n} (h : morseSign i l = -1) :
    ∃ k, joinCoords i hi z l = z.1 k := by
  have hl : (l : ℕ) < i := by
    by_contra hl
    simp [morseSign, hl] at h
    norm_num at h
  exact ⟨⟨l, hl⟩, by simp [joinCoords, hl]⟩

private theorem abs_joinCoords_le {n i : ℕ} (hi : i ≤ n) (z : (Fin i → ℝ) × (Fin (n - i) → ℝ))
    {r : ℝ} (h₁ : ‖z.1‖ ≤ r) (h₂ : ‖z.2‖ ≤ r) : joinCoords i hi z ∈ coordBox r := fun l => by
  by_cases hl : (l : ℕ) < i
  · simpa [joinCoords, hl] using (norm_le_pi_norm z.1 _).trans h₁
  · simpa [joinCoords, hl] using (norm_le_pi_norm z.2 _).trans h₂

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X] [T2Space X] [CompactSpace X]
  {g : X → ℝ} {O : Set X} {b c : ℝ} {V : X → EuclideanSpace ℝ (Fin n)} {φ : ℝ → X → X}

/-- In linear coordinates the height is the quadratic form, so bounded by the size. -/
private theorem abs_morseForm_le {i : ℕ} {d : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ coordBox d) : |morseForm i y| ≤ n * d ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l, |morseSign i l * y l ^ 2| ≤ ∑ _l : Fin n, d ^ 2 := Finset.sum_le_sum fun l _ => by
        rw [abs_mul, abs_pow]
        rcases morseSign_eq_or i l with e | e <;> rw [e] <;> norm_num <;>
          exact sq_le_sq' (by linarith [abs_le.1 (hy l), abs_nonneg (y l)] : -d ≤ y l)
            (abs_le.1 (hy l)).2
    _ = n * d ^ 2 := by simp

variable (hband : HandleCalculus.IsHeightBand n g O b c) (hg : IsMorseFunction (𝓡 n) g)
  (hG : IsGradientLike g V) (hF : IsFlowOf φ V)
include hband hg hG hF

/-- **The tube of one critical value.**  If the only critical point of the band with value between
the regular levels `a < a'` is `p`, of index `i`, a tube about its ascending disc lies in the part
below `a'` and, off the disc, below `a`; with the part below `a` it is a deformation retract of
the part below `a'`. -/
theorem exists_crossing_tube {a a' : ℝ} (hba : b < a) (haa' : a < a') {p : X} (hpO : p ∈ O)
    (hp : IsCriticalPoint (𝓡 n) g p) (hpv : g p ∈ Ioo a a')
    (honly : ∀ q ∈ O, IsCriticalPoint (𝓡 n) g q → g q ∈ Icc a a' → q = p) {i : ℕ}
    (hi : HasMorseIndex n g p i) :
    ∃ e : C((Fin i → ℝ) × (Fin (n - i) → ℝ), X), Topology.IsOpenEmbedding e ∧
      range e ⊆ bandBelow φ g O a' ∧ (∀ z, e z ∈ bandBelow φ g O a ↔ z.1 ≠ 0) ∧
      ∃ E : ContinuousMap.HomotopyEquiv ↥(bandBelow φ g O a ∪ range e) ↥(bandBelow φ g O a'),
        ∀ x, (E x : X) = x := by
  have hgc := hg.1.continuous
  have hV := hG.1
  have hin := hi.1
  obtain ⟨i₀, χ, hχ, hlin⟩ := hG.2.2 p hp
  obtain rfl : i = min i₀ n :=
    (hG.isLinearZero_of_hasMorseIndex hp hi).unique (hG.isLinearZero_of_hasMorseIndex hp
      ⟨min_le_right _ _, χ, hχ.1, hχ.2.1, hχ.2.2.1,
        fun w hw => by simpa only [morseSign_min] using hχ.2.2.2 w hw⟩)
  set i := min i₀ n
  have hlc : IsLinearChart V p i χ :=
    ⟨hχ.1, hχ.2.1, hχ.2.2.1, fun x hx l => by rw [hlin x hx l, morseSign_min]⟩
  have hht : ∀ y ∈ χ.target, g (χ.symm y) = g p + morseForm i y := fun y hy => by
    rw [hχ.2.2.2 _ (χ.map_target hy), χ.right_inv hy]
    simp only [morseForm, morseSign_min, i]
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ χ.target := hχ.2.2.1 ▸ χ.map_source hχ.2.1
  have hp0 : χ.symm 0 = p := by rw [← hχ.2.2.1, χ.left_inv hχ.2.1]
  obtain ⟨r, hr0, hr⟩ := exists_coordBox_subset (U := χ.target ∩ χ.symm ⁻¹' O)
    (inter_mem (χ.open_target.mem_nhds h0) ((χ.continuousAt_symm h0).preimage_mem_nhds
      (hband.isOpen.mem_nhds (hp0.symm ▸ hpO))))
  obtain ⟨d, hd0, hdr, hdn, hda, hda'⟩ : ∃ d, 0 < d ∧ d < r ∧ (n : ℝ) * d ^ 2 < r ^ 2 / 2 ∧
      n * d ^ 2 < g p - a ∧ n * d ^ 2 < a' - g p := by
    have h : Tendsto (fun d : ℝ => (n : ℝ) * d ^ 2) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds <| by
        have := ((continuous_pow (M := ℝ) 2).tendsto 0).const_mul (n : ℝ)
        simpa using this
    have hpos : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioi 0 := self_mem_nhdsWithin
    have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < r := nhdsWithin_le_nhds (eventually_lt_nhds hr0)
    obtain ⟨d, hd, h1, h2, h3, h4⟩ := (hpos.and <| hsmall.and <|
      (h.eventually (eventually_lt_nhds (show (0 : ℝ) < r ^ 2 / 2 by positivity))).and <|
      (h.eventually (eventually_lt_nhds (sub_pos.2 hpv.1))).and
      (h.eventually (eventually_lt_nhds (sub_pos.2 hpv.2)))).exists
    exact ⟨d, hd, h1, h2, h3, h4⟩
  -- the cube of size `d`, parametrised by all pairs of vectors
  let σ : ∀ k, (Fin k → ℝ) → (Fin k → ℝ) := fun k x => d • (Homeomorph.unitBall x : Fin k → ℝ)
  have hσlt : ∀ k (x : Fin k → ℝ), ‖σ k x‖ < d := fun k x => by
    rw [norm_smul, Real.norm_of_nonneg hd0.le]
    exact mul_lt_of_lt_one_right hd0 (mem_ball_zero_iff.1 (Homeomorph.unitBall x).2)
  have hσ0 : ∀ k (x : Fin k → ℝ), σ k x = 0 ↔ x = 0 := fun k x => by
    refine (smul_eq_zero_iff_right hd0.ne').trans ⟨fun h => ?_, fun h => ?_⟩
    · exact Homeomorph.unitBall.injective
        (Subtype.ext (h.trans Homeomorph.coe_unitBall_apply_zero.symm))
    · rw [h, Homeomorph.coe_unitBall_apply_zero]
  have hσemb : ∀ k, Topology.IsOpenEmbedding (σ k) := fun k =>
    (Homeomorph.smulOfNeZero d hd0.ne').isOpenEmbedding.comp
      ((Metric.isOpen_ball.isOpenEmbedding_subtypeVal).comp Homeomorph.unitBall.isOpenEmbedding)
  let J : (Fin i → ℝ) × (Fin (n - i) → ℝ) → EuclideanSpace ℝ (Fin n) := fun z =>
    joinCoords i hin (σ _ z.1, σ _ z.2)
  have hJd : ∀ z, J z ∈ coordBox d := fun z =>
    abs_joinCoords_le hin _ (hσlt _ _).le (hσlt _ _).le
  have hJr : ∀ z, J z ∈ coordBox r := fun z l => (hJd z l).trans hdr.le
  have hJt : ∀ z, J z ∈ χ.target := fun z => (hr (hJr z)).1
  have hJneg : ∀ z, (∀ l, morseSign i l = (-1 : ℝ) → J z l = 0) ↔ z.1 = 0 := fun z => by
    refine ⟨fun h => (hσ0 _ _).1 (funext fun k => ?_), fun h l hl => ?_⟩
    · have := h ⟨k, by omega⟩ (by simp [morseSign])
      simpa [J, joinCoords] using this
    · obtain ⟨k, hk⟩ := joinCoords_apply_neg hin (σ _ z.1, σ _ z.2) hl
      show joinCoords i hin (σ _ z.1, σ _ z.2) l = 0
      rw [hk, (hσ0 _ z.1).2 h]
      rfl
  have hJemb : Topology.IsOpenEmbedding J :=
    (joinCoords i hin).isOpenEmbedding.comp ((hσemb i).prodMap (hσemb (n - i)))
  let e : C((Fin i → ℝ) × (Fin (n - i) → ℝ), X) := ⟨χ.symm ∘ J,
    χ.continuousOn_symm.comp_continuous hJemb.continuous hJt⟩
  have he : Topology.IsOpenEmbedding e := by
    refine .of_continuous_injective_isOpenMap e.continuous
      (fun z w h => hJemb.injective (χ.symm.injOn (hJt z) (hJt w) h)) fun U hU => ?_
    show IsOpen ((χ.symm ∘ J) '' U)
    rw [image_comp]
    exact χ.isOpen_image_symm_of_subset_target (hJemb.isOpenMap U hU)
      (by rintro _ ⟨z, -, rfl⟩; exact hJt z)
  have hev : ∀ z, g (e z) = g p + morseForm i (J z) := fun z => hht _ (hJt z)
  have heb : ∀ z, |g (e z) - g p| ≤ n * d ^ 2 := fun z => by
    rw [hev, add_sub_cancel_left]
    exact abs_morseForm_le (hJd z)
  have heO : ∀ z, e z ∈ O := fun z => (hr (hJr z)).2
  have hflow0 : ∀ z, φ 0 (e z) = e z := fun z => hF.map_zero _
  have hesub : range e ⊆ bandBelow φ g O a' := by
    rintro _ ⟨z, rfl⟩
    refine ⟨0, ?_, ?_⟩ <;> rw [hflow0]
    · exact heO z
    · linarith [abs_le.1 (heb z)]
  -- a form which is large when a coordinate of the given sign is large
  have hform : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) (l : Fin n), (s = 1 ∨ s = -1) →
      morseSign i l = s → (∀ k, morseSign i k = -s → |y k| ≤ d) → |y l| = r →
      r ^ 2 - n * d ^ 2 ≤ s * morseForm i y := fun s y l hs hl hk hlr => by
    have h1 : ∀ k, (if k = l then r ^ 2 else 0) - d ^ 2 ≤ s * (morseSign i k * y k ^ 2) :=
      fun k => by
      by_cases hkl : k = l
      · subst hkl
        rw [if_pos rfl, hl, ← sq_abs (y k), hlr]
        rcases hs with rfl | rfl <;> nlinarith [sq_nonneg d]
      · rw [if_neg hkl]
        by_cases hks : morseSign i k = s
        · rw [hks]
          rcases hs with rfl | rfl <;> nlinarith [sq_nonneg d, sq_nonneg (y k)]
        · have hks' : morseSign i k = -s := by
            rcases morseSign_eq_or i k with e | e <;> rcases hs with rfl | rfl <;>
              simp_all
          rw [hks']
          have := sq_le_sq' (by linarith [abs_le.1 (hk k hks')]) (abs_le.1 (hk k hks')).2
          rcases hs with rfl | rfl <;> nlinarith
    have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k
    simpa [Finset.sum_sub_distrib, morseForm, Finset.mul_sum] using h2
  have hmono := fun x => hG.monotone_height hF hg.1 x
  -- the points of the cube whose orbits come from `p`
  have hlim : ∀ z, Tendsto (fun t => φ t (e z)) atBot (𝓝 p) ↔ z.1 = 0 := fun z => by
    constructor
    · intro hz
      by_contra hne
      have hσne : σ i z.1 ≠ 0 := fun h => hne ((hσ0 _ _).1 h)
      obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => |σ i z.1 k|) <| by
        obtain ⟨k, -⟩ := Function.ne_iff.1 hσne
        exact ⟨k, Finset.mem_univ k⟩
      set M := |σ i z.1 k|
      have hM : 0 < M := by
        obtain ⟨k', hk'⟩ := Function.ne_iff.1 hσne
        exact (abs_pos.2 hk').trans_le (hk k' (Finset.mem_univ k'))
      have hMd : M < r := ((norm_le_pi_norm (σ i z.1) k).trans_lt (hσlt _ _)).trans hdr
      set u := -Real.log (r / M)
      have hexp : Real.exp (-u) = r / M := by
        rw [neg_neg, Real.exp_log (div_pos hr0 hM)]
      have hu : u ≤ 0 := neg_nonpos.2 (Real.log_nonneg (by rw [le_div_iff₀ hM]; linarith))
      set y := linFlow i u (J z)
      have hypos : ∀ l, morseSign i l = (1 : ℝ) → |y l| ≤ d := fun l hl => by
        rw [linFlow_apply, hl, one_mul, abs_mul, Real.abs_exp]
        calc Real.exp u * |J z l| ≤ 1 * d :=
              mul_le_mul (Real.exp_le_one_iff.2 hu) (hJd z l) (abs_nonneg _) zero_le_one
          _ = d := one_mul d
      have hyneg : ∀ l, morseSign i l = (-1 : ℝ) → |y l| ≤ r := fun l hl => by
        obtain ⟨k', hk'⟩ := joinCoords_apply_neg hin (σ _ z.1, σ _ z.2) hl
        rw [linFlow_apply, hl, neg_one_mul, abs_mul, Real.abs_exp, hexp,
          show J z l = σ i z.1 k' from hk']
        calc r / M * |σ i z.1 k'| ≤ r / M * M :=
              mul_le_mul_of_nonneg_left (hk k' (Finset.mem_univ k')) (div_pos hr0 hM).le
          _ = r := div_mul_cancel₀ r hM.ne'
      have hy : y ∈ coordBox r := fun l => (morseSign_eq_or i l).elim (hyneg l)
        fun h => (hypos l h).trans hdr.le
      have hfl : φ u (e z) = χ.symm y :=
        hlc.flow_symm hF hV (fun w hw => (hr hw).1) (hJr z) hy
      have hkl : morseSign i (⟨k, by omega⟩ : Fin n) = (-1 : ℝ) := by simp [morseSign]
      have hyk : |y ⟨k, by omega⟩| = r := by
        rw [linFlow_apply, hkl, neg_one_mul, abs_mul, Real.abs_exp, hexp]
        rw [show J z ⟨k, by omega⟩ = σ i z.1 k by simp [J, joinCoords]]
        exact div_mul_cancel₀ r hM.ne'
      have h1 := hform (-1) y ⟨k, by omega⟩ (Or.inr rfl) hkl
        (fun l hl => hypos l (by linarith)) hyk
      have h2 := (hmono (e z)).le_of_tendsto ((hgc.tendsto p).comp hz) u
      rw [hfl, hht y (hr hy).1] at h2
      nlinarith [pow_pos hr0 2]
    · intro hz
      have h := (hlc.tendsto_iff hF hV (d := -1) (Or.inr rfl) hr0 (fun w hw => (hr hw).1)
        (x := e z)).2 ⟨0, by rw [hflow0]; exact χ.map_target (hJt z),
          by rw [hflow0, ContinuousMap.coe_mk, Function.comp_apply, χ.right_inv (hJt z)]; exact hJr z,
          fun l hl => by
            rw [hflow0, ContinuousMap.coe_mk, Function.comp_apply, χ.right_inv (hJt z)]
            exact (hJneg z).2 hz l hl⟩
      simpa [comp_def] using h.comp tendsto_neg_atBot_atTop
  have hA := bandBelow_eq hband hg hG hF hba
  have hA' := bandBelow_eq hband hg hG hF (hba.trans haa')
  -- a point below `a'` is below `a` unless it comes from `p`
  have hmem : ∀ x ∈ bandBelow φ g O a',
      x ∈ bandBelow φ g O a ↔ ¬Tendsto (fun t => φ t x) atBot (𝓝 p) := fun x hx => by
    have hx' := hA' ▸ hx
    rw [hA]
    refine ⟨fun h => h.2 p ⟨hpO, hp, hpv.1.le⟩, fun h => ⟨hx'.1, fun q hq hl => ?_⟩⟩
    rcases lt_or_ge (g q) a' with hlt | hge
    · exact h (honly q hq.1 hq.2.1 ⟨hq.2.2, hlt.le⟩ ▸ hl)
    · exact hx'.2 q ⟨hq.1, hq.2.1, hge⟩ hl
  have hiff : ∀ z, e z ∈ bandBelow φ g O a ↔ z.1 ≠ 0 := fun z =>
    (hmem _ (hesub ⟨z, rfl⟩)).trans (hlim z).not
  have hinvB : ∀ s, ∀ x ∈ bandBelow φ g O s, ∀ t, φ t x ∈ bandBelow φ g O s := by
    rintro s x ⟨u, hu⟩ t
    exact ⟨u - t, by rwa [← hF.map_add, sub_add_cancel]⟩
  refine ⟨e, he, hesub, hiff, ?_⟩
  refine exists_homotopyEquiv_saturation hF
    ((isOpen_bandBelow hband hg hF a).union he.isOpen_range)
    (union_subset (fun x ⟨t, ht⟩ => ⟨t, ht.1, ht.2.trans haa'⟩) hesub) (hinvB a')
    (fun x hx => ?_) fun x hx => ?_
  · by_cases hxa : x ∈ bandBelow φ g O a
    · exact ⟨0, Or.inl (hinvB a x hxa 0)⟩
    have hlimx : Tendsto (fun t => φ t x) atBot (𝓝 p) := not_not.1 fun h => hxa ((hmem x hx).2 h)
    obtain ⟨t, hts, htb, htz⟩ := (hlc.tendsto_iff hF hV (d := -1) (Or.inr rfl)
      (r := d / 2) (half_pos hd0) (fun w hw => (hr fun l => (hw l).trans (by linarith)).1)
      (x := x)).1 (by simpa [comp_def] using hlimx.comp tendsto_neg_atTop_atBot)
    refine ⟨t, Or.inr ?_⟩
    obtain ⟨z, hz⟩ : χ (φ t x) ∈ range J := by
      set w := (joinCoords i hin).symm (χ (φ t x))
      have hw : ∀ k (v : Fin k → ℝ), ‖v‖ < d → v ∈ range (σ k) := fun k v hv =>
        ⟨Homeomorph.unitBall.symm ⟨d⁻¹ • v, mem_ball_zero_iff.2 (by
          rwa [norm_smul, norm_inv, Real.norm_of_nonneg hd0.le, inv_mul_lt_iff₀ hd0, mul_one])⟩,
          by simp [σ, smul_inv_smul₀ hd0.ne']⟩
      obtain ⟨v₁, h₁⟩ := hw _ w.1 (((pi_norm_le_iff_of_nonneg (x := w.1) (half_pos hd0).le).2
        fun k : Fin i => htb ⟨k, by omega⟩).trans_lt (half_lt_self hd0))
      obtain ⟨v₂, h₂⟩ := hw _ w.2 (((pi_norm_le_iff_of_nonneg (x := w.2) (half_pos hd0).le).2
        fun k : Fin (n - i) => htb ⟨i + k, by omega⟩).trans_lt (half_lt_self hd0))
      exact ⟨(v₁, v₂), by simp only [J, h₁, h₂, Prod.mk.eta, w, Homeomorph.apply_symm_apply]⟩
    exact ⟨z, by rw [ContinuousMap.coe_mk, Function.comp_apply, hz, χ.left_inv hts]⟩
  · by_cases hxa : x ∈ bandBelow φ g O a
    · exact ⟨fun t _ u _ v _ => Or.inl (hinvB a x hxa v)⟩
    refine ⟨fun t₁ ht₁ t₂ ht₂ v hv => Or.inr ?_⟩
    have hnot : ∀ t, φ t x ∉ bandBelow φ g O a := fun t h => hxa <| by
      simpa [hF.neg_apply] using hinvB a _ h (-t)
    obtain ⟨z₁, hz₁⟩ := ht₁.resolve_left (hnot t₁)
    obtain ⟨z₂, hz₂⟩ := ht₂.resolve_left (hnot t₂)
    have hz₁0 : z₁.1 = 0 := not_not.1 fun h => hnot t₁ (hz₁ ▸ (hiff z₁).2 h)
    have hneg : ∀ l, morseSign i l = (-1 : ℝ) → J z₁ l = 0 := (hJneg z₁).2 hz₁0
    have hzero : ∀ s l, morseSign i l = (-1 : ℝ) → linFlow i s (J z₁) l = 0 := fun s l hl => by
      rw [linFlow_apply, hneg l hl, mul_zero]
    set Δ := t₂ - t₁
    have hΔ : 0 ≤ Δ := sub_nonneg.2 (hv.1.trans hv.2)
    -- the orbit stays in the cube until the second time
    have hbox : linFlow i Δ (J z₁) ∈ coordBox r := by
      by_contra hn
      simp only [coordBox, mem_ofPred_eq, not_forall, not_le] at hn
      obtain ⟨l₁, hl₁⟩ := hn
      obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => |J z₁ l|)
        ⟨l₁, Finset.mem_univ l₁⟩
      set M := |J z₁ l|
      have hs1 : morseSign i l₁ = (1 : ℝ) := (morseSign_eq_or i l₁).resolve_left fun h => by
        rw [hzero Δ l₁ h, abs_zero] at hl₁; linarith
      rw [linFlow_apply, hs1, one_mul, abs_mul, Real.abs_exp] at hl₁
      have hM1 : |J z₁ l₁| ≤ M := hl l₁ (Finset.mem_univ _)
      have hM : 0 < M := lt_of_lt_of_le (pos_of_mul_pos_right (hr0.trans hl₁) (Real.exp_pos _).le) hM1
      have hl1 : morseSign i l = (1 : ℝ) := (morseSign_eq_or i l).resolve_left fun h =>
        hM.ne' (by simp [M, hneg l h])
      set u := Real.log (r / M)
      have hexp : Real.exp u = r / M := Real.exp_log (div_pos hr0 hM)
      have huΔ : u ≤ Δ := by
        rw [← Real.exp_le_exp, hexp, div_le_iff₀ hM]
        nlinarith [Real.exp_pos Δ]
      set y := linFlow i u (J z₁)
      have hy : y ∈ coordBox r := fun k => by
        rcases morseSign_eq_or i k with h | h
        · rw [hzero u k h, abs_zero]; exact hr0.le
        · rw [linFlow_apply, h, one_mul, abs_mul, Real.abs_exp, hexp]
          calc r / M * |J z₁ k| ≤ r / M * M :=
                mul_le_mul_of_nonneg_left (hl k (Finset.mem_univ _)) (div_pos hr0 hM).le
            _ = r := div_mul_cancel₀ r hM.ne'
      have h1 := hform 1 y l (Or.inl rfl) hl1 (fun k hk => by rw [hzero u k hk, abs_zero]; exact hd0.le)
        (by rw [linFlow_apply, hl1, one_mul, abs_mul, Real.abs_exp, hexp]
            exact div_mul_cancel₀ r hM.ne')
      have hfl : φ u (e z₁) = χ.symm y :=
        hlc.flow_symm hF hV (fun w hw => (hr hw).1) (hJr z₁) hy
      have h2 : g (φ u (e z₁)) ≤ g (φ Δ (e z₁)) := hmono (e z₁) huΔ
      rw [hfl, hht y (hr hy).1, hz₁, ← hF.map_add, sub_add_cancel, ← hz₂] at h2
      nlinarith [abs_le.1 (heb z₂), pow_pos hr0 2]
    have hfl := hlc.flow_symm hF hV (fun w hw => (hr hw).1) (hJr z₁) hbox
    have heq : linFlow i Δ (J z₁) = J z₂ := χ.symm.injOn (hr hbox).1 (hJt z₂) <| by
      rw [← hfl]
      show φ Δ (e z₁) = e z₂
      rw [hz₁, ← hF.map_add, sub_add_cancel, hz₂]
    set s := v - t₁
    have hsΔ : s ∈ uIcc 0 Δ :=
      mem_uIcc.2 (.inl ⟨sub_nonneg.2 hv.1, sub_le_sub_right hv.2 _⟩)
    obtain ⟨z, hz⟩ : linFlow i s (J z₁) ∈ range J := by
      set w := (joinCoords i hin).symm (linFlow i s (J z₁))
      have hlt : ∀ l, |linFlow i s (J z₁) l| < d := fun l => by
        have h1 : ∀ z, |J z l| < d := fun z => by
          by_cases hl : (l : ℕ) < i
          · simpa [J, joinCoords, hl] using (norm_le_pi_norm (σ i z.1) _).trans_lt (hσlt _ _)
          · simpa [J, joinCoords, hl] using
              (norm_le_pi_norm (σ (n - i) z.2) _).trans_lt (hσlt _ _)
        rcases morseSign_eq_or i l with h | h
        · rw [hzero s l h, abs_zero]; exact hd0
        · have h2 : |linFlow i s (J z₁) l| ≤ |linFlow i Δ (J z₁) l| := by
            simp only [linFlow_apply, h, one_mul, abs_mul, Real.abs_exp]
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.2 (sub_le_sub_right hv.2 _)) (abs_nonneg _)
          rw [heq] at h2
          exact h2.trans_lt (h1 z₂)
      have hw : ∀ k (v : Fin k → ℝ), (∀ a, |v a| < d) → v ∈ range (σ k) := fun k v hv =>
        ⟨Homeomorph.unitBall.symm ⟨d⁻¹ • v, mem_ball_zero_iff.2 (by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hd0.le, inv_mul_lt_iff₀ hd0, mul_one]
          exact (pi_norm_lt_iff hd0).2 hv)⟩, by simp [σ, smul_inv_smul₀ hd0.ne']⟩
      obtain ⟨v₁, h₁⟩ := hw _ w.1 fun k => hlt ⟨k, by omega⟩
      obtain ⟨v₂, h₂⟩ := hw _ w.2 fun k => hlt ⟨i + k, by omega⟩
      exact ⟨(v₁, v₂), by simp only [J, h₁, h₂, Prod.mk.eta, w, Homeomorph.apply_symm_apply]⟩
    refine ⟨z, ?_⟩
    rw [ContinuousMap.coe_mk, Function.comp_apply, hz, ← hlc.flow_symm hF hV (fun w hw => (hr hw).1)
      (hJr z₁) (linFlow_mem_coordBox (hJr z₁) hbox hsΔ)]
    show φ s (e z₁) = φ v x
    rw [hz₁, ← hF.map_add, sub_add_cancel]

variable (K : Type) [Field K]

/-- **Crossing one critical value in homology.** -/
theorem isHandleStep_bandBelow {a a' : ℝ} (hba : b < a) (haa' : a < a') {p : X} (hpO : p ∈ O)
    (hp : IsCriticalPoint (𝓡 n) g p) (hpv : g p ∈ Ioo a a')
    (honly : ∀ q ∈ O, IsCriticalPoint (𝓡 n) g q → g q ∈ Icc a a' → q = p) {i : ℕ}
    (hi : HasMorseIndex n g p i) (h : bandBelow φ g O a ⊆ bandBelow φ g O a') :
    IsHandleStep K i h := by
  obtain ⟨e, he, -, hmem, E, hE⟩ :=
    exists_crossing_tube hband hg hG hF hba haa' hpO hp hpv honly hi
  have hsub : bandBelow φ g O a ∪ range e ⊆ bandBelow φ g O a' := fun x hx => by
    have h' := (E ⟨x, hx⟩).2
    rwa [hE] at h' 
  refine (isHandleStep_of_tube (K := K) subset_union_left (isOpen_bandBelow hband hg hF a) e he
    subset_union_right hmem fun x hx => hx.1.resolve_left hx.2).trans_bijective hsub fun k => ?_
  have := quasiIso_singularChainMap_of_homotopyEquiv K
    (restrictPair (ContinuousMap.id X) (fun _ hx => hsub hx :
      MapsTo (ContinuousMap.id X) (bandBelow φ g O a ∪ range e) (bandBelow φ g O a'))) E
    fun x => Subtype.ext (hE x)
  exact (ConcreteCategory.isIso_iff_bijective _).1
    ((quasiIsoAt_iff_isIso_homologyMap (singularChainMap K
      (restrictPair (ContinuousMap.id X) (fun _ hx => hsub hx :
        MapsTo (ContinuousMap.id X) (bandBelow φ g O a ∪ range e) (bandBelow φ g O a')))) k).1
      inferInstance)

end FloerAnalysis

end
