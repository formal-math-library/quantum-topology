import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedTangle
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy

/-!
# Traced tangles of equal braids

Outside the sector of the braid the tangle of a traced word depends only on the permutation. So a
diffeomorphism of the box of the braid, carried into the sector, acts on the traced tangle as on
the braid: words for one braid have traced tangles carried into each other. With all positions
open the traced tangle is straightened back to the braid.

## Main results

* `Canon.SlabTangle.exists_traced`: a diffeomorphism of the box of the braid carried to the sector;
* `Canon.SlabTangle.tracedCarries_of_ofWord_eq`
* `Canon.SlabTangle.exists_tracedPart_straighten`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Filter
open Real (smoothTransition)
open Canon.BraidWord (strand box)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {κ : Type*} {p n : ℕ}

/-- A map that fixes the complement of a set fixes the points of space that are not strictly
inside its bounds in one coordinate. -/
theorem eq_self_of_coord {D : V → V} (hc : Continuous D) {S : Set V} (h : ∀ x ∉ S, D x = x)
    (i : Fin 3) {a b : ℝ} (hS : ∀ x ∈ S, x i ∈ Icc a b) {y : V} (hy : y i ∉ Ioo a b) :
    D y = y := by
  refine (EqOn.closure (fun x hx => h x hx : EqOn D id Sᶜ) hc continuous_id) ?_
  have hd : Continuous fun t : ℝ => y + t • EuclideanSpace.single i (1 : ℝ) := by fun_prop
  have key : ∀ (l : Filter ℝ) [l.NeBot], l ≤ 𝓝 0 → (∀ᶠ t in l, y i + t ∉ Icc a b) →
      y ∈ closure Sᶜ := fun l _ hl hev =>
    mem_closure_of_tendsto ((hd.tendsto' 0 y (by simp)).mono_left hl) (hev.mono fun t ht hm => by
      exact ht (by simpa using hS _ hm))
  simp only [mem_Ioo, not_and_or, not_lt] at hy
  rcases hy with h | h
  · exact key (𝓝[<] 0) nhdsWithin_le_nhds
      (eventually_nhdsWithin_of_forall fun t (ht : t < 0) hm => by linarith [hm.1])
  · exact key (𝓝[>] 0) nhdsWithin_le_nhds
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) hm => by linarith [hm.2])

/-- The sector of the box of the braid lies in the box of the open positions. -/
theorem mapsTo_tracedChart (p n : ℕ) : MapsTo (tracedChart p) (slotBox n) (slotBox p) := by
  rintro x ⟨⟨h0, -⟩, h1, h2, h3⟩
  have hr0 := tracedRadius_pos (p := p) (x 0)
  have hr1 : tracedRadius p (x 0) ≤ (p : ℝ) + 1 / 2 :=
    ((strictAnti_tracedRadius p).antitone h0).trans_eq
      ((tracedRadius_of_le (Nat.cast_nonneg p)).trans (sub_zero _))
  have hden : (0 : ℝ) < 6 * ((p : ℝ) + 1) := by positivity
  have hc : |tracedRadius p (x 0) * ((x 2 - 1 / 2) / (6 * ((p : ℝ) + 1)))| ≤ 1 / 4 := by
    rw [abs_mul, abs_div, abs_of_pos hr0, abs_of_pos hden, mul_div_assoc', div_le_iff₀ hden]
    nlinarith [abs_le.2 (⟨by linarith, by linarith⟩ :
      -(3 / 2) ≤ x 2 - 1 / 2 ∧ x 2 - 1 / 2 ≤ 3 / 2), abs_nonneg (x 2 - 1 / 2)]
  rw [abs_le] at hc
  simp [tracedChart, slotBox, h1.1, h1.2]
  constructor <;> constructor <;> linarith [hc.1, hc.2]

/-- A diffeomorphism of the box of the braid is carried by the sector chart to one of the box of
the open positions that moves only points of the sector. -/
theorem exists_traced (p : ℕ) {D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V} (hD : ∀ x ∉ box n, D x = x) :
    ∃ Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x ∉ slotBox p, Φ x = x) ∧
      (∀ y, Φ (tracedChart p y) = tracedChart p (D y)) ∧
      ∀ x ∉ tracedChart p '' {v | v 2 ∈ Ioo (0 : ℝ) 1}, Φ x = x := by
  have hpos := isPositiveEmbedding_tracedChart p
  have hs : ∀ {F : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V}, (∀ x ∉ box n, F x = x) →
      ContDiff ℝ ∞ (extendById (tracedChart p) F) := fun {F} hF => by
    have h := contMDiff_extendById (I := 𝓡 3) (g := fun _ => (F : V → V)) hpos.2.1 hpos.1
      hpos.bijective_mfderiv (F.contMDiff.contDiff.comp contDiff_snd) (isCompact_slotBox n)
      (fun _ q hq => hF q fun hb => hq (box_subset_slotBox hb))
    exact (h.comp (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)).contDiff
  have hD' : ∀ x ∉ box n, D.symm x = x := fun x hx => symm_eq_self hD hx
  have hfix : ∀ {F : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V}, (∀ x ∉ box n, F x = x) →
      ∀ x ∉ tracedChart p '' {v | v 2 ∈ Ioo (0 : ℝ) 1}, extendById (tracedChart p) F x = x :=
    fun {F} hF x hx => by
    by_cases hr : x ∈ range (tracedChart p)
    · obtain ⟨y, rfl⟩ := hr
      rw [extendById_apply hpos.1.injective]
      exact congrArg _ (eq_self_of_coord F.continuous hF 2 (fun z hz => hz.2.2)
        fun h => hx ⟨y, h, rfl⟩)
    · exact extend_apply' _ _ _ hr
  have hinv : ∀ {F G : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V}, LeftInverse G F →
      (∀ x ∉ box n, F x = x) → (∀ x ∉ box n, G x = x) →
      LeftInverse (extendById (tracedChart p) G) (extendById (tracedChart p) F) :=
    fun {F G} hGF hF hG x => by
    by_cases hr : x ∈ range (tracedChart p)
    · obtain ⟨y, rfl⟩ := hr
      rw [extendById_apply hpos.1.injective, extendById_apply hpos.1.injective, hGF]
    · rw [show extendById (tracedChart p) F x = x from extend_apply' _ _ _ hr]
      exact extend_apply' _ _ _ hr
  refine ⟨
    { toFun := extendById (tracedChart p) D
      invFun := extendById (tracedChart p) D.symm
      left_inv := hinv D.symm_apply_apply hD hD'
      right_inv := hinv D.apply_symm_apply hD' hD
      contMDiff_toFun := (hs hD).contMDiff
      contMDiff_invFun := (hs hD').contMDiff }, fun x hx => ?_,
    extendById_apply hpos.1.injective _, hfix hD⟩
  show extendById (tracedChart p) D x = x
  refine extendById_of_notMem (g := fun _ : ℝ => (D : V → V)) hpos.1 (C := slotBox n)
    (fun _ q hq => hD q fun hb => hq (box_subset_slotBox hb)) (s := 0) fun h => hx ?_
  obtain ⟨y, hy, rfl⟩ := h
  exact mapsTo_tracedChart p n hy

/-- The parts of the traced tangle outside the sector, from the labels at the tops and at the
bottoms. -/
def tracedEnds (p n : ℕ) (f g : ℕ → κ) (s : Set κ) : Set V :=
  (⋃ (q : Fin n) (_ : (q : ℕ) < p ∧ f q ∈ s), upperLine p q) ∪
    (⋃ (q : Fin n) (_ : (q : ℕ) < p ∧ g q ∈ s), lowerLine p q) ∪
    ⋃ (q : Fin n) (_ : p ≤ (q : ℕ) ∧ f q ∈ s), returnLoop p q

/-- The traced tangle is the braid in the sector and what is outside it. -/
theorem tracedPart_eq (p : ℕ) (w : BraidWord n) (f : ℕ → κ) (s : Set κ) :
    tracedPart p w f s =
      tracedChart p '' (⋃ (q : Fin n) (_ : f q ∈ s), strand w q '' Icc (0 : ℝ) 1) ∪
      tracedEnds p n f (fun q => f (TracedBraid.strandPerm n (BraidGroup.ofWord w) q)) s := by
  rw [tracedPart, tracedEnds, image_iUnion₂, union_assoc, union_assoc, union_assoc]

/-- What is outside the sector does not meet its open band. -/
theorem notMem_of_mem_tracedEnds {f g : ℕ → κ} {s : Set κ} {x : V}
    (hx : x ∈ tracedEnds p n f g s) : x ∉ tracedChart p '' {v | v 2 ∈ Ioo (0 : ℝ) 1} := by
  have key : ∀ {q : ℕ} {z : ℝ} {y : V}, q < p → y 2 ∈ Ioo (0 : ℝ) 1 →
      tracedChart p y = !₂[(q : ℝ) + 1, 0, z] →
      tracedChart p !₂[(q : ℝ) + 1, 0, 0] 2 < z ∧ z < tracedChart p !₂[(q : ℝ) + 1, 0, 1] 2 :=
    fun {q z y} hq hy he => by
    have hq' : (q : ℝ) + 1 ≤ p := by exact_mod_cast hq
    have e0 := congrArg (fun v : V => v 0) he
    have e2 := congrArg (fun v : V => v 2) he
    simp [tracedChart] at e0 e2
    have er : tracedRadius p (y 0) = tracedRadius p ((q : ℝ) + 1) := by
      rw [tracedRadius_of_le hq']
      linarith
    rw [er] at e2
    have hr := tracedRadius_pos (p := p) ((q : ℝ) + 1)
    have hden : (0 : ℝ) < 6 * ((p : ℝ) + 1) := by positivity
    simp [tracedChart, ← e2]
    constructor
    · gcongr
      linarith [hy.1]
    · gcongr
      linarith [hy.2]
  rintro ⟨y, hy, rfl⟩
  simp only [tracedEnds, mem_union, mem_iUnion] at hx
  rcases hx with (⟨q, hq, z, hz, he⟩ | ⟨q, hq, z, hz, he⟩) | ⟨q, -, hl⟩
  · exact (key hq.1 hy he.symm).2.not_ge hz.1
  · exact (key hq.1 hy he.symm).1.not_ge hz.2
  · exact hl.2 (mem_image_of_mem _ hy)

/-- A map that fixes what is outside the sector carries the ends to themselves. -/
theorem image_tracedEnds {Φ : V → V}
    (hΦ : ∀ x ∉ tracedChart p '' {v | v 2 ∈ Ioo (0 : ℝ) 1}, Φ x = x) (f g : ℕ → κ) (s : Set κ) :
    Φ '' tracedEnds p n f g s = tracedEnds p n f g s :=
  (image_congr fun x hx => hΦ x (notMem_of_mem_tracedEnds hx)).trans (image_id' _)

/-- Labels that agree on the positions give one traced tangle. -/
theorem tracedPart_congr (w : BraidWord n) {f g : ℕ → κ} (h : ∀ x < n, f x = g x) (s : Set κ) :
    tracedPart p w f s = tracedPart p w g s := by
  have h' : ∀ q : Fin n, f q = g q := fun q => h q q.isLt
  have h'' : ∀ q : Fin n, f (TracedBraid.strandPerm n (BraidGroup.ofWord w) q) =
      g (TracedBraid.strandPerm n (BraidGroup.ofWord w) q) := fun q =>
    h _ (TracedBraid.strandPerm_lt _ q.isLt)
  simp only [tracedPart, h', h'']

/-- Labels that agree on the positions are carried into each other. -/
theorem tracedCarries_congr (w : BraidWord n) {f g : ℕ → κ} (h : ∀ x < n, f x = g x) :
    TracedCarries p w f w g :=
  ⟨Diffeomorph.refl _ _ _, fun _ _ => rfl, fun s => by
    simp [tracedPart_congr w h s]⟩

/-- Words for one braid have traced tangles carried into each other. -/
theorem tracedCarries_of_ofWord_eq {v w : BraidWord n}
    (h : BraidGroup.ofWord v = BraidGroup.ofWord w) (f : ℕ → κ) : TracedCarries p v f w f := by
  obtain ⟨D, hD, hDs⟩ := carries_of_ofWord_eq h
  obtain ⟨Φ, hout, hΦ, hfix⟩ := exists_traced p hD
  refine ⟨Φ, hout, fun s => ?_⟩
  rw [tracedPart_eq, tracedPart_eq, image_union, image_tracedEnds hfix, h]
  congr 1
  simp only [image_iUnion₂, image_image, hΦ, hDs]

/-! ### All positions open -/

/-- The weight of the two margins of the box. -/
private def margin (z : ℝ) : ℝ := smoothTransition (z - 1) + smoothTransition (-z)

private lemma margin_of_mem {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : margin z = 0 := by
  simp [margin, smoothTransition.zero_of_nonpos (show z - 1 ≤ 0 by linarith [hz.2]),
    smoothTransition.zero_of_nonpos (show -z ≤ 0 by linarith [hz.1])]

private lemma margin_of_notMem {z : ℝ} (hz : z ∉ Ioo (-1 : ℝ) 2) : margin z = 1 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hz
  rcases hz with h | h
  · simp [margin, smoothTransition.zero_of_nonpos (show z - 1 ≤ 0 by linarith),
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -z by linarith)]
  · simp [margin, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ z - 1 by linarith),
      smoothTransition.zero_of_nonpos (show -z ≤ 0 by linarith)]

private lemma margin_mem (z : ℝ) : margin z ∈ Icc (0 : ℝ) 1 := by
  refine ⟨add_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _), ?_⟩
  rcases le_or_gt z (1 / 2) with h | h
  · rw [margin, smoothTransition.zero_of_nonpos (show z - 1 ≤ 0 by linarith), zero_add]
    exact smoothTransition.le_one _
  · rw [margin, smoothTransition.zero_of_nonpos (show -z ≤ 0 by linarith), add_zero]
    exact smoothTransition.le_one _

private lemma contDiff_margin : ContDiff ℝ ∞ margin :=
  (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).add
    (smoothTransition.contDiff.comp contDiff_id.neg)

/-- Height squeezed by the factor `a` about the middle, fully on `[0, 1]` and not off `[-1, 2]`. -/
private def squeeze (a z : ℝ) : ℝ := 1 / 2 + (z - 1 / 2) * (a + (1 - a) * margin z)

private lemma squeeze_deriv_pos {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (z : ℝ) :
    0 < deriv (squeeze a) z := by
  have hd : ∀ t, HasDerivAt smoothTransition (deriv smoothTransition t) t := fun t =>
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt
  have hm : HasDerivAt margin (deriv smoothTransition (z - 1) - deriv smoothTransition (-z)) z := by
    have h1 : HasDerivAt (fun t => smoothTransition (t - 1)) (deriv smoothTransition (z - 1)) z :=
      (hd _).comp z ((hasDerivAt_id z).sub_const 1) |>.congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun t => smoothTransition (-t)) (-deriv smoothTransition (-z)) z :=
      (hd _).comp z (hasDerivAt_id z).neg |>.congr_deriv (by simp)
    exact (h1.add h2).congr_deriv (by ring)
  have h : HasDerivAt (squeeze a) (1 * (a + (1 - a) * margin z) + (z - 1 / 2) *
      ((1 - a) * (deriv smoothTransition (z - 1) - deriv smoothTransition (-z)))) z :=
    (((hasDerivAt_id z).sub_const (1 / 2)).mul ((hm.const_mul (1 - a)).const_add a)).const_add _
  rw [h.deriv]
  have hnn : ∀ t, 0 ≤ deriv smoothTransition t := fun t => smoothTransition.monotone.deriv_nonneg
  have hzero : ∀ t : ℝ, t < 0 → deriv smoothTransition t = 0 := fun t ht => by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
      ((Iio_mem_nhds ht : _) |> fun hn => Filter.eventually_of_mem hn
        fun y hy => smoothTransition.zero_of_nonpos (le_of_lt hy))]
    exact deriv_const _ _
  have key : 0 ≤ (z - 1 / 2) * (deriv smoothTransition (z - 1) - deriv smoothTransition (-z)) := by
    rcases le_or_gt z (1 / 2) with h | h
    · rw [hzero (z - 1) (by linarith)]
      nlinarith [hnn (-z)]
    · rw [hzero (-z) (by linarith)]
      nlinarith [hnn (z - 1)]
  nlinarith [mul_nonneg (sub_nonneg.2 ha.2) key,
    mul_nonneg (sub_nonneg.2 ha.2) (margin_mem z).1, ha.1]

/-- With all positions open the traced tangle is the braid, after straightening. -/
theorem exists_tracedPart_straighten (w : BraidWord n) :
    ∃ Ψ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x ∉ slotBox n, Ψ x = x) ∧
      ∀ (f : ℕ → κ) (s : Set κ),
        Ψ '' tracedPart n w f s = ⋃ (q : Fin n) (_ : f q ∈ s), strand w q '' Icc (-1) 2 := by
  set D : ℝ := 6 * ((n : ℝ) + 1) with hD
  have hD0 : 0 < D := by positivity
  set χ : V → ℝ := fun v =>
    smoothTransition (2 * v 0) * smoothTransition (2 * ((n : ℝ) + 1 - v 0)) *
    (smoothTransition (2 * (v 1 + 1)) * smoothTransition (2 * (1 - v 1)))
  set a : V → ℝ := fun v => 1 - χ v * (1 - tracedRadius n (v 0) / D)
  set G : V → V := fun v => !₂[v 0, v 1, squeeze (a v) (v 2)]
  have hχI : ∀ v, χ v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨mul_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
      (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)),
    mul_le_one₀ (mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _))
      (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
      (mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _))⟩
  have hout : ∀ v : V, v 0 ∉ Icc (0 : ℝ) (n + 1) ∨ v 1 ∉ Icc (-1 : ℝ) 1 → a v = 1 := fun v hv => by
    simp only [mem_Icc, not_and_or, not_le] at hv
    have hχ : χ v = 0 := by
      rcases hv with (h | h) | (h | h)
      · simp [χ, smoothTransition.zero_of_nonpos (show 2 * v 0 ≤ 0 by linarith)]
      · simp [χ, smoothTransition.zero_of_nonpos
          (show 2 * ((n : ℝ) + 1 - v 0) ≤ 0 by linarith)]
      · simp [χ, smoothTransition.zero_of_nonpos (show 2 * (v 1 + 1) ≤ 0 by linarith)]
      · simp [χ, smoothTransition.zero_of_nonpos (show 2 * (1 - v 1) ≤ 0 by linarith)]
    simp [a, hχ]
  have haI : ∀ v, a v ∈ Ioc (0 : ℝ) 1 := fun v => by
    rcases em (v 0 ∈ Icc (0 : ℝ) (n + 1)) with h | h
    · have hr0 := tracedRadius_pos (p := n) (v 0)
      have hr : tracedRadius n (v 0) < D := by
        have h0 : tracedRadius n (v 0) ≤ (n : ℝ) + 1 / 2 :=
          ((strictAnti_tracedRadius n).antitone h.1).trans_eq
            ((tracedRadius_of_le (Nat.cast_nonneg n)).trans (sub_zero _))
        rw [hD]
        linarith
      have h1 : tracedRadius n (v 0) / D < 1 := (div_lt_one hD0).2 hr
      have h2 : 0 < tracedRadius n (v 0) / D := div_pos hr0 hD0
      obtain ⟨c0, c1⟩ := hχI v
      refine ⟨?_, ?_⟩
      · show 0 < 1 - χ v * (1 - tracedRadius n (v 0) / D)
        nlinarith
      · show 1 - χ v * (1 - tracedRadius n (v 0) / D) ≤ 1
        nlinarith
    · rw [hout v (.inl h)]
      exact ⟨one_pos, le_rfl⟩
  have hGfix : ∀ v ∉ slotBox n, G v = v := fun v hv => by
    have e : squeeze (a v) (v 2) = v 2 := by
      rcases em (v 2 ∈ Icc (-1 : ℝ) 2) with h | h
      · rw [hout v (by
          by_contra hh
          simp only [not_or, not_not] at hh
          exact hv ⟨hh.1, hh.2, h⟩)]
        simp [squeeze]
      · rw [squeeze, margin_of_notMem fun h' => h (Ioo_subset_Icc_self h')]
        ring
    ext i
    fin_cases i <;> simp [G, e]
  have hGs : ContDiff ℝ ∞ G := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : V => v i := fun i => by fun_prop
    have hσ : ∀ {u : V → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ fun v => smoothTransition (u v) :=
      fun hu => smoothTransition.contDiff.comp hu
    have hχ : ContDiff ℝ ∞ χ :=
      ((hσ (contDiff_const.mul (hc 0))).mul
        (hσ (contDiff_const.mul (contDiff_const.sub (hc 0))))).mul
        ((hσ (contDiff_const.mul ((hc 1).add contDiff_const))).mul
          (hσ (contDiff_const.mul (contDiff_const.sub (hc 1)))))
    have ha : ContDiff ℝ ∞ a := contDiff_const.sub
      (hχ.mul (contDiff_const.sub (((contDiff_tracedRadius n).comp (hc 0)).div_const D)))
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · simpa [G] using hc 0
    · simpa [G] using hc 1
    · simpa [G, squeeze] using contDiff_const.add (((hc 2).sub contDiff_const).mul
        (ha.add ((contDiff_const.sub ha).mul (contDiff_margin.comp (hc 2)))))
  have hax : ∀ (v : V) z, a !₂[v 0, v 1, z] = a v := fun v z => by simp [a, χ]
  have hmono : ∀ v, StrictMono (squeeze (a v)) := fun v =>
    strictMono_of_deriv_pos (squeeze_deriv_pos (haI v))
  have hinj : Injective G := fun x y h => by
    have e0 := congrArg (fun v : V => v 0) h
    have e1 := congrArg (fun v : V => v 1) h
    have e2 := congrArg (fun v : V => v 2) h
    simp [G] at e0 e1 e2
    have e2' : x 2 = y 2 := (hmono x).injective (by
      rw [e2]
      simp [a, χ, e0, e1])
    ext i
    fin_cases i <;> assumption
  have hsurj : Surjective G := fun y => by
    by_cases hy : y 2 ∈ Icc (-1 : ℝ) 2
    · have hc : Continuous (squeeze (a y)) := by
        have := contDiff_margin.continuous
        unfold squeeze
        fun_prop
      have hend : ∀ z ∈ ({-1, 2} : Set ℝ), squeeze (a y) z = z := fun z hz => by
        rw [squeeze, margin_of_notMem (by rcases hz with rfl | rfl <;> simp)]
        ring
      obtain ⟨z, -, hz⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 2 by norm_num) hc.continuousOn
        (show y 2 ∈ Icc _ _ by rw [hend _ (by simp), hend _ (by simp)]; exact hy)
      refine ⟨!₂[y 0, y 1, z], ?_⟩
      ext i
      fin_cases i <;> simp [G, hax, hz]
    · exact ⟨y, hGfix y fun h => hy h.2.2⟩
  have hd : ∀ x, Injective (fderiv ℝ G x) := fun x =>
    (injective_iff_map_eq_zero _).2 fun v hv => by
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hco : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => G (x + t • v) i) 0 0 := fun i => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0
        (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => x + t • v) 0
          (by simpa using ((hGs.differentiable (by simp)) x).hasFDerivAt) hline)
      rw [hv, map_zero] at this
      exact this
    have hlin : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (x + t • v) i) (v i) 0 := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hline
    have h0 : v 0 = 0 := (hlin 0).unique (by simpa [G] using hco 0)
    have h1 : v 1 = 0 := (hlin 1).unique (by simpa [G] using hco 1)
    have hsd : Differentiable ℝ (squeeze (a x)) := by
      refine ((contDiff_const.add ((contDiff_id.sub contDiff_const).mul (contDiff_const.add
        (contDiff_const.mul contDiff_margin))) : ContDiff ℝ ∞ (squeeze (a x)))).differentiable
        (by simp)
    have h2 : deriv (squeeze (a x)) (x 2) * v 2 = 0 := by
      have e : (fun t : ℝ => G (x + t • v) 2) = squeeze (a x) ∘ fun t : ℝ => (x + t • v) 2 :=
        funext fun t => by simp [G, a, χ, h0, h1]
      have h := hco 2
      rw [e] at h
      refine (HasDerivAt.unique (HasDerivAt.comp (h := fun t : ℝ => (x + t • v) 2) 0 ?_ (hlin 2))
        h)
      simpa using (hsd (x 2)).hasDerivAt
    have h2' : v 2 = 0 := (mul_eq_zero.1 h2).resolve_left (squeeze_deriv_pos (haI x) _).ne'
    ext i
    fin_cases i <;> assumption
  obtain ⟨Θ, hΘ⟩ := exists_diffeomorph_of_bijective hGs ⟨hinj, hsurj⟩ hd
  have hΘfix : ∀ v ∉ slotBox n, Θ v = v := fun v hv => (congrFun hΘ v).trans (hGfix v hv)
  refine ⟨Θ.symm, fun v hv => symm_eq_self hΘfix hv, fun f s => ?_⟩
  -- it is enough to squeeze the braid onto the traced tangle
  suffices hG : G '' (⋃ (q : Fin n) (_ : f q ∈ s), strand w q '' Icc (-1 : ℝ) 2) =
      tracedPart n w f s by
    rw [← hG, ← hΘ, image_image]
    simp
  have hone : ∀ v : V, v 0 ∈ Icc (1 : ℝ) n → v 1 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) →
      a v = tracedRadius n (v 0) / D := fun v h0 h1 => by
    simp only [a, χ]
    rw [smoothTransition.one_of_one_le (show 1 ≤ 2 * v 0 by linarith [h0.1]),
      smoothTransition.one_of_one_le (show 1 ≤ 2 * ((n : ℝ) + 1 - v 0) by linarith [h0.2]),
      smoothTransition.one_of_one_le (show 1 ≤ 2 * (v 1 + 1) by linarith [h1.1]),
      smoothTransition.one_of_one_le (show 1 ≤ 2 * (1 - v 1) by linarith [h1.2])]
    ring
  have hpoint : ∀ (i : Fin n) z, G !₂[(i : ℝ) + 1, 0, z] =
      !₂[(i : ℝ) + 1, 0, squeeze (tracedRadius n ((i : ℝ) + 1) / D) z] := fun i z => by
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have ha : a !₂[(i : ℝ) + 1, 0, z] = tracedRadius n ((i : ℝ) + 1) / D := by
      rw [hone _ (by simp [hi]) (by simp)]
      simp
    ext j
    fin_cases j <;> simp [G, ha]
  have htop : ∀ (i : Fin n), ∀ b ∈ ({0, 1} : Set ℝ),
      squeeze (tracedRadius n ((i : ℝ) + 1) / D) b = tracedChart n !₂[(i : ℝ) + 1, 0, b] 2 :=
    fun i b hb => by
    rw [squeeze, margin_of_mem (by rcases hb with rfl | rfl <;> norm_num)]
    simp [tracedChart, D]
    ring
  have hseg : ∀ (i : Fin n) {l u : ℝ}, l ≤ u →
      G '' ((fun z : ℝ => !₂[(i : ℝ) + 1, 0, z]) '' Icc l u) = (fun z : ℝ => !₂[(i : ℝ) + 1, 0, z])
        '' Icc (squeeze (tracedRadius n ((i : ℝ) + 1) / D) l)
          (squeeze (tracedRadius n ((i : ℝ) + 1) / D) u) := fun i l u hlu => by
    set c := tracedRadius n ((i : ℝ) + 1) / D
    have hc : Continuous (squeeze c) := by
      have := contDiff_margin.continuous
      unfold squeeze
      fun_prop
    have hm : StrictMono (squeeze c) := by
      refine strictMono_of_deriv_pos (squeeze_deriv_pos ⟨div_pos (tracedRadius_pos _) hD0, ?_⟩)
      have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      rw [div_le_one hD0, tracedRadius_of_le hi, hD]
      linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ _), (Nat.cast_nonneg n : (0 : ℝ) ≤ _)]
    rw [← hc.continuousOn.image_Icc_of_monotoneOn hlu (hm.monotone.monotoneOn _)]
    simp only [image_image, hpoint]
    rfl
  have hend : ∀ c z, z ∉ Ioo (-1 : ℝ) 2 → squeeze c z = z := fun c z hz => by
    rw [squeeze, margin_of_notMem hz]
    ring
  have hup : ∀ i : Fin n, G '' ((fun z : ℝ => !₂[(i : ℝ) + 1, 0, z]) '' Icc 1 2) =
      upperLine n i := fun i => by
    rw [hseg i (by norm_num), htop i 1 (by simp), hend _ 2 (by simp)]
    rfl
  have hlow : ∀ i : Fin n, G '' ((fun z : ℝ => !₂[(i : ℝ) + 1, 0, z]) '' Icc (-1) 0) =
      lowerLine n i := fun i => by
    rw [hseg i (by norm_num), htop i 0 (by simp), hend _ (-1) (by simp)]
    rfl
  have hmid : ∀ (q : Fin n), ∀ z ∈ Icc (0 : ℝ) 1, G (strand w q z) = tracedChart n (strand w q z) :=
    fun q z hz => by
    obtain ⟨⟨hx1, hx2⟩, hy⟩ := BraidWord.strand_mem_box w q (w.length * (1 - z))
    rw [abs_le] at hy
    have ha : a (strand w q z) = tracedRadius n (strand w q z 0) / D :=
      hone _ (by simpa [strand] using And.intro hx1 hx2)
        (by simpa [strand] using And.intro hy.1 hy.2)
    ext j
    fin_cases j
    · simp [G, tracedChart, strand, tracedRadius_of_le hx2]
    · simp [G, tracedChart]
    · show G (strand w q z) 2 = _
      rw [show G (strand w q z) 2 = squeeze (a (strand w q z)) z by simp [G, BraidWord.strand_two],
        squeeze, ha, margin_of_mem hz]
      simp [tracedChart, D, BraidWord.strand_two]
      ring
  have habove : ∀ q : Fin n, strand w q '' Icc (1 : ℝ) 2 =
      (fun z : ℝ => !₂[(q : ℝ) + 1, 0, z]) '' Icc 1 2 := fun q => by
    refine image_congr fun z hz => ?_
    have hd : (w.length : ℝ) * (1 - z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith [hz.1])
    simp [strand, BraidWord.strandX_above w q hd, BraidWord.strandY_above w q hd]
  have hbelow : ∀ q : Fin n, strand w q '' Icc (-1 : ℝ) 0 =
      (fun z : ℝ => !₂[((bottomPerm w q : Fin n) : ℝ) + 1, 0, z]) '' Icc (-1) 0 := fun q => by
    refine image_congr fun z hz => ?_
    have hd : (w.length : ℝ) ≤ w.length * (1 - z) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [hz.2])
    simp [strand, (coord_below w q hd).1, (coord_below w q hd).2]
  have hperm : ∀ i : Fin n, TracedBraid.strandPerm n (BraidGroup.ofWord w) i =
      ((bottomPerm w).symm i : Fin n) := fun i => by
    rw [TracedBraid.strandPerm_apply _ i.isLt]
    simp [bottomPerm, Equiv.Perm.inv_def]
  have hsplit : ∀ q : Fin n, G '' (strand w q '' Icc (-1 : ℝ) 2) =
      lowerLine n (bottomPerm w q) ∪ tracedChart n '' (strand w q '' Icc 0 1) ∪ upperLine n q :=
    fun q => by
    rw [← Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num),
      ← Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 0 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)]
    simp only [image_union]
    rw [habove, hbelow, hup, hlow, image_image G (strand w q),
      image_image (tracedChart n) (strand w q)]
    congr 2
    exact image_congr fun z hz => hmid q z hz
  rw [image_iUnion₂, iUnion₂_congr fun q _ => hsplit q]
  ext x
  simp only [mem_tracedPart, mem_iUnion, mem_union, exists_prop]
  constructor
  · rintro ⟨q, hq, (h | h) | h⟩
    · refine Or.inr (Or.inr (Or.inl ⟨bottomPerm w q, ⟨(bottomPerm w q).isLt, ?_⟩, h⟩))
      rw [hperm, Equiv.symm_apply_apply]
      exact hq
    · exact Or.inl ⟨q, hq, h⟩
    · exact Or.inr (Or.inl ⟨q, ⟨q.isLt, hq⟩, h⟩)
  · rintro (⟨q, hq, h⟩ | ⟨q, ⟨-, hq⟩, h⟩ | ⟨q, ⟨-, hq⟩, h⟩ | ⟨q, ⟨hq, -⟩, -⟩)
    · exact ⟨q, hq, Or.inl (Or.inr h)⟩
    · exact ⟨q, hq, Or.inr h⟩
    · refine ⟨(bottomPerm w).symm q, ?_, Or.inl (Or.inl ?_)⟩
      · rw [hperm] at hq
        exact hq
      · rwa [Equiv.apply_symm_apply]
    · exact absurd q.isLt (not_lt.2 hq)

end Canon.SlabTangle
