/-
A layer of a plane web is carried onto its drawing.
-/
import Canon.Lemmas.Jordan.StarExchange
import Canon.Lemmas.Jordan.Sweep
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Skein.Spider.Drawing

/-!
# Carrying a layer onto its drawing

Between the real axis and the graph of a negative function let there be vertical strands and one
star. A homeomorphism of the plane that fixes the upper half plane carries this picture onto the
drawing of a layer, and what lies below the graph to below the layer.

## Main definitions

* `Skein.PlanarWebSignature.gap`: the open region of a layer that holds its piece.
* `Skein.PlanarWebSignature.pieceFoot`: the ends of the piece of a layer.

## Main results

* `Skein.PlanarWebSignature.exists_homeomorph_piece`
* `Skein.PlanarWebSignature.exists_homeomorph_layer`

This file contains lemmas and auxiliary definitions only.
-/

open Set Complex

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature}

/-- The ends of the piece of a layer, the lower ones first. -/
noncomputable def pieceFoot (x : S.Layer) : Fin x.2.1.dom.length ⊕ Fin x.2.1.cod.length → ℂ :=
  Sum.elim (fun i => x.1.length + (i : ℕ) - 2 * I) fun i => x.1.length + (i : ℕ)

/-- A convex function which is negative in the region of the piece of a layer. -/
noncomputable def gapFun (x : S.Layer) (z : ℂ) : ℝ :=
  max (max (-2 - z.im) z.im) (max (x.1.length - 1 - z.re) (z.re - x.1.length - x.2.1.cod.length +
    z.im / 2 * (x.2.1.dom.length - x.2.1.cod.length)))

/-- The open region of a layer between the strands beside its piece. -/
def gap (x : S.Layer) : Set ℂ :=
  {z | gapFun x z < 0}

theorem mem_gap {x : S.Layer} {z : ℂ} : z ∈ gap x ↔ -2 < z.im ∧ z.im < 0 ∧ x.1.length - 1 < z.re ∧
    z.re < x.1.length + x.2.1.cod.length +
      -z.im / 2 * (x.2.1.dom.length - x.2.1.cod.length) := by
  simp only [gap, gapFun, mem_ofPred_eq, max_lt_iff, and_assoc]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem convexOn_gapFun (x : S.Layer) : ConvexOn ℝ univ (gapFun x) := by
  have aff : ∀ α β γ : ℝ, ConvexOn ℝ univ fun z : ℂ => α * z.re + β * z.im + γ := fun α β γ =>
    ((α • reLm + β • imLm).convexOn convex_univ).add_const γ
  refine (((aff 0 (-1) (-2)).sup (aff 0 1 0)).sup ((aff (-1) 0 (x.1.length - 1)).sup
    (aff 1 ((x.2.1.dom.length - x.2.1.cod.length) / 2) (-x.1.length - x.2.1.cod.length)))).congr
    fun z _ => ?_
  simp only [gapFun, Pi.sup_apply, max_def]
  ring_nf

theorem continuous_gapFun (x : S.Layer) : Continuous (gapFun x) := by
  unfold gapFun
  fun_prop

theorem piecePoint_eq (x : S.Layer) : piecePoint x =
    ⟨x.1.length + (x.2.1.dom.length + x.2.1.cod.length - 1) / 2, -1⟩ := by
  rw [piecePoint, Complex.mk_eq_add_mul_I]
  push_cast
  ring

/-- The point of the piece lies in the region. -/
theorem piecePoint_mem_gap (x : S.Layer) : piecePoint x ∈ gap x := by
  have h : (0 : ℝ) ≤ x.2.1.dom.length := Nat.cast_nonneg _
  have h' : (0 : ℝ) ≤ x.2.1.cod.length := Nat.cast_nonneg _
  rw [mem_gap, piecePoint_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith

theorem pieceFoot_inl (x : S.Layer) (i : Fin x.2.1.dom.length) :
    pieceFoot x (.inl i) = ⟨x.1.length + (i : ℕ), -2⟩ := by
  rw [pieceFoot, Complex.mk_eq_add_mul_I]
  push_cast
  simp only [Sum.elim_inl]
  ring

theorem pieceFoot_inr (x : S.Layer) (i : Fin x.2.1.cod.length) :
    pieceFoot x (.inr i) = ⟨x.1.length + (i : ℕ), 0⟩ := by
  rw [pieceFoot, Complex.mk_eq_add_mul_I]
  push_cast
  simp only [Sum.elim_inr]
  ring

/-- The ends of the piece lie on the boundary of the region. -/
theorem gapFun_pieceFoot (x : S.Layer) (j) : gapFun x (pieceFoot x j) = 0 := by
  rcases j with i | i
  · have h : (i : ℝ) + 1 ≤ x.2.1.dom.length := by exact_mod_cast i.2
    have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [gapFun, pieceFoot_inl]
    simp only
    rw [max_eq_left (a := (-2 - -2 : ℝ)) (by norm_num), sub_self, max_eq_left]
    refine max_le ?_ ?_ <;> linarith
  · have h : (i : ℝ) + 1 ≤ x.2.1.cod.length := by exact_mod_cast i.2
    have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [gapFun, pieceFoot_inr]
    simp only
    rw [max_eq_right (a := (-2 - 0 : ℝ)) (by norm_num), max_eq_left]
    refine max_le ?_ ?_ <;> linarith

theorem pieceFoot_injective (x : S.Layer) : Function.Injective (pieceFoot x) := by
  rintro (i | i) (j | j) h
  · rw [pieceFoot_inl, pieceFoot_inl, Complex.mk.injEq] at h
    exact congrArg _ (Fin.ext (by exact_mod_cast add_left_cancel h.1))
  · rw [pieceFoot_inl, pieceFoot_inr, Complex.mk.injEq] at h
    exact absurd h.2 (by norm_num)
  · rw [pieceFoot_inl, pieceFoot_inr, Complex.mk.injEq] at h
    exact absurd h.2 (by norm_num)
  · rw [pieceFoot_inr, pieceFoot_inr, Complex.mk.injEq] at h
    exact congrArg _ (Fin.ext (by exact_mod_cast add_left_cancel h.1))

theorem isCompact_gapFun_le (x : S.Layer) : IsCompact {z | gapFun x z ≤ 0} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_gapFun x) continuous_const) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2
    ⟨x.1.length + x.2.1.cod.length + x.2.1.dom.length + 1 + 2, fun z hz => ?_⟩
  have h1 : (0 : ℝ) ≤ x.1.length := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ x.2.1.dom.length := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ x.2.1.cod.length := Nat.cast_nonneg _
  simp only [gapFun, mem_ofPred_eq, max_le_iff] at hz
  obtain ⟨⟨h4, h5⟩, h6, h7⟩ := hz
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add (abs_le.2 ⟨?_, ?_⟩)
    (abs_le.2 ⟨?_, ?_⟩))
  · linarith
  · nlinarith
  · linarith
  · linarith

/-- **Straightening the piece of a layer.** -/
theorem exists_homeomorph_piece {x : S.Layer} {c : ℂ}
    {b : Fin x.2.1.dom.length ⊕ Fin x.2.1.cod.length → Set ℂ} (hc : c ∈ gap x)
    (hb : ∀ j, Jordan.IsArc (b j) c (pieceFoot x j)) (hsub : ∀ j, b j ⊆ gap x ∪ {pieceFoot x j})
    (hd : ∀ i j, i ≠ j → b i ∩ b j = {c}) :
    ∃ ψ : ℂ ≃ₜ ℂ, (∀ z, z ∉ gap x → ψ z = z) ∧ ψ c = piecePoint x ∧
      ∀ j, ψ '' b j = segment ℝ (piecePoint x) (pieceFoot x j) := by
  have h0 := piecePoint_mem_gap x
  have hint : interior {z | gapFun x z ≤ 0} = gap x :=
    Jordan.interior_sublevel_of_convexOn (convexOn_gapFun x) (continuous_gapFun x) h0
  have hfr := Jordan.frontier_sublevel_of_convexOn (convexOn_gapFun x) (continuous_gapFun x) h0
  have hconv : Convex ℝ {z | gapFun x z ≤ 0} := by
    simpa using (convexOn_gapFun x).convex_le 0
  have hne : (interior {z | gapFun x z ≤ 0}).Nonempty := hint ▸ ⟨_, h0⟩
  have hJ := Jordan.isJordanCurve_frontier_of_convex hconv (isCompact_gapFun_le x) hne
  have hin : Jordan.inside (frontier {z | gapFun x z ≤ 0}) = gap x :=
    (Jordan.inside_frontier_of_convex hconv (isCompact_gapFun_le x) hne).trans hint
  have hq : ∀ j, pieceFoot x j ∈ frontier {z | gapFun x z ≤ 0} := fun j =>
    hfr ▸ gapFun_pieceFoot x j
  have hseg : ∀ j, segment ℝ (piecePoint x) (pieceFoot x j) ⊆ gap x ∪ {pieceFoot x j} := by
    intro j z hz
    rw [← insert_endpoints_openSegment] at hz
    rcases hz with rfl | rfl | hz
    · exact Or.inl h0
    · exact Or.inr rfl
    · refine Or.inl (hint ▸ hconv.openSegment_interior_closure_subset_interior (hint ▸ h0)
        (subset_closure (gapFun_pieceFoot x j).le) hz)
  have hne' : ∀ j, piecePoint x ≠ pieceFoot x j := fun j h => by
    have := gapFun_pieceFoot x j
    rw [← h] at this
    exact (show gapFun x (piecePoint x) < 0 from h0).ne this
  have hinter : ∀ i j, i ≠ j → segment ℝ (piecePoint x) (pieceFoot x i) ∩
      segment ℝ (piecePoint x) (pieceFoot x j) = {piecePoint x} := by
    intro i j hij
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
    rintro z ⟨hz, hz'⟩
    rw [segment_eq_image'] at hz hz'
    obtain ⟨t, ⟨ht, -⟩, rfl⟩ := hz
    obtain ⟨u, ⟨hu, -⟩, h⟩ := hz'
    have h1 : u • (pieceFoot x j - piecePoint x) = t • (pieceFoot x i - piecePoint x) :=
      add_left_cancel h
    suffices t = 0 by simp [this]
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    by_contra ht0
    have key : u = t → False := by
      rintro rfl
      exact hij (pieceFoot_injective x (sub_left_injective (smul_right_injective ℂ ht0 h1))).symm
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [pieceFoot_inl, pieceFoot_inr, piecePoint_eq, smul_im, sub_im, smul_eq_mul] at him
    · exact key (by linarith)
    · exact ht0 (by linarith)
    · exact ht0 (by linarith)
    · exact key (by linarith)
  obtain ⟨ψ, hψ, hψc, hψb⟩ := hJ.exists_homeomorph_star hq (pieceFoot_injective x) (hin ▸ hc) hb
    (fun j => hin ▸ hsub j) hd (hin ▸ h0) (fun j => Jordan.isArc_segment (hne' j))
    (fun j => hin ▸ hseg j) hinter
  exact ⟨ψ, fun z hz => hψ z (hin ▸ hz), hψc, hψb⟩

/-- The vertical strands beside the piece of a layer, between the graph of `g` and the real axis. -/
def strandsAbove (x : S.Layer) (g : ℝ → ℝ) : Set ℂ :=
  {z | (∃ i : ℕ, (i < x.1.length ∨ ∃ j < x.2.2.length, i = x.1.length + x.2.1.cod.length + j) ∧
    z.re = i) ∧ g z.re ≤ z.im ∧ z.im ≤ 0}

/-- **Carrying a layer onto its drawing.** -/
theorem exists_homeomorph_layer {x : S.Layer} {f g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ t, g t < 0) (hf : Continuous f) (hm : StrictMono f) (hs : Function.Surjective f)
    (hfl : ∀ t : ℝ, t ≤ x.1.length - 1 → f t = t)
    (hfr : ∀ t : ℝ, x.1.length + x.2.1.cod.length ≤ t →
      f t = t + (x.2.1.dom.length - x.2.1.cod.length))
    {c : ℂ} (hc : (x.1.length - 1 < c.re ∧ c.re < x.1.length + x.2.1.cod.length) ∧
      g c.re < c.im ∧ c.im < 0) {q : Fin x.2.1.dom.length ⊕ Fin x.2.1.cod.length → ℂ}
    {b : Fin x.2.1.dom.length ⊕ Fin x.2.1.cod.length → Set ℂ}
    (hql : ∀ i, (q (.inl i)).im = g (q (.inl i)).re ∧ f (q (.inl i)).re = x.1.length + (i : ℕ))
    (hqr : ∀ i, q (.inr i) = ⟨x.1.length + (i : ℕ), 0⟩) (hb : ∀ j, Jordan.IsArc (b j) c (q j))
    (hsub : ∀ j, ∀ z ∈ b j, z ≠ q j → (x.1.length - 1 < z.re ∧
      z.re < x.1.length + x.2.1.cod.length) ∧ g z.re < z.im ∧ z.im < 0)
    (hd : ∀ i j, i ≠ j → b i ∩ b j = {c}) :
    ∃ Ψ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → Ψ z = z) ∧ (∀ t y, y ≤ 0 → Ψ ⟨t, g t + y⟩ = ⟨f t, y - 2⟩) ∧
      Ψ c = piecePoint x ∧ Ψ '' ((⋃ j, b j) ∪ strandsAbove x g ∪ {c}) = drawLayer x := by
  obtain ⟨Φ, hΦ0, hΦ, hΦ2⟩ := Jordan.exists_homeomorph_sweep hg hg0 hf hm hs
  have hΦq : ∀ j, Φ (q j) = pieceFoot x j := by
    rintro (i | i)
    · have h := hΦ2 (q (.inl i)).re 0 le_rfl
      rw [add_zero, ← (hql i).1, (hql i).2, zero_sub] at h
      rw [pieceFoot_inl, ← h]
    · rw [hΦ0 _ (by rw [hqr]), hqr, pieceFoot_inr]
  -- the part above the graph, by the ratio of the heights
  have hratio : ∀ z : ℂ, g z.re < z.im → z.im < 0 → ∃ t, 0 < t ∧ t < 1 ∧ z = ⟨z.re, t * g z.re⟩ :=
    fun z h1 h2 => ⟨z.im / g z.re, div_pos_of_neg_of_neg h2 (hg0 _),
      (div_lt_one_of_neg (hg0 _)).2 h1, by rw [div_mul_cancel₀ _ (hg0 _).ne]⟩
  have hgap : ∀ z : ℂ, (x.1.length - 1 < z.re ∧ z.re < x.1.length + x.2.1.cod.length) ∧
      g z.re < z.im ∧ z.im < 0 → Φ z ∈ gap x := by
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨t, ht0, ht1, e⟩ := hratio z h3 h4
    rw [e, hΦ _ _ ht0.le ht1.le, mem_gap]
    have h5 := hm h1
    have h6 := hm h2
    rw [hfl _ le_rfl] at h5
    rw [hfr _ le_rfl] at h6
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only
    · linarith
    · linarith
    · nlinarith
    · nlinarith
  obtain ⟨ψ, hψ, hψc, hψb⟩ := exists_homeomorph_piece (b := fun j => Φ '' b j) (hgap c hc)
    (fun j => hΦq j ▸ (hb j).image Φ.continuous.continuousOn Φ.injective.injOn)
    (fun j => by
      rintro _ ⟨z, hz, rfl⟩
      by_cases hzq : z = q j
      · exact Or.inr (hzq ▸ hΦq j)
      · exact Or.inl (hgap z (hsub j z hz hzq)))
    fun i j hij => by rw [← image_inter Φ.injective, hd i j hij, image_singleton]
  refine ⟨Φ.trans ψ, fun z hz => ?_, fun t y hy => ?_, hψc, ?_⟩
  · rw [Homeomorph.trans_apply, hΦ0 z hz]
    exact hψ z fun h => (mem_gap.1 h).2.1.not_ge hz
  · rw [Homeomorph.trans_apply, hΦ2 t y hy]
    refine hψ _ fun h => ?_
    have := (mem_gap.1 h).1
    simp only at this
    linarith
  -- the strands beside the piece
  have hstrand : ∀ k : ℝ, Φ '' {z | z.re = k ∧ g k ≤ z.im ∧ z.im ≤ 0} =
      segment ℝ ⟨f k, -2⟩ ⟨k, 0⟩ := by
    intro k
    rw [segment_symm, segment_eq_image']
    ext w
    constructor
    · rintro ⟨z, ⟨rfl, h1, h2⟩, rfl⟩
      refine ⟨z.im / g z.re, ⟨div_nonneg_of_nonpos h2 (hg0 _).le, (div_le_one_of_neg (hg0 _)).2 h1⟩,
        ?_⟩
      have h := hΦ z.re (z.im / g z.re) (div_nonneg_of_nonpos h2 (hg0 _).le)
        ((div_le_one_of_neg (hg0 _)).2 h1)
      rw [div_mul_cancel₀ _ (hg0 _).ne] at h
      rw [show z = ⟨z.re, z.im⟩ from rfl, h]
      refine Complex.ext ?_ ?_ <;> simp <;> ring
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      refine ⟨⟨k, t * g k⟩, ⟨rfl, ?_, mul_nonpos_of_nonneg_of_nonpos h0 (hg0 k).le⟩, ?_⟩
      · simp only
        nlinarith [hg0 k]
      · rw [hΦ k t h0 h1]
        refine Complex.ext ?_ ?_ <;> simp <;> ring
  have hfix : ∀ A : Set ℂ, (∀ z ∈ A, z ∉ gap x) → ψ '' A = A := fun A hA => by
    rw [image_congr fun z hz => hψ z (hA z hz), image_id']
  have hl : ∀ i : ℕ, i < x.1.length → Φ.trans ψ '' {z | z.re = i ∧ g i ≤ z.im ∧ z.im ≤ 0} =
      segment ℝ ((i : ℂ) - 2 * I) i := by
    intro i hi
    have hi' : (i : ℝ) ≤ x.1.length - 1 := by
      have : (i : ℝ) + 1 ≤ x.1.length := by exact_mod_cast hi
      linarith
    have h1 : (i : ℂ) - 2 * I = ⟨f i, -2⟩ := by
      rw [hfl _ hi', Complex.mk_eq_add_mul_I]
      push_cast
      ring
    rw [show ⇑(Φ.trans ψ) = ψ ∘ Φ from rfl, image_comp, hstrand, h1]
    refine hfix _ fun z hz hzg => ?_
    rw [hfl _ hi'] at hz
    have h2 : z.re = i := by
      obtain ⟨u, v, -, -, huv, rfl⟩ := hz
      simp only [add_re, smul_re, smul_eq_mul]
      rw [← add_mul, huv, one_mul]
    linarith [(mem_gap.1 hzg).2.2.1]
  have hr : ∀ i : ℕ, Φ.trans ψ '' {z | z.re = (x.1.length + x.2.1.cod.length + i : ℝ) ∧
      g (x.1.length + x.2.1.cod.length + i) ≤ z.im ∧ z.im ≤ 0} =
      segment ℝ (x.1.length + x.2.1.dom.length + i - 2 * I : ℂ)
        (x.1.length + x.2.1.cod.length + i) := by
    intro i
    have hi' := hfr (x.1.length + x.2.1.cod.length + i) (by
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have h1 : (x.1.length + x.2.1.dom.length + i - 2 * I : ℂ) =
        ⟨f (x.1.length + x.2.1.cod.length + i), -2⟩ := by
      rw [hi', Complex.mk_eq_add_mul_I]
      push_cast
      ring
    have h2 : (x.1.length + x.2.1.cod.length + i : ℂ) =
        ⟨x.1.length + x.2.1.cod.length + i, 0⟩ := by
      rw [Complex.mk_eq_add_mul_I]
      push_cast
      ring
    rw [show ⇑(Φ.trans ψ) = ψ ∘ Φ from rfl, image_comp, hstrand, h1, h2]
    refine hfix _ fun z hz hzg => ?_
    rw [hi'] at hz
    have h3 := (mem_gap.1 hzg).2.2.2
    obtain ⟨u, v, -, -, huv, rfl⟩ := hz
    simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul] at h3
    obtain rfl : v = 1 - u := by linarith
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hstar : Φ.trans ψ '' (⋃ j, b j) = ⋃ j, segment ℝ (piecePoint x) (pieceFoot x j) := by
    rw [image_iUnion]
    exact iUnion_congr fun j => by
      rw [show ⇑(Φ.trans ψ) = ψ ∘ Φ from rfl, image_comp, hψb]
  have habove : strandsAbove x g =
      (⋃ i < x.1.length, {z : ℂ | z.re = (i : ℝ) ∧ g i ≤ z.im ∧ z.im ≤ 0}) ∪
      ⋃ i < x.2.2.length, {z : ℂ | z.re = (x.1.length + x.2.1.cod.length + i : ℝ) ∧
        g (x.1.length + x.2.1.cod.length + i) ≤ z.im ∧ z.im ≤ 0} := by
    ext z
    simp only [strandsAbove, mem_ofPred_eq, mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨i, hi | ⟨j, hj, rfl⟩, h⟩, h1, h2⟩
      · exact Or.inl ⟨i, hi, h, h ▸ h1, h2⟩
      · push_cast at h
        exact Or.inr ⟨j, hj, h, h ▸ h1, h2⟩
    · rintro (⟨i, hi, h, h1, h2⟩ | ⟨i, hi, h, h1, h2⟩)
      · exact ⟨⟨i, Or.inl hi, h⟩, h ▸ h1, h2⟩
      · exact ⟨⟨_, Or.inr ⟨i, hi, rfl⟩, by push_cast; exact h⟩, h ▸ h1, h2⟩
  have hpiece : (⋃ j, segment ℝ (piecePoint x) (pieceFoot x j)) =
      (⋃ i < x.2.1.dom.length, segment ℝ (x.1.length + i - 2 * I) (piecePoint x)) ∪
      ⋃ i < x.2.1.cod.length, segment ℝ (piecePoint x) (x.1.length + i) := by
    ext w
    simp only [mem_union, mem_iUnion, exists_prop, Sum.exists]
    refine or_congr ⟨fun ⟨i, hi⟩ => ⟨i, i.2, by rw [segment_symm]; exact hi⟩,
      fun ⟨i, h, hi⟩ => ⟨⟨i, h⟩, by rw [segment_symm]; exact hi⟩⟩
      ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, h, hi⟩ => ⟨⟨i, h⟩, hi⟩⟩
  rw [image_union, image_singleton, Homeomorph.trans_apply, hψc, image_union, hstar, habove,
    image_union, image_iUnion₂, image_iUnion₂, iUnion₂_congr hl, iUnion₂_congr fun i _ => hr i,
    drawLayer, union_assoc _ (⋃ i < x.2.1.dom.length, _), ← hpiece,
    union_comm (⋃ j, segment ℝ (piecePoint x) (pieceFoot x j))]

end Skein.PlanarWebSignature
