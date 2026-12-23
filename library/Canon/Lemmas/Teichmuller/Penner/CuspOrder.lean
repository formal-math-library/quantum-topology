/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FareySet.AngleOrder
import Canon.Lemmas.FareySet.CornerInduction
import Canon.Lemmas.FareySet.OrderForced
import Canon.Lemmas.QuantumTrace.Bridge.Transport
import Canon.Lemmas.Teichmuller.DevelopedFaces
import Canon.Lemmas.Teichmuller.Penner.EdgeLift
import Canon.Lemmas.Teichmuller.Penner.Horocycle
import Canon.Lemmas.Topology.DiscInterlaced
import Mathlib.Topology.Order.ExtendFrom

/-!
# The cyclic order of the cusps at infinity

Let the universal cover of a triangulation on a Farey set be identified with the upper half-plane,
every cusp running into the horoballs of a vector.  The centres of these vectors are in the cyclic
order of the cusps, all of them, or all in the opposite one.  Indeed two lifts of edges are
disjoint, so their ends at infinity do not interlace; hence two adjacent lifted triangles are
turned the same way, and the corners determine the cyclic order.

## Main definitions and statements

* `Teichmuller.horoCayley`, `Teichmuller.horoCentre`: the disc picture.
* `Teichmuller.vecDet3_sbtw_pos_or_neg`: the order is kept or reversed.
-/

open UpperHalfPlane Topology Filter Set FareySet FareySet.IdealTriangulation
open scoped ComplexConjugate unitInterval

noncomputable section

namespace Teichmuller

/-- The Cayley image in the unit disc of a point of the upper half-plane. -/
def horoCayley (z : ℍ) : ℂ :=
  ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)

/-- The point of the unit circle at the centre of the horocycle of a vector. -/
def horoCentre (w : ℝ × ℝ) : ℂ :=
  ((w.1 : ℂ) - w.2 * Complex.I) / ((w.1 : ℂ) + w.2 * Complex.I)

/-- The number of a non-zero vector does not vanish. -/
theorem ofReal_add_ofReal_mul_I_ne_zero {w : ℝ × ℝ} (hw : w ≠ 0) :
    (w.1 : ℂ) + w.2 * Complex.I ≠ 0 := fun h =>
  hw (Prod.ext (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h))

/-- The square length of a non-zero vector is positive. -/
theorem sq_add_sq_pos {w : ℝ × ℝ} (hw : w ≠ 0) : 0 < w.1 ^ 2 + w.2 ^ 2 := by
  rw [← Complex.normSq_add_mul_I]
  exact Complex.normSq_pos.2 (ofReal_add_ofReal_mul_I_ne_zero hw)

/-- The number `z + i` does not vanish. -/
theorem coe_add_I_ne_zero (z : ℍ) : (z : ℂ) + Complex.I ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  simp only [Complex.add_im, coe_im, Complex.I_im, Complex.zero_im] at h1
  linarith [z.im_pos]

/-- The centre lies on the unit circle. -/
theorem norm_horoCentre {w : ℝ × ℝ} (hw : w ≠ 0) : ‖horoCentre w‖ = 1 := by
  have h : ((w.1 : ℂ) - w.2 * Complex.I) = conj ((w.1 : ℂ) + w.2 * Complex.I) := by
    simp [sub_eq_add_neg]
  rw [horoCentre, h, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.2 (ofReal_add_ofReal_mul_I_ne_zero hw))]

/-- The Cayley image lies in the open disc. -/
theorem norm_horoCayley_lt_one (z : ℍ) : ‖horoCayley z‖ < 1 := by
  rw [horoCayley, norm_div, div_lt_one (norm_pos_iff.2 (coe_add_I_ne_zero z))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, coe_re, coe_im, Complex.I_re, Complex.I_im]
  nlinarith [z.im_pos]

/-- The Cayley map is continuous. -/
theorem continuous_horoCayley : Continuous horoCayley :=
  (continuous_coe.sub continuous_const).div (continuous_coe.add continuous_const)
    coe_add_I_ne_zero

/-- The Cayley image is close to the centre where the height is small. -/
theorem normSq_horoCayley_sub_le (z : ℍ) {w : ℝ × ℝ} (hw : w ≠ 0) :
    Complex.normSq (horoCayley z - horoCentre w) ≤
      horoHeight z w / (w.1 ^ 2 + w.2 ^ 2) := by
  have hy := z.im_pos
  have hsq := sq_add_sq_pos hw
  have hden : 0 < z.re ^ 2 + (z.im + 1) ^ 2 := by positivity
  rw [horoCayley, horoCentre, div_sub_div _ _ (coe_add_I_ne_zero z)
    (ofReal_add_ofReal_mul_I_ne_zero hw), Complex.normSq_div, Complex.normSq_mul]
  simp only [horoHeight, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    coe_re, coe_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero,
    sub_self, zero_sub]
  rw [div_div, div_le_div_iff₀ (by nlinarith [mul_pos hden hsq]) (mul_pos hy hsq)]
  have h4 : 4 * z.im ≤ z.re ^ 2 + (z.im + 1) ^ 2 := by nlinarith [sq_nonneg (z.im - 1)]
  have hnum : 0 ≤ (w.1 - z.re * w.2) ^ 2 + (z.im * w.2) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hnum hsq.le)]

/-- Where the height tends to `0` the Cayley image tends to the centre. -/
theorem tendsto_horoCayley {α : Type*} {l : Filter α} {f : α → ℍ} {w : ℝ × ℝ} (hw : w ≠ 0)
    (h : Tendsto (fun a => horoHeight (f a) w) l (𝓝 0)) :
    Tendsto (fun a => horoCayley (f a)) l (𝓝 (horoCentre w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun a => Real.sqrt (horoHeight (f a) w / (w.1 ^ 2 + w.2 ^ 2))) l (𝓝 0) := by
    simpa using! (h.div_const (w.1 ^ 2 + w.2 ^ 2)).sqrt
  refine squeeze_zero (fun a => norm_nonneg _) (fun a => ?_) h1
  rw [Complex.norm_def]
  exact Real.sqrt_le_sqrt (normSq_horoCayley_sub_le (f a) hw)

/-- The orientation of the three centres is the sign of the three determinants. -/
theorem cross_horoCentre {U V W : ℝ × ℝ} (hU : U ≠ 0) (hV : V ≠ 0) (hW : W ≠ 0) :
    (conj (horoCentre V - horoCentre U) * (horoCentre W - horoCentre U)).im =
      4 * vecDet3 U V W /
        ((U.1 ^ 2 + U.2 ^ 2) * (V.1 ^ 2 + V.2 ^ 2) * (W.1 ^ 2 + W.2 ^ 2)) := by
  have key : ∀ A B : ℝ × ℝ, A ≠ 0 → B ≠ 0 → horoCentre B - horoCentre A =
      -2 * Complex.I * vecDet A B /
        (((A.1 : ℂ) + A.2 * Complex.I) * ((B.1 : ℂ) + B.2 * Complex.I)) := fun A B hA hB => by
    rw [horoCentre, horoCentre, div_sub_div _ _ (ofReal_add_ofReal_mul_I_ne_zero hB)
      (ofReal_add_ofReal_mul_I_ne_zero hA), mul_comm ((B.1 : ℂ) + B.2 * Complex.I)
      ((A.1 : ℂ) + A.2 * Complex.I)]
    congr 1
    simp only [vecDet]
    push_cast
    ring
  rw [key U V hU hV, key U W hU hW, ← Complex.normSq_add_mul_I, ← Complex.normSq_add_mul_I,
    ← Complex.normSq_add_mul_I]
  have hu := ofReal_add_ofReal_mul_I_ne_zero hU
  have hv := ofReal_add_ofReal_mul_I_ne_zero hV
  have hw := ofReal_add_ofReal_mul_I_ne_zero hW
  generalize hvV : (V.1 : ℂ) + V.2 * Complex.I = v at hv ⊢
  generalize hwW : (W.1 : ℂ) + W.2 * Complex.I = w at hw ⊢
  generalize (U.1 : ℂ) + U.2 * Complex.I = u at hu ⊢
  have e : conj (-2 * Complex.I * vecDet U V / (u * v)) * (-2 * Complex.I * vecDet U W / (u * w)) =
      ((4 * (vecDet U V * vecDet U W) /
        (Complex.normSq u * Complex.normSq v * Complex.normSq w) : ℝ) : ℂ) * (v * conj w) := by
    push_cast
    simp only [Complex.normSq_eq_conj_mul_self, map_div₀, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]
    have hu' : conj u ≠ 0 := (map_ne_zero _).2 hu
    have hv' : conj v ≠ 0 := (map_ne_zero _).2 hv
    have hw' : conj w ≠ 0 := (map_ne_zero _).2 hw
    field_simp
    rw [Complex.I_sq]
    ring
  rw [e, Complex.im_ofReal_mul]
  simp only [← hvV, ← hwW, vecDet3, vecDet, Complex.mul_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {Ψ : E ≃ₜ ℍ} {w : C → ℝ × ℝ}

omit [CircularOrder C] [SimplyConnectedSpace E] in
/-- A line of the cover between two cusps, as a path of the closed disc. -/
theorem exists_path_horoCayley (hw0 : ∀ c, w c ≠ 0)
    (hlim : ∀ c, Tendsto (fun e => horoCayley (Ψ e)) (cusp c) (𝓝 (horoCentre (w c))))
    {u : Ioo (0 : ℝ) 1 → E} {a b : C} (hu : Continuous u)
    (ha : Tendsto u (comap Subtype.val (𝓝 0)) (cusp a))
    (hb : Tendsto u (comap Subtype.val (𝓝 1)) (cusp b)) :
    ∃ γ : I → ℂ, Continuous γ ∧ γ 0 = horoCentre (w a) ∧ γ 1 = horoCentre (w b) ∧
      ∀ t : I, ‖γ t‖ = 1 ∧ (t = 0 ∨ t = 1) ∨
        ∃ s : Ioo (0 : ℝ) 1, (s : ℝ) = t ∧ γ t = horoCayley (Ψ (u s)) := by
  classical
  let f : ℝ → ℂ := fun t =>
    if ht : t ∈ Ioo (0 : ℝ) 1 then horoCayley (Ψ (u ⟨t, ht⟩)) else 0
  have hfu : f ∘ Subtype.val = fun s => horoCayley (Ψ (u s)) :=
    funext fun s => dif_pos s.2
  have hf : ContinuousOn f (Ioo (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_horoCayley.comp (Ψ.continuous.comp hu)).congr fun s => (congrFun hfu s).symm
  have key : ∀ {x : ℝ} {c : C} {l : Filter ℝ}, range (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) ∈ l →
      l ≤ 𝓝 x → Tendsto u (comap Subtype.val (𝓝 x)) (cusp c) →
      Tendsto f l (𝓝 (horoCentre (w c))) := by
    intro x c l hl hlx hc
    rw [← tendsto_comap'_iff hl, hfu]
    exact (hlim c).comp (hc.mono_left (comap_mono hlx))
  have h0 : Tendsto f (𝓝[>] 0) (𝓝 (horoCentre (w a))) :=
    key (by rw [Subtype.range_coe]; exact Ioo_mem_nhdsGT one_pos) nhdsWithin_le_nhds ha
  have h1 : Tendsto f (𝓝[<] 1) (𝓝 (horoCentre (w b))) :=
    key (by rw [Subtype.range_coe]; exact Ioo_mem_nhdsLT one_pos) nhdsWithin_le_nhds hb
  have hin : ∀ s : Ioo (0 : ℝ) 1, extendFrom (Ioo (0 : ℝ) 1) f s = horoCayley (Ψ (u s)) :=
    fun s => by
    rw [← congrFun hfu s]
    exact extendFrom_eq (subset_closure s.2) (hf _ s.2)
  refine ⟨fun t => extendFrom (Ioo (0 : ℝ) 1) f t,
    (continuousOn_Icc_extendFrom_Ioo hf h0 h1).domRestrict,
    eq_lim_at_left_extendFrom_Ioo one_pos h0,
    eq_lim_at_right_extendFrom_Ioo one_pos h1, fun t => ?_⟩
  by_cases ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1
  · exact Or.inr ⟨⟨t, ht⟩, rfl, hin ⟨t, ht⟩⟩
  · rcases eq_or_lt_of_le t.2.1 with h | h
    · obtain rfl : t = 0 := Subtype.ext h.symm
      refine Or.inl ⟨?_, Or.inl rfl⟩
      show ‖extendFrom _ f 0‖ = 1
      rw [eq_lim_at_left_extendFrom_Ioo one_pos h0, norm_horoCentre (hw0 a)]
    · obtain rfl : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.1 fun h' => ht ⟨h, h'⟩))
      refine Or.inl ⟨?_, Or.inr rfl⟩
      show ‖extendFrom _ f 1‖ = 1
      rw [eq_lim_at_right_extendFrom_Ioo one_pos h1, norm_horoCentre (hw0 b)]

omit [CircularOrder C] [SimplyConnectedSpace E] in
/-- **Disjoint lines do not interlace at infinity.** -/
theorem vecDet3_mul_nonneg_of_disjoint (hw0 : ∀ c, w c ≠ 0)
    (hlim : ∀ c, Tendsto (fun e => horoCayley (Ψ e)) (cusp c) (𝓝 (horoCentre (w c))))
    {u u' : Ioo (0 : ℝ) 1 → E} {a b c d : C} (hu : Continuous u) (hu' : Continuous u')
    (ha : Tendsto u (comap Subtype.val (𝓝 0)) (cusp a))
    (hb : Tendsto u (comap Subtype.val (𝓝 1)) (cusp b))
    (hc : Tendsto u' (comap Subtype.val (𝓝 0)) (cusp c))
    (hd : Tendsto u' (comap Subtype.val (𝓝 1)) (cusp d)) (hdisj : ∀ s t, u s ≠ u' t) :
    ¬ (vecDet3 (w a) (w b) (w c) < 0 ∧ 0 < vecDet3 (w a) (w b) (w d)) := by
  rintro ⟨hn, hp⟩
  obtain ⟨γ, hγ, γ0, γ1, hγt⟩ := exists_path_horoCayley hw0 hlim hu ha hb
  obtain ⟨δ, hδ, δ0, δ1, hδt⟩ := exists_path_horoCayley hw0 hlim hu' hc hd
  have hpos := fun x => sq_add_sq_pos (hw0 x)
  have hcross : ∀ x, (conj (γ 1 - γ 0) * (horoCentre (w x) - γ 0)).im =
      4 * vecDet3 (w a) (w b) (w x) / (((w a).1 ^ 2 + (w a).2 ^ 2) *
        ((w b).1 ^ 2 + (w b).2 ^ 2) * ((w x).1 ^ 2 + (w x).2 ^ 2)) := fun x => by
    rw [γ0, γ1]
    exact cross_horoCentre (hw0 a) (hw0 b) (hw0 x)
  have hle : ∀ {Φ : I → ℂ} {v : Ioo (0 : ℝ) 1 → E},
      (∀ t : I, ‖Φ t‖ = 1 ∧ (t = 0 ∨ t = 1) ∨
        ∃ s : Ioo (0 : ℝ) 1, (s : ℝ) = t ∧ Φ t = horoCayley (Ψ (v s))) →
      ∀ t, ‖Φ t‖ ≤ 1 := fun h t => by
    rcases h t with ⟨h1, -⟩ | ⟨s, -, h1⟩
    · exact h1.le
    · rw [h1]
      exact (norm_horoCayley_lt_one _).le
  obtain ⟨s, t, hst⟩ := Complex.exists_eq_of_interlaced_closedBall hγ hδ (hle hγt) (hle hδt)
    (γ0 ▸ norm_horoCentre (hw0 a)) (γ1 ▸ norm_horoCentre (hw0 b))
    (δ0 ▸ norm_horoCentre (hw0 c)) (δ1 ▸ norm_horoCentre (hw0 d))
    (by rw [δ0, hcross]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg four_pos hn)
          (mul_pos (mul_pos (hpos a) (hpos b)) (hpos c)))
    (by rw [δ1, hcross]; exact div_pos (mul_pos four_pos hp)
          (mul_pos (mul_pos (hpos a) (hpos b)) (hpos d)))
  rcases hγt s with ⟨h1, h1'⟩ | ⟨s', -, h1⟩ <;> rcases hδt t with ⟨h2, h2'⟩ | ⟨t', -, h2⟩
  · have hz : ∀ x, γ 0 = horoCentre (w x) ∨ γ 1 = horoCentre (w x) →
        vecDet3 (w a) (w b) (w x) = 0 := fun x hx => by
      have h := hcross x
      rcases hx with hx | hx <;> rw [← hx] at h <;>
        simp only [sub_self, mul_zero, Complex.zero_im, ← Complex.normSq_eq_conj_mul_self,
          Complex.ofReal_im] at h <;>
        rcases div_eq_zero_iff.1 h.symm with h' | h' <;>
        first
          | linarith
          | exact absurd h' (mul_pos (mul_pos (hpos a) (hpos b)) (hpos x)).ne'
    rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
    · exact hn.ne (hz c (Or.inl (hst.trans δ0)))
    · exact hp.ne' (hz d (Or.inl (hst.trans δ1)))
    · exact hn.ne (hz c (Or.inr (hst.trans δ0)))
    · exact hp.ne' (hz d (Or.inr (hst.trans δ1)))
  · rw [hst, h2] at h1
    exact (norm_horoCayley_lt_one _).ne h1
  · rw [← hst, h1] at h2
    exact (norm_horoCayley_lt_one _).ne h2
  · refine hdisj s' t' (Ψ.injective ?_)
    have h := h1.symm.trans (hst.trans h2)
    rw [horoCayley, horoCayley, div_eq_div_iff (coe_add_I_ne_zero _) (coe_add_I_ne_zero _)] at h
    exact UpperHalfPlane.ext (mul_left_cancel₀
      (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by linear_combination h))

/-- Lifts of two different edges of the lifted triangulation are disjoint lines. -/
theorem exists_disjoint_lifts (T : IdealTriangulation G p cusp ι) {a b c d : C}
    (hab : T.IsEdge s(a, b)) (hcd : T.IsEdge s(c, d)) (hne : s(a, b) ≠ s(c, d)) :
    ∃ u u' : Ioo (0 : ℝ) 1 → E, Continuous u ∧ Continuous u' ∧
      Tendsto u (comap Subtype.val (𝓝 0)) (cusp a) ∧
      Tendsto u (comap Subtype.val (𝓝 1)) (cusp b) ∧
      Tendsto u' (comap Subtype.val (𝓝 0)) (cusp c) ∧
      Tendsto u' (comap Subtype.val (𝓝 1)) (cusp d) ∧ ∀ s t, u s ≠ u' t := by
  have := T.isFareyAction
  obtain ⟨n, T₀, π, h1, h2, h3, h4, hL⟩ := T.exists_surface
  have := neBot_comap_zero
  have := neBot_comap_one
  have hπ : IsCornerMap G T.label T₀.side π := ⟨h1, h2, h3, h4⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hab
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hcd
  obtain ⟨u, hu, hinj, hr, hu0, hu1⟩ := T.exists_lift_edgeSet hπ hL hi
  obtain ⟨u', hu', -, hr', hu0', hu1'⟩ := T.exists_lift_edgeSet hπ hL hj
  by_cases hij : i = j
  · -- two lifts of one edge
    subst hij
    obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i hi hj
    have hg1 : g ≠ 1 := fun h => hne (by rw [← hg, h]; simp)
    have hcs := T.isQuotientCoveringMap.toContinuousConstSMul
    have hdisj : ∀ s t, u s ≠ g • u t := fun s t e => hg1 <| by
      obtain rfl : s = t := hinj (by
        change p (u s) = p (u t)
        rw [e, T.isQuotientCoveringMap.map_smul])
      obtain ⟨U, hU, hU'⟩ := T.isQuotientCoveringMap.disjoint (u s)
      exact hU' g ⟨u s, ⟨u s, mem_of_mem_nhds hU, e.symm⟩, mem_of_mem_nhds hU⟩
    rw [Sym2.map_mk, Sym2.eq_iff] at hg
    rcases hg with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨u, fun t => g • u t, hu, hu.const_smul g, hu0, hu1,
        e1 ▸ T.tendsto_smul_cusp g hu0, e2 ▸ T.tendsto_smul_cusp g hu1, hdisj⟩
    · obtain ⟨r, -, hrc, hr0, hr1⟩ := exists_reversed hu hu0 hu1
      exact ⟨u, fun t => g • u (r t), hu, hrc.const_smul g, hu0, hu1,
        e2 ▸ T.tendsto_smul_cusp g hr0, e1 ▸ T.tendsto_smul_cusp g hr1, fun s t => hdisj s (r t)⟩
  · exact ⟨u, u', hu, hu', hu0, hu1, hu0', hu1', fun s t e =>
      disjoint_left.1 (T₀.edgeSet_disjoint hij) (hr ▸ mem_range_self s)
        (hr' ▸ ⟨t, (congrArg p e).symm⟩)⟩

/-- A map of the cusps whose corners are all turned counterclockwise keeps the cyclic order. -/
theorem vecDet3_pos_of_forall_isCorner (T : IdealTriangulation G p cusp ι) (hw0 : ∀ c, w c ≠ 0)
    (hind : ∀ a b, a ≠ b → vecDet (w a) (w b) ≠ 0)
    (hcor : ∀ a b c, IsCorner T.label a b c → 0 < vecDet3 (w a) (w b) (w c)) {a b c : C}
    (h : sbtw a b c) : 0 < vecDet3 (w a) (w b) (w c) := by
  let θ : C → Real.Angle := fun x => (Complex.arg (horoCentre (w x)) : Real.Angle)
  have hθ : ∀ x, ((θ x).toCircle : ℂ) = horoCentre (w x) := fun x => by
    have h := Complex.norm_mul_exp_arg_mul_I (horoCentre (w x))
    rw [norm_horoCentre (hw0 x), Complex.ofReal_one, one_mul] at h
    rw [Real.Angle.toCircle_coe, Circle.coe_exp, h]
  have hsq := fun x => sq_add_sq_pos (hw0 x)
  have hpos : ∀ {x y z}, sbtw (θ x) (θ y) (θ z) → 0 < vecDet3 (w x) (w y) (w z) := by
    intro x y z hxyz
    have h := cross_pos_of_sbtw hxyz
    rw [hθ, hθ, hθ, cross_horoCentre (hw0 x) (hw0 y) (hw0 z),
      div_pos_iff_of_pos_right (mul_pos (mul_pos (hsq x) (hsq y)) (hsq z))] at h
    linarith
  have hne : ∀ {x y}, x ≠ y → θ x ≠ θ y := by
    intro x y hxy he
    have h := congrArg (fun α : Real.Angle => (α.toCircle : ℂ)) he
    simp only [hθ, horoCentre] at h
    rw [div_eq_div_iff (ofReal_add_ofReal_mul_I_ne_zero (hw0 x))
      (ofReal_add_ofReal_mul_I_ne_zero (hw0 y))] at h
    refine hind x y hxy ?_
    have h' := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im] at h'
    simp only [vecDet]
    linarith
  refine hpos (T.isLabelling.sbtw_map_of_forall_isCorner (fun x y z hc => ?_) h)
  have hxyz := hc.1
  refine (sbtw_or_sbtw (hne hc.ne_fst_snd) (hne fun e => ?_) (hne fun e => ?_)).resolve_right
    fun h' => ?_
  · exact sbtw_irrefl_left_right (e ▸ hxyz)
  · exact sbtw_irrefl_right (e ▸ hxyz)
  · have h1 := hpos h'
    have h2 := hcor x y z hc
    simp only [vecDet3, vecDet] at h1 h2
    linarith

/-- Two triangles on a common side are turned the same way when neither pair of opposite sides
of their square interlaces: here the six numbers are the six determinants of four vectors. -/
theorem mul_pos_of_opposite_sides {A B C D E F ε : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hD : D ≠ 0) (hE : E ≠ 0) (hF : F ≠ 0) (h₁ : 0 ≤ A * B * D * (D * E * F))
    (h₂ : 0 ≤ -(D * E * F) * (A * C * E)) (hP : 0 < ε * -(A * B * D)) :
    0 < ε * (A * C * E) := by
  have p₁ : 0 < A * B * D * (D * E * F) := h₁.lt_of_ne' (by positivity)
  have p₂ : 0 < -(D * E * F) * (A * C * E) := h₂.lt_of_ne'
    (mul_ne_zero (neg_ne_zero.2 (by positivity)) (by positivity))
  rcases (show D * E * F ≠ 0 by positivity).lt_or_gt with h | h
  · have h₃ : A * B * D < 0 := neg_of_mul_pos_left p₁ h.le
    nlinarith [pos_of_mul_pos_right p₂ (neg_nonneg.2 h.le)]
  · have h₃ : 0 < A * B * D := pos_of_mul_pos_left p₁ h.le
    nlinarith [neg_of_mul_pos_right p₂ (neg_nonpos.2 h.le)]

/-- **The cyclic order is kept or reversed.** -/
theorem vecDet3_sbtw_pos_or_neg (T : IdealTriangulation G p cusp ι) (hw0 : ∀ c, w c ≠ 0)
    (hind : ∀ a b, a ≠ b → vecDet (w a) (w b) ≠ 0)
    (hlim : ∀ c, Tendsto (fun e => horoHeight (Ψ e) (w c)) (cusp c) (𝓝 0)) :
    (∀ a b c, sbtw a b c → 0 < vecDet3 (w a) (w b) (w c)) ∨
      ∀ a b c, sbtw a b c → vecDet3 (w a) (w b) (w c) < 0 := by
  have := T.isFareyAction
  have hlim' := fun c => tendsto_horoCayley (hw0 c) (hlim c)
  obtain ⟨a₀, b₀, c₀, h₀⟩ : ∃ a b c, IsCorner T.label a b c := by
    obtain ⟨a, -⟩ := T.exists_three
    obtain ⟨v, x, y, hc, -⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
      T.exists_crosses T.exists_three a
    exact ⟨v, x, y, hc⟩
  -- two different edges do not interlace
  have hedge : ∀ a b c d, T.IsEdge s(a, b) → T.IsEdge s(c, d) → s(a, b) ≠ s(c, d) →
      0 ≤ vecDet3 (w a) (w b) (w c) * vecDet3 (w a) (w b) (w d) := by
    intro a b c d hab hcd hne
    obtain ⟨u, u', hu, hu', h1, h2, h3, h4, hdisj⟩ := exists_disjoint_lifts T hab hcd hne
    have hA := vecDet3_mul_nonneg_of_disjoint hw0 hlim' hu hu' h1 h2 h3 h4 hdisj
    obtain ⟨v, v', hv, hv', k1, k2, k3, k4, hdisj'⟩ :=
      exists_disjoint_lifts T hab (T.isEdge_comm.mp hcd) (by rwa [Sym2.eq_swap (a := d)])
    have hB := vecDet3_mul_nonneg_of_disjoint hw0 hlim' hv hv' k1 k2 k3 k4 hdisj'
    by_contra hneg
    rcases mul_neg_iff.1 (not_le.1 hneg) with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact hB ⟨hn, hp⟩
    · exact hA ⟨hn, hp⟩
  set ε : ℝ := vecDet3 (w a₀) (w b₀) (w c₀)
  have hsame : ∀ v x y, IsCorner T.label v x y → 0 < ε * vecDet3 (w v) (w x) (w y) := by
    intro v x y h
    refine T.forall_isCorner h₀ (P := fun v x y => 0 < ε * vecDet3 (w v) (w x) (w y)) ?_
      (fun v x y _ hP => by rwa [vecDet3_rotate]) ?_ h
    · obtain ⟨hs, -⟩ := h₀
      have hab : a₀ ≠ b₀ := fun e => sbtw_irrefl_left (e ▸ hs)
      have hbc : b₀ ≠ c₀ := fun e => sbtw_irrefl_right (e ▸ hs)
      have hca : c₀ ≠ a₀ := fun e => sbtw_irrefl_left_right (e ▸ hs)
      exact mul_self_pos.2 (mul_ne_zero (mul_ne_zero (hind _ _ hab) (hind _ _ hbc)) (hind _ _ hca))
    · intro v x y z hX hY hP
      have nvx : v ≠ x := hX.ne_fst_snd
      have nxy : x ≠ y := fun e => sbtw_irrefl_right (e ▸ hX.1)
      have nvy : v ≠ y := fun e => sbtw_irrefl_left_right (e ▸ hX.1)
      have nvz : v ≠ z := fun e => sbtw_irrefl_right (e ▸ hY.1)
      have nxz : x ≠ z := fun e => sbtw_irrefl_left_right (e ▸ hY.1)
      have nyz : y ≠ z := fun e => sbtw_asymm hX.1.cyclic_left
        (by rw [e]; exact hY.1.cyclic_left)
      -- the pairs of opposite sides of the square
      have k1 := hedge x y v z hX.2.2.1 hY.2.2.1 (by
        simp only [ne_eq, Sym2.eq_iff]
        rintro (⟨rfl, -⟩ | ⟨rfl, rfl⟩) <;> simp_all)
      have k2 := hedge z x y v hY.2.2.2 hX.2.2.2 (by
        simp only [ne_eq, Sym2.eq_iff]
        rintro (⟨rfl, -⟩ | ⟨rfl, rfl⟩) <;> simp_all)
      simp only [vecDet3] at hP k1 k2 ⊢
      rw [vecDet_swap (w v) (w y), vecDet_swap (w v) (w x), vecDet_swap (w x) (w z)] at *
      have := mul_pos_of_opposite_sides (ε := ε) (hind v x nvx) (hind v y nvy) (hind v z nvz)
        (hind x y nxy) (hind x z nxz) (hind y z nyz) (by linarith) (by linarith) (by linarith)
      linarith
  have hεne : ε ≠ 0 := by
    intro h0
    have := hsame _ _ _ h₀
    rw [h0, zero_mul] at this
    exact lt_irrefl _ this
  rcases hεne.lt_or_gt with hneg | hpos
  · -- reflect the plane
    refine Or.inr fun a b c habc => ?_
    let w' : C → ℝ × ℝ := fun x => ((w x).1, -(w x).2)
    have hdet : ∀ x y, vecDet (w' x) (w' y) = -vecDet (w x) (w y) := fun x y => by
      simp only [vecDet, w']; ring
    have h3 : ∀ x y z, vecDet3 (w' x) (w' y) (w' z) = -vecDet3 (w x) (w y) (w z) := fun x y z => by
      simp only [vecDet3, hdet]; ring
    have := vecDet3_pos_of_forall_isCorner (w := w') T
      (fun x hx => hw0 x
        (Prod.ext (congrArg Prod.fst hx :) (neg_eq_zero.1 (congrArg Prod.snd hx :))))
      (fun x y hxy => by rw [hdet]; exact neg_ne_zero.2 (hind x y hxy))
      (fun x y z hc => by
        rw [h3]
        nlinarith [hsame x y z hc])
      habc
    rw [h3] at this
    linarith
  · exact Or.inl fun a b c habc => vecDet3_pos_of_forall_isCorner T hw0 hind
      (fun x y z hc => pos_of_mul_pos_right (hsame x y z hc) hpos.le) habc

end Teichmuller
