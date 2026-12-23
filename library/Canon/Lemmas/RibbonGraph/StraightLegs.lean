/-
Legs of a ribbon diagram made straight outside a box.
-/
import Canon.Lemmas.RibbonGraph.Replace
import Canon.Lemmas.RibbonGraph.EvalLaws.Reframing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straight legs outside a box

If some bases of ribbons at coupons end vertically, from outside, at points of the faces of a
box, with framings in the class of the first coordinate direction, then the diagram has the
figure of a diagram with the same graph and squares in which these bases reach the box straight.

## Main results

* `RibbonGraphB.Diagram.exists_enters`.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The inverse of the homothety onto a box. -/
def boxInv (o : ℝ × ℝ × ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ε⁻¹ • (p - o)

theorem boxMap_boxInv {o : ℝ × ℝ × ℝ} {ε : ℝ} (hε : ε ≠ 0) (p : ℝ × ℝ × ℝ) :
    boxMap o ε (boxInv o ε p) = p := by
  rw [boxMap, boxInv, smul_smul, mul_inv_cancel₀ hε, one_smul, add_sub_cancel]

theorem boxInv_boxMap {o : ℝ × ℝ × ℝ} {ε : ℝ} (hε : ε ≠ 0) (p : ℝ × ℝ × ℝ) :
    boxInv o ε (boxMap o ε p) = p := by
  rw [boxMap, boxInv, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε, one_smul]

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The base `b` ends vertically at the point over `p` of the face `top` of the box, coming from
outside, with the framing in the class of the first coordinate direction. -/
def EndsOutside (D : Diagram A B) (o : ℝ × ℝ × ℝ) (ε : ℝ) (b : Fin D.graph.ribbons × Bool)
    (top : Bool) (p : ℝ × ℝ) : Prop :=
  D.strand b.1 (level b.2) = boxMap o ε (p.1, p.2, level top) ∧
    ∀ᶠ t in 𝓝[Iic (0 : ℝ)] 0,
      (boxInv o ε (D.strand b.1 (fromEnd b.2 t))).1 = p.1 ∧
      (boxInv o ε (D.strand b.1 (fromEnd b.2 t))).2.1 = p.2 ∧
      (t < 0 → 0 < outward top * ((boxInv o ε (D.strand b.1 (fromEnd b.2 t))).2.2 - level top)) ∧
      ∃ β > (0 : ℝ), ∃ κ : ℝ, D.framing b.1 (fromEnd b.2 t) =
        β • (ε • ((1, 0, 0) : ℝ × ℝ × ℝ)) + κ • deriv (D.strand b.1) (fromEnd b.2 t)

variable {D : Diagram A B} {o : ℝ × ℝ × ℝ} {ε : ℝ}

/-- One base is made straight outside the box, nothing changes near the other base. -/
theorem exists_straight_enter (hε : 0 < ε) (r : Fin D.graph.ribbons) (e : Bool) {top : Bool}
    {p : ℝ × ℝ} (hend : D.EndsOutside o ε (r, e) top p) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hfr : ∀ t ∈ Icc (-η₀) 0, D.framing r (fromEnd e t) = ε • ((1, 0, 0) : ℝ × ℝ × ℝ)) :
    ∃ (γ' ν' : ℝ → ℝ × ℝ × ℝ) (φ : ℝ → ℝ), ContDiff ℝ ∞ γ' ∧ ContDiff ℝ ∞ ν' ∧
      BijOn φ (Icc 0 1) (Icc 0 1) ∧ φ (level e) = level e ∧ φ (level (!e)) = level (!e) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, γ' s = D.strand r (φ s) ∧ ν' s = D.framing r (φ s) ∧
        ∃ c > (0 : ℝ), deriv γ' s = c • deriv (D.strand r) (φ s)) ∧
      (∀ᶠ s in 𝓝 (level (!e)), γ' s = D.strand r s ∧ ν' s = D.framing r s) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), γ' (fromEnd e t) = boxMap o ε (p.1, p.2, level top - outward top * t) ∧
        ν' (fromEnd e t) = ε • (((1, 0, 0) : ℝ × ℝ × ℝ)) := by
  have hε0 : ε ≠ 0 := hε.ne'
  have hγd : Differentiable ℝ (D.strand r) := (D.strand_contDiff r).differentiable (by simp)
  set G : ℝ → ℝ × ℝ × ℝ := fun τ => boxInv o ε (D.strand r (fromEnd e τ)) with hG
  set N : ℝ → ℝ × ℝ × ℝ := fun τ => ε⁻¹ • D.framing r (fromEnd e τ) with hN
  have hGsm : ContDiff ℝ ∞ G :=
    (((D.strand_contDiff r).comp (contDiff_fromEnd e)).sub contDiff_const).const_smul ε⁻¹
  have hNsm : ContDiff ℝ ∞ N :=
    ((D.framing_contDiff r).comp (contDiff_fromEnd e)).const_smul ε⁻¹
  have hGderiv : ∀ τ,
      HasDerivAt G (ε⁻¹ • (outward e • deriv (D.strand r) (fromEnd e τ))) τ := fun τ =>
    ((HasDerivAt.scomp τ (hγd _).hasDerivAt (hasDerivAt_fromEnd e τ)).sub_const o).const_smul ε⁻¹
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hend.2
  set η : ℝ := min (min (δ / 2) η₀) (1 / 2) with hη
  have hηpos : 0 < η := lt_min (lt_min (by linarith) hη₀) (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hηδ : η < δ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hηη : η ≤ η₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hI : ∀ τ ∈ Icc (-η) 0, τ ∈ Metric.ball (0 : ℝ) δ ∩ Iic 0 := fun τ hτ =>
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [hτ.1, hτ.2], hτ.2⟩
  have hreg : ∀ τ ∈ Icc (-η) 0, deriv G τ ≠ 0 := by
    intro τ hτ
    rw [(hGderiv τ).deriv]
    have h1 : deriv (D.strand r) (fromEnd e τ) ≠ 0 :=
      (D.framing_independent r _ (fromEnd_mem ⟨by linarith [hτ.1], hτ.2⟩)).ne_zero 0
    exact smul_ne_zero (inv_ne_zero hε0) (smul_ne_zero (outward_ne_zero e) h1)
  obtain ⟨G', N', ψ, a, ha, hG'sm, hN'sm, hlow, hstr, hψ, hψ0, hψ1, hrel⟩ :=
    exists_straight_end (p := p) (v := (1, 0)) (z₀ := level top) (σ := -outward top) hGsm hNsm
      (by rw [neg_mul_neg, outward_mul_self]) hηpos hη2 (fun τ hτ => (hball (hI τ hτ)).1)
      (fun τ hτ => (hball (hI τ hτ)).2.1)
      (fun τ hτ => by
        simp only [hN]
        rw [hfr τ ⟨by linarith [hτ.1], hτ.2⟩, smul_smul, inv_mul_cancel₀ hε0, one_smul])
      (by simp only [hG, fromEnd_zero, hend.1, boxInv_boxMap hε0])
      (fun τ hτ => by
        have h := (hball (hI τ ⟨hτ.1, hτ.2.le⟩)).2.2.1 hτ.2
        show -outward top * ((boxInv o ε (D.strand r (fromEnd e τ))).2.2 - level top) < 0
        rw [neg_mul]
        linarith)
      hreg
  refine ⟨fun s => boxMap o ε (G' (toEnd e s)), fun s => ε • N' (toEnd e s),
    fun s => fromEnd e (ψ (toEnd e s)), contDiff_boxMap.comp (hG'sm.comp (contDiff_toEnd e)),
    (hN'sm.comp (contDiff_toEnd e)).const_smul ε, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun s hs => fromEnd_mem (hψ.mapsTo (toEnd_mem hs))
  · intro s hs s' hs' hEq
    have h1 : toEnd e (fromEnd e (ψ (toEnd e s))) = toEnd e (fromEnd e (ψ (toEnd e s'))) :=
      congrArg (toEnd e) hEq
    rw [toEnd_fromEnd, toEnd_fromEnd] at h1
    have h3 := congrArg (fromEnd e) (hψ.injOn (toEnd_mem hs) (toEnd_mem hs') h1)
    rwa [fromEnd_toEnd, fromEnd_toEnd] at h3
  · intro u hu
    obtain ⟨τ, hτ, hτu⟩ := hψ.surjOn (toEnd_mem (e := e) hu)
    refine ⟨fromEnd e τ, fromEnd_mem hτ, ?_⟩
    simp only [toEnd_fromEnd, hτu, fromEnd_toEnd]
  · simp only [toEnd_level, hψ0, fromEnd_zero]
  · simp only [toEnd_level_not, hψ1, fromEnd_neg_one]
  · intro s hs
    obtain ⟨h1, h2, c, hc, h3⟩ := hrel (toEnd e s) (toEnd_mem hs)
    refine ⟨?_, ?_, c, hc, ?_⟩
    · simp only [h1]
      exact boxMap_boxInv hε0 _
    · simp only [h2]
      simp only [hN, smul_smul, mul_inv_cancel₀ hε0, one_smul]
    · have hd1 : HasDerivAt (fun s => G' (toEnd e s)) (outward e • deriv G' (toEnd e s)) s :=
        HasDerivAt.scomp s ((hG'sm.differentiable (by simp)) _).hasDerivAt (hasDerivAt_toEnd e s)
      rw [deriv_boxMap_comp hd1.differentiableAt, hd1.deriv, h3, (hGderiv _).deriv]
      simp only [smul_smul]
      congr 1
      have := outward_mul_self e
      field_simp
      linear_combination this
  · have ht : Tendsto (toEnd e) (𝓝 (level (!e))) (𝓝 (-1)) := by
      have := (continuous_toEnd e).continuousAt (x := level (!e))
      rwa [ContinuousAt, toEnd_level_not] at this
    filter_upwards [ht.eventually (Iio_mem_nhds (by linarith [ha.1] : (-1 : ℝ) < a))] with s hs
    have h := hlow _ hs
    rw [h.1, h.2]
    simp only [hG, hN, fromEnd_toEnd, boxMap_boxInv hε0, smul_smul, mul_inv_cancel₀ hε0,
      one_smul, and_self]
  · filter_upwards [hstr] with t ht
    simp only [toEnd_fromEnd, ht.1, ht.2, neg_mul, ← sub_eq_add_neg, and_self]

/-- The bases of a set `s` that lie at the end `e` are made straight outside the box. -/
theorem exists_reparam_enter (hε : 0 < ε) (s : Set (Fin D.graph.ribbons × Bool))
    (top : Fin D.graph.ribbons × Bool → Bool) (p : Fin D.graph.ribbons × Bool → ℝ × ℝ)
    (hleg : ∀ b ∈ s, D.graph.annular b.1 = false ∧ ¬D.graph.IsFree b)
    (hend : ∀ b ∈ s, D.EndsOutside o ε b (top b) (p b))
    (hfr : ∀ b ∈ s, ∃ η > (0 : ℝ), ∀ t ∈ Icc (-η) 0,
      D.framing b.1 (fromEnd b.2 t) = ε • ((1, 0, 0) : ℝ × ℝ × ℝ)) (e : Bool) :
    ∃ Q : D.Reparam,
      (∀ r, (r, e) ∈ s → ∀ᶠ t in 𝓝 (0 : ℝ), Q.strand r (fromEnd e t) =
          boxMap o ε ((p (r, e)).1, (p (r, e)).2, level (top (r, e)) - outward (top (r, e)) * t) ∧
        Q.framing r (fromEnd e t) = ε • ((1, 0, 0) : ℝ × ℝ × ℝ)) ∧
      ∀ r, ∀ᶠ u in 𝓝 (level (!e)),
        Q.strand r u = D.strand r u ∧ Q.framing r u = D.framing r u := by
  classical
  have key : ∀ r : Fin D.graph.ribbons, ∃ (γ' ν' : ℝ → ℝ × ℝ × ℝ) (φ : ℝ → ℝ),
      ContDiff ℝ ∞ γ' ∧ ContDiff ℝ ∞ ν' ∧
      BijOn φ (Icc 0 1) (Icc 0 1) ∧ φ (level e) = level e ∧ φ (level (!e)) = level (!e) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, γ' u = D.strand r (φ u) ∧ ν' u = D.framing r (φ u) ∧
        ∃ c > (0 : ℝ), deriv γ' u = c • deriv (D.strand r) (φ u)) ∧
      (∀ᶠ u in 𝓝 (level (!e)), γ' u = D.strand r u ∧ ν' u = D.framing r u) ∧
      ((r, e) ∈ s → ∀ᶠ t in 𝓝 (0 : ℝ), γ' (fromEnd e t) =
          boxMap o ε ((p (r, e)).1, (p (r, e)).2, level (top (r, e)) - outward (top (r, e)) * t) ∧
        ν' (fromEnd e t) = ε • ((1, 0, 0) : ℝ × ℝ × ℝ)) ∧
      ((r, e) ∉ s → γ' = D.strand r ∧ ν' = D.framing r) := by
    intro r
    by_cases hr : (r, e) ∈ s
    · obtain ⟨η, hη, hfr'⟩ := hfr _ hr
      obtain ⟨γ', ν', φ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        exists_straight_enter hε r e (hend _ hr) hη hfr'
      exact ⟨γ', ν', φ, h1, h2, h3, h4, h5, h6, h7, fun _ => h8, fun h => absurd hr h⟩
    · exact ⟨D.strand r, D.framing r, id, D.strand_contDiff r, D.framing_contDiff r,
        ⟨fun u hu => hu, fun u _ u' _ h => h, fun u hu => ⟨u, hu, rfl⟩⟩, rfl, rfl,
        fun u _ => ⟨rfl, rfl, 1, one_pos, by rw [one_smul]; rfl⟩,
        Eventually.of_forall fun u => ⟨rfl, rfl⟩, fun h => absurd h hr, fun _ => ⟨rfl, rfl⟩⟩
  choose γ' ν' φ h1 h2 h3 h4 h5 h6 h7 h8 h9 using key
  have hφ0 : ∀ r, φ r 0 = 0 := by
    intro r
    cases e
    · exact h4 r
    · exact h5 r
  have hφ1 : ∀ r, φ r 1 = 1 := by
    intro r
    cases e
    · exact h5 r
    · exact h4 r
  refine ⟨⟨γ', ν', φ, h1, h2, h3, hφ0, hφ1, fun r u hu => (h6 r u hu).1,
    fun r u hu => (h6 r u hu).2.1, fun r u hu => (h6 r u hu).2.2, ?_, ?_⟩, h8, h7⟩
  · intro r hr
    have hs : (r, e) ∉ s := fun h => by simpa [hr] using (hleg _ h).1
    rw [(h9 r hs).1, (h9 r hs).2]
    exact D.annular_periodic r hr
  · rintro ⟨r, e'⟩ hb q q' v hv
    by_cases hee : e' = e
    · subst hee
      rw [(h9 r fun h => (hleg _ h).2 hb).1, (h9 r fun h => (hleg _ h).2 hb).2]
      exact hv
    · have : e' = !e := by cases e <;> cases e' <;> simp_all
      subst this
      exact hv.congr (h7 r)

/-- The framings near some bases are made equal to the first coordinate direction, in their
classes. -/
theorem exists_reframing_enter (s : Set (Fin D.graph.ribbons × Bool))
    (hleg : ∀ b ∈ s, D.graph.annular b.1 = false ∧ ¬D.graph.IsFree b)
    (hfr : ∀ b ∈ s, ∀ᶠ t in 𝓝[Iic (0 : ℝ)] 0, ∃ β > (0 : ℝ), ∃ κ : ℝ,
      D.framing b.1 (fromEnd b.2 t) =
        β • (ε • ((1, 0, 0) : ℝ × ℝ × ℝ)) + κ • deriv (D.strand b.1) (fromEnd b.2 t)) :
    ∃ R : D.Reframing, ∀ b ∈ s, ∃ η > (0 : ℝ), ∀ t ∈ Icc (-η) 0,
      R.framing b.1 (fromEnd b.2 t) = ε • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
  classical
  have hw : ∀ b, ∃ η, 0 < η ∧ η ≤ 1 / 5 ∧ (b ∈ s → ∀ t ∈ Icc (-(2 * η)) 0,
      ∃ β > (0 : ℝ), ∃ κ : ℝ, D.framing b.1 (fromEnd b.2 t) =
        β • (ε • ((1, 0, 0) : ℝ × ℝ × ℝ)) + κ • deriv (D.strand b.1) (fromEnd b.2 t)) := by
    intro b
    by_cases hb : b ∈ s
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hfr b hb)
      refine ⟨min (δ / 4) (1 / 5), lt_min (by linarith) (by norm_num), min_le_right _ _,
        fun _ t ht => hball ⟨?_, ht.2⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have := min_le_left (δ / 4) (1 / 5 : ℝ)
      constructor <;> linarith [ht.1, ht.2]
    · exact ⟨1 / 5, by norm_num, le_rfl, fun h => absurd h hb⟩
  choose η hη hη3 hη2 using hw
  set θ : Fin D.graph.ribbons × Bool → ℝ → ℝ := fun b u =>
    if b ∈ s then Real.smoothTransition ((toEnd b.2 u + 2 * η b) / η b) else 0 with hθ
  have hθsm : ∀ b, ContDiff ℝ ∞ (θ b) := fun b => by
    by_cases hb : b ∈ s
    · simp only [hθ, if_pos hb]
      exact Real.smoothTransition.contDiff.comp
        (((contDiff_toEnd b.2).add contDiff_const).div_const _)
    · simp only [hθ, if_neg hb]
      exact contDiff_const
  have hθ0 : ∀ b u, toEnd b.2 u ≤ -(2 * η b) → θ b u = 0 := fun b u hu => by
    by_cases hb : b ∈ s
    · simp only [hθ, if_pos hb]
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (hη b).le)
    · simp only [hθ, if_neg hb]
  have hθ1 : ∀ b ∈ s, ∀ u, -η b ≤ toEnd b.2 u → θ b u = 1 := fun b hb u hu => by
    simp only [hθ, if_pos hb]
    exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (hη b)]; linarith)
  have hother : ∀ r e u, u ∈ Icc (0 : ℝ) 1 → -(2 * η (r, e)) < toEnd e u →
      θ (r, !e) u = 0 := fun r e u hu h => by
    refine hθ0 (r, !e) u ?_
    have e1 : toEnd (!e) u = -1 - toEnd e u := by
      cases e <;> simp [toEnd, level, outward] <;> ring
    show toEnd (!e) u ≤ _
    rw [e1]
    linarith [hη3 (r, e), hη3 (r, !e)]
  set Θ : Fin D.graph.ribbons → ℝ → ℝ := fun r u => θ (r, false) u + θ (r, true) u with hΘ
  have hann : ∀ r, D.graph.annular r = true → ∀ u, Θ r u = 0 := fun r hr u => by
    have h : ∀ e, (r, e) ∉ s := fun e h => by simpa [hr] using (hleg _ h).1
    simp [hΘ, hθ, h]
  refine ⟨⟨fun r u => (1 - Θ r u) • D.framing r u + Θ r u • (ε • ((1, 0, 0) : ℝ × ℝ × ℝ)),
    fun r => ((contDiff_const.sub ((hθsm _).add (hθsm _))).smul (D.framing_contDiff r)).add
      (((hθsm _).add (hθsm _)).smul contDiff_const), ?_, ?_, ?_⟩, fun b hb => ?_⟩
  · intro r u hu
    have hcase : Θ r u = 0 ∨ ∃ e, (r, e) ∈ s ∧ -(2 * η (r, e)) < toEnd e u ∧
        Θ r u = θ (r, e) u := by
      by_cases h0 : θ (r, false) u = 0
      · by_cases h1 : θ (r, true) u = 0
        · exact Or.inl (by simp [hΘ, h0, h1])
        · refine Or.inr ⟨true, ?_, ?_, by simp [hΘ, h0]⟩
          · by_contra hb
            exact h1 (by simp [hθ, hb])
          · exact lt_of_not_ge fun h => h1 (hθ0 _ _ h)
      · have hs : (r, false) ∈ s := by
          by_contra hb
          exact h0 (by simp [hθ, hb])
        have hlt : -(2 * η (r, false)) < toEnd false u := lt_of_not_ge fun h => h0 (hθ0 _ _ h)
        exact Or.inr ⟨false, hs, hlt, by simpa [hΘ] using hother r false u hu hlt⟩
    rcases hcase with h | ⟨e, hb, hlt, h⟩
    · exact ⟨1, one_pos, 0, by simp [h]⟩
    · have hθmem : θ (r, e) u ∈ Icc (0 : ℝ) 1 := by
        simp only [hθ, if_pos hb]
        exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      obtain ⟨β, hβ, κ, hf⟩ := hη2 (r, e) hb (toEnd e u) ⟨hlt.le, (toEnd_mem hu).2⟩
      rw [fromEnd_toEnd] at hf
      simp only at hf
      refine ⟨(1 - θ (r, e) u) + θ (r, e) u / β, ?_, -(θ (r, e) u / β * κ), ?_⟩
      · rcases hθmem.2.lt_or_eq with h1 | h1
        · have := div_nonneg hθmem.1 hβ.le
          linarith
        · rw [h1, sub_self, zero_add]
          exact one_div_pos.2 hβ
      · show (1 - Θ r u) • D.framing r u + Θ r u • _ = _
        rw [h, hf]
        simp only [smul_add, smul_smul, neg_smul]
        match_scalars <;> first | (field_simp; ring) | field_simp
  · intro r hr u
    simp only [hann r hr, sub_zero, one_smul, zero_smul, add_zero]
    exact (D.annular_periodic r hr).2 u
  · rintro ⟨r, e⟩ hfree top p v hv
    have hev : ∀ᶠ u in 𝓝 (level e), θ (r, !e) u = 0 := by
      have hlt : toEnd (!e) (level e) < -(2 * η (r, !e)) := by
        have := hη3 (r, !e)
        cases e <;> simp [toEnd, level, outward] at this ⊢ <;> linarith
      filter_upwards [(continuous_toEnd (!e)).continuousAt.eventually_lt continuousAt_const hlt]
        with u hu using hθ0 (r, !e) u hu.le
    refine hv.congr ?_
    filter_upwards [hev] with u hu
    refine ⟨rfl, ?_⟩
    have hse : θ (r, e) u = 0 := if_neg fun h => (hleg _ h).2 hfree
    cases e
    · simp only [hΘ, hse, show θ (r, true) u = 0 from hu, add_zero, sub_zero, one_smul, zero_smul]
    · simp only [hΘ, hse, show θ (r, false) u = 0 from hu, add_zero, sub_zero, one_smul, zero_smul]
  · refine ⟨η b, hη b, fun t ht => ?_⟩
    obtain ⟨r, e⟩ := b
    have hmem : fromEnd e t ∈ Icc (0 : ℝ) 1 :=
      fromEnd_mem ⟨by linarith [ht.1, hη3 (r, e)], ht.2⟩
    have h1 : θ (r, e) (fromEnd e t) = 1 :=
      hθ1 _ hb _ (by rw [toEnd_fromEnd]; exact ht.1)
    have h2 : θ (r, !e) (fromEnd e t) = 0 :=
      hother r e _ hmem (by rw [toEnd_fromEnd]; linarith [ht.1, hη (r, e)])
    have h3 : Θ r (fromEnd e t) = 1 := by
      cases e
      · simp only [hΘ, h1, show θ (r, true) (fromEnd false t) = 0 from h2, add_zero]
      · simp only [hΘ, h1, show θ (r, false) (fromEnd true t) = 0 from h2, zero_add]
    show (1 - Θ r (fromEnd e t)) • _ + Θ r (fromEnd e t) • _ = _
    rw [h3, sub_self, zero_smul, one_smul, zero_add]

/-- **Legs made straight outside a box.** A diagram has the figure of a diagram with the same
graph, colouring and squares in which the given bases reach the box straight from outside. -/
theorem exists_enters (hε : 0 < ε) (s : Set (Fin D.graph.ribbons × Bool))
    (top : Fin D.graph.ribbons × Bool → Bool) (p : Fin D.graph.ribbons × Bool → ℝ × ℝ)
    (hleg : ∀ b ∈ s, D.graph.annular b.1 = false ∧ ¬D.graph.IsFree b)
    (hend : ∀ b ∈ s, D.EndsOutside o ε b (top b) (p b)) :
    ∃ (R : D.Reframing) (Q₁ : R.diagram.Reparam) (Q : Q₁.diagram.Reparam),
      Q.diagram.figure = D.figure ∧
      ∀ b ∈ s, ∀ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool, a.1 = p b → a.2.1 = (1, 0) →
        a.2.2.1 = D.colouring.ribbon b.1 → a.2.2.2 = D.graph.upward b (!top b) →
          Q.diagram.EntersBox o ε b (top b) a := by
  obtain ⟨R, hR⟩ := exists_reframing_enter (ε := ε) s hleg
    fun b hb => (hend b hb).2.mono fun t h => h.2.2.2
  have hend₁ : ∀ b ∈ s, R.diagram.EndsOutside o ε b (top b) (p b) := fun b hb => by
    refine ⟨(hend b hb).1, ?_⟩
    obtain ⟨η, hη, hη'⟩ := hR b hb
    filter_upwards [(hend b hb).2, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.2 hη))] with t ht ht0 htη
    refine ⟨ht.1, ht.2.1, ht.2.2.1, 1, one_pos, 0, ?_⟩
    show R.framing b.1 (fromEnd b.2 t) = _
    rw [hη' t ⟨le_of_lt htη, ht0⟩, one_smul, zero_smul, add_zero]
  obtain ⟨Q₁, hQ₁, hQ₁'⟩ := exists_reparam_enter (D := R.diagram) hε s top p hleg hend₁ hR false
  have hnear : ∀ r, ∀ᶠ t in 𝓝 (0 : ℝ), Q₁.strand r (fromEnd true t) =
      R.diagram.strand r (fromEnd true t) ∧
        Q₁.framing r (fromEnd true t) = R.diagram.framing r (fromEnd true t) := fun r => by
    have ht : Tendsto (fromEnd true) (𝓝 0) (𝓝 (level true)) := by
      simpa [ContinuousAt, fromEnd_zero] using (continuous_fromEnd true).continuousAt (x := 0)
    exact ht.eventually (hQ₁' r)
  have hderiv : ∀ r, ∀ᶠ t in 𝓝 (0 : ℝ), deriv (Q₁.strand r) (fromEnd true t) =
      deriv (R.diagram.strand r) (fromEnd true t) := fun r => by
    have ht : Tendsto (fromEnd true) (𝓝 0) (𝓝 (level true)) := by
      simpa [ContinuousAt, fromEnd_zero] using (continuous_fromEnd true).continuousAt (x := 0)
    exact ht.eventually ((hQ₁' r).eventually_nhds.mono fun u hu =>
      (show Q₁.strand r =ᶠ[𝓝 u] R.diagram.strand r from hu.mono fun _ h => h.1).deriv_eq)
  set s₁ : Set (Fin D.graph.ribbons × Bool) := {b ∈ s | b.2 = true} with hs₁
  have hend₂ : ∀ b ∈ s₁, Q₁.diagram.EndsOutside o ε b (top b) (p b) := by
    rintro ⟨r, e⟩ ⟨hb, rfl⟩
    refine ⟨?_, ?_⟩
    · have := (hnear r).self_of_nhds.1
      rw [fromEnd_zero] at this
      exact this.trans (hend₁ _ hb).1
    · filter_upwards [(hend₁ _ hb).2, nhdsWithin_le_nhds (hnear r),
        nhdsWithin_le_nhds (hderiv r)] with t ht hn hd
      have e : Q₁.diagram.strand r (fromEnd true t) = R.diagram.strand r (fromEnd true t) := hn.1
      refine ⟨by rw [e]; exact ht.1, by rw [e]; exact ht.2.1,
        fun h => by rw [e]; exact ht.2.2.1 h, ?_⟩
      show ∃ β > (0 : ℝ), ∃ κ : ℝ, Q₁.framing r (fromEnd true t) =
        β • _ + κ • deriv (Q₁.strand r) (fromEnd true t)
      rw [hn.2, hd]
      exact ht.2.2.2
  have hfr₂ : ∀ b ∈ s₁, ∃ η > (0 : ℝ), ∀ t ∈ Icc (-η) 0,
      Q₁.diagram.framing b.1 (fromEnd b.2 t) = ε • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
    rintro ⟨r, e⟩ ⟨hb, rfl⟩
    obtain ⟨η, hη, hη'⟩ := hR _ hb
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hnear r)
    refine ⟨min η (δ / 2), lt_min hη (by linarith), fun t ht => ?_⟩
    have h := hball (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have := min_le_right η (δ / 2)
      constructor <;> linarith [ht.1, ht.2])
    show Q₁.framing r (fromEnd true t) = _
    rw [h.2]
    exact hη' t ⟨by have := min_le_left η (δ / 2); linarith [ht.1], ht.2⟩
  obtain ⟨Q, hQ, hQ'⟩ := exists_reparam_enter (D := Q₁.diagram) hε s₁ top p
    (fun b hb => hleg b hb.1) hend₂ hfr₂ true
  refine ⟨R, Q₁, Q, Q.figure_diagram.trans (Q₁.figure_diagram.trans R.figure_diagram),
    fun b hb a h1 h2 h3 h4 => ⟨h3.symm, h4, ?_⟩⟩
  obtain ⟨r, e⟩ := b
  rw [h1, h2]
  cases e
  · have ht : Tendsto (fromEnd false) (𝓝 0) (𝓝 (level (!true))) := by
      simpa [ContinuousAt, fromEnd_zero] using (continuous_fromEnd false).continuousAt (x := 0)
    filter_upwards [hQ₁ r hb, ht.eventually (hQ' r)] with t h h'
    exact ⟨h'.1.trans h.1, h'.2.trans h.2⟩
  · exact hQ r ⟨hb, rfl⟩

end Diagram

end RibbonGraphB

end
