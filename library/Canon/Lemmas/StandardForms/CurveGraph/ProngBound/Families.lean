/-
Invariant families of pieces and the distance of compact sets from the stars.
-/
import Canon.Lemmas.Surface.FlatCover.Parity.Side
import Canon.Lemmas.Surface.FlatCover.Star

/-!
# Invariant families of pieces

The translates of a family of pieces under the deck transformations form an invariant family.
When the ends of the pieces are translates of labelled points, each label with an even number of
pieces, every point has an even number of ends, and the translate of a side function is a side
function.

* `StandardForms.CurveGraph.orbit`, `even_ends_orbit`, `IsSideOn.comp_smul`.
* `StandardForms.CurveGraph.exists_outsideStars`, `exists_nhds_notMem_cusp`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X E : Type*} [Group G] [MulAction G X]

/-- The translates of a family of pieces. -/
def orbit (G : Type*) [Group G] [MulAction G X] (b : E → ℝ → X) : G × E → ℝ → X :=
  fun p t => p.1 • b p.2 t

variable {b : E → ℝ → X} {a : E → ℝ} {x : X}

/-- Translating the point translates the passages of an invariant family. -/
theorem multiplicity_orbit_smul (γ : G) :
    multiplicity (orbit G b) (fun p => a p.2) (γ • x) =
      multiplicity (orbit G b) (fun p => a p.2) x := by
  refine Set.ncard_congr (fun p _ => ((γ⁻¹ * p.1.1, p.1.2), p.2))
    (fun p hp => ⟨hp.1, ?_⟩) ?_ fun p hp => ⟨((γ * p.1.1, p.1.2), p.2), ⟨hp.1, ?_⟩, by simp⟩
  · have h : p.1.1 • b p.1.2 p.2 = γ • x := hp.2
    show (γ⁻¹ * p.1.1) • b p.1.2 p.2 = x
    rw [mul_smul, h, inv_smul_smul]
  · rintro ⟨⟨δ, i⟩, t⟩ ⟨⟨δ', i'⟩, t'⟩ - - h
    simpa using h
  · have h : p.1.1 • b p.1.2 p.2 = x := hp.2
    show (γ * p.1.1) • b p.1.2 p.2 = γ • x
    rw [mul_smul, h]

/-- An invariant family has invariant points. -/
theorem smul_mem_pieceSet_orbit {γ : G} :
    γ • x ∈ pieceSet (orbit G b) (fun p => a p.2) ↔ x ∈ pieceSet (orbit G b) fun p => a p.2 := by
  simp only [pieceSet, orbit, mem_iUnion, mem_image, Prod.exists]
  constructor
  · rintro ⟨δ, i, t, ht, e⟩
    exact ⟨γ⁻¹ * δ, i, t, ht, by rw [mul_smul, e, inv_smul_smul]⟩
  · rintro ⟨δ, i, t, ht, rfl⟩
    exact ⟨γ * δ, i, t, ht, mul_smul _ _ _⟩

/-- **Even labels give even ends.** -/
theorem even_ends_orbit {V : Type*} (pos : V → X) (v₀ v₁ : E → V) (c₀ c₁ : E → G)
    (ha : ∀ i, 0 ≤ a i) (h₀ : ∀ i, b i 0 = c₀ i • pos (v₀ i))
    (h₁ : ∀ i, b i (a i) = c₁ i • pos (v₁ i))
    (heven : ∀ v, Even ({i | v₀ i = v}.ncard + {i | v₁ i = v}.ncard))
    (hfin : (passages (orbit G b) (fun p => a p.2) x).Finite) :
    Even (ends (orbit G b) (fun p => a p.2) x) := by
  classical
  set g := orbit G b with hg
  -- the pieces at `x`, and their labels
  have key : ∀ (c : E → G) (v : E → V) (t : E → ℝ), (∀ i, t i ∈ Icc 0 (a i)) →
      (∀ i, b i (t i) = c i • pos (v i)) →
      ∃ S : Finset (G × E), {p ∈ passages g (fun p => a p.2) x | p.2 = t p.1.2}.ncard = S.card ∧
        (∀ w ∈ S.image (fun p => (p.1 * c p.2, v p.2)), w.1 • pos w.2 = x) ∧
        ∀ W : Finset (G × V), S.image (fun p => (p.1 * c p.2, v p.2)) ⊆ W →
          (∀ w ∈ W, w.1 • pos w.2 = x) → S.card = ∑ w ∈ W, {i | v i = w.2}.ncard := by
    intro c v t ht hv
    set A : Set (G × E) := {p | g p (t p.2) = x}
    have hA : A.Finite := Finite.of_finite_image
      (hfin.subset (show (fun p => (p, t p.2)) '' A ⊆ _ from
        image_subset_iff.2 fun p hp => ⟨ht _, hp⟩)) fun p _ q _ h => (Prod.ext_iff.1 h).1
    have hlab : ∀ p : G × E, g p (t p.2) = (p.1 * c p.2) • pos (v p.2) := fun p => by
      simp only [hg, orbit, hv, mul_smul]
    refine ⟨hA.toFinset, ?_, fun w hw => ?_, fun W hW hWx => ?_⟩
    · rw [← ncard_eq_toFinset_card A hA]
      refine Set.ncard_congr (fun p _ => p.1) (fun p hp => ?_) ?_
        fun p hp => ⟨(p, t p.2), ⟨⟨ht _, hp⟩, rfl⟩, rfl⟩
      · show g p.1 (t p.1.2) = x
        rw [← hp.2]
        exact hp.1.2
      · rintro ⟨p, s⟩ ⟨q, s'⟩ hp hq (rfl : p = q)
        simp [show s = _ from hp.2, show s' = _ from hq.2]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hw
      rw [← hlab]
      exact hA.mem_toFinset.1 hp
    · rw [Finset.card_eq_sum_card_fiberwise (t := W) fun p hp => hW (Finset.mem_image_of_mem _ hp)]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← ncard_coe_finset]
      refine Set.ncard_congr (fun p _ => p.2) (fun p hp => ?_) ?_ fun i hi => ?_
      · simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq] at hp
        exact (Prod.ext_iff.1 hp.2).2
      · rintro ⟨δ, i⟩ ⟨δ', i'⟩ hp hq (rfl : i = i')
        simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq] at hp hq
        exact Prod.ext (mul_right_cancel ((Prod.ext_iff.1 hp.2).1.trans
          (Prod.ext_iff.1 hq.2).1.symm)) rfl
      · simp only [mem_ofPred_eq] at hi
        refine ⟨(w.1 * (c i)⁻¹, i), ?_, rfl⟩
        simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq]
        refine ⟨?_, Prod.ext (by simp) hi⟩
        show g (w.1 * (c i)⁻¹, i) (t i) = x
        rw [hlab]
        simp only [inv_mul_cancel_right, hi]
        exact hWx w hw
  obtain ⟨S₀, hS₀, x₀, k₀⟩ := key c₀ v₀ (fun _ => 0) (fun i => ⟨le_rfl, ha i⟩) h₀
  obtain ⟨S₁, hS₁, x₁, k₁⟩ := key c₁ v₁ a (fun i => ⟨ha i, le_rfl⟩) h₁
  set W := (S₀.image fun p => (p.1 * c₀ p.2, v₀ p.2)) ∪ S₁.image fun p => (p.1 * c₁ p.2, v₁ p.2)
  have hW : ∀ w ∈ W, w.1 • pos w.2 = x := fun w hw =>
    (Finset.mem_union.1 hw).elim (x₀ w) (x₁ w)
  rw [ends, hS₀, hS₁, k₀ W Finset.subset_union_left hW, k₁ W Finset.subset_union_right hW,
    ← Finset.sum_add_distrib]
  exact Finset.even_sum _ fun w _ => heven w.2

variable [TopologicalSpace X] {D : FlatCover G X}

/-- **The translate of a side function is a side function.** -/
theorem IsSideOn.comp_smul [ContinuousConstSMul G X] {f : X → ℤˣ}
    (hf : D.IsSideOn (orbit G b) (fun p => a p.2) f univ) (γ : G) :
    D.IsSideOn (orbit G b) (fun p => a p.2) (fun y => f (γ • y)) univ := by
  set L := pieceSet (orbit G b) fun p => a p.2
  have hc : Continuous fun y : X => γ • y := continuous_const_smul γ
  refine ⟨fun y _ hy => hc.continuousAt.eventually
    (hf.eventually_eq _ (mem_univ _) (mt smul_mem_pieceSet_orbit.1 hy)), ?_⟩
  intro y _ e d n hl hn
  obtain ⟨e', he', hye'⟩ := D.exists_chart (γ • y) (FlatCover.point_ne_smul (fun q hq =>
    D.notMem_source q y hq e hl.mem_charts hl.mem_source) γ)
  obtain ⟨σ, c, hread⟩ := D.exists_reading (D.natural_smul (D.isNatural_symm hl.mem_charts) γ)
    (e.map_source hl.mem_source) he' (by rwa [e.left_inv hl.mem_source])
  rw [e.open_target.nhdsWithin_eq (e.map_source hl.mem_source)] at hread
  -- the reading of the translate in the second chart
  have hev : ∀ᶠ z in 𝓝 y, e' (γ • z) = ((σ : ℤ) : ℂ) * e z + c := by
    filter_upwards [(e.continuousAt hl.mem_source).eventually hread,
      e.open_source.mem_nhds hl.mem_source] with z hz hzs
    rw [e.left_inv hzs] at hz
    exact hz.2
  have hd : ∀ᶠ z in 𝓝 y, d (e' (γ • z)) - d (e' (γ • y)) = ((σ : ℤ) : ℝ) * (d (e z) - d (e y)) := by
    filter_upwards [hev] with z hz
    rw [hz, hev.self_of_nhds]
    rcases hl.coord with rfl | rfl <;> simp <;> ring
  have hσ0 : ((σ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast σ.ne_zero
  have hback : Tendsto (fun z : X => γ⁻¹ • z) (𝓝 (γ • y)) (𝓝 y) :=
    (continuous_const_smul γ⁻¹).tendsto' _ _ (inv_smul_smul γ y)
  have hl' : D.IsLine L e' d (γ • y) := by
    refine ⟨he', hye', hl.coord, ?_⟩
    filter_upwards [hback.eventually (hl.eventually_iff.and hd)] with z ⟨h1, h2⟩
    rw [← smul_mem_pieceSet_orbit (γ := γ⁻¹), h1, ← sub_eq_zero,
      ← sub_eq_zero (a := d (e' z))]
    rw [smul_inv_smul] at h2
    rw [h2, mul_eq_zero, or_iff_right hσ0]
  have hn' : ∀ᶠ z in 𝓝[≠] (γ • y), z ∈ L → multiplicity (orbit G b) (fun p => a p.2) z = n := by
    rw [eventually_nhdsWithin_iff] at hn ⊢
    filter_upwards [hback.eventually hn] with z hz hne hzL
    rw [← multiplicity_orbit_smul γ⁻¹]
    exact hz (fun h => hne (inv_smul_eq_iff.1 h)) (smul_mem_pieceSet_orbit.2 hzL)
  obtain ⟨τ, hτ⟩ := hf.flipsIn _ (mem_univ _) e' d n hl' hn'
  have hne : ∀ᶠ z in 𝓝 y, z ∉ L → d (e z) ≠ d (e y) :=
    hl.eventually_iff.mono fun z hz hzL h => hzL (hz.2 h)
  have hev' := (hc.continuousAt.eventually hτ).and (hd.and hne)
  rcases Int.units_eq_one_or σ with rfl | rfl
  · refine ⟨τ, hev'.mono fun z ⟨h1, h2, _⟩ hzL => ?_⟩
    simp only [Units.val_one, Int.cast_one, one_mul] at h2
    show f (γ • z) = _
    rw [h1 (mt smul_mem_pieceSet_orbit.1 hzL)]
    exact congrArg (τ * ·) (if_congr (by constructor <;> intro <;> linarith) rfl rfl)
  · refine ⟨τ * (-1) ^ n, hev'.mono fun z ⟨h1, h2, h3⟩ hzL => ?_⟩
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h2
    show f (γ • z) = _
    rw [h1 (mt smul_mem_pieceSet_orbit.1 hzL)]
    rcases lt_or_gt_of_ne (h3 hzL) with hlt | hgt
    · rw [if_pos hlt, if_neg (by linarith), mul_one, mul_assoc, Int.units_mul_self, mul_one]
    · rw [if_neg hgt.not_gt, if_pos (by linarith), mul_one]

variable [T2Space X]

/-- A neighbourhood of a regular point keeps away from the stars. -/
theorem exists_nhds_outsideStars (hx : ∀ q, D.point q ≠ some x) :
    ∃ U ∈ 𝓝 x, ∃ s > 0, s ≤ D.radius ∧ ∀ y ∈ U, D.OutsideStars s y := by
  obtain ⟨e, he, hxe⟩ := D.exists_chart x hx
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hxe)
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x) (R / 2), inter_mem (e.open_source.mem_nhds hxe)
    ((e.continuousAt hxe).preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hR))),
    min (R / 2) D.radius, lt_min (half_pos hR) D.radius_pos, min_le_right _ _, fun y hy => ?_⟩
  rw [← e.left_inv hy.1]
  refine outsideStars_of_isNatural ((D.isNatural_symm he).mono fun z hz => hsub ?_) (half_pos hR)
    (min_le_left _ _) (min_le_right _ _)
  have h1 := Metric.mem_ball.1 hz
  have h2 : dist (e y) (e x) < R / 2 := hy.2
  exact Metric.mem_ball.2 ((dist_triangle _ (e y) _).trans_lt (by linarith))

/-- **A compact set of regular points keeps away from the stars.** -/
theorem exists_outsideStars {K : Set X} (hK : IsCompact K)
    (hreg : ∀ y ∈ K, ∀ q, D.point q ≠ some y) :
    ∃ s > 0, s ≤ D.radius ∧ ∀ y ∈ K, D.OutsideStars s y := by
  refine hK.induction_on (p := fun K => ∃ s > 0, s ≤ D.radius ∧ ∀ y ∈ K, D.OutsideStars s y)
    ⟨D.radius, D.radius_pos, le_rfl, fun y h => h.elim⟩
    (fun A B hAB ⟨s, hs, hs', h⟩ => ⟨s, hs, hs', fun y hy => h y (hAB hy)⟩) ?_ fun y hy => ?_
  · rintro A B ⟨s, hs, hs', h⟩ ⟨t, ht, ht', h'⟩
    exact ⟨min s t, lt_min hs ht, (min_le_left _ _).trans hs', fun y hy => hy.elim
      (fun hy => ⟨(h y hy).1, fun q k z hz =>
        (h y hy).2 q k z (quarterDisc_mono (min_le_left _ _) hz)⟩)
      fun hy => ⟨(h' y hy).1, fun q k z hz =>
        (h' y hy).2 q k z (quarterDisc_mono (min_le_right _ _) hz)⟩⟩
  · obtain ⟨U, hU, s, hs, hs', h⟩ := exists_nhds_outsideStars (hreg y hy)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, s, hs, hs', h⟩

/-- **Every point has a neighbourhood away from the small stars of the cusps.** -/
theorem exists_nhds_notMem_cusp (D : FlatCover G X) (x : X) :
    ∃ U ∈ 𝓝 x, ∃ s > 0, ∀ y ∈ U, ∀ q, D.point q = none → ∀ k, ∀ z ∈ quarterDisc s,
      D.quarter q k z ≠ y := by
  by_cases hx : ∀ q, D.point q ≠ some x
  · obtain ⟨U, hU, s, hs, -, h⟩ := exists_nhds_outsideStars hx
    exact ⟨U, hU, s, hs, fun y hy q _ k z hz => (h y hy).2 q k z hz⟩
  push Not at hx
  obtain ⟨q₀, hq₀⟩ := hx
  refine ⟨_, D.mem_nhds_point q₀ x hq₀ (D.radius / 2)
    ⟨half_pos D.radius_pos, half_lt_self D.radius_pos⟩, D.radius, D.radius_pos,
    fun y hy q hq k z hz e => ?_⟩
  rcases hy with rfl | hy
  · exact D.quarter_ne_point q k hz hq₀ e
  · obtain ⟨k', z', hz', rfl⟩ := mem_iUnion.1 hy
    obtain ⟨rfl, -⟩ := quarter_eq_quarter hz
      (quarterDisc_mono (half_le_self D.radius_pos.le) hz') e
    simp [hq] at hq₀

end StandardForms.CurveGraph
