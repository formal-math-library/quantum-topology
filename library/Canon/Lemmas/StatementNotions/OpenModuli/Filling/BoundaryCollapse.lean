/-
Neighbourhoods of closed sets of boundary points of a surface.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.CollarRestriction
import Mathlib.Topology.Connected.Clopen

/-!
# Closed sets of boundary points

Let `P` be a closed set of boundary points of a compact surface with finitely many components. The
surface can be pushed off `P` at once, and a neighbourhood of `P` can be moved into `P`, which it
reaches only at the end. The components of `P` are path connected.

## Main results

* `StatementNotions.OpenModuli.exists_push_off`, `StatementNotions.OpenModuli.exists_collapse`.
* `StatementNotions.OpenModuli.joinedIn_of_mem_connectedComponentIn`.
-/

open Set Filter Topology TopManifold
open scoped unitInterval Manifold

noncomputable section

namespace StatementNotions.OpenModuli

/-- A point of the bounding line of the half-plane. -/
private def linePoint (a : ℝ) : EuclideanHalfSpace 2 := ⟨!₂[0, a], by simp⟩

private theorem continuous_linePoint : Continuous linePoint :=
  (by fun_prop : Continuous fun a : ℝ => !₂[(0 : ℝ), a]).subtype_mk _

private theorem linePoint_one (a : ℝ) : (linePoint a).1 1 = a := rfl

private theorem linePoint_eq {z : EuclideanHalfSpace 2} (hz : z.1 0 = 0) :
    linePoint (z.1 1) = z := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [linePoint, hz]

/-- A set of reals which on each side of one of its points is full or empty near the point is a
cone near the point, and a neighbourhood of its other points there. -/
private theorem cone_of_sides {B : Set ℝ} {a₀ : ℝ}
    (h : ∀ κ : ℝ, κ * κ = 1 → ∃ ε > 0, (∀ t ∈ Ioo 0 ε, a₀ + κ * t ∈ B) ∨
      ∀ t ∈ Ioo 0 ε, a₀ + κ * t ∉ B) :
    ∃ ε > 0, ∀ a, |a - a₀| < ε → (∀ l ∈ Ioc (0 : ℝ) 1, a₀ + l * (a - a₀) ∈ B ↔ a ∈ B) ∧
      (a ∈ B → a ≠ a₀ → B ∈ 𝓝 a) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := h 1 (by norm_num)
  obtain ⟨ε₂, hε₂, h₂⟩ := h (-1) (by norm_num)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun a hd => ?_⟩
  rcases eq_or_ne a a₀ with rfl | hne
  · exact ⟨fun l _ => by simp, fun _ h => absurd rfl h⟩
  obtain ⟨κ, ε, hκ, hκa, hB⟩ : ∃ κ ε : ℝ, κ * κ = 1 ∧ κ * (a - a₀) ∈ Ioo 0 ε ∧
      ((∀ t ∈ Ioo 0 ε, a₀ + κ * t ∈ B) ∨ ∀ t ∈ Ioo 0 ε, a₀ + κ * t ∉ B) := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [abs_of_neg (sub_neg.2 hlt)] at hd
      exact ⟨-1, ε₂, by norm_num, ⟨by linarith, by linarith [min_le_right ε₁ ε₂]⟩, h₂⟩
    · rw [abs_of_pos (sub_pos.2 hlt)] at hd
      exact ⟨1, ε₁, by norm_num, ⟨by linarith, by linarith [min_le_left ε₁ ε₂]⟩, h₁⟩
  have hmem : ∀ b : ℝ, a₀ + κ * (κ * (b - a₀)) = b := fun b => by
    rw [← mul_assoc, hκ, one_mul, add_sub_cancel]
  have hscale : ∀ l ∈ Ioc (0 : ℝ) 1, κ * (a₀ + l * (a - a₀) - a₀) ∈ Ioo 0 ε := fun l hl => by
    rw [add_sub_cancel_left, mul_left_comm]
    exact ⟨mul_pos hl.1 hκa.1, (mul_le_of_le_one_left hκa.1.le hl.2).trans_lt hκa.2⟩
  rcases hB with hB | hB
  · have hB' : ∀ b : ℝ, κ * (b - a₀) ∈ Ioo 0 ε → b ∈ B := fun b hb => hmem b ▸ hB _ hb
    exact ⟨fun l hl => iff_of_true (hB' _ (hscale l hl)) (hB' a hκa), fun _ _ =>
      mem_of_superset ((isOpen_Ioo.preimage (by fun_prop : Continuous fun b : ℝ =>
        κ * (b - a₀))).mem_nhds hκa) hB'⟩
  · have hB' : ∀ b : ℝ, κ * (b - a₀) ∈ Ioo 0 ε → b ∉ B := fun b hb => hmem b ▸ hB _ hb
    exact ⟨fun l hl => iff_of_false (hB' _ (hscale l hl)) (hB' a hκa), fun h =>
      absurd h (hB' a hκa)⟩

variable {W : Type*} [TopologicalSpace W] [CompactSpace W] {P : Set W}

/-- A closed set with finitely many components meets a neighbourhood of a point only in the
component of the point. -/
theorem exists_nhds_inter_subset_isPreconnected (hP : IsClosed P) [Finite (ConnectedComponents P)]
    {x : W} (hx : x ∈ P) : ∃ Q ⊆ P, IsPreconnected Q ∧ x ∈ Q ∧ ∀ᶠ y in 𝓝 x, y ∈ P → y ∈ Q := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
  have ho : IsOpen (connectedComponent (⟨x, hx⟩ : P)) := by
    rw [← connectedComponents_preimage_singleton]
    exact (isOpen_discrete _).preimage ConnectedComponents.continuous_coe
  obtain ⟨U, hU, hUx⟩ := isOpen_induced_iff.1 ho
  refine ⟨(↑) '' connectedComponent (⟨x, hx⟩ : P), Subtype.coe_image_subset _ _,
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    ⟨_, mem_connectedComponent, rfl⟩, ?_⟩
  have hxU : x ∈ U := by
    have : (⟨x, hx⟩ : P) ∈ Subtype.val ⁻¹' U := hUx ▸ mem_connectedComponent
    exact this
  filter_upwards [hU.mem_nhds hxU] with y hy hyP
  exact ⟨⟨y, hyP⟩, hUx ▸ (show (⟨y, hyP⟩ : P) ∈ Subtype.val ⁻¹' U from hy), rfl⟩

/-- On each side of a point of `P` the boundary near the point lies in `P` or misses it. -/
private theorem exists_side [T2Space W] (hP : IsClosed P) (hPb : P ⊆ boundary 2 W)
    [Finite (ConnectedComponents P)] {x : W} (hx : x ∈ P)
    (Φ : OpenPartialHomeomorph W (EuclideanHalfSpace 2)) (hxΦ : x ∈ Φ.source) {κ : ℝ}
    (hκ : κ * κ = 1) :
    ∃ ε > 0, (∀ t ∈ Ioo 0 ε, Φ.symm (linePoint ((Φ x).1 1 + κ * t)) ∈ P) ∨
      ∀ t ∈ Ioo 0 ε, Φ.symm (linePoint ((Φ x).1 1 + κ * t)) ∉ P := by
  set a₀ : ℝ := (Φ x).1 1 with ha₀
  have hb : ∀ y ∈ Φ.source, y ∈ P → (Φ y).1 0 = 0 := fun y hy hyP =>
    (mem_boundary_iff_of_mem_source Φ hy).1 (hPb hyP)
  have hx0 : linePoint a₀ = Φ x := linePoint_eq (hb x hxΦ hx)
  obtain ⟨Q, hQP, hQ, hxQ, hQU⟩ := exists_nhds_inter_subset_isPreconnected hP hx
  set q : ℝ → W := fun t => Φ.symm (linePoint (a₀ + κ * t)) with hq
  have hline : Continuous fun t : ℝ => linePoint (a₀ + κ * t) :=
    continuous_linePoint.comp (by fun_prop)
  have hq0 : linePoint (a₀ + κ * 0) = Φ x := by rw [mul_zero, add_zero, hx0]
  obtain ⟨ε₀, hε₀, hball⟩ : ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      linePoint (a₀ + κ * t) ∈ Φ.target ∧ (q t ∈ P → q t ∈ Q) := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), linePoint (a₀ + κ * t) ∈ Φ.target :=
      hline.continuousAt.eventually_mem (Φ.open_target.mem_nhds (hq0 ▸ Φ.map_source hxΦ))
    have h2 : Tendsto q (𝓝 0) (𝓝 x) := by
      have := (Φ.continuousAt_symm (Φ.map_source hxΦ)).tendsto
      rw [Φ.left_inv hxΦ] at this
      exact this.comp (hq0 ▸ hline.tendsto 0)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.eventually hQU))
    exact ⟨ε, hε, fun t ht => h (by simpa using ht)⟩
  have key : ∀ w' w, 0 < w' → w < ε₀ → q w' ∉ P → q w ∉ P → ∀ t ∈ Ioo w' w, q t ∉ P := by
    intro w' w hw' hw hP' hP'' t ht htP
    have htQ : q t ∈ Q := (hball t (by rw [abs_of_pos (hw'.trans ht.1)]; exact ht.2.trans hw)).2 htP
    set O : Set W := Φ.source ∩ Φ ⁻¹' {z | κ * (z.1 1 - a₀) ∈ Ioo w' w} with hO
    have hOo : IsOpen O := Φ.isOpen_inter_preimage
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : EuclideanHalfSpace 2 =>
        κ * (z.1 1 - a₀)))
    have hKc : IsCompact (q '' Icc w' w) := isCompact_Icc.image_of_continuousOn fun s hs =>
      (ContinuousAt.comp (f := fun t => linePoint (a₀ + κ * t)) (Φ.continuousAt_symm (hball s (by
        rw [abs_of_pos (hw'.trans_le hs.1)]
        exact hs.2.trans_lt hw)).1) hline.continuousAt).continuousWithinAt
    have hback : ∀ s : ℝ, κ * (a₀ + κ * s - a₀) = s := fun s => by
      rw [add_sub_cancel_left, ← mul_assoc, hκ, one_mul]
    have hqO : ∀ s ∈ Ioo w' w, q s ∈ O := fun s hs => by
      have hs' := (hball s (by
        rw [abs_of_pos (hw'.trans hs.1)]
        exact hs.2.trans hw)).1
      refine ⟨Φ.map_target hs', ?_⟩
      show κ * ((Φ (Φ.symm _)).1 1 - a₀) ∈ Ioo w' w
      rw [Φ.right_inv hs', linePoint_one, hback]
      exact hs
    have hcov : Q ⊆ O ∪ (q '' Icc w' w)ᶜ := fun y hy => by
      by_cases hyK : y ∈ q '' Icc w' w
      · obtain ⟨s, hs, rfl⟩ := hyK
        refine .inl (hqO s ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩)
        · rintro rfl
          exact hP' (hQP hy)
        · rintro rfl
          exact hP'' (hQP hy)
      · exact .inr hyK
    have hdis : Q ∩ (O ∩ (q '' Icc w' w)ᶜ) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y ⟨hyQ, hyO, hyK⟩
      refine hyK ⟨κ * ((Φ y).1 1 - a₀), Ioo_subset_Icc_self hyO.2, ?_⟩
      show Φ.symm _ = y
      rw [← mul_assoc, hκ, one_mul, add_sub_cancel, linePoint_eq (hb y hyO.1 (hQP hyQ)),
        Φ.left_inv hyO.1]
    rcases isPreconnected_iff_subset_of_disjoint.1 hQ O (q '' Icc w' w)ᶜ hOo
      hKc.isClosed.isOpen_compl hcov hdis with h | h
    · exact absurd (h hxQ).2.1 (by simpa [ha₀] using hw'.le)
    · exact h htQ ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  by_cases hfull : ∃ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioo 0 ε, q t ∈ P
  · obtain ⟨ε, hε, h⟩ := hfull
    exact ⟨ε, hε.1, .inl h⟩
  · push Not at hfull
    obtain ⟨w, hw, hwP⟩ := hfull ε₀ ⟨hε₀, le_rfl⟩
    refine ⟨w, hw.1, .inr fun t ht => ?_⟩
    obtain ⟨w', hw', hwP'⟩ := hfull t ⟨ht.1, (ht.2.trans hw.2).le⟩
    exact key w' w hw'.1 hw.2 hwP' hwP t ⟨hw'.2, ht.2⟩

/-- The half-plane can be scaled near a boundary point until a small half-disc is that point. -/
private theorem exists_scaling {z₀ : EuclideanHalfSpace 2} (hz₀ : z₀.1 0 = 0) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ c : C(I × EuclideanHalfSpace 2, EuclideanHalfSpace 2),
      (∀ s z, ∃ l ∈ Icc (0 : ℝ) 1, (s ≠ 1 → 0 < l) ∧ (c (s, z)).1 = z₀.1 + l • (z.1 - z₀.1)) ∧
      (∀ z, c (0, z) = z) ∧ (∀ s z, ρ ≤ ‖z.1 - z₀.1‖ → c (s, z) = z) ∧
      ∀ z, ‖z.1 - z₀.1‖ ≤ ρ / 2 → c (1, z) = z₀ := by
  set f : I × EuclideanHalfSpace 2 → ℝ := fun q =>
    1 - q.1 * max 0 (min 1 (2 - 2 * ‖q.2.1 - z₀.1‖ / ρ)) with hf
  have hf01 : ∀ q, f q ∈ Icc (0 : ℝ) 1 := fun q => by
    have h0 : (0 : ℝ) ≤ max 0 (min 1 (2 - 2 * ‖q.2.1 - z₀.1‖ / ρ)) := le_max_left _ _
    have h1 := mul_le_one₀ q.1.2.2 h0 (max_le zero_le_one (min_le_left _ _))
    exact ⟨sub_nonneg.2 h1, sub_le_self _ (mul_nonneg q.1.2.1 h0)⟩
  have hv : Continuous fun q : I × EuclideanHalfSpace 2 => q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have hnn : ∀ q : I × EuclideanHalfSpace 2, 0 ≤ (z₀.1 + f q • (q.2.1 - z₀.1)) 0 := fun q => by
    have h2 : 0 ≤ q.2.1 0 := q.2.2
    simpa [hz₀] using mul_nonneg (hf01 q).1 h2
  set g : I × EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun q =>
    ⟨z₀.1 + f q • (q.2.1 - z₀.1), hnn q⟩ with hg
  have hgc : Continuous g := by
    refine Continuous.subtype_mk (?_ : Continuous fun q : I × EuclideanHalfSpace 2 =>
      z₀.1 + f q • (q.2.1 - z₀.1)) _
    fun_prop
  refine ⟨⟨g, hgc⟩, fun s z => ⟨f (s, z), hf01 _, fun hs => ?_, rfl⟩, fun z => Subtype.ext ?_,
    fun s z hz => Subtype.ext ?_, fun z hz => Subtype.ext ?_⟩
  · have hs' : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => hs (Subtype.ext h)
    exact sub_pos.2 ((mul_le_of_le_one_right s.2.1
      (max_le zero_le_one (min_le_left _ _))).trans_lt hs')
  · simp [hg, hf]
  · have h : 2 - 2 * ‖z.1 - z₀.1‖ / ρ ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hρ]
      linarith
    simp [hg, hf, (min_le_right _ _).trans h]
  · have h : 1 ≤ 2 - 2 * ‖z.1 - z₀.1‖ / ρ := by
      rw [le_sub_comm, div_le_iff₀ hρ]
      linarith
    simp [hg, hf, h]

/-- A family of maps of a compact part of a chart, the identity near its edge, extends by the
identity. -/
theorem exists_extension_chart {H : Type*} [TopologicalSpace H] {X : Type*} [TopologicalSpace X]
    [T2Space X] (Φ : OpenPartialHomeomorph X H) {D O : Set H} (hD : IsCompact D)
    (hDt : D ⊆ Φ.target) (hO : IsOpen O) (hOD : O ⊆ D) {c : I × H → H} (hc : Continuous c)
    (hcD : ∀ s, ∀ z ∈ D, c (s, z) ∈ D) (hcO : ∀ s, ∀ z ∈ D, z ∉ O → c (s, z) = z) :
    ∃ F : C(I × X, X), (∀ s, ∀ y ∈ Φ.source, Φ y ∈ D → F (s, y) = Φ.symm (c (s, Φ y))) ∧
      ∀ s y, ¬(y ∈ Φ.source ∧ Φ y ∈ D) → F (s, y) = y := by
  classical
  set K : Set X := Φ.source ∩ Φ ⁻¹' D with hK
  have hKc : IsClosed K := by
    rw [hK, ← Φ.symm_image_eq_source_inter_preimage hDt]
    exact (hD.image_of_continuousOn (Φ.continuousOn_symm.mono hDt)).isClosed
  set V : Set X := (Φ.source ∩ Φ ⁻¹' O)ᶜ with hV
  have hVc : IsClosed V := (Φ.isOpen_inter_preimage hO).isClosed_compl
  set F : I × X → X := fun q => if q.2 ∈ K then Φ.symm (c (q.1, Φ q.2)) else q.2
  have hF1 : ContinuousOn F (univ ×ˢ K) := by
    refine ContinuousOn.congr (f := fun q => Φ.symm (c (q.1, Φ q.2))) ?_ fun q hq => if_pos hq.2
    exact Φ.continuousOn_symm.comp (hc.comp_continuousOn (continuousOn_fst.prodMk
      (Φ.continuousOn.comp continuousOn_snd fun q hq => hq.2.1))) fun q hq => hDt (hcD _ _ hq.2.2)
  have hF2 : ContinuousOn F (univ ×ˢ V) := by
    refine continuousOn_snd.congr fun q hq => ?_
    by_cases hqK : q.2 ∈ K
    · show (if _ then _ else _) = _
      rw [if_pos hqK, hcO _ _ hqK.2 fun h => hq.2 ⟨hqK.1, h⟩, Φ.left_inv hqK.1]
    · exact if_neg hqK
  have hF : Continuous F := by
    rw [← continuousOn_univ, show (univ : Set (I × X)) = univ ×ˢ K ∪ univ ×ˢ V from ?_]
    · exact hF1.union_of_isClosed hF2 (isClosed_univ.prod hKc) (isClosed_univ.prod hVc)
    · refine (eq_univ_of_forall fun q => ?_).symm
      by_cases hq : q.2 ∈ K
      · exact .inl ⟨mem_univ _, hq⟩
      · exact .inr ⟨mem_univ _, fun h => hq ⟨h.1, hOD h.2⟩⟩
  exact ⟨⟨F, hF⟩, fun s y hy hyD => if_pos ⟨hy, hyD⟩, fun s y hy => if_neg hy⟩

variable [T2Space W] [ChartedSpace (EuclideanHalfSpace 2) W] [Finite (ConnectedComponents P)]

/-- In a chart the set `P` is a cone near each of its points, and it is a neighbourhood of its other
points there in the boundary. -/
private theorem exists_cone (hP : IsClosed P) (hPb : P ⊆ boundary 2 W) {x : W} (hx : x ∈ P) :
    ∃ ε > 0, ∀ a : ℝ, |a - (chartAt (EuclideanHalfSpace 2) x x).1 1| < ε →
      (∀ l ∈ Ioc (0 : ℝ) 1, (chartAt (EuclideanHalfSpace 2) x).symm
        (linePoint ((chartAt (EuclideanHalfSpace 2) x x).1 1 +
          l * (a - (chartAt (EuclideanHalfSpace 2) x x).1 1))) ∈ P ↔
        (chartAt (EuclideanHalfSpace 2) x).symm (linePoint a) ∈ P) ∧
      ((chartAt (EuclideanHalfSpace 2) x).symm (linePoint a) ∈ P →
        a ≠ (chartAt (EuclideanHalfSpace 2) x x).1 1 →
        ∀ᶠ b in 𝓝 a, (chartAt (EuclideanHalfSpace 2) x).symm (linePoint b) ∈ P) :=
  cone_of_sides (B := {a | (chartAt (EuclideanHalfSpace 2) x).symm (linePoint a) ∈ P})
    fun _ hκ => exists_side hP hPb hx _ (mem_chart_source _ x) hκ

/-- A neighbourhood of a point of `P` can be squeezed to the point along `P` and the boundary. -/
private theorem exists_squeeze_nhds (hP : IsClosed P) (hPb : P ⊆ boundary 2 W) {x : W} (hx : x ∈ P)
    {U : Set W} (hU : U ∈ 𝓝 x) :
    ∃ F : C(I × W, W), (∀ y, F (0, y) = y) ∧ (∀ s, ∀ y ∈ P, F (s, y) ∈ P) ∧
      (∀ s, s ≠ 1 → ∀ y ∉ P, F (s, y) ∉ P) ∧ (∀ s, ∀ y ∉ U, F (s, y) = y) ∧
      ∀ᶠ y in 𝓝 x, F (1, y) = x := by
  obtain ⟨ε, hε, hcone⟩ := exists_cone hP hPb hx
  set Φ := chartAt (EuclideanHalfSpace 2) x
  have hxΦ : x ∈ Φ.source := mem_chart_source _ x
  have hz₀ : (Φ x).1 0 = 0 := (mem_boundary_iff_of_mem_source Φ hxΦ).1 (hPb hx)
  -- a half-disc in the chart
  obtain ⟨ρ, hρ, hρε, hball⟩ : ∃ ρ > 0, ρ < ε ∧ ∀ z : EuclideanHalfSpace 2,
      ‖z.1 - (Φ x).1‖ ≤ ρ → z ∈ Φ.target ∧ Φ.symm z ∈ U := by
    have h1 : ∀ᶠ z in 𝓝 (Φ x), z ∈ Φ.target ∧ Φ.symm z ∈ U :=
      (Φ.open_target.eventually_mem (Φ.map_source hxΦ)).and
        ((Φ.continuousAt_symm (Φ.map_source hxΦ)).eventually_mem (by rwa [Φ.left_inv hxΦ]))
    rw [show 𝓝 (Φ x) = comap Subtype.val (𝓝 (Φ x).1) from nhds_induced _ _,
      (Metric.nhds_basis_closedBall.comap _).eventually_iff] at h1
    obtain ⟨δ, hδ, h⟩ := h1
    refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), (min_le_right _ _).trans_lt (half_lt_self hε),
      fun z hz => h ?_⟩
    show dist z.1 (Φ x).1 ≤ δ
    rw [dist_eq_norm]
    exact hz.trans (min_le_left _ _)
  obtain ⟨c, hcl, hc0, hcρ, hc1⟩ := exists_scaling hz₀ hρ
  set D : Set (EuclideanHalfSpace 2) := {z | ‖z.1 - (Φ x).1‖ ≤ ρ} with hD
  have hDt : D ⊆ Φ.target := fun z hz => (hball z hz).1
  have hcont : Continuous fun z : EuclideanHalfSpace 2 => ‖z.1 - (Φ x).1‖ :=
    (continuous_subtype_val.sub continuous_const).norm
  have hDc : IsCompact D := by
    have h : D = Subtype.val ⁻¹' Metric.closedBall (Φ x).1 ρ := by
      ext z
      rw [mem_preimage, mem_closedBall_iff_norm]
      rfl
    have hcl : IsClosed {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0} :=
      isClosed_le continuous_const (by fun_prop)
    rw [h]
    exact hcl.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
  have hcD : ∀ s, ∀ z ∈ D, c (s, z) ∈ D := fun s z hz => by
    obtain ⟨l, hl, -, h⟩ := hcl s z
    rw [hD, mem_ofPred_eq, h, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl.2).trans hz
  obtain ⟨F, hFD, hFn⟩ := exists_extension_chart Φ hDc hDt (isOpen_lt hcont continuous_const)
    (fun z hz => le_of_lt (show ‖_‖ < ρ from hz)) c.continuous hcD
    fun s z _ hz => hcρ s z (not_lt.1 hz)
  -- the squeezed points of `P`
  have hmem : ∀ s y, y ∈ Φ.source → Φ y ∈ D → (Φ y).1 0 = 0 → (s ≠ 1 ∨ y ∈ P) →
      (F (s, y) ∈ P ↔ y ∈ P) := fun s y hy hyD hz hs => by
    obtain ⟨l, hl, hl0, h⟩ := hcl s (Φ y)
    have hd : |(Φ y).1 1 - (Φ x).1 1| < ε :=
      (PiLp.norm_apply_le ((Φ y).1 - (Φ x).1) 1).trans_lt (lt_of_le_of_lt hyD hρε)
    have hc : c (s, Φ y) = linePoint ((Φ x).1 1 + l * ((Φ y).1 1 - (Φ x).1 1)) := by
      rw [← linePoint_eq (z := c (s, Φ y)) (by simp [h, hz₀, hz]), h]
      rfl
    rw [hFD s y hy hyD, hc]
    rcases hl.1.eq_or_lt with rfl | hl'
    · rw [zero_mul, add_zero, linePoint_eq hz₀, Φ.left_inv hxΦ]
      exact iff_of_true hx (hs.resolve_left fun hs => (hl0 hs).ne rfl)
    · rw [(hcone _ hd).1 l ⟨hl', hl.2⟩, linePoint_eq hz, Φ.left_inv hy]
  refine ⟨F, fun y => ?_, fun s y hy => ?_, fun s hs y hy => ?_, fun s y hy => hFn s y fun h => ?_,
    ?_⟩
  · by_cases hyK : y ∈ Φ.source ∧ Φ y ∈ D
    · rw [hFD _ y hyK.1 hyK.2, hc0, Φ.left_inv hyK.1]
    · exact hFn _ y hyK
  · by_cases hyK : y ∈ Φ.source ∧ Φ y ∈ D
    · exact (hmem s y hyK.1 hyK.2 ((mem_boundary_iff_of_mem_source Φ hyK.1).1 (hPb hy))
        (.inr hy)).2 hy
    · exact (hFn s y hyK).symm ▸ hy
  · by_cases hyK : y ∈ Φ.source ∧ Φ y ∈ D
    · by_cases hz : (Φ y).1 0 = 0
      · exact fun h => hy ((hmem s y hyK.1 hyK.2 hz (.inl hs)).1 h)
      · have ht : c (s, Φ y) ∈ Φ.target := hDt (hcD _ _ hyK.2)
        obtain ⟨l, -, hl0, h⟩ := hcl s (Φ y)
        refine fun hF => hz ?_
        rw [hFD _ y hyK.1 hyK.2] at hF
        have h0 := (mem_boundary_iff_of_mem_source Φ (Φ.map_target ht)).1 (hPb hF)
        rw [Φ.right_inv ht, h] at h0
        simpa [hz₀, (hl0 hs).ne'] using h0
    · exact (hFn s y hyK).symm ▸ hy
  · exact hy (Φ.left_inv h.1 ▸ (hball _ h.2).2)
  · have h1 : ∀ᶠ y in 𝓝 x, ‖(Φ y).1 - (Φ x).1‖ < ρ / 2 :=
      (hcont.continuousAt.comp (Φ.continuousAt hxΦ)).eventually_lt continuousAt_const
        (by simpa using hρ)
    filter_upwards [h1, Φ.open_source.mem_nhds hxΦ] with y hy hyΦ
    rw [hFD _ y hyΦ (hy.trans (half_lt_self hρ)).le, hc1 _ hy.le, Φ.left_inv hxΦ]

/-- Near a point of `P` the set `P` is a neighbourhood in the boundary of each of its other
points. -/
private theorem eventually_mem_nhdsWithin (hP : IsClosed P) (hPb : P ⊆ boundary 2 W) {x : W}
    (hx : x ∈ P) : ∀ᶠ y in 𝓝[≠] x, y ∈ P → P ∈ 𝓝[boundary 2 W] y := by
  obtain ⟨ε, hε, hcone⟩ := exists_cone hP hPb hx
  set Φ := chartAt (EuclideanHalfSpace 2) x
  have hxΦ : x ∈ Φ.source := mem_chart_source _ x
  have hc : ∀ y ∈ Φ.source, ContinuousAt (fun y => (Φ y).1 1) y := fun y hy =>
    ((by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 1).comp
      continuous_subtype_val).continuousAt.comp (Φ.continuousAt hy)
  have h1 : ∀ᶠ y in 𝓝 x, |(Φ y).1 1 - (Φ x).1 1| < ε :=
    ((hc x hxΦ).sub continuousAt_const).abs.eventually_lt continuousAt_const (by simpa using hε)
  have h0 : ∀ y ∈ Φ.source, y ∈ boundary 2 W → Φ.symm (linePoint ((Φ y).1 1)) = y :=
    fun y hy hyb => by
      rw [linePoint_eq ((mem_boundary_iff_of_mem_source Φ hy).1 hyb), Φ.left_inv hy]
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (Φ.open_source.mem_nhds hxΦ),
    self_mem_nhdsWithin] with y hy hyΦ hyx hyP
  have hne : (Φ y).1 1 ≠ (Φ x).1 1 := fun h =>
    hyx (by rw [mem_singleton_iff, ← h0 y hyΦ (hPb hyP), h, h0 x hxΦ (hPb hx)])
  have h2 := (hc y hyΦ).eventually ((hcone _ hy).2 (by rwa [h0 y hyΦ (hPb hyP)]) hne)
  filter_upwards [nhdsWithin_le_nhds h2, nhdsWithin_le_nhds (Φ.open_source.mem_nhds hyΦ),
    self_mem_nhdsWithin] with b hb hbΦ hbb
  rwa [h0 b hbΦ hbb] at hb

/-- Neighbourhoods of finitely many points of `P` can be squeezed into `P`. -/
private theorem exists_squeeze_finite (hP : IsClosed P) (hPb : P ⊆ boundary 2 W) {A : Set W}
    (hA : A.Finite) (hAP : A ⊆ P) :
    ∃ F : C(I × W, W), (∀ y, F (0, y) = y) ∧ (∀ s, ∀ y ∈ P, F (s, y) ∈ P) ∧
      (∀ s, s ≠ 1 → ∀ y ∉ P, F (s, y) ∉ P) ∧ ∀ x ∈ A, ∀ᶠ y in 𝓝 x, F (1, y) ∈ P := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun _ _ h => h, fun _ _ _ h => h,
      fun x hx => hx.elim⟩
  | @insert x A hxA hA ih =>
    obtain ⟨F, hF0, hFP, hFn, hFA⟩ := ih ((subset_insert x A).trans hAP)
    obtain ⟨U, hU, hUc, hUA⟩ :=
      exists_mem_nhds_isClosed_subset (hA.isClosed.isOpen_compl.mem_nhds hxA)
    obtain ⟨G, hG0, hGP, hGn, hGU, hGx⟩ := exists_squeeze_nhds hP hPb (hAP (mem_insert x A)) hU
    refine ⟨⟨fun q => F (q.1, G q), by fun_prop⟩, fun y => ?_, fun s y hy => hFP s _ (hGP s y hy),
      fun s hs y hy => hFn s hs _ (hGn s hs y hy), ?_⟩
    · exact (congrArg (fun y => F (0, y)) (hG0 y)).trans (hF0 y)
    · rintro a (rfl | ha)
      · filter_upwards [hGx] with y hy
        exact (congrArg (fun y => F (1, y)) hy).symm ▸ hFP 1 _ (hAP (mem_insert a A))
      · filter_upwards [hFA a ha, hUc.isOpen_compl.mem_nhds fun h => hUA h ha] with y hy hyU
        exact (congrArg (fun y => F (1, y)) (hGU 1 y hyU)).symm ▸ hy

/-- A collar of the boundary can be collapsed onto the boundary, which it reaches only at the
end. -/
theorem exists_collar_collapse {X : Type*} [TopologicalSpace X] [CompactSpace X] {n : ℕ} [NeZero n]
    (hX : IsTopologicalManifold n X) :
    ∃ G : C(X × I, X), (∀ x, G (x, 0) = x) ∧ (∀ x ∈ boundary n X, ∀ s, G (x, s) = x) ∧
      (∀ x ∉ boundary n X, ∀ s, s ≠ 1 → G (x, s) ∉ boundary n X) ∧
      ∀ x ∈ boundary n X, ∀ᶠ y in 𝓝 x, G (y, 1) ∈ boundary n X := by
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hX
  set φ : I × I → ℝ := fun p => (1 - p.2) * p.1 + p.2 * max 0 (2 * (p.1 : ℝ) - 1) with hφ
  have hφI : ∀ p, φ p ∈ I := fun p => by
    have h1 : max 0 (2 * (p.1 : ℝ) - 1) ≤ 1 := max_le zero_le_one (by linarith [p.1.2.2])
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.2 p.2.2.2) p.1.2.1)
      (mul_nonneg p.2.2.1 (le_max_left _ _)), ?_⟩
    have h2 := mul_le_mul_of_nonneg_left p.1.2.2 (sub_nonneg.2 p.2.2.2)
    have h3 := mul_le_mul_of_nonneg_left h1 p.2.2.1
    simp only [hφ]
    linarith
  obtain ⟨G, hGk, hGn⟩ := exists_collarPush_map hk hop
    ⟨fun p => ⟨φ p, hφI p⟩, by fun_prop⟩ fun s => Subtype.ext (by simp [hφ]; norm_num)
  have hG : ∀ q τ s, G (k (q, τ), s) = k (q, ⟨φ (τ, s), hφI _⟩) := hGk
  have hk0' : ∀ x (hx : x ∈ boundary n X), k (⟨x, hx⟩, 0) = x := fun x hx => hk0 ⟨x, hx⟩
  refine ⟨G, fun x => ?_, fun x hx s => ?_, fun x hx s hs => ?_, fun x hx => ?_⟩
  · by_cases hxk : x ∈ range k
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hxk
      rw [hG]
      exact congrArg (fun τ => k (q, τ)) (Subtype.ext (by simp [hφ]))
    · exact hGn x hxk 0
  · conv_lhs => rw [← hk0' x hx]
    rw [hG]
    exact (congrArg (fun τ => k (⟨x, hx⟩, τ)) (Subtype.ext (by simp [hφ]))).trans (hk0' x hx)
  · by_cases hxk : x ∈ range k
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hxk
      intro h
      rw [hG] at h
      have h0 : φ (τ, s) = 0 := congrArg Subtype.val (hkY _ _ h)
      have hs' : (0 : ℝ) < 1 - s := sub_pos.2 (lt_of_le_of_ne s.2.2 fun h => hs (Subtype.ext h))
      have hτ : (0 : ℝ) < τ := lt_of_le_of_ne τ.2.1 fun h => hx (by
        rw [show τ = 0 from Subtype.ext h.symm, hk0]
        exact q.2)
      exact absurd h0 (add_pos_of_pos_of_nonneg (mul_pos hs' hτ)
        (mul_nonneg s.2.1 (le_max_left _ _))).ne'
    · rwa [hGn x hxk s]
  · have h1 : IsClosed (k '' {p | (1 / 2 : ℝ) ≤ p.2}) := hk.isClosedMap _
      (isClosed_le continuous_const (by fun_prop))
    have h2 : x ∉ k '' {p | (1 / 2 : ℝ) ≤ p.2} := by
      rintro ⟨⟨q, τ⟩, hτ, rfl⟩
      rw [hkY q τ hx] at hτ
      exact absurd (show (1 / 2 : ℝ) ≤ 0 from hτ) (by norm_num)
    filter_upwards [hop.mem_nhds ⟨(⟨x, hx⟩, 0), by simp, hk0' x hx⟩,
      h1.isOpen_compl.mem_nhds h2] with y hy hy2
    obtain ⟨⟨q, τ⟩, -, rfl⟩ := hy
    have hτ : (τ : ℝ) < 1 / 2 := not_le.1 fun h => hy2 ⟨_, h, rfl⟩
    rw [hG, show (⟨φ (τ, 1), hφI _⟩ : I) = 0 from Subtype.ext (by
      simp only [hφ, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, Set.Icc.coe_zero]
      exact max_eq_left (by linarith)), hk0]
    exact q.2

/-- **Collapsing a neighbourhood of `P`**: a closed set `P` of boundary points with finitely many
components has a neighbourhood that can be moved into `P`, along `P`, which it reaches only at the
end. -/
theorem exists_collapse (hP : IsClosed P) (hPb : P ⊆ boundary 2 W) :
    ∃ F : C(I × W, W), (∀ y, F (0, y) = y) ∧ (∀ s, ∀ y ∈ P, F (s, y) ∈ P) ∧
      (∀ s, s ≠ 1 → ∀ y ∉ P, F (s, y) ∉ P) ∧ ∀ x ∈ P, ∀ᶠ y in 𝓝 x, F (1, y) ∈ P := by
  obtain ⟨G, hG0, hGb, hGn, hG1⟩ := exists_collar_collapse (n := 2) (X := W)
    (isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩)
  -- the end points of `P`
  set A : Set W := {x ∈ P | P ∉ 𝓝[boundary 2 W] x} with hA
  have hAf : A.Finite := by
    by_contra hinf
    obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hP.isCompact
      fun y hy => hy.1
    rw [accPt_iff_frequently_nhdsNE] at hacc
    exact hacc ((eventually_mem_nhdsWithin hP hPb hx).mono fun y hy h => h.2 (hy h.1))
  obtain ⟨F, hF0, hFP, hFn, hFA⟩ := exists_squeeze_finite hP hPb hAf fun x hx => hx.1
  refine ⟨⟨fun q => F (q.1, G (q.2, q.1)), by fun_prop⟩, fun y => ?_, fun s y hy => ?_,
    fun s hs y hy => ?_, fun x hx => ?_⟩
  · exact (congrArg (fun y => F (0, y)) (hG0 y)).trans (hF0 y)
  · exact (congrArg (fun y => F (s, y)) (hGb y (hPb hy) s)).symm ▸ hFP s y hy
  · refine hFn s hs _ fun h => ?_
    by_cases hyb : y ∈ boundary 2 W
    · exact hy (hGb y hyb s ▸ h)
    · exact hGn y hyb s hs (hPb h)
  · have hGx : G (x, 1) = x := hGb x (hPb hx) 1
    have hGt : Tendsto (fun y => G (y, 1)) (𝓝 x) (𝓝 x) := by
      have : Continuous fun y => G (y, 1) := by fun_prop
      simpa [hGx] using this.tendsto x
    by_cases hxA : P ∈ 𝓝[boundary 2 W] x
    · have h := (tendsto_nhdsWithin_iff.2 ⟨hGt, hG1 x (hPb hx)⟩).eventually hxA
      exact h.mono fun y hy => hFP 1 _ hy
    · exact hGt.eventually (hFA x ⟨hx, hxA⟩)

omit [Finite (ConnectedComponents P)] in
/-- The surface can be pushed off `P` at once. -/
theorem exists_push_off (hPb : P ⊆ boundary 2 W) :
    ∃ R : C(W × I, W), (∀ x, R (x, 0) = x) ∧ ∀ x s, R (x, s) ∈ P → s = 0 := by
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar (n := 2) (X := W)
    (isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩)
  obtain ⟨R, hRk, hRn⟩ := exists_collarPush_map hk hop
    ⟨fun p => ⟨max (p.1 : ℝ) ((p.2 : ℝ) / 2), le_max_of_le_left p.1.2.1,
      max_le p.1.2.2 (by linarith [p.2.2.2])⟩, by fun_prop⟩
    fun s => Subtype.ext (max_eq_left (by linarith [s.2.2, show ((1 : I) : ℝ) = 1 from rfl]))
  refine ⟨R, fun x => ?_, fun x s hx => ?_⟩ <;> by_cases hxk : x ∈ range k
  · obtain ⟨⟨q, r⟩, rfl⟩ := hxk
    rw [hRk]
    exact congrArg (fun r => k (q, r)) (Subtype.ext (by simp [r.2.1]))
  · exact hRn x hxk 0
  · obtain ⟨⟨q, r⟩, rfl⟩ := hxk
    rw [hRk] at hx
    have h : max (r : ℝ) ((s : ℝ) / 2) = 0 := congrArg Subtype.val (hkY _ _ (hPb hx))
    exact Subtype.ext (le_antisymm
      (show (s : ℝ) ≤ 0 by linarith [le_max_right (r : ℝ) ((s : ℝ) / 2)]) s.2.1)
  · rw [hRn x hxk] at hx
    exact absurd ⟨(⟨x, hPb hx⟩, 0), hk0 _⟩ hxk

/-- The components of `P` are path connected. -/
theorem joinedIn_of_mem_connectedComponentIn (hP : IsClosed P) (hPb : P ⊆ boundary 2 W) {x y : W}
    (hx : x ∈ P) (hy : y ∈ connectedComponentIn P x) : JoinedIn P x y := by
  refine isPreconnected_connectedComponentIn.induction₂ (JoinedIn P) (fun z hz => ?_)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) (mem_connectedComponentIn hx) hy
  obtain ⟨F, hF0, hFP, -, -, hF1⟩ :=
    exists_squeeze_nhds hP hPb (connectedComponentIn_subset _ _ hz) univ_mem
  filter_upwards [nhdsWithin_le_nhds hF1, self_mem_nhdsWithin] with w hw hwP
  exact .symm ⟨⟨⟨fun s => F (s, w), by fun_prop⟩, hF0 w, hw⟩, fun s =>
    hFP s w (connectedComponentIn_subset _ _ hwP)⟩

end StatementNotions.OpenModuli
