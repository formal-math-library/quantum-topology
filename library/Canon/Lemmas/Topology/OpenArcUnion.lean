/-
Two open arcs of a Hausdorff space that meet: their union is an open arc or a circle.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Two open arcs that meet

An open arc of a space `X` is the range of an open embedding `ℝ → X`.  If two open arcs of a
Hausdorff space meet, their union is again an open arc or it is a circle, the range of an
embedding of `Circle`: `OpenArc.exists_isOpenEmbedding_union_or_circle`.

The proof.  Let `φ`, `ψ` parametrise the two arcs, neither containing the other.  The parameters
of `φ` outside the arc of `ψ` form a closed interval `K` (`ordConnected_setOf_notMem_range`: a
bounded piece of the overlap with both ends outside would be mapped onto the whole arc of `ψ`,
by a clopen argument).  After reversing `φ` or `ψ` the interval `K` has a last point `a` and the
transition `θ = ψ⁻¹ ∘ φ` increases on `Ioi a`, where it tends to `-∞` at `a`
(`eventually_ne_of_notMem_range`).  If `K = Iic a` the two arcs are glued along one end into an
open arc (`exists_isOpenEmbedding_of_end`); if `K = Icc b a` they overlap at both ends, and two
compact pieces of them, which meet in their end points only, are glued into a circle
(`exists_isEmbedding_circle_of_ends`).
-/

open Topology

namespace OpenArc

section arcs

open Set Filter

variable {X : Type*} [TopologicalSpace X]

/-- A continuous injective real function on an interval is strictly monotone or strictly
antitone on it. -/
private theorem strictMonoOn_or_strictAntiOn_of_ordConnected {f : ℝ → ℝ} {S : Set ℝ}
    (hS : S.OrdConnected) (hc : ContinuousOn f S) (hi : InjOn f S) :
    StrictMonoOn f S ∨ StrictAntiOn f S := by
  by_cases h : ∃ x ∈ S, ∃ y ∈ S, x < y ∧ f x < f y
  · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hf₀⟩ := h
    left
    intro x hx y hy hxy
    have hm : min x x₀ ∈ S := by rcases min_choice x x₀ with h | h <;> rw [h] <;> assumption
    have hM : max y y₀ ∈ S := by rcases max_choice y y₀ with h | h <;> rw [h] <;> assumption
    have hsub : Icc (min x x₀) (max y y₀) ⊆ S := hS.out hm hM
    have hmM : min x x₀ ≤ max y y₀ := (min_le_left _ _).trans (hxy.le.trans (le_max_left _ _))
    have hx' : x ∈ Icc (min x x₀) (max y y₀) := ⟨min_le_left _ _, hxy.le.trans (le_max_left _ _)⟩
    have hy' : y ∈ Icc (min x x₀) (max y y₀) := ⟨(min_le_left _ _).trans hxy.le, le_max_left _ _⟩
    have hx₀' : x₀ ∈ Icc (min x x₀) (max y y₀) :=
      ⟨min_le_right _ _, hxy₀.le.trans (le_max_right _ _)⟩
    have hy₀' : y₀ ∈ Icc (min x x₀) (max y y₀) :=
      ⟨(min_le_right _ _).trans hxy₀.le, le_max_right _ _⟩
    rcases (hc.mono hsub).strictMonoOn_of_injOn_Icc' hmM (hi.mono hsub) with h | h
    · exact h hx' hy' hxy
    · exact absurd (h hx₀' hy₀' hxy₀) (not_lt.2 hf₀.le)
  · right
    intro x hx y hy hxy
    push Not at h
    exact lt_of_le_of_ne (h x hx y hy hxy) (fun he => hxy.ne' (hi hy hx he))

/-- If the arc of `ψ` is not contained in the arc of `φ`, the parameters of `φ` outside the arc
of `ψ` form an interval. -/
private theorem ordConnected_setOf_notMem_range [T2Space X] {φ ψ : ℝ → X}
    (hφ : IsOpenEmbedding φ) (hψ : IsOpenEmbedding ψ) (hVU : ¬ range ψ ⊆ range φ) :
    {s | φ s ∉ range ψ}.OrdConnected := by
  refine ⟨fun a ha b hb t ht => ?_⟩
  by_contra htK
  apply hVU
  have htI : φ t ∈ range ψ := not_not.1 htK
  set S : Set ℝ := {s | φ s ∈ range ψ} ∩ Ioo a b with hS
  set T : Set ℝ := ψ ⁻¹' (φ '' S) with hT
  have hTo : IsOpen T :=
    (hφ.isOpenMap _ ((hψ.isOpen_range.preimage hφ.continuous).inter isOpen_Ioo)).preimage
      hψ.continuous
  have hTeq : T = ψ ⁻¹' (φ '' Icc a b) := by
    ext u
    constructor
    · rintro ⟨s, ⟨-, hs⟩, hsu⟩
      exact ⟨s, Ioo_subset_Icc_self hs, hsu⟩
    · rintro ⟨s, hs, hsu⟩
      have hsI : φ s ∈ range ψ := ⟨u, hsu.symm⟩
      have hsa : a ≠ s := fun h => ha (h ▸ hsI)
      have hsb : s ≠ b := fun h => hb (h ▸ hsI)
      exact ⟨s, ⟨hsI, lt_of_le_of_ne hs.1 hsa, lt_of_le_of_ne hs.2 hsb⟩, hsu⟩
  have hTc : IsClosed T := by
    rw [hTeq]
    exact ((isCompact_Icc.image hφ.continuous).isClosed).preimage hψ.continuous
  have hTne : T.Nonempty := by
    have hta : a ≠ t := fun h => ha (h ▸ htI)
    have htb : t ≠ b := fun h => hb (h ▸ htI)
    obtain ⟨u, hu⟩ := htI
    exact ⟨u, t, ⟨⟨u, hu⟩, lt_of_le_of_ne ht.1 hta, lt_of_le_of_ne ht.2 htb⟩, hu.symm⟩
  have hTu : T = univ := IsClopen.eq_univ ⟨hTc, hTo⟩ hTne
  rintro _ ⟨u, rfl⟩
  have hu : u ∈ T := hTu ▸ mem_univ u
  obtain ⟨s, -, hs⟩ := hu
  exact ⟨s, hs⟩

/-- Near a parameter of `φ` outside the arc of `ψ`, the arc of `φ` avoids every compact piece of
the arc of `ψ`. -/
private theorem eventually_ne_of_notMem_range [T2Space X] {φ ψ : ℝ → X} (hφ : Continuous φ)
    (hψ : Continuous ψ) {a : ℝ} (ha : φ a ∉ range ψ) (m M : ℝ) :
    ∀ᶠ t in 𝓝 a, ∀ u ∈ Icc m M, φ t ≠ ψ u := by
  have hcl : IsClosed (ψ '' Icc m M) := (isCompact_Icc.image hψ).isClosed
  have hmem : φ a ∈ (ψ '' Icc m M)ᶜ := fun ⟨u, _, hu⟩ => ha ⟨u, hu⟩
  filter_upwards [hφ.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hmem)] with t ht
  intro u hu h
  exact ht ⟨u, hu, h.symm⟩

/-- Gluing two open arcs along a common end: if the arc of `φ` meets the arc of `ψ` exactly in
`φ '' Ioi a`, where `φ = ψ ∘ θ` for a strictly increasing `θ` whose values fill everything below
each of them, then the union of the two arcs is an open arc. -/
private theorem exists_isOpenEmbedding_of_end {φ ψ : ℝ → X} (hφ : IsOpenEmbedding φ)
    (hψ : IsOpenEmbedding ψ) {a : ℝ} {θ : ℝ → ℝ} (h1 : ∀ s, φ s ∈ range ψ → a < s)
    (h2 : ∀ s, a < s → ψ (θ s) = φ s) (h3 : StrictMonoOn θ (Ioi a))
    (h4 : ∀ t, a < t → ∀ u < θ t, ∃ s, a < s ∧ θ s = u) :
    ∃ χ : ℝ → X, IsOpenEmbedding χ ∧ range χ = range φ ∪ range ψ := by
  obtain ⟨t₀, hat₀⟩ : ∃ t₀, a < t₀ := ⟨a + 1, by linarith⟩
  let χ : ℝ → X := fun t => if t ≤ t₀ then φ t else ψ (θ t₀ + (t - t₀))
  have hχle : ∀ t ≤ t₀, χ t = φ t := fun t ht => if_pos ht
  have hχge : ∀ t, t₀ ≤ t → χ t = ψ (θ t₀ + (t - t₀)) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [hχle _ le_rfl, sub_self, add_zero, h2 _ hat₀]
    · exact if_neg (not_le.2 ht)
  have hcont : Continuous χ := by
    refine Continuous.if_le hφ.continuous (hψ.continuous.comp (by fun_prop)) continuous_id
      continuous_const ?_
    intro t ht
    rw [ht, sub_self, add_zero, h2 _ hat₀]
  have key : ∀ s t, s ≤ t → χ s = χ t → s = t := by
    intro s t hst h
    rcases le_or_gt t t₀ with htt | htt
    · rw [hχle s (hst.trans htt), hχle t htt] at h
      exact hφ.injective h
    · rcases le_or_gt s t₀ with hss | hss
      · rw [hχle s hss, hχge t htt.le] at h
        have hs : a < s := h1 s ⟨_, h.symm⟩
        have h5 : θ s = θ t₀ + (t - t₀) := hψ.injective ((h2 s hs).trans h)
        have h6 : θ s ≤ θ t₀ := h3.monotoneOn hs hat₀ hss
        linarith
      · rw [hχge s hss.le, hχge t htt.le] at h
        have h5 := hψ.injective h
        linarith
  have hinj : Function.Injective χ := by
    intro s t h
    rcases le_total s t with hst | hst
    · exact key s t hst h
    · exact (key t s hst h.symm).symm
  have hrange : range χ = range φ ∪ range ψ := by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      rcases le_or_gt t t₀ with h | h
      · exact Or.inl ⟨t, (hχle t h).symm⟩
      · exact Or.inr ⟨_, (hχge t h.le).symm⟩
    · rintro x (⟨s, rfl⟩ | ⟨u, rfl⟩)
      · rcases le_or_gt s t₀ with h | h
        · exact ⟨s, hχle s h⟩
        · have hs : a < s := hat₀.trans h
          have hθ : θ t₀ < θ s := h3 hat₀ hs h
          refine ⟨t₀ + (θ s - θ t₀), ?_⟩
          rw [hχge _ (by linarith), ← h2 s hs]
          congr 1
          ring
      · rcases lt_or_ge u (θ t₀) with h | h
        · obtain ⟨s, hs, rfl⟩ := h4 t₀ hat₀ u h
          have hst : s < t₀ := (h3.lt_iff_lt hs hat₀).1 h
          exact ⟨s, (hχle s hst.le).trans (h2 s hs).symm⟩
        · refine ⟨t₀ + (u - θ t₀), ?_⟩
          rw [hχge _ (by linarith)]
          congr 1
          ring
  refine ⟨χ, IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj ?_, hrange⟩
  rw [isOpenMap_iff_nhds_le]
  intro t
  rcases lt_trichotomy t t₀ with h | rfl | h
  · have h5 : χ =ᶠ[𝓝 t] φ := by
      filter_upwards [Iio_mem_nhds h] with s hs using hχle s (le_of_lt hs)
    rw [Filter.map_congr h5, hχle t h.le, hφ.map_nhds_eq]
  · rw [Filter.le_map_iff]
    intro N hN
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
    obtain ⟨t₁, hat₁, ht₁, ht₁ε⟩ : ∃ t₁, a < t₁ ∧ t₁ < t ∧ t - ε < t₁ :=
      ⟨max ((a + t) / 2) (t - ε / 2), lt_max_of_lt_left (by linarith),
        max_lt (by linarith) (by linarith), lt_max_of_lt_right (by linarith)⟩
    have hθ₁ : θ t₁ < θ t := h3 hat₁ hat₀ ht₁
    have hopen : IsOpen (ψ '' Ioo (θ t₁) (θ t + ε)) := hψ.isOpenMap _ isOpen_Ioo
    refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
    · exact ⟨θ t, ⟨hθ₁, by linarith⟩, by rw [hχle t le_rfl, h2 _ hat₀]⟩
    · rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
      rcases lt_or_ge u (θ t) with h | h
      · obtain ⟨s, hs, rfl⟩ := h4 t hat₀ u h
        have hst : s < t := (h3.lt_iff_lt hs hat₀).1 h
        have hst₁ : t₁ < s := (h3.lt_iff_lt hat₁ hs).1 hu1
        refine ⟨s, hεN ?_, (hχle s hst.le).trans (h2 s hs).symm⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      · refine ⟨t + (u - θ t), hεN ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith
        · rw [hχge _ (by linarith)]
          congr 1
          ring
  · have h5 : χ =ᶠ[𝓝 t] fun s => ψ (θ t₀ + (s - t₀)) := by
      filter_upwards [Ioi_mem_nhds h] with s hs using hχge s (le_of_lt hs)
    have h6 : Filter.map (fun s : ℝ => θ t₀ + (s - t₀)) (𝓝 t) = 𝓝 (θ t₀ + (t - t₀)) := by
      have h7 := (Homeomorph.addLeft (θ t₀ - t₀)).map_nhds_eq t
      have h8 : (fun s : ℝ => θ t₀ + (s - t₀)) = ⇑(Homeomorph.addLeft (θ t₀ - t₀)) := by
        funext s
        simp only [Homeomorph.coe_addLeft]
        ring
      rw [h8, h7]
      congr 1
      simp only [Homeomorph.coe_addLeft]
      ring
    rw [Filter.map_congr h5, hχge t h.le]
    have h9 : (fun s => ψ (θ t₀ + (s - t₀))) = ψ ∘ fun s : ℝ => θ t₀ + (s - t₀) := rfl
    rw [h9, ← Filter.map_map, h6, hψ.map_nhds_eq]

/-- Gluing two compact arcs along their end points: if `φ '' Icc t₁ t₂` and `ψ '' Icc u₂ u₁`
cover the arcs of `φ` and `ψ` and meet only in their two common end points, the union of the two
arcs is a circle. -/
private theorem exists_isEmbedding_circle_of_ends [T2Space X] {φ ψ : ℝ → X}
    (hφ : Continuous φ) (hφi : Function.Injective φ) (hψ : Continuous ψ)
    (hψi : Function.Injective ψ) {t₁ t₂ u₁ u₂ : ℝ} (ht : t₁ < t₂) (hu : u₂ < u₁)
    (h1 : φ t₁ = ψ u₁) (h2 : φ t₂ = ψ u₂)
    (hcov : range φ ∪ range ψ ⊆ φ '' Icc t₁ t₂ ∪ ψ '' Icc u₂ u₁)
    (hmeet : ∀ s ∈ Icc t₁ t₂, ∀ u ∈ Ioo u₂ u₁, φ s ≠ ψ u) :
    ∃ γ : Circle → X, IsEmbedding γ ∧ range γ = range φ ∪ range ψ := by
  let f : ℝ → X := fun x =>
    if x ≤ 1 then φ (t₁ + x * (t₂ - t₁)) else ψ (u₂ + (x - 1) * (u₁ - u₂))
  have hfle : ∀ x ≤ 1, f x = φ (t₁ + x * (t₂ - t₁)) := fun x hx => if_pos hx
  have hfge : ∀ x, 1 ≤ x → f x = ψ (u₂ + (x - 1) * (u₁ - u₂)) := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hx
    · rw [hfle _ le_rfl, sub_self, zero_mul, add_zero, ← h2]
      congr 1
      ring
    · exact if_neg (not_le.2 hx)
  have hcont : Continuous f := by
    refine Continuous.if_le (hφ.comp (by fun_prop)) (hψ.comp (by fun_prop)) continuous_id
      continuous_const ?_
    intro x hx
    rw [hx, sub_self, zero_mul, add_zero, ← h2]
    congr 1
    ring
  have hf02 : f 0 = f (0 + 2) := by
    rw [hfle 0 zero_le_one, hfge (0 + 2) (by norm_num), zero_mul, add_zero, h1]
    congr 1
    ring
  have key : ∀ x ∈ Ico (0 : ℝ) 2, ∀ y ∈ Ico (0 : ℝ) 2, x ≤ y → f x = f y → x = y := by
    intro x hx y hy hxy h
    rcases le_or_gt y 1 with hy1 | hy1
    · rw [hfle x (hxy.trans hy1), hfle y hy1] at h
      have h5 : x * (t₂ - t₁) = y * (t₂ - t₁) := by linarith [hφi h]
      exact mul_right_cancel₀ (sub_ne_zero.2 ht.ne') h5
    · rcases le_or_gt x 1 with hx1 | hx1
      · rw [hfle x hx1, hfge y hy1.le] at h
        refine absurd h (hmeet _ ⟨?_, ?_⟩ _ ⟨?_, ?_⟩)
        · nlinarith [hx.1, sub_pos.2 ht]
        · nlinarith [hx.1, sub_pos.2 ht]
        · nlinarith [hy.2, sub_pos.2 hu]
        · nlinarith [hy.2, sub_pos.2 hu]
      · rw [hfge x hx1.le, hfge y hy1.le] at h
        have h5 : (x - 1) * (u₁ - u₂) = (y - 1) * (u₁ - u₂) := by linarith [hψi h]
        linarith [mul_right_cancel₀ (sub_ne_zero.2 hu.ne') h5]
  have hinj : InjOn f (Ico (0 : ℝ) (0 + 2)) := by
    rw [zero_add]
    intro x hx y hy h
    rcases le_total x y with hxy | hxy
    · exact key x hx y hy hxy h
    · exact (key y hy x hx hxy h.symm).symm
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  have hγc : Continuous (AddCircle.liftIco 2 0 f) :=
    AddCircle.liftIco_continuous hf02 hcont.continuousOn
  have hγi : Function.Injective (AddCircle.liftIco 2 0 f) :=
    (injOn_iff_injective.1 hinj).comp (AddCircle.equivIco 2 0).injective
  have hγr : range (AddCircle.liftIco 2 0 f) = range φ ∪ range ψ := by
    have h5 : range (AddCircle.liftIco 2 0 f) = f '' Ico (0 : ℝ) (0 + 2) := by
      rw [AddCircle.liftIco, (AddCircle.equivIco 2 0).surjective.range_comp]
      exact range_domRestrict f _
    rw [h5, zero_add]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rcases le_or_gt x 1 with hx1 | hx1
      · exact Or.inl ⟨_, (hfle x hx1).symm⟩
      · exact Or.inr ⟨_, (hfge x hx1.le).symm⟩
    · refine hcov.trans ?_
      rintro _ (⟨s, hs, rfl⟩ | ⟨u, hu', rfl⟩)
      · refine ⟨(s - t₁) / (t₂ - t₁), ⟨div_nonneg (by linarith [hs.1]) (sub_pos.2 ht).le, ?_⟩, ?_⟩
        · rw [div_lt_iff₀ (sub_pos.2 ht)]
          linarith [hs.2]
        · rw [hfle _ ((div_le_one (sub_pos.2 ht)).2 (by linarith [hs.2])),
            div_mul_cancel₀ _ (sub_ne_zero.2 ht.ne')]
          congr 1
          ring
      · rcases hu'.2.eq_or_lt with rfl | hu1
        · exact ⟨0, ⟨le_rfl, by norm_num⟩, by rw [hfle 0 zero_le_one, zero_mul, add_zero, h1]⟩
        · refine ⟨1 + (u - u₂) / (u₁ - u₂),
            ⟨by linarith [div_nonneg (sub_nonneg.2 hu'.1) (sub_pos.2 hu).le], ?_⟩, ?_⟩
          · have h6 : (u - u₂) / (u₁ - u₂) < 1 := by
              rw [div_lt_one (sub_pos.2 hu)]
              linarith
            linarith
          · rw [hfge _ (by linarith [div_nonneg (sub_nonneg.2 hu'.1) (sub_pos.2 hu).le]),
              add_sub_cancel_left, div_mul_cancel₀ _ (sub_ne_zero.2 hu.ne')]
            congr 1
            ring
  have he : IsEmbedding (AddCircle.liftIco 2 0 f) := (hγc.isClosedEmbedding hγi).isEmbedding
  let e : Circle ≃ₜ AddCircle (2 : ℝ) := (AddCircle.homeomorphCircle (by norm_num)).symm
  refine ⟨AddCircle.liftIco 2 0 f ∘ e, he.comp e.isEmbedding, ?_⟩
  rw [e.surjective.range_comp, hγr]

/-- The union of two open arcs that meet, in normal form: `a` is the last parameter of `φ`
outside the arc of `ψ`, neither arc contains the other, and beyond `a` the two arcs run in the
same direction. -/
private theorem exists_isOpenEmbedding_union_or_circle_of_lt [T2Space X] {φ ψ : ℝ → X}
    (hφ : IsOpenEmbedding φ) (hψ : IsOpenEmbedding ψ) (hVU : ¬ range ψ ⊆ range φ) {a : ℝ}
    (ha : φ a ∉ range ψ) (hIoi : ∀ s, a < s → φ s ∈ range ψ)
    (hmono : ∀ s s' u u', a < s → s < s' → φ s = ψ u → φ s' = ψ u' → u < u') :
    (∃ χ : ℝ → X, IsOpenEmbedding χ ∧ range χ = range φ ∪ range ψ) ∨
      ∃ γ : Circle → X, IsEmbedding γ ∧ range γ = range φ ∪ range ψ := by
  set θ : ℝ → ℝ := fun s => Function.invFun ψ (φ s) with hθdef
  have hθ : ∀ s, φ s ∈ range ψ → ψ (θ s) = φ s := fun s hs => Function.invFun_eq hs
  have h2 : ∀ s, a < s → ψ (θ s) = φ s := fun s hs => hθ s (hIoi s hs)
  have h3 : StrictMonoOn θ (Ioi a) := fun s hs s' hs' hss' =>
    hmono s s' _ _ hs hss' (h2 s hs).symm (h2 s' hs').symm
  have hcont : ContinuousOn θ {s | φ s ∈ range ψ} := by
    rw [hψ.isInducing.continuousOn_iff]
    exact hφ.continuous.continuousOn.congr fun s hs => hθ s hs
  have hinj : InjOn θ {s | φ s ∈ range ψ} := by
    intro s hs s' hs' h
    apply hφ.injective
    rw [← hθ s hs, ← hθ s' hs', h]
  have h4 : ∀ t, a < t → ∀ u < θ t, ∃ s, a < s ∧ s < t ∧ θ s = u := by
    intro t hat u hu
    have hev := eventually_ne_of_notMem_range hφ.continuous hψ.continuous ha u (θ t)
    obtain ⟨t', ht', hat', ht't⟩ : ∃ t', (∀ v ∈ Icc u (θ t), φ t' ≠ ψ v) ∧ a < t' ∧ t' < t := by
      obtain ⟨t', h5, h6⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hat)).exists
      exact ⟨t', h5, h6.1, h6.2⟩
    have hθt' : θ t' < u := by
      by_contra hcon
      exact ht' (θ t') ⟨not_lt.1 hcon, (h3 hat' hat ht't).le⟩ (h2 t' hat').symm
    have hsub : Icc t' t ⊆ {s | φ s ∈ range ψ} := fun s hs => hIoi s (hat'.trans_le hs.1)
    obtain ⟨s, hs, hsu⟩ := intermediate_value_Icc ht't.le (hcont.mono hsub) ⟨hθt'.le, hu.le⟩
    have hst : s ≠ t := fun h => hu.ne (h ▸ hsu).symm
    exact ⟨s, hat'.trans_le hs.1, lt_of_le_of_ne hs.2 hst, hsu⟩
  have hK := ordConnected_setOf_notMem_range hφ hψ hVU
  by_cases hbdd : BddBelow {s | φ s ∉ range ψ}
  · right
    have hKcl : IsClosed {s | φ s ∉ range ψ} :=
      (hψ.isOpen_range.preimage hφ.continuous).isClosed_compl
    set b : ℝ := sInf {s | φ s ∉ range ψ} with hb
    have hbK : φ b ∉ range ψ := hKcl.csInf_mem ⟨a, ha⟩ hbdd
    have hba : b ≤ a := csInf_le hbdd ha
    have hIio : ∀ s, s < b → φ s ∈ range ψ := fun s hs =>
      by_contra fun h => not_le.2 hs (csInf_le hbdd h)
    have hIcc : ∀ s, φ s ∈ range ψ → s < b ∨ a < s := by
      intro s hs
      by_contra hcon
      push Not at hcon
      exact hK.out hbK ha ⟨hcon.1, hcon.2⟩ hs
    have hlt : ∀ s s', a < s → s' < b → θ s < θ s' := by
      intro s s' hs hs'
      by_contra hcon
      rcases (not_lt.1 hcon).eq_or_lt with h | h
      · have h5 := hinj (hIio s' hs') (hIoi s hs) h
        linarith
      · obtain ⟨s'', hs''1, -, hs''3⟩ := h4 s hs (θ s') h
        have h5 := hinj (hIoi s'' hs''1) (hIio s' hs') hs''3
        linarith
    have h3b : StrictMonoOn θ (Iio b) := by
      rcases strictMonoOn_or_strictAntiOn_of_ordConnected ordConnected_Iio
        (hcont.mono fun s hs => hIio s hs) (hinj.mono fun s hs => hIio s hs) with h | h
      · exact h
      · exfalso
        have hev := eventually_ne_of_notMem_range hφ.continuous hψ.continuous hbK
          (θ (a + 1)) (θ (b - 1))
        obtain ⟨t, ht, ht1, htb⟩ :
            ∃ t, (∀ v ∈ Icc (θ (a + 1)) (θ (b - 1)), φ t ≠ ψ v) ∧ b - 1 < t ∧ t < b := by
          obtain ⟨t, h5, h6⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
            (Ioo_mem_nhdsLT (show b - 1 < b by linarith))).exists
          exact ⟨t, h5, h6.1, h6.2⟩
        exact ht (θ t) ⟨(hlt (a + 1) t (by linarith) htb).le,
          (h (show b - 1 < b by linarith) htb ht1).le⟩ (hθ t (hIio t htb)).symm
    have h4b : ∀ t, t < b → ∀ u, θ t < u → ∃ s, t < s ∧ s < b ∧ θ s = u := by
      intro t htb u hu
      have hev := eventually_ne_of_notMem_range hφ.continuous hψ.continuous hbK (θ t) u
      obtain ⟨t', ht', htt', ht'b⟩ : ∃ t', (∀ v ∈ Icc (θ t) u, φ t' ≠ ψ v) ∧ t < t' ∧ t' < b := by
        obtain ⟨t', h5, h6⟩ :=
          ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT htb)).exists
        exact ⟨t', h5, h6.1, h6.2⟩
      have hθt' : u < θ t' := by
        by_contra hcon
        exact ht' (θ t') ⟨(h3b htb ht'b htt').le, not_lt.1 hcon⟩ (hθ t' (hIio t' ht'b)).symm
      have hsub : Icc t t' ⊆ {s | φ s ∈ range ψ} := fun s hs => hIio s (hs.2.trans_lt ht'b)
      obtain ⟨s, hs, hsu⟩ := intermediate_value_Icc htt'.le (hcont.mono hsub) ⟨hu.le, hθt'.le⟩
      have hst : t ≠ s := fun h => hu.ne (h ▸ hsu)
      exact ⟨s, lt_of_le_of_ne hs.1 hst, hs.2.trans_lt ht'b, hsu⟩
    refine exists_isEmbedding_circle_of_ends hφ.continuous hφ.injective hψ.continuous
      hψ.injective (t₁ := b - 1) (t₂ := a + 1) (u₁ := θ (b - 1)) (u₂ := θ (a + 1)) (by linarith)
      (hlt _ _ (by linarith) (by linarith)) (hθ _ (hIio _ (by linarith))).symm
      (h2 _ (by linarith)).symm ?_ ?_
    · rintro x (⟨s, rfl⟩ | ⟨u, rfl⟩)
      · by_cases hs1 : s < b - 1
        · exact Or.inr ⟨θ s, ⟨(hlt (a + 1) s (by linarith) (by linarith)).le,
            (h3b (show s < b by linarith) (show b - 1 < b by linarith) hs1).le⟩,
            hθ s (hIio s (by linarith))⟩
        · by_cases hs2 : a + 1 < s
          · exact Or.inr ⟨θ s, ⟨(h3 (show a < a + 1 by linarith) (show a < s by linarith) hs2).le,
              (hlt s (b - 1) (by linarith) (by linarith)).le⟩, h2 s (by linarith)⟩
          · exact Or.inl ⟨s, ⟨not_lt.1 hs1, not_lt.1 hs2⟩, rfl⟩
      · by_cases hu1 : u < θ (a + 1)
        · obtain ⟨s, hs1, hs2, rfl⟩ := h4 (a + 1) (by linarith) u hu1
          exact Or.inl ⟨s, ⟨by linarith, hs2.le⟩, (h2 s hs1).symm⟩
        · by_cases hu2 : θ (b - 1) < u
          · obtain ⟨s, hs1, hs2, rfl⟩ := h4b (b - 1) (by linarith) u hu2
            exact Or.inl ⟨s, ⟨hs1.le, by linarith⟩, (hθ s (hIio s hs2)).symm⟩
          · exact Or.inr ⟨u, ⟨not_lt.1 hu1, not_lt.1 hu2⟩, rfl⟩
    · intro s hs u hu h
      have hsI : φ s ∈ range ψ := ⟨u, h.symm⟩
      have hus : u = θ s := hψ.injective (h.symm.trans (hθ s hsI).symm)
      rw [hus] at hu
      rcases hIcc s hsI with hsb | hsa
      · have h5 : θ (b - 1) ≤ θ s := h3b.monotoneOn (show b - 1 < b by linarith) hsb hs.1
        linarith [hu.2]
      · have h5 : θ s ≤ θ (a + 1) := h3.monotoneOn hsa (show a < a + 1 by linarith) hs.2
        linarith [hu.1]
  · left
    refine exists_isOpenEmbedding_of_end hφ hψ (a := a) (θ := θ) ?_ h2 h3
      (fun t hat u hu => (h4 t hat u hu).imp fun s hs => ⟨hs.1, hs.2.2⟩)
    intro s hs
    by_contra hsa
    rw [not_bddBelow_iff] at hbdd
    obtain ⟨k, hk, hks⟩ := hbdd s
    exact hK.out hk ha ⟨hks.le, not_lt.1 hsa⟩ hs

/-- The union of two open arcs that meet, neither containing the other, when `a` is the last
parameter of `φ` outside the arc of `ψ`. -/
private theorem exists_isOpenEmbedding_union_or_circle_of_last [T2Space X] {φ ψ : ℝ → X}
    (hφ : IsOpenEmbedding φ) (hψ : IsOpenEmbedding ψ) (hVU : ¬ range ψ ⊆ range φ) {a : ℝ}
    (ha : φ a ∉ range ψ) (hIoi : ∀ s, a < s → φ s ∈ range ψ) :
    (∃ χ : ℝ → X, IsOpenEmbedding χ ∧ range χ = range φ ∪ range ψ) ∨
      ∃ γ : Circle → X, IsEmbedding γ ∧ range γ = range φ ∪ range ψ := by
  set θ : ℝ → ℝ := fun s => Function.invFun ψ (φ s) with hθdef
  have hθ : ∀ s, a < s → ψ (θ s) = φ s := fun s hs => Function.invFun_eq (hIoi s hs)
  have hcont : ContinuousOn θ (Ioi a) := by
    rw [hψ.isInducing.continuousOn_iff]
    exact hφ.continuous.continuousOn.congr fun s hs => hθ s hs
  have hinj : InjOn θ (Ioi a) := by
    intro s hs s' hs' h
    apply hφ.injective
    rw [← hθ s hs, ← hθ s' hs', h]
  rcases strictMonoOn_or_strictAntiOn_of_ordConnected ordConnected_Ioi hcont hinj with h | h
  · refine exists_isOpenEmbedding_union_or_circle_of_lt hφ hψ hVU ha hIoi ?_
    intro s s' u u' hs hss' hu hu'
    have e1 : θ s = u := hψ.injective ((hθ s hs).trans hu)
    have e2 : θ s' = u' := hψ.injective ((hθ s' (hs.trans hss')).trans hu')
    rw [← e1, ← e2]
    exact h hs (hs.trans hss') hss'
  · have hψ' : IsOpenEmbedding (ψ ∘ fun u : ℝ => -u) :=
      hψ.comp (Homeomorph.neg ℝ).isOpenEmbedding
    have hr : range (ψ ∘ fun u : ℝ => -u) = range ψ := neg_surjective.range_comp ψ
    have h5 := exists_isOpenEmbedding_union_or_circle_of_lt hφ hψ' (a := a) (by rwa [hr])
      (by rwa [hr]) (by rwa [hr]) (by
        intro s s' u u' hs hss' hu hu'
        have e1 : θ s = -u := hψ.injective ((hθ s hs).trans hu)
        have e2 : θ s' = -u' := hψ.injective ((hθ s' (hs.trans hss')).trans hu')
        have h6 := h hs (hs.trans hss') hss'
        linarith)
    rwa [hr] at h5

/-- Two open arcs of a Hausdorff space that meet: their union is an open arc or a
circle. -/
theorem exists_isOpenEmbedding_union_or_circle [T2Space X] {φ ψ : ℝ → X}
    (hφ : IsOpenEmbedding φ) (hψ : IsOpenEmbedding ψ)
    (h : (Set.range φ ∩ Set.range ψ).Nonempty) :
    (∃ χ : ℝ → X, IsOpenEmbedding χ ∧ Set.range χ = Set.range φ ∪ Set.range ψ) ∨
      ∃ γ : Circle → X, IsEmbedding γ ∧ Set.range γ = Set.range φ ∪ Set.range ψ := by
  by_cases hUV : range φ ⊆ range ψ
  · exact Or.inl ⟨ψ, hψ, (union_eq_right.2 hUV).symm⟩
  by_cases hVU : range ψ ⊆ range φ
  · exact Or.inl ⟨φ, hφ, (union_eq_left.2 hVU).symm⟩
  have hK := ordConnected_setOf_notMem_range hφ hψ hVU
  have hKcl : IsClosed {s | φ s ∉ range ψ} :=
    (hψ.isOpen_range.preimage hφ.continuous).isClosed_compl
  have hKne : {s | φ s ∉ range ψ}.Nonempty := by
    by_contra hcon
    apply hUV
    rintro _ ⟨s, rfl⟩
    by_contra hs
    exact hcon ⟨s, hs⟩
  obtain ⟨x, ⟨t, rfl⟩, htV⟩ := h
  by_cases hab : BddAbove {s | φ s ∉ range ψ}
  · exact exists_isOpenEmbedding_union_or_circle_of_last hφ hψ hVU (hKcl.csSup_mem hKne hab)
      fun s hs => by_contra fun hs' => not_le.2 hs (le_csSup hab hs')
  · have hbb : BddBelow {s | φ s ∉ range ψ} := by
      by_contra hbb
      rw [not_bddAbove_iff] at hab
      rw [not_bddBelow_iff] at hbb
      obtain ⟨k₁, hk₁, h1⟩ := hab t
      obtain ⟨k₂, hk₂, h2⟩ := hbb t
      exact hK.out hk₂ hk₁ ⟨h2.le, h1.le⟩ htV
    have hb : φ (sInf {s | φ s ∉ range ψ}) ∉ range ψ := hKcl.csInf_mem hKne hbb
    have hφ' : IsOpenEmbedding (φ ∘ fun s : ℝ => -s) :=
      hφ.comp (Homeomorph.neg ℝ).isOpenEmbedding
    have hr : range (φ ∘ fun s : ℝ => -s) = range φ := neg_surjective.range_comp φ
    have h5 := exists_isOpenEmbedding_union_or_circle_of_last hφ' hψ (by rwa [hr])
      (a := -sInf {s | φ s ∉ range ψ}) (by simpa using hb) (fun s hs => by
        by_contra hs'
        have h6 : sInf {s | φ s ∉ range ψ} ≤ -s := csInf_le hbb hs'
        linarith)
    rwa [hr] at h5

end arcs

end OpenArc

