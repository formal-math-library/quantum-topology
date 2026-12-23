/-
The boundary of a tubular neighbourhood in terms of bundles with fibre an interval.
-/
import Canon.Lemmas.Manifold3.TubularBoundarySheets

/-!
# The boundary of a tubular neighbourhood as the ends of an interval bundle

`Manifold3.IsTubularBoundary S D` describes a neighbourhood `S × I` of a surface `S` by the segments
from its boundary `D` to `S`.  Here it is compared with bundles over `S` with fibre `[-1, 1]`.

## Main results

* `Manifold3.isTubularBoundary_iff_exists_trivialization`: `D` is the boundary `∂(S × I)` exactly
  when `S` has a closed neighbourhood that is a bundle over `S` with fibre `[-1, 1]`, with `S` as
  its zero section and `D` as the end points of its fibres.
-/

open Set Topology unitInterval Filter Bundle

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S D N : Set M} {p : N → S}

namespace IntervalBundle

/-- The coordinate of a point of the neighbourhood in a trivialisation, a number in `[-1, 1]`. -/
abbrev coord (e : Trivialization (Icc (-1 : ℝ) 1) p) (x : N) : ℝ := ((e x).2 : ℝ)

/-- The trivialisation `e` puts `S` at the zero section and `D` at the end points. -/
abbrev IsAdapted (S D : Set M) {p : N → S} (e : Trivialization (Icc (-1 : ℝ) 1) p) : Prop :=
  ∀ x : N, p x ∈ e.baseSet →
    ((x : M) ∈ S ↔ ((e x).2 : ℝ) = 0) ∧ ((x : M) ∈ D ↔ |((e x).2 : ℝ)| = 1)

/-- The point of the fibre over `s` with a given coordinate. -/
theorem exists_coord_eq (e : Trivialization (Icc (-1 : ℝ) 1) p) {s : S} (hs : s ∈ e.baseSet)
    {v : ℝ} (hv : |v| ≤ 1) : ∃ x : N, p x = s ∧ coord e x = v :=
  ⟨e.toOpenPartialHomeomorph.symm (s, ⟨v, abs_le.1 hv⟩), e.proj_symm_apply' hs, by
    rw [coord, e.apply_symm_apply' hs]⟩

/-- A point of the fibre is determined by its coordinate. -/
theorem eq_of_coord_eq (e : Trivialization (Icc (-1 : ℝ) 1) p) {x y : N} (hx : p x ∈ e.baseSet)
    (h : p x = p y) (hxy : coord e x = coord e y) : x = y :=
  e.injOn (e.mem_source.2 hx) (e.mem_source.2 (h ▸ hx))
    (Prod.ext ((e.coe_fst' hx).trans (h.trans (e.coe_fst' (h ▸ hx)).symm)) (Subtype.ext hxy))

/-- The coordinates of a fibre in two trivialisations increase or decrease together. -/
theorem exists_strictMono {e e' : Trivialization (Icc (-1 : ℝ) 1) p} {s : S} (hs : s ∈ e.baseSet)
    (hs' : s ∈ e'.baseSet) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x y : N, p x = s → p y = s →
      coord e x < coord e y → ε * coord e' x < ε * coord e' y := by
  have : Fact ((-1 : ℝ) ≤ 1) := ⟨by norm_num⟩
  have hx : ∀ x : N, p x = s → e.coordChange e' s (e x).2 = (e' x).2 := fun x h => by
    subst h
    exact e.coordChange_apply_snd e' hs
  rcases (e.continuous_coordChange e' hs hs').strictMono_of_inj_boundedOrder'
    (e.coordChangeHomeomorph e' hs hs').injective with h | h
  · refine ⟨1, Or.inl rfl, fun x y h1 h2 hlt => ?_⟩
    have := h (show (e x).2 < (e y).2 from hlt)
    rw [hx x h1, hx y h2] at this
    rwa [one_mul, one_mul]
  · refine ⟨-1, Or.inr rfl, fun x y h1 h2 hlt => ?_⟩
    have := h (show (e x).2 < (e y).2 from hlt)
    rw [hx x h1, hx y h2] at this
    linarith [show coord e' y < coord e' x from this]

/-- The side of `S` on which two points of a fibre lie, and their distance from `S`, can be compared
in every trivialisation. -/
theorem compare {e e' : Trivialization (Icc (-1 : ℝ) 1) p} (he : IsAdapted S D e)
    (he' : IsAdapted S D e') {x y : N} (hxy : p x = p y) (hs : p x ∈ e.baseSet)
    (hs' : p x ∈ e'.baseSet) (h : 0 ≤ coord e x * coord e y) :
    0 ≤ coord e' x * coord e' y ∧
      (|coord e x| < |coord e y| → |coord e' x| < |coord e' y|) := by
  obtain ⟨ε, hε, hmono⟩ := exists_strictMono hs hs'
  obtain ⟨z, hz, hz0⟩ := exists_coord_eq e hs (v := 0) (by simp)
  have hz0' : coord e' z = 0 := ((he' z (hz ▸ hs')).1).1 (((he z (hz ▸ hs)).1).2 hz0)
  have hpos : ∀ w : N, p w = p x → (0 < coord e w → 0 < ε * coord e' w) ∧
      (coord e w < 0 → ε * coord e' w < 0) ∧ (coord e w = 0 → ε * coord e' w = 0) := fun w hw => by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simpa [hz0'] using hmono z w hz hw (hz0 ▸ h)
    · simpa [hz0'] using hmono w z hw hz (hz0 ▸ h)
    · rw [eq_of_coord_eq e (hw ▸ hs) (hw.trans hz.symm) (h.trans hz0.symm), hz0', mul_zero]
  obtain ⟨hx1, hx2, hx3⟩ := hpos x rfl
  obtain ⟨hy1, hy2, hy3⟩ := hpos y hxy.symm
  have hm1 := hmono x y rfl hxy.symm
  have hm2 := hmono y x hxy.symm rfl
  have hprod : coord e' x * coord e' y = (ε * coord e' x) * (ε * coord e' y) := by
    rcases hε with rfl | rfl <;> ring
  have habs : ∀ w : N, |coord e' w| = |ε * coord e' w| := fun w => by
    rcases hε with rfl | rfl <;> simp
  rw [hprod, habs x, habs y]
  generalize ε * coord e' x = a' at *
  generalize ε * coord e' y = b' at *
  rcases lt_trichotomy (coord e y) 0 with hy | hy | hy
  · have hx : coord e x ≤ 0 := by_contra fun hx => by nlinarith
    rcases hx.lt_or_eq with hx | hx
    · refine ⟨(mul_pos_of_neg_of_neg (hx2 hx) (hy2 hy)).le, fun hlt => ?_⟩
      rw [abs_of_neg hx, abs_of_neg hy] at hlt
      rw [abs_of_neg (hx2 hx), abs_of_neg (hy2 hy)]
      linarith [hm2 (by linarith)]
    · rw [hx3 hx, abs_zero, zero_mul]
      exact ⟨le_rfl, fun _ => abs_pos.2 (hy2 hy).ne⟩
  · rw [hy3 hy, hy, abs_zero, mul_zero]
    exact ⟨le_rfl, fun hlt => absurd (abs_nonneg _) hlt.not_ge⟩
  · have hx : 0 ≤ coord e x := by_contra fun hx => by nlinarith
    rcases hx.lt_or_eq with hx | hx
    · refine ⟨(mul_pos (hx1 hx) (hy1 hy)).le, fun hlt => ?_⟩
      rw [abs_of_pos hx, abs_of_pos hy] at hlt
      rw [abs_of_pos (hx1 hx), abs_of_pos (hy1 hy)]
      exact hm1 hlt
    · rw [hx3 hx.symm, abs_zero, zero_mul]
      exact ⟨le_rfl, fun _ => abs_pos.2 (hy1 hy).ne'⟩

section Height

variable {e : S → Trivialization (Icc (-1 : ℝ) 1) p} (ρ : PartitionOfUnity S S)

/-- The distance of a point from the zero section, from `0` on `S` to `1` on `D`: the mean of the
distances in the trivialisations `e`. -/
noncomputable def height (e : S → Trivialization (Icc (-1 : ℝ) 1) p) (ρ : PartitionOfUnity S S)
    (x : N) : ℝ :=
  ∑ᶠ s, ρ s (p x) * |coord (e s) x|

theorem continuous_height (hp : Continuous p) (hρ : ρ.IsSubordinate fun s => (e s).baseSet) :
    Continuous (height e ρ) := by
  refine continuous_finsum (fun s => continuous_iff_continuousAt.2 fun x => ?_) ?_
  · by_cases hx : p x ∈ (e s).baseSet
    · refine ((ρ s).continuous.comp hp).continuousAt.mul (ContinuousAt.abs ?_)
      exact (continuous_subtype_val.comp continuous_snd).continuousAt.comp
        ((e s).continuousAt ((e s).mem_source.2 hx))
    · have : ∀ᶠ y in 𝓝 x, ρ s (p y) = 0 := by
        have h : p x ∉ tsupport (ρ s) := fun h => hx (hρ s h)
        have := hp.continuousAt.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds h)
        exact this.mono fun y hy => image_eq_zero_of_notMem_tsupport hy
      exact (continuousAt_const (y := (0 : ℝ))).congr
        (this.mono fun y hy => by simp only [hy, zero_mul])
  · refine (ρ.locallyFinite.preimage_continuous hp).subset fun s x hx => ?_
    exact fun h => hx (by simp only [h, zero_mul])

theorem height_eq_sum (x : N) :
    height e ρ x = ∑ s ∈ ρ.finsupport (p x), ρ s (p x) * |coord (e s) x| :=
  finsum_eq_sum_of_support_subset _ fun s hs => by
    rw [ρ.coe_finsupport]
    exact fun h => hs (by simp only [h, zero_mul])

variable {ρ} (hρ : ρ.IsSubordinate fun s => (e s).baseSet)
include hρ

theorem mem_baseSet_of_mem_finsupport {s u : S} (h : s ∈ ρ.finsupport u) : u ∈ (e s).baseSet :=
  hρ s (subset_tsupport _ ((ρ.mem_finsupport u).1 h))

/-- Along a half fibre the height increases. -/
theorem height_lt_height (he : ∀ s, IsAdapted S D (e s)) {e' : Trivialization (Icc (-1 : ℝ) 1) p}
    (he' : IsAdapted S D e') {x y : N} (hxy : p x = p y) (hx : p x ∈ e'.baseSet)
    (h : 0 ≤ coord e' x * coord e' y) (hlt : |coord e' x| < |coord e' y|) :
    height e ρ x < height e ρ y := by
  rw [height_eq_sum, height_eq_sum, ← hxy]
  have hb := fun s hs => (compare he' (he s) hxy hx (mem_baseSet_of_mem_finsupport hρ hs) h).2 hlt
  have hne : (ρ.finsupport (p x)).Nonempty := by
    obtain ⟨s, hs⟩ := ρ.exists_pos (mem_univ (p x))
    exact ⟨s, (ρ.mem_finsupport _).2 hs.ne'⟩
  refine Finset.sum_lt_sum_of_nonempty hne fun s hs => ?_
  exact mul_lt_mul_of_pos_left (hb s hs)
    ((ρ.nonneg s _).lt_of_ne' ((ρ.mem_finsupport _).1 hs))

theorem height_of_mem (he : ∀ s, IsAdapted S D (e s)) {x : N} (hx : (x : M) ∈ S) :
    height e ρ x = 0 := by
  rw [height_eq_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have := ((he s x (mem_baseSet_of_mem_finsupport hρ hs)).1).1 hx
  rw [coord, this, abs_zero, mul_zero]

theorem height_of_mem_ends (he : ∀ s, IsAdapted S D (e s)) {x : N} (hx : (x : M) ∈ D) :
    height e ρ x = 1 := by
  rw [height_eq_sum, ← ρ.sum_finsupport (mem_univ (p x))]
  refine Finset.sum_congr rfl fun s hs => ?_
  have := ((he s x (mem_baseSet_of_mem_finsupport hρ hs)).2).1 hx
  rw [coord, this, mul_one]

omit hρ in
theorem height_mem (x : N) : height e ρ x ∈ Icc (0 : ℝ) 1 := by
  rw [height_eq_sum]
  refine ⟨Finset.sum_nonneg fun s _ => mul_nonneg (ρ.nonneg s _) (abs_nonneg _), ?_⟩
  rw [← ρ.sum_finsupport (mem_univ (p x))]
  exact Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (ρ.nonneg s _)
    (abs_le.2 ((e s) x).2.2)

/-- Only the points of the zero section have height zero. -/
theorem mem_of_height_eq_zero (he : ∀ s, IsAdapted S D (e s)) {s : S} (hs : s ∈ (e s).baseSet)
    {x : N} (hx : p x = s) (h : height e ρ x = 0) : (x : M) ∈ S := by
  obtain ⟨z, hz, hz0⟩ := exists_coord_eq (e s) hs (v := 0) (by simp)
  have hzS : (z : M) ∈ S := ((he s z (hz ▸ hs)).1).2 hz0
  refine ((he s x (hx ▸ hs)).1).2 (by_contra fun hne => ?_)
  refine (height_lt_height hρ he (he s) (hz.trans hx.symm) (hz ▸ hs) ?_ ?_).ne
    ((height_of_mem hρ he hzS).trans h.symm)
  · rw [hz0, zero_mul]
  · rw [hz0, abs_zero]
    exact abs_pos.2 hne

end Height

/-- The projection of a bundle with fibre `[-1, 1]` is proper. -/
theorem isProperMap (hp : ∀ s : S, ∃ e : Trivialization (Icc (-1 : ℝ) 1) p, s ∈ e.baseSet) :
    IsProperMap p := by
  refine isProperMap_iff_ultrafilter.2 ⟨continuous_iff_continuousAt.2 fun x => ?_, fun 𝒰 s h𝒰 => ?_⟩
  · obtain ⟨e, he⟩ := hp (p x)
    exact e.continuousAt_proj (e.mem_source.2 he)
  · obtain ⟨e, he⟩ := hp s
    obtain ⟨v, -, hv⟩ := (isCompact_univ (X := Icc (-1 : ℝ) 1)).ultrafilter_le_nhds
      (𝒰.map fun x => (e x).2) (by simp)
    have hz : e.toOpenPartialHomeomorph.symm (s, v) ∈ e.source :=
      e.map_target (e.mem_target.2 he)
    refine ⟨e.toOpenPartialHomeomorph.symm (s, v), e.proj_symm_apply' he, ?_⟩
    refine (e.tendsto_nhds_iff (f := id) hz).2 ⟨?_, ?_⟩
    · rw [e.proj_symm_apply' he]
      exact h𝒰
    · rw [e.apply_symm_apply' he]
      exact hv

/-- The boundary `D` of an interval bundle is joined to the zero section by the half fibres. -/
theorem exists_sweep [T2Space M] [NormalSpace S] [ParacompactSpace S] (hD : IsClosed D)
    (hDN : D ⊆ N)
    {e : S → Trivialization (Icc (-1 : ℝ) 1) p} (hs : ∀ s, s ∈ (e s).baseSet)
    (he : ∀ s, IsAdapted S D (e s)) (hret : ∀ x : N, (x : M) ∈ S → (p x : M) = x) :
    ∃ (τ : D → D) (h : D × I → N), Continuous τ ∧ (∀ x, τ x ≠ x) ∧ IsProperMap h ∧
      (∀ x, (h (x, 1) : M) = x) ∧
      (∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x))) ∧
      range (fun x => (h (x, 0) : M)) = S ∧ range h = univ := by
  have hp := isProperMap fun s => ⟨e s, hs s⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun s => (e s).baseSet) (fun s => (e s).open_baseSet) fun s _ => mem_iUnion.2 ⟨s, hs s⟩
  have hr := continuous_height ρ hp.continuous hρ
  let ι : D → N := fun x => ⟨x, hDN x.2⟩
  have hι : Function.Injective ι := fun x z h => Subtype.ext (congrArg (fun y : N => (y : M)) h)
  let E : D → Trivialization (Icc (-1 : ℝ) 1) p := fun x => e (p (ι x))
  have hE : ∀ x, p (ι x) ∈ (E x).baseSet := fun x => hs _
  have hc : ∀ x, |coord (E x) (ι x)| = 1 := fun x => ((he _ (ι x) (hE x)).2).1 x.2
  -- the points of the half fibre of `x`
  let R : D → N → Prop := fun x y => p y = p (ι x) ∧ 0 ≤ coord (E x) (ι x) * coord (E x) y
  have huniq : ∀ x y y', R x y → R x y' → height e ρ y = height e ρ y' → y = y' := by
    intro x y y' h h' hh
    have hsq : coord (E x) (ι x) * coord (E x) (ι x) = 1 := by
      rw [← abs_mul_abs_self, hc, one_mul]
    have hyy : 0 ≤ coord (E x) y * coord (E x) y' := by
      have := mul_nonneg h.2 h'.2
      calc (0 : ℝ) ≤ _ := this
        _ = coord (E x) (ι x) * coord (E x) (ι x) * (coord (E x) y * coord (E x) y') := by ring
        _ = _ := by rw [hsq, one_mul]
    have hb : p y ∈ (E x).baseSet := h.1 ▸ hE x
    have hpy : p y = p y' := h.1.trans h'.1.symm
    rcases lt_trichotomy |coord (E x) y| |coord (E x) y'| with hlt | heq | hlt
    · exact absurd hh (height_lt_height hρ he (he _) hpy hb hyy hlt).ne
    · refine eq_of_coord_eq (E x) hb hpy ?_
      rcases abs_eq_abs.1 heq with h1 | h1
      · exact h1
      · rw [h1] at hyy ⊢
        have : coord (E x) y' = 0 := by nlinarith [mul_self_nonneg (coord (E x) y')]
        rw [this, neg_zero]
    · exact absurd hh.symm (height_lt_height hρ he (he _) hpy.symm (hpy ▸ hb)
        (by rwa [mul_comm]) hlt).ne
  have hex : ∀ (x : D) (t : I), ∃ y, R x y ∧ height e ρ y = t := by
    intro x t
    have hv : ∀ v : I, (v : ℝ) * coord (E x) (ι x) ∈ Icc (-1 : ℝ) 1 := fun v => by
      refine abs_le.1 ?_
      rw [abs_mul, hc, mul_one, abs_of_nonneg v.2.1]
      exact v.2.2
    let g : I → N := fun v => (E x).toOpenPartialHomeomorph.symm (p (ι x), ⟨_, hv v⟩)
    have hg : Continuous g :=
      (E x).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (by fun_prop)
        fun v => (E x).mem_target.2 (hE x)
    have hgp : ∀ v, p (g v) = p (ι x) := fun v => (E x).proj_symm_apply' (hE x)
    have hgc : ∀ v, coord (E x) (g v) = v * coord (E x) (ι x) := fun v => by
      rw [coord, (E x).apply_symm_apply' (hE x)]
    have h0 : height e ρ (g 0) = 0 :=
      height_of_mem hρ he (((he _ _ ((hgp 0).symm ▸ hE x)).1).2 (by
        rw [← coord, hgc]; simp))
    have h1 : height e ρ (g 1) = 1 :=
      height_of_mem_ends hρ he (((he _ _ ((hgp 1).symm ▸ hE x)).2).2 (by
        rw [← coord, hgc]; simp [hc]))
    obtain ⟨v, hv'⟩ := mem_range_of_exists_le_of_exists_ge (hr.comp hg) (c := (t : ℝ))
      ⟨0, by rw [Function.comp_apply, h0]; exact t.2.1⟩
      ⟨1, by rw [Function.comp_apply, h1]; exact t.2.2⟩
    refine ⟨g v, ⟨hgp v, ?_⟩, hv'⟩
    rw [hgc, mul_left_comm]
    exact mul_nonneg v.2.1 (mul_self_nonneg _)
  choose Y hYR hYt using hex
  have hτex : ∀ x : D, ∃ z : D, p (ι z) = p (ι x) ∧ coord (E x) (ι z) = -coord (E x) (ι x) := by
    intro x
    obtain ⟨z, hz, hz'⟩ := exists_coord_eq (E x) (hE x) (v := -coord (E x) (ι x))
      (by rw [abs_neg, hc])
    refine ⟨⟨z, ((he _ z (hz.symm ▸ hE x)).2).2 ?_⟩, hz, hz'⟩
    rw [← coord, hz', abs_neg, hc]
  choose τ hτp hτc using hτex
  -- the two end points of a fibre
  have hends : ∀ x z : D, p (ι z) = p (ι x) → z = x ∨ z = τ x := by
    intro x z hz
    have hb : p (ι z) ∈ (E x).baseSet := hz ▸ hE x
    have h1 := ((he _ (ι z) hb).2).1 z.2
    rcases abs_eq_abs.1 (h1.trans (hc x).symm) with h | h
    · exact Or.inl (hι (eq_of_coord_eq (E x) hb hz h))
    · exact Or.inr (hι (eq_of_coord_eq (E x) hb (hz.trans (hτp x).symm) (h.trans (hτc x).symm)))
  have hfix : ∀ x, τ x ≠ x := fun x h => by
    have h1 := hτc x
    rw [h] at h1
    have h2 := hc x
    rw [show coord (E x) (ι x) = 0 by linarith, abs_zero] at h2
    exact zero_ne_one h2
  have hzero : ∀ x, (Y x 0 : M) = p (ι x) := fun x => by
    rw [← (hYR x 0).1, hret _ (mem_of_height_eq_zero hρ he (hs _) rfl (hYt x 0))]
  have hYp : ∀ x t, p (Y x t) = p (ι x) := fun x t => (hYR x t).1
  have hιe : IsClosedEmbedding ι := .inclusion hDN (hD.preimage continuous_subtype_val)
  have hnear : ∀ x : D, ∀ᶠ y in 𝓝 x, p (ι y) ∈ (E x).baseSet := fun x =>
    (hp.continuous.comp hιe.continuous).continuousAt.eventually
      ((E x).open_baseSet.mem_nhds (hE x))
  have hcoord : ∀ x : D, ContinuousAt (fun y : N => coord (E x) y) (ι x) := fun x =>
    (continuous_subtype_val.comp continuous_snd).continuousAt.comp
      ((E x).continuousAt ((E x).mem_source.2 (hE x)))
  have hτ : Continuous τ := by
    refine hιe.continuous_iff.2 (continuous_iff_continuousAt.2 fun x => ?_)
    refine ((E x).tendsto_nhds_iff ((E x).mem_source.2 ((hτp x).symm ▸ hE x))).2 ⟨?_, ?_⟩
    · rw [show p ∘ (ι ∘ τ) = p ∘ ι from funext hτp, Function.comp_apply, hτp]
      exact (hp.continuous.comp hιe.continuous).tendsto x
    · refine tendsto_subtype_rng.2 ?_
      have hlim : Tendsto (fun y => -coord (E x) (ι y)) (𝓝 x) (𝓝 (-coord (E x) (ι x))) :=
        ((hcoord x).comp hιe.continuous.continuousAt).neg
      rw [← hτc x] at hlim
      refine hlim.congr' ((hnear x).mono fun y hy => ?_)
      have h1 := ((he _ (ι y) hy).2).1 y.2
      have h2 := ((he _ (ι (τ y)) ((hτp y).symm ▸ hy)).2).1 (τ y).2
      rcases abs_eq_abs.1 (h2.trans h1.symm) with h | h
      · exact absurd (hι (eq_of_coord_eq (E x) ((hτp y).symm ▸ hy) (hτp y) h)) (hfix y)
      · exact h.symm
  have hYc : Continuous fun q : D × I => Y q.1 q.2 := by
    refine continuous_iff_ultrafilter.2 fun ⟨x, t⟩ 𝒰 h𝒰 => ?_
    have hfst : Tendsto (fun q : D × I => q.1) 𝒰 (𝓝 x) :=
      (continuous_fst.tendsto (x, t)).mono_left h𝒰
    have hsnd : Tendsto (fun q : D × I => q.2) 𝒰 (𝓝 t) :=
      (continuous_snd.tendsto (x, t)).mono_left h𝒰
    have hp' : Tendsto (fun q : D × I => p (Y q.1 q.2)) 𝒰 (𝓝 (p (ι x))) := by
      simp only [hYp]
      exact ((hp.continuous.comp hιe.continuous).tendsto x).comp hfst
    obtain ⟨y, hy, hy'⟩ := hp.ultrafilter_le_nhds_of_tendsto
      (𝒰 := 𝒰.map fun q : D × I => Y q.1 q.2) (tendsto_map'_iff.2 hp')
    have hlim : Tendsto (fun q : D × I => Y q.1 q.2) 𝒰 (𝓝 y) := hy'
    suffices y = Y x t from this ▸ hlim
    refine huniq x _ _ ⟨hy, ?_⟩ (hYR x t) ?_
    · have hy1 : ContinuousAt (fun z : N => coord (E x) z) y :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.comp
          ((E x).continuousAt ((E x).mem_source.2 (hy ▸ hE x)))
      have h1 : Tendsto (fun q : D × I => coord (E x) (ι q.1)) 𝒰 (𝓝 (coord (E x) (ι x))) :=
        ((hcoord x).comp hιe.continuous.continuousAt).tendsto.comp hfst
      refine ge_of_tendsto (h1.mul (hy1.tendsto.comp hlim)) ((hfst.eventually (hnear x)).mono ?_)
      exact fun q hq => (compare (he _) (he _) (hYp q.1 q.2).symm (hE q.1) hq (hYR q.1 q.2).2).1
    · rw [hYt]
      refine tendsto_nhds_unique ((hr.tendsto y).comp hlim) ?_
      simp only [Function.comp_def, hYt]
      exact (continuous_subtype_val.tendsto t).comp hsnd
  refine ⟨τ, fun q => Y q.1 q.2, hτ, hfix, ?_, ?_, ?_, ?_, ?_⟩
  · refine isProperMap_of_comp_of_t2 hYc hp.continuous ?_
    have e' : (p ∘ fun q : D × I => Y q.1 q.2) = (p ∘ ι) ∘ Prod.fst :=
      funext fun q => hYp q.1 q.2
    rw [e']
    exact (hp.comp hιe.isProperMap).comp isProperMap_fst_of_compactSpace
  · intro x
    refine congrArg Subtype.val (huniq x _ (ι x) (hYR x 1) ⟨rfl, mul_self_nonneg _⟩ ?_)
    rw [hYt, height_of_mem_ends hρ he x.2]
    rfl
  · intro x y s t
    constructor
    · intro h
      have hst : s = t := Subtype.ext (by rw [← hYt x s, ← hYt y t]; exact congrArg _ h)
      refine ⟨hst, ?_⟩
      have hpy : p (ι y) = p (ι x) := by rw [← hYp y t, ← hYp x s]; exact congrArg p h.symm
      refine (hends x y hpy).imp Eq.symm fun hy => ⟨?_, hy⟩
      have h1 := (hYR x s).2
      have h2 := (compare (he (p (ι y))) (he (p (ι x))) (hYp y t).symm (hE y)
        (by rw [hpy]; exact hE x) (hYR y t).2).1
      rw [show Y y t = Y x s from h.symm, hy, hτc x, neg_mul] at h2
      have h3 : coord (E x) (Y x s) = 0 := by
        have h4 : coord (E x) (ι x) * coord (E x) (Y x s) = 0 := by linarith
        refine (mul_eq_zero.1 h4).resolve_left fun h5 => ?_
        have h6 := hc x
        rw [h5, abs_zero] at h6
        exact zero_ne_one h6
      refine Subtype.ext ?_
      rw [← hYt x s, height_of_mem hρ he (((he _ _ ((hYp x s).symm ▸ hE x)).1).2 h3)]
      rfl
    · rintro ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
      · rfl
      · exact Subtype.ext ((hzero x).trans ((congrArg _ (hτp x).symm).trans (hzero (τ x)).symm))
  · refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun s hs' => ?_
    · rw [hzero x]
      exact Subtype.coe_prop _
    · obtain ⟨z, hz, hz1⟩ := exists_coord_eq (e ⟨s, hs'⟩) (hs _) (v := 1) (by simp)
      have hzD : (z : M) ∈ D := ((he ⟨s, hs'⟩ z (hz.symm ▸ hs _)).2).2 (by
        rw [← coord, hz1, abs_one])
      exact ⟨⟨z, hzD⟩, (hzero ⟨z, hzD⟩).trans (congrArg Subtype.val hz)⟩
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨v, hv, hv'⟩ : ∃ v : ℝ, |v| = 1 ∧ 0 ≤ v * coord (e (p y)) y := by
      rcases le_total 0 (coord (e (p y)) y) with h | h
      · exact ⟨1, by simp, by simpa using h⟩
      · exact ⟨-1, by simp, by simpa using h⟩
    obtain ⟨z, hz, hz1⟩ := exists_coord_eq (e (p y)) (hs _) hv.le
    have hzD : (z : M) ∈ D := ((he (p y) z (by rw [hz]; exact hs _)).2).2
      (by rw [← coord, hz1, hv])
    refine ⟨(⟨z, hzD⟩, ⟨height e ρ y, height_mem y⟩), huniq ⟨z, hzD⟩ _ y (hYR _ _) ⟨hz.symm, ?_⟩
      (hYt _ _)⟩
    exact (compare (he (p y)) (he _) hz (by rw [hz]; exact hs _) (hs _)
      (by rw [hz1]; exact hv')).1

open TubularBoundary in
/-- **The segments form a bundle** with fibre `[-1, 1]`. -/
theorem exists_trivialization [T2Space M] {τ : D → D} {h : D × I → M} (hτ : Continuous τ)
    (hfix : ∀ x, τ x ≠ x) (hh : Continuous h) (hcl : IsClosedMap h) (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) :
    ∃ p : range h → S, (∀ x : range h, (x : M) ∈ S → (p x : M) = x) ∧
      ∀ s, ∃ e : Trivialization (Icc (-1 : ℝ) 1) p, s ∈ e.baseSet ∧ IsAdapted S D e := by
  classical
  choose q hq using fun y : range h => y.2
  have hqh : ∀ (y : range h) x t, h (x, t) = y →
      (q y).2 = t ∧ ((q y).1 = x ∨ (t = 0 ∧ (q y).1 = τ x)) := fun y x t hy => by
    obtain ⟨h2, h3⟩ := (hinj x (q y).1 t (q y).2).1 (hy.trans (hq y).symm)
    exact ⟨h2.symm, h3.imp Eq.symm id⟩
  let p : range h → S := fun y => proj h hS (q y).1
  have hp : ∀ (y : range h) x t, h (x, t) = y → p y = proj h hS x := fun y x t hy => by
    rcases (hqh y x t hy).2 with h2 | ⟨-, h2⟩
    · exact congrArg (proj h hS) h2
    · exact (congrArg (proj h hS) h2).trans (proj_tau hinj hS x)
  have hquot : IsQuotientMap (fun z : D × I => (⟨h z, mem_range_self z⟩ : range h)) := by
    refine (hcl.subtype_mk mem_range_self).isQuotientMap (hh.subtype_mk _) ?_
    rintro ⟨_, z, rfl⟩
    exact ⟨z, rfl⟩
  have hpc : Continuous p := hquot.continuous_iff.2
    (((continuous_proj hh hS).comp continuous_fst).congr fun z => (hp _ z.1 z.2 rfl).symm)
  refine ⟨p, fun y hy => ?_, fun s => ?_⟩
  · obtain ⟨x, hx⟩ := hS.symm.subset hy
    exact (congrArg Subtype.val (hp y x 0 hx)).trans hx
  obtain ⟨x₀, rfl⟩ := surjective_proj hS s
  obtain ⟨φ, hx₀, hφ⟩ := isLocalHomeomorph_proj hτ hfix hh hcl hinj hS x₀
  have hσ : ∀ s ∈ φ.target, proj h hS (φ.symm s) = s := fun s hs => by
    rw [hφ]
    exact φ.right_inv hs
  let G : S × Icc (-1 : ℝ) 1 → range h := fun z =>
    ⟨h (if 0 ≤ (z.2 : ℝ) then φ.symm z.1 else τ (φ.symm z.1),
      ⟨|(z.2 : ℝ)|, abs_nonneg _, abs_le.2 z.2.2⟩), mem_range_self _⟩
  let c : range h → Icc (-1 : ℝ) 1 := fun y =>
    if (q y).1 = φ.symm (p y) then ⟨(q y).2, by linarith [(q y).2.2.1], (q y).2.2.2⟩
    else ⟨-(q y).2, by linarith [(q y).2.2.2], by linarith [(q y).2.2.1]⟩
  have hGp : ∀ z : S × Icc (-1 : ℝ) 1, z.1 ∈ φ.target → p (G z) = z.1 := fun z hz => by
    rw [hp (G z) _ _ rfl]
    split_ifs
    exacts [hσ _ hz, (proj_tau hinj hS _).trans (hσ _ hz)]
  have hGc : ∀ z : S × Icc (-1 : ℝ) 1, z.1 ∈ φ.target → c (G z) = z.2 := fun z hz => by
    obtain ⟨h2, h3⟩ := hqh (G z) _ _ rfl
    refine Subtype.ext ?_
    have h0 : (⟨|(z.2 : ℝ)|, abs_nonneg _, abs_le.2 z.2.2⟩ : I) = 0 → (z.2 : ℝ) = 0 := fun h4 =>
      abs_eq_zero.1 (congrArg Subtype.val h4)
    simp only [c, hGp z hz, h2]
    rcases le_or_gt 0 (z.2 : ℝ) with h4 | h4
    · rw [if_pos h4] at h3
      split_ifs with h5
      · exact abs_of_nonneg h4
      · simp [h0 (h3.resolve_left h5).1]
    · rw [if_neg h4.not_ge] at h3
      rw [if_neg fun h5 => ?_]
      · simp [abs_of_neg h4]
      · rcases h3 with h3 | ⟨h3, -⟩
        exacts [hfix _ (h3.symm.trans h5), h4.ne (h0 h3)]
  have hcG : ∀ y, p y ∈ φ.target → G (p y, c y) = y := fun y hy => by
    refine Subtype.ext (Eq.trans ?_ (hq y))
    have h2 := (proj_eq_proj_iff hinj hS).1 (hσ _ hy)
    by_cases h3 : (q y).1 = φ.symm (p y)
    · simp only [G, c, if_pos h3, if_pos (q y).2.2.1, abs_of_nonneg (q y).2.2.1]
      exact congrArg h (Prod.ext h3.symm rfl)
    · have h4 := h2.resolve_left h3
      simp only [G, c, if_neg h3]
      rcases (q y).2.2.1.eq_or_lt with h5 | h5
      · rw [if_pos (by rw [← h5, neg_zero])]
        exact (hinj _ (q y).1 _ (q y).2).2
          ⟨Subtype.ext (by simp [← h5]), Or.inr ⟨Subtype.ext (by simp [← h5]), h4⟩⟩
      · rw [if_neg (by simpa using h5)]
        exact congrArg h (Prod.ext h4.symm (Subtype.ext (by simp [abs_of_pos h5])))
  have hG : ContinuousOn G (φ.target ×ˢ univ) := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_iff_continuous_domRestrict.2 ?_)
    have hσc : Continuous fun z : (φ.target ×ˢ univ : Set (S × Icc (-1 : ℝ) 1)) => φ.symm z.1.1 :=
      φ.continuousOn_symm.comp_continuous (by fun_prop) fun z => z.2.1
    have habs : Continuous fun z : (φ.target ×ˢ univ : Set (S × Icc (-1 : ℝ) 1)) =>
        (⟨|(z.1.2 : ℝ)|, abs_nonneg _, abs_le.2 z.1.2.2⟩ : I) := by fun_prop
    refine (Continuous.if_le (f := fun _ => (0 : ℝ)) (g := fun z => (z.1.2 : ℝ))
      (hh.comp (hσc.prodMk habs)) (hh.comp ((hτ.comp hσc).prodMk habs)) continuous_const
      (by fun_prop) fun z hz => ?_).congr fun z => ?_
    · exact (hinj _ _ _ _).2 ⟨rfl, Or.inr ⟨Subtype.ext (by simp [← hz]), rfl⟩⟩
    · show _ = h _
      split_ifs <;> rfl
  have hc : ∀ y, p y ∈ φ.target → ContinuousAt c y := fun y hy => by
    refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
    obtain ⟨v, -, hv⟩ := (isCompact_univ (X := Icc (-1 : ℝ) 1)).ultrafilter_le_nhds (𝒰.map c)
      (by simp)
    have h2 : Tendsto (fun y => G (p y, c y)) 𝒰 (𝓝 (G (p y, v))) :=
      (hG.continuousAt ((φ.open_target.prod isOpen_univ).mem_nhds ⟨hy, trivial⟩)).tendsto.comp
        (((hpc.tendsto y).mono_left h𝒰).prodMk_nhds hv)
    have h3 : G (p y, v) = y := tendsto_nhds_unique h2 <| Tendsto.congr'
      (mem_of_superset (h𝒰 ((φ.open_target.preimage hpc).mem_nhds hy)) fun z hz => (hcG z hz).symm)
        (tendsto_id.mono_left h𝒰)
    rw [← h3, hGc _ hy]
    exact hv
  refine ⟨{ toFun := fun y => (p y, c y), invFun := G, source := p ⁻¹' φ.target,
            target := φ.target ×ˢ univ, baseSet := φ.target,
            map_source' := fun y hy => ⟨hy, trivial⟩,
            map_target' := fun z hz => (hGp z hz.1).symm.subst (motive := (· ∈ φ.target)) hz.1
            left_inv' := hcG
            right_inv' := fun z hz => Prod.ext (hGp z hz.1) (hGc z hz.1)
            open_source := φ.open_target.preimage hpc
            open_target := φ.open_target.prod isOpen_univ
            continuousOn_toFun := fun y hy =>
              (hpc.continuousAt.prodMk (hc y hy)).continuousWithinAt
            continuousOn_invFun := hG
            open_baseSet := φ.open_target
            source_eq := rfl
            target_eq := rfl
            proj_toFun := fun _ _ => rfl }, ?_, fun y hy => ?_⟩
  · exact congrFun hφ x₀ ▸ φ.map_source hx₀
  · have hcy : |(c y : ℝ)| = (q y).2 := by
      simp only [c]
      split_ifs <;> simp [abs_of_nonneg (q y).2.2.1]
    show (_ ↔ (c y : ℝ) = 0) ∧ (_ ↔ |(c y : ℝ)| = 1)
    rw [← abs_eq_zero, hcy]
    refine ⟨⟨fun hy => ?_, fun h2 => ?_⟩, fun hy => ?_, fun h2 => ?_⟩
    · obtain ⟨x, hx⟩ := hS.symm.subset hy
      exact congrArg Subtype.val (hqh y x 0 hx).1
    · rw [← hq y, ← hS]
      exact ⟨(q y).1, congrArg (fun t => h ((q y).1, t)) (Subtype.ext h2.symm)⟩
    · exact congrArg Subtype.val (hqh y ⟨y, hy⟩ 1 (h1 _)).1
    · rw [← hq y, show q y = ((q y).1, 1) from Prod.ext rfl (Subtype.ext h2), h1]
      exact (q y).1.2

end IntervalBundle

/-- **The boundary of a tubular neighbourhood** consists of the end points of an interval bundle:
`D` is the boundary `∂(S × I)` exactly when `D` is the frontier of a closed set `N` with a
projection to `S` that is locally the product with `[-1, 1]`, in which `S` is the zero section and
`D` consists of the end points of the fibres, and `D` has a collar outside `N`. -/
theorem isTubularBoundary_iff_exists_trivialization [TopologicalSpace.MetrizableSpace M] :
    IsTubularBoundary S D ↔ ∃ (N : Set M) (p : N → S), IsClosed N ∧ frontier N = D ∧
      (∀ x : N, (x : M) ∈ S → (p x : M) = x) ∧
      (∀ s, ∃ e : Trivialization (Icc (-1 : ℝ) 1) p, s ∈ e.baseSet ∧ ∀ x : N, p x ∈ e.baseSet →
        ((x : M) ∈ S ↔ ((e x).2 : ℝ) = 0) ∧ ((x : M) ∈ D ↔ |((e x).2 : ℝ)| = 1)) ∧
      ∃ g : D × I → M, Continuous g ∧ IsClosedMap g ∧ Function.Injective g ∧
        (∀ x, g (x, 0) = x) ∧ range g ∩ N = D ∧ D ⊆ interior (range g ∪ N) := by
  let _ := TopologicalSpace.metrizableSpaceMetric M
  constructor
  · rintro ⟨τ, h, hτ, hfix, hh, hcl, h1, hinj, hS, hfr, hg⟩
    obtain ⟨p, hp, he⟩ := IntervalBundle.exists_trivialization hτ hfix hh hcl h1 hinj hS
    exact ⟨range h, p, hcl.isClosed_range, hfr, hp, he, hg⟩
  · rintro ⟨N, p, hN, rfl, hp, he, hg⟩
    choose e hs he using he
    obtain ⟨τ, h, hτ, hfix, hh, h1, hinj, hS, hr⟩ :=
      IntervalBundle.exists_sweep isClosed_frontier hN.frontier_subset hs he hp
    have hr' : range (fun z => (h z : M)) = N := by
      rw [← image_univ, ← image_image, image_univ, hr, image_univ, Subtype.range_coe]
    refine ⟨τ, fun z => h z, hτ, hfix, continuous_subtype_val.comp hh.continuous,
      hN.isClosedMap_subtype_val.comp hh.isClosedMap, h1, fun x y s t => ?_, hS, ?_, ?_⟩
    · rw [← hinj, Subtype.ext_iff]
    · rw [hr']
    · rwa [hr']

end Manifold3
