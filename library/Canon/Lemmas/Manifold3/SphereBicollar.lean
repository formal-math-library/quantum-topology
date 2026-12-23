/-
Smoothly embedded 2-spheres in the interior of a smooth 3-manifold are bicollared.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.CodimensionZero
import Canon.Lemmas.TopManifold.Inversion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Bicollars of smoothly embedded spheres in 3-manifolds

Let a surface `S` in a 3-manifold be cut out, near each of its points, as the coordinate plane
`v₂ = 0` of a chart, the changes of these charts being of class `C¹` along `S`.  Each such chart
has two sides, and the sides at the points of `S` form a covering with two sheets of `S`.  If `S`
is the image of a simply connected space the covering has a section, that is, a coherent choice
of a side.

Finitely many of the charts then give motions of the manifold towards the chosen side, each a
translation in its chart cut off by a bump function.  Their composite moves every point of `S`
across `S` with positive speed, so by the inverse function theorem its track on a short interval
of time is a bicollar.  No partition of unity and no flow is used.

A smooth embedding in the interior of a smooth 3-manifold with boundary has such charts along its
image, so a smoothly embedded 2-sphere there is bicollared.

## Main results

* `Manifold3.exists_bicollar_of_sliced`: a compact simply connected surface embedded with sliced
  charts, with changes of class `C¹` along it, has a bicollar.
* `Manifold3.exists_bicollar_of_isSmoothEmbedding`: a smoothly embedded 2-sphere in the interior
  of a smooth 3-manifold with boundary has a bicollar.
-/

open Set Filter Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A chart of `M` in which `S` is the coordinate plane `v₂ = 0`. -/
private def IsSliced (S : Set M) (Φ : OpenPartialHomeomorph M E₃) : Prop :=
  ∀ y ∈ Φ.source, y ∈ S ↔ Φ y 2 = 0

/-- The side of the coordinate plane of the chart on which a point lies, the sides exchanged if
`b` holds. -/
private def side (Φ : OpenPartialHomeomorph M E₃) (b : Bool) (y : M) : ℤ :=
  if b then -(SignType.sign (Φ y 2) : ℤ) else (SignType.sign (Φ y 2) : ℤ)

private theorem side_eq_one_iff {Φ : OpenPartialHomeomorph M E₃} {b : Bool} {y : M} :
    side Φ b y = 1 ↔ if b then Φ y 2 < 0 else 0 < Φ y 2 := by
  rcases lt_trichotomy (Φ y 2) 0 with h | h | h <;> cases b <;> simp [side, h, h.le, not_lt]

private theorem side_not (Φ : OpenPartialHomeomorph M E₃) (b : Bool) (y : M) :
    side Φ (!b) y = -side Φ b y := by
  cases b <;> simp [side]

/-- In a sliced chart both sides of the plane come arbitrarily near to every point of `S`. -/
private theorem frequently_side {Φ : OpenPartialHomeomorph M E₃} (hΦ : IsSliced S Φ) {x : M}
    (hx : x ∈ Φ.source) (hxS : x ∈ S) (b : Bool) : ∃ᶠ y in 𝓝 x, side Φ b y = 1 := by
  rw [Filter.frequently_iff]
  intro U hU
  have himg : Φ '' (U ∩ Φ.source) ∈ 𝓝 (Φ x) := by
    rw [← Φ.map_nhds_eq hx]
    exact image_mem_map (inter_mem hU (Φ.open_source.mem_nhds hx))
  have hzero : Φ x 2 = 0 := (hΦ x hx).1 hxS
  have hc : Continuous fun t : ℝ =>
      Φ x + t • EuclideanSpace.single (2 : Fin 3) (if b then (-1 : ℝ) else 1) := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      Φ x + t • EuclideanSpace.single (2 : Fin 3) (if b then (-1 : ℝ) else 1) ∈
        Φ '' (U ∩ Φ.source) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using himg)
  obtain ⟨t, ⟨y, hy, hyt⟩, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have ht' : (0 : ℝ) < t := ht
  refine ⟨y, hy.1, side_eq_one_iff.2 ?_⟩
  cases b <;> simp [hyt, hzero, ht']

/-- The sides of two sliced charts at a common point of `S` agree, after an exchange in one of
them if need be. -/
private theorem exists_side_eq {Φ Ψ : OpenPartialHomeomorph M E₃} (hΦ : IsSliced S Φ)
    (hΨ : IsSliced S Ψ) {x : M} (hxΦ : x ∈ Φ.source) (hxΨ : x ∈ Ψ.source) (hxS : x ∈ S) :
    ∃ b, ∀ᶠ y in 𝓝 x, side Ψ false y = side Φ b y := by
  have hN : Φ '' (Φ.source ∩ Ψ.source) ∈ 𝓝 (Φ x) := by
    rw [← Φ.map_nhds_eq hxΦ]
    exact image_mem_map (inter_mem (Φ.open_source.mem_nhds hxΦ) (Ψ.open_source.mem_nhds hxΨ))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN
  set g : E₃ → ℝ := fun v => Ψ (Φ.symm v) 2 with hg
  have hmem : ∀ v ∈ Metric.ball (Φ x) r, Φ.symm v ∈ Φ.source ∧ Φ.symm v ∈ Ψ.source ∧
      Φ (Φ.symm v) = v := by
    intro v hv
    obtain ⟨y, ⟨h₁, h₂⟩, rfl⟩ := hball hv
    rw [Φ.left_inv h₁]
    exact ⟨h₁, h₂, rfl⟩
  have hgc : ContinuousOn g (Metric.ball (Φ x) r) := by
    have h₁ : ContinuousOn Φ.symm (Metric.ball (Φ x) r) := Φ.continuousOn_symm.mono fun v hv => by
      rw [← (hmem v hv).2.2]
      exact Φ.map_source (hmem v hv).1
    have h₂ := Ψ.continuousOn.comp h₁ fun v hv => (hmem v hv).2.1
    exact (by fun_prop : Continuous fun w : E₃ => w 2).comp_continuousOn h₂
  have hgz : ∀ v ∈ Metric.ball (Φ x) r, g v = 0 ↔ v 2 = 0 := fun v hv => by
    obtain ⟨h₁, h₂, h₃⟩ := hmem v hv
    show Ψ (Φ.symm v) 2 = 0 ↔ _
    rw [← hΨ _ h₂, hΦ _ h₁, h₃]
  have hconst : ∀ P : Set E₃, Convex ℝ P → (∀ v ∈ P, v 2 ≠ 0) →
      (∀ v ∈ Metric.ball (Φ x) r ∩ P, 0 < g v) ∨ ∀ v ∈ Metric.ball (Φ x) r ∩ P, g v < 0 := by
    intro P hP hP0
    have hpre : IsPreconnected (g '' (Metric.ball (Φ x) r ∩ P)) :=
      (((convex_ball _ _).inter hP).isPreconnected).image _ (hgc.mono inter_subset_left)
    have h0 : (0 : ℝ) ∉ g '' (Metric.ball (Φ x) r ∩ P) := by
      rintro ⟨v, hv, h⟩
      exact hP0 v hv.2 ((hgz v hv.1).1 h)
    by_contra h
    push Not at h
    obtain ⟨⟨v, hv, hv'⟩, ⟨w, hw, hw'⟩⟩ := h
    exact h0 (hpre.Icc_subset ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ ⟨hv', hw'⟩)
  have hlin : IsLinearMap ℝ fun v : E₃ => v 2 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hloc : ∀ᶠ y in 𝓝 x, y ∈ Φ.source ∧ Φ y ∈ Metric.ball (Φ x) r :=
    (Φ.open_source.eventually_mem hxΦ).and
      ((Φ.continuousAt hxΦ).eventually (Metric.ball_mem_nhds _ hr))
  have hgy : ∀ y, y ∈ Φ.source → g (Φ y) = Ψ y 2 := fun y hy => by simp [hg, Φ.left_inv hy]
  have hex : ∀ b : Bool, ∃ y ∈ Φ.source, Φ y ∈ Metric.ball (Φ x) r ∧ side Ψ b y = 1 := fun b => by
    obtain ⟨y, h₁, h₂, h₃⟩ := ((frequently_side hΨ hxΨ hxS b).and_eventually hloc).exists
    exact ⟨y, h₂, h₃, h₁⟩
  rcases hconst _ (convex_halfSpace_gt hlin 0) (fun v hv => (ne_of_gt hv)) with hp | hp <;>
    rcases hconst _ (convex_halfSpace_lt hlin 0) (fun v hv => (ne_of_lt hv)) with hn | hn
  · obtain ⟨y, hy, hyb, hys⟩ := hex true
    rw [side_eq_one_iff, if_pos rfl, ← hgy y hy] at hys
    rcases lt_trichotomy (Φ y 2) 0 with h | h | h
    · exact (lt_asymm hys (hn _ ⟨hyb, h⟩)).elim
    · exact (hys.ne ((hgz _ hyb).2 h)).elim
    · exact (lt_asymm hys (hp _ ⟨hyb, h⟩)).elim
  · refine ⟨false, hloc.mono fun y ⟨hy, hyb⟩ => ?_⟩
    rcases lt_trichotomy (Φ y 2) 0 with h | h | h
    · have := hn _ ⟨hyb, h⟩
      rw [hgy y hy] at this
      simp [side, h, this]
    · have := (hgz _ hyb).2 h
      rw [hgy y hy] at this
      simp [side, h, this]
    · have := hp _ ⟨hyb, h⟩
      rw [hgy y hy] at this
      simp [side, h, this]
  · refine ⟨true, hloc.mono fun y ⟨hy, hyb⟩ => ?_⟩
    rcases lt_trichotomy (Φ y 2) 0 with h | h | h
    · have := hn _ ⟨hyb, h⟩
      rw [hgy y hy] at this
      simp [side, h, this]
    · have := (hgz _ hyb).2 h
      rw [hgy y hy] at this
      simp [side, h, this]
    · have := hp _ ⟨hyb, h⟩
      rw [hgy y hy] at this
      simp [side, h, this]
  · obtain ⟨y, hy, hyb, hys⟩ := hex false
    rw [side_eq_one_iff, if_neg (by simp), ← hgy y hy] at hys
    rcases lt_trichotomy (Φ y 2) 0 with h | h | h
    · exact (lt_asymm hys (hn _ ⟨hyb, h⟩)).elim
    · exact (hys.ne' ((hgz _ hyb).2 h)).elim
    · exact (lt_asymm hys (hp _ ⟨hyb, h⟩)).elim

private theorem side_xor_congr {Φ Ψ : OpenPartialHomeomorph M E₃} {b c : Bool} {y : M}
    (h : side Ψ false y = side Φ b y) : side Ψ c y = side Φ (b ^^ c) y := by
  cases c
  · simpa using h
  · simpa [side_not] using (side_not Ψ false y).trans (congrArg Neg.neg h)

/-- Only one exchange makes the sides of two sliced charts agree at a point of `S`. -/
private theorem side_eq_unique {Φ : OpenPartialHomeomorph M E₃} (hΦ : IsSliced S Φ) {x : M}
    (hx : x ∈ Φ.source) (hxS : x ∈ S) {b c : Bool} (h : ∀ᶠ y in 𝓝 x, side Φ b y = side Φ c y) :
    b = c := by
  by_contra hne
  obtain ⟨y, hy, hy'⟩ := ((frequently_side hΦ hx hxS c).and_eventually h).exists
  rw [hy, Bool.eq_not_of_ne hne, side_not, hy] at hy'
  norm_num at hy'

section Bicollar

variable {X : Type*} [TopologicalSpace X] {f : X → M}

/-- The charts of the covering of sides. -/
private abbrev SliceChart (f : X → M) : Type _ :=
  {Φ : OpenPartialHomeomorph M E₃ // IsSliced (range f) Φ}

open Classical in
/-- Whether the sides of the second chart are those of the first exchanged. -/
private def exchange (i j : SliceChart f) (x : X) : Bool :=
  decide (∀ᶠ y in 𝓝 (f x), side j.1 false y = side i.1 true y)

omit [TopologicalSpace X] in
private theorem side_exchange (i j : SliceChart f) {x : X} (hi : f x ∈ i.1.source)
    (hj : f x ∈ j.1.source) :
    ∀ᶠ y in 𝓝 (f x), side j.1 false y = side i.1 (exchange i j x) y := by
  obtain ⟨b, hb⟩ := exists_side_eq i.2 j.2 hi hj (mem_range_self x)
  by_cases h : ∀ᶠ y in 𝓝 (f x), side j.1 false y = side i.1 true y
  · simp [exchange, h]
  · cases b
    · simpa [exchange, h] using hb
    · exact (h hb).elim

omit [TopologicalSpace X] in
private theorem exchange_eq (i j : SliceChart f) {x : X} (hi : f x ∈ i.1.source)
    (hj : f x ∈ j.1.source) {b : Bool}
    (h : ∀ᶠ y in 𝓝 (f x), side j.1 false y = side i.1 b y) : exchange i j x = b :=
  side_eq_unique i.2 hi (mem_range_self x)
    ((side_exchange i j hi hj).mp (h.mono fun _ h₁ h₂ => h₂.symm.trans h₁))

omit [TopologicalSpace X] in
private theorem exchange_comp (i j k : SliceChart f) {x : X} (hi : f x ∈ i.1.source)
    (hj : f x ∈ j.1.source) (hk : f x ∈ k.1.source) :
    exchange i k x = (exchange i j x ^^ exchange j k x) :=
  exchange_eq i k hi hk ((side_exchange j k hj hk).mp ((side_exchange i j hi hj).mono
    fun _ h₁ h₂ => h₂.trans (side_xor_congr h₁)))

/-- The covering of `X` by the two sides of `f X` in `M`. -/
private def sideCore (hf : Continuous f) (ix : X → SliceChart f)
    (hix : ∀ x, f x ∈ (ix x).1.source) :
    FiberBundleCore (SliceChart f) X Bool where
  baseSet i := f ⁻¹' i.1.source
  isOpen_baseSet i := i.1.open_source.preimage hf
  indexAt := ix
  mem_baseSet_at := hix
  coordChange i j x v := v ^^ exchange i j x
  coordChange_self i x hx v := by
    rw [exchange_eq i i hx hx (b := false) (Eventually.of_forall fun _ => rfl), Bool.xor_false]
  continuousOn_coordChange i j := by
    rintro ⟨x, v⟩ ⟨⟨hi, hj⟩, -⟩
    refine ContinuousAt.continuousWithinAt
      ((continuousAt_const (y := v ^^ exchange i j x)).congr ?_)
    have hev : ∀ᶠ q : X × Bool in 𝓝 (x, v), f q.1 ∈ i.1.source ∧ f q.1 ∈ j.1.source ∧ q.2 = v ∧
        ∀ᶠ y in 𝓝 (f q.1), side j.1 false y = side i.1 (exchange i j x) y := by
      have hc : ContinuousAt (fun q : X × Bool => f q.1) (x, v) :=
        (hf.comp continuous_fst).continuousAt
      exact (hc.eventually (i.1.open_source.eventually_mem hi)).and
        ((hc.eventually (j.1.open_source.eventually_mem hj)).and
          (((isOpen_discrete {v}).preimage continuous_snd).eventually_mem (by simp) |>.and
            (hc.eventually (side_exchange i j hi hj).eventually_nhds)))
    filter_upwards [hev] with q ⟨hqi, hqj, hqv, hq⟩
    simp only [exchange_eq i j hqi hqj hq, hqv]
  coordChange_comp i j k x hx v := by
    rw [exchange_comp i j k hx.1.1 hx.1.2 hx.2, Bool.xor_assoc]

/-- A simply connected surface with sliced charts has a coherent choice of a side: for the given
charts, their sides exchanged or not, such that these sides agree near the points of the surface
common to two of the charts, after shrinking these. -/
private theorem exists_coherent_sides [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hf : IsEmbedding f) (ix : X → SliceChart f) (hix : ∀ x, f x ∈ (ix x).1.source) :
    ∃ (b : X → Bool) (R : X → Set M), (∀ x, IsOpen (R x)) ∧
      (∀ x, f x ∈ R x ∧ R x ⊆ (ix x).1.source) ∧
      ∀ x z w, f w ∈ R x → f w ∈ R z →
        ∀ᶠ y in 𝓝 (f w), side (ix x).1 (b x) y = side (ix z).1 (b z) y := by
  set Z := sideCore hf.continuous ix hix
  have hcov : IsCoveringMap Z.proj :=
    IsCoveringMap.mk _ (fun _ => Bool) (fun x => Z.localTrivAt x) fun x =>
      Z.mem_localTrivAt_baseSet x
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀
    ⟨x₀, false⟩ rfl
  have hs' : ∀ x, Z.proj (s x) = x := congrFun hs
  set coord : SliceChart f → X → Bool := fun i x => (Z.localTriv i (s x)).2
  have hcoord : ∀ i j x, f x ∈ i.1.source → f x ∈ j.1.source →
      coord j x = (coord i x ^^ exchange i j x) := by
    intro i j x hi hj
    have hsx := hs' x
    simp only [coord, FiberBundleCore.localTriv_apply]
    generalize s x = p at hsx ⊢
    obtain ⟨y, v⟩ := p
    change y = x at hsx
    subst hsx
    exact (Z.coordChange_comp (Z.indexAt y) i j y ⟨⟨Z.mem_baseSet_at y, hi⟩, hj⟩ v).symm
  have hcc : ∀ i : SliceChart f, ContinuousOn (coord i) (Z.baseSet i) := fun i => by
    refine continuous_snd.comp_continuousOn
      ((Z.localTriv i).continuousOn.comp s.continuous.continuousOn fun x hx => ?_)
    rw [FiberBundleCore.mem_localTriv_source]
    show Z.proj (s x) ∈ Z.baseSet i
    rw [hs' x]
    exact hx
  have hR : ∀ x, ∃ R : Set M, IsOpen R ∧ f x ∈ R ∧ R ⊆ (ix x).1.source ∧
      ∀ w, f w ∈ R → coord (ix x) w = coord (ix x) x := fun x => by
    have : {w | coord (ix x) w = coord (ix x) x} ∈ 𝓝 x :=
      ((hcc (ix x)).continuousAt ((Z.isOpen_baseSet _).mem_nhds (hix x))).eventually
        ((isOpen_discrete {coord (ix x) x}).eventually_mem rfl)
    rw [hf.nhds_eq_comap, mem_comap] at this
    obtain ⟨R, hR, hRw⟩ := this
    obtain ⟨R', hR'R, hR'o, hxR'⟩ := mem_nhds_iff.1 hR
    exact ⟨R' ∩ (ix x).1.source, hR'o.inter (ix x).1.open_source, ⟨hxR', hix x⟩,
      inter_subset_right, fun w hw => hRw (hR'R hw.1)⟩
  choose R hRo hxR hRs hRc using hR
  refine ⟨fun x => coord (ix x) x, R, hRo, fun x => ⟨hxR x, hRs x⟩, fun x z w hwx hwz => ?_⟩
  have hx := hRs x hwx
  have hz := hRs z hwz
  filter_upwards [side_exchange (ix x) (ix z) hx hz] with y hy
  rw [side_xor_congr (c := coord (ix z) z) hy, ← hRc z w hwz, ← hRc x w hwx,
    hcoord (ix x) (ix z) w hx hz, Bool.xor_comm, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-! ### Motions across the surface -/

/-- The sign of a choice of side. -/
private def sign' (b : Bool) : ℝ := if b then -1 else 1

/-- The unit vector of a side of the plane `v₂ = 0`. -/
private def dir (b : Bool) : E₃ := sign' b • EuclideanSpace.single (2 : Fin 3) 1

private theorem dir_two (b : Bool) : dir b 2 = sign' b := by simp [dir]

private theorem sign'_ne (b : Bool) : sign' b ≠ 0 := by cases b <;> simp [sign']

private theorem sign'_mul_self (b : Bool) : sign' b * sign' b = 1 := by cases b <;> simp [sign']

private theorem side_eq_one_iff_sign {Φ : OpenPartialHomeomorph M E₃} {b : Bool} {y : M} :
    side Φ b y = 1 ↔ 0 < sign' b * Φ y 2 := by
  rw [side_eq_one_iff]
  cases b <;> simp [sign']

open Classical in
/-- The translation in the chart `Φ` in the direction `d`, cut off by `ρ`, for the time `q.1`. -/
private def push (Φ : OpenPartialHomeomorph M E₃) (ρ : E₃ → ℝ) (d : E₃) (q : ℝ × M) : M :=
  if q.2 ∈ Φ.source then Φ.symm (Φ q.2 + (q.1 * ρ (Φ q.2)) • d) else q.2

private theorem push_zero (Φ : OpenPartialHomeomorph M E₃) (ρ : E₃ → ℝ) (d : E₃) (y : M) :
    push Φ ρ d (0, y) = y := by
  simp only [push, zero_mul, zero_smul, add_zero]
  split_ifs with h
  exacts [Φ.left_inv h, rfl]

private theorem push_eq_self {Φ : OpenPartialHomeomorph M E₃} {ρ : E₃ → ℝ} {d : E₃} {B : Set E₃}
    (hρ : ∀ v ∉ B, ρ v = 0) {q : ℝ × M} (hq : q.2 ∉ Φ.symm '' B) : push Φ ρ d q = q.2 := by
  simp only [push]
  split_ifs with h
  · rw [hρ _ fun hB => hq ⟨_, hB, Φ.left_inv h⟩, mul_zero, zero_smul, add_zero, Φ.left_inv h]
  · rfl

/-- The behaviour of one motion at a point of the surface with the chart `α` and the side `β`:
it is continuous nearby, and in the chart `α` it is of class `C¹` at time `0` with a velocity that
does not point to the other side, and points to the chosen side where the cutoff is positive. -/
private theorem exists_push_deriv [T2Space M] {α Φ : OpenPartialHomeomorph M E₃}
    (hα : IsSliced S α) (hΦ : IsSliced S Φ) {y₀ : M} (hyα : y₀ ∈ α.source) (hy : y₀ ∈ S)
    {ρ : E₃ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρ0 : ∀ v, 0 ≤ ρ v) {B : Set E₃} (hB : IsCompact B)
    (hBt : B ⊆ Φ.target) (hρB : ∀ v ∉ B, ρ v = 0) {β b : Bool}
    (hnear : y₀ ∈ Φ.symm '' B → (∀ᶠ y in 𝓝 y₀, side α β y = side Φ b y) ∧
      ContDiffAt ℝ 1 (α ∘ Φ.symm) (Φ y₀) ∧ ContDiffAt ℝ 1 (Φ ∘ α.symm) (α y₀)) :
    ∃ a : E₃, 0 ≤ sign' β * a 2 ∧
      (y₀ ∈ Φ.source → 0 < ρ (Φ y₀) → 0 < sign' β * a 2) ∧
      (∀ᶠ q in 𝓝 ((0 : ℝ), y₀), ContinuousAt (push Φ ρ (dir b)) q) ∧
      ContDiffAt ℝ 1 (fun p : ℝ × E₃ => α (push Φ ρ (dir b) (p.1, α.symm p.2))) (0, α y₀) ∧
      HasFDerivAt (fun p : ℝ × E₃ => α (push Φ ρ (dir b) (p.1, α.symm p.2)))
        (ContinuousLinearMap.snd ℝ ℝ E₃ + (ContinuousLinearMap.fst ℝ ℝ E₃).smulRight a)
        (0, α y₀) := by
  have hαc : ContinuousAt (fun p : ℝ × E₃ => α.symm p.2) (0, α y₀) :=
    (α.continuousAt_symm (α.map_source hyα)).comp (f := fun p : ℝ × E₃ => p.2)
      (x := ((0 : ℝ), α y₀)) continuous_snd.continuousAt
  by_cases hyB : y₀ ∈ Φ.symm '' B
  swap
  · have hC : IsClosed (Φ.symm '' B) :=
      (hB.image_of_continuousOn (Φ.continuousOn_symm.mono hBt)).isClosed
    refine ⟨0, by simp, fun h hpos => ?_, ?_, ?_, ?_⟩
    · exact absurd (hρB _ fun hv => hyB ⟨_, hv, Φ.left_inv h⟩) hpos.ne'
    · filter_upwards [(hC.isOpen_compl.preimage continuous_snd).eventually_mem
        (show ((0 : ℝ), y₀) ∈ Prod.snd ⁻¹' (Φ.symm '' B)ᶜ from hyB)] with q hq
      refine continuous_snd.continuousAt.congr ?_
      filter_upwards [(hC.isOpen_compl.preimage continuous_snd).eventually_mem hq] with r hr
      exact (push_eq_self hρB hr).symm
    all_goals
      have hev : ∀ᶠ p : ℝ × E₃ in 𝓝 (0, α y₀),
          α (push Φ ρ (dir b) (p.1, α.symm p.2)) = p.2 := by
        filter_upwards [hαc.eventually (hC.isOpen_compl.eventually_mem
            (show α.symm (α y₀) ∈ (Φ.symm '' B)ᶜ by rwa [α.left_inv hyα])),
          continuous_snd.continuousAt.eventually (α.open_target.eventually_mem
            (show ((0 : ℝ), α y₀).2 ∈ α.target from α.map_source hyα))] with p hp hp'
        rw [push_eq_self hρB (q := (p.1, α.symm p.2)) hp, α.right_inv hp']
    · exact contDiffAt_snd.congr_of_eventuallyEq hev
    · have h0 : (ContinuousLinearMap.fst ℝ ℝ E₃).smulRight (0 : E₃) = 0 := by ext <;> simp
      rw [h0, add_zero]
      exact hasFDerivAt_snd.congr_of_eventuallyEq hev
  · obtain ⟨hside, hτ, hσ⟩ := hnear hyB
    have hyΦ : y₀ ∈ Φ.source := by
      obtain ⟨v, hv, rfl⟩ := hyB
      exact Φ.map_target (hBt hv)
    set d := dir b
    set τ : E₃ → E₃ := α ∘ Φ.symm with hτdef
    set σ : E₃ → E₃ := Φ ∘ α.symm with hσdef
    set Dτ := fderiv ℝ τ (Φ y₀)
    set Dσ := fderiv ℝ σ (α y₀)
    have hDτ : HasFDerivAt τ Dτ (Φ y₀) := (hτ.differentiableAt one_ne_zero).hasFDerivAt
    have hDσ : HasFDerivAt σ Dσ (α y₀) := (hσ.differentiableAt one_ne_zero).hasFDerivAt
    have hσ0 : σ (α y₀) = Φ y₀ := by simp [σ, α.left_inv hyα]
    have hid : Dτ.comp Dσ = ContinuousLinearMap.id ℝ E₃ := by
      refine ((hσ0.symm ▸ hDτ).comp _ hDσ).unique
        ((hasFDerivAt_id _).congr_of_eventuallyEq ?_)
      filter_upwards [(α.continuousAt_symm (α.map_source hyα)).eventually
        (Φ.open_source.eventually_mem (show α.symm (α y₀) ∈ Φ.source by rwa [α.left_inv hyα])),
        α.open_target.eventually_mem (α.map_source hyα)] with w hw hw'
      simp [τ, σ, Φ.left_inv hw, α.right_inv hw']
    -- the velocity of the translation, read in `α`
    have hline : ∀ u : E₃, HasDerivAt (fun t : ℝ => τ (Φ y₀ + t • u) 2) (Dτ u 2) 0 := fun u => by
      have h1 : HasDerivAt (fun t : ℝ => Φ y₀ + t • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (Φ y₀)
      have h2 := (EuclideanSpace.proj (2 : Fin 3) : E₃ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hDτ.comp_hasDerivAt_of_eq 0 h1 (by simp))
      exact h2
    have hlc : ∀ u : E₃, ∀ᶠ t : ℝ in 𝓝 0, Φ y₀ + t • u ∈ Φ.target ∧
        Φ.symm (Φ y₀ + t • u) ∈ α.source := fun u => by
      have hc : ContinuousAt (fun t : ℝ => Φ y₀ + t • u) 0 := by fun_prop
      have h0 : Φ y₀ + (0 : ℝ) • u = Φ y₀ := by simp
      refine (hc.eventually (Φ.open_target.eventually_mem (by simpa using Φ.map_source hyΦ))).and
        (hc.eventually (?_ : ∀ᶠ v in 𝓝 (Φ y₀ + (0 : ℝ) • u), Φ.symm v ∈ α.source))
      rw [h0]
      exact (Φ.continuousAt_symm (Φ.map_source hyΦ)).eventually
        (α.open_source.eventually_mem (by rwa [Φ.left_inv hyΦ]))
    have hplane : ∀ u : E₃, u 2 = 0 → Dτ u 2 = 0 := fun u hu => by
      refine (hline u).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hlc u] with t ⟨ht, htα⟩
      refine (hα _ htα).1 ((hΦ _ (Φ.map_target ht)).2 ?_)
      rw [Φ.right_inv ht]
      simp [hu, (hΦ _ hyΦ).1 hy]
    have hne : Dτ d 2 ≠ 0 := fun h0 => by
      have hall : ∀ u, Dτ u 2 = 0 := fun u => by
        have := hplane (u - (u 2 * sign' b) • d) (by
          simp [d, dir_two, mul_assoc, sign'_mul_self])
        rw [map_sub, map_smul] at this
        simpa [h0] using this
      have := hall (Dσ (EuclideanSpace.single (2 : Fin 3) 1))
      rw [show Dτ (Dσ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = _ from
        DFunLike.congr_fun hid _] at this
      simp at this
    have hnn : 0 ≤ sign' β * Dτ d 2 := by
      refine ge_of_tendsto ((hline d).const_mul (sign' β)).tendsto_slope_zero_right ?_
      have hs : ∀ᶠ t : ℝ in 𝓝 0, side α β (Φ.symm (Φ y₀ + t • d)) =
          side Φ b (Φ.symm (Φ y₀ + t • d)) := by
        have hc : Tendsto (fun t : ℝ => Φ.symm (Φ y₀ + t • d)) (𝓝 0) (𝓝 y₀) := by
          conv in 𝓝 y₀ => rw [← Φ.left_inv hyΦ]
          refine (Φ.continuousAt_symm (Φ.map_source hyΦ)).tendsto.comp ?_
          simpa using (show Continuous fun t : ℝ => Φ y₀ + t • d by fun_prop).tendsto 0
        exact hc.eventually hside
      filter_upwards [(hs.and (hlc d)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with t ⟨hts, ht, htα⟩ (ht0 : 0 < t)
      have h0 : τ (Φ y₀) 2 = 0 := by simpa [τ, Φ.left_inv hyΦ] using (hα _ hyα).1 hy
      have h1 : side Φ b (Φ.symm (Φ y₀ + t • d)) = 1 := by
        rw [side_eq_one_iff_sign, Φ.right_inv ht]
        simp [d, dir_two, (hΦ _ hyΦ).1 hy]
        rw [mul_comm t, ← mul_assoc, sign'_mul_self, one_mul]
        exact ht0
      rw [h1, side_eq_one_iff_sign] at hts
      simp only [zero_add, zero_smul, add_zero, h0, mul_zero, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ht0.le) hts.le
    have hpos : 0 < sign' β * Dτ d 2 := hnn.lt_of_ne (mul_ne_zero (sign'_ne β) hne).symm
    refine ⟨ρ (Φ y₀) • Dτ d, ?_, fun _ hr => ?_, ?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, mul_left_comm (sign' β)]
      exact mul_nonneg (hρ0 _) hnn
    · simp only [PiLp.smul_apply, smul_eq_mul, mul_left_comm (sign' β)]
      exact mul_pos hr hpos
    · have hc : ContinuousAt (fun q : ℝ × M => Φ q.2 + (q.1 * ρ (Φ q.2)) • d) (0, y₀) := by
        have h1 : ContinuousAt (fun q : ℝ × M => Φ q.2) (0, y₀) :=
          (Φ.continuousAt hyΦ).comp continuous_snd.continuousAt
        exact h1.add ((continuous_fst.continuousAt.mul
          (hρ.continuous.continuousAt.comp h1)).smul continuousAt_const)
      filter_upwards [continuous_snd.continuousAt.eventually (Φ.open_source.eventually_mem
          (show ((0 : ℝ), y₀).2 ∈ Φ.source from hyΦ)),
        hc.eventually (Φ.open_target.eventually_mem (by simpa using Φ.map_source hyΦ))]
        with q hq hqt
      have h1 : ContinuousAt (fun r : ℝ × M => Φ r.2) q :=
        (Φ.continuousAt hq).comp continuous_snd.continuousAt
      refine ((Φ.continuousAt_symm hqt).comp (f := fun r : ℝ × M => Φ r.2 + (r.1 * ρ (Φ r.2)) • d)
        (h1.add ((continuous_fst.continuousAt.mul
          (hρ.continuous.continuousAt.comp h1)).smul continuousAt_const))).congr ?_
      filter_upwards [(Φ.open_source.preimage continuous_snd).eventually_mem hq] with r hr
      exact (if_pos hr).symm
    · have hev : ∀ᶠ p : ℝ × E₃ in 𝓝 (0, α y₀), α (push Φ ρ d (p.1, α.symm p.2)) =
          τ (σ p.2 + (p.1 * ρ (σ p.2)) • d) := by
        filter_upwards [hαc.eventually (Φ.open_source.eventually_mem
          (show α.symm (α y₀) ∈ Φ.source by rwa [α.left_inv hyα]))] with p hp
        simp [push, τ, σ, hp]
      have hσp : HasFDerivAt (fun p : ℝ × E₃ => σ p.2)
          (Dσ.comp (ContinuousLinearMap.snd ℝ ℝ E₃)) (0, α y₀) :=
        hDσ.comp ((0 : ℝ), α y₀) (f := Prod.snd) hasFDerivAt_snd
      have hρp := ((hρ.differentiable one_ne_zero) (σ (α y₀))).hasFDerivAt.comp
        ((0 : ℝ), α y₀) hσp
      have hin := hσp.add ((hasFDerivAt_fst.mul hρp).smul_const d)
      have htot := (show HasFDerivAt τ Dτ (σ (α y₀) + ((0 : ℝ) * ρ (σ (α y₀))) • d) by
        simpa [hσ0] using hDτ).comp ((0 : ℝ), α y₀) hin
      refine ⟨?_, (htot.congr_of_eventuallyEq hev).congr_fderiv ?_⟩
      · have hσc : ContDiffAt ℝ 1 (fun p : ℝ × E₃ => σ p.2) (0, α y₀) :=
          ContDiffAt.comp ((0 : ℝ), α y₀) (g := σ) (f := Prod.snd) hσ contDiffAt_snd
        refine (ContDiffAt.comp _ (g := τ) ?_ (hσc.add ((contDiffAt_fst.mul
          (hρ.contDiffAt.comp _ hσc)).smul contDiffAt_const))).congr_of_eventuallyEq hev
        simpa [hσ0] using hτ
      · refine ContinuousLinearMap.ext fun p => ?_
        have h2 := DFunLike.congr_fun hid p.2
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
        simp [hσ0, h2, smul_smul, mul_comm]

/-- The composite of finitely many motions. -/
private def chain (P : X → ℝ × M → M) : List X → ℝ × M → M
  | [], q => q.2
  | k :: l, q => P k (q.1, chain P l q)

omit [TopologicalSpace M] [TopologicalSpace X] in
private theorem chain_zero {P : X → ℝ × M → M} (hP : ∀ k y, P k (0, y) = y) :
    ∀ (l : List X) (y : M), chain P l (0, y) = y
  | [], _ => rfl
  | k :: l, y => by simp [chain, chain_zero hP l y, hP]

omit [TopologicalSpace X] in
/-- The velocity of a composite of motions at time `0` is the sum of their velocities. -/
private theorem exists_chain_deriv {P : X → ℝ × M → M} (hP : ∀ k y, P k (0, y) = y)
    {α : OpenPartialHomeomorph M E₃} {y₀ : M} (hy : y₀ ∈ α.source) {s : ℝ} {pos : X → Prop}
    (h : ∀ k, ∃ a : E₃, 0 ≤ s * a 2 ∧ (pos k → 0 < s * a 2) ∧
      (∀ᶠ q in 𝓝 ((0 : ℝ), y₀), ContinuousAt (P k) q) ∧
      ContDiffAt ℝ 1 (fun p : ℝ × E₃ => α (P k (p.1, α.symm p.2))) (0, α y₀) ∧
      HasFDerivAt (fun p : ℝ × E₃ => α (P k (p.1, α.symm p.2)))
        (ContinuousLinearMap.snd ℝ ℝ E₃ + (ContinuousLinearMap.fst ℝ ℝ E₃).smulRight a)
        (0, α y₀)) :
    ∀ l : List X, ∃ A : E₃, 0 ≤ s * A 2 ∧ ((∃ k ∈ l, pos k) → 0 < s * A 2) ∧
      (∀ᶠ q in 𝓝 ((0 : ℝ), y₀), ContinuousAt (chain P l) q) ∧
      ContDiffAt ℝ 1 (fun p : ℝ × E₃ => α (chain P l (p.1, α.symm p.2))) (0, α y₀) ∧
      HasFDerivAt (fun p : ℝ × E₃ => α (chain P l (p.1, α.symm p.2)))
        (ContinuousLinearMap.snd ℝ ℝ E₃ + (ContinuousLinearMap.fst ℝ ℝ E₃).smulRight A)
        (0, α y₀) := by
  intro l
  induction l with
  | nil =>
    have hev : ∀ᶠ p : ℝ × E₃ in 𝓝 (0, α y₀), α (chain P [] (p.1, α.symm p.2)) = p.2 := by
      filter_upwards [continuous_snd.continuousAt.eventually (α.open_target.eventually_mem
        (show ((0 : ℝ), α y₀).2 ∈ α.target from α.map_source hy))] with p hp
      exact α.right_inv hp
    refine ⟨0, by simp, by simp, Eventually.of_forall fun q => continuous_snd.continuousAt,
      contDiffAt_snd.congr_of_eventuallyEq hev, ?_⟩
    have h0 : (ContinuousLinearMap.fst ℝ ℝ E₃).smulRight (0 : E₃) = 0 := by ext <;> simp
    rw [h0, add_zero]
    exact hasFDerivAt_snd.congr_of_eventuallyEq hev
  | cons k l ih =>
    obtain ⟨A, hA, hApos, hAc, hAd, hAD⟩ := ih
    obtain ⟨a, ha, hapos, hac, had, haD⟩ := h k
    have hc₀ : Tendsto (fun q : ℝ × M => (q.1, chain P l q)) (𝓝 (0, y₀)) (𝓝 (0, y₀)) := by
      have := continuous_fst.continuousAt.prodMk hAc.self_of_nhds (x := ((0 : ℝ), y₀))
      simpa [ContinuousAt, chain_zero hP] using this
    have hin : ∀ᶠ p : ℝ × E₃ in 𝓝 (0, α y₀), chain P l (p.1, α.symm p.2) ∈ α.source := by
      have hαc : Tendsto (fun p : ℝ × E₃ => (p.1, α.symm p.2)) (𝓝 (0, α y₀))
          (𝓝 (0, y₀)) := by
        have := continuous_fst.continuousAt.prodMk
          ((α.continuousAt_symm (α.map_source hy)).comp
            (f := fun p : ℝ × E₃ => p.2) (x := ((0 : ℝ), α y₀)) continuous_snd.continuousAt)
        simpa [ContinuousAt, α.left_inv hy] using this
      exact ((continuous_snd.tendsto _).comp (hc₀.comp hαc)).eventually
        (α.open_source.eventually_mem hy)
    have hev : ∀ᶠ p : ℝ × E₃ in 𝓝 (0, α y₀), α (chain P (k :: l) (p.1, α.symm p.2)) =
        (fun p : ℝ × E₃ => α (P k (p.1, α.symm p.2))) (p.1, α (chain P l (p.1, α.symm p.2))) := by
      filter_upwards [hin] with p hp
      simp [chain, α.left_inv hp]
    have hbase : α (chain P l ((0 : ℝ), α.symm (α y₀))) = α y₀ := by
      rw [chain_zero hP, α.left_inv hy]
    refine ⟨A + a, ?_, ?_, ?_, ?_, ?_⟩
    · rw [PiLp.add_apply, mul_add]
      exact add_nonneg hA ha
    · rintro ⟨j, hj, hjp⟩
      rw [PiLp.add_apply, mul_add]
      rcases List.mem_cons.1 hj with rfl | hj
      · exact add_pos_of_nonneg_of_pos hA (hapos hjp)
      · exact add_pos_of_pos_of_nonneg (hApos ⟨j, hj, hjp⟩) ha
    · filter_upwards [hAc, hc₀.eventually hac] with q hq hq'
      exact hq'.comp (f := fun r : ℝ × M => (r.1, chain P l r))
        (continuous_fst.continuousAt.prodMk hq)
    · exact ((ContDiffAt.comp ((0 : ℝ), α y₀)
        (g := fun p : ℝ × E₃ => α (P k (p.1, α.symm p.2))) (by rwa [hbase])
        (contDiffAt_fst.prodMk hAd))).congr_of_eventuallyEq hev
    · refine ((HasFDerivAt.comp ((0 : ℝ), α y₀)
        (g := fun p : ℝ × E₃ => α (P k (p.1, α.symm p.2)))
        (by rw [hbase]; exact haD) (hasFDerivAt_fst.prodMk hAD)).congr_of_eventuallyEq
          hev).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p => ?_
      simp [add_assoc]

/-- **Bicollars from sliced charts.**  Let `f` be an embedding of a compact simply connected
surface in a Hausdorff space, and at each point let a chart with values in `ℝ³` take the image of
`f` to the coordinate plane `v₂ = 0`, two of the charts being related by `C¹` changes at their
common points of the image.  Then `f` extends to an embedding of the product with `[-1, 1]`. -/
theorem exists_bicollar_of_sliced [T2Space M] [CompactSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (hf : IsEmbedding f)
    (Φ : X → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hΦ : ∀ x, f x ∈ (Φ x).source)
    (hsl : ∀ x, ∀ y ∈ (Φ x).source, y ∈ range f ↔ Φ x y 2 = 0)
    (htr : ∀ i j x, f x ∈ (Φ i).source → f x ∈ (Φ j).source →
      ContDiffAt ℝ 1 (Φ j ∘ (Φ i).symm) (Φ i (f x))) :
    ∃ C : C(X × Icc (-1 : ℝ) 1, M), IsEmbedding C ∧
      ∀ x, C (x, ⟨0, by norm_num, by norm_num⟩) = f x := by
  classical
  obtain ⟨b, R, hRo, hR, hcoh⟩ := exists_coherent_sides hf (fun x => ⟨Φ x, hsl x⟩) hΦ
  -- cutoffs
  have hbump : ∀ x, ∃ β : ContDiffBump (Φ x (f x)),
      Metric.closedBall (Φ x (f x)) β.rOut ⊆ (Φ x).target ∩ (Φ x).symm ⁻¹' R x := fun x => by
    obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((Φ x).isOpen_inter_preimage_symm (hRo x)).mem_nhds
        ⟨(Φ x).map_source (hΦ x), show (Φ x).symm _ ∈ R x by
          rw [(Φ x).left_inv (hΦ x)]; exact (hR x).1⟩)
    exact ⟨⟨r / 2, r, by linarith, by linarith⟩, hr'⟩
  choose β hβ using hbump
  let P : X → ℝ × M → M := fun k => push (Φ k) (β k) (dir (b k))
  have hP : ∀ k y, P k (0, y) = y := fun k => push_zero _ _ _
  -- finitely many cutoffs suffice
  set V : X → Set X := fun k =>
    f ⁻¹' ((Φ k).source ∩ Φ k ⁻¹' Metric.ball (Φ k (f k)) (β k).rOut)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V
    (fun k => ((Φ k).isOpen_inter_preimage Metric.isOpen_ball).preimage hf.continuous)
    fun x _ => mem_iUnion.2 ⟨x, hΦ x, Metric.mem_ball_self (β x).rOut_pos⟩
  set F : ℝ × X → M := fun q => chain P t.toList (q.1, f q.2)
  have hF0 : ∀ x, F (0, x) = f x := fun x => chain_zero hP _ _
  -- near each point of the surface
  have hloc : ∀ x, (∀ᶠ q in 𝓝 ((0 : ℝ), x), ContinuousAt F q) ∧
      ∃ u ∈ 𝓝 ((0 : ℝ), x), InjOn F u := fun x => by
    set α := Φ x
    have hxα : f x ∈ α.source := hΦ x
    obtain ⟨A, -, hApos, hAc, hAd, hAD⟩ := exists_chain_deriv (P := P) hP hxα
      (s := sign' (b x))
      (pos := fun k => f x ∈ (Φ k).source ∧ 0 < β k (Φ k (f x))) (fun k => by
        obtain ⟨a, h1, h2, h3⟩ := exists_push_deriv (S := range f) (hsl x) (hsl k) hxα
          (mem_range_self x) ((β k).contDiff (n := 1)) (fun _ => (β k).nonneg)
          (isCompact_closedBall (Φ k (f k)) (β k).rOut) (fun v hv => (hβ k hv).1)
          (fun v hv => (β k).zero_of_le_dist (not_le.1 fun h => hv h).le)
          (β := b x) (b := b k) fun ⟨v, hv, hvx⟩ => by
            have hxk : f x ∈ R k := hvx ▸ (hβ k hv).2
            exact ⟨hcoh x k x (hR x).1 hxk, htr k x x ((hR k).2 hxk) hxα,
              htr x k x hxα ((hR k).2 hxk)⟩
        exact ⟨a, h1, fun h => h2 h.1 h.2, h3⟩) t.toList
    have hA : A 2 ≠ 0 := by
      obtain ⟨k, hk, hk', hk''⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact right_ne_zero_of_mul (hApos ⟨k, by simpa using hk, hk',
        (β k).pos_of_mem_ball hk''⟩).ne'
    have hcf : Continuous fun q : ℝ × X => (q.1, f q.2) :=
      continuous_fst.prodMk (hf.continuous.comp continuous_snd)
    have hFc : ∀ᶠ q in 𝓝 ((0 : ℝ), x), ContinuousAt F q :=
      ((hcf.tendsto _).eventually hAc).mono fun q hq => hq.comp (f := fun r : ℝ × X => (r.1, f r.2)) hcf.continuousAt
    refine ⟨hFc, ?_⟩
    -- the track as a map of space, with invertible derivative
    let e : E₃ := EuclideanSpace.single (2 : Fin 3) 1
    let D : E₃ →L[ℝ] ℝ × E₃ := (EuclideanSpace.proj (2 : Fin 3)).prod
      (ContinuousLinearMap.id ℝ E₃ - (EuclideanSpace.proj (2 : Fin 3)).smulRight e)
    let Ψ : E₃ → E₃ := (fun p : ℝ × E₃ => α (chain P t.toList (p.1, α.symm p.2))) ∘ D
    have hw₀ : α (f x) 2 = 0 := (hsl x _ hxα).1 (mem_range_self x)
    have hD₀ : D (α (f x)) = (0, α (f x)) := by simp [D, hw₀]
    have hΨd : ContDiffAt ℝ 1 Ψ (α (f x)) :=
      ContDiffAt.comp _ (by rwa [hD₀]) D.contDiff.contDiffAt
    let L : E₃ →L[ℝ] E₃ :=
      (ContinuousLinearMap.snd ℝ ℝ E₃ + (ContinuousLinearMap.fst ℝ ℝ E₃).smulRight A).comp D
    have hL : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h2 := congrArg (fun v : E₃ => v 2) hu
      simp [L, D, e] at h2
      have hu2 : u 2 = 0 := h2.resolve_right hA
      simpa [L, D, e, hu2] using hu
    let L' : E₃ ≃L[ℝ] E₃ := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hL))
    have hΨD : HasFDerivAt Ψ (L' : E₃ →L[ℝ] E₃) (α (f x)) :=
      HasFDerivAt.comp _ (by rw [hD₀]; exact hAD) D.hasFDerivAt
    set Θ := hΨd.toOpenPartialHomeomorph Ψ hΨD one_ne_zero
    let κ : ℝ × X → E₃ := fun q => α (f q.2) + q.1 • e
    have hxs : f ((0 : ℝ), x).2 ∈ α.source := hxα
    refine ⟨{q | f q.2 ∈ α.source ∧ κ q ∈ Θ.source},
      inter_mem ((hf.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
        (α.open_source.mem_nhds hxs)) ?_, ?_⟩
    · refine ContinuousAt.preimage_mem_nhds (f := κ) ?_ (Θ.open_source.mem_nhds ?_)
      · exact ((α.continuousAt hxs).comp (f := fun q : ℝ × X => f q.2) (x := ((0 : ℝ), x))
          (hf.continuous.comp continuous_snd).continuousAt).add
          (continuous_fst.continuousAt.smul continuousAt_const)
      · simpa [κ] using hΨd.mem_toOpenPartialHomeomorph_source hΨD one_ne_zero
    · intro q hq q' hq' h
      have hκ : ∀ r : ℝ × X, f r.2 ∈ α.source → Ψ (κ r) = α (F r) := fun r hr => by
        have h2 : α (f r.2) 2 = 0 := (hsl x _ hr).1 (mem_range_self _)
        have hD : D (κ r) = (r.1, α (f r.2)) := by
          simp [D, κ, e, h2]
        simp [Ψ, hD, α.left_inv hr, F]
      have hκκ : κ q = κ q' := Θ.injOn hq.2 hq'.2 <| by
        show Ψ (κ q) = Ψ (κ q')
        rw [hκ q hq.1, hκ q' hq'.1, h]
      have h0 : α (f q.2) 2 = 0 := (hsl x _ hq.1).1 (mem_range_self _)
      have h0' : α (f q'.2) 2 = 0 := (hsl x _ hq'.1).1 (mem_range_self _)
      have h1 : q.1 = q'.1 := by
        have := congrArg (fun v : E₃ => v 2) hκκ
        simpa [κ, e, h0, h0'] using this
      refine Prod.ext h1 (hf.injective (α.injOn hq.1 hq'.1 ?_))
      simpa [κ, h1] using hκκ
  -- a short interval of time
  have hmem : ∀ p ∈ ({0} : Set ℝ) ×ˢ (univ : Set X), p = (0, p.2) := fun p hp =>
    Prod.ext hp.1 rfl
  obtain ⟨T, hT, hTi⟩ := InjOn.exists_mem_nhdsSet (f := F)
    (s := ({0} : Set ℝ) ×ˢ (univ : Set X))
    (fun p hp q hq h => by
      rw [hmem p hp, hmem q hq, hF0, hF0] at h
      rw [hmem p hp, hmem q hq, hf.injective h])
    (isCompact_singleton.prod isCompact_univ)
    (fun p hp => hmem p hp ▸ (hloc p.2).1.self_of_nhds) (fun p hp => hmem p hp ▸ (hloc p.2).2)
  obtain ⟨u, v, hu, -, h0u, hv, huv⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_interior.inter isOpen_interior (s := interior T)
      (t := interior {q | ContinuousAt F q}))
    (fun p hp => ⟨subset_interior_iff_mem_nhdsSet.2 hT hp,
      hmem p hp ▸ mem_interior_iff_mem_nhds.2 (hloc p.2).1⟩)
  obtain ⟨ε, hε, hεu⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hu.mem_nhds (h0u rfl))
  have hsq : ∀ q : X × Icc (-1 : ℝ) 1,
      (ε * q.2, q.1) ∈ interior T ∩ interior {q | ContinuousAt F q} := fun q =>
    huv ⟨hεu (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le (abs_le.2 q.2.2)), hv (mem_univ _)⟩
  have hc : Continuous fun q : X × Icc (-1 : ℝ) 1 => F (ε * q.2, q.1) :=
    continuous_iff_continuousAt.2 fun q =>
      (show ContinuousAt F (ε * q.2, q.1) from (interior_subset (hsq q).2)).comp
        (f := fun q : X × Icc (-1 : ℝ) 1 => (ε * (q.2 : ℝ), q.1))
        (by fun_prop)
  refine ⟨⟨_, hc⟩, (hc.isClosedEmbedding fun q q' h => ?_).isEmbedding, fun x => ?_⟩
  · have h' := hTi (interior_subset (hsq q).1) (interior_subset (hsq q').1) h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    exact Prod.ext h2 (Subtype.ext (mul_left_cancel₀ hε.ne' h1))
  · simp [hF0]

end Bicollar

/-- **Smoothly embedded spheres are bicollared.**  A smoothly embedded 2-sphere in the interior of
a smooth 3-manifold with boundary extends to an embedding of `S² × [-1, 1]`. -/
theorem exists_bicollar_of_isSmoothEmbedding {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f)
    (hint : ∀ x, f x ∈ (𝓡∂ 3).interior M) :
    ∃ C : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-1 : ℝ) 1, M), IsEmbedding C ∧
      ∀ x, C (x, ⟨0, by norm_num, by norm_num⟩) = f x := by
  have : SimplyConnectedSpace (Metric.sphere (0 : E₃) 1) :=
    Metric.simplyConnectedSpace_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
  have : CompactSpace (Metric.sphere (0 : E₃) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : LocallyPathConnectedSpace (Metric.sphere (0 : E₃) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  set h := fun x => hf.isImmersion.isImmersionOfComplement_complement x with hh
  set G := hf.isImmersion.complement with hG
  have hfd : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2) × G) :=
    (h ⟨EuclideanSpace.single 0 1, by simp⟩).equiv.symm.toLinearEquiv.finiteDimensional
  have hfdG : FiniteDimensional ℝ G :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) G)
      LinearMap.inr_injective
  have hdim : Module.finrank ℝ G = Module.finrank ℝ ℝ := by
    have h1 := (h ⟨EuclideanSpace.single 0 1, by simp⟩).equiv.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
    rw [Module.finrank_self]
    exact (by omega : Module.finrank ℝ hf.isImmersion.complement = 1)
  let c : G ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq hdim
  let join : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] E₃ := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1 0, p.1 1, p.2]
      invFun := fun v => (!₂[v 0, v 1], v 2)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by
        refine Prod.ext ?_ (by simp)
        ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }
  have hjoin : ∀ p, join p 2 = p.2 := fun p => by simp [join]
  let Λ : ∀ _ : Metric.sphere (0 : E₃) 1, E₃ ≃L[ℝ] E₃ := fun x => (h x).equiv.symm.trans
    (((ContinuousLinearEquiv.refl ℝ _).prodCongr c).trans join)
  have hΛ : ∀ x w, Λ x w 2 = 0 ↔ ((h x).equiv.symm w).2 = 0 := fun x w => by
    simp [Λ, hjoin]
  have hpre : ∀ x, ∃ W : Set M, IsOpen W ∧ f ⁻¹' W = (h x).domChart.source := fun x => by
    obtain ⟨W, hW, hW'⟩ := hf.isEmbedding.isOpen_iff.1 (h x).domChart.open_source
    exact ⟨W, hW, hW'⟩
  choose W hW hWd using hpre
  let χ := fun x => (((h x).codChart.trans (TopManifold.halfSpaceInteriorChart 3)).trans
    (Λ x).toHomeomorph.toOpenPartialHomeomorph)
  have hP : ∀ x, IsOpen ((fun v => ((h x).equiv.symm ((Λ x).symm v)).1) ⁻¹'
      (h x).domChart.target) := fun x =>
    (h x).domChart.open_target.preimage (by fun_prop)
  let Φ := fun x => (χ x).restrOpen _ ((hW x).inter ((χ x).isOpen_inter_preimage (hP x)))
  have hcoe : ∀ x y, Φ x y = Λ x ((h x).codChart y).1 := fun x y => rfl
  have hsrc : ∀ x z, z ∈ (h x).domChart.source →
      f z ∈ (Φ x).source ∧ (h x).equiv.symm ((h x).codChart (f z)).1 =
        ((h x).domChart z, 0) := fun x z hz => by
    have hzc := (h x).source_subset_preimage_source hz
    have hmem : (h x).domChart z ∈ ((h x).domChart.extend (𝓡 2)).target := by
      simpa using (h x).domChart.map_source hz
    have hw := (h x).writtenInCharts hmem
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      id_eq, OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
      (h x).domChart.left_inv hz] at hw
    have hw' : (h x).equiv.symm ((h x).codChart (f z)).1 = ((h x).domChart z, 0) := by
      rw [show ((h x).codChart (f z)).1 = (h x).equiv ((h x).domChart z, 0) from hw]
      simp
    have h0 := Manifold.mem_interior_extend_target_of_mem_maximalAtlas (I := 𝓡∂ 3) (n := ∞)
      (by simp) (IsManifold.chart_mem_maximalAtlas (f z)) (h x).codChart_mem_maximalAtlas
      (mem_chart_source _ (f z)) hzc
      (by
        have := hint z
        rwa [ModelWithCorners.interior, mem_ofPred_eq, ModelWithCorners.isInteriorPoint_iff] at this)
    have h1 : (𝓡∂ 3) ((h x).codChart (f z)) ∈ interior (range (𝓡∂ 3)) :=
      interior_mono (h x).codChart.extend_target_subset_range h0
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h1
    have hχ : f z ∈ (χ x).source := by
      simp [χ, TopManifold.halfSpaceInteriorChart_source]
      exact ⟨hzc, h1⟩
    refine ⟨⟨hχ, (hWd x).symm.subset hz, hχ, ?_⟩, hw'⟩
    show ((h x).equiv.symm ((Λ x).symm (Λ x ((h x).codChart (f z)).1))).1 ∈
      (h x).domChart.target
    rw [ContinuousLinearEquiv.symm_apply_apply, hw']
    exact (h x).domChart.map_source hz
  refine exists_bicollar_of_sliced hf.isEmbedding Φ
    (fun x => (hsrc x x (h x).mem_domChart_source).1) (fun x y hy => ?_)
    fun i j x hi hj => ?_
  · obtain ⟨hyχ, hyW, -, hyP⟩ := hy
    constructor
    · rintro ⟨z, rfl⟩
      rw [hcoe, hΛ, (hsrc x z ((hWd x).subset hyW)).2]
    · intro h0
      rw [hcoe, hΛ] at h0
      change ((h x).equiv.symm ((Λ x).symm (Λ x ((h x).codChart y).1))).1 ∈
        (h x).domChart.target at hyP
      rw [ContinuousLinearEquiv.symm_apply_apply] at hyP
      set a := ((h x).equiv.symm ((h x).codChart y).1).1
      have hz := (h x).domChart.map_target hyP
      refine ⟨_, ((χ x).injOn hyχ (hsrc x _ hz).1.1 ?_).symm⟩
      show Λ x ((h x).codChart y).1 = Λ x ((h x).codChart (f ((h x).domChart.symm a))).1
      congr 1
      apply (h x).equiv.symm.injective
      rw [(hsrc x _ hz).2, (h x).domChart.right_inv hyP]
      exact Prod.ext rfl h0
  · obtain ⟨⟨⟨hic, hip⟩, -⟩, -⟩ := hi
    obtain ⟨⟨⟨hjc, -⟩, -⟩, -⟩ := hj
    have hip' : (0 : ℝ) < ((h i).codChart (f x)).1 0 := hip
    have hd : ContDiffAt ℝ ∞ ((𝓡∂ 3).extendCoordChange (h i).codChart (h j).codChart)
        ((h i).codChart (f x)).1 := by
      refine (ModelWithCorners.contDiffWithinAt_extendCoordChange'
        (h i).codChart_mem_maximalAtlas (h j).codChart_mem_maximalAtlas hic hjc).contDiffAt ?_
      exact mem_interior_iff_mem_nhds.1 (by
        rw [interior_range_modelWithCornersEuclideanHalfSpace]
        exact hip')
    have hd' : ContDiffAt ℝ 1 (fun v => Λ j
        ((𝓡∂ 3).extendCoordChange (h i).codChart (h j).codChart ((Λ i).symm v)))
        (Φ i (f x)) := by
      refine (Λ j).contDiff.contDiffAt.comp _ (ContDiffAt.comp _ ?_ (Λ i).symm.contDiff.contDiffAt)
      rw [hcoe, ContinuousLinearEquiv.symm_apply_apply]
      exact hd.of_le (by exact_mod_cast le_top)
    refine hd'.congr_of_eventuallyEq ?_
    have hpos : ∀ᶠ v in 𝓝 (Φ i (f x)), 0 < (Λ i).symm v 0 := by
      have hcont : Continuous fun v => (Λ i).symm v 0 := by fun_prop
      refine hcont.continuousAt.eventually (isOpen_Ioi.eventually_mem ?_)
      simpa [hcoe] using hip'
    filter_upwards [hpos] with v hv
    show Λ j ((h j).codChart ((h i).codChart.symm
      ((TopManifold.halfSpaceInteriorChart 3).symm ((Λ i).symm v)))).1 = Λ j
        ((h j).codChart ((h i).codChart.symm ((𝓡∂ 3).symm ((Λ i).symm v)))).1
    have heq : ((TopManifold.halfSpaceInteriorChart 3).symm ((Λ i).symm v)) =
        (𝓡∂ 3).symm ((Λ i).symm v) := by
      refine (TopManifold.halfSpaceInteriorChart 3).injOn
        ((TopManifold.halfSpaceInteriorChart 3).map_target hv) ?_ ?_
      · rw [TopManifold.halfSpaceInteriorChart_source]
        show 0 < ((𝓡∂ 3).symm ((Λ i).symm v)).1 0
        rw [show ((𝓡∂ 3).symm ((Λ i).symm v)).1 = _ from (𝓡∂ 3).right_inv (by
          rw [range_modelWithCornersEuclideanHalfSpace]; exact hv.le)]
        exact hv
      · rw [(TopManifold.halfSpaceInteriorChart 3).right_inv hv,
          TopManifold.halfSpaceInteriorChart_apply]
        exact ((𝓡∂ 3).right_inv (by
          rw [range_modelWithCornersEuclideanHalfSpace]; exact hv.le)).symm
    rw [heq]

end Manifold3
