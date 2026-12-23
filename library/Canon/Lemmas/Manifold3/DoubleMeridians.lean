/-
The meridian circles on the double of the standard handlebody, as attaching circles of both sheets.
-/
import Canon.Lemmas.Manifold3.AttachingCircles
import Canon.Lemmas.Manifold3.PantsDegree
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The meridian circles on the double of a handlebody

The positive real axis meets the disc with `g` holes in `g` segments: the `k`-th one runs from the
circle about `k` to the circle about `k + 1`, and the last one from the circle about `g - 1` to
the outer circle. The rectangle over such a segment is a disc in the handlebody which meets the
boundary surface exactly along its boundary circle, a meridian disc. The `g` boundary circles are
disjoint, and the boundary surface stays connected when they are removed, because the disc with
holes stays connected when the positive real axis is removed. Lifted to the double, every meridian
disc gives a disc in each of the two sheets with the same boundary circle, so the `g` circles are
at once attaching circles of the upper and of the lower sheet.

## Main results

* `Manifold3.isAttachingCircles_graphDouble`: discs in a closed set which meet its frontier in
  their boundary circles give attaching circles of a sheet of its double.
* `Manifold3.exists_chordDisc`: the rectangle over a chord of the disc with holes is a disc in the
  handlebody which meets the boundary surface along its boundary circle.
* `Manifold3.isPathConnected_discWithHoles_slit`: the disc with holes minus the positive real axis
  is path-connected.
* `Manifold3.exists_isAttachingCircles_double`: the meridian circles on the double of the standard
  handlebody of genus `g` are attaching circles of both sheets.
-/

open Set Metric Topology

namespace Manifold3

section GraphDouble

/-!
## Attaching circles on the double of a set
-/

variable {X : Type*} [MetricSpace X] {S : Set X} {g : ℕ}

/-- Circles on the common boundary of the two sheets of the double of a set `S`, modelled as the
union of the graphs of plus and minus the distance to the frontier of `S`. Discs `φ i` in `S`
which meet the frontier of `S` exactly along their boundary circles lift to each sheet, `σ = 1`
for the upper sheet and `σ = -1` for the lower one. If the boundary circles are pairwise disjoint,
their lifts `γ i` are pairwise disjoint simple closed curves on the common boundary of the two
sheets, and each of them bounds a disc in the sheet which meets the other sheet exactly along
it. -/
theorem graphDouble_circles (hne : (frontier S).Nonempty)
    {σ : ℝ} (hσ : σ * σ = 1) {φ : Fin g → closedBall (0 : ℂ) 1 → X}
    (hc : ∀ i, Continuous (φ i)) (hi : ∀ i, Function.Injective (φ i))
    (hmem : ∀ i z, φ i z ∈ S) (hfr : ∀ i z, φ i z ∈ frontier S ↔ ‖(z : ℂ)‖ = 1)
    (hd : Pairwise fun i j =>
      Disjoint (φ i '' {z | ‖(z : ℂ)‖ = 1}) (φ j '' {z | ‖(z : ℂ)‖ = 1}))
    {γ : Fin g → Circle → {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)}}
    (hγ : ∀ i (u : Circle) (z : closedBall (0 : ℂ) 1), (z : ℂ) = u →
      (γ i u : X × ℝ) = (φ i z, 0)) :
    (∀ i, IsEmbedding (γ i)) ∧
    (∀ i, range (γ i) ⊆
      {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | 0 ≤ σ * (q : X × ℝ).2} ∩
      {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | σ * (q : X × ℝ).2 ≤ 0}) ∧
    (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
    ∀ i, ∃ F : closedBall (0 : ℂ) 1 → {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)},
      IsEmbedding F ∧
      range F ⊆ {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} |
        0 ≤ σ * (q : X × ℝ).2} ∧
      (∀ z : closedBall (0 : ℂ) 1,
        F z ∈ {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} |
          σ * (q : X × ℝ).2 ≤ 0} ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ i u := by
  have hz0 : ∀ x : X, x ∈ frontier S ↔ infDist x (frontier S) = 0 := fun x => by
    rw [← mem_closure_iff_infDist_zero hne, isClosed_frontier.closure_eq]
  have hσabs : |σ| = 1 := by
    have h1 : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
    nlinarith [abs_nonneg σ]
  -- the point of the closed disc under a point of the circle
  have hu : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u => by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  have hγ' : ∀ i (u : Circle), (γ i u : X × ℝ) = (φ i ⟨u, hu u⟩, 0) := fun i u =>
    hγ i u ⟨u, hu u⟩ rfl
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · -- each circle is embedded
    have hcont : Continuous (γ i) := by
      refine continuous_induced_rng.2 ?_
      have h1 : (Subtype.val ∘ γ i) = fun u : Circle => (φ i ⟨u, hu u⟩, (0 : ℝ)) :=
        funext fun u => hγ' i u
      rw [h1]
      exact ((hc i).comp (Continuous.subtype_mk continuous_subtype_val _)).prodMk
        continuous_const
    refine (hcont.isClosedEmbedding fun u v huv => ?_).isEmbedding
    have h1 : (γ i u : X × ℝ).1 = (γ i v : X × ℝ).1 := by rw [huv]
    rw [hγ', hγ'] at h1
    have h2 : (u : ℂ) = v := congrArg (fun w : closedBall (0 : ℂ) 1 => (w : ℂ)) (hi i h1)
    exact Circle.ext h2
  · -- it lies on both sheets
    rintro _ ⟨u, rfl⟩
    have h1 : (γ i u : X × ℝ).2 = 0 := by rw [hγ']
    constructor
    · change 0 ≤ σ * (γ i u : X × ℝ).2
      rw [h1, mul_zero]
    · change σ * (γ i u : X × ℝ).2 ≤ 0
      rw [h1, mul_zero]
  · -- different circles are disjoint
    change Disjoint (range (γ i)) (range (γ j))
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, huv⟩
    have h1 : (γ j v : X × ℝ).1 = (γ i u : X × ℝ).1 := by rw [huv]
    rw [hγ', hγ'] at h1
    refine Set.disjoint_left.1 (hd hij) ⟨⟨u, hu u⟩, ?_, rfl⟩ ⟨⟨v, hu v⟩, ?_, h1⟩
    · exact Circle.norm_coe u
    · exact Circle.norm_coe v
  · -- the lifted disc
    have hF : ∀ z : closedBall (0 : ℂ) 1, ((φ i z, σ * infDist (φ i z) (frontier S)) : X × ℝ) ∈
        {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} := fun z =>
      ⟨hmem i z, by
        change |σ * infDist (φ i z) (frontier S)| = infDist (φ i z) (frontier S)
        rw [abs_mul, hσabs, one_mul, abs_of_nonneg infDist_nonneg]⟩
    refine ⟨fun z => ⟨_, hF z⟩, ?_, ?_, fun z => ?_, fun z u hzu => ?_⟩
    · have hcont : Continuous fun z : closedBall (0 : ℂ) 1 =>
          (⟨_, hF z⟩ : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)}) := by
        refine Continuous.subtype_mk ?_ _
        exact (hc i).prodMk (continuous_const.mul ((continuous_infDist_pt _).comp (hc i)))
      refine (hcont.isClosedEmbedding fun z w hzw => ?_).isEmbedding
      exact hi i (congrArg
        (fun q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} => (q : X × ℝ).1) hzw)
    · rintro _ ⟨z, rfl⟩
      change 0 ≤ σ * (σ * infDist (φ i z) (frontier S))
      rw [← mul_assoc, hσ, one_mul]
      exact infDist_nonneg
    · change σ * (σ * infDist (φ i z) (frontier S)) ≤ 0 ↔ ‖(z : ℂ)‖ = 1
      rw [← mul_assoc, hσ, one_mul, ← hfr i z, hz0]
      exact ⟨fun h => le_antisymm h infDist_nonneg, fun h => h.le⟩
    · refine Subtype.ext ?_
      rw [hγ i u z hzu]
      have h1 : φ i z ∈ frontier S := (hfr i z).2 (by rw [hzu, Circle.norm_coe])
      change (φ i z, σ * infDist (φ i z) (frontier S)) = (φ i z, 0)
      rw [(hz0 _).1 h1, mul_zero]

/-- In the double of a closed set `S`, the common boundary of the two sheets without the lifted
boundary circles of the discs `φ i` is the copy at height `0` of the frontier of `S` without
these boundary circles. So it is connected when the boundary circles do not disconnect the
frontier of `S`. -/
theorem isConnected_graphDouble_sdiff_circles (hS : IsClosed S) (hne : (frontier S).Nonempty)
    {σ : ℝ} (hσ : σ ≠ 0) {φ : Fin g → closedBall (0 : ℂ) 1 → X}
    (hconn : IsConnected (frontier S \ ⋃ i, φ i '' {z | ‖(z : ℂ)‖ = 1}))
    {γ : Fin g → Circle → {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)}}
    (hγ : ∀ i (u : Circle) (z : closedBall (0 : ℂ) 1), (z : ℂ) = u →
      (γ i u : X × ℝ) = (φ i z, 0)) :
    IsConnected
      (({q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | 0 ≤ σ * (q : X × ℝ).2} ∩
        {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | σ * (q : X × ℝ).2 ≤ 0}) \
        ⋃ i, range (γ i)) := by
  have hz0 : ∀ x : X, x ∈ frontier S ↔ infDist x (frontier S) = 0 := fun x => by
    rw [← mem_closure_iff_infDist_zero hne, isClosed_frontier.closure_eq]
  have hu : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u => by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  have hset : Subtype.val '' (({q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} |
        0 ≤ σ * (q : X × ℝ).2} ∩
      {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} |
        σ * (q : X × ℝ).2 ≤ 0}) \ ⋃ i, range (γ i)) =
      (fun x : X => (x, (0 : ℝ))) '' (frontier S \ ⋃ i, φ i '' {z | ‖(z : ℂ)‖ = 1}) := by
    ext p
    constructor
    · rintro ⟨q, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      have h4 : (q : X × ℝ).2 = 0 := by
        have h5 : σ * (q : X × ℝ).2 = 0 := le_antisymm h2 h1
        exact (mul_eq_zero.1 h5).resolve_left hσ
      have h5 : (q : X × ℝ).1 ∈ frontier S := by
        rw [hz0, ← q.2.2, h4, abs_zero]
      refine ⟨(q : X × ℝ).1, ⟨h5, fun h6 => h3 ?_⟩, Prod.ext rfl h4.symm⟩
      obtain ⟨i, hi'⟩ := mem_iUnion.1 h6
      obtain ⟨z, hz, hzq⟩ := hi'
      obtain ⟨u, hzu⟩ : ∃ u : Circle, (z : ℂ) = u :=
        ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
      refine mem_iUnion.2 ⟨i, u, Subtype.ext ?_⟩
      rw [hγ i u z hzu]
      exact Prod.ext hzq h4.symm
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      have hq : ((x, 0) : X × ℝ) ∈ {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} :=
        ⟨hS.frontier_subset hx, by
          change |(0 : ℝ)| = infDist x (frontier S)
          rw [abs_zero, (hz0 x).1 hx]⟩
      refine ⟨⟨_, hq⟩, ⟨⟨?_, ?_⟩, fun h => hx' ?_⟩, rfl⟩
      · change 0 ≤ σ * (0 : ℝ)
        rw [mul_zero]
      · change σ * (0 : ℝ) ≤ 0
        rw [mul_zero]
      · obtain ⟨i, u, hu'⟩ := mem_iUnion.1 h
        have h1 : (γ i u : X × ℝ).1 = x := by rw [hu']
        rw [hγ i u ⟨u, hu u⟩ rfl] at h1
        exact mem_iUnion.2 ⟨i, ⟨u, hu u⟩, Circle.norm_coe u, h1⟩
  have hcon : IsConnected ((fun x : X => (x, (0 : ℝ))) ''
      (frontier S \ ⋃ i, φ i '' {z | ‖(z : ℂ)‖ = 1})) :=
    hconn.image _ (by fun_prop : Continuous fun x : X => (x, (0 : ℝ))).continuousOn
  rw [← hset] at hcon
  exact ⟨hcon.nonempty.of_image, IsInducing.subtypeVal.isPreconnected_image.1 hcon.isPreconnected⟩

/-- Attaching circles on a sheet of the double of a closed set `S`: if the discs `φ i` in `S`
meet the frontier of `S` exactly along their boundary circles, and these circles are pairwise
disjoint and do not disconnect the frontier of `S`, then their lifts `γ i` are attaching circles
of the upper sheet, for `σ = 1`, and of the lower sheet, for `σ = -1`. -/
theorem isAttachingCircles_graphDouble (hS : IsClosed S) (hne : (frontier S).Nonempty)
    {σ : ℝ} (hσ : σ * σ = 1) {φ : Fin g → closedBall (0 : ℂ) 1 → X}
    (hc : ∀ i, Continuous (φ i)) (hi : ∀ i, Function.Injective (φ i))
    (hmem : ∀ i z, φ i z ∈ S) (hfr : ∀ i z, φ i z ∈ frontier S ↔ ‖(z : ℂ)‖ = 1)
    (hd : Pairwise fun i j =>
      Disjoint (φ i '' {z | ‖(z : ℂ)‖ = 1}) (φ j '' {z | ‖(z : ℂ)‖ = 1}))
    (hconn : IsConnected (frontier S \ ⋃ i, φ i '' {z | ‖(z : ℂ)‖ = 1}))
    {γ : Fin g → Circle → {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)}}
    (hγ : ∀ i (u : Circle) (z : closedBall (0 : ℂ) 1), (z : ℂ) = u →
      (γ i u : X × ℝ) = (φ i z, 0)) :
    IsAttachingCircles
      {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | 0 ≤ σ * (q : X × ℝ).2}
      {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | σ * (q : X × ℝ).2 ≤ 0}
      γ := by
  obtain ⟨h1, h2, h3, h4⟩ := graphDouble_circles hne hσ hc hi hmem hfr hd hγ
  exact ⟨h1, h2, h3, h4, isConnected_graphDouble_sdiff_circles hS hne
    (fun h => by simp [h] at hσ) hconn hγ⟩

/-- Discs in a set `S` which meet the frontier of `S` exactly along their boundary circles have
lifts of their boundary circles to the double of `S`: curves `γ i` at height `0` over them. -/
theorem exists_lift_graphDouble {φ : Fin g → closedBall (0 : ℂ) 1 → X}
    (hmem : ∀ i z, φ i z ∈ S) (hfr : ∀ i z, φ i z ∈ frontier S ↔ ‖(z : ℂ)‖ = 1) :
    ∃ γ : Fin g → Circle → {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)},
      ∀ i (u : Circle) (z : closedBall (0 : ℂ) 1), (z : ℂ) = u →
        (γ i u : X × ℝ) = (φ i z, 0) := by
  have hu : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u => by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  have hq : ∀ i (u : Circle), ((φ i ⟨u, hu u⟩, 0) : X × ℝ) ∈
      {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} := fun i u => by
    refine ⟨hmem i _, ?_⟩
    have h1 : φ i ⟨u, hu u⟩ ∈ frontier S := (hfr i _).2 (Circle.norm_coe u)
    change |(0 : ℝ)| = infDist (φ i ⟨u, hu u⟩) (frontier S)
    rw [abs_zero, infDist_zero_of_mem h1]
  refine ⟨fun i u => ⟨_, hq i u⟩, fun i u z hzu => ?_⟩
  have h1 : z = ⟨u, hu u⟩ := Subtype.ext hzu
  rw [h1]

/-- Discs in a closed set `S` which meet the frontier of `S` exactly along their boundary circles,
with pairwise disjoint boundary circles that do not disconnect the frontier, give attaching
circles of both sheets of the double of `S`: the same circles for the upper and the lower sheet,
each of them at height `0` over the boundary circle of its disc. -/
theorem exists_isAttachingCircles_graphDouble (hS : IsClosed S) (hne : (frontier S).Nonempty)
    {φ : Fin g → closedBall (0 : ℂ) 1 → X}
    (hc : ∀ i, Continuous (φ i)) (hi : ∀ i, Function.Injective (φ i))
    (hmem : ∀ i z, φ i z ∈ S) (hfr : ∀ i z, φ i z ∈ frontier S ↔ ‖(z : ℂ)‖ = 1)
    (hd : Pairwise fun i j =>
      Disjoint (φ i '' {z | ‖(z : ℂ)‖ = 1}) (φ j '' {z | ‖(z : ℂ)‖ = 1}))
    (hconn : IsConnected (frontier S \ ⋃ i, φ i '' {z | ‖(z : ℂ)‖ = 1})) :
    ∃ γ : Fin g → Circle → {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)},
      (∀ i (u : Circle) (z : closedBall (0 : ℂ) 1), (z : ℂ) = u →
        (γ i u : X × ℝ) = (φ i z, 0)) ∧
      IsAttachingCircles
        {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | 0 ≤ (q : X × ℝ).2}
        {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | (q : X × ℝ).2 ≤ 0} γ ∧
      IsAttachingCircles
        {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | (q : X × ℝ).2 ≤ 0}
        {q : {q : X × ℝ | q.1 ∈ S ∧ |q.2| = infDist q.1 (frontier S)} | 0 ≤ (q : X × ℝ).2} γ := by
  obtain ⟨γ, hγ⟩ := exists_lift_graphDouble hmem hfr
  have h1 := isAttachingCircles_graphDouble hS hne (σ := 1) (by norm_num) hc hi hmem hfr hd hconn
    hγ
  have h2 := isAttachingCircles_graphDouble hS hne (σ := -1) (by norm_num) hc hi hmem hfr hd hconn
    hγ
  simp only [one_mul] at h1
  simp only [neg_one_mul, neg_nonneg, neg_nonpos] at h2
  exact ⟨γ, hγ, h1, h2⟩

end GraphDouble

section Chord

/-!
## The rectangle over a chord of the disc with holes
-/

/-- A homeomorphism of the plane that carries the closed unit disc onto the square of the points
with real and imaginary part in `[-1, 1]`, and the unit circle onto the boundary of the square. -/
theorem exists_homeomorph_closedBall_square :
    ∃ ψ : ℂ ≃ₜ ℂ, ∀ z : ℂ, (‖z‖ ≤ 1 ↔ |(ψ z).re| ≤ 1 ∧ |(ψ z).im| ≤ 1) ∧
      (‖z‖ = 1 ↔ (|(ψ z).re| ≤ 1 ∧ |(ψ z).im| ≤ 1) ∧ (|(ψ z).re| = 1 ∨ |(ψ z).im| = 1)) := by
  have hc : Convex ℝ (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) := by
    have h1 : Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1 =
        ({z : ℂ | -1 ≤ z.re} ∩ {z : ℂ | z.re ≤ 1}) ∩
          ({z : ℂ | -1 ≤ z.im} ∩ {z : ℂ | z.im ≤ 1}) := by
      ext z
      simp only [Complex.mem_reProdIm, mem_Icc, mem_inter_iff, mem_ofPred_eq]
    rw [h1]
    exact ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter
      ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
  have hi : (interior (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Complex.interior_reProdIm, interior_Icc]
    simp [Complex.mem_reProdIm]
  have hb : Bornology.IsBounded (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.reProdIm isCompact_Icc).isBounded
  obtain ⟨h, -, h2, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hb
  rw [Complex.closure_reProdIm, closure_Icc] at h2
  rw [Complex.frontier_reProdIm, closure_Icc, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at h3
  have hm : ∀ z : ℂ, h (h.symm z) = z := h.apply_symm_apply
  have key2 : ∀ z : ℂ, ‖z‖ ≤ 1 ↔ h.symm z ∈ Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1 := fun z => by
    rw [← mem_closedBall_zero_iff, ← h2]
    exact ⟨fun ⟨w, hw, hwz⟩ => by rw [← hwz, h.symm_apply_apply]; exact hw,
      fun hz => ⟨_, hz, hm z⟩⟩
  have key3 : ∀ z : ℂ, ‖z‖ = 1 ↔ h.symm z ∈ Icc (-1 : ℝ) 1 ×ℂ ({-1, 1} : Set ℝ) ∪
      ({-1, 1} : Set ℝ) ×ℂ Icc (-1 : ℝ) 1 := fun z => by
    rw [← mem_sphere_zero_iff_norm, ← h3]
    exact ⟨fun ⟨w, hw, hwz⟩ => by rw [← hwz, h.symm_apply_apply]; exact hw,
      fun hz => ⟨_, hz, hm z⟩⟩
  have habs : ∀ x : ℝ, x ∈ ({-1, 1} : Set ℝ) ↔ |x| = 1 := fun x => by
    rw [mem_insert_iff, mem_singleton_iff, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    exact or_comm
  refine ⟨h.symm, fun z => ⟨?_, ?_⟩⟩
  · rw [key2, Complex.mem_reProdIm, mem_Icc, mem_Icc, abs_le, abs_le]
  · rw [key3, mem_union, Complex.mem_reProdIm, Complex.mem_reProdIm, habs, habs, mem_Icc, mem_Icc,
      ← abs_le, ← abs_le]
    constructor
    · rintro (⟨h4, h5⟩ | ⟨h4, h5⟩)
      · exact ⟨⟨h4, h5.le⟩, Or.inr h5⟩
      · exact ⟨⟨h4.le, h5⟩, Or.inl h4⟩
    · rintro ⟨⟨h4, h5⟩, h6 | h6⟩
      · exact Or.inr ⟨h6, h5⟩
      · exact Or.inl ⟨h4, h6⟩

/-- The rectangle over a chord of the disc with holes is a disc in the standard handlebody which
meets the boundary surface exactly along its boundary circle. Here the chord runs from `p` to
`q`, stays in the disc with holes and meets its frontier only in its end points. -/
theorem exists_chordDisc {g : ℕ} {p q : ℂ} (hpq : p ≠ q)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, p + t * (q - p) ∈ discWithHoles g)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, p + t * (q - p) ∈ frontier (discWithHoles g) ↔ t = 0 ∨ t = 1) :
    ∃ φ : closedBall (0 : ℂ) 1 → ℂ × ℝ, Continuous φ ∧ Function.Injective φ ∧
      (∀ z, φ z ∈ handlebody g) ∧ (∀ z, φ z ∈ frontier (handlebody g) ↔ ‖(z : ℂ)‖ = 1) ∧
      range φ =
        {x : ℂ × ℝ | (∃ t ∈ Icc (0 : ℝ) 1, x.1 = p + t * (q - p)) ∧ x.2 ∈ Icc (0 : ℝ) 1} := by
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_closedBall_square
  have hz : ∀ z : closedBall (0 : ℂ) 1, |(ψ z).re| ≤ 1 ∧ |(ψ z).im| ≤ 1 := fun z =>
    (hψ z).1.1 (mem_closedBall_zero_iff.1 z.2)
  have ht : ∀ z : closedBall (0 : ℂ) 1, (1 + (ψ z).re) / 2 ∈ Icc (0 : ℝ) 1 := fun z => by
    have := abs_le.1 (hz z).1
    exact ⟨by linarith, by linarith⟩
  have hs : ∀ z : closedBall (0 : ℂ) 1, (1 + (ψ z).im) / 2 ∈ Icc (0 : ℝ) 1 := fun z => by
    have := abs_le.1 (hz z).2
    exact ⟨by linarith, by linarith⟩
  have hqp : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm hpq)
  refine ⟨fun z => (p + ((1 + (ψ z).re) / 2 : ℝ) * (q - p), (1 + (ψ z).im) / 2), ?_, ?_,
    fun z => ⟨h1 _ (ht z), hs z⟩, fun z => ?_, ?_⟩
  · have h3 : Continuous fun z : closedBall (0 : ℂ) 1 => ψ z :=
      ψ.continuous.comp continuous_subtype_val
    fun_prop
  · intro z w hzw
    have h3 : p + ((1 + (ψ z).re) / 2 : ℝ) * (q - p) = p + ((1 + (ψ w).re) / 2 : ℝ) * (q - p) :=
      congrArg Prod.fst hzw
    have h4 : (1 + (ψ z).im) / 2 = (1 + (ψ w).im) / 2 := congrArg Prod.snd hzw
    have h5 : (((1 + (ψ z).re) / 2 : ℝ) : ℂ) = ((1 + (ψ w).re) / 2 : ℝ) :=
      mul_right_cancel₀ hqp (add_left_cancel h3)
    have h6 : (1 + (ψ z).re) / 2 = (1 + (ψ w).re) / 2 := Complex.ofReal_injective h5
    refine Subtype.ext (ψ.injective (Complex.ext ?_ ?_))
    · linarith
    · linarith
  · rw [frontier_handlebody]
    have ha := (hz z).1
    have hb := (hz z).2
    have hre : |(ψ z).re| = 1 ↔ (1 + (ψ z).re) / 2 = 0 ∨ (1 + (ψ z).re) / 2 = 1 := by
      rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
      constructor
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
    have him : |(ψ z).im| = 1 ↔ (1 + (ψ z).im) / 2 = 0 ∨ (1 + (ψ z).im) / 2 = 1 := by
      rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
      constructor
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
    constructor
    · rintro (⟨-, h3⟩ | ⟨h3, -⟩)
      · exact (hψ z).2.2 ⟨⟨ha, hb⟩, Or.inr (him.2 h3)⟩
      · exact (hψ z).2.2 ⟨⟨ha, hb⟩, Or.inl (hre.2 ((h2 _ (ht z)).1 h3))⟩
    · intro h3
      rcases ((hψ z).2.1 h3).2 with h4 | h4
      · exact Or.inr ⟨(h2 _ (ht z)).2 (hre.1 h4), hs z⟩
      · exact Or.inl ⟨h1 _ (ht z), him.1 h4⟩
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨_, ht z, rfl⟩, hs z⟩
    · rintro ⟨⟨t, ht', hx1⟩, hx2⟩
      have hw : ‖ψ.symm (⟨2 * t - 1, 2 * x.2 - 1⟩ : ℂ)‖ ≤ 1 := by
        rw [(hψ _).1, ψ.apply_symm_apply, abs_le, abs_le]
        exact ⟨⟨by linarith [ht'.1], by linarith [ht'.2]⟩,
          ⟨by linarith [hx2.1], by linarith [hx2.2]⟩⟩
      refine ⟨⟨_, mem_closedBall_zero_iff.2 hw⟩, Prod.ext ?_ ?_⟩
      · change p + ((1 + (ψ (ψ.symm (⟨2 * t - 1, 2 * x.2 - 1⟩ : ℂ))).re) / 2 : ℝ) * (q - p) = x.1
        rw [ψ.apply_symm_apply, hx1]
        congr 2
        push_cast
        ring
      · change (1 + (ψ (ψ.symm (⟨2 * t - 1, 2 * x.2 - 1⟩ : ℂ))).im) / 2 = x.2
        rw [ψ.apply_symm_apply]
        ring

end Chord

section RealArcs

/-!
## The segments of the positive real axis
-/

/-- A real number lies in the disc with `g` holes when its absolute value is at most `g + 1` and
its distance to each of `0, …, g - 1` is at least `1 / 4`. -/
theorem ofReal_mem_discWithHoles_iff {g : ℕ} {x : ℝ} :
    (x : ℂ) ∈ discWithHoles g ↔ |x| ≤ g + 1 ∧ ∀ k : ℕ, k < g → 1 / 4 ≤ |x - k| := by
  have h1 : ∀ k : ℕ, ‖(x : ℂ) - k‖ = |x - k| := fun k => by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp only [discWithHoles, mem_ofPred_eq, h1, Complex.norm_real, Real.norm_eq_abs]

/-- A real number lies on the frontier of the disc with `g` holes when it lies in the disc with
holes and is `± (g + 1)` or at distance `1 / 4` from one of `0, …, g - 1`. -/
theorem ofReal_mem_frontier_discWithHoles_iff {g : ℕ} {x : ℝ} :
    (x : ℂ) ∈ frontier (discWithHoles g) ↔
      (x : ℂ) ∈ discWithHoles g ∧ (|x| = g + 1 ∨ ∃ k : ℕ, k < g ∧ |x - k| = 1 / 4) := by
  have h1 : ∀ k : ℕ, ‖(x : ℂ) - k‖ = |x - k| := fun k => by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [frontier_discWithHoles]
  simp only [mem_ofPred_eq, h1, Complex.norm_real, Real.norm_eq_abs]

/-- The right end of the `k`-th segment of the positive real axis in the disc with `g` holes.
The segment starts at `k + 1 / 4`, on the circle about `k`; it ends on the circle about `k + 1`
if there is one, and on the outer circle otherwise. -/
noncomputable def arcEnd (g k : ℕ) : ℝ := if k + 1 < g then k + 3 / 4 else g + 1

/-- The `k`-th segment of the positive real axis in the disc with `g` holes is not degenerate,
lies in the disc with holes, and meets its frontier exactly in its two end points. -/
theorem realArc {g k : ℕ} (hk : k < g) :
    (k : ℝ) + 1 / 4 < arcEnd g k ∧
    (∀ x ∈ Icc ((k : ℝ) + 1 / 4) (arcEnd g k), (x : ℂ) ∈ discWithHoles g) ∧
    ∀ x ∈ Icc ((k : ℝ) + 1 / 4) (arcEnd g k),
      ((x : ℂ) ∈ frontier (discWithHoles g) ↔ x = k + 1 / 4 ∨ x = arcEnd g k) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkg : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  -- the holes to the left of the segment
  have hleft : ∀ j : ℕ, j ≤ k → ∀ x : ℝ, (k : ℝ) + 1 / 4 ≤ x → |x - j| = x - j ∧ 1 / 4 ≤ x - j :=
    fun j hj x hx => by
      have h1 : (j : ℝ) ≤ k := by exact_mod_cast hj
      exact ⟨abs_of_nonneg (by linarith), by linarith⟩
  by_cases h : k + 1 < g
  · have hb : arcEnd g k = k + 3 / 4 := if_pos h
    have hkg' : (k : ℝ) + 2 ≤ g := by exact_mod_cast h
    rw [hb]
    -- the holes to the right of the segment
    have hright : ∀ j : ℕ, k + 1 ≤ j → ∀ x : ℝ, x ≤ (k : ℝ) + 3 / 4 →
        |x - j| = j - x ∧ 1 / 4 ≤ j - x := fun j hj x hx => by
      have h1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hj
      exact ⟨by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith), by linarith⟩
    have hmem : ∀ x ∈ Icc ((k : ℝ) + 1 / 4) (k + 3 / 4), (x : ℂ) ∈ discWithHoles g := by
      intro x hx
      rw [ofReal_mem_discWithHoles_iff]
      refine ⟨by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2], fun j _ => ?_⟩
      rcases Nat.lt_or_ge k j with hj | hj
      · rw [(hright j hj x hx.2).1]
        exact (hright j hj x hx.2).2
      · rw [(hleft j hj x hx.1).1]
        exact (hleft j hj x hx.1).2
    refine ⟨by linarith, hmem, fun x hx => ?_⟩
    rw [ofReal_mem_frontier_discWithHoles_iff]
    constructor
    · rintro ⟨-, h1 | ⟨j, -, h1⟩⟩
      · rw [abs_of_nonneg (by linarith [hx.1])] at h1
        linarith [hx.2]
      · rcases Nat.lt_or_ge k j with hj | hj
        · rw [(hright j hj x hx.2).1] at h1
          have h2 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hj
          exact Or.inr (le_antisymm hx.2 (by linarith))
        · rw [(hleft j hj x hx.1).1] at h1
          have h2 : (j : ℝ) ≤ k := by exact_mod_cast hj
          exact Or.inl (le_antisymm (by linarith) hx.1)
    · rintro (rfl | rfl)
      · exact ⟨hmem _ hx, Or.inr ⟨k, hk, by norm_num⟩⟩
      · refine ⟨hmem _ hx, Or.inr ⟨k + 1, h, ?_⟩⟩
        push_cast
        norm_num
  · have hb : arcEnd g k = g + 1 := if_neg h
    have hg : (g : ℝ) = k + 1 := by
      have : g = k + 1 := by omega
      rw [this]
      push_cast
      ring
    rw [hb]
    have hj : ∀ j : ℕ, j < g → j ≤ k := fun j hj => by omega
    have hmem : ∀ x ∈ Icc ((k : ℝ) + 1 / 4) (g + 1), (x : ℂ) ∈ discWithHoles g := by
      intro x hx
      rw [ofReal_mem_discWithHoles_iff]
      refine ⟨by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.2, fun j hjg => ?_⟩
      rw [(hleft j (hj j hjg) x hx.1).1]
      exact (hleft j (hj j hjg) x hx.1).2
    refine ⟨by linarith, hmem, fun x hx => ?_⟩
    rw [ofReal_mem_frontier_discWithHoles_iff]
    constructor
    · rintro ⟨-, h1 | ⟨j, hjg, h1⟩⟩
      · rw [abs_of_nonneg (by linarith [hx.1])] at h1
        exact Or.inr h1
      · rw [(hleft j (hj j hjg) x hx.1).1] at h1
        have h2 : (j : ℝ) ≤ k := by exact_mod_cast hj j hjg
        exact Or.inl (le_antisymm (by linarith) hx.1)
    · rintro (rfl | rfl)
      · exact ⟨hmem _ hx, Or.inr ⟨k, hk, by norm_num⟩⟩
      · exact ⟨hmem _ hx, Or.inl (abs_of_nonneg (by linarith))⟩

/-- The meridian disc of the standard handlebody of genus `g` over the `k`-th segment of the
positive real axis in the disc with holes: a disc in the handlebody which meets the boundary
surface exactly along its boundary circle, and whose image is the rectangle over the segment. -/
theorem exists_meridianDisc {g k : ℕ} (hk : k < g) :
    ∃ φ : closedBall (0 : ℂ) 1 → ℂ × ℝ, Continuous φ ∧ Function.Injective φ ∧
      (∀ z, φ z ∈ handlebody g) ∧ (∀ z, φ z ∈ frontier (handlebody g) ↔ ‖(z : ℂ)‖ = 1) ∧
      range φ = {x : ℂ × ℝ | x.1.im = 0 ∧ (k : ℝ) + 1 / 4 ≤ x.1.re ∧ x.1.re ≤ arcEnd g k ∧
        x.2 ∈ Icc (0 : ℝ) 1} := by
  obtain ⟨hab, hmem, hfr⟩ := realArc hk
  have hpt : ∀ t : ℝ, (((k : ℝ) + 1 / 4 : ℝ) : ℂ) + t * ((arcEnd g k : ℂ) - ((k : ℝ) + 1 / 4 : ℝ)) =
      (((k : ℝ) + 1 / 4 + t * (arcEnd g k - ((k : ℝ) + 1 / 4)) : ℝ) : ℂ) := fun t => by
    push_cast
    ring
  have hIcc : ∀ t ∈ Icc (0 : ℝ) 1, (k : ℝ) + 1 / 4 + t * (arcEnd g k - ((k : ℝ) + 1 / 4)) ∈
      Icc ((k : ℝ) + 1 / 4) (arcEnd g k) := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hne : (((k : ℝ) + 1 / 4 : ℝ) : ℂ) ≠ (arcEnd g k : ℂ) := fun h =>
    hab.ne (Complex.ofReal_injective h)
  obtain ⟨φ, hc, hi, hH, hF, hr⟩ := exists_chordDisc (g := g) hne
    (fun t ht => by rw [hpt]; exact hmem _ (hIcc t ht))
    (fun t ht => by
      rw [hpt, hfr _ (hIcc t ht)]
      constructor
      · rintro (h | h)
        · exact Or.inl (by nlinarith)
        · exact Or.inr (by nlinarith)
      · rintro (rfl | rfl)
        · exact Or.inl (by ring)
        · exact Or.inr (by ring))
  refine ⟨φ, hc, hi, hH, hF, ?_⟩
  rw [hr]
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨⟨t, ht, hx⟩, hx2⟩
    rw [hpt] at hx
    have h3 := hIcc t ht
    rw [hx]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact h3.1,
      by rw [Complex.ofReal_re]; exact h3.2, hx2⟩
  · rintro ⟨hx0, hx1, hx1', hx2⟩
    have hpos : 0 < arcEnd g k - ((k : ℝ) + 1 / 4) := by linarith
    refine ⟨⟨(x.1.re - ((k : ℝ) + 1 / 4)) / (arcEnd g k - ((k : ℝ) + 1 / 4)),
      ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩, ?_⟩, hx2⟩
    rw [hpt, div_mul_cancel₀ _ hpos.ne']
    apply Complex.ext
    · rw [Complex.ofReal_re]
      ring
    · rw [Complex.ofReal_im, hx0]

end RealArcs

section Slit

/-!
## The disc with holes without the positive real axis
-/

/-- The disc with `g ≥ 1` holes stays path-connected when the positive real axis is removed.
Five convex pieces of the closed disc overlap in a chain: the parts above the line
`im z = 1 / 4`, to the left of `re z = -1 / 4` and below `im z = -1 / 4`, and the parts to the
right of `re z = g - 3 / 4` above and below the real axis. Every other point is joined to the
upper or the lower piece by a vertical segment, which does not meet the real axis. -/
theorem isPathConnected_discWithHoles_slit {g : ℕ} (hg : 0 < g) :
    IsPathConnected {z : ℂ | z ∈ discWithHoles g ∧ (z.im = 0 → z.re ≤ 0)} := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have him : ∀ z : ℂ, ‖z‖ ≤ g + 1 → 1 / 4 ≤ |z.im| → z ∈ discWithHoles g := fun z h1 h2 =>
    ⟨h1, fun k _ => by
      have h3 := Complex.abs_im_le_norm (z - k)
      rw [Complex.sub_im, Complex.natCast_im, sub_zero] at h3
      exact h2.trans h3⟩
  have hre : ∀ z : ℂ, ‖z‖ ≤ g + 1 → (∀ k : ℕ, k < g → 1 / 4 ≤ |z.re - k|) →
      z ∈ discWithHoles g := fun z h1 h2 =>
    ⟨h1, fun k hk => by
      have h3 := Complex.abs_re_le_norm (z - k)
      rw [Complex.sub_re, Complex.natCast_re] at h3
      exact (h2 k hk).trans h3⟩
  let C₁ : Set ℂ := closedBall 0 (g + 1) ∩ {z | 1 / 4 ≤ z.im}
  let C₂ : Set ℂ := closedBall 0 (g + 1) ∩ {z | z.re ≤ -(1 / 4)}
  let C₃ : Set ℂ := closedBall 0 (g + 1) ∩ {z | z.im ≤ -(1 / 4)}
  let C₄ : Set ℂ := closedBall 0 (g + 1) ∩ ({z | (g : ℝ) - 3 / 4 ≤ z.re} ∩ {z | 0 < z.im})
  let C₅ : Set ℂ := closedBall 0 (g + 1) ∩ ({z | (g : ℝ) - 3 / 4 ≤ z.re} ∩ {z | z.im < 0})
  have hright : ∀ z : ℂ, ‖z‖ ≤ g + 1 → (g : ℝ) - 3 / 4 ≤ z.re → z ∈ discWithHoles g :=
    fun z h1 h2 => hre z h1 fun k hk => by
      have h3 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
      exact le_trans (by linarith) (le_abs_self _)
  have hC₁ : C₁ ⊆ {z : ℂ | z ∈ discWithHoles g ∧ (z.im = 0 → z.re ≤ 0)} := fun z hz =>
    ⟨him z (mem_closedBall_zero_iff.1 hz.1) (le_trans hz.2 (le_abs_self _)), fun h0 => by
      have h1 : 1 / 4 ≤ z.im := hz.2
      linarith⟩
  have hC₂ : C₂ ⊆ {z : ℂ | z ∈ discWithHoles g ∧ (z.im = 0 → z.re ≤ 0)} := fun z hz => by
    have h1 : z.re ≤ -(1 / 4) := hz.2
    refine ⟨hre z (mem_closedBall_zero_iff.1 hz.1) fun k _ => ?_, fun _ => by linarith⟩
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have hC₃ : C₃ ⊆ {z : ℂ | z ∈ discWithHoles g ∧ (z.im = 0 → z.re ≤ 0)} := fun z hz => by
    have h1 : z.im ≤ -(1 / 4) := hz.2
    exact ⟨him z (mem_closedBall_zero_iff.1 hz.1) (le_trans (by linarith) (neg_le_abs _)),
      fun h0 => by linarith⟩
  have hC₄ : C₄ ⊆ {z : ℂ | z ∈ discWithHoles g ∧ (z.im = 0 → z.re ≤ 0)} := fun z hz => by
    have h1 : 0 < z.im := hz.2.2
    exact ⟨hright z (mem_closedBall_zero_iff.1 hz.1) hz.2.1, fun h0 => by linarith⟩
  have hC₅ : C₅ ⊆ {z : ℂ | z ∈ discWithHoles g ∧ (z.im = 0 → z.re ≤ 0)} := fun z hz => by
    have h1 : z.im < 0 := hz.2.2
    exact ⟨hright z (mem_closedBall_zero_iff.1 hz.1) hz.2.1, fun h0 => by linarith⟩
  have hnorm : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ ((g : ℝ) + 1) ^ 2 →
      (⟨x, y⟩ : ℂ) ∈ closedBall (0 : ℂ) (g + 1) := fun x y h => by
    rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff]
    exact ⟨by linarith, h⟩
  have e₁ : (-(1 / 4) : ℝ) ^ 2 + (1 / 4) ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by nlinarith
  have e₂ : (-(1 / 4) : ℝ) ^ 2 + (-(1 / 4)) ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by nlinarith
  have e₃ : ((g : ℝ) - 3 / 4) ^ 2 + (1 / 4) ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by nlinarith
  have e₄ : ((g : ℝ) - 3 / 4) ^ 2 + (-(1 / 4)) ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by nlinarith
  have p₁₂ : (⟨-(1 / 4), 1 / 4⟩ : ℂ) ∈ C₁ ∩ C₂ :=
    ⟨⟨hnorm _ _ e₁, le_refl (1 / 4 : ℝ)⟩, ⟨hnorm _ _ e₁, le_refl (-(1 / 4) : ℝ)⟩⟩
  have p₂₃ : (⟨-(1 / 4), -(1 / 4)⟩ : ℂ) ∈ C₂ ∩ C₃ :=
    ⟨⟨hnorm _ _ e₂, le_refl (-(1 / 4) : ℝ)⟩, ⟨hnorm _ _ e₂, le_refl (-(1 / 4) : ℝ)⟩⟩
  have p₁₄ : (⟨(g : ℝ) - 3 / 4, 1 / 4⟩ : ℂ) ∈ C₁ ∩ C₄ :=
    ⟨⟨hnorm _ _ e₃, le_refl (1 / 4 : ℝ)⟩, ⟨hnorm _ _ e₃, le_refl ((g : ℝ) - 3 / 4),
      show (0 : ℝ) < 1 / 4 by norm_num⟩⟩
  have p₃₅ : (⟨(g : ℝ) - 3 / 4, -(1 / 4)⟩ : ℂ) ∈ C₃ ∩ C₅ :=
    ⟨⟨hnorm _ _ e₄, le_refl (-(1 / 4) : ℝ)⟩, ⟨hnorm _ _ e₄, le_refl ((g : ℝ) - 3 / 4),
      show (-(1 / 4) : ℝ) < 0 by norm_num⟩⟩
  have hU : IsPathConnected (C₁ ∪ C₂ ∪ C₃ ∪ C₄ ∪ C₅) := by
    have c₁ : IsPathConnected C₁ :=
      ((convex_closedBall 0 _).inter (convex_halfSpace_im_ge _)).isPathConnected ⟨_, p₁₂.1⟩
    have c₂ : IsPathConnected C₂ :=
      ((convex_closedBall 0 _).inter (convex_halfSpace_re_le _)).isPathConnected ⟨_, p₁₂.2⟩
    have c₃ : IsPathConnected C₃ :=
      ((convex_closedBall 0 _).inter (convex_halfSpace_im_le _)).isPathConnected ⟨_, p₂₃.2⟩
    have c₄ : IsPathConnected C₄ :=
      ((convex_closedBall 0 _).inter ((convex_halfSpace_re_ge _).inter
        (convex_halfSpace_im_gt _))).isPathConnected ⟨_, p₁₄.2⟩
    have c₅ : IsPathConnected C₅ :=
      ((convex_closedBall 0 _).inter ((convex_halfSpace_re_ge _).inter
        (convex_halfSpace_im_lt _))).isPathConnected ⟨_, p₃₅.2⟩
    have c₁₂ : IsPathConnected (C₁ ∪ C₂) := c₁.union c₂ ⟨_, p₁₂.1, p₁₂.2⟩
    have c₁₂₃ : IsPathConnected (C₁ ∪ C₂ ∪ C₃) := c₁₂.union c₃ ⟨_, Or.inr p₂₃.1, p₂₃.2⟩
    have c₁₂₃₄ : IsPathConnected (C₁ ∪ C₂ ∪ C₃ ∪ C₄) :=
      c₁₂₃.union c₄ ⟨_, Or.inl (Or.inl p₁₄.1), p₁₄.2⟩
    exact c₁₂₃₄.union c₅ ⟨_, Or.inl (Or.inr p₃₅.1), p₃₅.2⟩
  have hUsub : C₁ ∪ C₂ ∪ C₃ ∪ C₄ ∪ C₅ ⊆ {z : ℂ | z ∈ discWithHoles g ∧ (z.im = 0 → z.re ≤ 0)} :=
    union_subset (union_subset (union_subset (union_subset hC₁ hC₂) hC₃) hC₄) hC₅
  -- every point is joined, off the positive real axis, to a point of the five pieces
  have hjoin : ∀ z ∈ {z : ℂ | z ∈ discWithHoles g ∧ (z.im = 0 → z.re ≤ 0)},
      ∃ w ∈ C₁ ∪ C₂ ∪ C₃ ∪ C₄ ∪ C₅,
        JoinedIn {z : ℂ | z ∈ discWithHoles g ∧ (z.im = 0 → z.re ≤ 0)} z w := by
    intro z hz
    have hzb : z ∈ closedBall (0 : ℂ) (g + 1) := mem_closedBall_zero_iff.2 hz.1.1
    by_cases h1 : 1 / 4 ≤ z.im
    · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl ⟨hzb, h1⟩))), JoinedIn.refl hz⟩
    by_cases h2 : z.re ≤ -(1 / 4)
    · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inr ⟨hzb, h2⟩))), JoinedIn.refl hz⟩
    by_cases h3 : z.im ≤ -(1 / 4)
    · exact ⟨z, Or.inl (Or.inl (Or.inr ⟨hzb, h3⟩)), JoinedIn.refl hz⟩
    rw [not_le] at h1 h2 h3
    -- the point is not real: a real point here would lie in the hole about the origin
    have hne : z.im ≠ 0 := by
      intro h0
      have h4 : z.re ≤ 0 := hz.2 h0
      have h5 := hz.1.2 0 hg
      rw [Nat.cast_zero, sub_zero] at h5
      have h6 := Complex.norm_le_abs_re_add_abs_im z
      rw [h0, abs_zero, add_zero, abs_of_nonpos h4] at h6
      linarith
    by_cases h4 : (g : ℝ) - 3 / 4 ≤ z.re
    · rcases lt_or_gt_of_ne hne with h5 | h5
      · exact ⟨z, Or.inr ⟨hzb, h4, h5⟩, JoinedIn.refl hz⟩
      · exact ⟨z, Or.inl (Or.inr ⟨hzb, h4, h5⟩), JoinedIn.refl hz⟩
    rw [not_le] at h4
    -- the vertical segment from `z` to the line `im = ± 1 / 4`
    have key : ∀ s : ℝ, |z.im| ≤ |s| → |s| ≤ 1 / 4 →
        (⟨z.re, s⟩ : ℂ) ∈ {z : ℂ | z ∈ discWithHoles g ∧ (z.im = 0 → z.re ≤ 0)} := by
      intro s hs1 hs2
      refine ⟨⟨?_, fun k hk => ?_⟩, fun h0 => ?_⟩
      · have h5 : s ^ 2 ≤ (1 / 4) ^ 2 := by
          rw [← sq_abs s]
          exact pow_le_pow_left₀ (abs_nonneg _) hs2 2
        exact mem_closedBall_zero_iff.1 (hnorm _ _ (by nlinarith))
      · refine (hz.1.2 k hk).trans ?_
        rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
        refine Real.sqrt_le_sqrt ?_
        simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
          sub_zero]
        have h5 : z.im ^ 2 ≤ s ^ 2 := sq_le_sq.2 hs1
        linarith
      · have h5 : s = 0 := h0
        rw [h5, abs_zero] at hs1
        exact absurd (abs_eq_zero.1 (le_antisymm hs1 (abs_nonneg _))) hne
    have hseg : ∀ c : ℝ, |c| = 1 / 4 → 0 ≤ z.im * c →
        segment ℝ z (⟨z.re, c⟩ : ℂ) ⊆ {z : ℂ | z ∈ discWithHoles g ∧ (z.im = 0 → z.re ≤ 0)} := by
      rintro c hc hzc u ⟨a, b, ha, hb, hab, rfl⟩
      have hu : a • z + b • (⟨z.re, c⟩ : ℂ) = ⟨z.re, a * z.im + b * c⟩ := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          rw [← add_mul, hab, one_mul]
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
      rw [hu]
      have hz4 : |z.im| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
      refine key _ ?_ ?_
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 hc with rfl | rfl
        · have hy : 0 ≤ z.im := by linarith
          have hb' : 0 ≤ b * (1 / 4 - z.im) := mul_nonneg hb (by linarith)
          rw [abs_of_nonneg hy, abs_of_nonneg (by positivity)]
          nlinarith
        · have hy : z.im ≤ 0 := by linarith
          have hb' : 0 ≤ b * (1 / 4 + z.im) := mul_nonneg hb (by linarith)
          have ha' : a * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hy
          rw [abs_of_nonpos hy, abs_of_nonpos (by linarith)]
          nlinarith
      · calc |a * z.im + b * c| ≤ |a * z.im| + |b * c| := abs_add_le _ _
          _ = a * |z.im| + b * |c| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * (1 / 4) + b * (1 / 4) := by
            rw [hc]
            gcongr
          _ = 1 / 4 := by rw [← add_mul, hab, one_mul]
    rcases le_total 0 z.im with hy | hy
    · have hk := key (1 / 4) (by rw [abs_of_nonneg hy]; norm_num; linarith) (by norm_num)
      exact ⟨⟨z.re, 1 / 4⟩, Or.inl (Or.inl (Or.inl (Or.inl
          ⟨mem_closedBall_zero_iff.2 hk.1.1, le_refl (1 / 4 : ℝ)⟩))),
        JoinedIn.of_segment_subset (hseg (1 / 4) (by norm_num) (by positivity))⟩
    · have hk := key (-(1 / 4)) (by rw [abs_of_nonpos hy]; norm_num; linarith) (by norm_num)
      exact ⟨⟨z.re, -(1 / 4)⟩, Or.inl (Or.inl (Or.inr
          ⟨mem_closedBall_zero_iff.2 hk.1.1, le_refl (-(1 / 4) : ℝ)⟩)),
        JoinedIn.of_segment_subset (hseg (-(1 / 4)) (by norm_num) (by nlinarith))⟩
  obtain ⟨p, hp⟩ := hU.nonempty
  refine ⟨p, hUsub hp, fun {z} hz => ?_⟩
  obtain ⟨w, hw, hzw⟩ := hjoin z hz
  exact ((hU.joinedIn p hp w hw).mono hUsub).trans hzw.symm

end Slit

section Meridians

/-!
## The meridian circles
-/

/-- The segments of the positive real axis in the disc with holes are ordered: the `i`-th one
ends before the `j`-th one starts, for `i < j`. -/
theorem arcEnd_lt {g i j : ℕ} (hij : i < j) (hj : j < g) : arcEnd g i < (j : ℝ) + 1 / 4 := by
  have h1 : arcEnd g i = i + 3 / 4 := if_pos (by omega)
  have h2 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  rw [h1]
  linarith

/-- For a point of the disc with `g` holes, lying to the left of the right end of the `i`-th
segment means lying to the left of `i + 3 / 4`, unless the segment is the last one. -/
theorem le_arcEnd_iff {g i : ℕ} {z : ℂ} (hz : z ∈ discWithHoles g) :
    z.re ≤ arcEnd g i ↔ z.re ≤ i + 3 / 4 ∨ ¬ i + 1 < g := by
  by_cases h : i + 1 < g
  · rw [arcEnd, if_pos h]
    exact ⟨Or.inl, fun h' => h'.resolve_right (not_not.2 h)⟩
  · rw [arcEnd, if_neg h]
    exact ⟨fun _ => Or.inr h, fun _ =>
      (le_abs_self _).trans ((Complex.abs_re_le_norm z).trans hz.1)⟩

/-- A point of the disc with `g ≥ 1` holes lies on one of the `g` segments of the positive real
axis exactly when it is real and positive. -/
theorem exists_realArc_iff {g : ℕ} (hg : 0 < g) {z : ℂ} (hz : z ∈ discWithHoles g) :
    (∃ k : ℕ, k < g ∧ z.im = 0 ∧ (k : ℝ) + 1 / 4 ≤ z.re ∧ z.re ≤ arcEnd g k) ↔
      z.im = 0 ∧ 0 < z.re := by
  constructor
  · rintro ⟨k, -, h0, h1, -⟩
    exact ⟨h0, by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩
  · rintro ⟨h0, hpos⟩
    have hzx : z = (z.re : ℂ) := Complex.ext rfl (by rw [h0, Complex.ofReal_im])
    rw [hzx, ofReal_mem_discWithHoles_iff] at hz
    obtain ⟨hx1, hx2⟩ := hz
    by_cases hr : (g : ℝ) - 3 / 4 ≤ z.re
    · have hc : ((g - 1 : ℕ) : ℝ) = g - 1 := by
        rw [Nat.cast_sub hg, Nat.cast_one]
      refine ⟨g - 1, by omega, h0, by rw [hc]; linarith, ?_⟩
      rw [arcEnd, if_neg (by omega)]
      exact (le_abs_self _).trans hx1
    · rw [not_le] at hr
      have hk1 : ((⌊z.re⌋₊ : ℕ) : ℝ) ≤ z.re := Nat.floor_le hpos.le
      have hk2 : z.re < (⌊z.re⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one z.re
      have hkg : ⌊z.re⌋₊ < g := by
        have : ((⌊z.re⌋₊ : ℕ) : ℝ) < g := by linarith
        exact_mod_cast this
      have h4 := hx2 _ hkg
      rw [abs_of_nonneg (by linarith)] at h4
      have hkg' : ⌊z.re⌋₊ + 1 < g := by
        by_contra hcon
        have h5 : g = ⌊z.re⌋₊ + 1 := by omega
        have h6 : (g : ℝ) = (⌊z.re⌋₊ : ℕ) + 1 := by
          rw [h5]
          push_cast
          ring
        linarith
      have h5 := hx2 _ hkg'
      rw [abs_sub_comm, abs_of_nonneg (by push_cast; linarith)] at h5
      refine ⟨⌊z.re⌋₊, hkg, h0, by linarith, ?_⟩
      rw [arcEnd, if_pos hkg']
      push_cast at h5
      linarith

/-- A part of the boundary surface of the standard handlebody cut out by a condition `P` on the
first coordinate is connected, if the part of the disc with holes where `P` holds is connected
and contains a point of the frontier of the disc with holes: the top and the bottom are copies of
that part of the disc with holes, and every vertical segment of the walls joins the two. -/
theorem isConnected_frontier_handlebody_inter {g : ℕ} {P : ℂ → Prop}
    (hP : IsPreconnected {z : ℂ | z ∈ discWithHoles g ∧ P z}) {z₁ : ℂ}
    (hz₁ : z₁ ∈ frontier (discWithHoles g)) (hz₁' : P z₁) :
    IsConnected {x : ℂ × ℝ | x ∈ frontier (handlebody g) ∧ P x.1} := by
  have hsub : frontier (discWithHoles g) ⊆ discWithHoles g :=
    (isClosed_discWithHoles g).frontier_subset
  have hT : IsPreconnected ({z : ℂ | z ∈ discWithHoles g ∧ P z} ×ˢ ({1} : Set ℝ)) :=
    hP.prod isPreconnected_singleton
  have hB : IsPreconnected ({z : ℂ | z ∈ discWithHoles g ∧ P z} ×ˢ ({0} : Set ℝ)) :=
    hP.prod isPreconnected_singleton
  have hV : ∀ z : ℂ, IsPreconnected (({z} : Set ℂ) ×ˢ Icc (0 : ℝ) 1) := fun z =>
    isPreconnected_singleton.prod isPreconnected_Icc
  have hTV : ∀ z ∈ {z : ℂ | z ∈ discWithHoles g ∧ P z}, IsPreconnected
      ({z : ℂ | z ∈ discWithHoles g ∧ P z} ×ˢ ({1} : Set ℝ) ∪
        ({z} : Set ℂ) ×ˢ Icc (0 : ℝ) 1) := fun z hz =>
    hT.union (z, 1) ⟨hz, rfl⟩ ⟨rfl, by simp⟩ (hV z)
  have hfr := frontier_handlebody g
  have hTsub : {z : ℂ | z ∈ discWithHoles g ∧ P z} ×ˢ ({1} : Set ℝ) ⊆
      {x : ℂ × ℝ | x ∈ frontier (handlebody g) ∧ P x.1} := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    refine ⟨?_, hz.2⟩
    rw [hfr]
    exact Or.inl ⟨hz.1, Or.inr ht⟩
  have hBsub : {z : ℂ | z ∈ discWithHoles g ∧ P z} ×ˢ ({0} : Set ℝ) ⊆
      {x : ℂ × ℝ | x ∈ frontier (handlebody g) ∧ P x.1} := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    refine ⟨?_, hz.2⟩
    rw [hfr]
    exact Or.inl ⟨hz.1, Or.inl ht⟩
  have hVsub : ∀ z ∈ frontier (discWithHoles g), P z → ({z} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 ⊆
      {x : ℂ × ℝ | x ∈ frontier (handlebody g) ∧ P x.1} := by
    rintro z hz hz' ⟨w, t⟩ ⟨hw, ht⟩
    rw [mem_singleton_iff] at hw
    subst hw
    refine ⟨?_, hz'⟩
    rw [hfr]
    exact Or.inr ⟨hz, ht⟩
  refine ⟨⟨(z₁, 1), hTsub ⟨⟨hsub hz₁, hz₁'⟩, rfl⟩⟩, isPreconnected_of_forall (z₁, 1) ?_⟩
  rintro ⟨z, t⟩ ⟨hy, hy'⟩
  rw [hfr] at hy
  rcases hy with ⟨hz, ht⟩ | ⟨hz, ht⟩
  · rcases ht with ht | ht
    · -- a point of the bottom: through the top, the segment over `z₁`, and the bottom
      refine ⟨{z : ℂ | z ∈ discWithHoles g ∧ P z} ×ˢ ({1} : Set ℝ) ∪
        ({z₁} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 ∪
        {z : ℂ | z ∈ discWithHoles g ∧ P z} ×ˢ ({0} : Set ℝ), ?_, ?_, ?_, ?_⟩
      · exact union_subset (union_subset hTsub (hVsub z₁ hz₁ hz₁')) hBsub
      · exact Or.inl (Or.inl ⟨⟨hsub hz₁, hz₁'⟩, rfl⟩)
      · exact Or.inr ⟨⟨hz, hy'⟩, ht⟩
      · exact (hTV z₁ ⟨hsub hz₁, hz₁'⟩).union (z₁, 0) (Or.inr ⟨rfl, by simp⟩)
          ⟨⟨hsub hz₁, hz₁'⟩, rfl⟩ hB
    · exact ⟨_, hTsub, ⟨⟨hsub hz₁, hz₁'⟩, rfl⟩, ⟨⟨hz, hy'⟩, ht⟩, hT⟩
  · exact ⟨_, union_subset hTsub (hVsub z hz hy'), Or.inl ⟨⟨hsub hz₁, hz₁'⟩, rfl⟩,
      Or.inr ⟨rfl, ht⟩, hTV z ⟨hsub hz, hy'⟩⟩

/-- The leftmost point `-(g + 1)` of the disc with `g` holes lies on its frontier. -/
theorem neg_mem_frontier_discWithHoles (g : ℕ) :
    ((-((g : ℝ) + 1) : ℝ) : ℂ) ∈ frontier (discWithHoles g) := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rw [ofReal_mem_frontier_discWithHoles_iff, ofReal_mem_discWithHoles_iff, abs_neg,
    abs_of_nonneg (by linarith)]
  refine ⟨⟨le_rfl, fun k _ => ?_⟩, Or.inl rfl⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- The boundary surface of the standard handlebody of genus `g ≥ 1` stays connected when its
part over the positive real axis is removed. -/
theorem isConnected_frontier_handlebody_slit {g : ℕ} (hg : 0 < g) :
    IsConnected {x : ℂ × ℝ | x ∈ frontier (handlebody g) ∧ (x.1.im = 0 → x.1.re ≤ 0)} :=
  isConnected_frontier_handlebody_inter (P := fun z => z.im = 0 → z.re ≤ 0)
    (isPathConnected_discWithHoles_slit hg).isConnected.isPreconnected
    (neg_mem_frontier_discWithHoles g) fun _ => by
      rw [Complex.ofReal_re]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]

/-- On the double of the standard handlebody of genus `g` the `g` meridian circles are attaching
circles of the upper and of the lower sheet: the `i`-th circle lies over the segment of the real
axis from `i + 1 / 4` to `i + 3 / 4`, for the last index to `g + 1`, and runs around the rectangle
that stands over this segment. -/
theorem exists_isAttachingCircles_double (g : ℕ) :
    ∃ α : Fin g → Circle → {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
        |q.2| = infDist q.1 (frontier (handlebody g))},
      IsAttachingCircles
        {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
          |q.2| = infDist q.1 (frontier (handlebody g))} | 0 ≤ (q : (ℂ × ℝ) × ℝ).2}
        {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
          |q.2| = infDist q.1 (frontier (handlebody g))} | (q : (ℂ × ℝ) × ℝ).2 ≤ 0} α ∧
      IsAttachingCircles
        {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
          |q.2| = infDist q.1 (frontier (handlebody g))} | (q : (ℂ × ℝ) × ℝ).2 ≤ 0}
        {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
          |q.2| = infDist q.1 (frontier (handlebody g))} | 0 ≤ (q : (ℂ × ℝ) × ℝ).2} α ∧
      ∀ i : Fin g, Subtype.val '' range (α i) =
        {q : (ℂ × ℝ) × ℝ | q.2 = 0 ∧ q.1 ∈ frontier (handlebody g) ∧ q.1.1.im = 0 ∧
          (i : ℝ) + 1 / 4 ≤ q.1.1.re ∧ (q.1.1.re ≤ i + 3 / 4 ∨ ¬ (i : ℕ) + 1 < g)} := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have hc := (isHeegaardSplitting_double 0).isConnected_inter
    refine ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, ?_⟩, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, ?_⟩, fun i => i.elim0⟩
    · simpa using hc
    · rw [inter_comm]
      simpa using hc
  choose φ hc hi hH hF hr using fun i : Fin g => exists_meridianDisc i.2
  have hfsub : frontier (handlebody g) ⊆ handlebody g := (isClosed_handlebody g).frontier_subset
  have hsphere : ∀ i, φ i '' {z | ‖(z : ℂ)‖ = 1} =
      {x : ℂ × ℝ | x ∈ frontier (handlebody g) ∧ x.1.im = 0 ∧ ((i : ℕ) : ℝ) + 1 / 4 ≤ x.1.re ∧
        x.1.re ≤ arcEnd g i} := by
    intro i
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : φ i z ∈ range (φ i) := mem_range_self z
      rw [hr] at h1
      exact ⟨(hF i z).2 hz, h1.1, h1.2.1, h1.2.2.1⟩
    · rintro ⟨hx, h0, h1, h2⟩
      have h3 : x ∈ range (φ i) := by
        rw [hr]
        exact ⟨h0, h1, h2, (hfsub hx).2⟩
      obtain ⟨z, rfl⟩ := h3
      exact ⟨z, (hF i z).1 hx, rfl⟩
  have hd : Pairwise fun i j =>
      Disjoint (φ i '' {z | ‖(z : ℂ)‖ = 1}) (φ j '' {z | ‖(z : ℂ)‖ = 1}) := by
    intro i j hij
    rw [hsphere, hsphere, Set.disjoint_left]
    rintro x ⟨-, -, h1, h2⟩ ⟨-, -, h3, h4⟩
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with h | h
    · linarith [arcEnd_lt h j.2]
    · linarith [arcEnd_lt h i.2]
  have hconn : IsConnected (frontier (handlebody g) \ ⋃ i, φ i '' {z | ‖(z : ℂ)‖ = 1}) := by
    have hset : frontier (handlebody g) \ ⋃ i, φ i '' {z | ‖(z : ℂ)‖ = 1} =
        {x : ℂ × ℝ | x ∈ frontier (handlebody g) ∧ (x.1.im = 0 → x.1.re ≤ 0)} := by
      ext x
      constructor
      · rintro ⟨hx, h⟩
        refine ⟨hx, fun h0 => ?_⟩
        by_contra hpos
        rw [not_le] at hpos
        obtain ⟨k, hk, -, h1, h2⟩ := (exists_realArc_iff hg (hfsub hx).1).2 ⟨h0, hpos⟩
        refine h (mem_iUnion.2 ⟨⟨k, hk⟩, ?_⟩)
        rw [hsphere]
        exact ⟨hx, h0, h1, h2⟩
      · rintro ⟨hx, h⟩
        refine ⟨hx, fun h' => ?_⟩
        obtain ⟨i, hi'⟩ := mem_iUnion.1 h'
        rw [hsphere] at hi'
        have := h hi'.2.1
        linarith [hi'.2.2.1, (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]
    rw [hset]
    exact isConnected_frontier_handlebody_slit hg
  obtain ⟨γ, hγ, h1, h2⟩ := exists_isAttachingCircles_graphDouble (isClosed_handlebody g)
    (frontier_handlebody_nonempty g) hc hi hH hF hd hconn
  refine ⟨γ, h1, h2, fun i => ?_⟩
  have hu : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u => by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  ext q
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    rw [hγ i u ⟨u, hu u⟩ rfl]
    have h3 : φ i ⟨u, hu u⟩ ∈ φ i '' {z | ‖(z : ℂ)‖ = 1} := ⟨_, Circle.norm_coe u, rfl⟩
    rw [hsphere] at h3
    exact ⟨rfl, h3.1, h3.2.1, h3.2.2.1, (le_arcEnd_iff (hfsub h3.1).1).1 h3.2.2.2⟩
  · rintro ⟨h0, hx, h3, h4, h5⟩
    have h6 : q.1 ∈ φ i '' {z | ‖(z : ℂ)‖ = 1} := by
      rw [hsphere]
      exact ⟨hx, h3, h4, (le_arcEnd_iff (hfsub hx).1).2 h5⟩
    obtain ⟨z, hz, hzq⟩ := h6
    obtain ⟨u, hzu⟩ : ∃ u : Circle, (z : ℂ) = u := ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
    refine ⟨γ i u, mem_range_self u, ?_⟩
    rw [hγ i u z hzu, hzq]
    exact Prod.ext rfl h0.symm

end Meridians

end Manifold3
