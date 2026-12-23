/-
Diagrams with one dot ball on a framed sheet, straightened.
-/
import Canon.Lemmas.Lasagna.Decomposition.Balls
import Canon.Lemmas.Lasagna.DotSlide.Twist
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.GlTwo.Coned.Equations
import Canon.Lemmas.Lasagna.SupportedIsotopy
import Canon.Lemmas.Lasagna.SurfaceField
import Canon.Lemmas.Lasagna.UnitBall.StraightenLocal
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Models.LasagnaBall.Evaluate

/-!
# Diagrams dotted on a diagram

A diagram is dotted on a diagram `E₀` when it is obtained from it by taking a small ball out of
its surface, which it meets in the flat disc, with the round unknot as link.  It is straight for a
sheet chart when the ball is the chart on the closed unit ball and its field is joined, rel
boundary, to positive normals of the surface of `E₀`.  Straight diagrams with the same chart have
the same value, slides carry straight diagrams to straight ones of the same value, and every
dotted diagram has the value of a straight one with the same centre.

## Main definitions and results

* `Lasagna.Diagram.IsDottedOn`: dotted diagrams.
* `Lasagna.DotSlide.IsStraightDot`: straight ones.
* `Lasagna.DotSlide.IsStraightDot.value_eq`, `Lasagna.DotSlide.IsStraightDot.exists_slid`,
  `Lasagna.DotSlide.exists_straightened`.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Filter Module Metric

noncomputable section

namespace Lasagna

universe v w

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- The diagram `D` is the diagram `E₀` **dotted**: it has one further ball, with the round unknot
as link, which meets the surface of `E₀` in the image of the flat disc, and its surface is the
rest of that surface, with the same orientation and framing. -/
structure Diagram.IsDottedOn (E₀ : Diagram L T)
    (D : Diagram (fun b : Option ι => b.elim roundUnknot L) T) : Prop where
  /-- The other balls. -/
  ball_eq : ∀ i, EqOn (D.ball (some i)).toFun (E₀.ball i).toFun (closedBall 0 1)
  /-- The dot ball meets the surface in the flat disc. -/
  inter : (D.ball none).toFun '' closedBall 0 1 ∩ E₀.surface.carrier =
    (D.ball none).toFun '' flatDisc
  /-- The points. -/
  carrier : D.surface.carrier = E₀.surface.carrier \ (D.ball none).toFun '' Metric.ball 0 1
  /-- The positive bases. -/
  frames : D.surface.frames =
    {q ∈ E₀.surface.frames | q.1.proj ∉ (D.ball none).toFun '' Metric.ball 0 1}
  /-- The framing. -/
  normal : D.surface.normal = {x ∈ E₀.surface.normal | x.proj ∉ (D.ball none).toFun '' Metric.ball 0 1}

namespace DotSlide

/-- The part of the open unit ball off the balls of a diagram. -/
def freeRegion (E₀ : Diagram L T) : Set Space := ball 0 1 \ ⋃ i, (E₀.ball i).image

variable {E₀ : Diagram L T}

theorem isOpen_freeRegion (E₀ : Diagram L T) : IsOpen (freeRegion E₀) :=
  isOpen_ball.sdiff (isClosed_iUnion_of_finite fun i => (E₀.ball i).isCompact_image.isClosed)

/-- The boundary of the surface is off the free region. -/
theorem notMem_boundary {y : Space} (hy : y ∈ freeRegion E₀) : y ∉ E₀.surface.boundary := by
  rw [E₀.boundary_eq']
  rintro (⟨p, -, rfl⟩ | h)
  · have := mem_ball_zero_iff.1 hy.1
    rw [show ‖Ball.standard.sphereMap p‖ = 1 from mem_sphere_zero_iff_norm.1 p.2] at this
    exact lt_irrefl _ this
  · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
    exact hy.2 (mem_iUnion.2 ⟨i, mem_image_of_mem _ (sphere_subset_closedBall p.2)⟩)

/-- The other points of the surface are in the free region. -/
theorem mem_freeRegion {y : Space} (hy : y ∈ E₀.surface.carrier) (hb : y ∉ E₀.surface.boundary) :
    y ∈ freeRegion E₀ := by
  rw [E₀.boundary_eq'] at hb
  refine ⟨?_, fun h => ?_⟩
  · rcases (mem_closedBall_zero_iff.1 (E₀.carrier_subset' hy)).lt_or_eq with h | h
    · exact mem_ball_zero_iff.2 h
    · have h1 := E₀.crosses_standard'.1.subset
        ⟨hy, ⟨⟨y, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩⟩
      exact absurd (Or.inl h1) hb
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hb (Or.inr (mem_iUnion.2 ⟨i, (E₀.inter_image' i).subset ⟨hy, hi⟩⟩))

/-- A bijection which fixes all points off a part of a set keeps the set. -/
theorem image_eq_of_fixed {α : Type*} {f : α → α} (hf : Bijective f) {C A : Set α} (hCA : C ⊆ A)
    (hfix : ∀ x ∉ C, f x = x) : f '' A = A := by
  have hC : ∀ x, f x ∈ C ↔ x ∈ C := fun x => by
    constructor <;> intro hx <;> by_contra h
    · rw [hfix x h] at hx; exact h hx
    · rw [hf.1 (hfix _ h)] at h; exact h hx
  refine subset_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    by_cases h : x ∈ C
    · exact hCA ((hC x).2 h)
    · rwa [hfix x h]
  · obtain ⟨x, rfl⟩ := hf.2 y
    refine mem_image_of_mem f ?_
    by_cases h : x ∈ C
    · exact hCA h
    · rwa [hfix x h] at hy

/-- Near a point off a closed set whose points alone move, the differential is the identity. -/
theorem fderiv_eq_id_of_fixed {f : Space → Space} {C : Set Space} (hC : IsClosed C)
    (hfix : ∀ x ∉ C, f x = x) {y : Space} (hy : y ∉ C) :
    fderiv ℝ f y = ContinuousLinearMap.id ℝ Space := by
  rw [EventuallyEq.fderiv_eq (f := id) ?_, fderiv_id]
  filter_upwards [hC.isOpen_compl.mem_nhds hy] with z hz using hfix z hz

end DotSlide

/-- The image of a diagram under a diffeomorphism supported inside the open unit ball. -/
def Diagram.pushInside (D : Diagram L T) (f : DotSlide.Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ DotSlide.Space)
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hC : ∃ C : Set DotSlide.Space, IsCompact C ∧ C ⊆ Metric.ball 0 1 ∧ ∀ x ∉ C, f x = x) :
    Diagram L T where
  ball i := (D.ball i).push f hf
  surface := D.surface.push f
  disjoint' i j h := by
    simp only [Ball.image_push]
    exact disjoint_image_of_injective f.injective (D.disjoint' h)
  inter_image' i := by
    change f '' D.surface.carrier ∩ _ = (f ∘ (D.ball i).sphereMap) '' _
    rw [Ball.image_push, ← image_inter (f := ⇑f) f.injective, D.inter_image', image_comp]
  crosses' i := (D.crosses' i).push f hf
  image_subset' i := by
    obtain ⟨C, -, hCb, hfix⟩ := hC
    rw [Ball.image_push, ← DotSlide.image_eq_of_fixed f.bijective hCb hfix]
    exact image_mono (D.image_subset' i)
  carrier_subset' := by
    obtain ⟨C, -, hCb, hfix⟩ := hC
    change f '' D.surface.carrier ⊆ _
    rw [← DotSlide.image_eq_of_fixed f.bijective (hCb.trans Metric.ball_subset_closedBall) hfix]
    exact image_mono D.carrier_subset'
  crosses_standard' := by
    obtain ⟨C, hCc, hCb, hfix⟩ := hC
    have hs : ∀ p : sphere (0 : DotSlide.Space) 1, (p : DotSlide.Space) ∉ C := fun p hp => by
      have := mem_ball_zero_iff.1 (hCb hp)
      rw [mem_sphere_zero_iff_norm.1 p.2] at this
      exact lt_irrefl _ this
    have hsm : (Ball.standard.push f hf).sphereMap = Ball.standard.sphereMap :=
      funext fun p => hfix _ (hs p)
    obtain ⟨h1, h2, h3⟩ := D.crosses_standard'.push f hf
    rw [hsm] at h1 h2 h3
    refine ⟨h1, fun v hv => ?_, h3⟩
    obtain ⟨a, ha, ha'⟩ := h2 v hv
    refine ⟨a, ha, ?_⟩
    have e : (Ball.standard.push f hf).toFun =ᶠ[𝓝 (v.proj : DotSlide.Space)]
        Ball.standard.toFun := by
      filter_upwards [hCc.isClosed.isOpen_compl.mem_nhds (hs v.proj)] with z hz
        using hfix z hz
    rw [e.mfderiv_eq, e.eq_of_nhds] at ha'
    exact ha'
  boundary_eq' := by
    obtain ⟨C, -, hCb, hfix⟩ := hC
    change f '' D.surface.boundary = _ ∪ ⋃ i, (f ∘ (D.ball i).sphereMap) '' _
    rw [D.boundary_eq', image_union, image_iUnion, ← image_comp]
    refine congrArg₂ (· ∪ ·) (image_congr fun p _ => hfix _ fun hp => ?_)
      (iUnion_congr fun i => (image_comp _ _ _).symm)
    have := mem_ball_zero_iff.1 (hCb hp)
    rw [show ‖Ball.standard.sphereMap p‖ = 1 from mem_sphere_zero_iff_norm.1 p.2] at this
    exact lt_irrefl _ this

namespace DotSlide

variable {E₀ : Diagram L T} {D D' : Diagram (fun b : Option ι => b.elim roundUnknot L) T}
  {Ψ Ψ' : Space → Space} {W W' : Set Space}

/-- The diagram `D` is `E₀` **straightly dotted** at the sheet chart `Ψ`: the ball is the chart on
the closed unit ball, and a homotopy of nowhere tangent fields, fixed on the boundary, joins the
framing to a field of positive normals of `E₀`. -/
structure IsStraightDot (E₀ : Diagram L T)
    (D : Diagram (fun b : Option ι => b.elim roundUnknot L) T) (Ψ : Space → Space)
    (W : Set Space) : Prop where
  /-- The chart. -/
  chart : IsSheetChart E₀.surface (freeRegion E₀) Ψ W
  /-- It reaches over the closed unit ball. -/
  subset : closedBall (0 : Space) 1 ⊆ W
  /-- The dot ball. -/
  dot_eq : EqOn (D.ball none).toFun Ψ (closedBall 0 1)
  /-- The other balls. -/
  ball_eq : ∀ i, EqOn (D.ball (some i)).toFun (E₀.ball i).toFun (closedBall 0 1)
  /-- The points. -/
  carrier : D.surface.carrier = E₀.surface.carrier \ Ψ '' ball 0 1
  /-- The positive bases. -/
  frames : D.surface.frames = {q ∈ E₀.surface.frames | q.1.proj ∉ Ψ '' ball 0 1}
  /-- The framing, up to homotopy rel boundary. -/
  normal : ∃ N : ℝ → Space → Space,
    ContinuousOn (uncurry N) (Icc 0 1 ×ˢ D.surface.carrier) ∧
    D.surface.normal =
      (fun x => (⟨x, N 0 x⟩ : TangentBundle (𝓡 4) Space)) '' D.surface.carrier ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D.surface.carrier, N t x ∉ tangentPlane E₀.surface x) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D.surface.boundary, N t x = N 0 x) ∧
    ∀ x ∈ D.surface.carrier, IsPositiveNormal E₀.surface x (N 1 x)

/-- The differential of a map which fixes the points of a surface fixes its tangent vectors. -/
theorem fderiv_eq_self_of_mem_tangentPlane {S : SurfaceInSpace} {g : Space → Space}
    (hg : ContDiff ℝ ∞ g) (hfix : ∀ y ∈ S.carrier, g y = y) {x v : Space}
    (hv : v ∈ tangentPlane S x) : fderiv ℝ g x v = v := by
  refine LinearMap.eqOn_span (f := (fderiv ℝ g x : Space →ₗ[ℝ] Space)) (g := LinearMap.id) ?_ hv
  rintro v ⟨q, hq, rfl, hqv⟩
  obtain ⟨X, _, _, _, _, _, oX, j, μ, hj, -, -, -, -, -, hc, -, hfr, -⟩ :=
    S.exists_parametrization'
  rw [hfr] at hq
  obtain ⟨s, b, -, rfl⟩ := hq
  have key : ∀ u, fderiv ℝ g (j s) (mfderiv (𝓡∂ 2) (𝓡 4) j s u) =
      mfderiv (𝓡∂ 2) (𝓡 4) j s u := fun u => by
    have e : g ∘ j = j := funext fun r => hfix _ (hc ▸ mem_range_self r)
    have h1 := mfderiv_comp s (hg.contMDiff.mdifferentiable (by simp) (j s))
      ((hj.mdifferentiable (by simp)) s)
    rw [e, mfderiv_eq_fderiv] at h1
    exact (congrArg (fun L => L u) h1).symm
  rcases hqv with rfl | rfl
  · exact key _
  · exact key _

/-- Two homotopies of fields, the second starting where the first ends, one after the other. -/
theorem exists_join {C : Set Space} (hC : IsClosed C) {A B : ℝ → Space → Space}
    (hA : ContinuousOn (uncurry A) (Icc 0 1 ×ˢ C)) (hB : ContinuousOn (uncurry B) (Icc 0 1 ×ˢ C))
    (h : ∀ x ∈ C, A 1 x = B 0 x) :
    ∃ J : ℝ → Space → Space, ContinuousOn (uncurry J) (Icc 0 1 ×ˢ C) ∧
      (∀ x ∈ C, J 0 x = A 0 x ∧ J 1 x = B 1 x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, ∃ s ∈ Icc (0 : ℝ) 1, J t x = A s x ∨ J t x = B s x := by
  let J : ℝ → Space → Space := fun t x => if t ≤ 1 / 2 then A (2 * t) x else B (2 * t - 1) x
  have h1 : EqOn (uncurry J) (fun q => uncurry A (2 * q.1, q.2)) (Icc 0 (1 / 2) ×ˢ C) :=
    fun q hq => if_pos hq.1.2
  have h2 : EqOn (uncurry J) (fun q => uncurry B (2 * q.1 - 1, q.2)) (Icc (1 / 2) 1 ×ˢ C) := by
    intro q hq
    simp only [uncurry, J]
    split_ifs with ht
    · have : q.1 = 1 / 2 := le_antisymm ht hq.1.1
      rw [this]
      norm_num
      exact h _ hq.2
    · rfl
  refine ⟨J, ?_, fun x hx => ⟨by simp [J], by norm_num [J]⟩, fun t ht x hx => ?_⟩
  · rw [show Icc (0 : ℝ) 1 ×ˢ C = Icc 0 (1 / 2) ×ˢ C ∪ Icc (1 / 2) 1 ×ˢ C by
      rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod hC) (isClosed_Icc.prod hC)
    · refine ContinuousOn.congr (hA.comp (f := fun q : ℝ × Space => (2 * q.1, q.2)) (by fun_prop) fun q hq => ⟨?_, hq.2⟩) h1
      constructor <;> linarith [hq.1.1, hq.1.2]
    · refine ContinuousOn.congr (hB.comp (f := fun q : ℝ × Space => (2 * q.1 - 1, q.2)) (by fun_prop) fun q hq => ⟨?_, hq.2⟩) h2
      constructor <;> linarith [hq.1.1, hq.1.2]
  · simp only [J]
    split_ifs with h'
    · exact ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, Or.inl rfl⟩
    · exact ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, Or.inr rfl⟩

/-- At the points of a surface the framing is not tangent. -/
theorem normal_notMem_tangentPlane {S : SurfaceInSpace} {x w : Space}
    (hw : (⟨x, w⟩ : TangentBundle (𝓡 4) Space) ∈ S.normal) : w ∉ tangentPlane S x := by
  obtain ⟨N, -, hNp, hn, hNt⟩ := S.exists_continuousOn_field
  obtain ⟨q, hq, hqx, -⟩ := GlTwo.exists_frame_at S (S.proj_mem_carrier_of_mem_normal hw)
  change q.1.proj = x at hqx
  subst hqx
  rw [tangentPlane_eq_span hq]
  have hmem : N q.1.proj ∈ S.normal :=
    hn ▸ mem_image_of_mem N (S.proj_mem_carrier_of_mem_frames hq).1
  rw [eq_of_heq (Bundle.TotalSpace.mk.inj (normal_unique hw hmem
    (hNp _ (S.proj_mem_carrier_of_mem_frames hq).1).symm)).2]
  exact hNt q hq

/-- A segment between positive normals has no tangent vector. -/
theorem segment_notMem_tangentPlane {S : SurfaceInSpace} {x u v : Space} (hx : x ∈ S.carrier)
    (hu : IsPositiveNormal S x u) (hv : IsPositiveNormal S x v) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • u + s • v ∉ tangentPlane S x := by
  obtain ⟨w, hw⟩ := exists_normal_at hx
  obtain ⟨c, hc, hcu⟩ := hu w hw
  obtain ⟨c', hc', hcv⟩ := hv w hw
  intro hmem
  have hpos : 0 < (1 - s) * c + s * c' := by
    rcases hs.1.eq_or_lt with rfl | h
    · simpa using hc
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) hc.le) (mul_pos h hc')
  have e : ((1 - s) * c + s * c') • w =
      ((1 - s) • u + s • v) - ((1 - s) • (u - c • w) + s • (v - c' • w)) := by module
  have := ((tangentPlane S x).smul_mem_iff hpos.ne').1 (e ▸ (tangentPlane S x).sub_mem hmem
    ((tangentPlane S x).add_mem ((tangentPlane S x).smul_mem _ hcu)
      ((tangentPlane S x).smul_mem _ hcv)))
  exact normal_notMem_tangentPlane hw this

/-- Diagrams with the same balls have the same framing at their boundaries. -/
theorem exists_normal_of_mem_boundary
    (hb : ∀ b, EqOn (D.ball b).toFun (D'.ball b).toFun (closedBall 0 1)) {x : Space}
    (hx : x ∈ D.surface.boundary) :
    ∃ w : Space, (⟨x, w⟩ : TangentBundle (𝓡 4) Space) ∈ D.surface.normal ∧
      (⟨x, w⟩ : TangentBundle (𝓡 4) Space) ∈ D'.surface.normal := by
  rw [D.boundary_eq'] at hx
  obtain ⟨K, φ, φ', hcr, hcr', hφ, p, hp, rfl⟩ :
      ∃ (K : SphereLink) (φ φ' : Ball (Manifold.Orientation.euclidean 4)),
        D.surface.Crosses φ K ∧ D'.surface.Crosses φ' K ∧ φ.sphereMap = φ'.sphereMap ∧
        ∃ p ∈ K.carrier, φ.sphereMap p = x := by
    rcases hx with ⟨p, hp, rfl⟩ | hx
    · exact ⟨T, _, _, D.crosses_standard', D'.crosses_standard', rfl, p, hp, rfl⟩
    · obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, _, _, D.crosses' b, D'.crosses' b,
        funext fun q => hb b (sphere_subset_closedBall q.2), p, hp, rfl⟩
  obtain ⟨v, hv, rfl⟩ := K.exists_mem_framing hp
  exact ⟨_, hcr.2.2 (mem_image_of_mem _ hv), hcr'.2.2 (hφ ▸ mem_image_of_mem _ hv)⟩

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) [Fintype ι]
  [LinearOrder (Option ι)] (d : Option ι → ℤ × ℤ)
  (lab : ∀ b, A.space (b.elim roundUnknot L) (d b))

/-- The value of a diagram with a dot ball. -/
def value (D : Diagram (fun b : Option ι => b.elim roundUnknot L) T) : ⨁ p, A.space T p :=
  DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d lab)

/-- **Uniqueness.**  Straight diagrams with the same ball have the same value. -/
theorem IsStraightDot.value_eq (h : IsStraightDot E₀ D Ψ W) (h' : IsStraightDot E₀ D' Ψ' W')
    (hΨ : EqOn Ψ Ψ' (closedBall 0 1)) : value A d lab D = value A d lab D' := by
  have himg : Ψ '' ball 0 1 = Ψ' '' ball 0 1 :=
    image_congr fun x hx => hΨ (ball_subset_closedBall hx)
  have hc : D.surface.carrier = D'.surface.carrier := by rw [h.carrier, h'.carrier, himg]
  have hf : D.surface.frames = D'.surface.frames := by rw [h.frames, h'.frames, himg]
  have hb : ∀ b, EqOn (D.ball b).toFun (D'.ball b).toFun (closedBall 0 1) := by
    rintro (_ | i) p hp
    · rw [h.dot_eq hp, h'.dot_eq hp, hΨ hp]
    · rw [h.ball_eq i hp, h'.ball_eq i hp]
  obtain ⟨F, hF, hF0, hFt, hFb, hF1⟩ := h.normal
  obtain ⟨F', hF', hF0', hFt', hFb', hF1'⟩ := h'.normal
  rw [← hc] at hF' hFt' hF0' hF1'
  set C := D.surface.carrier
  have hCS : ∀ x ∈ C, x ∈ E₀.surface.carrier := fun x hx => (h.carrier.subset hx).1
  have hCc : IsClosed C := by
    obtain ⟨X, _, _, _, _, _, oX, j, μ, hj, -, -, -, -, -, hj', -, -, -⟩ :=
      D.surface.exists_parametrization'
    rw [show C = range j from hj']
    exact (isCompact_range hj.continuous).isClosed
  have hbd : D'.surface.boundary = D.surface.boundary := by
    rw [D'.boundary_eq', D.boundary_eq']
    exact congrArg (_ ∪ ·) (iUnion_congr fun b => image_congr fun p _ =>
      (hb b (sphere_subset_closedBall p.2)).symm)
  have hbC : ∀ x ∈ D.surface.boundary, x ∈ C := fun x hx => by
    obtain ⟨w, hw, -⟩ := exists_normal_of_mem_boundary hb hx
    exact D.surface.proj_mem_carrier_of_mem_normal hw
  have hFF' : ∀ x ∈ D.surface.boundary, F 0 x = F' 0 x := fun x hx => by
    obtain ⟨w, hw, hw'⟩ := exists_normal_of_mem_boundary hb hx
    rw [hF0] at hw
    rw [hF0'] at hw'
    obtain ⟨y, -, hy⟩ := hw
    obtain ⟨y', -, hy'⟩ := hw'
    obtain ⟨rfl, e⟩ := Bundle.TotalSpace.mk.inj hy
    obtain ⟨rfl, e'⟩ := Bundle.TotalSpace.mk.inj hy'
    exact (eq_of_heq e).trans (eq_of_heq e').symm
  let Lin : ℝ → Space → Space := fun s x => (1 - s) • F 1 x + s • F' 1 x
  have hend : ∀ (G : ℝ → Space → Space), ContinuousOn (uncurry G) (Icc 0 1 ×ˢ C) →
      ContinuousOn (fun q : ℝ × Space => G 1 q.2) (Icc 0 1 ×ˢ C) := fun G hG =>
    hG.comp (f := fun q : ℝ × Space => ((1 : ℝ), q.2)) (by fun_prop)
      fun q hq => ⟨⟨zero_le_one, le_rfl⟩, hq.2⟩
  have hLin : ContinuousOn (uncurry Lin) (Icc 0 1 ×ˢ C) :=
    ((continuous_const.sub continuous_fst).continuousOn.smul (hend F hF)).add
      (continuous_fst.continuousOn.smul (hend F' hF'))
  have hrev : ContinuousOn (uncurry fun t x => F' (1 - t) x) (Icc 0 1 ×ˢ C) :=
    hF'.comp (f := fun q : ℝ × Space => (1 - q.1, q.2)) (by fun_prop)
      fun q hq => ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩
  obtain ⟨J, hJ, hJ01, hJmem⟩ := exists_join hCc hF hLin fun x _ => by simp [Lin]
  obtain ⟨K, hK, hK01, hKmem⟩ := exists_join hCc hJ hrev fun x hx => by simp [(hJ01 x hx).2, Lin]
  have hcases : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, ∃ s ∈ Icc (0 : ℝ) 1,
      K t x = F s x ∨ K t x = Lin s x ∨ K t x = F' s x := by
    intro t ht x hx
    obtain ⟨s, hs, e | e⟩ := hKmem t ht x hx
    · obtain ⟨u, hu, e' | e'⟩ := hJmem s hs x hx
      · exact ⟨u, hu, Or.inl (e.trans e')⟩
      · exact ⟨u, hu, Or.inr (Or.inl (e.trans e'))⟩
    · exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, Or.inr (Or.inr e)⟩
  refine (A.evaluate_isotopic' D D' (D.isIsotopicRel_of_fields D' hb hc hf K hK ?_ ?_
    (fun t ht q hq => ?_) fun t ht x hx => ?_) d lab).symm
  · rw [hF0]
    exact image_congr fun x hx => by rw [(hK01 x hx).1, (hJ01 x hx).1]
  · rw [← hc, hF0']
    exact image_congr fun x hx => by rw [(hK01 x hx).2, sub_self]
  · have hqC := (D.surface.proj_mem_carrier_of_mem_frames hq).1
    rw [← tangentPlane_eq_span (h.frames.subset hq).1]
    obtain ⟨s, hs, e | e | e⟩ := hcases t ht _ hqC <;> rw [e]
    · exact hFt s hs _ hqC
    · exact segment_notMem_tangentPlane (hCS _ hqC) (hF1 _ hqC) (hF1' _ hqC) hs
    · exact hFt' s hs _ hqC
  · have hxC := hbC x hx
    rw [(hK01 x hxC).1, (hJ01 x hxC).1]
    obtain ⟨s, hs, e | e | e⟩ := hcases t ht x hxC <;> rw [e]
    · exact hFb s hs x hx
    · simp only [Lin]
      rw [hFb 1 ⟨zero_le_one, le_rfl⟩ x hx, hFb' 1 ⟨zero_le_one, le_rfl⟩ x (hbd ▸ hx), ← hFF' x hx]
      module
    · rw [hFb' s hs x (hbd ▸ hx), hFF' x hx]

omit [Fintype ι] [LinearOrder (Option ι)] in
/-- A diffeomorphism supported in the free region keeps the balls and the sphere. -/
theorem exists_support_subset_ball {f : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space}
    (hC : ∃ C : Set Space, IsCompact C ∧ C ⊆ freeRegion E₀ ∧ ∀ x ∉ C, f x = x) :
    ∃ C : Set Space, IsCompact C ∧ C ⊆ ball 0 1 ∧ ∀ x ∉ C, f x = x := by
  obtain ⟨C, hC, hCO, h⟩ := hC
  exact ⟨C, hC, hCO.trans sdiff_subset, h⟩

/-- A diffeomorphism supported in the free region keeps the value, the other balls being those of
`E₀`. -/
theorem value_pushInside {f : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space}
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hC : ∃ C : Set Space, IsCompact C ∧ C ⊆ ball 0 1 ∧ ∀ x ∉ C, f x = x) :
    value A d lab (D.pushInside f hf hC) = value A d lab D := by
  obtain ⟨C, -, hCb, hfix⟩ := id hC
  refine (A.of_evaluate_eq_of_isCarriedTo D (D.pushInside f hf hC) (f := f) (e := Equiv.refl _)
    (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨rfl, rfl, rfl, fun b => (Ball.image_push f hf (D.ball b)).symm, fun b p => rfl,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
      fun b => SphereLink.isMappedTo_refl _⟩ hf
    (image_eq_of_fixed f.bijective (hCb.trans ball_subset_closedBall) hfix)
    (fun p hp => hfix p fun h => ?_) fun b => congrArg _ (A.transport_refl' _ _ _ _ _).symm).trans
    (by rw [koszulSign_refl, Units.val_one, one_smul]; rfl)
  have := mem_ball_zero_iff.1 (hCb h)
  rw [mem_sphere_zero_iff_norm.1 hp] at this
  exact lt_irrefl _ this

/-- **Slides carry straight diagrams.** -/
theorem IsStraightDot.exists_slid (h : IsStraightDot E₀ D Ψ W)
    {f : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space} (hf : IsSlide E₀.surface (freeRegion E₀) f)
    (hΨ' : IsSheetChart E₀.surface (freeRegion E₀) Ψ' W') (hW' : closedBall (0 : Space) 1 ⊆ W')
    (he : ∀ x ∈ closedBall (0 : Space) 1, f (Ψ x) = Ψ' x) :
    ∃ D', IsStraightDot E₀ D' Ψ' W' ∧ value A d lab D' = value A d lab D := by
  refine ⟨D.pushInside f hf.preserves (exists_support_subset_ball hf.supported),
    ⟨hΨ', hW', fun x hx => ?_, fun i x hx => ?_, ?_, ?_, ?_⟩, value_pushInside A d lab _ _⟩
  · show f ((D.ball none).toFun x) = Ψ' x
    rw [h.dot_eq hx, he x hx]
  · obtain ⟨C, -, hCO, hfix⟩ := hf.supported
    show f ((D.ball (some i)).toFun x) = _
    rw [h.ball_eq i hx, hfix _ fun hC => (hCO hC).2 (mem_iUnion.2 ⟨i, mem_image_of_mem _ hx⟩)]
  · show f '' D.surface.carrier = _
    rw [h.carrier, image_sdiff (f := ⇑f) f.injective, hf.carrier, ← image_comp]
    exact congrArg (_ \ ·) (image_congr fun x hx => he x (ball_subset_closedBall hx))
  · show Prod.map _ _ '' D.surface.frames = _
    have himg : ∀ y, f y ∈ Ψ' '' ball 0 1 ↔ y ∈ Ψ '' ball 0 1 := fun y => by
      rw [← image_congr fun x hx => he x (ball_subset_closedBall hx)]
      exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, f.injective e⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, congrArg f e⟩⟩
    rw [h.frames]
    ext q
    constructor
    · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
      exact ⟨hf.frames.subset (mem_image_of_mem _ hp), fun hq => hp' ((himg _).1 hq)⟩
    · rintro ⟨hq, hq'⟩
      rw [← hf.frames] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact ⟨p, ⟨hp, fun hp' => hq' ((himg _).2 hp')⟩, rfl⟩
  · obtain ⟨F, hF, hF0, hFt, hFb, hF1⟩ := h.normal
    have hfs : ContDiff ℝ ∞ f := f.contMDiff.contDiff
    refine ⟨fun t y => fderiv ℝ f (f.symm y) (F t (f.symm y)), ?_, ?_, fun t ht y hy => ?_,
      fun t ht y hy => ?_, fun y hy => ?_⟩
    · have hsymm : Continuous fun q : ℝ × Space => f.symm q.2 :=
        f.symm.contMDiff.continuous.comp continuous_snd
      refine (((hfs.continuous_fderiv (by simp)).comp hsymm).continuousOn).clm_apply
        (hF.comp (continuous_fst.prodMk hsymm).continuousOn ?_)
      rintro ⟨t, _⟩ ⟨ht, x, hx, rfl⟩
      exact ⟨ht, by simpa using hx⟩
    · show tangentMap (𝓡 4) (𝓡 4) f '' D.surface.normal = _ '' (f '' D.surface.carrier)
      rw [hF0, image_image, image_image]
      refine image_congr fun x hx => ?_
      simp [tangentMap_space]
    · obtain ⟨x, hx, rfl⟩ := hy
      simp only [f.symm_apply_apply]
      intro hmem
      refine hFt t ht x hx ?_
      have hle : tangentPlane E₀.surface (f x) ≤
          (tangentPlane E₀.surface x).map (fderiv ℝ f x : Space →ₗ[ℝ] Space) := by
        refine Submodule.span_le.2 ?_
        rintro v ⟨q, hq, hqx, hqv⟩
        rw [← hf.frames] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        have hpx : p.1.proj = x := f.injective hqx
        rw [Prod.map, tangentMap_space, tangentMap_space, proj_snd_of_mem_frames hp, hpx] at hqv
        rcases hqv with rfl | rfl
        · exact ⟨_, Submodule.subset_span ⟨p, hp, hpx, Or.inl rfl⟩, rfl⟩
        · exact ⟨_, Submodule.subset_span ⟨p, hp, hpx, Or.inr rfl⟩, rfl⟩
      obtain ⟨u, hu, he'⟩ := hle hmem
      have hinj : Injective (fderiv ℝ f x) := fun a b hab =>
        eq_of_heq (Bundle.TotalSpace.mk.inj ((Function.LeftInverse.injective
          (tangentMap_symm_tangentMap f)) (show tangentMap (𝓡 4) (𝓡 4) f ⟨x, a⟩ =
            tangentMap (𝓡 4) (𝓡 4) f ⟨x, b⟩ by
          rw [tangentMap_space, tangentMap_space]
          exact congrArg (Bundle.TotalSpace.mk (f x)) hab))).2
      exact hinj he' ▸ hu
    · obtain ⟨x, hx, rfl⟩ := hy
      simp only [f.symm_apply_apply, hFb t ht x hx]
    · obtain ⟨x, hx, rfl⟩ := hy
      simp only [f.symm_apply_apply]
      exact hf.normal x ((h.carrier.subset hx).1) _ (hF1 x hx)

omit [Fintype ι] [LinearOrder (Option ι)] in
/-- The boundary points of a dotted diagram in the free region are on the great circle. -/
theorem exists_circle_of_mem_boundary (h : E₀.IsDottedOn D) {x : Space}
    (hx : x ∈ D.surface.boundary) (hxO : x ∈ freeRegion E₀) :
    ∃ p ∈ sphere (0 : Space) 1, p ∈ flatPlane ∧ (D.ball none).toFun p = x := by
  rw [D.boundary_eq'] at hx
  rcases hx with ⟨p, -, rfl⟩ | hx
  · have := mem_ball_zero_iff.1 hxO.1
    rw [show ‖Ball.standard.sphereMap p‖ = 1 from mem_sphere_zero_iff_norm.1 p.2] at this
    exact absurd this (lt_irrefl _)
  · obtain ⟨_ | i, p, hp, rfl⟩ := mem_iUnion.1 hx
    · obtain ⟨_, ⟨t, c, -, rfl⟩, rfl⟩ := hp
      refine ⟨_, (Knot.SphereTube.greatCircle 0 t).2, ?_, rfl⟩
      rw [FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply]
      simp [mem_flatPlane]
    · refine absurd (mem_iUnion.2 ⟨i, ?_⟩) hxO.2
      exact ⟨p, sphere_subset_closedBall p.2, (h.ball_eq i (sphere_subset_closedBall p.2)).symm⟩

omit [Fintype ι] [LinearOrder (Option ι)] in
/-- The dot ball is in the free region. -/
theorem dot_image_subset_freeRegion
    (hb : ∀ i, EqOn (D.ball (some i)).toFun (E₀.ball i).toFun (closedBall 0 1)) :
    (D.ball none).toFun '' closedBall 0 1 ⊆ freeRegion E₀ := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨D.image_subset' none (mem_image_of_mem _ hx), fun hm => ?_⟩
  obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 hm
  exact disjoint_left.1 (D.disjoint' (Option.some_ne_none i).symm) (mem_image_of_mem _ hx)
    ⟨z, hz, (hb i hz).trans e⟩

omit [Fintype ι] [LinearOrder (Option ι)] in
/-- The points of a ball which meets a set in its flat disc are in the set on the plane only. -/
theorem dot_mem_iff {b : Ball (Manifold.Orientation.euclidean 4)} {S : Set Space}
    (hinter : b.toFun '' closedBall 0 1 ∩ S = b.toFun '' flatDisc) {x : Space}
    (hx : x ∈ closedBall (0 : Space) 1) : b.toFun x ∈ S ↔ x ∈ flatPlane := by
  obtain ⟨U, -, hUb, -, hinj, -, -⟩ := b.exists_open'
  constructor
  · intro hS
    obtain ⟨z, hz, e⟩ := hinter.subset ⟨mem_image_of_mem _ hx, hS⟩
    obtain ⟨hzb, hzP⟩ := mem_flatDisc_iff.1 hz
    exact hinj (hUb hzb) (hUb hx) e ▸ hzP
  · exact fun hxP => (hinter.superset (mem_image_of_mem _ (mem_flatDisc_iff.2 ⟨hx, hxP⟩))).2

omit [Fintype ι] [LinearOrder (Option ι)] in
/-- Along the great circle the framing of a dotted surface is the image of `e₂`. -/
theorem normal_circlePoint (h : E₀.IsDottedOn D) (t : ℝ) :
    (⟨(D.ball none).toFun (circlePoint t),
      fderiv ℝ (D.ball none).toFun (circlePoint t) planeNormal⟩ : TangentBundle (𝓡 4) Space) ∈
        E₀.surface.normal := by
  have : Fact (finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hq := (h.normal.subset ((D.crosses' none).2.2 (mem_image_of_mem _
    (mem_range_self (f := (Knot.SphereTube.tube 0).coreField 1 0) t)))).1
  rw [show tangentMap (𝓡 3) (𝓡 4) (D.ball none).sphereMap
      ((Knot.SphereTube.tube 0).coreField 1 0 t) = tangentMap (𝓡 4) (𝓡 4) (D.ball none).toFun
        (tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space)
          ((Knot.SphereTube.tube 0).coreField 1 0 t)) from
    tangentMap_comp_at _ ((D.ball none).mdifferentiableAt_toFun
      (sphere_subset_closedBall (((Knot.SphereTube.tube 0).coreField 1 0 t).proj).2))
      (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _),
    FlatDisc.tangentMap_coe_coreField, tangentMap_space] at hq
  have e : FlatDisc.plane !₂[Real.cos t, Real.sin t] = circlePoint t := by
    rw [FlatDisc.plane_apply]
    simp [circlePoint]
  rw [← e]
  exact hq

omit [Fintype ι] [LinearOrder (Option ι)] in
/-- The dot ball of a dotted diagram satisfies the hypotheses of the twist. -/
theorem exists_twist_of_isDottedOn (h : E₀.IsDottedOn D) :
    ∃ (Rt : ℝ → Space → Space) (Ψ : Space → Space) (W : Set Space),
      Manifold.IsSupportedFamily (freeRegion E₀) Rt ∧
      (∀ t, ∀ y ∈ E₀.surface.carrier, Rt t y = y) ∧
      (∀ t, ∀ p ∈ sphere (0 : Space) 1, p ∈ flatPlane →
        fderiv ℝ (Rt t) ((D.ball none).toFun p)
          (fderiv ℝ (D.ball none).toFun p planeNormal) =
            fderiv ℝ (D.ball none).toFun p planeNormal) ∧
      IsSheetChart E₀.surface (freeRegion E₀) Ψ W ∧ closedBall (0 : Space) 1 ⊆ W ∧
      EqOn (fun x => Rt 1 ((D.ball none).toFun x)) Ψ (closedBall 0 1) := by
  obtain ⟨U, hU, hUb, hsm, hinj, hpres, -⟩ := (D.ball none).exists_open'
  set φ := (D.ball none).toFun
  have hφO : φ '' closedBall 0 1 ⊆ freeRegion E₀ := dot_image_subset_freeRegion h.ball_eq
  have hmem : ∀ x ∈ closedBall (0 : Space) 1, φ x ∈ E₀.surface.carrier ↔ x ∈ flatPlane :=
    fun x hx => dot_mem_iff h.inter hx
  have hmd : ∀ p : sphere (0 : Space) 1, MDifferentiableAt (𝓡 4) (𝓡 4) φ p := fun p =>
    (D.ball none).mdifferentiableAt_toFun (sphere_subset_closedBall p.2)
  have : Fact (finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have htm : ∀ v : TangentBundle (𝓡 3) (sphere (0 : Space) 1),
      tangentMap (𝓡 3) (𝓡 4) (D.ball none).sphereMap v =
        tangentMap (𝓡 4) (𝓡 4) φ (tangentMap (𝓡 3) (𝓡 4)
          ((↑) : sphere (0 : Space) 1 → Space) v) := fun v =>
    tangentMap_comp_at v (hmd v.proj) (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _)
  refine exists_twist (isOpen_freeRegion E₀) (fun y hy => notMem_boundary hy) hU hUb
    (contMDiffOn_iff_contDiffOn.1 hsm) hinj
    (fun x hx => Manifold.Orientation.det_pos_of_preservesAt_euclidean (hpres x hx)) hφO hmem
    (fun x hx hxP => ?_) fun x hx hxP => ?_
  · obtain ⟨t, rfl⟩ := exists_circlePoint_eq hx hxP
    have hp : ((Knot.SphereTube.greatCircle 0 t : sphere (0 : Space) 1) : Space) = circlePoint t := by
      rw [FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply]
      simp [circlePoint]
    set v : TangentBundle (𝓡 3) (sphere (0 : Space) 1) := ⟨Knot.SphereTube.greatCircle 0 t,
      (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) t (1 : ℝ)⟩
    obtain ⟨a, ha, hq⟩ := (D.crosses' none).2.1 v ⟨t, 1, one_pos, rfl⟩
    refine ⟨a, ?_, ?_⟩
    · rw [show (v.proj : Space) = circlePoint t from hp] at ha
      simpa [circlePoint, PiLp.inner_apply, Fin.sum_univ_four, mul_comm] using ha
    · have hq' := (h.frames.subset hq).1
      rw [htm, tangentMap_space] at hq'
      have e : tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space) v =
          ⟨circlePoint t, !₂[-circlePoint t 1, circlePoint t 0, 0, 0]⟩ := by
        refine Bundle.TotalSpace.ext hp (heq_of_eq ?_)
        refine (FlatDisc.mfderiv_coe_greatCircle t 1).trans ?_
        rw [one_smul, FlatDisc.plane_apply]
        simp [circlePoint]
        rfl
      rw [e, mfderiv_eq_fderiv, show (v.proj : Space) = circlePoint t from hp] at hq'
      exact hq'
  · obtain ⟨t, rfl⟩ := exists_circlePoint_eq hx hxP
    exact normal_circlePoint h t

/-- **Straightening.**  A dotted diagram has the value of a straight one with the same centre. -/
theorem exists_straightened (h : E₀.IsDottedOn D) :
    ∃ (D' : Diagram (fun b : Option ι => b.elim roundUnknot L) T) (Ψ : Space → Space)
      (W : Set Space), IsStraightDot E₀ D' Ψ W ∧ Ψ 0 = (D.ball none).toFun 0 ∧
        value A d lab D' = value A d lab D := by
  obtain ⟨Rt, Ψ, W, hR, hRS, hRc, hΨ, hW, hRφ⟩ := exists_twist_of_isDottedOn h
  obtain ⟨Rt', hR', hinv⟩ := hR.exists_inverse
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hR
  let f : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space :=
    { toFun := Rt 1
      invFun := Rt' 1
      left_inv := fun x => (hinv 1 x).1
      right_inv := fun x => (hinv 1 x).2
      contMDiff_toFun := (hR.contDiff 1).contMDiff
      contMDiff_invFun := (hR'.contDiff 1).contMDiff }
  have hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f :=
    fun y => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hR.det_fderiv_pos 1 y)
  have hCb : ∃ C : Set Space, IsCompact C ∧ C ⊆ ball 0 1 ∧ ∀ x ∉ C, f x = x :=
    ⟨C, hC, hCO.trans sdiff_subset, hid 1⟩
  set φ := (D.ball none).toFun
  have hDS : ∀ x ∈ D.surface.carrier, x ∈ E₀.surface.carrier := fun x hx => (h.carrier.subset hx).1
  have hcar : f '' D.surface.carrier = D.surface.carrier :=
    (image_congr fun x hx => hRS 1 x (hDS x hx)).trans (image_id' _)
  have himg : ∀ y ∈ E₀.surface.carrier, y ∈ Ψ '' ball 0 1 ↔ y ∈ φ '' ball 0 1 := by
    intro y hy
    rw [← image_congr fun x hx => hRφ (ball_subset_closedBall hx)]
    constructor
    · rintro ⟨x, hx, e⟩
      exact ⟨x, hx, (hR.bijective 1).1 (e.trans (hRS 1 y hy).symm)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hRS 1 _ hy⟩
  -- the differentials fix the tangent vectors
  have hfixT : ∀ t, ∀ x, ∀ v ∈ tangentPlane E₀.surface x, fderiv ℝ (Rt t) x v = v :=
    fun t x v hv => fderiv_eq_self_of_mem_tangentPlane (hR.contDiff t) (hRS t) hv
  refine ⟨D.pushInside f hf hCb, Ψ, W,
    ⟨hΨ, hW, fun x hx => hRφ hx, fun i x hx => ?_, ?_, ?_, ?_⟩, ?_, value_pushInside A d lab _ _⟩
  · show f ((D.ball (some i)).toFun x) = _
    rw [h.ball_eq i hx]
    exact hid 1 _ fun hxC => (hCO hxC).2 (mem_iUnion.2 ⟨i, mem_image_of_mem _ hx⟩)
  · show f '' D.surface.carrier = _
    rw [hcar, h.carrier]
    ext y
    exact and_congr_right fun hy => not_congr (himg y hy).symm
  · show Prod.map _ _ '' D.surface.frames = _
    have hfixq : ∀ q ∈ D.surface.frames,
        Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) q = q := by
      rintro ⟨⟨y, v⟩, ⟨y', w⟩⟩ hq
      have hq0 := (h.frames.subset hq).1
      obtain rfl : y' = y := proj_snd_of_mem_frames hq0
      rw [Prod.map, tangentMap_space, tangentMap_space]
      dsimp only
      rw [show f y' = y' from hRS 1 _ (E₀.surface.proj_mem_carrier_of_mem_frames hq0).1,
        show fderiv ℝ f y' v = v from
          hfixT 1 y' v (Submodule.subset_span ⟨_, hq0, rfl, Or.inl rfl⟩),
        show fderiv ℝ f y' w = w from
          hfixT 1 y' w (Submodule.subset_span ⟨_, hq0, rfl, Or.inr rfl⟩)]
    rw [image_congr hfixq, image_id', h.frames]
    ext q
    exact and_congr_right fun hq =>
      not_congr (himg _ (E₀.surface.proj_mem_carrier_of_mem_frames hq).1).symm
  · obtain ⟨Nb, hNb, hNp, hNn, -⟩ := E₀.surface.exists_continuousOn_field
    set w : Space → Space := fun x => (Nb x).2
    have hwN : ∀ x ∈ E₀.surface.carrier,
        (⟨x, w x⟩ : TangentBundle (𝓡 4) Space) ∈ E₀.surface.normal := fun x hx => by
      rw [show (⟨x, w x⟩ : TangentBundle (𝓡 4) Space) = Nb x from
        Bundle.TotalSpace.ext (hNp x hx).symm HEq.rfl, hNn]
      exact mem_image_of_mem Nb hx
    have hwc : ContinuousOn w D.surface.carrier :=
      ((contMDiff_snd_tangentBundle_modelSpace Space (𝓡 4) (n := ∞)).continuous.comp_continuousOn
        hNb).mono fun x hx => hDS x hx
    refine ⟨fun s x => fderiv ℝ (Rt (1 - s)) x (w x), ?_, ?_, fun s _ x hx hmem => ?_,
      fun s _ x hx => ?_, fun x hx => ?_⟩
    · rw [show (D.pushInside f hf hCb).surface.carrier = D.surface.carrier from hcar]
      have hd : Continuous fun q : ℝ × Space => fderiv ℝ (Rt q.1) q.2 :=
        (ContDiff.fderiv (f := fun q : ℝ × Space => Rt q.1) (g := fun q : ℝ × Space => q.2)
          (n := 0) (m := 1)
          ((hR.1.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).of_le (by simp))
          contDiff_snd (by norm_num)).continuous
      exact (hd.comp (f := fun q : ℝ × Space => (1 - q.1, q.2)) (by fun_prop)).continuousOn.clm_apply
        (hwc.comp continuous_snd.continuousOn fun q hq => hq.2)
    · show tangentMap (𝓡 4) (𝓡 4) f '' D.surface.normal = _ '' (f '' D.surface.carrier)
      rw [hcar]
      have hn : D.surface.normal =
          (fun x => (⟨x, w x⟩ : TangentBundle (𝓡 4) Space)) '' D.surface.carrier := by
        rw [h.normal, h.carrier]
        ext v
        constructor
        · rintro ⟨hv, hv'⟩
          have hvS := E₀.surface.proj_mem_carrier_of_mem_normal hv
          exact ⟨v.proj, ⟨hvS, hv'⟩, normal_unique (hwN _ hvS) hv rfl⟩
        · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
          exact ⟨hwN x hx, hx'⟩
      rw [hn, image_image]
      refine image_congr fun x hx => ?_
      simp only [tangentMap_space, sub_zero]
      exact Bundle.TotalSpace.ext (hRS 1 x (hDS x hx)) HEq.rfl
    · rw [show (D.pushInside f hf hCb).surface.carrier = D.surface.carrier from hcar] at hx
      have hinj := (hR.bijective_fderiv (1 - s) x).1 (hfixT (1 - s) x _ hmem)
      replace hmem : w x ∈ tangentPlane E₀.surface x := hinj ▸ hmem
      exact normal_notMem_tangentPlane (hwN x (hDS x hx)) hmem
    · obtain ⟨y, hy, rfl⟩ := hx
      have hyS : y ∈ E₀.surface.carrier := by
        obtain ⟨z, hz, -⟩ := exists_normal_of_mem_boundary (D := D) (D' := D)
          (fun b _ _ => rfl) hy
        exact hDS y (D.surface.proj_mem_carrier_of_mem_normal hz)
      rw [show f y = y from hRS 1 y hyS]
      by_cases hyC : y ∈ C
      · obtain ⟨p, hp, hpP, rfl⟩ := exists_circle_of_mem_boundary h hy (hCO hyC)
        have hwp : w (φ p) = fderiv ℝ φ p planeNormal := by
          have hpc := sphere_subset_closedBall hp
          obtain ⟨t, rfl⟩ := exists_circlePoint_eq hp hpP
          exact eq_of_heq (Bundle.TotalSpace.mk.inj
            (normal_unique (hwN _ hyS) (normal_circlePoint h t) rfl)).2
        show fderiv ℝ (Rt (1 - s)) (φ p) (w (φ p)) = fderiv ℝ (Rt (1 - 0)) (φ p) (w (φ p))
        rw [hwp, hRc _ p hp hpP, hRc _ p hp hpP]
      · show fderiv ℝ (Rt (1 - s)) y (w y) = fderiv ℝ (Rt (1 - 0)) y (w y)
        rw [fderiv_eq_id_of_fixed hC.isClosed (hid _) hyC,
          fderiv_eq_id_of_fixed hC.isClosed (hid _) hyC]
    · rw [show (D.pushInside f hf hCb).surface.carrier = D.surface.carrier from hcar] at hx
      intro z hz
      obtain rfl : w x = z :=
        eq_of_heq (Bundle.TotalSpace.mk.inj (normal_unique (hwN x (hDS x hx)) hz rfl)).2
      exact ⟨1, one_pos, by simp [sub_self, show Rt 0 = id from funext hR.2.1]⟩
  · rw [← hRφ (mem_closedBall_self zero_le_one)]
    refine hRS 1 _ (h.inter.superset (mem_image_of_mem φ ?_)).2
    simp [mem_flatDisc_iff]

end DotSlide

end Lasagna

end
