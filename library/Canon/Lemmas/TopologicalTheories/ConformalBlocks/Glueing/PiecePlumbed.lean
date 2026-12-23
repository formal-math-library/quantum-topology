/-
Plumbed curves restricted to a part of a surface which is glued.
-/
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.PieceSeam
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Split

/-!
# Plumbing on parts of marked surfaces

Let glueing data of a marked surface restrict to glueing data of a part.  A curve adapted to the
glueing restricts to a curve on the part adapted to the glueing of the part, and a curve plumbed
from it restricts to one plumbed from the restriction, with the same radius and band coordinate.

## Main results

* `FarTopology.ConformalBlocks.IsPieceGlueing.isAdapted_restrictCurve`.
* `FarTopology.ConformalBlocks.IsPieceGlueing.point_mem_range_iff`.
* `FarTopology.ConformalBlocks.IsPieceGlueing.isPlumbed_restrictCurve`.
-/

open Set Filter Function Topology Metric BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {A W : MarkedSurface} {ι : A.surface.carrier → W.surface.carrier} {e : A.points → W.points}
  {k n : ℕ} {c : PointedCurve W n} {j : Fin k ↪ Fin n}

namespace IsPiece

/-- The set where a restricted coordinate takes values in `U` lies over that of the coordinate. -/
theorem coordPreimage_restrictCurve (h : IsPiece ι e)
    (hj : ∀ i, c.point (Sum.inr i) ∈ range ι ↔ i ∈ range j) (i : PointIndex A k) (U : Set ℂ) :
    (h.restrictCurve c j hj).coordPreimage i U = ι ⁻¹' c.coordPreimage (i.map e j) U :=
  Set.ext fun _ => ⟨fun hx => ⟨(h.mem_coordDomain_restrictCurve hj).1 hx.1, hx.2⟩,
    fun hx => ⟨(h.mem_coordDomain_restrictCurve hj).2 hx.1, hx.2⟩⟩

/-- The set where a coordinate at a point of a part takes values in a connected set about zero
lies in the part, when the coordinate takes all these values. -/
theorem coordPreimage_subset_range (h : IsPiece ι e) (a : A.points) {U : Set ℂ}
    (hU : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hUt : U ⊆ (c.insertion.coord (Sum.inl (e a))).target) :
    c.coordPreimage (Sum.inl (e a)) U ⊆ range ι := by
  set ξ := c.insertion.coord (Sum.inl (e a))
  obtain ⟨-, hsrc, hξ0⟩ := c.insertion.2 (Sum.inl (e a))
  have hsub : ξ.symm '' U ⊆ range ι := by
    refine (hU.image _ (ξ.continuousOn_symm.mono hUt)).subset_isClopen
      ⟨h.isClosed_range, h.isOpenEmbedding.isOpen_range⟩
      ⟨c.point (Sum.inl (e a)), ⟨0, h0, (congrArg ξ.symm hξ0).symm.trans (ξ.left_inv hsrc)⟩,
        ⟨a, ((c.point_inl (e a)).trans (h.coe_point a)).symm⟩⟩
  exact fun x hx => hsub ⟨ξ x, hx.2, ξ.left_inv hx.1⟩

/-- A map into a part is holomorphic at a point when it is so as a map into the surface. -/
theorem mdifferentiableAt_of_comp (h : IsPiece ι e) (C : ComplexStructure W.surface) {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] {f : X → A.surface.carrier} {x : X}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M' := C.Curve) (ι ∘ f) x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M' := (h.restrictStructure C).Curve) f x := by
  have : Nonempty (h.restrictStructure C).Curve := ⟨f x⟩
  have : Nonempty A.surface.carrier := ⟨f x⟩
  have hd := (StableMappingClass.Moduli.mdifferentiableOn_invFun (h.mdifferentiable C)
    h.isOpenEmbedding (ι (f x)) (mem_range_self _)).mdifferentiableAt
      (h.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self _))
  exact (MDifferentiableAt.comp (M' := C.Curve) (M'' := (h.restrictStructure C).Curve)
    (g := invFun ι) (f := ι ∘ f) x hd hf).congr_of_eventuallyEq
    (.of_forall fun y => (leftInverse_invFun h.isOpenEmbedding.injective (f y)).symm)

end IsPiece

variable {A' W' : MarkedSurface} {p q : A.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : A.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : A.surface.carrier))}
  {g' : Module.RaySpace (TangentSpace (𝓡 2) (e p : W.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (e q : W.surface.carrier))}
  {ι' : A'.surface.carrier → W'.surface.carrier} {e' : A'.points → W'.points}

namespace IsPieceGlueing

variable {hι : IsPiece ι e} {hι' : IsPiece ι' e'} {G : A.Glueing p q g A'}
  {G₂ : W.Glueing (e p) (e q) g' W'}

/-- **A curve adapted to the glueing restricts** to one adapted to the glueing of the part. -/
theorem isAdapted_restrictCurve (h : IsPieceGlueing hι hι' G G₂)
    (hj : ∀ i, c.point (Sum.inr i) ∈ range ι ↔ i ∈ range j) (hc : c.IsAdapted g') :
    (hι.restrictCurve c j hj).IsAdapted g := fun v hv v' hv' hg => by
  obtain ⟨r, hr, he⟩ := hc v hv v' hv' ((h.glueingMap_eq _).trans hg)
  refine ⟨r, hr, ?_⟩
  have e₁ := hι.mfderiv_comp (c.coord (Sum.inl (e p))) p
  have e₂ := hι.mfderiv_comp (c.coord (Sum.inl (e q))) q
  rw [← hι.coe_point] at e₁ e₂
  exact (congrArg₂ (· * ·) (congrArg (fun L : _ →L[ℝ] ℂ => L v) e₁)
    (congrArg (fun L : _ →L[ℝ] ℂ => L v') e₂)).trans he

/-- The further points of a plumbed curve in the part of the glued surface are those over the
further points in the part. -/
theorem point_mem_range_iff (h : IsPieceGlueing hι hι' G G₂) {t : ℝ} {c'' : PointedCurve W' n}
    (hc : PointedCurve.IsPlumbed G₂ c t c'')
    (hj : ∀ i, c.point (Sum.inr i) ∈ range ι ↔ i ∈ range j) (i : Fin n) :
    c''.point (Sum.inr i) ∈ range ι' ↔ i ∈ range j := by
  obtain ⟨-, δ, ρ, w, -, -, -, -, -, -, -, -, -, hpts⟩ := hc
  rw [← hj]
  refine ⟨?_, fun hi => h.mem_range_of_collapse _ (by rwa [(hpts i).2.1])⟩
  rintro ⟨y, hy⟩
  refine ⟨G.collapse y, ?_⟩
  rw [← h.collapse_map, hy, (hpts i).2.1]

/-- **A plumbed curve restricts** to a curve plumbed from the restriction. -/
theorem isPlumbed_restrictCurve (h : IsPieceGlueing hι hι' G G₂) {t : ℝ}
    {c'' : PointedCurve W' n} (hc : PointedCurve.IsPlumbed G₂ c t c'')
    (hj : ∀ i, c.point (Sum.inr i) ∈ range ι ↔ i ∈ range j) :
    PointedCurve.IsPlumbed G (hι.restrictCurve c j hj) t
      (hι'.restrictCurve c'' j (h.point_mem_range_iff hc hj)) := by
  have hj' := h.point_mem_range_iff hc hj
  obtain ⟨ht, δ, ρ, w, hρ, ⟨hδ, htp, htq, hdisj, hoth⟩, hhol, ⟨hbij, hwhol⟩, hwp, hwq, hslit,
    hseam, hmark, hpts⟩ := hc
  have hsub : ∀ a : A.points, closedBall (0 : ℂ) δ ⊆ (c.insertion.coord (Sum.inl (e a))).target →
      c.coordPreimage (Sum.inl (e a)) (closedBall 0 δ) ⊆ range ι := fun a ha =>
    hι.coordPreimage_subset_range a (convex_closedBall _ _).isPreconnected
      (mem_closedBall_self hδ.le) ha
  have htarget : ∀ a : A.points, closedBall (0 : ℂ) δ ⊆ (c.insertion.coord (Sum.inl (e a))).target →
      closedBall 0 δ ⊆ ((hι.restrictCurve c j hj).insertion.coord (Sum.inl a)).target := by
    intro a ha z hz
    obtain ⟨x, hx⟩ := Set.mem_of_subset_of_mem (hsub a ha)
      (show ((c.insertion.coord (Sum.inl (e a))).symm z : W.surface.carrier) ∈
          c.coordPreimage (Sum.inl (e a)) (closedBall 0 δ) from
        ⟨(c.insertion.coord _).map_target (ha hz), by
          show c.insertion.coord _ ((c.insertion.coord _).symm z) ∈ closedBall 0 δ
          rwa [(c.insertion.coord _).right_inv (ha hz)]⟩)
    exact ⟨ha hz, ⟨x, trivial, hx⟩⟩
  have hcoll : ∀ y, ι (G.collapse y) = G₂.collapse (ι' y) := fun y => (h.collapse_map y).symm
  have hpre : ∀ (a : A.points) (U : Set ℂ) y,
      G.collapse y ∈ (hι.restrictCurve c j hj).coordPreimage (Sum.inl a) U ↔
        G₂.collapse (ι' y) ∈ c.coordPreimage (Sum.inl (e a)) U := by
    intro a U y
    rw [hι.coordPreimage_restrictCurve, mem_preimage, hcoll]
    rfl
  have hcoord : ∀ (a : A.points) y,
      (hι.restrictCurve c j hj).coord (Sum.inl a) (G.collapse y) =
        c.coord (Sum.inl (e a)) (G₂.collapse (ι' y)) := fun a y =>
    congrArg (c.coord (Sum.inl (e a))) (hcoll y)
  refine ⟨ht, δ, ρ, w ∘ ι', hρ, ⟨hδ, htarget p htp, htarget q htq, ?_, fun i hip hiq => ?_⟩,
    fun y hy => ?_, ⟨?_, ?_⟩, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun v hv => ?_,
    fun y x hyx => ?_, fun l => ?_⟩
  · rw [hι.coordPreimage_restrictCurve, hι.coordPreimage_restrictCurve]
    exact hdisj.preimage ι
  · rw [hι.coordPreimage_restrictCurve, hι.coordPreimage_restrictCurve, ← preimage_union,
      mem_preimage, hι.map_point hj]
    exact hoth _ (fun he => hip ((hι.injective_points.sumMap j.injective) he))
      fun he => hiq ((hι.injective_points.sumMap j.injective) he)
  · refine hι.mdifferentiableAt_of_comp c.complexStructure ?_
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ (Filter.Eventually.of_forall hcoll)
    refine MDifferentiableAt.comp (M := (hι'.restrictStructure c''.complexStructure).Curve)
      (M' := c''.complexStructure.Curve) (M'' := c.complexStructure.Curve) y (hhol _ ?_)
      (hι'.mdifferentiable c''.complexStructure y)
    rintro (hp' | hq')
    · exact hy (Or.inl ((hpre p _ y).2 hp'))
    · exact hy (Or.inr ((hpre q _ y).2 hq'))
  · refine ⟨fun y hy => hbij.1 ?_, fun y hy y' hy' he => hι'.isOpenEmbedding.injective
      (hbij.2.1 ?_ ?_ he), fun z hz => ?_⟩
    · exact hy.imp (hpre p _ y).1 (hpre q _ y).1
    · exact hy.imp (hpre p _ y).1 (hpre q _ y).1
    · exact hy'.imp (hpre p _ y').1 (hpre q _ y').1
    · obtain ⟨x, hx, rfl⟩ := hbij.2.2 hz
      obtain ⟨y, rfl⟩ := h.mem_range_of_collapse x (hx.elim
        (fun hx => hsub p htp ⟨hx.1, ball_subset_closedBall hx.2⟩)
        fun hx => hsub q htq ⟨hx.1, ball_subset_closedBall hx.2⟩)
      exact ⟨y, hx.imp (hpre p _ y).2 (hpre q _ y).2, rfl⟩
  · refine fun y hy => hι'.isHolomorphicOn_comp hwhol y ?_
    exact hy.imp (hpre p _ y).1 (hpre q _ y).1
  · exact (hwp _ ((hpre p _ y).1 hy)).trans (hcoord p y).symm
  · exact (hwq _ ((hpre q _ y).1 hy)).trans (congrArg (fun z => (t : ℂ) / z) (hcoord q y).symm)
  · have hy' : ι' y ∉ range G₂.seam := fun hs => hy ((h.mem_range_seam_iff y).1 hs)
    refine ⟨fun hp' => ?_, fun hq' => ?_⟩
    · rw [hcoord]
      exact (hslit _ hy').1 ((hpre p _ y).1 hp')
    · rw [hcoord]
      exact (hslit _ hy').2 ((hpre q _ y).1 hq')
  · have hs := hseam v hv
    have hd := hι.mfderiv_comp (c.coord (Sum.inl (e p))) p
    rw [← hι.coe_point] at hd
    rw [show G₂.seam (rayOfNeZero ℝ v hv) = ι' (G.seam (rayOfNeZero ℝ v hv)) from
      h.seam_eq _] at hs
    refine Eq.mp (congrArg (fun z => w _ * conj z ∈ Complex.slitPlane) ?_) hs
    exact (congrArg (fun L : _ →L[ℝ] ℂ => L v) hd).symm
  · have hyx' : G₂.collapse (e' y) = (e x : W.surface.carrier) := by
      rw [hι'.coe_point, h.collapse_map, hyx, hι.coe_point]
    have hev := hmark (e' y) (e x) hyx'
    rw [hι'.coe_point] at hev
    exact (hev.comp_tendsto (hι'.isOpenEmbedding.continuous.tendsto _)).trans
      (.of_forall fun z => (hcoord x z).symm)
  · obtain ⟨hns, hcl, hco⟩ := hpts (j l)
    have hmap : ι' ((hι'.restrictCurve c'' j hj').point (Sum.inr l)) =
        c''.point (Sum.inr (j l)) := hι'.map_point hj' (.inr l)
    refine ⟨fun hs => hns ?_, hι.isOpenEmbedding.injective ?_, ?_⟩
    · rw [← hmap]
      exact (h.mem_range_seam_iff _).2 hs
    · rw [hcoll, hmap, hcl]
      exact (hι.map_point hj (.inr l)).symm
    · rw [← hmap] at hco
      exact (hco.comp_tendsto (hι'.isOpenEmbedding.continuous.tendsto _)).trans
        (.of_forall fun z => (congrArg (c.coord (Sum.inr (j l))) (hcoll z)).symm)

end IsPieceGlueing

end FarTopology.ConformalBlocks

end
