/-
The ball with one coupon as a decorated cobordism.
-/
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.CGP.GraphMeridian
import Canon.Lemmas.Published5.CouponBall.Disc
import Canon.Lemmas.Published5.CouponBall.SideClass

/-!
# The decorated cobordism of a coupon in the ball

The ribbon graph of one coupon with legs to the marked points of a standard sphere, with the class
of its complement that extends the class of the sphere and the weight `0`, is a decorated cobordism
from the empty surface to the standard sphere, provided one of the colours is projective.

## Main definitions and results

* `Published5.CouponModel.ballClass`: the class.
* `Published5.CouponModel.cobordism`: the decorated cobordism.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Set CGP CGP.DecoratedSurface CGP.UnitBall Filter

noncomputable section

namespace Published5.CouponModel

variable {r : ℕ} [NeZero r] (B : UnitBall.Model) (U : List (WeightModuleB r × Bool))
  (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1)
  (h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0)
  (f : 𝟙_ (WeightModuleB r) ⟶ tensorList (U.map fun u => if u.2 then u.1 else u.1ᘁ))

omit [NeZero r] in
/-- The outgoing end is the unit sphere. -/
theorem ι_outEnd (x : (ClosedOrientedManifold.sphere 2).carrier) :
    B.ι (B.W.outEnd x) = spherePoint 0 1 x :=
  (B.ι_outEnd x).trans (by simp [spherePoint])

/-- The points of the graph. -/
theorem mem_support_graph_iff (w : B.W.carrier) :
    w ∈ (graph B U d hd h0 f).support ↔ B.ι w ∈ graphSet U.length :=
  mem_support_iff B.isSpaceModel.2.1 (ι_outEnd B) (image_figure_graph B U d hd h0 f) w

/-- The complement of the graph, mapped to space. -/
def complementMap : C(↥((graph B U d hd h0 f).support)ᶜ, ℝ × ℝ × ℝ) :=
  ⟨fun w => B.ι w.1, B.isSpaceModel.1.continuous.comp continuous_subtype_val⟩

/-- The complement of the graph lies in the ball without the coupon and the legs. -/
theorem complementMap_mem (w : ↥((graph B U d hd h0 f).support)ᶜ) :
    radius (complementMap B U d hd h0 f w) ≤ 1 ∧
      complementMap B U d hd h0 f w ∉ graphSet U.length := by
  refine ⟨?_, fun h => w.2 ((mem_support_graph_iff B U d hd h0 f w.1).2 h)⟩
  have h : B.ι w.1 ∈ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} := by
    rw [← B.isSpaceModel.2.2.1]
    exact mem_range_self _
  exact Real.sqrt_le_one.2 h

/-- The base points of the graph are at most one. -/
theorem subsingleton_basePoints : (graph B U d hd h0 f).basePoints.Subsingleton := by
  have key : ∀ y ∈ (graph B U d hd h0 f).basePoints,
      (y : B.W.carrier) = B.W.outEnd bottomPole := by
    rintro y (⟨x, -, -⟩ | ⟨x, ⟨i, hi⟩, hx⟩)
    · exact isEmptyElim x
    · rw [← hx, ← hi]
      rfl
  intro y hy y' hy'
  exact Subtype.ext ((key y hy).trans (key y' hy').symm)

/-- The class of the ball with one coupon. -/
def ballClass : relativeCohomology ℤ ↥((graph B U d hd h0 f).support)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (graph B U d hd h0 f).basePoints 1 :=
  sideClass (complementMap B U d hd h0 f) (complementMap_mem B U d hd h0 f) _
    (subsingleton_basePoints B U d hd h0 f) fun k => if U[k].2 then -d k else d k

/-- The sphere without the marked points, as a part of the complement of the graph. -/
def outEndMap : C(↥(MarkedPoint.pt '' (standardSphere U d hd h0).marks)ᶜ,
    ↥((graph B U d hd h0 f).support)ᶜ) :=
  ⟨fun x => ⟨B.W.outEnd x.1, fun h => x.2 (by
    obtain ⟨k, hk⟩ := (spherePoint_mem_graphSet_iff (by norm_num) x.1).1
      (ι_outEnd B x.1 ▸ (mem_support_graph_iff B U d hd h0 f _).1 h)
    rw [hk]
    exact IsStandardSphere.point_mem U d hd k)⟩,
    (B.W.outEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The base point of the sphere goes to the base point of the complement of the graph. -/
theorem mapsTo_outEndMap : MapsTo (outEndMap B U d hd h0 f)
    (Subtype.val ⁻¹' range (standardSphere U d hd h0).base) (graph B U d hd h0 f).basePoints :=
  fun x hx => Or.inr ⟨x.1, hx, rfl⟩

/-- The restriction of the class to the sphere is the class of the standard sphere. -/
theorem map_ballClass : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (outEndMap B U d hd h0 f) (mapsTo_outEndMap B U d hd h0 f) (ballClass B U d hd h0 f) =
      (standardSphere U d hd h0).cohomologyClass :=
  map_sideClass _ _ (IsStandardSphere.point_mem U d hd) (outEndMap B U d hd h0 f)
    (fun x => ι_outEnd B x.1) _ (subsingleton_preimage_range_const bottomPole) _ _

/-- The boundary of the disc around a leg gives a loop of the complement of the graph. -/
theorem exists_meridianLoop (k : Fin U.length) :
    ∃ (y : ↥((graph B U d hd h0 f).support)ᶜ) (γ : Path y y), ∀ t : unitInterval,
      (γ t : B.W.carrier) = chart U.length B
        (1 / 2 - outward U[k].2 * Real.sin (2 * Real.pi * t) / 2,
          place U.length k + Real.cos (2 * Real.pi * t) / 2 / (U.length + 3), 3 / 4) := by
  have hmem : ∀ θ : ℝ, chart U.length B (1 / 2 - outward U[k].2 * Real.sin θ / 2,
      place U.length k + Real.cos θ / 2 / (U.length + 3), 3 / 4) ∉
        (graph B U d hd h0 f).support := fun θ => by
    have hn : ∀ x y : ℝ, (x, y, (3 / 4 : ℝ)) ∈ nhd := fun x y => by norm_num [nhd]
    refine (graph B U d hd h0 f).chart_notMem_support nonempty_nhd (hn _ _) fun h => ?_
    rw [← discPoint_eq] at h
    obtain ⟨-, -, -, h1, -⟩ := isMeridianDisc_diagram (weight U.length) (weight_pos U.length) U f k
    obtain ⟨h2, h3⟩ := h1 _ _ (Real.cos_sq_add_sin_sq θ).le h
    have := Real.cos_sq_add_sin_sq θ
    rw [h2, h3] at this
    norm_num at this
  refine ⟨⟨_, hmem 0⟩, ⟨⟨fun t => ⟨_, hmem (2 * Real.pi * t)⟩, ?_⟩, ?_, ?_⟩, fun t => rfl⟩
  · refine Continuous.subtype_mk ?_ _
    refine ((graph B U d hd h0 f).contMDiffOn_chart nonempty_nhd).continuousOn.comp_continuous
      (by fun_prop) fun t => by norm_num [graph, nhd]
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)

/-- **The value of the class on the boundary of the disc around a leg.** -/
theorem evalLoop_ballClass (k : Fin U.length) {y : ↥((graph B U d hd h0 f).support)ᶜ}
    (γ : Path y y) (hγ : ∀ t : unitInterval, (γ t : B.W.carrier) = chart U.length B
      (1 / 2 - outward U[k].2 * Real.sin (2 * Real.pi * t) / 2,
        place U.length k + Real.cos (2 * Real.pi * t) / 2 / (U.length + 3), 3 / 4)) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
      (ballClass B U d hd h0 f) = -d k := by
  let q : ℝ → ℝ × ℝ := fun θ => (1 / 2 - outward U[k].2 * Real.sin θ / 2,
    place U.length k + Real.cos θ / 2 / (U.length + 3))
  have hq : Continuous fun t : unitInterval => direction U.length (q (2 * Real.pi * t)) :=
    (contMDiff_direction U.length).continuous.comp (by fun_prop)
  have hι : ∀ t : unitInterval, B.ι (γ t).1 =
      spherePoint 0 (3 / 4) (direction U.length (q (2 * Real.pi * t))) := fun t => by
    rw [hγ, ι_chart _ B (by norm_num [nhd])]
    rfl
  -- the loop runs under the sphere without the marked points
  have hne : ∀ t : unitInterval, ¬ ∃ j : Fin U.length,
      direction U.length (q (2 * Real.pi * t)) = IsStandardSphere.point U.length j := fun t h =>
    (γ t).2 ((mem_support_graph_iff B U d hd h0 f _).2
      (hι t ▸ (spherePoint_mem_graphSet_iff (by norm_num) _).2 h))
  have hne' : ∀ t : unitInterval, direction U.length (q (2 * Real.pi * t)) ∉
      MarkedPoint.pt '' (standardSphere U d hd h0).marks := fun t => by
    rintro ⟨_, ⟨j, rfl⟩, h⟩
    exact hne t ⟨j, h.symm⟩
  let y₀ : ↥(MarkedPoint.pt '' (standardSphere U d hd h0).marks)ᶜ := ⟨_, hne' 0⟩
  let δ : Path y₀ y₀ :=
    ⟨⟨fun t => ⟨_, hne' t⟩, hq.subtype_mk _⟩, rfl,
      Subtype.ext (congrArg (direction U.length) (by simp [q]))⟩
  -- the loop moves along rays to the sphere
  have hb : ∀ p : unitInterval × unitInterval, (3 + (p.1 : ℝ)) / 4 ∈ Ioc (1 / 2 : ℝ) 1 := fun p =>
    ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
  have hball : ∀ p : unitInterval × unitInterval, B.ι (B.σ (spherePoint 0 ((3 + (p.1 : ℝ)) / 4)
      (direction U.length (q (2 * Real.pi * p.2))))) = spherePoint 0 ((3 + (p.1 : ℝ)) / 4)
        (direction U.length (q (2 * Real.pi * p.2))) := fun p => B.ι_σ (by
    rw [sq_spherePoint]
    exact pow_le_one₀ (by linarith [(hb p).1]) (hb p).2)
  let K : C(unitInterval × unitInterval, ↥((graph B U d hd h0 f).support)ᶜ) :=
    ⟨fun p => ⟨B.σ (spherePoint 0 ((3 + (p.1 : ℝ)) / 4)
      (direction U.length (q (2 * Real.pi * p.2)))), fun h => hne p.2
        ((spherePoint_mem_graphSet_iff (hb p) _).1
          (hball p ▸ (mem_support_graph_iff B U d hd h0 f _).1 h))⟩, by
      refine Continuous.subtype_mk ?_ _
      rw [(B.isSpaceModel.1.continuous.isClosedEmbedding
        B.isSpaceModel.2.1).isInducing.continuous_iff]
      refine (continuous_congr hball).2 ?_
      have hx : ∀ i, Continuous fun p : unitInterval × unitInterval =>
          (direction U.length (q (2 * Real.pi * p.2))).1 i := fun i =>
        (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp (hq.comp continuous_snd))
      have hr : Continuous fun p : unitInterval × unitInterval => (3 + (p.1 : ℝ)) / 4 := by
        fun_prop
      exact (continuous_const.add (hr.mul (hx 0))).prodMk ((hr.mul (hx 1)).prodMk (hr.mul (hx 2)))⟩
  refine (relativeCohomology.evalLoop_eq_of_freeHomotopy (R := ℤ)
    (graph B U d hd h0 f).basePoints K (fun τ => Subtype.ext (by simp [K, q])) γ
    (δ.map (outEndMap B U d hd h0 f).continuous) (fun t => ?_) (fun t => ?_)
    (ballClass B U d hd h0 f)).trans ?_
  · refine Subtype.ext ((hγ t).trans ?_)
    change B.σ (spherePoint 0 (3 / 4) _) = B.σ (spherePoint 0 ((3 + 0) / 4) _)
    rw [add_zero]
  · refine Subtype.ext (Eq.trans ?_ (show B.σ (spherePoint 0 1 (direction U.length
      (q (2 * Real.pi * t)))) = B.σ (spherePoint 0 ((3 + 1) / 4) _) by norm_num))
    rw [← ι_outEnd, B.σ_ι]
    rfl
  · refine (relativeCohomology.evalLoop_map _ (mapsTo_outEndMap B U d hd h0 f) δ _).symm.trans ?_
    rw [map_ballClass]
    have hP : ∀ x ∈ MarkedPoint.pt '' (standardSphere U d hd h0).marks,
        ∃ j, x = IsStandardSphere.point U.length j := by
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, rfl⟩
    cases hk : U[k].2
    · have h1 := IsStandardSphere.evalLoop_sphereClass U d hd h0 k (γ := δ.symm)
        (isPositiveLoopAround_direction U.length k hP (IsStandardSphere.point_mem U d hd k) _
          fun t => by
            have h2 : 2 * Real.pi * (1 - (t : ℝ)) = 2 * Real.pi - 2 * Real.pi * t := by ring
            refine congrArg (direction U.length) (?_ : q (2 * Real.pi * (1 - (t : ℝ))) = _)
            simp only [q, h2, Real.sin_two_pi_sub, Real.cos_two_pi_sub, hk, outward]
            norm_num)
      rw [hk, if_neg Bool.false_ne_true] at h1
      exact neg_eq_iff_eq_neg.1 ((relativeCohomology.evalLoop_symm _ δ _).symm.trans h1)
    · have h1 := IsStandardSphere.evalLoop_sphereClass U d hd h0 k (γ := δ)
        (isPositiveLoopAround_direction U.length k hP (IsStandardSphere.point_mem U d hd k) _
          fun t => by
            refine congrArg (direction U.length) (?_ : q (2 * Real.pi * t) = _)
            simp only [q, hk, outward]
            norm_num)
      rw [hk, if_pos rfl] at h1
      exact h1

/-- **The ball with one coupon** coloured by `f` as a decorated cobordism, when one of the colours
of the legs is projective. -/
def cobordism (hp : ∃ k : Fin U.length, Projective U[k].1) :
    DecoratedCobordism (DecoratedSurface.empty r) (standardSphere U d hd h0) where
  toBordismB := B.W
  graph := graph B U d hd h0 f
  cohomologyClass := ballClass B U d hd h0 f
  restrict_in :=
    ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩, fun x _ => isEmptyElim x.1,
      fun x => isEmptyElim x.1, (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
  restrict_out := ⟨outEndMap B U d hd h0 f, mapsTo_outEndMap B U d hd h0 f, fun _ => rfl,
    map_ballClass B U d hd h0 f⟩
  compatible k := by
    obtain ⟨y, γ, hγ⟩ := exists_meridianLoop B U d hd h0 f k
    refine ⟨nonempty_nhd, _, _, _, y, γ,
      isMeridianDisc_diagram (weight U.length) (weight_pos U.length) U f k, fun a b _ => ?_,
      fun t => (hγ t).trans (congrArg _ (discPoint_eq _ _ _ _ _).symm), ?_⟩
    · rw [discPoint_eq]
      norm_num [graph, nhd]
    · rw [evalLoop_ballClass B U d hd h0 f k γ hγ, neg_neg]
      exact hd k
  weight := 0
  admissible x _ := by
    obtain ⟨k, hk⟩ := hp
    have : PreconnectedSpace B.W.carrier := by
      refine ⟨(B.isSpaceModel.1.continuous.isClosedEmbedding
        B.isSpaceModel.2.1).isInducing.isPreconnected_image.1 ?_⟩
      rw [image_univ, B.isSpaceModel.2.2.1]
      refine Convex.isPreconnected ?_
      intro p hp q hq a b ha hb hab
      obtain rfl : b = 1 - a := by linarith
      have hp' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 := hp
      have hq' : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1 := hq
      change (a * p.1 + (1 - a) * q.1) ^ 2 + (a * p.2.1 + (1 - a) * q.2.1) ^ 2 +
        (a * p.2.2 + (1 - a) * q.2.2) ^ 2 ≤ 1
      nlinarith [mul_nonneg ha (sub_nonneg.2 hp'), mul_nonneg hb (sub_nonneg.2 hq'),
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.1 - q.1)),
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.2.1 - q.2.1)),
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.2.2 - q.2.2))]
    refine Or.inr ⟨nonempty_nhd, k, 1 / 2, by norm_num, ?_, hk⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial

end Published5.CouponModel
