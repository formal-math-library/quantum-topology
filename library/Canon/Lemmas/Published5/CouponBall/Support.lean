/-
The points of the graph of a coupon in the ball.
-/
import Canon.Lemmas.Published5.CouponBall.Figure

/-!
# The points of a coupon with legs

The points of a ribbon graph in a bordism are the points of its figure and the marked points of the
two ends.  In a ball whose figure in space is a coupon with straight legs they are the points of the
coupon and of the legs.

## Main definitions and results

* `CGP.CobordismGraph.support_eq`: the points of a ribbon graph.
* `Published5.CouponModel.graphSet n`: the coupon with `n` legs, as a set of points of space.
* `Published5.CouponModel.mem_support_iff`: the points of a graph with this figure.
-/

open scoped Manifold ContDiff Topology
open BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory MonoidalCategory Set CGP
  CGP.DecoratedSurface CGP.UnitBall Filter

noncomputable section

/-- The points of a ribbon graph in a bordism are the points of its figure and the marked points of
the two ends. -/
theorem CGP.CobordismGraph.support_eq {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}
    {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W) :
    T.support = Sigma.fst '' T.figure.1 ∪ (⋃ w ∈ T.figure.2, range w.1) ∪
      W.inEnd '' (MarkedPoint.pt '' S.marks) ∪ W.outEnd '' (MarkedPoint.pt '' S'.marks) := by
  have hfig1 : T.figure.1 = ⋃ h, (ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1 :=
    (Prod.fst_iSup _).trans (Set.iSup_eq_iUnion _)
  have hfig2 : T.figure.2 = ⋃ h, (ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).2 :=
    (Prod.snd_iSup _).trans (Set.iSup_eq_iUnion _)
  refine congrArg (· ∪ _) (congrArg (· ∪ _) (Set.ext fun x => ?_))
  constructor
  · intro hx
    obtain ⟨h, q, ⟨hq | hq, hc⟩, rfl⟩ := mem_iUnion.1 hx
    · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hq
      refine Or.inl ?_
      rw [hfig1]
      exact ⟨_, mem_iUnion.2 ⟨h, _, ⟨⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hc⟩, rfl⟩, rfl⟩
    · obtain ⟨c, q, hq', rfl⟩ := mem_iUnion.1 hq
      refine Or.inr (mem_iUnion₂.2 ⟨(T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c),
        Arrow.mk (T.diagram.colouring.coupon c)), ?_, ⟨q, hq'⟩, rfl⟩)
      rw [hfig2]
      exact mem_iUnion.2 ⟨h, _, ⟨c, rfl⟩, rfl⟩
  · rintro (⟨z, hz, rfl⟩ | hx)
    · rw [hfig1] at hz
      obtain ⟨h, _, ⟨⟨ρ, s, hs, a, -, b, -, c, rfl⟩, hc⟩, rfl⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨h, _, ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩), hc⟩, rfl⟩
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
      rw [hfig2] at hw
      obtain ⟨h, _, ⟨c, rfl⟩, rfl⟩ := mem_iUnion.1 hw
      exact mem_iUnion.2 ⟨h, _, ⟨Or.inr (mem_iUnion.2 ⟨c, q, q.2, rfl⟩),
        T.diagram.plaque_mem_openCube c q q.2⟩, rfl⟩

namespace Published5.CouponModel

variable {r : ℕ} [NeZero r]

/-- The part of the great circle `y = 0` of the sphere over which a coupon with `n` legs lies. -/
def arc (n : ℕ) : Set (ClosedOrientedManifold.sphere 2).carrier :=
  (fun y => direction n (1 / 2, y)) '' Icc (1 / (n + 3)) ((n + 2) / (n + 3))

/-- The points of space on a coupon with `n` straight legs. -/
def graphSet (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ ρ ∈ Icc (1 / 4 : ℝ) (1 / 2), ∃ x ∈ arc n, p = spherePoint 0 ρ x} ∪
  {p | ∃ k : Fin n, ∃ ρ ∈ Icc (1 / 2 : ℝ) 1, p = spherePoint 0 ρ (IsStandardSphere.point n k)}

variable {U : List (WeightModuleB r × Bool)}
  {d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1}
  {h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0}
  {W : BordismB (DecoratedSurface.empty r).surface (standardSphere U d hd h0).surface}
  {T : CobordismGraph (S := DecoratedSurface.empty r) (S' := standardSphere U d hd h0) W}
  {ι : W.carrier → ℝ × ℝ × ℝ} {f : Arrow (WeightModuleB r)}

/-- The points of a graph whose figure in space is a coupon with straight legs. -/
theorem mem_support_iff (hι : Function.Injective ι) (hout : ∀ x, ι (W.outEnd x) = spherePoint 0 1 x)
    (hfig : T.figure.image ι = spaceFigure U f) (w : W.carrier) :
    w ∈ T.support ↔ ι w ∈ graphSet U.length := by
  have hn : (0 : ℝ) < U.length + 1 := by positivity
  rw [T.support_eq]
  constructor
  · rintro (((⟨z, hz, rfl⟩ | hw) | ⟨x, -, rfl⟩) | ⟨x, ⟨m, ⟨k, rfl⟩, rfl⟩, rfl⟩)
    · have h : (ι z.1, _) ∈ (T.figure.image ι).1 := ⟨z, hz, rfl⟩
      rw [hfig] at h
      obtain ⟨k, ρ, hρ, a, -, b, -, c, h⟩ := mem_iUnion.1 h
      exact Or.inr ⟨k, ρ, ⟨hρ.1, hρ.2.le⟩, congrArg Prod.fst h⟩
    · obtain ⟨z, hz, q, rfl⟩ := mem_iUnion₂.1 hw
      have h : (ι ∘ z.1, z.2) ∈ (T.figure.image ι).2 := ⟨z, hz, rfl⟩
      rw [hfig] at h
      have h' := congrFun (congrArg Prod.fst h) q
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
      refine Or.inl ⟨_, ⟨by linarith, by linarith⟩, _, ⟨_, ⟨?_, ?_⟩, rfl⟩, h'⟩
      · exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      · exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    · exact isEmptyElim x
    · exact Or.inr ⟨k, 1, by norm_num, hout _⟩
  · rintro (⟨ρ, hρ, _, ⟨y, hy, rfl⟩, h⟩ | ⟨k, ρ, hρ, h⟩)
    · have hz : (unitSquare.domRestrict fun q => spherePoint 0 ((1 + q.2) / 4)
          (direction U.length (1 / 2, ((U.length + 1) * q.1 + 1) / (U.length + 3))), f) ∈
            (T.figure.image ι).2 := by
        rw [hfig]
        exact rfl
      obtain ⟨z, hz, hzf⟩ := hz
      have h3 : (0 : ℝ) < U.length + 3 := by positivity
      have hy1 := (div_le_iff₀ h3).1 hy.1
      have hy2 := (le_div_iff₀ h3).1 hy.2
      have hq : (((y * (U.length + 3) - 1) / (U.length + 1), 4 * ρ - 1) : ℝ × ℝ) ∈ unitSquare :=
        ⟨⟨div_nonneg (by linarith) hn.le, (div_le_one hn).2 (by linarith)⟩,
          by linarith [hρ.1], by linarith [hρ.2]⟩
      refine Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨z, hz, ⟨_, hq⟩, hι ?_⟩)))
      refine (congrFun (congrArg Prod.fst hzf) ⟨_, hq⟩).trans (Eq.trans ?_ h.symm)
      simp only [Set.domRestrict]
      congr 3
      · ring
      · field_simp
        ring
    · rcases eq_or_lt_of_le hρ.2 with rfl | h1
      · exact Or.inr ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, hι ((hout _).trans h.symm)⟩
      · have hz : (spherePoint 0 ρ (IsStandardSphere.point U.length k),
            ((1 : ℝ) * outward U[k].2) • spherePoint 0 1 (IsStandardSphere.point U.length k),
            (1 : ℝ) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
              (0 : ℝ) • spherePoint 0 1 (IsStandardSphere.point U.length k), U[k].1) ∈
            (T.figure.image ι).1 := by
          rw [hfig]
          exact mem_iUnion.2 ⟨k, ρ, ⟨hρ.1, h1⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
        obtain ⟨z, hz, hzf⟩ := hz
        exact Or.inl (Or.inl (Or.inl ⟨z, hz, hι ((congrArg Prod.fst hzf).trans h.symm)⟩))

end Published5.CouponModel
