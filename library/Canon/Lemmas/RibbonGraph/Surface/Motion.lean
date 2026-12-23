/-
Fragmentation of a motion of a ribbon diagram over a surface into motions inside balls.
-/
import Canon.Lemmas.RibbonGraph.Surface.MotionStep
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Motions of diagrams

A smooth motion `F t`, `t ∈ [0, 1]`, of a ribbon diagram `S` over a surface, defined near the
diagram, fixed near its bottom and top, and moving it through diagrams, ends in a diagram
isomorphic to `S`. The isomorphisms of `RibbonGraphB.SurfaceDiagram.SpaceIsotopic` are made of
isotopies fixed outside a 3-ball, so the motion is cut into motions inside balls: near a time
`a`, finitely many bump functions supported where `F a` takes its values in one ball interpolate
between two times, and each of them is switched on in turn.

## Main statements

* `RibbonGraphB.exists_threeBall_mem_interior`: balls around the points of `V × (0, 1)`.
* `RibbonGraphB.SurfaceDiagram.exists_isomorphic_of_motion`: the fragmentation.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [T2Space M]

/-- Every point over an open subset of a Hausdorff surface at a height in `(0, 1)` lies inside a
3-ball over the closure of that subset at heights in `[0, 1]`. -/
theorem exists_threeBall_mem_interior {V : Opens M} {y : M × ℝ} (h₁ : y.1 ∈ V)
    (h₂ : y.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ K : Set (M × ℝ), Nonempty (K ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      K ⊆ closure (V : Set M) ×ˢ Icc (0 : ℝ) 1 ∧ y ∈ interior K := by
  set e := (chartAt (ℝ × ℝ) y.1).prod (OpenPartialHomeomorph.refl ℝ) with he
  have hy : y ∈ e.source := ⟨mem_chart_source _ _, mem_univ _⟩
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' ((V : Set M) ×ˢ Ioo (0 : ℝ) 1)) :=
    e.isOpen_inter_preimage_symm (V.isOpen.prod isOpen_Ioo)
  have hey : e y ∈ e.target ∩ e.symm ⁻¹' ((V : Set M) ×ˢ Ioo (0 : ℝ) 1) :=
    ⟨e.map_source hy, by rw [mem_preimage, e.left_inv hy]; exact ⟨h₁, h₂⟩⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hey)
  set D := Metric.closedBall (e y) r with hD
  set φ : ((ℝ × ℝ) × ℝ) ≃ₜ ℝ × ℝ × ℝ :=
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).toHomeomorph with hφ
  obtain ⟨b⟩ : IsThreeBall (φ '' D) :=
    isThreeBall_of_convex
      ((convex_closedBall (e y) r).linear_image
        (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).toLinearEquiv.toLinearMap)
      ((isCompact_closedBall _ _).image φ.continuous)
      (by
        rw [← φ.image_interior, interior_closedBall _ hr.ne']
        exact ⟨_, mem_image_of_mem _ (Metric.mem_ball_self hr)⟩)
  have hcont : ContinuousOn e.symm D := e.continuousOn_symm.mono fun x hx => (hsub hx).1
  have hinj : InjOn e.symm D := e.symm.injOn.mono fun x hx => (hsub hx).1
  have : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have e' : D ≃ₜ e.symm '' D :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn _ _ hinj)
      (hcont.domRestrict.subtype_mk _)
  refine ⟨e.symm '' D, ⟨e'.symm.trans ((φ.image D).trans b)⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨subset_closure (hsub hx).2.1, Ioo_subset_Icc_self (hsub hx).2.2⟩
  · have hopen : IsOpen (e.symm '' Metric.ball (e y) r) :=
      e.symm.isOpen_image_of_subset_source Metric.isOpen_ball
        fun x hx => (hsub (Metric.ball_subset_closedBall hx)).1
    exact interior_maximal (image_mono Metric.ball_subset_closedBall) hopen
      ⟨e y, Metric.mem_ball_self hr, e.left_inv hy⟩

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- Around every point of an open set of `M × ℝ` there is a smooth function with compact support
in it which is `1` near the point. -/
theorem exists_bump_space {O : Set (M × ℝ)} (hO : IsOpen O) {x : M × ℝ} (hx : x ∈ O) :
    ∃ f : M × ℝ → ℝ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f ∧
      IsCompact (tsupport f) ∧ tsupport f ⊆ O ∧ ∀ᶠ y in 𝓝 x, f y = 1 := by
  obtain ⟨g, -, hg⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) x).mem_iff.1 (hO.mem_nhds hx)
  exact ⟨g, g.contMDiff, g.hasCompactSupport, hg, g.eventuallyEq_one⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

omit [T2Space M] in
/-- A point of a diagram lies over `U` at a height in `(0, 1)`, or is a point of the bottom or of
the top. -/
theorem mem_inside_or_mem_face (S : SurfaceDiagram U A B) {x : M × ℝ} (hx : x ∈ S.support) :
    (x.1 ∈ U ∧ x.2 ∈ Ioo (0 : ℝ) 1) ∨
      ∃ top, ∃ a ∈ (if top then B else A).pts, x = (a.1.proj, level top) := by
  rcases hx with hx | hx
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
    by_cases h : ∀ e, S.graph.IsFree (r, e) → s ≠ level e
    · exact Or.inl (S.strand_mem r s hs h)
    · push Not at h
      obtain ⟨e, he, rfl⟩ := h
      obtain ⟨top, a, ha, -, -, h3, -⟩ := S.free_end (r, e) he
      exact Or.inr ⟨top, a, ha, h3⟩
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
    exact Or.inl (S.plaque_mem c q hq)

/-- **Fragmentation of a motion.** Let `F t` be a smooth family of maps of `M × ℝ` on an open set
`W` around the diagram `S`, with `F 0` the identity there, which is the identity near the points
of the bottom and top. Suppose that for `t ∈ [0, 1]` the map `F t` is injective on the points of
`S`, keeps the orientation there, keeps the coupons upward, and keeps the points over `U` at
heights in `(0, 1)` there. Then `S` is isomorphic to a diagram whose figure is its figure moved
by `F 1`. -/
theorem exists_isomorphic_of_motion (S : SurfaceDiagram U A B) {F : ℝ → M × ℝ → M × ℝ}
    {W : Set (M × ℝ)} (hW : IsOpen W) (hSW : S.support ⊆ W)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => F z.1 z.2) (univ ×ˢ W))
    (hF0 : ∀ x ∈ W, F 0 x = x)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (F t) S.support)
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, 0 < det3 (spaceMapDeriv (F t) x (1, 0, 0))
      (spaceMapDeriv (F t) x (0, 1, 0)) (spaceMapDeriv (F t) x (0, 0, 1)))
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
      0 < (spaceMapDeriv (F t) (S.plaque c q) (spaceDeriv (S.plaque c) q (0, 1))).2.2)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, x.1 ∈ U → x.2 ∈ Ioo (0 : ℝ) 1 →
      (F t x).1 ∈ U ∧ (F t x).2 ∈ Ioo (0 : ℝ) 1)
    (hface : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((a.1.proj, level top) : M × ℝ), ∀ t, F t x = x) :
    ∃ E : SurfaceDiagram U A B, S.SpaceIsotopic E ∧ E.figure = S.figure.mapSpace (F 1) := by
  classical
  set P : ℝ → Prop := fun t => ∃ E : SurfaceDiagram U A B,
    S.SpaceIsotopic E ∧ E.figure = S.figure.mapSpace (F t) with hP
  have hP0 : P 0 := ⟨S, Relation.EqvGen.refl _, by
    rw [S.mapSpace_figure_congr (Θ' := fun y => y) fun x hx =>
      (hW.eventually_mem (hSW hx)).mono hF0]
    exact (SurfaceFigure.mapSpace_id _).symm⟩
  -- near every time the property passes from one time to another
  have hlocal : ∀ a ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∀ b t : ℝ, |b - a| < η → |t - a| < η →
      P b → P t := by
    intro a ha
    -- the points that move, and a neighbourhood on which `F a` is injective
    set N₀ : Set (M × ℝ) := interior {x | ∀ t, F t x = x} with hN₀
    set C₀ : Set (M × ℝ) := S.support \ N₀ with hC₀
    have hC₀c : IsCompact C₀ := S.isCompact_support.diff isOpen_interior
    have hC₀in : ∀ x ∈ C₀, x.1 ∈ U ∧ x.2 ∈ Ioo (0 : ℝ) 1 := by
      rintro x ⟨hx, hxN⟩
      rcases S.mem_inside_or_mem_face hx with h | ⟨top, c, hc, rfl⟩
      · exact h
      · exact absurd (mem_interior_iff_mem_nhds.2 (hface top c hc)) hxN
    have hfix : ∀ x ∈ N₀, ∀ t, F t x = x := fun x hx => interior_subset (s := {x | ∀ t, F t x = x}) hx
    obtain ⟨Q₀, V₀, -, hV₀, hQ₀, hSV₀, hQV₀, hQ₀p⟩ := exists_injOn_isLocalDiffeomorphAt
      (G := F) (isOpen_univ.prod hW) hF (isCompact_singleton (x := a)) S.isCompact_support
      (prod_mono (subset_univ _) hSW) (fun p hp => by rw [hp]; exact hinj a ha)
      (fun p hp => by rw [hp]; exact hdet a ha)
    have haQ : a ∈ Q₀ := hQ₀ rfl
    have hV₀W : V₀ ⊆ W := fun x hx => (hQV₀ (show (a, x) ∈ Q₀ ×ˢ V₀ from ⟨haQ, hx⟩)).2
    have hFa : ContinuousOn (F a) V₀ :=
      hF.continuousOn.comp (Continuous.prodMk_right a).continuousOn
        fun x hx => ⟨mem_univ _, hV₀W hx⟩
    -- balls and bump functions around the points that move
    have hball : ∀ x : C₀, ∃ (K : Set (M × ℝ)) (f : M × ℝ → ℝ),
        Nonempty (K ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        K ⊆ closure (U : Set M) ×ˢ Icc (0 : ℝ) 1 ∧
        ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f ∧ IsCompact (tsupport f) ∧
        tsupport f ⊆ V₀ ∩ F a ⁻¹' interior K ∧ ∀ᶠ y in 𝓝 (x : M × ℝ), f y = 1 := by
      rintro ⟨x, hx⟩
      obtain ⟨hxU, hxI⟩ := hC₀in x hx
      obtain ⟨h1, h2⟩ := hin a ha x hx.1 hxU hxI
      obtain ⟨K, hK, hKU, hKx⟩ := exists_threeBall_mem_interior h1 h2
      obtain ⟨f, hf, hfc, hfO, hf1⟩ := exists_bump_space
        (hFa.isOpen_inter_preimage hV₀ isOpen_interior) (show x ∈ V₀ ∩ F a ⁻¹' interior K from
          ⟨hSV₀ hx.1, hKx⟩)
      exact ⟨K, f, hK, hKU, hf, hfc, hfO, hf1⟩
    choose K f hK hKU hf hfc hfO hf1 using hball
    obtain ⟨s, hs⟩ := hC₀c.elim_finite_subcover (fun x : C₀ => interior {y | f x y = 1})
      (fun _ => isOpen_interior)
      fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hf1 ⟨x, hx⟩)⟩
    set R := s.card with hR
    set j : Fin R → C₀ := fun r => (s.equivFin.symm r : C₀) with hj
    set g : ℕ → M × ℝ → ℝ := fun i => if h : i < R then f (j ⟨i, h⟩) else fun _ => 0 with hg
    set σ : ℕ → M × ℝ → ℝ := fun r x => 1 - ∏ i ∈ Finset.range r, (1 - g i x) with hσ
    have hgsm : ∀ i, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (g i) := by
      intro i
      simp only [hg]
      split_ifs
      · exact hf _
      · exact contMDiff_const
    have hσsm : ∀ r, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (σ r) := fun r =>
      contMDiff_const.sub (contMDiff_finsetProd fun i _ => contMDiff_const.sub (hgsm i))
    have hσ0 : ∀ x, σ 0 x = 0 := fun x => by simp [hσ]
    have hσsucc : ∀ r x, g r x = 0 → σ (r + 1) x = σ r x := fun r x h => by
      simp [hσ, Finset.prod_range_succ, h]
    have hσR : ∀ x ∈ ⋃ y ∈ s, interior {z | f y z = 1}, σ R x = 1 := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
      have h1 : g (s.equivFin ⟨y, hy⟩).1 x = 1 := by
        have hjy : j (s.equivFin ⟨y, hy⟩) = y := by simp [hj]
        have hgy : g (s.equivFin ⟨y, hy⟩).1 = f y := by
          rw [hg]
          simp only [dif_pos (show (s.equivFin ⟨y, hy⟩).1 < R from (s.equivFin ⟨y, hy⟩).2)]
          exact congrArg f hjy
        rw [hgy]
        exact interior_subset (s := {z | f y z = 1}) hxy
      simp only [hσ, sub_eq_self]
      exact Finset.prod_eq_zero (Finset.mem_range.2 (s.equivFin ⟨y, hy⟩).2) (by rw [h1, sub_self])
    -- the interpolating families
    set G : Fin R → (ℝ × ℝ × ℝ) → M × ℝ → M × ℝ := fun r p x =>
      F (a + p.1 + p.2.1 * (σ r x + p.2.2 * (σ (r + 1) x - σ r x))) x with hG
    have hGsm : ∀ r, ContMDiffOn (𝓘(ℝ, ℝ × ℝ × ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : (ℝ × ℝ × ℝ) × M × ℝ => G r z.1 z.2)
        (univ ×ˢ W) := by
      intro r
      have hT : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          (fun z : (ℝ × ℝ × ℝ) × M × ℝ =>
            a + z.1.1 + z.1.2.1 * (σ r z.2 + z.1.2.2 * (σ (r + 1) z.2 - σ r z.2))) := by
        have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
            (fun z : (ℝ × ℝ × ℝ) × M × ℝ => z.1.1) :=
          contDiff_fst.contMDiff.comp contMDiff_fst
        have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
            (fun z : (ℝ × ℝ × ℝ) × M × ℝ => z.1.2.1) :=
          (contDiff_fst.comp contDiff_snd).contMDiff.comp contMDiff_fst
        have h3 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
            (fun z : (ℝ × ℝ × ℝ) × M × ℝ => z.1.2.2) :=
          (contDiff_snd.comp contDiff_snd).contMDiff.comp contMDiff_fst
        exact (contMDiff_const.add h1).add (h2.mul (((hσsm r).comp contMDiff_snd).add
          (h3.mul (((hσsm (r + 1)).comp contMDiff_snd).sub ((hσsm r).comp contMDiff_snd)))))
      exact hF.comp (hT.prodMk contMDiff_snd).contMDiffOn fun z hz => ⟨mem_univ _, hz.2⟩
    set P₀ : Set (ℝ × ℝ × ℝ) := {0} ×ˢ ({0} ×ˢ Icc (0 : ℝ) 1) with hP₀
    have hP₀c : IsCompact P₀ :=
      isCompact_singleton.prod (isCompact_singleton.prod isCompact_Icc)
    have hG0 : ∀ r, ∀ p ∈ P₀, G r p = F a := by
      rintro r ⟨β, w, v⟩ hp
      obtain ⟨rfl, rfl, -⟩ : β = 0 ∧ w = 0 ∧ v ∈ Icc (0 : ℝ) 1 :=
        ⟨hp.1, hp.2.1, hp.2.2⟩
      funext x
      simp [hG]
    have hL : ∀ r : Fin R, tsupport (g r) = tsupport (f (j r)) := fun r => by
      simp [hg, r.2]
    set Kc : Set (M × ℝ) := S.support ∪ ⋃ r : Fin R, tsupport (f (j r)) with hKc
    have hKcc : IsCompact Kc := S.isCompact_support.union (isCompact_iUnion fun r => hfc _)
    have hKcV : Kc ⊆ V₀ := union_subset hSV₀ (iUnion_subset fun r x hx => (hfO _ hx).1)
    -- the parameters for which every family is admissible
    have hQ : ∀ r : Fin R, ∃ Q : Set (ℝ × ℝ × ℝ), IsOpen Q ∧ P₀ ⊆ Q ∧
        (∃ V : Set (M × ℝ), IsOpen V ∧ Kc ⊆ V ∧ V ⊆ W ∧ ∀ p ∈ Q, InjOn (G r p) V ∧ ∀ x ∈ V,
          (0 < det3 (spaceMapDeriv (G r p) x (1, 0, 0)) (spaceMapDeriv (G r p) x (0, 1, 0))
            (spaceMapDeriv (G r p) x (0, 0, 1))) ∧
          IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
            (G r p) x) ∧
        (∀ p ∈ Q, ∀ c, ∀ q ∈ unitSquare,
          0 < (spaceMapDeriv (G r p) (S.plaque c q) (spaceDeriv (S.plaque c) q (0, 1))).2.2) ∧
        (∀ p ∈ Q, ∀ x ∈ C₀, (G r p x).1 ∈ U ∧ (G r p x).2 ∈ Ioo (0 : ℝ) 1) ∧
        ∀ p ∈ Q, ∀ x ∈ tsupport (f (j r)), G r p x ∈ interior (K (j r)) := by
      intro r
      have hO := isOpen_univ.prod hW (s := (univ : Set (ℝ × ℝ × ℝ)))
      obtain ⟨Q₁, V, hQ₁, hV, hP₁, hKV, hQV, hQ₁p⟩ := exists_injOn_isLocalDiffeomorphAt
        (G := G r) hO (hGsm r) hP₀c hKcc (prod_mono (subset_univ _) (hKcV.trans hV₀W))
        (fun p hp => by rw [hG0 r p hp]; exact (hQ₀p a haQ).1.mono hKcV)
        (fun p hp x hx => by rw [hG0 r p hp]; exact ((hQ₀p a haQ).2 x (hKcV hx)).1)
      have h000 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ Q₁ := hP₁ ⟨rfl, rfl, le_rfl, zero_le_one⟩
      have hVW : V ⊆ W := fun x hx =>
        (hQV (show (((0 : ℝ), (0 : ℝ), (0 : ℝ)), x) ∈ Q₁ ×ˢ V from ⟨h000, hx⟩)).2
      have hupc : ∀ c, ∃ Q₂ : Set (ℝ × ℝ × ℝ), IsOpen Q₂ ∧ P₀ ⊆ Q₂ ∧ ∀ p ∈ Q₂, ∀ q ∈ unitSquare,
          0 < (spaceMapDeriv (G r p) (S.plaque c q) (spaceDeriv (S.plaque c) q (0, 1))).2.2 := by
        intro c
        set T : Set ((ℝ × ℝ × ℝ) × ℝ × ℝ) := {z | S.plaque c z.2 ∈ W ∧
          0 < (spaceMapDeriv (G r z.1) (S.plaque c z.2)
            (spaceDeriv (S.plaque c) z.2 (0, 1))).2.2} with hT
        have hWo : IsOpen {z : (ℝ × ℝ × ℝ) × ℝ × ℝ | S.plaque c z.2 ∈ W} :=
          hW.preimage ((S.contMDiff_plaque c).continuous.comp continuous_snd)
        have hTo : IsOpen T := isOpen_iff_mem_nhds.2 fun z hz =>
          Filter.inter_mem (hWo.mem_nhds hz.1)
            (eventually_height_spaceDeriv_pos hO (hGsm r) (S.contMDiff_plaque c)
              ⟨mem_univ _, hz.1⟩ hz.2)
        obtain ⟨Q₂, T₂, hQ₂, -, hP₂, hT₂, hQT⟩ := generalized_tube_lemma hP₀c
          (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare) hTo fun z hz => by
            refine ⟨hSW (Or.inr (mem_iUnion.2 ⟨c, z.2, hz.2, rfl⟩)), ?_⟩
            rw [hG0 r z.1 hz.1]
            exact hup a ha c z.2 hz.2
        exact ⟨Q₂, hQ₂, hP₂, fun p hp q hq =>
          (hQT (show (p, q) ∈ Q₂ ×ˢ T₂ from ⟨hp, hT₂ hq⟩)).2⟩
      choose Q₂ hQ₂ hP₂ hQ₂p using hupc
      have hcontG := (hGsm r).continuousOn
      obtain ⟨Q₃, T₃, hQ₃, -, hP₃, hT₃, hQT₃⟩ := generalized_tube_lemma hP₀c hC₀c
        (hcontG.isOpen_inter_preimage hO (U.isOpen.prod isOpen_Ioo (t := Ioo (0 : ℝ) 1)))
        fun z hz => ⟨⟨mem_univ _, hSW hz.2.1⟩, by
          show G r z.1 z.2 ∈ (U : Set M) ×ˢ Ioo (0 : ℝ) 1
          rw [hG0 r z.1 hz.1]
          exact hin a ha z.2 hz.2.1 (hC₀in _ hz.2).1 (hC₀in _ hz.2).2⟩
      obtain ⟨Q₄, T₄, hQ₄, -, hP₄, hT₄, hQT₄⟩ := generalized_tube_lemma hP₀c (hfc (j r))
        (hcontG.isOpen_inter_preimage hO (isOpen_interior (s := K (j r))))
        fun z hz => ⟨⟨mem_univ _, hV₀W (hfO _ hz.2).1⟩, by
          show G r z.1 z.2 ∈ interior (K (j r))
          rw [hG0 r z.1 hz.1]
          exact (hfO _ hz.2).2⟩
      refine ⟨(Q₁ ∩ ⋂ c, Q₂ c) ∩ (Q₃ ∩ Q₄),
        (hQ₁.inter (isOpen_iInter_of_finite hQ₂)).inter (hQ₃.inter hQ₄),
        subset_inter (subset_inter hP₁ (subset_iInter hP₂)) (subset_inter hP₃ hP₄),
        ⟨V, hV, hKV, hVW, fun p hp => hQ₁p p hp.1.1⟩,
        fun p hp c => hQ₂p c p (mem_iInter.1 hp.1.2 c), fun p hp x hx => ?_, fun p hp x hx => ?_⟩
      · exact (hQT₃ (show (p, x) ∈ Q₃ ×ˢ T₃ from ⟨hp.2.1, hT₃ hx⟩)).2
      · exact (hQT₄ (show (p, x) ∈ Q₄ ×ˢ T₄ from ⟨hp.2.2, hT₄ hx⟩)).2
    choose Q hQo hPQ hQV hQup hQin hQball using hQ
    obtain ⟨δ, hδ, hδQ⟩ := hP₀c.exists_thickening_subset_open (isOpen_iInter_of_finite hQo)
      (subset_iInter hPQ)
    refine ⟨δ / 2, half_pos hδ, fun b t hb ht hPb => ?_⟩
    have hmem : ∀ r : Fin R, ∀ v ∈ Icc (0 : ℝ) 1, (b - a, t - b, v) ∈ Q r := by
      intro r v hv
      refine mem_iInter.1 (hδQ (Metric.mem_thickening_iff.2 ⟨(0, 0, v), ⟨rfl, rfl, hv⟩, ?_⟩)) r
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero]
      have h1 : |t - b| < δ := by
        have := abs_sub_le t a b
        rw [abs_sub_comm a b] at this
        linarith
      exact max_lt (by linarith) (max_lt h1 hδ)
    -- switch the bump functions on, one after another
    have hchain : ∀ i ≤ R, ∃ E : SurfaceDiagram U A B, S.SpaceIsotopic E ∧
        E.figure = S.figure.mapSpace fun x => F (b + (t - b) * σ i x) x := by
      intro i hi
      induction i with
      | zero =>
        obtain ⟨E, hE, hEf⟩ := hPb
        exact ⟨E, hE, by simpa [hσ0] using hEf⟩
      | succ i ih =>
        obtain ⟨E, hE, hEf⟩ := ih (Nat.le_of_succ_le hi)
        set r : Fin R := ⟨i, hi⟩ with hr
        obtain ⟨V, hV, hKV, hVW, hQp⟩ := hQV r
        set Kv : ℝ → M × ℝ → M × ℝ := fun v => G r (b - a, t - b, v) with hKv
        have e0 : Kv 0 = fun x => F (b + (t - b) * σ i x) x := by
          funext x
          simp only [hKv, hG, hr]
          congr 1
          ring
        have e1 : Kv 1 = fun x => F (b + (t - b) * σ (i + 1) x) x := by
          funext x
          simp only [hKv, hG, hr]
          congr 1
          ring
        have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have hKvsm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
            (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => Kv z.1 z.2) (univ ×ˢ V) := by
          refine (hGsm r).comp (f := fun z : ℝ × M × ℝ => ((b - a, t - b, z.1), z.2)) ?_
            fun z hz => ⟨mem_univ _, hVW hz.2⟩
          exact ((((contDiff_const (c := b - a)).prodMk ((contDiff_const (c := t - b)).prodMk
            contDiff_id)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
        obtain ⟨E', hEE', hE'⟩ := S.exists_isotopicB_of_local_motion (K := Kv)
          (L := tsupport (f (j r))) hV (subset_union_left.trans hKV) hKvsm
          (hQp _ (hmem r 0 h01)).1 (fun x hx => ((hQp _ (hmem r 0 h01)).2 x hx).2) (hfc _)
          ((subset_iUnion (fun r => tsupport (f (j r))) r).trans (subset_union_right.trans hKV))
          (fun v x _ hx => by
            have h0 : g i x = 0 := image_eq_zero_of_notMem_tsupport (by rw [hL r]; exact hx)
            simp only [hKv, hG, hr, hσsucc i x h0, sub_self, mul_zero])
          (hK (j r)) (hKU (j r)) (image_subset_iff.2 fun x hx => hQball r _ (hmem r 0 h01) x hx)
          (fun v hv => (hQp _ (hmem r v hv)).1.mono (subset_union_left.trans hKV))
          (fun v hv x hx => ((hQp _ (hmem r v hv)).2 x (hKV (Or.inl hx))).1)
          (fun v hv c q hq => hQup r _ (hmem r v hv) c q hq)
          (fun v hv x hx h1 h2 => by
            by_cases hxN : x ∈ N₀
            · have : ∀ w, Kv w x = x := fun w => hfix x hxN _
              rw [this] at h1 h2
              rw [this]
              exact ⟨h1, h2⟩
            · exact hQin r _ (hmem r v hv) x ⟨hx, hxN⟩)
          (fun top c hc => (hface top c hc).mono fun x hx v => hx _)
          E (by rw [e0]; exact hEf)
        exact ⟨E', Relation.EqvGen.trans _ _ _ hE (Relation.EqvGen.rel _ _ hEE'),
          by rw [← e1]; exact hE'⟩
    obtain ⟨E, hE, hEf⟩ := hchain R le_rfl
    refine ⟨E, hE, hEf.trans (S.mapSpace_figure_congr fun x hx => ?_)⟩
    by_cases hxN : x ∈ N₀
    · filter_upwards [isOpen_interior.mem_nhds hxN] with y hy
      rw [hfix y hy, hfix y hy]
    · have hopen : IsOpen (⋃ y ∈ s, interior {z | f y z = 1}) :=
        isOpen_biUnion fun _ _ => isOpen_interior
      filter_upwards [hopen.mem_nhds (hs ⟨hx, hxN⟩)] with y hy
      rw [hσR y hy, mul_one, add_sub_cancel]
  -- so it holds at every time of `[0, 1]`
  have hconst : IsLocallyConstant fun t : Icc (0 : ℝ) 1 => P t := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨η, hη, hstep⟩ := hlocal t t.2
    filter_upwards [Metric.ball_mem_nhds t hη] with y hy
    have hy' : |(y : ℝ) - t| < η := hy
    have ht' : |(t : ℝ) - t| < η := by simpa using hη
    exact propext ⟨hstep y t hy' ht', hstep t y ht' hy'⟩
  have := hconst.apply_eq_of_preconnectedSpace ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩
  exact (show P 0 = P 1 from this).mp hP0

end SurfaceDiagram

end RibbonGraphB

end
