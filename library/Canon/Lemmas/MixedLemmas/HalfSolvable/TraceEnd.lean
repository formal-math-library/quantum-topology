/-
The end of the trace off the sphere, with a map to the circle.
-/
import Canon.Lemmas.TopologicalTheories.CG.PieceP.SlicePart
import Canon.Lemmas.TopologicalTheories.CG.PieceP.TraceInterior
import Canon.Lemmas.TopologicalTheories.CG.PieceP.TurnValue
import Canon.Lemmas.Knot.HalfSolvable.Exterior
import Canon.Lemmas.MixedLemmas.HalfSolvable.PuncturedEnd
import Canon.Lemmas.MixedLemmas.HalfSolvable.TraceGerm

/-!
# The end of the trace off the sphere

Let `P` be the trace of the zero-framed surgery along a knot on a filling of the 3-sphere in which
the knot bounds a flat disc, and let `S` be the sphere in `P`.  A map of the zero surgery to the
circle that turns once along the meridian extends over the interior of `P` without `S`, on a collar
constant along its lines.  In the infinite cyclic covering given by the extension closed 1-cochains
near `S` are exact, and the lifts of one turn round the core of the handle climb by one sheet.

## Main results

* `MixedLemmas.HalfSolvable.exists_traceEnd`.
-/

open AlgebraicTopology FarTopology.CG Function Knot Knot.CassonGordon Metric Set SingularHomology
  SingularSimplex TopManifold TopManifold.SolidTorusGluing Topology
open Knot.CappedTube (Sphere₃)
open scoped Manifold unitInterval

noncomputable section

namespace MixedLemmas.HalfSolvable

attribute [local instance] LineCover.addAction

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q}

/-- **The end of the trace off the sphere, with a map to the circle.**  A map of the zero surgery to
the circle that turns once along the meridian extends over the interior of the trace without the
sphere, constant along the lines of an end.  The 1-cochains of its infinite cyclic covering that are
closed near the sphere are exact nearer to it, and the lifts of one turn round the core of the
handle climb by one sheet. -/
theorem exists_traceEnd [CompactSpace Q] [ConnectedSpace Q] (hQ : IsTopologicalManifold 4 Q)
    (he : IsEmbedding e) (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier))
    (h1 : Subsingleton (integralH1 Q)) {dQ : integralH1 ↥Dᶜ →+ ℤ} (hdQ : Surjective dQ)
    {eP : C(T.ZeroSurgerySpace, Glued (e ∘ T.circleTubeMap) handleTorus)} (heP : IsEmbedding eP)
    (hePb : range eP = boundary 4 (Glued (e ∘ T.circleTubeMap) handleTorus))
    (hext : ∀ x : T.exterior, eP (T.toSurgery x) = inlMap _ _ (e x))
    (hnew : ∀ q, eP (T.newTorus q) = inrMap _ _ (newTorusPoint q))
    {p : C(T.ZeroSurgerySpace, Circle)} {h : C(T.ZeroSurgerySpace, ℝ)}
    (hp : ∀ q, p (T.newTorus q) = q.2 * Circle.exp (h (T.newTorus q)))
    {j : C(↥(traceInterior T e D),
      ↥(manifoldInterior 4 (Glued (e ∘ T.circleTubeMap) handleTorus)))}
    (hj : ∀ x, (j x).1 = x.1) :
    ∃ (β : C(ℝ × T.ZeroSurgerySpace, ↥(traceInterior T e D)))
      (f : C(↥(traceInterior T e D), Circle)),
      IsOpenEmbedding (j ∘ β) ∧ (∀ a : ℝ, IsClosed (j ∘ β '' (Iic a ×ˢ univ))) ∧
      (∀ a : ℝ, IsCompact (j ∘ β '' (Iio a ×ˢ univ))ᶜ) ∧ (∀ s v, f (β (s, v)) = p v) ∧
      IsExactNear j f ∧
      ∃ (p₀ : PuncturedHandle) (t₀ : ℤ), ∀ γ : C(I, LineCover f),
        (∀ s, ((γ s).1.1 : Glued (e ∘ T.circleTubeMap) handleTorus) =
          inrMap _ _ (handleTurn t₀ (s, p₀)).1) → γ 1 = (1 : ℤ) +ᵥ γ 0 := by
  have hjT : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hP := isTopologicalManifold_glued hQ hjT ((range_comp_subset_range _ _).trans heb.subset)
    isTopologicalManifold_handle isEmbedding_handleTorus range_handleTorus_subset
  have := hP.t2Space
  have : CompactSpace Handle := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace (Glued (e ∘ T.circleTubeMap) handleTorus) := inferInstance
  let k : Fin 1 × Circle → Sphere₃ := fun v => T.circleTubeMap (v.2, 0)
  have hk : ∀ i t, k (i, Circle.exp t) = L i t := fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show T.circleTubeMap (Circle.exp t, 0) = L 0 t
    rw [T.circleTubeMap_exp, T.core]
  obtain ⟨hS, -, hSb⟩ := hasFlatChartAt_traceSphere (T := T) hQ he heb
    (range_eq_carrier_of_exp hk ▸ hD) hk
  have : PathConnectedSpace ↥Dᶜ := pathConnectedSpace_compl_disc hQ he heb hD
  have := pathConnectedSpace_compl_traceSphere (T := T) hQ he heb hD
  have := Knot.HalfSolvable.pathConnectedSpace_zeroSurgerySpace T
  have : LocallyPathConnectedSpace T.ZeroSurgerySpace :=
    letI := ChartedSpace.ofForallExistsChart (EuclideanSpace ℝ (Fin 3)) T.ZeroSurgerySpace
      (exists_chart_of_range_eq_boundary heP hePb)
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) T.ZeroSurgerySpace
  -- the degree
  let U : C(T.ZeroSurgerySpace, Circle) := p / Circle.exp.comp h
  have hU : ∀ q, U (T.newTorus q) = q.2 := fun q => by
    show p _ / Circle.exp _ = _
    rw [hp, mul_div_cancel_right]
  have hpU : U.Homotopic p :=
    ⟨⟨⟨fun q => p q.2 / Circle.exp ((1 - (q.1 : ℝ)) * h q.2), by fun_prop⟩,
      fun x => by simp [U], fun x => by simp⟩⟩
  obtain ⟨δ, aS, haS, hδ, hloop, -, Φ, hΦ, b, ζ, -, hdisc, x₀, c₀, hc₀, hc₁⟩ :=
    exists_traceDegree hQ he heb hD h1 hext U hU hdQ
  have hmer := exists_traceLoop_value_one hQ he heb hD haS hΦ b ζ hdisc c₀ hc₀ (Or.inl hc₁)
  have hePS : ∀ v, eP v ∈ (traceSphere T e D)ᶜ := fun v h =>
    disjoint_left.1 hSb h (hePb ▸ mem_range_self v)
  let iS : C(T.ZeroSurgerySpace, ↥(traceSphere T e D)ᶜ) := ⟨fun v => ⟨eP v, hePS v⟩, by fun_prop⟩
  let j' : C(↥(traceInterior T e D), ↥(traceSphere T e D)ᶜ) :=
    ContinuousMap.inclusion (compl_subset_compl.2 subset_union_right)
  obtain ⟨β, f, hβ, hβc, hβk, hβf, hf⟩ := exists_end_circleMap_compl hP heP hePb hS hSb p
    (δ := δ) (iS := iS) (fun _ => rfl) (fun c => by
      rw [(hloop iS fun _ => rfl).1, integralH1.map_eq_of_homotopic hpU]) hj (j' := j') fun _ => rfl
  have hfa : ∀ (x : ↥(traceInterior T e D)) (c : Path x x),
      phaseCochain f (ofPath c) = aS (ofPath (c.map j'.continuous)) := fun x c => by
    have h2 := hδ _ (singularChainBoundary_ofPath (c.map j'.continuous))
    rw [Finsupp.linearCombination_single, one_smul] at h2
    exact ((circleHomologyOneEquiv_map_chainClass_ofPath f c).symm.trans (hf _)).trans
      ((congrArg δ (map_chainClass_ofPath j' c)).trans h2.symm)
  refine ⟨β, f, hβ, hβc, hβk, hβf,
    isExactNear_traceSphere hQ he heb hD hmer hj hfa, ⟨⟨((1 / 2 : ℂ), 0), by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_mk]; norm_num⟩, by norm_num⟩, 1,
    fun γ hγ => ?_⟩
  have h01 : (γ 1).1.1 = (γ 0).1.1 := Subtype.ext (by
    rw [hγ, hγ, handleTurn_one, handleTurn_zero])
  let c : Path (γ 0).1.1 (γ 0).1.1 :=
    { toFun := fun s => (γ s).1.1
      continuous_toFun := by fun_prop
      source' := rfl
      target' := h01 }
  have hc : phaseCochain f (ofPath c) = 1 := by
    rw [hfa]
    exact apply_ofPath_eq_of_handleTurn hQ he heb hD hext hnew hU haS
      (fun iS hiS => (hloop iS hiS).2) 1 _ _ hγ
  have hf' := (LineCover.isAddQuotientCoveringMap f).isCoveringMap
  rw [← LineCover.liftPath_eq_vadd (γ 0) c hc]
  exact DFunLike.congr_fun ((hf'.eq_liftPath_iff' c.source).2 ⟨rfl, rfl⟩) 1

end MixedLemmas.HalfSolvable
