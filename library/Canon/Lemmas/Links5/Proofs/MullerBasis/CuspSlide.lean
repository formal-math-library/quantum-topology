/-
Arcs of a glued space of ideal triangles that slide to a corner curve are corner curves.
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.AroundCusp

/-!
# Sliding the ends of an arc around a cusp

## Main definitions and results

* `Links5.SlidesToCorner`: an embedded arc slides, its ends staying in the boundary, to the standard
  curve of a chart at a boundary puncture.
* `Links5.isAroundCusp_of_slide`: a path stays around a cusp when its ends slide in the boundary.
* `Links5.SlidesToCorner.exists_isCornerCurveAt`: in a glued space of ideal triangles such an arc is
  a corner curve.
-/

noncomputable section

open Set Skein Surface Surface.IdealRealization Surface.IdealTriangulation
open scoped Manifold ContDiff unitInterval

namespace Links5

universe u v

/-- The embedded arc `g` slides, its ends staying in the boundary, to the standard curve of a chart
at a boundary puncture. -/
def SlidesToCorner {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (g : C(I, M)) : Prop :=
  Function.Injective g ∧ (∀ t, g t ∈ (𝓡∂ 2).boundary M ↔ t = 0 ∨ t = 1) ∧
    ∃ (ψ : EuclideanHalfSpace 2 → M) (c : C(I, M)), IsCornerChart (𝓡∂ 2) ψ ∧
      (∀ t : I, c t = ψ (arch (fun t => 2 * t - 1) t)) ∧
      c.HomotopicWith g fun f => f 0 ∈ (𝓡∂ 2).boundary M ∧ f 1 ∈ (𝓡∂ 2).boundary M

/-- The image of the unit interval under the constant continuation of a path is its range. -/
theorem image_projIcc {X : Type*} (g : I → X) :
    (fun s => g (projIcc (0 : ℝ) 1 zero_le_one s)) '' Icc 0 1 = range g :=
  Subset.antisymm (image_subset_iff.2 fun _ _ => mem_range_self _)
    (range_subset_iff.2 fun t => ⟨t, t.2, congrArg g (projIcc_val _ t)⟩)

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)]

omit [Nonempty F] in
/-- **A path stays around a cusp when its ends slide in the boundary.** -/
theorem isAroundCusp_of_slide (hsurj : ∀ e : E, ∃ f k, side f k = e)
    {b : BoundarySide side} {g g' : C(I, IdealRealization side)}
    (h : IsAroundCusp b fun s => g (projIcc 0 1 zero_le_one s))
    (hg : g.HomotopicWith g' fun f => f 0 ∈ (𝓡∂ 2).boundary (IdealRealization side) ∧
      f 1 ∈ (𝓡∂ 2).boundary (IdealRealization side)) :
    IsAroundCusp b fun s => g' (projIcc 0 1 zero_le_one s) := by
  obtain ⟨H⟩ := hg
  obtain ⟨c₀, n, a, k, w, h₁, h₂, hfan, hb, hw, i₁, i₂, hh⟩ := h
  obtain rfl : h₂ = g := ContinuousMap.ext fun s => (i₂ s).trans (congrArg g (projIcc_val _ s))
  obtain ⟨K⟩ := id hh
  have e0 : h₁ 0 = h₂ 0 := (K.eq_fst 1 (.inl rfl)).symm.trans (K.apply_one 0)
  have e1 : h₁ 1 = h₂ 1 := (K.eq_fst 1 (.inr rfl)).symm.trans (K.apply_one 1)
  -- the fan path, the new arc and the paths of the ends
  let q : Path (h₂ 0) (h₂ 1) := ⟨h₁, e0, e1⟩
  let q' : Path (h₂ 0) (h₂ 1) := ⟨h₂, rfl, rfl⟩
  let p : Path (g' 0) (g' 1) := ⟨g', rfl, rfl⟩
  let l : Path (g' 0) (h₂ 0) := (H.evalAt 0).symm
  let r : Path (h₂ 1) (g' 1) := H.evalAt 1
  have hq : IsFanPath side n a k q.extend := hw.congr fun t ht => by
    rw [Path.extend_apply _ ht]
    exact i₁ ⟨t, ht⟩
  have hp : p.Homotopic (l.trans (q.trans r)) := by
    let G : C(ℝ × ℝ, IdealRealization side) :=
      ⟨fun x => H (projIcc 0 1 zero_le_one (1 - x.1), projIcc 0 1 zero_le_one x.2), by fun_prop⟩
    have hσ : ∀ t : I, projIcc (0 : ℝ) 1 zero_le_one (1 - t) = unitInterval.symm t := fun t =>
      projIcc_of_mem _ (unitInterval.symm t).2
    have hqq : q.Homotopic q' := hh
    refine (homotopic_of_square G p l q' r (fun t => ?_) (fun t => ?_) (fun t => ?_)
      fun t => ?_).trans ((Path.Homotopic.refl l).hcomp (hqq.symm.hcomp (.refl r)))
    · simp only [G, ContinuousMap.coe_mk, sub_zero, projIcc_right, projIcc_val]
      exact (H.apply_one t).symm
    · simp only [G, ContinuousMap.coe_mk, projIcc_left, hσ]
      rfl
    · simp only [G, ContinuousMap.coe_mk, sub_self, projIcc_left, projIcc_val]
      exact (H.apply_zero t).symm
    · simp only [G, ContinuousMap.coe_mk, projIcc_right, sub_sub_cancel, projIcc_val]
      rfl
  -- the two ends stay on their sides
  have hside : ∀ (t : I) (f : F) (i : Fin 3) (hb : IsBoundarySide side f i),
      (∀ u, H (u, t) ∈ (𝓡∂ 2).boundary (IdealRealization side)) →
      h₂ t ∈ ClosurePattern.sideSet ⟨(f, i), hb⟩ →
        ∀ u, H (u, t) ∈ ClosurePattern.sideSet ⟨(f, i), hb⟩ := by
    intro t f i hb hbd hmem u
    rw [← ClosurePattern.connectedComponentIn_boundary_eq_sideSet hsurj hmem]
    exact (isPreconnected_range (H.continuous.comp (Continuous.prodMk_left t))
      ).subset_connectedComponentIn ⟨0, H.apply_zero t⟩ (range_subset_iff.2 hbd) ⟨u, rfl⟩
  obtain ⟨t, x, hx, -, hx0, hx1⟩ := id hq
  have hfirst : h₂ 0 ∈ ClosurePattern.sideSet ⟨(a 0, k 0), hfan.first⟩ :=
    ⟨x 0 0, hx0, by
      rw [← hx.eq_mk 0 (Nat.zero_le _) 0 ⟨hx.start.le, (hx.time_mem (i := 0 + 1) (by omega)).1⟩,
        Path.extend_zero]⟩
  have hlast : h₂ 1 ∈ ClosurePattern.sideSet ⟨(a (n - 1), k (n - 1) + 2), hfan.last⟩ :=
    ⟨x (n - 1) 1, by rw [add_two_add_two]; exact hx1, by
      rw [← hx.eq_mk (n - 1) le_rfl 1 ⟨(hx.time_mem (i := n - 1) (by omega)).2, hx.finish.ge⟩,
        Path.extend_one]⟩
  obtain ⟨v, hvc, hv0, hv⟩ := exists_lift_sideSet hsurj hfan.first l fun s =>
    hside 0 _ _ hfan.first (fun u => (H.prop' u).1) hfirst (unitInterval.symm s)
  obtain ⟨v', hvc', hv0', hv'⟩ := exists_lift_sideSet hsurj hfan.last r fun s =>
    hside 1 _ _ hfan.last (fun u => (H.prop' u).2) hlast s
  refine ⟨c₀, n, a, k, (l.trans (q.trans r)).extend, (l.trans (q.trans r)).toContinuousMap,
    p.toContinuousMap, hfan, hb, ?_, fun s => ?_, fun s => ?_, hp.symm⟩
  · refine (hq.trans_right hs.out hfan.last hvc' ?_ hv').trans_left hs.out hfan.first hvc hv0 hv
    simpa only [add_two_add_two] using hv0'
  · exact (Path.extend_extends' _ s).symm
  · exact congrArg g' (projIcc_val _ s).symm

/-- **In a glued space of ideal triangles an embedded arc that slides to a corner curve is a corner
curve.** -/
theorem SlidesToCorner.exists_isCornerCurveAt (hsurj : ∀ e : E, ∃ f k, side f k = e)
    {g : C(I, IdealRealization side)} (hg : SlidesToCorner g) :
    ∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ (range g) := by
  obtain ⟨hi, hb, ψ, c, hψ, hc, h⟩ := hg
  obtain ⟨f, i, n, a, k, τ, -, -, hfan, hτ, hp⟩ := exists_fanPath_of_isCornerChart hsurj hψ
  obtain ⟨ψ', hψ'⟩ := exists_isCuspCorner (c := 1 / 16) hfan.first (by norm_num) le_rfl
  -- the direction in which the curve goes around the fan
  obtain ⟨d, hd⟩ : ∃ d : Bool, τ = fun t => if d then 1 - t else t :=
    hτ.elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  let ρ : C(I, I) := ⟨fun t => if d then unitInterval.symm t else t, by
    cases d <;> simp <;> fun_prop⟩
  have hρ : ∀ t : I, (ρ t : ℝ) = τ t := fun t => by cases d <;> simp [ρ, hd]
  have hcg : (c.comp ρ).HomotopicWith (g.comp ρ) fun f =>
      f 0 ∈ (𝓡∂ 2).boundary (IdealRealization side) ∧
        f 1 ∈ (𝓡∂ 2).boundary (IdealRealization side) := by
    obtain ⟨H⟩ := h
    refine ⟨⟨⟨⟨fun x => H (x.1, ρ x.2), by fun_prop⟩, fun t => H.apply_zero _,
      fun t => H.apply_one _⟩, fun u => ?_⟩⟩
    cases d
    · simpa [ρ] using H.prop' u
    · simpa [ρ] using (H.prop' u).symm
  let p : Path ((c.comp ρ) 0) ((c.comp ρ) 1) := ⟨c.comp ρ, rfl, rfl⟩
  obtain ⟨q, hq, hpq⟩ := hp p fun t => (hc _).trans (by rw [hρ])
  have hcusp : IsAroundCusp ⟨(a 0, k 0), hfan.first⟩
      fun s => (c.comp ρ) (projIcc 0 1 zero_le_one s) :=
    ⟨_, n, a, k, q.extend, q.toContinuousMap, c.comp ρ, hfan, rfl, hq,
      fun s => (Path.extend_extends' q s).symm, fun s => congrArg _ (projIcc_val _ s).symm,
      hpq.symm⟩
  let γ : Fin 1 → ℝ → IdealRealization side := fun _ s => g (projIcc 0 1 zero_le_one s)
  have hend : ∀ s : I, (g.comp ρ) s = arcEnd γ (0, d) s := fun s => by
    cases d
    · exact congrArg g (projIcc_val _ s).symm
    · exact congrArg g (projIcc_of_mem _ (unitInterval.symm s).2).symm
  have hγ := (isAroundCusp_of_slide hsurj hcusp hcg).of_homotopic (k₀ := g.comp ρ)
    (fun s => congrArg _ (projIcc_val _ s).symm) hend (ContinuousMap.HomotopicRel.refl _)
  refine ⟨ψ', image_projIcc g ▸ hγ.isCornerCurveAt hψ' (by norm_num) le_rfl
    (g.continuous.comp continuous_projIcc).continuousOn
    (hi.comp_injOn (strictMonoOn_projIcc _).injOn) fun s hs => (hb _).trans ?_⟩
  rw [projIcc_of_mem _ hs]
  exact or_congr Subtype.ext_iff Subtype.ext_iff

end Links5
