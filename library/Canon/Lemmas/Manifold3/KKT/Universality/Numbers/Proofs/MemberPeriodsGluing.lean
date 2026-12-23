/-
The gluing maps of a surgery along parallels are gluing maps of a surgery on a framed link.
-/
import Canon.Bridge.Proofs.Clasper.Surgery
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.NewTorus

/-!
# Surgery along parallels as surgery on a framed link

The maps of a surgery along the parallels of solid tori, in normal form, are gluing maps of a
surgery on the framed link of the circle forms of these tori: the new solid torus of a component,
read on the circle, is the one of the normal form run backwards.

## Main definitions and results

* `Manifold3.ParallelGluing.circleTube`: the new solid tori read on the circle.
* `Manifold3.ParallelGluing.circleTube_exp`: their values.
* `Manifold3.ParallelGluing.isFramedSurgeryGluing`: the surgery on the framed link.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.ParallelGluing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {ι : Type*} {κ : ι → ℝ × ℂ → M} {I : Set ι} (G : ParallelGluing oM κ I oN)

/-- The new solid torus of a component, read on the circle and run backwards. -/
def circleTube (c : I) (p : Circle × ℂ) : N :=
  G.tube c (-Complex.arg (p.1 : ℂ), p.2)

/-- The new solid tori do not see full turns. -/
theorem tube_eq_of_exp_neg_eq {c : ι} (hc : c ∈ I) {s t : ℝ}
    (h : Circle.exp (-s) = Circle.exp (-t)) (w : ℂ) : G.tube c (s, w) = G.tube c (t, w) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have key : ∀ (n : ℕ) (t : ℝ), G.tube c (t + n * (2 * Real.pi), w) = G.tube c (t, w) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro t
      push_cast
      rw [show t + ((n : ℝ) + 1) * (2 * Real.pi) = t + n * (2 * Real.pi) + 2 * Real.pi by ring,
        G.tube_periodic c hc, ih]
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [← key n s]
    congr 2
    push_cast at hm
    linarith
  · rw [← key n t]
    congr 2
    push_cast at hm
    linarith

/-- The value of a new solid torus read on the circle. -/
theorem circleTube_exp (c : I) (t : ℝ) (w : ℂ) :
    G.circleTube c (Circle.exp (-t), w) = G.tube c (t, w) := by
  refine G.tube_eq_of_exp_neg_eq c.2 ?_ w
  rw [neg_neg, Circle.exp_arg]

/-- The new solid tori read on the circle are local diffeomorphisms. -/
theorem isLocalDiffeomorph_circleTube (c : I) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (G.circleTube c) := by
  rintro ⟨z, w⟩
  have hn : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ => Circle.exp (-t)) (-(z : ℂ).arg) :=
    ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph (-(z : ℂ).arg)).comp
      (𝓡 1) Circle (Knot.isLocalDiffeomorphAt_circleExp (- -(z : ℂ).arg))
  have hp : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map (fun t : ℝ => Circle.exp (-t)) id) (-(z : ℂ).arg, w) :=
    hn.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph w)
  rw [show ((z, w) : Circle × ℂ) =
    Prod.map (fun t : ℝ => Circle.exp (-t)) id (-(z : ℂ).arg, w) by
      simp [Prod.map, Circle.exp_arg]]
  refine hp.of_comp_right ?_
  rw [show G.circleTube c ∘ Prod.map (fun t : ℝ => Circle.exp (-t)) id = G.tube c from
    funext fun q => G.circleTube_exp c q.1 q.2]
  have h := G.isLocalDiffeomorphAt_tube c.2 (-(z : ℂ).arg, w)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  exact h

/-- The new solid tori read on the circle are embedded. -/
theorem eq_of_circleTube_eq {c c' : I} {p q : Circle × ℂ}
    (h : G.circleTube c p = G.circleTube c' q) : c = c' ∧ p = q := by
  obtain ⟨e, hw, k, hk⟩ := G.tube_injective c c.2 c' c'.2 _ _ _ _ h
  refine ⟨Subtype.ext e, Prod.ext ?_ hw⟩
  rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1]
  exact Circle.exp_eq_exp.2 ⟨-k, by push_cast; linarith⟩

/-- **A surgery along parallels is a surgery on the framed link of the circle forms.** -/
theorem isFramedSurgeryGluing
    (hlink : Canon.IsFramedLinkTubes oM.toOther (Clasper.tubeCircleForm fun c : I => κ c))
    (hper : ∀ c ∈ I, Periodic (fun t : ℝ => κ c (t, 0)) (2 * Real.pi)) :
    Canon.IsFramedSurgeryGluing oM.toOther oN.toOther (Clasper.tubeCircleForm fun c : I => κ c)
      G.circleTube G.map := by
  have hU : (⋃ c : I, Canon.coreCircle (Clasper.tubeCircleForm (fun c : I => κ c) c)) =
      coresOn κ I := by
    ext x
    simp only [mem_iUnion, Canon.coreCircle, Clasper.tubeCircleForm, mem_range, mem_coresOn,
      Subtype.exists]
    constructor
    · rintro ⟨c, hc, z, rfl⟩
      exact ⟨c, hc, _, rfl⟩
    · rintro ⟨c, hc, t, rfl⟩
      refine ⟨c, hc, Circle.exp t, ?_⟩
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
      rw [hk]
      exact (hper c hc).int_mul k t
  have hV : (⋃ c : I, Canon.coreCircle (G.circleTube c))ᶜ = G.map '' (coresOn κ I)ᶜ := by
    ext y
    simp only [mem_compl_iff, mem_iUnion, Canon.coreCircle, mem_range, not_exists]
    constructor
    · intro hy
      rcases G.cover y with h | ⟨c, hc, t, ht⟩
      · exact h
      · exact absurd ((G.circleTube_exp ⟨c, hc⟩ t 0).trans ht) (hy _ _)
    · intro hy c z e
      exact G.tube_notMem c c.2 (-Complex.arg (z : ℂ))
        (by rwa [← e] at hy)
  refine
    { link := hlink
      newTube_isOpenEmbedding := fun c =>
        IsLocalHomeomorph.isOpenEmbedding_of_injective
          (G.isLocalDiffeomorph_circleTube c).isLocalHomeomorph
          fun p q e => (G.eq_of_circleTube_eq e).2
      newTube_isLocalDiffeomorph := G.isLocalDiffeomorph_circleTube
      newTube_disjoint := fun c c' hne => Set.disjoint_left.2 ?_
      contMDiffOn := by rw [hU]; exact G.contMDiffOn_map
      injOn := by rw [hU]; exact G.injOn_map
      image_compl := by rw [hU, hV]
      orientation := fun p hp => (oM.preservesAt_iff_other oN G.map p).1
        (G.preservesAt_map p fun h => ?_)
      gluing := fun c z x hx => ?_
      nhds_le_map := fun p _ h => absurd h (Canon.not_isBoundaryPoint p) }
  · rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hne (G.eq_of_circleTube_eq hw).1.symm
  · obtain ⟨c, hc⟩ := mem_iUnion.1 (hU.symm.subset h)
    exact hp c hc
  · have e : x = Complex.exp ((Real.log ‖x‖ : ℝ) - ((-x.arg : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.exp_log hx]
      congr 1
      rw [Complex.log]
      push_cast
      ring
    have h := G.map_old c c.2 (-x.arg) (z : ℂ).arg (Real.log ‖x‖)
    rw [← e, ← G.circleTube_exp c, neg_neg] at h
    refine h.trans (congrArg (G.circleTube c) (Prod.ext rfl ?_))
    show _ = (‖x‖ : ℂ) * (z : ℂ)
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hx), ← Circle.coe_exp,
      Circle.exp_arg]

end Manifold3.ParallelGluing

end
