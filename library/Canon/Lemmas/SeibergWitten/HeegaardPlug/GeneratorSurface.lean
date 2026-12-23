/-
The surface of a generator is a holomorphic curve.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.OnePoint
import Canon.Lemmas.HeegaardFloer.StandardPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedSurface

/-!
# The surface of a generator

A generator of a Heegaard diagram is a constant holomorphic disc. Its surface does not move.

## Main results

* `FloerAnalysis.GenericCurves.isCleanAt_const`: a constant disc is clean.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.isMovingCurve_const`: the surface of a generator
  is a holomorphic curve.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- A constant disc is clean at a point that is not in its tuple. -/
theorem isCleanAt_const {x : SymmetricProductSpace S d} (hx : (points x).Nodup) {z : S}
    (hz : z ∉ points x) (ζ : ℂ) : IsCleanAt z (fun _ => x) ζ := fun p hp => by
  obtain ⟨r, hr, hc, h⟩ := exists_mem_onePoint hx hp (mem_chart_source ℂ p)
  have h' := (mem_onePoint_iff.1 h).1
  obtain ⟨p', t, h1, h2, h3, h4⟩ := h
  obtain rfl : p = p' := by
    rw [h1, Multiset.mem_cons] at hp
    refine hp.resolve_right fun hp => ?_
    have := h4 p hp (mem_chart_source ℂ p)
    rw [sub_self, norm_zero] at this
    exact this.not_gt hr
  refine ⟨chartAt ℂ p, IsManifold.chart_mem_maximalAtlas p, _, r, hc, h2, h3, h',
    .snd ℂ ℂ ℂ, ?_, fun h0 => ?_, fun h => absurd (h ▸ hp) hz⟩
  · have h5 (a : ℂ × ℂ) :
        localPoly (chartAt ℂ p) (chartAt ℂ p p) r x a.2 = a.2 - chartAt ℂ p p := by
      rw [localPoly, h1, Multiset.map_cons, Multiset.prod_cons, if_pos ⟨h2, h3⟩,
        Multiset.prod_eq_one, mul_one]
      simp only [Multiset.mem_map]
      rintro _ ⟨q, hq, rfl⟩
      exact if_neg fun h => (h4 q hq h.1).not_gt h.2
    simp only [h5]
    exact hasFDerivAt_snd.sub_const _
  · simpa using DFunLike.congr_fun h0 (0, 1)

end FloerAnalysis.GenericCurves

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- The points of a generator are different, and they are not the basepoint. -/
theorem IsPlugDiagram.nodup_points (hD : IsPlugDiagram a b c T) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    (points x).Nodup ∧ ∀ p ∈ points x, p ∉ c.symm '' closedBall 0 2 := by
  obtain ⟨⟨p, hp, rfl⟩, -⟩ := hx
  refine ⟨nodup_points_mk.2 fun i j h => ?_, fun q hq => ?_⟩
  · by_contra hij
    exact disjoint_left.1 (hD.isCurveFamily_lower.disjoint hij) (hp i) (h ▸ hp j)
  · obtain ⟨i, rfl⟩ := mem_points_mk.1 hq
    exact disjoint_left.1 (hD.disjoint_lower i) (hp i)

variable [T2Space M] [RiemannSurface S] [CompactSpace S] [Nonempty S]

/-- The surface of a generator is a holomorphic curve. -/
theorem AlignedField.IsGuided.isMovingCurve_const (hD : IsPlugDiagram a b c T) (hA : IsClosed A)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {K κ ℓ η : ℝ} {G : ℝ → ExactField o}
    {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (h : N.IsGuided K κ ℓ η (fun _ => x) G ξ V) (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B) :
    IsMovingCurve G N.offAxes (N.surface (fun _ => x) ξ) := by
  let u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g) := .const _ x
  have h1 : (fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) = fun _ => x := by
    funext ζ
    simp [stripForm, diskExtension, u]
  have h2 : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x x u :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩
  have h3 := hD.nodup_points hx
  rw [← h1] at h ⊢
  refine h.isMovingCurve hD hA hF h2 (PlaneModel.isHolomorphicDisk_constDisk _ x) (fun ζ _ => ?_) hℓ
    hμ hε hd hB
  rw [h1]
  exact isCleanAt_const h3.1 (fun h => h3.2 _ h ⟨0, by simp, rfl⟩) ζ

end SeibergWitten.HeegaardPlug
