/-
The two-handle cobordisms that start at the 3-sphere are the integer surgeries on knots.
-/
import Canon.Kirby.Surgery
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTubeFilling
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTubeOfCobordism
import Canon.Lemmas.FloerAnalysis.CobordismMaps.SurgeryTriangle
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.DualTube

/-!
# Two-handle cobordisms of knots in the 3-sphere

A tube of a knot in the 3-sphere frames it by an integer, the linking number of the knot with the
parallel of the tube.  The two-handle cobordism along the tube leads to the surgery on the knot with
this integer, and the two surgeries of the triangle of the tube are those with the integers `n` and
`n + 1`.  So their first homology groups have the orders `|n|` and `|n + 1|`.  Every integer occurs,
for every knot and every base point off it.

## Main definitions

* `Supplements.basedSphere p`: the 3-sphere with the base point `p`.

## Main results

* `Supplements.isSurgery_of_isTwoHandle`: a two-handle cobordism is an integer surgery.
* `Supplements.isSurgery_of_isSurgeryTriangle`: the two surgeries of a triangle.
* `Supplements.exists_isSurgeryTriangle_sphereLinkingNumber`: every framing occurs.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

open FloerAnalysis

/-- The 3-sphere with a base point. -/
abbrev basedSphere (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : BasedThreeManifold where
  carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  connectedSpace := Subtype.connectedSpace (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  orientation := Manifold.sphereOrientation 3
  basepoint := p

variable {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {X X₀ X₁ : BasedThreeManifold}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- A filling of a knot in the 3-sphere with the coefficient `k` is the surgery on it with the
framing number of the tube plus `k`. -/
theorem isSurgery_of_filling (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {k r s : ℤ}
    (F : Surgery.Filling (Manifold.sphereOrientation 3) T k 1 r s X.carrier X.orientation) :
    Kirby.IsSurgery ⟨K, fun _ => (T.corePair 0).sphereLinkingNumber 0 1 + k⟩ X.carrier
      X.orientation := by
  refine ⟨X.isManifold, T.twist fun _ => k, fun i => ?_,
    Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery
      ⟨inferInstance, hT, F.e, fun _ => F.h, fun _ => r, fun _ => s, F.isOpenEmbedding,
        F.contMDiff_e, F.orientation, fun _ => F.contMDiff_h, fun _ => F.preserves_h,
        by rw [iUnion_const]; exact F.cover, fun _ => F.det, F.glue'⟩⟩
  rw [Subsingleton.elim i 0]
  exact Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT _ 0

/-- **A two-handle cobordism from the 3-sphere is an integer surgery**: it leads to the surgery on
the knot framed by its linking number with the parallel of the tube. -/
theorem isSurgery_of_isTwoHandle {W : BasedCobordism (basedSphere p) X}
    {c : (basedSphere p).carrier × unitInterval → W.bordism.carrier}
    (h : W.IsTwoHandle T c) :
    Kirby.IsSurgery ⟨K, fun _ => (T.corePair 0).sphereLinkingNumber 0 1⟩ X.carrier
      X.orientation := by
  obtain ⟨K', T', hd⟩ := FurtherProofs.ContactClass.exists_isDualTube h
  simpa using isSurgery_of_filling h.1 (DualTube.ofTwoHandle h hd).filling

/-- **The surgeries of a triangle**: of a tube with the framing number `n` in the 3-sphere they are
the surgeries on the knot with the numbers `n` and `n + 1`. -/
theorem isSurgery_of_isSurgeryTriangle {W₀ : BasedCobordism (basedSphere p) X₀}
    {W₁ : BasedCobordism X₀ X₁} {W₂ : BasedCobordism X₁ (basedSphere p)}
    (h : IsSurgeryTriangle (K := K) T W₀ W₁ W₂) :
    Kirby.IsSurgery ⟨K, fun _ => (T.corePair 0).sphereLinkingNumber 0 1⟩ X₀.carrier
        X₀.orientation ∧
      Kirby.IsSurgery ⟨K, fun _ => (T.corePair 0).sphereLinkingNumber 0 1 + 1⟩ X₁.carrier
        X₁.orientation := by
  obtain ⟨K₀, T₀, K₁, T₁, c₀, c₁, c₂, h₀, d₀, h₁, d₁, -, -⟩ := h
  exact ⟨isSurgery_of_isTwoHandle h₀, isSurgery_of_filling h₀.1
    (DualTube.fillingTwice (DualTube.ofTwoHandle h₀ d₀) (DualTube.ofTwoHandle h₁ d₁))⟩

/-- The first homology of a surgery on a knot in the 3-sphere has the order of the framing. -/
theorem nonempty_homologyOne_of_isSurgery {n : ℤ}
    (h : Kirby.IsSurgery ⟨K, fun _ => n⟩ X.carrier X.orientation) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ (ULift ℤ))).obj (TopCat.of X.carrier)) ≃+ ZMod n.natAbs) := by
  obtain ⟨-, T, hT, e, -⟩ := h
  have h1 := Kirby.Trace.nonempty_homologyOne_addEquiv_zmod_of_homeomorph T e
  rwa [hT 0] at h1

/-- **Every framing occurs**: for every knot in the 3-sphere, every integer `n` and every base point
off the knot there is a tube with the framing number `n` that starts a surgery triangle. -/
theorem exists_isSurgeryTriangle_sphereLinkingNumber
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hp : p ∉ range (K 0))
    (n : ℤ) : ∃ (T : Knot.Tube K) (X₀ X₁ : BasedThreeManifold)
      (W₀ : BasedCobordism (basedSphere p) X₀) (W₁ : BasedCobordism X₀ X₁)
      (W₂ : BasedCobordism X₁ (basedSphere p)),
      (T.corePair 0).sphereLinkingNumber 0 1 = n ∧ IsSurgeryTriangle (K := K) T W₀ W₁ W₂ := by
  obtain ⟨T, hz, ho, hc⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K
    (U := {p}ᶜ) isOpen_compl_singleton (by
      rintro _ hx rfl
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact hp (Subsingleton.elim i 0 ▸ hi))
  have hp' : p ∉ (T.twist fun _ => n).closedTube := fun h => hc (T.closedTube_twist _ ▸ h) rfl
  rw [Knot.Tube.closedTube_eq] at hp'
  obtain ⟨X₀, X₁, W₀, W₁, W₂, h⟩ := exists_isSurgeryTriangle (X := basedSphere p)
    (T := T.twist fun _ => n) (fun i => (Knot.Tube.twist_preserves_iff _).2 (ho i))
    ⟨fun h => hp' (Or.inl h), fun h => hp' (Or.inr (mem_iUnion.2 ⟨0, h⟩))⟩
  exact ⟨_, X₀, X₁, W₀, W₁, W₂,
    Knot.Tube.sphereLinkingNumber_corePair_twist_of_isZeroFramed hz ho _ 0, h⟩

end Supplements

end
