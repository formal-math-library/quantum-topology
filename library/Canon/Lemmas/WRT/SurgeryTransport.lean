/-
Transport of surgery presentations and of values of the SO(3) invariant along diffeomorphisms.
-/
import Canon.WRT.SO3
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Transport of surgery presentations

Every manifold that receives a smooth orientation-preserving homeomorphism from a result of
surgery on a framed link in the 3-sphere is again a result of the same surgery.  Consequently the
values of the SO(3) Reshetikhin–Turaev invariant in the sense of `WRT.IsSO3Value` are carried
along such homeomorphisms, in particular between a manifold and its open subsets with the
restricted orientation; a manifold with such a value is compact and connected.

## Main results

* `Kirby.IsSurgery.of_homeomorph`.
* `WRT.IsSO3Value.compactSpace`, `WRT.IsSO3Value.connectedSpace`, `WRT.IsSO3Value.of_homeomorph`,
  `WRT.IsSO3Value.of_opens`, `WRT.IsSO3Value.restrictOpens`, `WRT.IsSO3Value.of_restrictOpens`.
* `WRT.IsSO3Value.sum_inl`, `WRT.IsSO3Value.sum_inr`: a value of an open subset of a manifold is
  a value of its image in a disjoint union with another manifold.
-/

open scoped Manifold ContDiff Topology
open Metric Set

namespace Kirby

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {o' : Manifold.Orientation I' M'}

/-- The result of surgery on a framed link is only determined up to diffeomorphisms preserving
orientation: a manifold that receives a smooth orientation-preserving homeomorphism from a result
of the surgery is a result of the surgery. -/
theorem IsSurgery.of_homeomorph [IsManifold I' ∞ M'] (h : IsSurgery L M o) (φ : M ≃ₜ M')
    (hφ : ContMDiff I I' ∞ φ) (hφo : o.Preserves o' φ) : IsSurgery L M' o' := by
  obtain ⟨-, T, hfr, e, g, hg, hsm, hor⟩ := h
  refine ⟨inferInstance, T, hfr, φ.symm.trans e, φ ∘ g, fun x hx => ?_, hφ.comp_contMDiffOn hsm,
    fun x hx => ?_⟩
  · rw [Function.comp_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    exact hg x hx
  · have hgd : MDifferentiableAt (𝓡 3) I g x :=
      (hsm.contMDiffAt (T.isClosed_closedTube.isOpen_compl.mem_nhds hx)).mdifferentiableAt
        (by norm_num)
    exact Manifold.Orientation.PreservesAt.comp (hφo (g x)) (hor x hx)
      (hφ.mdifferentiableAt (by norm_num)) hgd

end Kirby

namespace WRT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {o' : Manifold.Orientation I' M'} {r : ℕ} {z : ℂ}

/-- A manifold with a value of the SO(3) invariant is compact. -/
theorem IsSO3Value.compactSpace (h : IsSO3Value r M o z) : CompactSpace M := by
  obtain ⟨-, -, D, oD, f, ⟨n, L, -, hS⟩, -⟩ := h
  exact hS.compactSpace

/-- A manifold with a value of the SO(3) invariant is connected, and in particular not empty. -/
theorem IsSO3Value.connectedSpace (h : IsSO3Value r M o z) : ConnectedSpace M := by
  obtain ⟨-, -, D, oD, f, ⟨n, L, -, hS⟩, -⟩ := h
  exact hS.connectedSpace

/-- A manifold with a value of the SO(3) invariant is smooth: its changes of charts are `C^∞`. -/
theorem IsSO3Value.isManifold (h : IsSO3Value r M o z) : IsManifold I ∞ M := by
  obtain ⟨-, -, D, oD, f, ⟨n, L, -, hS⟩, -⟩ := h
  exact hS.1

/-- The values of the SO(3) invariant are carried along smooth orientation-preserving
homeomorphisms. -/
theorem IsSO3Value.of_homeomorph [IsManifold I' ∞ M'] (h : IsSO3Value r M o z) (φ : M ≃ₜ M')
    (hφ : ContMDiff I I' ∞ φ) (hφo : o.Preserves o' φ) : IsSO3Value r M' o' z := by
  obtain ⟨hr, h3, D, oD, f, ⟨n, L, hD, hS⟩, hz⟩ := h
  exact ⟨hr, h3, D, oD, f, ⟨n, L, hD, hS.of_homeomorph φ hφ hφo⟩, hz⟩

/-- The values of the SO(3) invariant of an open subset, with the restricted orientation, are
carried to an open subset of another manifold along a homeomorphism that is the restriction of a
smooth map preserving orientation. -/
theorem IsSO3Value.of_opens [IsManifold I' ∞ M'] {U : TopologicalSpace.Opens M}
    {V : TopologicalSpace.Opens M'}
    (h : IsSO3Value r U (o.restrictOpens U) z) (ψ : U ≃ₜ V) {φ : M → M'}
    (hφ : ContMDiff I I' ∞ φ) (hφo : ∀ x : U, o.PreservesAt o' φ x)
    (hψ : ∀ x : U, (ψ x : M') = φ x) : IsSO3Value r V (o'.restrictOpens V) z := by
  refine h.of_homeomorph ψ ?_
    (Manifold.Orientation.preserves_restrictOpens_of_eq (hφ.of_le (by norm_num)) hφo hψ)
  rw [Manifold.contMDiff_opens_iff]
  have : (fun y : U => (ψ y : M')) = φ ∘ Subtype.val := funext hψ
  rw [this]
  exact hφ.comp contMDiff_subtype_val

/-- A value of the SO(3) invariant of a manifold is a value for every open subset that is the
whole manifold, with the restricted orientation. -/
theorem IsSO3Value.restrictOpens (h : IsSO3Value r M o z) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) = univ) : IsSO3Value r U (o.restrictOpens U) z := by
  have := h.isManifold
  have hmem : ∀ x : M, x ∈ U := fun x => by
    rw [← SetLike.mem_coe, hU]
    exact mem_univ x
  let φ : M ≃ₜ U :=
    { toFun := fun x => ⟨x, hmem x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk continuous_id _
      continuous_invFun := continuous_subtype_val }
  have hφ : ContMDiff I I ∞ φ := Manifold.contMDiff_opens_iff.2 contMDiff_id
  refine h.of_homeomorph φ hφ ?_
  exact Manifold.Orientation.Preserves.of_inverse (o.restrictOpens_preserves U) (fun _ => rfl)
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
    (hφ.mdifferentiable (by norm_num))

/-- A value of the SO(3) invariant of an open subset that is the whole manifold, with the
restricted orientation, is a value of the manifold. -/
theorem IsSO3Value.of_restrictOpens [IsManifold I ∞ M] {U : TopologicalSpace.Opens M}
    (h : IsSO3Value r U (o.restrictOpens U) z) (hU : (U : Set M) = univ) :
    IsSO3Value r M o z := by
  have hmem : ∀ x : M, x ∈ U := fun x => by
    rw [← SetLike.mem_coe, hU]
    exact mem_univ x
  let φ : U ≃ₜ M :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hmem x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk continuous_id _ }
  exact h.of_homeomorph φ contMDiff_subtype_val (o.restrictOpens_preserves U)

section Sum

variable {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I 1 M₂]
  [IsManifold I ∞ M] [IsManifold I ∞ M₂]

/-- A value of the SO(3) invariant of an open subset of a manifold is a value of the image of
that subset in the disjoint union of the manifold with a second one, on the left, for the sum
orientation. -/
theorem IsSO3Value.sum_inl {U : TopologicalSpace.Opens M}
    (h : IsSO3Value r U (o.restrictOpens U) z) (o₂ : Manifold.Orientation I M₂)
    {V : TopologicalSpace.Opens (M ⊕ M₂)} (hV : (V : Set (M ⊕ M₂)) = Sum.inl '' (U : Set M)) :
    IsSO3Value r V ((o.sum o₂).restrictOpens V) z := by
  have hemb : Topology.IsEmbedding fun x : U => (Sum.inl (x : M) : M ⊕ M₂) :=
    Topology.IsEmbedding.inl.comp Topology.IsEmbedding.subtypeVal
  have hrange : range (fun x : U => (Sum.inl (x : M) : M ⊕ M₂)) = (V : Set (M ⊕ M₂)) := by
    rw [hV]
    ext y
    simp
  exact h.of_opens (hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)) ContMDiff.inl
    (fun x => Manifold.Orientation.preserves_inl o o₂ x) fun _ => rfl

/-- A value of the SO(3) invariant of an open subset of a manifold is a value of the image of
that subset in the disjoint union of a second manifold with the manifold, on the right, for the
sum orientation. -/
theorem IsSO3Value.sum_inr {U : TopologicalSpace.Opens M}
    (h : IsSO3Value r U (o.restrictOpens U) z) (o₂ : Manifold.Orientation I M₂)
    {V : TopologicalSpace.Opens (M₂ ⊕ M)} (hV : (V : Set (M₂ ⊕ M)) = Sum.inr '' (U : Set M)) :
    IsSO3Value r V ((o₂.sum o).restrictOpens V) z := by
  have hemb : Topology.IsEmbedding fun x : U => (Sum.inr (x : M) : M₂ ⊕ M) :=
    Topology.IsEmbedding.inr.comp Topology.IsEmbedding.subtypeVal
  have hrange : range (fun x : U => (Sum.inr (x : M) : M₂ ⊕ M)) = (V : Set (M₂ ⊕ M)) := by
    rw [hV]
    ext y
    simp
  exact h.of_opens (hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)) ContMDiff.inr
    (fun x => Manifold.Orientation.preserves_inr o₂ o x) fun _ => rfl

end Sum

end WRT
