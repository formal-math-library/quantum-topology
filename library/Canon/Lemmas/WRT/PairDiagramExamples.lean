/-
The smallest framed link diagrams as presentations of the 3-sphere with a framed link.
-/
import Canon.WRT.Pair
import Canon.Lemmas.WRT.LinkValue
import Canon.Lemmas.WRT.TracePresentation
import Canon.Lemmas.Skein.EmptyLink
import Canon.Lemmas.Skein.TubeBand
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Diagram.FramedUnlink
import Canon.Lemmas.Knot.SphereLinkingNumber

/-!
# The smallest presentations of the 3-sphere with a framed link

* `WRT.exists_isPairDiagram_sphere_of_isEmpty`: there is a framed link diagram without components
  that presents the 3-sphere with the empty link, in the sense of `WRT.IsPairDiagram`.
* `WRT.IsPairDiagram.eq_empty_of_isEmpty`: the link of a pair presented by a diagram without
  components is empty.
* `WRT.isPairDiagram_sphere_circle`: the round circle with the integer `1` or `-1`, as a surgery
  component, presents the 3-sphere with the empty link.
* `WRT.exists_isPairDiagram_sphere_unknot`: the round circle with an integer `n`, as a link
  component, presents the 3-sphere with a framed link that is not empty.
* `WRT.exists_isPrimitiveRoot_units`: the units of `ℂ` contain a primitive `n`-th root of unity
  for every `n ≠ 0`.
-/

open scoped Manifold ContDiff
open Metric Diagram

namespace WRT

/-- There is a framed link diagram without components which, with any division of its components,
presents the 3-sphere with the empty link: surgery on the link without components is the sphere
itself. -/
theorem exists_isPairDiagram_sphere_of_isEmpty :
    ∃ (D : PD) (o : D.Orientation) (f : D.Component → ℤ), IsEmpty D.Component ∧
      ∀ c : D.Component → Bool,
        IsPairDiagram D o f c (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3)
          (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
    ⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩
  obtain ⟨D, o, f, K, P, comp, par, e, h1, h2, h3, h4, h5⟩ :=
    WRT.exists_isFramedDiagramOfSphere L
  have hE : IsEmpty D.Component := e.isEmpty
  have T : Knot.Tube L.toLink := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (WRT.attachingMaps fun i : Fin 0 => T (Fin.castAdd 0 i))
  refine ⟨D, o, f, hE, fun c => ⟨0, 0, L, T, e, id, fun i => i.elim0,
    ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩, fun a => isEmptyElim a,
    ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
    ?_⟩⟩
  simp [Skein.bandSet]

/-- The round circle with the integer `1` or `-1`, as a surgery component, presents the 3-sphere
with the empty link: surgery on the unknot with framing `±1` gives the 3-sphere. -/
theorem isPairDiagram_sphere_circle {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (o : (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩ : PD).Orientation) :
    IsPairDiagram (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
        PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩ : PD) o (fun _ => ε)
      (fun _ => true) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  obtain ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩ := PD.isFramedDiagramOfSphere_unknot ε o
  obtain ⟨-, T, hfr, h, g, ha, hb, hc⟩ := Kirby.isSurgery_unlink_one_toSphere hε
  refine ⟨1, 0, ⟨(Knot.unlink 1).toSphere, fun _ => ε⟩, T, e, g, hfr,
    ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
    fun a => ⟨fun _ => ⟨e a, rfl⟩, fun _ => rfl⟩, ⟨h, ha, hb, hc⟩, ?_⟩
  simp [Skein.bandSet]

/-- For every integer `n` the 3-sphere contains a framed link that is not empty, an annulus
around an unknot whose edge links the core `n` times, such that the round circle with the
integer `n` as a link component presents the sphere with this link. -/
theorem exists_isPairDiagram_sphere_unknot (n : ℤ)
    (o : (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩ : PD).Orientation) :
    ∃ Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Λ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Nonempty ∧
        IsPairDiagram (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
            PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩ : PD) o (fun _ => n)
          (fun _ => false) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) Λ := by
  have key : ∀ K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K₁ = Knot.SphereTube.greatCircle →
        ∃ T : Knot.Tube K₁, ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = n := by
    rintro K₁ rfl
    exact ⟨Knot.SphereTube.tube n, fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact Knot.SphereTube.sphereLinkingNumber_corePair_tube n⟩
  obtain ⟨T, hT⟩ := key _ Kirby.greatCircle_eq_unlink_one_toSphere.symm
  obtain ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩ := PD.isFramedDiagramOfSphere_unknot n o
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (WRT.attachingMaps fun i : Fin 0 => T (Fin.castAdd 1 i))
  exact ⟨T.band (Fin.natAddEmb 0 (m := 1)), ⟨T 0 (0, ((0 : ℝ) : ℂ)), 0, 0, 0, by simp, rfl⟩,
    0, 1, ⟨(Knot.unlink 1).toSphere, fun _ => n⟩, T, e, id, hT,
    ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
    fun a => ⟨fun hc => Bool.noConfusion hc, fun hi => hi.choose.elim0⟩,
    ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
    (Set.image_id _).symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The link of a pair presented by a framed link diagram without components is empty. -/
theorem IsPairDiagram.eq_empty_of_isEmpty [T2Space M] [IsManifold I ∞ M] {D : PD}
    {o : D.Orientation} {f : D.Component → ℤ}
    {c : D.Component → Bool} {oM : Manifold.Orientation I M} {Λ : Skein.FramedLink I M}
    [IsEmpty D.Component] (h : IsPairDiagram D o f c M oM Λ) : Λ = ∅ := by
  obtain ⟨k, l, L, T, e, g, -, ⟨he, -⟩, -, -, hΛ⟩ := h
  have hkl : k + l = 0 := by
    by_contra hne
    exact isEmptyElim (he.2 ⟨0, Nat.pos_of_ne_zero hne⟩).choose
  have hl : l = 0 := by omega
  subst hl
  rw [Skein.FramedLink.eq_empty_iff, hΛ]
  simp [Skein.bandSet]

/-- The units of `ℂ` contain a primitive `n`-th root of unity for every `n ≠ 0`. -/
theorem exists_isPrimitiveRoot_units (n : ℕ) (hn : n ≠ 0) : ∃ A : ℂˣ, IsPrimitiveRoot A n := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn
  exact ⟨(hζ.isUnit hn).unit, IsPrimitiveRoot.coe_units_iff.1 (by simpa using hζ)⟩

end WRT
