/-
The gl₂ homology of the cables of a framed link in space, as Khovanov homology of their diagrams.
-/
import Canon.Lemmas.BarNatan.CodeHomology
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.FieldRank
import Canon.Lemmas.Khovanov.Odd.ChainOfDiagrams
import Canon.Lemmas.Lasagna.GlTwo.Framing.VerticalNumber
import Canon.Lemmas.Lasagna.ShellLaw
import Canon.Lemmas.Lasagna.Twist.ToRecord
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror
import Canon.Lemmas.FurtherNotions.AlternatingFraming
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.KinkedUnlink

/-!
# The homology of the cables of a framed link in space

In a lasagna algebra of `KhR₂` over a field of characteristic zero the space of a framed link of the
3-sphere has, bidegree by bidegree, the dimension of the rational Khovanov homology of every diagram
of the mirror image of the link, moved by its framing number.  This holds for the framed cables
along a tube of a link in space, with any number of components.

## Main results

* `RefinedNotions.finrank_space_eq`: **the homology of a framed link**.
* `RefinedNotions.finrank_space_framedCable`: **the homology of framed cables**.
-/

open scoped Manifold ContDiff
open Metric Module FoamCat FoamCat.KirbyColour Lasagna
open _root_.Diagram (PD)

noncomputable section

namespace RefinedNotions

open Lasagna.GlTwo in
/-- Links with the same directions are isotopic, up to the numbering. -/
theorem exists_isotopic_sublink_of_tangents_eq {n m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : RoundLink.tangents ⟨n, L⟩ = RoundLink.tangents ⟨m, L'⟩) :
    ∃ e : Fin n ≃ Fin m, (L'.sublink e.toEmbedding).IsotopicB L := by
  have himage : RoundLink.IsImage
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) ⟨n, L⟩ ⟨m, L'⟩ := by
    refine RoundLink.isImage_of_tangents (fun v hv => ?_) ?_
    · rw [← h]
      simpa [tangentMap_id] using hv
    · rw [← RoundLink.proj_image_tangents, ← h, RoundLink.proj_image_tangents]
      simp
  obtain ⟨e, θ, hθ⟩ := himage
  exact ⟨e, Knot.Link.isotopic_of_reparam θ (fun i => (hθ i).1) (fun i => (hθ i).2.1)
    (fun i => (hθ i).2.2.1) fun i t => (hθ i).2.2.2 t⟩

/-- A link is isotopic to its image under the end of an isotopy. -/
theorem isotopic_mapDiffeo {n : ℕ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : Manifold.IsSmoothlyIsotopicRefl g)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    L.IsotopicB (L.mapDiffeo g) := by
  obtain ⟨ψ, hψ, h0, h1⟩ := h.exists_family
  have hs : Knot.Link.IsSmoothFamily fun u => L.mapDiffeo (ψ u) := fun i =>
    hψ.comp (contMDiff_fst.prodMk ((L.contMDiff i).comp contMDiff_snd))
  have e0 : L.mapDiffeo (ψ 0) = L := Knot.Link.ext fun i t => h0 _
  have e1 : L.mapDiffeo (ψ 1) = L.mapDiffeo g := Knot.Link.ext fun i t => h1 _
  simpa only [e0, e1] using Knot.Link.isotopic_of_isSmoothFamily hs 0 1

variable {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2} {n : ℕ}

/-- **The homology of a framed link**: in a lasagna algebra of `KhR₂` over a field of characteristic
zero a framed link `K` has in the bidegree `(h, j)` the dimension of the rational Khovanov homology
`H^{h,-j-w}` of every diagram of its mirror image, `w` being the framing number. -/
theorem finrank_space_eq (hA : A.IsKhRTwo) {K : SphereLink}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : K.tangents = GlTwo.RoundLink.tangents ⟨n, L⟩) {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o L.sphereMirror) (h j : ℤ) :
    FiniteDimensional k (A.space K (h, j)) ∧ finrank k (A.space K (h, j)) =
      finrank ℚ (KhovanovB.homology ℚ P o h (-j - GlTwo.framingNumber K)) := by
  classical
  obtain ⟨g, D, F, K', hg, hD, hv, hmap⟩ := exists_isotopic_verticalMirror K
  have htan : GlTwo.RoundLink.tangents ⟨F.n, F.link.mirror.toSphere⟩ =
      GlTwo.RoundLink.tangents ⟨n, L.mapDiffeo g⟩ := by
    rw [GlTwo.RoundLink.tangents_mapDiffeo, ← hK, hmap.1, hv.1]
    rfl
  obtain ⟨e, he⟩ := exists_isotopic_sublink_of_tangents_eq htan
  obtain rfl : F.n = n := by simpa using Fintype.card_congr e
  have hP' : P.IsDiagramOfSphere o F.link.toSphere := by
    obtain ⟨σ, hσ⟩ := (isotopic_mapDiffeo hg L).equivalent.trans ⟨e, he⟩
    have h' := LinkPoly.MortonCromwell.isotopic_sphereMirror hσ
    rw [LinkPoly.MortonCromwell.toSphere_mirror,
      LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq] at h'
    exact FurtherProofs.RationalSurgery.Diagram.PD.IsDiagramOfSphere.of_equivalent hP ⟨σ, h'⟩
  have hchain := PD.IsDiagramOfSphere.planarChain_of_isotopic (Knot.Link.IsotopicB.refl _)
    ⟨F.link, Knot.Link.IsotopicB.refl _, F.diagram, ⟨F.comp, F.par, F.isMarking⟩,
      F.isProjectionOf.isDiagramOf⟩ hP'
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨f, -⟩ := hA.shellLaw so
  let E : A.space K (h, j) ≃ₗ[k] (khRTwoPart so D (h, j)).baseChange k :=
    A.transport g (preserves_of_isotopicRefl hg) _ K' hmap (h, j) ≪≫ₗ f D F hD K' hv (h, j)
  rw [GlTwo.framingNumber_mapped (preserves_of_isotopicRefl hg) hmap,
    GlTwo.framingNumber_eq_of_isVerticalMirror F hv]
  set i := -j - ((D.numNegative : ℤ) - D.numPositive)
  obtain ⟨e₁⟩ := D.nonempty_khovanovHomologyPart_linearEquiv (so D) h i
  obtain ⟨e₂⟩ := KhovanovB.nonempty_homologyEquiv_of_planarChain ℤ hchain h i
  have := KhovanovB.finite_homology_int D.toCode.1 D.toCode.2 h i
  have : Module.Finite ℤ (khRTwoPart so D (h, j)) := Module.Finite.equiv e₁.symm
  obtain ⟨hfin, hrank⟩ :=
    Submodule.finiteDimensional_baseChange_and_finrank_eq k (khRTwoPart so D (h, j))
  refine ⟨Module.Finite.equiv E.symm, ?_⟩
  rw [E.finrank_eq, hrank, KhovanovB.finrank_homology_rat]
  exact (e₁.trans e₂).finrank_eq

/-- **The homology of framed cables**: in a lasagna algebra of `KhR₂` over a field of characteristic
zero a framed cable of a link in space has in the bidegree `p` the dimension of the rational
Khovanov homology of every diagram of its mirror image, in the height `p.1` and the degree
`-p.2 - w`, where `w` is the framing number of the cable. -/
theorem finrank_space_framedCable (hA : A.IsKhRTwo)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L) (m : Fin n → ℕ)
    {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o (alternatingCable T m).toSphere.sphereMirror) (p : ℤ × ℤ) :
    FiniteDimensional k (A.space (framedCable T m) p) ∧
      finrank k (A.space (framedCable T m) p) = finrank ℚ (KhovanovB.homology ℚ P o p.1
        (-p.2 - GlTwo.framingNumber (framedCable T m))) :=
  finrank_space_eq hA (K := framedCable T m) (L := (alternatingCable T m).toSphere) rfl hP p.1 p.2

end RefinedNotions

end
