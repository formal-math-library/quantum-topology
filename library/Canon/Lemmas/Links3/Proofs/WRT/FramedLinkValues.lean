import Canon.Bridge.Proofs.BHMV.PairSum
import Canon.Bridge.Proofs.WRT.Values
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PairValueUniv
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SurgeryValue
import Canon.Other.Proofs.Lemmas.Skein.Slide.KirbyValue
import Canon.Published3.WRT.SurgeryValue
import Canon.Published3.WRT.Theta
import Canon.WRT.LinkValue

/-!
# Surgery values of framed links: two versions that agree

The proofs about the invariants of 3-manifolds give a framed link `F` in space by curves with vector
fields and read its values `θ_p`, `τ_ζ` and `⟨·⟩'_r` from a diagram whose blackboard framing is that
of `F`.  The official values belong to a framed link `L` in the 3-sphere, given by curves and
integers, and are read from a diagram with the framings written on its components.  If `F`, moved to
the sphere, is isotopic to `L` and has the same framings, then the values agree.

## Main results

In the namespace `Published3.Links.FramedLinkValues`:

* `isThetaValue_iff`, `thetaValue_eq`: the invariant `θ_p` of a link and the number of a diagram.
* `isWRTValue_iff`: the invariant `τ_ζ`, whose fourth root `a` of `ζ` is the negative of the
  variable of the Kauffman bracket.
* `isSO3RTValue_iff`, `pairDiagramValue_eq`: for odd `r` the `SO(3)` invariant `⟨·⟩'_r` of a link
  and the number of a diagram.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Canon Canon.LinkDiagram Diagram

namespace Published3.Links.FramedLinkValues

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F : SpatialFramedLink} {e : Fin n ≃ Fin F.numComponents} {a : ℂˣ} {t : ℂ}
  {P : PD} {o : P.Orientation} {f : P.Component → ℤ} {D : LinkDiagram}

/-- **The invariant `τ_ζ`.** Let the framed link `F` in space, moved to the 3-sphere, be isotopic to
the official framed link `L` and have the same framings. For `r ≥ 1` the values of `F` at the fourth
root `a` of `ζ` are those of `L` at the variable `-a` of the Kauffman bracket. -/
theorem isWRTValue_iff {r : ℕ} (hr : 1 ≤ r)
    (hL : L.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink e).toSphere)
    (hf : ∀ i, F.framingNumber (e i) = L.framing i) :
    F.IsWRTValue r a t ↔ _root_.WRT.IsLinkValue r (-a) L t := by
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  rw [hD.isWRTValue_iff]
  rcases eq_or_lt_of_le hr with rfl | hr'
  · simp [_root_.WRT.IsLinkValue, LinkDiagram.wrtValue]
  · exact ((_root_.WRT.isLinkSum_and_isLinkValue_iff a hr' hL hf hD).2 t).symm

/-- **The number `θ_p` of a diagram.** Let `D` be a diagram whose blackboard framing is that of the
framed link `F` in space, and let `(P, o)` with the integers `f` be an official diagram of the same
framed link, moved to the 3-sphere. Then the two numbers `θ_p` are equal. -/
theorem thetaValue_eq (hP : P.IsFramedDiagramOfSphere o f L)
    (hL : L.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink e).toSphere)
    (hf : ∀ i, F.framingNumber (e i) = L.framing i) (hD : D.RepresentsFramed F) (p : ℕ) :
    WRT.thetaValue p a P o f = D.thetaValue p a := by
  obtain ⟨G, b, D', hG, hfG, hD', hs, hp, hq⟩ := _root_.WRT.exists_colouredSum_and_inertia_eq hP
  rw [← hD'.thetaValue_eq hD (_root_.WRT.isIsotopicUnoriented_of_isotopicB_toSphere hG hL hfG hf),
    WRT.thetaValue, LinkDiagram.thetaValue, hs, hp, hq,
    (_root_.WRT.colouredStabilizer_eq_kirbyBracket_curl _ _).1,
    (_root_.WRT.colouredStabilizer_eq_kirbyBracket_curl _ _).2]

/-- **The invariant `θ_p`.** Let the framed link `F` in space, moved to the 3-sphere, be isotopic to
the official framed link `L` and have the same framings. For `p ≥ 3` the values of `F` are the
official values of `L`. -/
theorem isThetaValue_iff {p : ℕ} (hp : 3 ≤ p)
    (hL : L.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink e).toSphere)
    (hf : ∀ i, F.framingNumber (e i) = L.framing i) :
    F.IsThetaValue p a t ↔ WRT.IsThetaValue p a L t := by
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  rw [hD.isThetaValue_iff]
  constructor
  · rintro rfl
    obtain ⟨P, o, f, hP⟩ := _root_.WRT.exists_isFramedDiagramOfSphere L
    exact ⟨hp, P, o, f, hP, (thetaValue_eq hP hL hf hD p).symm⟩
  · rintro ⟨-, P, o, f, hP, rfl⟩
    exact thetaValue_eq hP hL hf hD p

/-- **The number `⟨·⟩'_r` of a diagram.** Let `D` be a diagram whose blackboard framing is that of
the framed link `F` in space, and let `(P, o)` with the integers `f` be an official diagram of the
same framed link, moved to the 3-sphere. For odd `r` the two numbers of the `SO(3)` invariant are
equal. -/
theorem pairDiagramValue_eq {r : ℕ} (hr : Odd r) (hP : P.IsFramedDiagramOfSphere o f L)
    (hL : L.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink e).toSphere)
    (hf : ∀ i, F.framingNumber (e i) = L.framing i) (hD : D.RepresentsFramed F) :
    _root_.WRT.pairDiagramValue r a P o f (fun _ => true) = D.so3RTValue r a := by
  obtain ⟨K, D₀, comp, par, e', hiso, hproj, hm, he, hfe⟩ := hP
  obtain ⟨g, hg, hfg⟩ :=
    SpatialFramedLink.exists_framingNumber_eq_apply K.toPeriodOne L.framing
  let G : SpatialFramedLink := ⟨K.toPeriodOne, g, hg⟩
  obtain ⟨D', hD'⟩ := G.exists_representsFramed
  have hG : L.toLink.IsotopicB (Knot.Link.ofPeriodOne G.toLink (Equiv.refl (Fin n))).toSphere := by
    rw [show Knot.Link.ofPeriodOne G.toLink (Equiv.refl (Fin n)) = K from
      Knot.Link.ofPeriodOne_toPeriodOne K]
    exact hiso
  have hn : D'.numComponents = n := hD'.represents.numComponents_eq
  obtain ⟨M, rfl⟩ := id hr
  refine (_root_.WRT.pairDiagramValue_eq_threadValue (k := n) (l := 0) hm hproj e' he
    (c := fun _ => true) (hg := hg) (fun a => ⟨fun _ => ⟨e' a, rfl⟩, fun _ => rfl⟩)
    (fun a => (hfg (e' a)).trans (hfe a).symm) _ a).trans ?_
  rw [← hD'.so3RTValue_eq hD (_root_.WRT.isIsotopicUnoriented_of_isotopicB_toSphere hG hL hfg hf),
    LinkDiagram.so3RTValue, hn, hD'.indices_eq_inertia.1, hD'.indices_eq_inertia.2, bhmvKappa,
    pairBracket_univ_of_odd _ hr, hD'.bracketEval_evenKirbyBracket_eq,
    show (2 * M + 1 - 1) / 2 = M by omega, ← Skein.levelKirbyColour_odd]
  refine congrArg₂ (· * ·) rfl (congrArg _ (funext fun i => ?_))
  exact Fin.addCases (fun j => Fin.addCases_left j) (fun j => j.elim0) i

/-- **The `SO(3)` invariant `⟨·⟩'_r`.** Let the framed link `F` in space, moved to the 3-sphere, be
isotopic to the official framed link `L` and have the same framings. For odd `r` the values of `F`
are the official values of `L`. -/
theorem isSO3RTValue_iff {r : ℕ} (hr : Odd r)
    (hL : L.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink e).toSphere)
    (hf : ∀ i, F.framingNumber (e i) = L.framing i) :
    F.IsSO3RTValue r a t ↔ WRT.IsSurgeryValue r a L t := by
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  rw [hD.isSO3RTValue_iff]
  constructor
  · rintro rfl
    obtain ⟨P, o, f, hP⟩ := _root_.WRT.exists_isFramedDiagramOfSphere L
    exact ⟨P, o, f, hP, (pairDiagramValue_eq hr hP hL hf hD).symm⟩
  · rintro ⟨P, o, f, hP, rfl⟩
    exact pairDiagramValue_eq hr hP hL hf hD

end Published3.Links.FramedLinkValues

end
