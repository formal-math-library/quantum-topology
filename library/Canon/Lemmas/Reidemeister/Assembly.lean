/-
Reidemeister's theorem for diagram codes: diagrams of one link differ by Reidemeister moves.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Reidemeister.InscribedLink
import Canon.Lemmas.Reidemeister.IsotopySlides
import Canon.Lemmas.Reidemeister.LabelledSlides
import Canon.Lemmas.Reidemeister.ReadOffIso

/-!
# Reidemeister's theorem for diagram codes

Two oriented diagram codes of the same link in `ℝ³` are related by relabellings and oriented
Reidemeister moves, and all codes of the sequence can be taken planar.  The proof follows
Reidemeister's original argument through polygons.

* Both diagrams are read off smooth links isotopic to the given one.  Polygons inscribed in these
  links with many vertices are in regular position and carry the same diagrams
  (`Reidemeister.GaussReadOff.exists_polyCurve_inscribed`), and the two families of inscribed
  polygons are joined by a chain of slides of one vertex through embedded polygons
  (`Reidemeister.exists_slideChain_of_isotopic`).
* The chain is replaced by a chain of slides whose shadows meet only finitely many single events,
  each of which is a Reidemeister move of the diagram
  (`Reidemeister.labelledEquivalent_of_slideChain`, used with no condition on the codes).

## Main results

* `Reidemeister.planarChain_of_slideChain`: polygons in regular position joined by slides have
  diagrams related by Reidemeister moves.
* `Diagram.PD.IsDiagramOf.planarChain`: two oriented codes of one link are joined by relabellings
  and oriented Reidemeister moves through planar codes.
* `Diagram.PD.IsDiagramOf.orientedReidemeisterEquivalent`,
  `Diagram.PD.IsDiagramOf.reidemeisterEquivalent`: the same without the record of planarity, and
  for the codes without directions.
-/

open Set Filter Topology

open scoped Manifold

namespace Reidemeister

open Diagram

/-! ### Slides -/

section Slides

variable {κ : Type*} [Finite κ] [DecidableEq κ] {m : ℕ}

/-- **Slides change the diagram by Reidemeister moves.**  Let two families of closed polygons in
space with at least four vertices each, both in regular position, be joined by a chain of slides
through embedded polygons.  Then the oriented diagram codes of any signed Gauss data with planar
codes read off the two families are related by relabellings and oriented Reidemeister moves, all
codes of the sequence being planar. -/
theorem planarChain_of_slideChain (hm : 4 ≤ m)
    {v w : κ × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (hv : Regular (cyclicNext κ m) v) (hw : Regular (cyclicNext κ m) w)
    (hvw : SlideChain (cyclicNext κ m) v w) {c c' : ℕ}
    {pt : Fin c → Bool → κ × ℝ} {sgn : Fin c → Bool} {nxt : Fin c × Bool → Fin c × Bool}
    {loops : ℕ} {pt' : Fin c' → Bool → κ × ℝ} {sgn' : Fin c' → Bool}
    {nxt' : Fin c' × Bool → Fin c' × Bool} {loops' : ℕ}
    (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops)
    (h' : GaussReadOff (fun _ => (m : ℝ)) (polyCurve w) pt' sgn' nxt' loops')
    [h.toGaussCode.Planar] [h'.toGaussCode.Planar] :
    PD.PlanarChain ⟨h.toGaussCode.toPD, h.toGaussCode.orientation⟩
      ⟨h'.toGaussCode.toPD, h'.toGaussCode.orientation⟩ := by
  have : NeZero m := ⟨by omega⟩
  have := h.labelledCode.planar
  have := h'.labelledCode.planar
  refine (labelledEquivalent_of_slideChain (I := fun _ => True) hm isOpen_univ
    keptByTriangle_true (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) hv h.isEmbedded (mem_univ v) hw h'.isEmbedded
    (Relation.ReflTransGen.mono (fun _ _ hs => ⟨hs, subset_univ _⟩) _ _ hvw) h h').planarChain

end Slides

/-! ### Diagrams of one link -/

variable {n : ℕ}

/-- **Gauss data of the inscribed polygons, as polygons.**  Let signed Gauss data with finitely
many crossings be read off a link in `ℝ³` whose vertical projection is a plane diagram.  For
every large `m` there is an offset `a` such that the polygons with `m` vertices on each component
inscribed in the link with this offset are in regular position, and the same data are read off
their curves. -/
theorem GaussReadOff.exists_polyCurve_inscribed {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) {C : Type*} [Finite C] {pt : C → Bool → Fin n × ℝ}
    {sgn : C → Bool} {nxt : C × Bool → C × Bool} {loops : ℕ}
    (h : GaussReadOff (fun _ => 2 * Real.pi) (fun i => L i) pt sgn nxt loops) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ (a : ℝ) (pt' : C → Bool → Fin n × ℝ),
      GaussReadOff (fun _ => (m : ℝ)) (polyCurve (inscribed m a (fun i => L i))) pt' sgn nxt
        loops ∧
      Regular (cyclicNext (Fin n) m) (inscribed m a (fun i => L i)) := by
  obtain ⟨N, hN⟩ := h.exists_interp_link hD
  refine ⟨max N 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hη : (0 : ℝ) < 2 * Real.pi / m := by positivity
  obtain ⟨a₀, δ, hδ, H⟩ := hN m (le_trans (le_max_left _ _) hm)
  obtain ⟨pt', hpt', -, hgrid⟩ := H a₀ (by rw [sub_self, abs_zero]; exact hδ.le)
  have h1 := hpt'.comp_add_mul a₀ hη
  have e1 : 2 * Real.pi / (2 * Real.pi / m) = m := by
    field_simp
  have e2 : (fun (i : Fin n) (x : ℝ) =>
      interp (2 * Real.pi / m) a₀ (L i) (a₀ + x * (2 * Real.pi / m))) =
      polyCurve (inscribed m a₀ (fun i => L i)) := by
    funext i x
    exact (polyCurve_inscribed (c := fun i => L i) L.periodic a₀ i x).symm
  rw [e1, e2] at h1
  refine ⟨a₀, _, h1, h1.regular fun c b K hK => hgrid c b K ?_⟩
  have hK' : ((pt' c b).2 - a₀) / (2 * Real.pi / m) = K := hK
  rw [div_eq_iff hη.ne'] at hK'
  exact le_antisymm (sub_le_iff_le_add'.1 hK'.le) (le_sub_iff_add_le'.1 hK'.ge)

end Reidemeister

namespace Diagram

namespace PD

open Reidemeister

variable {k : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
  {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}

/-- **Reidemeister's theorem for oriented codes, through planar codes.**  Any two oriented codes
that are diagrams of the same link in `ℝ³` are related by a finite sequence of relabellings and
oriented Reidemeister moves, all codes of the sequence being planar. -/
theorem IsDiagramOf.planarChain (h : P.IsDiagramOf o L) (h' : P'.IsDiagramOf o' L) :
    PlanarChain ⟨P, o⟩ ⟨P', o'⟩ := by
  obtain ⟨D, hP, L₁, hL₁, hD⟩ := h
  obtain ⟨D', hP', L₂, hL₂, hD'⟩ := h'
  have hiso : L₁.IsotopicB L₂ := hL₁.symm.trans hL₂
  obtain ⟨G, pt, hG, hPG⟩ := exists_gaussReadOff_isoCarrying_of_presents hP hD
  obtain ⟨G', pt', hG', hPG'⟩ := exists_gaussReadOff_isoCarrying_of_presents hP' hD'
  obtain ⟨N₁, H₁⟩ := hG.exists_polyCurve_inscribed hD
  obtain ⟨N₂, H₂⟩ := hG'.exists_polyCurve_inscribed hD'
  obtain ⟨N₃, H₃⟩ := exists_slideChain_of_isotopic hiso
  obtain ⟨a, q, hq, hreg⟩ := H₁ (max (max N₁ N₂) (max N₃ 4))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨a', q', hq', hreg'⟩ := H₂ (max (max N₁ N₂) (max N₃ 4))
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hm4 : 4 ≤ max (max N₁ N₂) (max N₃ 4) := le_trans (le_max_right _ _) (le_max_right _ _)
  have : NeZero (max (max N₁ N₂) (max N₃ 4)) := ⟨by omega⟩
  have hchain := H₃ (max (max N₁ N₂) (max N₃ 4)) (le_trans (le_max_left _ _) (le_max_right _ _))
    a a'
  have := hq.planar_of_regular hreg
  have := hq'.planar_of_regular hreg'
  have key := planarChain_of_slideChain hm4 hreg hreg' hchain hq hq'
  have hGp : G.Planar := hq.toGaussCode_eq G ▸ hq.planar_of_regular hreg
  have hGp' : G'.Planar := hq'.toGaussCode_eq G' ▸ hq'.planar_of_regular hreg'
  have hpl := G.isPlanar_toPD
  have hpl' := G'.isPlanar_toPD
  have key' := GaussCode.planarChain_of_eq (hq.toGaussCode_eq G) (hq'.toGaussCode_eq G') key
  exact ((PlanarChain.of_isoCarrying (hPG.iso.isPlanar_iff.2 hpl) hpl hPG).trans key').trans
    (PlanarChain.of_isoCarrying hpl' (hPG'.iso.isPlanar_iff.2 hpl') hPG'.symm)

/-- **Reidemeister's theorem for oriented codes** (the hard direction): any two oriented codes
that are diagrams of the same link in `ℝ³` are related by relabellings and oriented Reidemeister
moves. -/
theorem IsDiagramOf.orientedReidemeisterEquivalent (h : P.IsDiagramOf o L)
    (h' : P'.IsDiagramOf o' L) : OrientedReidemeisterEquivalent Set.univ ⟨P, o⟩ ⟨P', o'⟩ :=
  (h.planarChain h').orientedReidemeisterEquivalent

/-- **Reidemeister's theorem for codes** (the hard direction): any two codes that are diagrams of
the same link in `ℝ³`, with its direction, are related by relabellings and Reidemeister moves. -/
theorem IsDiagramOf.reidemeisterEquivalent (h : P.IsDiagramOf o L) (h' : P'.IsDiagramOf o' L) :
    P.ReidemeisterEquivalent P' :=
  (h.orientedReidemeisterEquivalent h').reidemeisterEquivalent

end PD

end Diagram
