/-
New ribbons on a ribbon diagram without coupons, and smooth families of them.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Family

/-!
# New ribbons on a diagram without coupons

The ribbons of a ribbon diagram without coupons are replaced by other framed curves, numbered by
the same graph, that agree with the old ones near the ends of the ribbons. If the new curves are
embedded, pairwise disjoint and lie in the open cube, the result is a diagram with the same
graph, the same colours, the same bottom and the same top. If the new curves depend smoothly on
a parameter of an open interval, the tangles of the diagrams of any two parameters are fixed-end
isotopic.

* `RibbonGraphB.Diagram.exists_hasStrands_of_strands`: the diagram with the new ribbons.
* `RibbonGraphB.Diagram.exists_fixedEndIsotopic_of_strandFamily`: the isotopy along a family.

No diagram is assumed at the intermediate parameters: only the curves are given.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- **New ribbons on a diagram without coupons.** Let `E` be a diagram without coupons, and let
`γ r` be smooth curves with smooth vector fields `ν r`, one for each ribbon `r` of `E`, of
period `1` for the annuli. Suppose that near both ends of every ribbon that is not an annulus
they agree with the ribbon and its framing; that two points of the curves at parameters of
`[0, 1]` agree only for the same curve, at the same parameter or at the two ends of an annulus;
that the velocity of every curve and its vector field are linearly independent on `[0, 1]`; and
that the points of the curves lie in the open cube, except the two ends of the curves that are
not annuli. Then there is a diagram with the same graph and colours whose ribbons are the
curves `γ r`, framed by `ν r`. -/
theorem exists_hasStrands_of_strands (E : Diagram A B) (h0 : E.graph.coupons = 0)
    {γ ν : Fin E.graph.ribbons → ℝ → ℝ × ℝ × ℝ} (hγ : ∀ r, ContDiff ℝ ∞ (γ r))
    (hν : ∀ r, ContDiff ℝ ∞ (ν r))
    (hper : ∀ r, E.graph.annular r = true →
      Function.Periodic (γ r) 1 ∧ Function.Periodic (ν r) 1)
    (hend : ∀ r, E.graph.annular r = false → ∀ e : Bool,
      γ r =ᶠ[𝓝 (level e)] E.strand r ∧ ν r =ᶠ[𝓝 (level e)] E.framing r)
    (hinj : ∀ r r' s s', s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 → γ r s = γ r' s' →
      r = r' ∧ (s = s' ∨ E.graph.annular r = true ∧ |s - s'| = 1))
    (hind : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (γ r) s, ν r s])
    (hcube : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.graph.annular r = false → s ∈ Ioo (0 : ℝ) 1) →
      γ r s ∈ openCube) :
    ∃ E' : Diagram A B, ∃ h : E'.HasStrands E.graph γ ν,
      ∀ r, E'.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r := by
  refine ⟨{
    graph := E.graph
    colouring := E.colouring
    strand := γ
    framing := ν
    plaque := E.plaque
    boundary_covered := fun top p hp => by
      obtain ⟨e, he, he'⟩ := E.boundary_covered top p hp
      refine ⟨e, he, ?_⟩
      rw [(hend e.1 he.1 e.2).1.self_of_nhds]
      exact he'
    plaque_upward := E.plaque_upward
    strand_contDiff := hγ
    framing_contDiff := hν
    plaque_contDiff := E.plaque_contDiff
    framing_independent := hind
    plaque_immersion := E.plaque_immersion
    annular_periodic := hper
    strand_injective := fun r r' s s' hs hs' h => hinj r r' s s' hs hs' h
    plaque_injective := E.plaque_injective
    strand_plaque := fun r c => (Fin.cast h0 c).elim0
    legs_attached := fun c => (Fin.cast h0 c).elim0
    strand_mem_openCube := fun r s hs h => by
      refine hcube r s hs fun hr =>
        ⟨lt_of_le_of_ne hs.1 fun h0s => ?_, lt_of_le_of_ne hs.2 fun h1s => ?_⟩
      · exact h false ⟨hr, fun c => (Fin.cast h0 c).elim0⟩ (by simp [level, ← h0s])
      · exact h true ⟨hr, fun c => (Fin.cast h0 c).elim0⟩ (by simp [level, h1s])
    plaque_mem_openCube := E.plaque_mem_openCube
    free_end := fun e he => by
      obtain ⟨top, p, hp, hcol, hdir, hv⟩ := E.free_end e he
      refine ⟨top, p, hp, hcol, hdir, ?_⟩
      obtain ⟨h1, h2⟩ := hend e.1 he.1 e.2
      refine ⟨by rw [h1.self_of_nhds]; exact hv.1, by rw [h2.self_of_nhds]; exact hv.2.1, ?_⟩
      filter_upwards [hv.2.2, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with s hs hs1 hs2
      rw [hs1, hs2, h2.self_of_nhds]
      exact hs }, ⟨rfl, fun r t => ⟨rfl, rfl⟩⟩, fun r => rfl⟩

/-- **A smooth family of new ribbons.** Let `E` be a diagram without coupons between centred
boundaries, and let `γ r (s, ·)` be curves with vector fields `ν r (s, ·)`, one for each ribbon
`r` of `E`, jointly smooth for the parameter `s` in an open interval. Suppose that for every
parameter of the interval the curves satisfy the hypotheses of
`RibbonGraphB.Diagram.exists_hasStrands_of_strands`. Then for any two parameters of the interval
there are diagrams with the graph and the colours of `E` whose ribbons are the curves of these
parameters, and the tangles of the two diagrams are fixed-end isotopic. -/
theorem exists_fixedEndIsotopic_of_strandFamily (hA : A.IsCentred) (hB : B.IsCentred)
    (E : Diagram A B) (h0 : E.graph.coupons = 0) {a b : ℝ}
    {γ ν : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ r, ContDiffOn ℝ ∞ (γ r) (Ioo a b ×ˢ univ))
    (hν : ∀ r, ContDiffOn ℝ ∞ (ν r) (Ioo a b ×ˢ univ))
    (hper : ∀ s ∈ Ioo a b, ∀ r, E.graph.annular r = true →
      Function.Periodic (fun t => γ r (s, t)) 1 ∧ Function.Periodic (fun t => ν r (s, t)) 1)
    (hend : ∀ s ∈ Ioo a b, ∀ r, E.graph.annular r = false → ∀ e : Bool,
      (fun t => γ r (s, t)) =ᶠ[𝓝 (level e)] E.strand r ∧
        (fun t => ν r (s, t)) =ᶠ[𝓝 (level e)] E.framing r)
    (hinj : ∀ s ∈ Ioo a b, ∀ r r' t t', t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      γ r (s, t) = γ r' (s, t') →
        r = r' ∧ (t = t' ∨ E.graph.annular r = true ∧ |t - t'| = 1))
    (hind : ∀ s ∈ Ioo a b, ∀ r, ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv (fun t => γ r (s, t)) t, ν r (s, t)])
    (hcube : ∀ s ∈ Ioo a b, ∀ r, ∀ t ∈ Icc (0 : ℝ) 1,
      (E.graph.annular r = false → t ∈ Ioo (0 : ℝ) 1) → γ r (s, t) ∈ openCube)
    {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b) :
    ∃ F F' : Diagram A B,
      ∃ h : F.HasStrands E.graph (fun r t => γ r (s, t)) (fun r t => ν r (s, t)),
      ∃ h' : F'.HasStrands E.graph (fun r t => γ r (s', t)) (fun r t => ν r (s', t)),
      (∀ r, F.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r) ∧
      (∀ r, F'.colouring.ribbon (h'.ribbon r) = E.colouring.ribbon r) ∧
      ∀ {n k : ℕ} {T T' : FramedTangleB n k}, F.IsTangle T → F'.IsTangle T' →
        T.FixedEndIsotopic T' := by
  have hslice : ∀ {f : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiffOn ℝ ∞ f (Ioo a b ×ˢ univ) →
      ∀ x ∈ Ioo a b, ContDiff ℝ ∞ fun t => f (x, t) := fun {f} hf x hx =>
    hf.comp_contDiff (contDiff_const.prodMk contDiff_id) fun t => ⟨hx, mem_univ _⟩
  have hE : ∀ x ∈ Ioo a b, ∃ D : Diagram A B,
      ∃ h : D.HasStrands E.graph (fun r t => γ r (x, t)) (fun r t => ν r (x, t)),
        ∀ r, D.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r := fun x hx =>
    E.exists_hasStrands_of_strands h0 (fun r => hslice (hγ r) x hx)
      (fun r => hslice (hν r) x hx) (hper x hx) (hend x hx) (hinj x hx) (hind x hx) (hcube x hx)
  obtain ⟨F, h, hcol⟩ := hE s hs
  obtain ⟨F', h', hcol'⟩ := hE s' hs'
  refine ⟨F, F', h, h', hcol, hcol', fun {n k T T'} hT hT' => ?_⟩
  exact IsTangle.fixedEndIsotopic_of_hasStrands h0 hA hB hγ hν
    (fun x hx => (hE x hx).imp fun D hD => hD.1) hs hs' h h' hT hT'

end Diagram

end RibbonGraphB

end
