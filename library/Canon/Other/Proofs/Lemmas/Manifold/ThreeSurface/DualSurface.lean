import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TracedLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TracedSides
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TracedSurface

/-!
# The surface dual to an action on a tree with prescribed trace

An action of the fundamental group of an irreducible compact 3-manifold on a tree, with labels on
the boundary that change by an edge across some curves, gives a π₁-injective surface without
spheres that meets the boundary parallel to the curves, labelled by edges, its complement by
vertices, with the given labels on the boundary.

## Main results

* `Canon.exists_dualSurface`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V]

/-- Let the boundary of a compact 3-manifold in which spheres bound balls be labelled by the
vertices of a tree off the zeros of `σ` in `U`, the labels changing from the ends `La` to the ends
`Lb` of positive edges where `σ` changes sign, which it does near each point of a strip. Then a
π₁-injective surface without spheres meets the boundary in a parallel level `σ = s`, with labels of
the complement and of itself equal to the given ones on the boundary; its edges are edges, and on
a component meeting the boundary the two halves of every ball at a point carry the two ends. -/
theorem exists_dualSurface [CompactSpace M] [T2Space M] [PathConnectedSpace M]
    (hirr : ∀ S : Set M, IsSmoothTwoSidedSurface S → ∀ x ∈ S,
      Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        BoundsBall (connectedComponentIn S x))
    {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T) {pos : V → V → Prop}
    (hpos : ∀ (g : FundamentalGroup M x₀) u v, pos (g • u) (g • v) ↔ pos u v)
    (hposiff : ∀ u v, T.Adj u v → (pos u v ↔ ¬ pos v u))
    {U : Set M} (hU : IsOpen U) {σ : M → ℝ} (hσ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ σ U)
    (hσI : ∀ x ∈ U, σ x ∈ Ioo (-1) 1) {δ : ℝ} (hδ : 0 < δ)
    (hK : IsCompact {x ∈ U ∩ manifoldBoundary 3 M | |σ x| ≤ δ})
    (hcross : ∀ x ∈ U ∩ manifoldBoundary 3 M, |σ x| < δ → ∀ O : Set M, IsOpen O → x ∈ O →
      ∃ a ∈ O ∩ manifoldBoundary 3 M, ∃ b ∈ O ∩ manifoldBoundary 3 M, σ a < σ x ∧ σ x < σ b)
    (La Lb : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) U)
    (hab : ∀ x hx p, T.Adj (La.toFun x hx p) (Lb.toFun x hx p) ∧
      pos (La.toFun x hx p) (Lb.toFun x hx p))
    (L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v)
      (manifoldBoundary 3 M \ {x ∈ U | σ x = 0}))
    (hLa : ∀ x hx₀ (hx : x ∈ U), σ x < 0 → ∀ p, L₀.toFun x hx₀ p = La.toFun x hx p)
    (hLb : ∀ x hx₀ (hx : x ∈ U), 0 < σ x → ∀ p, L₀.toFun x hx₀ p = Lb.toFun x hx p) :
    ∃ s : ℝ, |s| < δ ∧ ∃ S : Set M, IsSmoothTwoSidedSurface S ∧
      S ∩ manifoldBoundary 3 M = {x ∈ U ∩ manifoldBoundary 3 M | σ x = s} ∧
      IsPi1Injective S ∧
      (∀ x ∈ S, IsEmpty
        (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      ∃ (Lc : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Sᶜ)
        (Ls : Labelling (fun (g : FundamentalGroup M x₀) (e : V × V) => g • e) S),
        (∀ x hx p, T.Adj (Ls.toFun x hx p).1 (Ls.toFun x hx p).2) ∧
        (∀ x (hx : x ∈ S), x ∈ manifoldBoundary 3 M → ∀ (hU : x ∈ U) p,
          Ls.toFun x hx p = (La.toFun x hU p, Lb.toFun x hU p)) ∧
        (∀ x (hx : x ∈ Sᶜ), x ∈ manifoldBoundary 3 M → ∀ (hU : x ∈ U) p,
          (σ x < s → Lc.toFun x hx p = La.toFun x hU p) ∧
            (s < σ x → Lc.toFun x hx p = Lb.toFun x hU p)) ∧
        (∀ x (hx : x ∈ Sᶜ) (hx₀ : x ∈ manifoldBoundary 3 M \ {x ∈ U | σ x = 0}),
          (x ∈ U → δ < |σ x|) → ∀ p, Lc.toFun x hx p = L₀.toFun x hx₀ p) ∧
        ∀ x (hx : x ∈ S), (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty →
          ∀ O A B, IsSurfaceHalves S O A B → x ∈ O → HalvesMatch Lc Ls O A B x hx := by
  obtain ⟨s, hs, S₁, hS₁, htr₁, Lc₁, Ls₁, hadj₁, he₁, hv₁, hout₁⟩ :=
    exists_tracedLevel hT hadj hpos hposiff hU hσ hσI hδ hK La Lb hab L₀ hLa hLb
  -- the edges as a type of their own
  let Le₁ : Labelling (smulEdge hadj) S₁ :=
    { toFun := fun x hx p => ⟨Ls₁.toFun x hx p, hadj₁ x hx p⟩
      map_loop := fun x hx g p => Subtype.ext (Ls₁.map_loop x hx g p)
      map_path := fun x y hx hy p η hη => Subtype.ext (Ls₁.map_path x y hx hy p η hη) }
  obtain ⟨S, hS, htr, hinj, hns, Lc, Le, hc, hs'⟩ :=
    hS₁.exists_reduced_keeping_boundary hirr Lc₁ Le₁
  let Ls : Labelling (fun (g : FundamentalGroup M x₀) (e : V × V) => g • e) S :=
    { toFun := fun x hx p => (Le.toFun x hx p).1
      map_loop := fun x hx g p => congrArg Subtype.val (Le.map_loop x hx g p)
      map_path := fun x y hx hy p η hη => congrArg Subtype.val (Le.map_path x y hx hy p η hη) }
  have hmem : ∀ x ∈ manifoldBoundary 3 M, (x ∈ S ↔ x ∈ S₁) := fun x hx =>
    ⟨fun h => (htr.le ⟨h, hx⟩).1, fun h => (htr.ge ⟨h, hx⟩).1⟩
  have hedge : ∀ x (hx : x ∈ S), x ∈ manifoldBoundary 3 M → ∀ (hxU : x ∈ U) p,
      Ls.toFun x hx p = (La.toFun x hxU p, Lb.toFun x hxU p) := fun x hx hxb hxU p =>
    (congrArg Subtype.val (hs' x hx ((hmem x hxb).1 hx) hxb p)).trans
      (he₁ x ((hmem x hxb).1 hx) hxb hxU p)
  have hvert : ∀ x (hx : x ∈ Sᶜ), x ∈ manifoldBoundary 3 M → ∀ (hxU : x ∈ U) p,
      (σ x < s → Lc.toFun x hx p = La.toFun x hxU p) ∧
        (s < σ x → Lc.toFun x hx p = Lb.toFun x hxU p) := fun x hx hxb hxU p => by
    have hx₁ : x ∈ S₁ᶜ := fun h => hx ((hmem x hxb).2 h)
    rw [hc x hx hx₁ hxb p]
    exact hv₁ x hx₁ hxb hxU p
  refine ⟨s, hs, S, hS, htr.trans htr₁, hinj, hns, Lc, Ls,
    fun x hx p => (Le.toFun x hx p).2, hedge, hvert,
    fun x hx hx₀ hout p => ?_, fun x hx hmeet O A B hO hxO => ?_⟩
  · have hx₁ : x ∈ S₁ᶜ := fun h => hx ((hmem x hx₀.1).2 h)
    rw [hc x hx hx₁ hx₀.1 p]
    exact hout₁ x hx₁ hx₀ hout p
  -- a point of the trace has both ends next to it
  set C := connectedComponentIn S x
  have hCS : C ⊆ S := connectedComponentIn_subset S x
  obtain ⟨y, hyC, hyb⟩ := hmeet
  obtain ⟨⟨hyU, -⟩, hys⟩ := (htr.trans htr₁).le ⟨hCS hyC, hyb⟩
  have hne : ∀ (hy : y ∈ S) p, (Ls.toFun y hy p).1 ≠ (Ls.toFun y hy p).2 := fun hy p =>
    ((Le.toFun y hy p).2).ne
  refine hS.halvesMatch_of_seed (Lc := Lc) (Ls := Ls) hx hO hxO hyC fun hy p =>
    ⟨hne hy p, fun N hN hyN => ?_⟩
  obtain ⟨O', A', B', hyO', hsub, h'⟩ :=
    hS.exists_isSurfaceHalves hy (hN.inter hU) ⟨hyN, hyU⟩
  obtain ⟨a, ⟨haO, hab'⟩, b, ⟨hbO, hbb⟩, hlt, hgt⟩ :=
    hcross y ⟨hyU, hyb⟩ (hys ▸ hs) O' h'.isOpen hyO'
  rw [hys] at hlt hgt
  have haS : a ∈ Sᶜ := fun h => hlt.ne ((htr.trans htr₁).le ⟨h, hab'⟩).2
  have hbS : b ∈ Sᶜ := fun h => hgt.ne' ((htr.trans htr₁).le ⟨h, hbb⟩).2
  obtain ⟨η, hη⟩ := h'.isPathConnected.joinedIn y hyO' a haO
  obtain ⟨η', hη'⟩ := h'.isPathConnected.joinedIn y hyO' b hbO
  refine ⟨a, b, haS, hbS, η, η', fun t => (hsub (hη t)).1, fun t => (hsub (hη' t)).1, ?_, ?_⟩
  · rw [(hvert a haS hab' (hsub haO).2 _).1 hlt, hedge y hy hyb hyU p,
      La.map_path y a hyU _ p η fun t => (hsub (hη t)).2]
  · rw [(hvert b hbS hbb (hsub hbO).2 _).2 hgt, hedge y hy hyb hyU p,
      Lb.map_path y b hyU _ p η' fun t => (hsub (hη' t)).2]

end Canon

end
