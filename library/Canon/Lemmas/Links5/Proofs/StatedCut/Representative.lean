/-
State sums of a cut surface given by framed curves and by bands.
-/
import Canon.Lemmas.Links5.Proofs.StatedCut.Inner
import Canon.Lemmas.Links5.Proofs.StatedCut.StateSums
import Canon.Lemmas.Links5.Proofs.StatedCut.States
import Canon.Lemmas.Links5.Proofs.StatedCut.Wall
import Canon.Lemmas.Links5.Proofs.StatedTangle.Stack

/-!
# State sums of a cut surface

A surface is cut into pieces.  A tangle of framed curves with an inverse image in the pieces is
thickened by a tangle of bands which crosses the cuts vertically.  The sum over the compatible
states of the inverse image and the sum over the lifts of the tangle of bands are the same.

## Main results

* `Links5.finsum_isCutLift`: the two sums for the bands and for their cores.
* `Links5.exists_thickens_of_isPreimage`: the two sums for a tangle of framed curves.
* `Links5.exists_representative`: every class has representatives with the same sums.
-/

open Set Canon Skein
open Canon.Skein (TangleClass)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

universe u

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- **Sums over lifts and over compatible states.**  A function of the isotopy classes of the pieces
has the same sum over the lifts of a tangle of bands and over the compatible states of the pieces of
the tangle of its cores. -/
theorem finsum_isCutLift (h : G.IsCompatible T Tp π) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S.punctured × ℝ} {a : Fin m → ℝ × ℝ → S.punctured × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) c a)
    (hi : IsInner c (KRel.clampArc a)) (σ : Fin m → Bool → ℤˣ) {n₁ m₁ : Fin G.numPieces → ℕ}
    {c₁ : ∀ k, Fin (n₁ k) → ℝ × ℝ → (G.piece k).punctured × ℝ}
    {a₁ : ∀ k, Fin (m₁ k) → ℝ × ℝ → (G.piece k).punctured × ℝ}
    (hp₁ : ∀ k, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (G.piece k).punctured) (c₁ k) (a₁ k))
    (hi₁ : ∀ k, IsInner (c₁ k) (KRel.clampArc (a₁ k)))
    (hcut : ∀ k, IsCutInto (G.proj k) c a (c₁ k) (a₁ k))
    (o : ∀ k, Manifold.Orientation (𝓡∂ 2) (G.piece k).punctured) {N : Type*} [AddCommMonoid N]
    (f : (∀ k, TangleClass (G.piece k).punctured) → N) :
    ∑ᶠ T₁ ∈ {T₁ | StatedTangle.IsCutLift (fun k => G.proj k) (StatedTangle.ofParam hp σ) T₁},
        f (fun k => tangleClassEquiv (o k) (Quot.mk _ (T₁ k))) =
      ∑ s ∈ G.compatibleStates ⟨coreTangle hp.isTangleGerm_clampArc hi, fun q => σ q.1 q.2⟩
        fun k => coreTangle (hp₁ k).isTangleGerm_clampArc (hi₁ k),
        f fun k => TangleClass.mk ⟨coreTangle (hp₁ k).isTangleGerm_clampArc (hi₁ k), s k⟩ := by
  let L := fun (s : ∀ k, (coreTangle (hp₁ k).isTangleGerm_clampArc (hi₁ k)).End → ℤˣ) k =>
    StatedTangle.ofParam (hp₁ k) fun j b => s k (j, b)
  have hL : Function.Injective L := fun s s' hs => funext fun k => funext fun q => by
    have he : (fun j b => s k (j, b)) = fun j b => s' k (j, b) :=
      (hp₁ k).bandEnds_injective (congrArg (fun T₁ => T₁.1.2) (congrFun hs k))
    exact congrFun₂ he q.1 q.2
  have hset : {T₁ | StatedTangle.IsCutLift (fun k => G.proj k) (StatedTangle.ofParam hp σ) T₁} =
      L '' ↑(G.compatibleStates ⟨coreTangle hp.isTangleGerm_clampArc hi, fun q => σ q.1 q.2⟩
        fun k => coreTangle (hp₁ k).isTangleGerm_clampArc (hi₁ k)) :=
    Set.ext fun T₁ => isCutLift_iff h hp hi σ hp₁ hi₁ hcut
  rw [hset, finsum_mem_image hL.injOn, finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun s _ => congrArg f
    (funext fun k => tangleClassEquiv_mk (o k) (thickens_coreTangle (hp₁ k) (hi₁ k) _))

/-- **Thickenings of tangles with inverse images.**  A tangle of framed curves with an inverse image
in the pieces is thickened by a tangle of bands transverse to the cuts, and the functions of the
isotopy classes of the pieces have the same sum over the compatible states of the one and over the
lifts of the other. -/
theorem exists_thickens_of_isPreimage (h : G.IsCompatible T Tp π)
    {α : Canon.Skein.StatedTangle S.punctured}
    {β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured} (hβ : G.IsPreimage α.toTangle β)
    (o : ∀ k, Manifold.Orientation (𝓡∂ 2) (G.piece k).punctured) :
    ∃ K : StatedSurfaceTangle (𝓡∂ 2) S.punctured, Thickens α K ∧ K.IsWallTransverse G.offCutᶜ ∧
      ∀ {N : Type u} [AddCommMonoid N] (f : (∀ k, TangleClass (G.piece k).punctured) → N),
        ∑ᶠ K₁ ∈ {K₁ | StatedTangle.IsCutLift (fun k => G.proj k) K K₁},
            f (fun k => tangleClassEquiv (o k) (Quot.mk _ (K₁ k))) =
          ∑ s ∈ G.compatibleStates α β, f fun k => TangleClass.mk ⟨β k, s k⟩ := by
  obtain ⟨b, hb, hzero⟩ := G.exists_levelBands
  obtain ⟨c, a, hp, hal, hc, ha, hh⟩ := exists_isAlong_isVerticalCrossing hb hzero
    (Canon.Skein.isAdmissible_of_isPreimage hb (SurfaceGluing.mem_offCut_of_cutBands hzero)
      (fun c => ⟨c, (hzero c).subset⟩)
      (fun k x c y hx hxc hy => h.exists_sameBoundaryEdge_over hx hxc hy) hβ)
  have hal' := hal.clampArc
  have hi := hal'.isInner α.isTangleBand
  choose n₁ m₁ c₁ a₁ hp₁ hcut using exists_isCutInto h hp hc ha hh
  have hi₁ := fun k => (hcut k).isInner hp (hp₁ k) hi hc ha
  exact ⟨.ofParam hp fun j b => α.state (j, b), ⟨c, a, hp, hal, rfl⟩,
    ⟨_, _, c, a, _, hp, rfl, hc, ha, hh⟩,
    fun f => (finsum_isCutLift h hp hi _ hp₁ hi₁ hcut o f).trans (sum_eq_of_isBeside h
      α.isTangleBand (isTangleBand_coreFrame hp.isTangleGerm_clampArc hi) hal'.loop_core
      hal'.arc_core hal'.loop_side hal'.arc_side α.state f hβ
      (isPreimage_coreTangle hp hi hp₁ hi₁ hcut)).symm⟩

/-- **Representatives.**  Every class of stated tangles contains a tangle of framed curves with an
inverse image in the pieces which is thickened by a tangle of bands transverse to the cuts, and the
functions of the isotopy classes of the pieces have the same sum over the compatible states of the
one and over the lifts of the other. -/
theorem exists_representative (h : G.IsCompatible T Tp π)
    (α : Canon.Skein.StatedTangle S.punctured)
    (o : ∀ k, Manifold.Orientation (𝓡∂ 2) (G.piece k).punctured) :
    ∃ (α' : Canon.Skein.StatedTangle S.punctured)
      (β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured)
      (K : StatedSurfaceTangle (𝓡∂ 2) S.punctured),
      α.IsIsotopic α' ∧ G.IsPreimage α'.toTangle β ∧ Thickens α' K ∧
      K.IsWallTransverse G.offCutᶜ ∧
      ∀ {N : Type u} [AddCommMonoid N] (f : (∀ k, TangleClass (G.piece k).punctured) → N),
        ∑ᶠ K₁ ∈ {K₁ | StatedTangle.IsCutLift (fun k => G.proj k) K K₁},
            f (fun k => tangleClassEquiv (o k) (Quot.mk _ (K₁ k))) =
          ∑ s ∈ G.compatibleStates α' β, f fun k => TangleClass.mk ⟨β k, s k⟩ := by
  obtain ⟨α', β, hα, hβ⟩ := h.exists_isIsotopic_isPreimage α
  obtain ⟨K, hK, hW, hf⟩ := exists_thickens_of_isPreimage.{u} h hβ o
  exact ⟨α', β, K, hα, hβ, hK, hW, hf⟩

end Links5
