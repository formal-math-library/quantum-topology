/-
Usefulness through ungluing the bands of a product part.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.Band
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.CircleFan
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanSideVertices
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FarColour
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.MarkedCircle
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.MirrorSide
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.RimParity
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.UnglueVertices
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SideBranch
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Frontier
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Stage

/-!
# Usefulness beside a product part

A disc of the unglued complex that misses the product part is pushed off the bands at one sheet
and mirrored. A trivial side of the result that is away from the other sheet is away from all
bands, so it is a side of the disc. A circle of marks there that reached the bands would give a
sheet disc, so when there is none the side is trivial.

## Main results

* `PatternedComplex.IsUsefulOff.push`: usefulness off a product part after ungluing its frontier.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset StateCircles

variable {X : PatternedComplex} {V : Finset (Fin X.size)} {S : Bool → Finset (Fin X.size)}
  {W : Finset (Fin X.size)} {hW : X.IsUngluable W}

/-- **Usefulness passes through ungluing the frontier of a product part to the discs off the
part**, when trivial sides of discs can be kept off the bands at one sheet and neither sheet has
a sheet disc. -/
theorem IsUsefulOff.push {N : Finset (Fin X.size)} (hu : X.IsUsefulOff N)
    (hV : X.IsProductSet V) (hW : X.IsUngluable W)
    (hspec : ∀ d, d ∈ W ↔ X.kind d = .glued ∧
      ¬ (d ∈ X.productDarts V ↔ X.glue d ∈ X.productDarts V))
    (hN : N ⊆ X.productDarts V) (hNflip : ∀ d ∈ N, X.flip d ∈ N) (hNglue : ∀ d ∈ N, X.glue d ∈ N)
    (hsph : X.IsSpherical) (hc : X.IsVertexCapped) (hs : X.HasSteadyBridges)
    (hsep : X.HasSeparateCaps)
    (hseam : ∀ d, X.mark d = true → X.kind d = .lake ∧ X.kind (X.flip d) = .lake)
    (hm : X.HasClosedMarks) (hexact : X.IsExact (ZMod 2)) (hconn : X.HasConnectedBoundary)
    (h : X.IsSheetedEnds V S)
    (H0 : ∀ (b : Bool) (R : X.Pattern), R.IsDisc → R.crossings ≤ 3 →
      (∀ d ∈ N, R.count d = 0) →
      (∀ v ∈ V, v ∈ W → X.flip (X.next v) ∈ S b → R.count v = 0 ∧ R.count (X.next v) = 0) →
      R.HasTrivialBoundary → ∃ col, R.IsTrivialSide col ∧
        ∀ v ∈ V, v ∈ W → X.flip (X.next v) ∈ S b →
          col ⟨X.flip (X.next v), 0⟩ = false ∧ col ⟨X.flip (X.next v), Fin.last _⟩ = false)
    (H1 : ∀ b A, ¬ X.IsSheetDisc V W (S b) A) :
    (X.unglue hW).IsUsefulOff (X.productDarts V) := by
  intro Q hQ hcr hQP
  have hreg := hs.hasRegularVertices hc
  have hcap : ∀ d ∈ W, X.kind (X.flip d) ≠ .cap := fun d hd =>
    hV.kind_flip_frontier_ne_cap hs (fun v hv => hV.kind_ne_cap hsep hv) hspec hd
  have hsep₁ : (X.unglue hW).HasSeparateCaps :=
    hW.hasSeparateCaps_unglue hs (fun d => hsep.kind_flip_ne_cap) hcap
  have hreg₁ := hW.hasRegularVertices_unglue hs hc
  have hm₁ := hm.unglue hsep (fun d hd => (hseam d hd).1) hW
  obtain ⟨b, hfar⟩ := h.exists_rims_free hs hsep₁ hcr
  have hU := h.isFanEnds_bandEnds hV hspec hs hc hsep b Q
  let T := hU.fan Q
  have hM : T.IsMirrorable := h.isMirrorable_fan hV hspec hs hc hsep b Q hQP hfar
  have hlake := fun d => h.exists_lake_bandEnds hV hspec hs hc hsep b Q (d := d)
  have hT : T.IsDisc := hU.isDisc_fan Q hQ
    (fun d ⟨u, hu, hdu⟩ => by
      obtain ⟨a, ha, hda, -⟩ := IsSheetedEnds.exists_bandEnds_corner hV hspec hs hc b Q hu
        (Setoid.symm' _ hdu)
      exact ⟨a, ha, hda⟩)
    (fun a ha => IsSheetedEnds.unglueKind_third hV hspec hs hc b Q ha)
    fun d hd => by
      obtain ⟨u, -, hdu⟩ := hlake d hd
      exact ⟨u, hdu⟩
  have hTP : ∀ d : Fin X.size, d ∈ X.productDarts V → T.count d = 0 := fun d hd =>
    IsSheetedEnds.fanCount_product hV hspec hs hc b Q hQP hd
  have hR : hM.mirror.crossings ≤ 3 := by
    have h₁ := hM.two_mul_crossings_mirror_le
    have h₂ := h.sum_fan_le hV hspec hs hc hsep b Q hseam hsep₁
    have : 2 * hM.mirror.crossings ≤ 2 * Q.crossings := h₁.trans h₂
    omega
  have hVP : ∀ v ∈ V, v ∈ X.productDarts V := fun v hv =>
    mem_union_left _ (mem_union_left _ hv)
  have hgv : ∀ v ∈ V, v ∈ W → T.mirrorCount v = 0 := fun v hv hvW => by
    have hgP : X.glue v ∉ X.productDarts V := fun e =>
      ((hspec v).1 hvW).2 (iff_of_true (hVP v hv) e)
    have h₁ : T.count (X.glue v) = 0 := h.fanCount_vertical hV hspec hs hc b Q
      (hW.glue_mem v hvW) hgP (by rwa [X.glue_glue])
    rw [hM.mirrorCount_of_mem hvW, hTP v (hVP v hv), h₁]
  have hR0 : ∀ d ∈ N, hM.mirror.count d = 0 := fun d hd => by
    have hdW : d ∉ W := fun e =>
      ((hspec d).1 e).2 (iff_of_true (hN hd) (hN (hNglue d hd)))
    have hfW : X.flip d ∉ W := fun e => ((hspec _).1 e).2
      (iff_of_true (hN (hNflip d hd)) (hN (hNglue _ (hNflip d hd))))
    show T.mirrorCount d = 0
    unfold Pattern.mirrorCount
    rw [if_neg hdW, if_neg hfW, hTP d (hN hd)]
  obtain ⟨col, hcol, hfalse⟩ := H0 (!b) hM.mirror (hM.isDisc_mirror hT) hR hR0
    (fun v hv hvW hb => by
      refine ⟨hgv v hv hvW, ?_⟩
      show T.mirrorCount (X.next v) = 0
      rw [hM.mirrorCount_of_mem (hW.next_mem v hvW),
        hTP _ ((hV.next_mem_productDarts_iff v).2 (hVP v hv))]
      exact (Nat.zero_add _).trans (h.fanCount_rim b Q hfar hv hvW hb))
    (hu hM.mirror (hM.isDisc_mirror hT) hR hR0)
  obtain ⟨col', hcol', hfalse'⟩ := h.exists_isTrivialSide_false hV hW hspec hexact hsph hsep hreg
    hconn hcol hgv hfalse
  have hside := hM.isTrivialSide_of_mirror hsep hreg hcol' hfalse'
  have hc₀ := hU.isColouring_fanColour Q hside.isColouring
  have hd₀ := hU.isDiscSide_fanColour Q hside.isColouring hsep₁ hreg₁ hlake hside.isDiscSide
  refine ⟨_, hc₀.isTrivialSide_of_no_circle hsep₁ hm₁ hcr hd₀ fun A hA heven => ?_⟩
  refine h.circle_fan hV hspec hs hc hsep hseam b Q _ hside hA heven fun d hd w hw hdw => ?_
  obtain ⟨H, hH⟩ := h.exists_isSheetDisc hV hspec hs hc hsep hseam b Q hQ hcr hQP hfar hside
    (fun w hw => ⟨(hfalse' w hw).1, by
      by_cases e : T.count w = 0
      · rw [show (T.mirrorPlace ⟨w, Fin.last _⟩ : Place T.mirrorCount) = ⟨w, 0⟩ from
          Place.ext_val rfl e]
        exact (hfalse' w hw).1
      · rw [show (T.mirrorPlace ⟨w, Fin.last _⟩ : Place T.mirrorCount) = ⟨w, Fin.last _⟩ from
          Place.ext_val rfl (hM.mirrorCount_of_count e).symm]
        exact (hfalse' w hw).2⟩) hA heven hd hw hdw
  exact H1 b H hH

end NormalSurfaces.Knottedness.PatternedComplex
