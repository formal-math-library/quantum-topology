import Canon.Other.Proofs.Lemmas.Knot.BottomTangleExistence
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link
import Canon.Other.Proofs.Lemmas.Knot.DiagramIndices
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BottomTangleColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LabelledNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedSoundness
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlicedPlanarity
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedReversal

/-!
# Framed links as closures of bottom tangles with framings

The closures of one bottom tangle with any curls on the arcs draw one link, the framing of the
component of an arc changing by its curls. So every framed link is the closure with some framings
of a bottom tangle with closure of framing zero.

## Main results

* `Canon.BottomTangleDiagram.exists_isNumberedDiagram_framedClosure`
* `Canon.BottomTangleDiagram.exists_numbering_framedClosure`
* `Canon.SpatialFramedLink.exists_bottomTangle_framings`
* `Canon.SpatialFramedLink.exists_isFramedPresentation`
* `Canon.BottomTangleDiagram.exists_linkingMatrix_eq_diagonal`
-/

noncomputable section

namespace Canon

open SlicedTangle

namespace SlicedTangle

/-- Renaming the colours without identifying two of them keeps the self-writhes. -/
theorem selfWrithe_colourStrands {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ'] {g : κ → κ'}
    (hg : Function.Injective g) (k : κ) : ∀ w : List (Slice κ (NoCoupon κ)),
      selfWrithe (g k) (w.map (Slice.colourStrands g)) = selfWrithe k w
  | [] => by simp [selfWrithe, selfWeight]
  | x :: w => by
    rw [List.map_cons, ← List.singleton_append, ← List.singleton_append (l := w),
      selfWrithe_append, selfWrithe_append, selfWrithe_colourStrands hg k w]
    refine congrArg (· + _) ?_
    obtain ⟨l, y, r⟩ := x
    cases y with
    | coupon box => exact nomatch box
    | _ => simp [selfWrithe, selfWeight, Slice.selfFactor, Slice.colourStrands,
        Generator.colourStrands, colourWeight, crossingIsPositive, hg.eq_iff]

end SlicedTangle

namespace BottomTangleDiagram

theorem map_pairEnds {κ κ' : Type} (g : κ → κ') : ∀ {n : ℕ} (c : Fin n → κ),
    (pairEnds c).map (Prod.map g _root_.id) = pairEnds (g ∘ c)
  | 0, _ => rfl
  | _ + 1, c => by
    simp [pairEnds, map_pairEnds g fun i => c i.succ, Function.comp_def]

variable {n : ℕ} (T : BottomTangleDiagram n)

/-- The strands of a bottom tangle can be coloured by its components, so that below arcs with
any curls, and with the components renamed to those of the link that is drawn, they form a numbered
diagram of that framed link. -/
theorem exists_isNumberedDiagram_framedClosure :
    ∃ v : List (Slice (Fin n) (NoCoupon (Fin n))), IsPath (pairEnds _root_.id) v [] ∧
      v.map (Slice.colourStrands fun _ => ()) = T.diagram.slices ∧
      ∀ {f : Fin n → ℤ} {F : SpatialFramedLink},
        (T.framedClosure f).linkDiagram.RepresentsFramed F →
        ∃ (σ : Fin n ≃ Fin F.numComponents)
          (d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []),
          d.IsNumberedDiagram ∧
            d.slices = colouredArcs σ f ++ v.map (Slice.colourStrands σ) := by
  obtain ⟨v, hv, hrec, hlab⟩ := T.exists_componentColouring
  refine ⟨v, hv, hrec, fun {f F} hF => ?_⟩
  let d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] [] :=
    ⟨_, (isPath_colouredArcs _root_.id f).append hv⟩
  have hd : (d.colourStrands fun _ => () : SlicedTangle Unit (NoCoupon Unit) [] []) =
      T.framedClosure f := by
    refine SlicedTangle.ext ?_
    show (colouredArcs _root_.id f ++ v).map _ = _
    rw [List.map_append, colourStrands_colouredArcs, hrec]
    exact congrArg (· ++ _) (colouredArcs_unit f)
  rw [← hd] at hF
  obtain ⟨σ, hσ⟩ := (hlab f d.isPath).exists_isNumberedDiagram
    (hF.of_isIso (linkDiagram_colourStrands_isIso _ d).symm)
  refine ⟨σ, _, hσ, ?_⟩
  show (colouredArcs _root_.id f ++ v).map _ = _
  rw [List.map_append, colourStrands_colouredArcs, Function.comp_id]

/-- The closures of a bottom tangle number the components of their links by the arcs alike: they
draw one link, and the framing numbers differ by the curls. -/
theorem exists_numbering_framedClosure {g : Fin n → ℤ} {G : SpatialFramedLink}
    (hG : (T.framedClosure g).linkDiagram.RepresentsFramed G) :
    ∃ τ : Fin n ≃ Fin G.numComponents, ∀ (f : Fin n → ℤ) (F : SpatialFramedLink),
      (T.framedClosure f).linkDiagram.RepresentsFramed F →
      ∃ σ : Fin n ≃ Fin F.numComponents, F.toLink.IsIsotopicMatching G.toLink σ τ ∧
        ∀ i, F.framingNumber (σ i) - f i = G.framingNumber (τ i) - g i := by
  obtain ⟨v, hv, -, number⟩ := T.exists_isNumberedDiagram_framedClosure
  obtain ⟨τ, d', hd', hs'⟩ := number hG
  refine ⟨τ, fun f F hF => ?_⟩
  obtain ⟨σ, d, hd, hs⟩ := number hF
  have hpath : IsPath (pairEnds τ)
      (v.map (Slice.colourStrands (Coupon := NoCoupon (Fin G.numComponents)) τ)) [] := by
    have h := hv.colourStrands (Coupon := NoCoupon (Fin G.numComponents)) τ
    rwa [map_pairEnds] at h
  have hrename : d.slices.map (Slice.colourStrands (σ.symm.trans τ)) =
      colouredArcs τ f ++ v.map (Slice.colourStrands τ) := by
    rw [hs, List.map_append, colourStrands_colouredArcs, List.map_map]
    congr 1
    · exact congrArg (colouredArcs · f) (funext fun i => by simp)
    · refine List.map_congr_left fun x _ => (Slice.colourStrands_colourStrands _ _ x).trans ?_
      exact congrArg (fun c => x.colourStrands c) (funext fun i => by simp)
  have hplain : PlainIsotopic [] [] (d.slices.map (Slice.colourStrands (σ.symm.trans τ)))
      d'.slices := by
    rw [hrename, hs']
    exact ((plainIsotopic_colouredArcs _ f).trans (plainIsotopic_colouredArcs _ g).symm).append
      (.refl hpath)
  refine ⟨σ, ?_, fun i => ?_⟩
  · have h := (hd.isIsotopicMatching_of_plainIsotopic hd' _ hplain).comp σ
    rwa [Function.id_comp, show ⇑(σ.symm.trans τ) ∘ σ = τ from funext fun i => by simp] at h
  · rw [← hd.selfWrithe_eq, ← hd'.selfWrithe_eq, hs, hs', selfWrithe_append, selfWrithe_append,
      selfWrithe_colouredArcs, selfWrithe_colouredArcs, selfWrithe_colourStrands σ.injective,
      selfWrithe_colourStrands τ.injective]
    simp [EmbeddingLike.apply_eq_iff_eq]

variable {T}

/-- When the closure without curls has linking matrix zero, the closure with curls `f` has `f` on
the diagonal of its linking matrix and zero elsewhere. -/
theorem exists_linkingMatrix_eq_diagonal {f : Fin n → ℤ} {L L₀ : SpatialFramedLink}
    (hL₀ : (T.framedClosure 0).linkDiagram.toUnorientedDiagram.RepresentsFramed L₀)
    (h0 : L₀.linkingMatrix = 0)
    (hL : (T.framedClosure f).linkDiagram.toUnorientedDiagram.RepresentsFramed L) :
    ∃ e : Fin n ≃ Fin L.numComponents,
      L.linkingMatrix = Matrix.diagonal fun j => f (e.symm j) := by
  obtain ⟨r₀, hG⟩ := SlicedTangle.exists_representsFramed_reverseComponents hL₀
  obtain ⟨r, hF⟩ := SlicedTangle.exists_representsFramed_reverseComponents hL
  obtain ⟨τ, hτ⟩ := T.exists_numbering_framedClosure hG
  obtain ⟨σ, ⟨e, ψ, c, hc, he⟩, hn⟩ := hτ f _ hF
  have hG0 : ∀ i k, (L₀.reverseComponents r₀).linkingMatrix i k = 0 := fun i k =>
    (L₀.linkingMatrix_reverseComponents r₀ i k).trans
      ((congrArg _ (congrFun₂ h0 i k)).trans (mul_zero _))
  let σ' : Fin n ≃ Fin L.numComponents := σ
  refine ⟨σ', Matrix.ext fun j k => ?_⟩
  obtain ⟨i, rfl⟩ := σ'.surjective j
  rcases eq_or_ne (σ' i) k with rfl | hne
  · refine Eq.trans (dif_pos rfl) (.trans ?_ (Matrix.diagonal_apply_eq _ _).symm)
    rw [σ'.symm_apply_apply, ← L.framingNumber_reverseComponents r]
    have hi := (dif_pos rfl).symm.trans (hG0 (τ i) (τ i))
    exact sub_eq_zero.1 ((hn i).trans (by rw [hi]; simp))
  · refine Eq.trans ?_ (Matrix.diagonal_apply_ne _ hne).symm
    have hzero : (L.reverseComponents r).linkingMatrix (σ' i) k = 0 := by
      refine (dif_neg hne).trans ?_
      rw [← Link.linkingNumber_eq_of_isotopy e ψ c hc hne]
      exact (dif_neg (e.injective.ne hne)).symm.trans (hG0 _ _)
    rw [SpatialFramedLink.linkingMatrix_reverseComponents] at hzero
    simpa using hzero

/-- When the closure without curls has linking matrix zero, the indices of inertia of the closure
with curls `f` are the numbers of positive and negative `f i`. -/
theorem sigmaPos_sigmaNeg_eq {f : Fin n → ℤ} {L L₀ : SpatialFramedLink}
    (hL₀ : (T.framedClosure 0).linkDiagram.toUnorientedDiagram.RepresentsFramed L₀)
    (h0 : L₀.linkingMatrix = 0)
    (hL : (T.framedClosure f).linkDiagram.toUnorientedDiagram.RepresentsFramed L) :
    L.sigmaPos = (Finset.univ.filter fun i => 0 < f i).card ∧
      L.sigmaNeg = (Finset.univ.filter fun i => f i < 0).card := by
  obtain ⟨e, he⟩ := exists_linkingMatrix_eq_diagonal hL₀ h0 hL
  have key : ∀ (P : ℤ → Prop) [DecidablePred P],
      {j | P (f (e.symm j))}.ncard = (Finset.univ.filter fun i => P (f i)).card := fun P _ => by
    rw [Set.ncard_eq_toFinset_card']
    refine (Finset.card_equiv e fun i => ?_).symm
    simp
  rw [SpatialFramedLink.sigmaPos, SpatialFramedLink.sigmaNeg, he, LinkDiagram.realForm_diagonal,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
  simp [key (0 < ·), key (· < 0)]

end BottomTangleDiagram

namespace SpatialFramedLink

/-- Every framed link is the closure with some framings of a bottom tangle, whose closure without
curls is the same link with zero framings; the framings are those of the link. -/
theorem exists_bottomTangle_framings (L : SpatialFramedLink) :
    ∃ (n : ℕ) (T : BottomTangleDiagram n) (e : Fin n ≃ Fin L.numComponents)
      (L₀ : SpatialFramedLink),
      L₀.toLink = L.toLink ∧ L₀.IsZeroFramed ∧
      (T.framedClosure 0).linkDiagram.toUnorientedDiagram.RepresentsFramed L₀ ∧
      (T.framedClosure fun i =>
        L.framingNumber (e i)).linkDiagram.toUnorientedDiagram.RepresentsFramed
        L := by
  obtain ⟨φ, hφ, hn⟩ := exists_framingNumber_eq_apply L.toLink fun _ => 0
  set L₀ : SpatialFramedLink := ⟨L.toLink, φ, hφ⟩ with hL₀
  obtain ⟨n, T, hT⟩ := L₀.exists_bottomTangle
  obtain ⟨r, hG⟩ := SlicedTangle.exists_representsFramed_reverseComponents hT
  obtain ⟨τ, hτ⟩ := T.exists_numbering_framedClosure hG
  refine ⟨n, T, τ, L₀, rfl, hn, hT, ?_⟩
  obtain ⟨N, M, -, hM⟩ := LinkDiagram.IsPlanar.exists_represents
    (SlicedTangle.isPlanar_linkDiagram (T.framedClosure fun i => L.framingNumber (τ i)))
  obtain ⟨σ, ⟨e, ψ, c, hc, he⟩, hf⟩ := hτ _ (M.blackboard hM.1.immersed)
    ⟨M, hM, isIsotopic_refl _⟩
  have hiso : (M.blackboard hM.1.immersed).IsIsotopicVia (L.reverseComponents r) e := by
    refine isIsotopicVia_of_framingNumber_eq (G := L.reverseComponents r) e ψ c hc fun j => ?_
    obtain ⟨i, rfl⟩ := σ.surjective j
    have := hf i
    have hz : (L₀.reverseComponents r).framingNumber (τ i) = 0 :=
      (L₀.framingNumber_reverseComponents r _).trans (hn _)
    rw [hz, Pi.zero_apply, sub_zero, sub_eq_zero] at this
    exact (congrArg _ (he i)).trans ((L.framingNumber_reverseComponents r _).trans this.symm)
  exact .of_isIsotopicUnoriented
    (.of_linkDiagram (LinkDiagram.RepresentsFramed.of_isIsotopic ⟨M, hM, isIsotopic_refl _⟩
      hiso.isIsotopic) (UnorientedDiagram.isIso_refl _))
    (L.isIsotopicUnoriented_reverseComponents r).symm

/-- An algebraically split framed link with framings `±1` has a framed presentation by a bottom
tangle. -/
theorem exists_isFramedPresentation (L : SpatialFramedLink) {w : Fin L.numComponents → ℤ}
    (hw : ∀ i, w i = 1 ∨ w i = -1) (hL : L.linkingMatrix = Matrix.diagonal w) :
    ∃ (n : ℕ) (T : BottomTangleDiagram n) (ε : Fin n → ℤ), T.IsFramedPresentation ε L := by
  obtain ⟨n, T, e, L₀, hlink, hzero, hT, hTf⟩ := L.exists_bottomTangle_framings
  have hfn : ∀ j, L.framingNumber j = w j := fun j =>
    (dif_pos rfl).symm.trans ((congrFun₂ hL j j).trans (Matrix.diagonal_apply_eq w j))
  refine ⟨n, T, _, fun i => by rw [hfn]; exact hw _, ⟨L₀, ?_, hT⟩, hTf⟩
  obtain ⟨K, φ, hφ⟩ := L₀
  obtain rfl : K = L.toLink := hlink
  ext i k
  rcases eq_or_ne i k with rfl | hik
  · exact (dif_pos rfl).trans (hzero i)
  · exact (dif_neg hik).trans (((dif_neg hik).symm.trans (congrFun₂ hL i k)).trans
      (Matrix.diagonal_apply_ne w hik))

end SpatialFramedLink

end Canon
