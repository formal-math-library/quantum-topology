import Canon.Other.Proofs.Lemmas.Braid.Labelled.BlockLabels
import Canon.Other.Proofs.Lemmas.Knot.BottomTanglePresentation
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BottomTangleBraidClosure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedTransport
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PlatFraming
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SerpentinePlat

/-!
# Presentations by serpentine bottom tangles

An algebraically split framed link with framings `±1` is, in any order of its components, the
closure with these framings of a serpentine bottom tangle with zero linking matrix.

## Main results

* `Canon.SpatialFramedLink.exists_serpentine_presentation`: for an oriented link, directions and
  numbering kept.
* `Canon.SpatialFramedLink.exists_serpentine_isFramedPresentation`
-/

noncomputable section

namespace Canon

namespace BottomTangleDiagram

open SlicedTangle hiding pairEnds

variable {n : ℕ} {k : Fin n → ℕ} {P : BraidWord (2 * ∑ i, (k i + 1))}

theorem pairColours_injective {α : Type*} :
    Function.Injective (pairColours : (Fin n → α) → List α) := fun c d h => funext fun i => by
  have := List.getElem_of_eq h (i := 2 * (i : ℕ))
    (by simp [length_pairColours, List.length_flatten]; omega)
  rw [getElem_pairColours _ _ _ (by omega), getElem_pairColours _ _ _ (by omega)] at this
  simpa using this

theorem map_serpentineWord {κ κ' : Type} (g : κ → κ') (c : Fin n → κ) :
    (serpentineWord k P c).map (Slice.colourStrands g) = serpentineWord k P (g ∘ c) := by
  simp only [serpentineWord, List.map_append, map_serpentineCups, map_serpentineCaps,
    ← map_serpentineLine g]
  rw [show (braidSlices (serpentineLine c k) P).map (Slice.colourStrands g) = _ from
    map_braidSlices g _ P]

/-- The closure of a serpentine, coloured by its arcs, is labelled by its components. -/
theorem isComponentLabelled_serpentine (hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _)
    (f : Fin n → ℤ) (h : IsPath [] (colouredArcs (_root_.id : Fin n → Fin n) f ++
      serpentineWord k P _root_.id) []) :
    (⟨_, h⟩ : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []).IsComponentLabelled := by
  refine isComponentLabelled_of_traces _ (fun i => ?_) fun {α} _ {D} hD => ?_
  · obtain ⟨x, hx, a, ha, rfl⟩ := exists_mem_colouredArcs _root_.id f i
    exact ⟨x, List.mem_append_left _ hx, a, ha, rfl⟩
  obtain ⟨U, D₁, D₂, h₁, h₂, rfl⟩ := Traces.exists_of_append hD
  obtain ⟨d, rfl, hd⟩ := traces_colouredArcs _ _ h₁
  obtain ⟨d', hdd, hd'⟩ := traces_serpentineWord hP h₂
    ((length_pairColours d).trans (by simp [List.length_flatten, mul_comm]))
  obtain rfl := pairColours_injective hdd
  exact ⟨d, fun c hc => (List.mem_append.1 hc).elim (hd c) (hd' c)⟩

/-- The closures of a serpentine draw framed links numbered along the arcs. -/
theorem exists_numbering_serpentine (hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _)
    (f : Fin n → ℤ) :
    ∃ (G : SpatialFramedLink) (τ : Fin n ≃ Fin G.numComponents)
      (d : SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] []),
      ((serpentine k P hP).framedClosure f).linkDiagram.RepresentsFramed G ∧
        d.IsNumberedDiagram ∧ d.slices = colouredArcs τ f ++ serpentineWord k P τ := by
  let d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] [] :=
    ⟨_, (isPath_colouredArcs _root_.id f).append (isPath_serpentineWord _ hP)⟩
  have hd : (d.colourStrands fun _ => () : SlicedTangle Unit (NoCoupon Unit) [] []) =
      (serpentine k P hP).framedClosure f := by
    refine SlicedTangle.ext ?_
    show (colouredArcs _root_.id f ++ serpentineWord k P _root_.id).map _ = _
    rw [List.map_append, colourStrands_colouredArcs, map_serpentineWord]
    exact congrArg (· ++ _) (colouredArcs_unit f)
  obtain ⟨N, M, -, hM⟩ := LinkDiagram.IsPlanar.exists_represents
    (SlicedTangle.isPlanar_linkDiagram ((serpentine k P hP).framedClosure f))
  have hG : ((serpentine k P hP).framedClosure f).linkDiagram.RepresentsFramed
      (M.blackboard hM.1.immersed) := ⟨M, hM, SpatialFramedLink.isIsotopic_refl _⟩
  obtain ⟨τ, hτ⟩ := (isComponentLabelled_serpentine hP f d.isPath).exists_isNumberedDiagram
    ((show (d.colourStrands fun _ => () : SlicedTangle Unit (NoCoupon Unit) [] []
      ).linkDiagram.RepresentsFramed _ by rw [hd]; exact hG).of_isIso
        (linkDiagram_colourStrands_isIso _ d).symm)
  refine ⟨_, τ, _, hG, hτ, ?_⟩
  show (colouredArcs _root_.id f ++ serpentineWord k P _root_.id).map _ = _
  rw [List.map_append, colourStrands_colouredArcs, map_serpentineWord, Function.comp_id]

theorem selfWrithe_serpentineWord {κ : Type} [DecidableEq κ] (j : κ) (c : Fin n → κ) :
    selfWrithe j (serpentineWord k P c) =
      selfWrithe j (braidSlices (serpentineLine c k) P) := by
  have hcups : ∀ (a : κ) (m : ℕ), selfWrithe j (blockCups a m) = 0 := fun a m => by
    induction m with
    | zero => simp [blockCups, selfWrithe, selfWeight]
    | succ m ih =>
      rw [blockCups, selfWrithe_append, ih]
      simp [selfWrithe, selfWeight, Slice.selfFactor]
  have hcaps : ∀ (a : κ) (m : ℕ), selfWrithe j (blockCaps a m) = 0 := fun a m => by
    induction m with
    | zero => simp [blockCaps, selfWrithe, selfWeight]
    | succ m ih =>
      rw [blockCaps, selfWrithe_append, selfWrithe_whisker, ih]
      simp [selfWrithe, selfWeight, Slice.selfFactor]
  have key : ∀ {n : ℕ} (c : Fin n → κ) (k : Fin n → ℕ),
      selfWrithe j (serpentineCups c k) = 0 ∧ selfWrithe j (serpentineCaps c k) = 0 := by
    intro n
    induction n with
    | zero => intro c k; simp [serpentineCups, serpentineCaps, selfWrithe, selfWeight]
    | succ n ih =>
      intro c k
      simp [serpentineCups, serpentineCaps, hcups, hcaps, ih]
  simp [serpentineWord, key]

/-- Full twists under the maxima make every self-writhe of a serpentine of distinctly coloured
components zero and keep its closures up to framing. -/
theorem exists_selfWrithe_eq_zero {κ : Type} [DecidableEq κ] {c : Fin n → κ}
    (hc : Function.Injective c) (hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _) :
    ∃ P' : BraidWord (2 * ∑ i, (k i + 1)),
      BraidGroup.ofWord P' ∈ BraidGroup.pureBraidGroup _ ∧
        PlainIsotopic (pairEnds c) [] (serpentineWord k P' c) (serpentineWord k P c) ∧
        ∀ i, selfWrithe (c i) (serpentineWord k P' c) = 0 := by
  obtain ⟨hl, hcaps⟩ := serpentineLine_eq c k
  choose y hy using fun i : Fin n => even_iff_two_dvd.1
    (even_selfWrithe_braidSlices (c i) (serpentineLine c k) (length_serpentineLine c k) hP)
  obtain ⟨t, ht, hti, hts⟩ := exists_absorbed_twists (c ∘ blockIndex k) fun p =>
    if ((finSigmaFinEquiv (n := fun i => k i + 1)).symm p).2 = 0 then -y (blockIndex k p) else 0
  rw [← hl, ← hcaps] at hti
  rw [← hl] at hts
  have hline := braidEnds_of_pure (length_serpentineLine c k) hP
  refine ⟨t ++ P, by rw [BraidGroup.ofWord_append]; exact mul_mem ht hP, ?_, fun i => ?_⟩
  · have pP : IsPath (Coupon := NoCoupon κ) (serpentineLine c k)
        (braidSlices (serpentineLine c k) P) (serpentineLine c k) := by
      simpa [hline] using isPath_braidSlices (Coupon := NoCoupon κ) (serpentineLine c k) P
    have h := (PlainIsotopic.refl (isPath_serpentineCups c k)).append
      ((PlainIsotopic.refl pP).append hti)
    simpa [serpentineWord, braidSlices_append, hline, List.append_assoc] using h
  · have key : ∀ x, ((finSigmaFinEquiv (n := fun i => k i + 1)).symm
        (finSigmaFinEquiv (n := fun i => k i + 1) x)).2 = 0 ↔ x.2 = 0 := fun x => by
      rw [Equiv.symm_apply_apply]
    rw [selfWrithe_serpentineWord, braidSlices_append, hline, selfWrithe_append, hy, hts,
      ← (finSigmaFinEquiv (n := fun i => k i + 1)).sum_comp, Fintype.sum_sigma,
      Finset.sum_eq_single i (fun i' _ hi' => Finset.sum_eq_zero fun j _ => by
        simp [blockIndex, hc.eq_iff, hi']) (fun h => absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single (0 : Fin (k i + 1)) (fun j _ hj => by simp [blockIndex, key, hj])
        (fun h => absurd (Finset.mem_univ _) h)]
    simp [blockIndex, key]

end BottomTangleDiagram

namespace SpatialFramedLink

open SlicedTangle BottomTangleDiagram
open BraidWord (topColours topColours_map_rev cutClosure slices_closeUp_cutClosure)

/-- In any order of its components a framed link is drawn up to framing by a serpentine with every
self-writhe zero: its closures draw isotopic links, the arcs following the order. -/
theorem exists_serpentine_matching (F : SpatialFramedLink) {n : ℕ}
    (e : Fin n ≃ Fin F.numComponents) :
    ∃ (k : Fin n → ℕ) (P : BraidWord (2 * ∑ i, (k i + 1))),
      BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _ ∧
      (∀ i, selfWrithe (e i) (serpentineWord k P e) = 0) ∧
      ∀ (f : Fin n → ℤ) (G : SpatialFramedLink) (τ : Fin n ≃ Fin G.numComponents)
        (d : SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] []),
        d.IsNumberedDiagram → d.slices = colouredArcs τ f ++ serpentineWord k P τ →
          G.toLink.IsIsotopicMatching F.toLink τ e := by
  rcases Nat.eq_zero_or_pos F.numComponents with hF | hF
  · have := Fin.equiv_iff_eq.1 ⟨e⟩
    subst n
    have key : ∀ i : Fin F.numComponents, False := fun i => (Fin.cast hF i).elim0
    exact ⟨fun _ => 0, [], one_mem _, fun i => (key i).elim, fun f G τ d _ _ =>
      ⟨τ.symm.trans e, .refl, fun _ => .id, fun i _ => (key (e (τ.symm i))).elim,
        fun i => (key i).elim⟩⟩
  obtain ⟨m, β, l, hl⟩ := BraidGroup.exists_isLabelledClosure_succ F hF
  obtain ⟨k, b, hlb, hπb⟩ :=
    Equiv.Perm.exists_cycle_enumeration hl.apply_eq_iff hl.surjective e
  have hN : m + 1 = ∑ i, (k i + 1) := by simpa using (Fintype.card_congr b).symm
  let s := finSigmaFinEquiv (n := fun i => k i + 1)
  let c : Equiv.Perm (Fin (m + 1)) :=
    (Fin.revPerm.trans (finCongr hN)).trans (s.symm.trans b)
  obtain ⟨β', hβ', hc⟩ := hl.exists_conj_toPerm c
  obtain ⟨w, rfl, hcol, hnum⟩ := hβ'.exists_isNumberedDiagram
  have hcol' : (l ∘ c) ∘ Fin.rev = (e ∘ blockIndex k) ∘ Fin.cast hN := funext fun q => by
    simp [c, s, hlb, blockIndex]
  -- the closed word turns the blocks round
  have hw : ∀ {γ : Type} (g : Fin (∑ i, (k i + 1)) → γ),
      topColours (g ∘ Fin.cast hN) (w.map (Prod.map Fin.rev _root_.id) : BraidWord (m + 1)) =
        (g ∘ blockTurn k) ∘ Fin.cast hN := fun g => funext fun q => by
    rw [← Fin.rev_rev q, topColours_map_rev, Fin.rev_rev]
    refine congrArg g (s.symm.injective (b.injective ?_))
    have := hc q.rev
    simp [c, hπb] at this
    simp [s, blockTurn, this]
  obtain ⟨P₀, hP₀, hplain⟩ := exists_serpentine_closure (κ := Fin F.numComponents) k _ hN hw
  obtain ⟨P, hP, hPi, hself⟩ := exists_selfWrithe_eq_zero e.injective hP₀
  refine ⟨k, P, hP, hself, fun f G τ d hd hs => ?_⟩
  have h₁ : PlainIsotopic [] [] (d.slices.map (Slice.colourStrands (τ.symm.trans e)))
      (closeUp (cutClosure (Coupon := NoCoupon (Fin F.numComponents)) _ _ hcol)).slices := by
    rw [hs, List.map_append, colourStrands_colouredArcs, map_serpentineWord,
      slices_closeUp_cutClosure, map_whisker_nil, map_whisker_nil,
      show ⇑(τ.symm.trans e) ∘ τ = e from funext fun i => by simp]
    have h₂ := hplain e
    rw [← hcol'] at h₂
    exact ((plainIsotopic_colouredArcs _ f).append hPi).trans h₂.symm
  have h := (hd.isIsotopicMatching_of_plainIsotopic hnum _ h₁).comp τ
  rwa [Function.id_comp, show ⇑(τ.symm.trans e) ∘ τ = e from funext fun i => by simp] at h

/-- An algebraically split framed link is, in any order of its components, with directions and
numbering, the closure with its framings of a serpentine with zero linking matrix. -/
theorem exists_serpentine_presentation (F : SpatialFramedLink) {w : Fin F.numComponents → ℤ}
    (hF : F.linkingMatrix = Matrix.diagonal w) {n : ℕ} (e : Fin n ≃ Fin F.numComponents) :
    ∃ (k : Fin n → ℕ) (P : BraidWord (2 * ∑ i, (k i + 1)))
      (hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _),
      (serpentine k P hP).HasZeroLinkingMatrix ∧
      ((serpentine k P hP).framedClosure (w ∘ e)).linkDiagram.RepresentsFramed F ∧
      ∃ d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] [],
        d.IsNumberedDiagram ∧ d.slices = colouredArcs e (w ∘ e) ++ serpentineWord k P e := by
  obtain ⟨k, P, hP, hself, hmatch⟩ := F.exists_serpentine_matching e
  have hfr : ∀ (f : Fin n → ℤ) (G : SpatialFramedLink) (τ : Fin n ≃ Fin G.numComponents)
      (d : SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] []),
      d.IsNumberedDiagram → d.slices = colouredArcs τ f ++ serpentineWord k P τ →
        ∀ i, G.framingNumber (τ i) = f i := fun f G τ d hd hs i => by
    have h := hself i
    rw [← selfWrithe_colourStrands (g := ⇑(e.symm.trans τ)) (e.symm.trans τ).injective,
      map_serpentineWord, show ⇑(e.symm.trans τ) ∘ e = τ from funext fun j => by simp] at h
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h
    rw [← hd.selfWrithe_eq, hs, selfWrithe_append, selfWrithe_colouredArcs, h]
    simp [EmbeddingLike.apply_eq_iff_eq]
  refine ⟨k, P, hP, ?_, ?_⟩
  · obtain ⟨G, τ, d, hG, hd, hs⟩ := exists_numbering_serpentine hP 0
    obtain ⟨e', ψ, c, hc, he⟩ := hmatch 0 G τ d hd hs
    refine ⟨G, Matrix.ext fun i j => ?_, .of_linkDiagram hG (UnorientedDiagram.isIso_refl _)⟩
    obtain ⟨i, rfl⟩ := τ.surjective i
    rcases eq_or_ne (τ i) j with rfl | hne
    · exact (dif_pos rfl).trans (hfr 0 G τ d hd hs i)
    · refine (dif_neg hne).trans ?_
      rw [← Link.linkingNumber_eq_of_isotopy e' ψ c hc hne]
      exact (dif_neg (e'.injective.ne hne)).symm.trans ((congrFun₂ hF _ _).trans
        (Matrix.diagonal_apply_ne w (e'.injective.ne hne)))
  · obtain ⟨G, τ, d, hG, hd, hs⟩ := exists_numbering_serpentine hP (w ∘ e)
    obtain ⟨e', ψ, c, hc, he⟩ := hmatch _ G τ d hd hs
    have hiso : G.IsIsotopicVia F e' := by
      refine isIsotopicVia_of_framingNumber_eq (G := F) e' ψ c hc fun j => ?_
      obtain ⟨i, rfl⟩ := τ.surjective j
      rw [he i, hfr _ G τ d hd hs i]
      exact (dif_pos rfl).symm.trans ((congrFun₂ hF _ _).trans (Matrix.diagonal_apply_eq w _))
    refine ⟨LinkDiagram.RepresentsFramed.of_isIsotopic hG hiso.isIsotopic, _,
      hd.colourStrands_of_isIsotopicVia hiso, ?_⟩
    show d.slices.map _ = _
    rw [hs, List.map_append, colourStrands_colouredArcs, map_serpentineWord,
      show ⇑e' ∘ τ = e from funext he]

/-- An algebraically split framed link with framings `±1` is, in any order of its components,
presented by a serpentine bottom tangle. -/
theorem exists_serpentine_isFramedPresentation (L : SpatialFramedLink)
    {w : Fin L.numComponents → ℤ} (hw : ∀ i, w i = 1 ∨ w i = -1)
    (hL : L.linkingMatrix = Matrix.diagonal w) {n : ℕ} (e : Fin n ≃ Fin L.numComponents) :
    ∃ (k : Fin n → ℕ) (P : BraidWord (2 * ∑ i, (k i + 1)))
      (hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _),
      (serpentine k P hP).IsFramedPresentation (w ∘ e) L := by
  obtain ⟨k, P, hP, h₀, h, -⟩ := L.exists_serpentine_presentation hL e
  exact ⟨k, P, hP, fun i => hw _, h₀, .of_linkDiagram h (UnorientedDiagram.isIso_refl _)⟩

end SpatialFramedLink

end Canon
