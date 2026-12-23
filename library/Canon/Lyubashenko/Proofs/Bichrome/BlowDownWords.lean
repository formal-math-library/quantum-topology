import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.DrawnColours
import Canon.Bridge.Proofs.SpinModular.Pair.Encircled
import Canon.Bridge.Proofs.SpinModular.Pair.Turn
import Canon.Bridge.Proofs.SpinModular.Pair.UnitBundle
import Canon.Lyubashenko.Proofs.Bichrome.BlueMinima
import Canon.Lyubashenko.Proofs.Bichrome.CutWord
import Canon.Lyubashenko.Proofs.Bichrome.EncircledCurl
import Canon.Lyubashenko.Proofs.Bichrome.RedLoops

/-!
# Words of a graph with a circle of framing `±1`

A graph misses the wall of the cylinder over the horizontal unit circle.  With a circle of framing
`±1` there it has a word in which a kinked circle runs round a bundle of strands, and with the full
twist of the opposite sign the word in which this bundle has a full turn instead.

## Main definitions

* `Lyubashenko.Bichrome.IsGraphWord`: the words of a closed graph in space.

## Main results

* `Lyubashenko.Bichrome.exists_blowDown_words`
-/

open CategoryTheory MonoidalCategory Limits Set Function
open Canon Canon.SlicedTangle Canon.RibbonCategory Canon.RibbonValue Lyubashenko.Contraction
open Canon.Skein Canon.Skein.Encircled Canon.Skein.RibbonLevel
open CylinderProfile (flat)
open scoped ContDiff Real

noncomputable section

namespace Lyubashenko.Bichrome

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Colours

open scoped Manifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A carried graph has the same strand colours. -/
theorem range_strandColour_of_isCarriedBy {M N : Type*} [TopologicalSpace M]
    [ChartedSpace RibbonTangle.Space M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace RibbonTangle.Space N] [IsManifold (𝓡 3) ∞ N] {f : M → N}
    {G : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M}
    {X : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) N}
    (hf : EmbeddedRibbonGraph.IsCarriedBy f G X) :
    range X.strandColour = range G.strandColour := by
  obtain ⟨aL, aE, -, haL, haE, -⟩ := hf
  refine ((Equiv.sumCongr aL aE).surjective.range_comp _).symm.trans
    (congrArg range (funext fun e => ?_))
  rcases e with i | i
  exacts [haL i, haE i]

/-- Isotopic graphs have the same strand colours. -/
theorem range_strandColour_of_isIsotopic {G G' : ClosedGraph C} (h : G.IsIsotopic G') :
    range G'.1.strandColour = range G.1.strandColour := by
  obtain ⟨eL, eE, hcol⟩ := h.exists_strandEquiv
  exact ((Equiv.sumCongr eL eE).surjective.range_comp _).symm.trans (congrArg range (funext hcol))

/-- The word `w` is, up to isotopy, the word of a drawing of a graph isotopic to `G`. -/
def IsGraphWord (G : ClosedGraph C) (w : List (Sl C)) : Prop :=
  ∃ (G' : ClosedGraph C) (d : ClosedRibbonGraphDiagram C), G.IsIsotopic G' ∧
    IsDrawing (RibbonPicture.ofGraph G'.1) d ∧ WordIsotopic [] [] d.slices w

/-- The coupons of a graph avoid an absent colour. -/
theorem isAdmissibleGraph_of_absent {G : ClosedGraph C} {c : C} (hc : ∀ e, G.1.strandColour e ≠ c)
    (e : G.1.Strand) : IsAdmissibleGraph (· = c) ⊤ G :=
  ⟨fun i a ha => by
    obtain ⟨b, hb⟩ := G.1.exists_edgeColour_eq i ha
    exact hb ▸ hc (.inr b), e, hc e, trivial⟩

end Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The words for a circle of a colour absent from the graph that runs in the direction `o` and has
framing `1` or `-1` as `o` is true or false. -/
theorem exists_blowDown_words_of_absent (o : Bool) {c : C} (R R' : ClosedGraph C) (e₀ : R.1.Strand)
    (hfresh : ∀ e, R.1.strandColour e ≠ c)
    (K : SpatialFramedLink) (hK : K.numComponents = 1)
    (hcirc : ∀ i, range (K.curve i) = horizontalUnitCircle) (g : CircleReparam)
    (hflat : ∀ (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
      (hn : ∀ t, θ (t + 1) = θ t + (-1 : ℤ) * (2 * π)) (i : Fin K.numComponents),
      (∀ t, K.curve i t = (flat θ _ hθ hn).curve o (g.toFun t)) ∧
        AreFramingsHomotopic (K.curve i) (K.framing i)
          (fun t => (flat θ _ hθ hn).field o (g.toFun t)))
    (hwall : Disjoint R.1.image twistWall)
    (hR' : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (bif o then -1 else 1)) R.1 R'.1)
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    ∃ (s r : List (TangleEnd C)) (b a : List (Sl C)), IsPath [] b (s ++ r) ∧
      IsPath (s ++ r) a [] ∧ (∀ e, Occurs (R.1.strandColour e) (b ++ a)) ∧
      (∀ x ∈ b ++ a, ∀ e ∈ x.src ++ x.tgt, e.1 ≠ c) ∧
      IsGraphWord (withLoops R K.toFramedLink (fun _ => c) hd)
        (b ++ ((kinkedCircleWord o s c o).map (Slice.whisker · [] r) ++ a)) ∧
      IsGraphWord R' (b ++ ((fullTurnWord (!o) s).map (Slice.whisker · [] r) ++ a)) := by
  classical
  have hR := isAdmissibleGraph_of_absent hfresh e₀
  obtain ⟨s, T, T', hT, hu, hcT, hR'T, -, hmove⟩ := exists_unit_bundle hwall _ hR'
  have hwT : Disjoint T.1.image twistWall := hT.disjoint_twistWall
  have hKimg : K.toFramedLink.image ⊆ horizontalUnitCircle := by
    rw [K.toFramedLink_image_eq]
    exact iUnion_subset fun i => (hcirc i).le
  have hKW : K.toFramedLink.image ⊆ twistWall := fun x hx =>
    ⟨(hKimg hx).1, by rw [(hKimg hx).2, abs_zero]; exact zero_le_one⟩
  have hdT : Disjoint K.toFramedLink.image T.1.image := hwT.symm.mono_left hKW
  have hrange : range T.1.strandColour = range R.1.strandColour :=
    (range_strandColour_of_isCarriedBy hcT).symm.trans
      ((range_strandColour_of_isIsotopic hR'T).trans (range_strandColour_of_isCarriedBy hR'))
  -- the two flat circles
  set P := flat (fun _ => π) 0 contDiff_const (by simp)
  have hn : ∀ t : ℝ, (fun t : ℝ => ((-1 : ℤ) : ℝ) * (2 * π) * t) (t + 1) =
      ((-1 : ℤ) : ℝ) * (2 * π) * t + (-1 : ℤ) * (2 * π) := fun t => by ring
  set Q := flat (fun t : ℝ => ((-1 : ℤ) : ℝ) * (2 * π) * t) (-1) (by fun_prop) hn
  have hPh : ∀ t, |P.height t| ≤ 1 := fun t => by simp [P, flat]
  have hQh : ∀ t, |Q.height t| ≤ 1 := fun t => by simp [Q, flat]
  have hdP := disjoint_of_wall o P hPh hwT
  have hdQ := disjoint_of_wall o Q hQh hwT
  obtain ⟨T₁, T₂, hT₁, hu₁, hc₁, hiso₁, hiso₂⟩ := exists_kink_bundle o T hwT c
    (bif o then 1 else -1) P Q (fun t => by simp [P, flat, Real.pi_pos])
    (fun t => by simp [Q, flat, Real.pi_pos]) rfl (by cases o <;> rfl) hPh hQh
  have h₂ : (withLoops R K.toFramedLink (fun _ => c) hd).IsIsotopic T₂ := by
    refine .trans _ _ _ (hmove K.toFramedLink hKimg (fun _ => c) hd hdT) (.trans _ _ _ ?_ hiso₂)
    refine withLoops_isIsotopic_of_motion K (Q.toLink o) (finCongr hK) .refl (fun i => ?_)
      (.of_tangentMap_eq (f := fun y => y) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i t => congrFun tangentMap_id _)
        (fun i t _ => congrFun tangentMap_id _) fun _ _ _ => rfl) (fun _ => c) hdT hdQ
    obtain ⟨hcur, hf⟩ := hflat _ (by fun_prop) hn i
    refine ⟨g, hcur, ?_⟩
    have hid : (fun t => fderiv ℝ (AmbientIsotopy.refl.toFun 1) (K.curve i t)
        (K.framing i t)) = K.framing i := funext fun t => by
      show fderiv ℝ (fun y : E3 => y) _ _ = _
      simp
    rw [hid]
    exact (funext fun t => hcur t : K.curve i = _) ▸ hf
  have hT₂₀ : IsAdmissibleGraph (· = c) ⊤ T₂ := (hR.withLoops _ _ hd).of_isIsotopic h₂
  -- the twisted strand of the circle: a curl
  obtain ⟨S₂, d₂, hS₂, hsame₂, hid₁, hd₂, hword₂, hrow₂⟩ :=
    ClosedEmbeddedRibbonGraph.exists_twist_drawing o hT₁ hu₁ hc₁
  obtain ⟨b₁, a₁, hb₁, ha₁, hD⟩ := exists_common_surroundings ![T₁.bundleCharted, S₂]
    ![SlicedTangle.id [(c, true)], d₂]
    (fun i i' => by
      fin_cases i <;> fin_cases i'
      exacts [rfl, (restrict_closedBox_compl_congr hsame₂).symm,
        restrict_closedBox_compl_congr hsame₂, rfl])
    (fun i => by fin_cases i; exacts [hid₁, hd₂])
    (δ := 1 / 3) (by norm_num) (x := lane 1) (x' := lane 1)
    (fun i => by
      have r₁ := hrow₂ (-(1 + 1 / 3)) (-1) (by norm_num) (by norm_num) (.inl le_rfl)
      have r₂ := hrow₂ 1 (1 + 1 / 3) (by norm_num) (by norm_num) (.inr le_rfl)
      fin_cases i
      exacts [⟨r₁.1, r₂.1⟩, ⟨r₁.2, r₂.2⟩])
  obtain ⟨G₁, D₁, hG₁, hD₁, hsl₁⟩ := hD 0
  obtain ⟨G₂, D₂, hG₂, hD₂, hsl₂⟩ := hD 1
  replace hsl₁ : D₁.slices = b₁ ++ a₁ := by simpa [SlicedTangle.id] using hsl₁
  set r₁ := turnEnds [((c, true) : TangleEnd C)]
  set u := curlAt b₁ [] ((c, true) : TangleEnd C) r₁ a₁ o
  have hcurl : IsCurled c o [] [] D₁.slices u :=
    ⟨b₁, a₁, [], r₁, (c, true), hsl₁, hb₁, ha₁, rfl, rfl⟩
  have hD₂u : WordIsotopic [] [] D₂.slices u := by
    have hw : fullTurnWord (Coupon := Box C) o [(c, true)] = curlWord (c, true) o := by
      simp [fullTurnWord, curlsEachWord, halfTurnWord, Slice.whisker]
    rw [hw] at hword₂
    have e := ((hword₂.whisker [] r₁).appendRight ha₁).appendLeft hb₁
    rw [show D₂.slices = b₁ ++ (d₂.slices.map (Slice.whisker · [] r₁) ++ a₁) from hsl₂]
    exact e
  -- the bundle with the circle round it, without it, and twisted
  obtain ⟨S, hS, hout, hin, hrow⟩ := RibbonValue.exists_encircled_drawing o T hT hu c hdP
  obtain ⟨S', d', hS', hsame', hid', hd', hword', hrow'⟩ :=
    ClosedEmbeddedRibbonGraph.exists_twist_drawing (!o) hT hu
      (show EmbeddedRibbonGraph.IsCarriedBy (fullTwist (bif !o then 1 else -1)) T.1 T'.1 by
        cases o <;> exact hcT)
  obtain ⟨b, a, hb, ha, hDs⟩ := exists_common_surroundings ![T.bundleCharted, S, S']
    ![SlicedTangle.id s, SlicedTangle.encircling o s c, d']
    (fun i i' => by
      have key : ∀ i : Fin 3, (RibbonPicture.ofGraph (![T.bundleCharted, S, S'] i).1).restrict
          closedBoxᶜ = (RibbonPicture.ofGraph T.bundleCharted.1).restrict closedBoxᶜ := fun i => by
        fin_cases i
        exacts [rfl, restrict_closedBox_compl_congr hout, restrict_closedBox_compl_congr hsame']
      exact (key i).trans (key i').symm)
    (fun i => by fin_cases i; exacts [hid', hin, hd'])
    (δ := 1 / 3) (by norm_num) (x := lane s.length) (x' := lane s.length)
    (fun i => by
      have r₁ := hrow' (-(1 + 1 / 3)) (-1) (by norm_num) (by norm_num) (.inl le_rfl)
      have r₂ := hrow' 1 (1 + 1 / 3) (by norm_num) (by norm_num) (.inr le_rfl)
      fin_cases i
      exacts [⟨r₁.1, r₂.1⟩, ⟨hrow _ _ (by norm_num) (by norm_num) (.inl le_rfl),
        hrow _ _ (by norm_num) (by norm_num) (.inr le_rfl)⟩, ⟨r₁.2, r₂.2⟩])
  obtain ⟨G₀, D₀, hG₀, hD₀, hsl₀⟩ := hDs 0
  obtain ⟨G₃, D₃, hG₃, hD₃, hsl₃⟩ := hDs 1
  obtain ⟨G₄, D₄, hG₄, hD₄, hsl₄⟩ := hDs 2
  replace hsl₀ : D₀.slices = b ++ a := by simpa [SlicedTangle.id] using hsl₀
  have hiso₀ : T.IsIsotopic G₀ := .trans _ _ _ T.isIsotopic_bundleCharted hG₀
  replace hrange := (range_strandColour_of_isIsotopic hiso₀).trans hrange
  have hlines : ∀ x ∈ b ++ a, ∀ e ∈ x.src ++ x.tgt, e.1 ≠ c := fun x hx e he h => by
    obtain ⟨i, hi⟩ := hD₀.exists_strandColour_eq (hsl₀ ▸ hx) he
    obtain ⟨i', hi'⟩ := hrange.le ⟨i, hi⟩
    exact hfresh i' (hi'.trans h)
  have hline : ∀ e ∈ [] ++ (s ++ turnEnds s), e.1 ≠ c := fun e he => by
    rcases IsPath.eq_or_exists_tgt hb with h | ⟨x, hx, h⟩
    · simp [h] at he
    · exact hlines x (List.mem_append_left _ hx) e (List.mem_append_right _ (h ▸ he))
  have hav : Avoids c D₁.slices := fun x hx => by
    have hG₁₀ : IsAdmissibleGraph (· = c) ⊤ G₁ :=
      (hT₂₀.of_isCarriedBy T₂.1.isCarriedBy_id hc₁).of_isIsotopic
        (.trans _ _ _ T₁.isIsotopic_bundleCharted hG₁)
    cases hg : x.gen with
    | coupon box =>
      exact hD₁.forall_couponLabel (fun l => ∀ e ∈ l.bottom ++ l.top, e.1 ≠ c) hG₁₀.1 x hx box hg
    | _ => trivial
  have hequiv : SlicedTangle.Equivalent D₁ D₃ :=
    equivalent_of_isIsotopic_of_isDrawing
      (.trans _ _ _ (.symm _ _ (.trans _ _ _ hiso₁ (.trans _ _ _ T₁.isIsotopic_bundleCharted hG₁)))
        (.trans _ _ _ hS hG₃)) hD₁ hD₃
  have hk := exists_kinked_of_equivalent (L := []) (R := turnEnds s) (σ := s) hequiv hav hsl₃ hb ha
    hline hlines hcurl
  have hocc : ∀ e, Occurs (R.1.strandColour e) (b ++ a) := fun e => by
    obtain ⟨e', he'⟩ := hrange.ge ⟨e, rfl⟩
    obtain ⟨x, hx, y, hy, hye⟩ := exists_end_of_isDrawing hD₀ e'
    exact he' ▸ hye ▸ occurs_of_mem (hb.append ha) (hsl₀ ▸ hx) hy
  refine ⟨s, turnEnds s, b, a, hb, ha, hocc, hlines,
    ⟨G₂, D₂, .trans _ _ _ h₂ (.trans _ _ _ hS₂ hG₂), hD₂, hD₂u.trans hk⟩,
    ⟨G₄, D₄, .trans _ _ _ hR'T (.trans _ _ _ hS' hG₄), hD₄, ?_⟩⟩
  have e := ((hword'.whisker [] (turnEnds s)).appendRight ha).appendLeft hb
  rwa [show D₄.slices = _ from hsl₄]

/-- The kinked circle with mapped colours. -/
theorem map_mapColours_kinkedCircleWord {κ κ' : Type u}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v} (f : κ → κ')
    (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
      Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id))) (o : Bool)
    (s : List (TangleEnd κ)) (c : κ) (p : Bool) :
    (kinkedCircleWord o s c p).map (Slice.mapColours f g) =
      kinkedCircleWord o (s.map (Prod.map f _root_.id)) (f c) p := by
  simp only [kinkedCircleWord, curlAt, circlePassages, List.cons_append, List.map_append,
    List.map_cons, map_mapColours_whisker f g, map_mapColours_braidWord f g]
  simp [Slice.mapColours, Generator.mapColours, Slice.whisker, TangleEnd.flip]

/-- **The words of a blow-down.** The graph with a circle of any colour `c`, given one colour absent
from the graph. -/
theorem exists_blowDown_words [HasZeroMorphisms C] (o : Bool) (c : C) {c' : C}
    (R R' : ClosedGraph C) (e₀ : R.1.Strand) (hfresh : ∀ e, R.1.strandColour e ≠ c')
    (K : SpatialFramedLink) (hK : K.numComponents = 1)
    (hcirc : ∀ i, range (K.curve i) = horizontalUnitCircle) (g : CircleReparam)
    (hflat : ∀ (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
      (hn : ∀ t, θ (t + 1) = θ t + (-1 : ℤ) * (2 * π)) (i : Fin K.numComponents),
      (∀ t, K.curve i t = (flat θ _ hθ hn).curve o (g.toFun t)) ∧
        AreFramingsHomotopic (K.curve i) (K.framing i)
          (fun t => (flat θ _ hθ hn).field o (g.toFun t)))
    (hwall : Disjoint R.1.image twistWall)
    (hR' : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (bif o then -1 else 1)) R.1 R'.1)
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    ∃ (s r : List (TangleEnd C)) (b a : List (Sl C)), IsPath [] b (s ++ r) ∧
      IsPath (s ++ r) a [] ∧ (∀ e, Occurs (R.1.strandColour e) (b ++ a)) ∧
      IsGraphWord (withLoops R K.toFramedLink (fun _ => c) hd)
        (b ++ ((kinkedCircleWord o s c o).map (Slice.whisker · [] r) ++ a)) ∧
      IsGraphWord R' (b ++ ((fullTurnWord (!o) s).map (Slice.whisker · [] r) ++ a)) := by
  classical
  obtain ⟨s, r, b, a, hb, ha, hocc, hne, ⟨G, d, hG, hdraw, hw⟩, hR'w⟩ :=
    exists_blowDown_words_of_absent o R R' e₀ hfresh K hK hcirc g hflat hwall hR' hd
  refine ⟨s, r, b, a, hb, ha, hocc, ?_, hR'w⟩
  let σ : C → C := fun X => if X = c' then c else X
  have hσ : ∀ {X}, X ≠ c' → σ X = X := fun h => if_neg h
  have hσc : σ c' = c := if_pos rfl
  have line : ∀ {l : List (TangleEnd C)}, (∀ e ∈ l, e.1 ≠ c') → l.map (Prod.map σ _root_.id) = l :=
    fun h => map_ends_eq_self fun e he => hσ (h e he)
  have word : ∀ {w : List (Sl C)}, (∀ x ∈ w, ∀ e ∈ x.src ++ x.tgt, e.1 ≠ c') →
      w.map (blueSlice σ) = w := fun {w} h => by
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id w)
    obtain ⟨l, x, r⟩ := x
    have h' := h _ hx
    simp only [Slice.src, Slice.tgt] at h'
    show (⟨l.map _, x.mapColours σ _, r.map _⟩ : Sl C) = ⟨l, x, r⟩
    rw [line fun e he => h' e (by simp [he]), line fun e he => h' e (by simp [he]),
      mapColours_gen_eq_self fun e he => hσ (h' e (by
        rcases List.mem_append.1 he with he | he <;> simp [he]))]
  have hs : ∀ e ∈ s ++ r, e.1 ≠ c' := fun e he => by
    rcases IsPath.eq_or_exists_tgt hb with h | ⟨x, hx, h⟩
    · simp [h] at he
    · exact hne x (List.mem_append_left _ hx) e (List.mem_append_right _ (h ▸ he))
  obtain ⟨p, q, e⟩ := hw
  refine ⟨G.substitute σ (substituteBox σ), d.mapColours σ (substituteBox σ), ?_, ?_, ?_⟩
  · have h := substitute_withLoops_isIsotopic R K.toFramedLink (fun _ => c') σ
      (fun e => hσ (hfresh e)) hd
    rw [hσc] at h
    exact .trans _ _ _ (.symm _ _ h) (hG.substitute (f := σ) (g := substituteBox σ))
  · rw [RibbonPicture.ofGraph_substitute]
    exact hdraw.mapColours
  · have h := Equivalent.mapColours σ (substituteBox σ) e
    have hsl : (SlicedTangle.mapColours σ (substituteBox σ) ⟨_, q⟩ :
        SlicedTangle C (Box C) [] []).slices =
        b ++ ((kinkedCircleWord o s c o).map (Slice.whisker · [] r) ++ a) := by
      show List.map (blueSlice σ) _ = _
      rw [List.map_append, List.map_append, map_mapColours_whisker,
        map_mapColours_kinkedCircleWord, hσc, line (l := s) fun e he => hs e (by simp [he]),
        line (l := r) fun e he => hs e (by simp [he]), word fun x hx => hne x (by simp [hx]),
        word fun x hx => hne x (by simp [hx])]
      rfl
    have h' : WordIsotopic [] [] (d.mapColours σ (substituteBox σ)).slices _ :=
      ⟨_, (SlicedTangle.mapColours σ (substituteBox σ) ⟨_, q⟩).isPath, h⟩
    rwa [hsl] at h'

/-- **The words of a blow-down** for a circle of framing `ε = ±1`, up to its direction. -/
theorem exists_blowDown_words_of_framing [HasZeroMorphisms C] (c : C) {c' : C}
    (R R' : ClosedGraph C) (e₀ : R.1.Strand) (hfresh : ∀ e, R.1.strandColour e ≠ c')
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (K : SpatialFramedLink) (hK : K.numComponents = 1)
    (hcirc : ∀ i, range (K.curve i) = horizontalUnitCircle) (hf : ∀ i, K.framingNumber i = ε)
    (hwall : Disjoint R.1.image twistWall)
    (hR' : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (-ε)) R.1 R'.1)
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    ∃ (o : Bool) (t : Fin K.numComponents → Bool)
      (hd' : Disjoint (K.reverseComponents t).toFramedLink.image R.1.image)
      (s r : List (TangleEnd C)) (b a : List (Sl C)), ε = (bif o then 1 else -1) ∧
      IsPath [] b (s ++ r) ∧ IsPath (s ++ r) a [] ∧
      (∀ e, Occurs (R.1.strandColour e) (b ++ a)) ∧
      IsGraphWord (withLoops R (K.reverseComponents t).toFramedLink (fun _ => c) hd')
        (b ++ ((kinkedCircleWord o s c o).map (Slice.whisker · [] r) ++ a)) ∧
      IsGraphWord R' (b ++ ((fullTurnWord (!o) s).map (Slice.whisker · [] r) ++ a)) := by
  obtain ⟨o, rfl⟩ : ∃ o : Bool, ε = bif o then 1 else -1 :=
    hε.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  have : Subsingleton (Fin K.numComponents) := by rw [hK]; infer_instance
  let i₀ : Fin K.numComponents := ⟨0, by omega⟩
  -- a link running in the direction of its sign
  have key : ∀ t : Fin K.numComponents → Bool, (∃ g : CircleReparam,
      ∀ (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hn : ∀ t, θ (t + 1) = θ t + (-1 : ℤ) * (2 * π)),
        (∀ u, (K.reverseComponents t).curve i₀ u = (flat θ _ hθ hn).curve o (g.toFun u)) ∧
          AreFramingsHomotopic ((K.reverseComponents t).curve i₀)
            ((K.reverseComponents t).framing i₀)
            (fun u => (flat θ _ hθ hn).field o (g.toFun u))) → ∃ (o' : Bool)
      (t : Fin K.numComponents → Bool)
      (hd' : Disjoint (K.reverseComponents t).toFramedLink.image R.1.image)
      (s r : List (TangleEnd C)) (b a : List (Sl C)),
      (bif o then 1 else -1 : ℤ) = (bif o' then 1 else -1) ∧
      IsPath [] b (s ++ r) ∧ IsPath (s ++ r) a [] ∧
      (∀ e, Occurs (R.1.strandColour e) (b ++ a)) ∧
      IsGraphWord (withLoops R (K.reverseComponents t).toFramedLink (fun _ => c) hd')
        (b ++ ((kinkedCircleWord o' s c o').map (Slice.whisker · [] r) ++ a)) ∧
      IsGraphWord R' (b ++ ((fullTurnWord (!o') s).map (Slice.whisker · [] r) ++ a)) := by
    rintro t ⟨g, hg⟩
    have hd' : Disjoint (K.reverseComponents t).toFramedLink.image R.1.image := by
      rw [SpatialFramedLink.toFramedLink_image_eq]
      refine Eq.subst (motive := fun A => Disjoint A R.1.image) ?_ (K.toFramedLink_image_eq ▸ hd)
      exact (K.toLink.image_reverseComponents_eq t).symm
    have hrange : ∀ i, range ((K.reverseComponents t).curve i) = horizontalUnitCircle := fun i => by
      rw [← hcirc i]
      show range (fun u => if t i then K.curve i (-u) else K.curve i u) = _
      cases t i
      · rfl
      · exact (neg_surjective (G := ℝ)).range_comp (K.curve i)
    obtain ⟨s, r, b, a, h⟩ := exists_blowDown_words o c R R' e₀ hfresh (K.reverseComponents t) hK
      hrange g (fun θ hθ hn (i : Fin K.numComponents) => Subsingleton.elim i₀ i ▸ hg θ hθ hn) hwall
      (by cases o <;> exact hR') hd'
    exact ⟨o, t, hd', s, r, b, a, rfl, h⟩
  obtain ⟨o₀, g₀, hflat⟩ := CylinderProfile.exists_flat_of_range K i₀ (hcirc i₀) (hf i₀)
  have hm : ∀ p : Bool, (bif p then -(bif p then 1 else -1) else (bif p then 1 else -1) : ℤ) = -1 :=
    fun p => by cases p <;> rfl
  by_cases ho : o₀ = o
  · subst ho
    rw [hm] at hflat
    exact key (fun _ => false) ⟨g₀, hflat⟩
  · obtain rfl : o₀ = !o := Bool.eq_not.2 ho
    set K' := K.reverseComponents fun _ => true
    have hcirc' : range (K'.curve i₀) = horizontalUnitCircle := by
      show range (fun t => K.curve i₀ (-t)) = _
      rw [← hcirc i₀]
      exact (neg_surjective (G := ℝ)).range_comp (K.curve i₀)
    have hf' : K'.framingNumber i₀ = bif o then 1 else -1 :=
      (K.framingNumber_reverseComponents _ i₀).trans (hf i₀)
    obtain ⟨o', g', hflat'⟩ := CylinderProfile.exists_flat_of_range K' i₀ hcirc' hf'
    have hdir : ∀ t, K.curve i₀ t = CylinderProfile.point (!o) (2 * π * g₀.toFun t) 0 := (hflat
      (fun t => (bif !o then -(bif o then 1 else -1) else (bif o then 1 else -1) : ℤ) *
        (2 * π) * t) (by fun_prop) fun t => by ring).1
    obtain rfl : o' = o := (CylinderProfile.eq_not_of_reversed (g := g₀) (g' := g') fun t =>
      (hdir (-t)).symm.trans ((hflat'
        (fun t => (bif o' then -(bif o then 1 else -1) else (bif o then 1 else -1) : ℤ) *
          (2 * π) * t) (by fun_prop) fun t => by ring).1 t)).trans (Bool.not_not o)
    rw [hm] at hflat'
    exact key (fun _ => true) ⟨g', hflat'⟩

end Lyubashenko.Bichrome

end
