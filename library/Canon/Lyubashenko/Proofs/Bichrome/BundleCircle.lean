import Canon.Lyubashenko.Proofs.Bichrome.CircleCoupon
import Canon.Lyubashenko.Proofs.Bichrome.CubeSubstitution
import Canon.Lyubashenko.Proofs.Bichrome.EncircledRow
import Canon.Lyubashenko.Proofs.Bichrome.GraphValue
import Canon.Lyubashenko.Proofs.Bichrome.SurgeryLaws

/-!
# A red circle round a row of blue strands

A flat red circle of framing number zero round a straight blue row in the cube of a graph in
space turns, up to isotopy, into the circle of the drawing of the encircling.  So a scalar `ζ`
that cuts such circles in words cuts them in graphs: the value is `ζ` times the sum of the values
of the graphs that show the two coupons of dual families in the cube instead.

## Main results

* `Lyubashenko.Bichrome.graphValue_bundleCircle`: a circle round a row is cut.
-/

open CategoryTheory MonoidalCategory Limits Real
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Canon.Skein Canon.Skein.RibbonLevel
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [HasZeroMorphisms C] {k : Type w} [Field k]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}
  {I : ObjectProperty C} {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}

/-- **A red circle round a row is cut.**  A graph `G` is straight on a blue row `s` through the
cube, the link `L` misses the column of the row, and `L'` is `L` with a flat circle `K` of
framing number zero round the row.  If in words the circle round `s` is cut by `ζ` and the
coupons `y n`, `x n`, then the value with `L'` is `ζ` times the sum of the values with `L` of the
graphs `G' n` that agree with `G` off the cube and show these two coupons in it. -/
theorem graphValue_bundleCircle (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {ρ : C} (hρ : red ρ) {s : List (TangleEnd C)} {A : Type*} [Fintype A] {ζ : k}
    {y : A → (lineObj s ⟶ 𝟙_ C)} {x : A → (𝟙_ C ⟶ lineObj s)}
    (hcut : ∀ {b a : List (Sl C)}, IsPath [] b (s ++ turnEnds s) →
      IsPath (s ++ turnEnds s) a [] → IsSeparated red b → IsSeparated red a →
      ∀ {z : TangleEnd C}, z ∈ (nf red b).ends ++ (nf red a).ends → I z.1 →
        value j α red t (b ++ ((circleWord true s ρ).map (Slice.whisker · [] (turnEnds s)) ++ a)) =
          ζ * ∑ n, value j α red t (b ++ (⟨[], .coupon (s := s) (t := []) (y n), turnEnds s⟩ ::
            ⟨[], .coupon (s := []) (t := s) (x n), turnEnds s⟩ :: a)))
    {G : ClosedGraph C} (hG : IsAdmissibleGraph red I G) {δ : ℝ} (hδ : 0 < δ)
    (hrow : IsStraightRow (RibbonPicture.ofGraph G.1) s (Encircled.lane s.length) (-(1 + δ))
      (1 + δ))
    {L K L' : SpatialFramedLink} (hK : K.numComponents = 1)
    (hcurve : ∀ i u, K.curve i u =
      !₂[3 / 4 * cos (2 * π * u), 0, -(3 / 4 * sin (2 * π * u))])
    (hframe : ∀ i, K.framingNumber i = 0)
    (hL : Disjoint L.toFramedLink.image (columnBox (-(1 + δ)) (1 + δ)))
    (e : Fin L'.numComponents ≃ Fin L.numComponents ⊕ Fin K.numComponents)
    (he : ∀ i, L'.toFramedLink.band i = Sum.elim L.toFramedLink.band K.toFramedLink.band (e i))
    (hd' : Disjoint L'.toFramedLink.image G.1.image)
    {G' : A → ClosedGraph C} (hG' : ∀ n, IsAdmissibleGraph red I (G' n))
    (hd : ∀ n, Disjoint L.toFramedLink.image (G' n).1.image)
    (hout : ∀ n, (RibbonPicture.ofGraph (G' n).1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph G.1).restrict closedBoxᶜ)
    (hin : ∀ n, IsDrawing ((RibbonPicture.ofGraph (G' n).1).restrict closedBox)
      ((SlicedTangle.couponDiagram (s := s) (t := []) (y n)).comp
        (SlicedTangle.couponDiagram (s := []) (t := s) (x n))))
    (hrow' : ∀ n,
      IsStraightRow (RibbonPicture.ofGraph (G' n).1) s (Encircled.lane s.length) (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph (G' n).1) s (Encircled.lane s.length) 1 (1 + δ)) :
    graphValue j α red t (RibbonValue.redLoops ρ G L' hd') =
      ζ * ∑ n, graphValue j α red t (RibbonValue.redLoops ρ (G' n) L (hd n)) := by
  -- the loops in two groups: the circle last
  have hsplit := hd'
  rw [FramedLink.image_eq_union (L₁ := L.toFramedLink) (L₂ := K.toFramedLink) e he,
    Set.disjoint_union_left] at hsplit
  have hKR : Disjoint K.toFramedLink.image (RibbonValue.redLoops ρ G L hsplit.1).1.image := by
    rw [RibbonValue.image_withLoops, Set.disjoint_union_right]
    exact ⟨FramedLink.disjoint_image_parts (L := L'.toFramedLink) (L₁ := L.toFramedLink)
      (L₂ := K.toFramedLink) e he, hsplit.2⟩
  set R := RibbonValue.redLoops ρ G L hsplit.1
  have hiso : (RibbonValue.redLoops ρ G L' hd').IsIsotopic
      (RibbonValue.withLoops R K.toFramedLink (fun _ => ρ) hKR) := by
    have h := RibbonValue.withLoops_withLoops_isIsotopic (L₁ := L.toFramedLink)
      (L₂ := K.toFramedLink) e he (fun _ => ρ) (fun _ => ρ) hd'
      hsplit.1 hKR
    convert h using 3 with i
    rcases e i <;> rfl
  have hRrow : ∀ a b : ℝ, -(1 + δ) ≤ a → b ≤ 1 + δ →
      IsStraightRow (RibbonPicture.ofGraph R.1) s (Encircled.lane s.length) a b :=
        fun a b ha hb =>
    isStraightRow_withLoops (hrow.mono ha hb) (hL.mono_right (columnBox_subset ha hb))
  obtain ⟨S, hS, hSout, hSin⟩ := RibbonValue.exists_encircled_row R
    (hRrow (-1) 1 (by linarith) (by linarith)) K hK hcurve hframe ρ hKR
  have hadm : IsAdmissibleGraph red I (RibbonValue.redLoops ρ G L' hd') := hG.withLoops _ _ _
  -- the circle and the coupons have common surroundings
  let T : Option A → ClosedGraph C := fun o =>
    o.elim S fun n => RibbonValue.redLoops ρ (G' n) L (hd n)
  let d : Option A → SlicedTangle C (Box C) s s := fun o =>
    o.elim (SlicedTangle.encircling true s ρ) fun n =>
      (SlicedTangle.couponDiagram (s := s) (t := []) (y n)).comp
        (SlicedTangle.couponDiagram (s := []) (t := s) (x n))
  have hcube : Disjoint L.toFramedLink.image closedBox :=
    hL.mono_right (closedBox_subset_columnBox hδ.le)
  have hout' : ∀ o, (RibbonPicture.ofGraph (T o).1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph R.1).restrict closedBoxᶜ := by
    rintro (_ | n)
    · have hsub : closedBoxᶜ ⊆ (modelBoxᶜ : Set E3) :=
        Set.compl_subset_compl.2 fun z hz i => (hz i).le
      show (RibbonPicture.ofGraph S.1).restrict _ = _
      rw [← RibbonPicture.restrict_restrict _ hsub, hSout,
        RibbonPicture.restrict_restrict _ hsub]
    · simp only [T, R, Option.elim, RibbonValue.redLoops, RibbonValue.withLoops]
      rw [RibbonPicture.ofGraph_union, RibbonPicture.ofGraph_union, RibbonPicture.restrict_union,
        RibbonPicture.restrict_union, hout n]
  obtain ⟨b, a, hb, ha, hD⟩ := exists_common_surroundings T d
    (fun o o' => (hout' o).trans (hout' o').symm)
    (by
      rintro (_ | n)
      · exact hSin
      · show IsDrawing ((RibbonPicture.ofGraph (RibbonValue.redLoops ρ (G' n) L (hd n)).1).restrict
          closedBox) (d (some n))
        rw [restrict_withLoops _ _ _ _ hcube]
        exact hin n) hδ (x := Encircled.lane s.length) (x' := Encircled.lane s.length) (by
      rintro (_ | n)
      · have hbox : ∀ {a b : ℝ}, b ≤ -1 ∨ 1 ≤ a → columnBox a b ⊆ modelBoxᶜ :=
          fun hab z hz hm => by
            have := abs_lt.1 (hm 1)
            rcases hab with hab | hab <;> linarith [hz.2.2.1, hz.2.2.2]
        have hS' : ∀ {U : Set E3}, U ⊆ modelBoxᶜ →
            (RibbonPicture.ofGraph S.1).restrict U = (RibbonPicture.ofGraph R.1).restrict U :=
          fun hU => by
            rw [← RibbonPicture.restrict_restrict _ hU, hSout, RibbonPicture.restrict_restrict _ hU]
        exact ⟨(hRrow _ _ le_rfl (by linarith)).congr (hS' (hbox (.inl le_rfl))),
          (hRrow _ _ (by linarith) le_rfl).congr (hS' (hbox (.inr le_rfl)))⟩
      · exact ⟨isStraightRow_withLoops (hd := hd n) (hrow' n).1
            (hL.mono_right (columnBox_subset le_rfl (by linarith))),
          isStraightRow_withLoops (hd := hd n) (hrow' n).2
            (hL.mono_right (columnBox_subset (by linarith) le_rfl))⟩)
  -- the words
  obtain ⟨S₀, D₀, hS₀, hD₀, hsl₀⟩ := hD none
  set r := turnEnds s
  set c := (circleWord (Coupon := Box C) true s ρ).map (Slice.whisker · [] r) with hc
  have hiso₀ : (RibbonValue.redLoops ρ G L' hd').IsIsotopic S₀ :=
    .trans _ _ _ hiso (.trans _ _ _ hS hS₀)
  have hA₀ : IsAdmissible red I D₀.slices :=
    isAdmissible_of_isDrawing (hadm.of_isIsotopic hiso₀) hD₀
  obtain ⟨q₁, q₂, hw⟩ :=
    (((wordIsotopic_circleWord (Coupon := Box C) true s ρ).whisker [] r).appendRight ha).appendLeft
      hb
  have heq := value_eq_of_equivalent (red := red) (t := t) (α := α) hj hI ht (d := D₀)
    (d' := ⟨_, q₂⟩) (by rwa [show D₀ = ⟨_, q₁⟩ from SlicedTangle.ext hsl₀])
  have hAc : IsAdmissible red I (b ++ (c ++ a)) := heq.1.1 hA₀
  obtain ⟨hsep, z, hz, hzI⟩ := hAc
  obtain ⟨sb, sca⟩ := isSeparated_append.1 hsep
  obtain ⟨-, sa⟩ := isSeparated_append.1 sca
  have hends : (nf red c).ends = [] := by
    rw [hc, circleWord_whisker, nf,
      low_of_keep (x := (⟨s, .cup (ρ, true), r⟩ : Sl C)) (g := .cup (ρ, true))
        (by simp [keep, hρ]), nf_plainTail]
    rfl
  have hz' : z ∈ (nf red b).ends ++ (nf red a).ends := by
    simpa [nf_append, Normal.below, hends] using hz
  rw [graphValue_eq_of_isDrawing hj hI ht hadm hiso₀ hD₀, heq.2 hA₀,
    hcut hb ha sb sa hz' hzI]
  refine congrArg (ζ * ·) (Finset.sum_congr rfl fun n _ => ?_)
  obtain ⟨T₁, D₁, hT₁, hD₁, hsl₁⟩ := hD (some n)
  have hA₁ : IsAdmissibleGraph red I (T (some n)) := (hG' n).withLoops _ _ (hd n)
  refine Eq.trans ?_ (graphValue_eq_of_isDrawing hj hI ht hA₁ hT₁ hD₁).symm
  rw [hsl₁]
  simp [d, SlicedTangle.comp, SlicedTangle.ofGenerator, Slice.whisker, r]

end Lyubashenko.Bichrome

end
