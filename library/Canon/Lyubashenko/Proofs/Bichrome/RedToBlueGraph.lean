import Canon.Lyubashenko.Proofs.Bichrome.BlowDown
import Canon.Lyubashenko.Proofs.Bichrome.CubeReplace
import Canon.Lyubashenko.Proofs.Bichrome.CubeSubstitution
import Canon.Lyubashenko.Proofs.Bichrome.CutColours
import Canon.Lyubashenko.Proofs.Bichrome.LoopDrawing
import Canon.Lyubashenko.Proofs.Bichrome.RedLoops
import Canon.Lyubashenko.Proofs.Bichrome.RedToBlue
import Canon.Lyubashenko.Proofs.Bichrome.RowMinima

/-!
# A red loop in space traded for a coupon in a cube

A red loop runs through the standard cube beside a strand of the ideal, to its left.  The value
is that of the graph in which the loop has a blue colour and the two strands carry in the cube
the coupon that takes the place of the loop.

## Main results

* `Lyubashenko.Bichrome.graphValue_substitute`: recoloured graphs.
* `Lyubashenko.Bichrome.graphValue_redToBlue`: a loop with a red colour of its own.
* `Lyubashenko.Bichrome.graphValue_redLoops_redToBlue`: one of several red loops of one colour.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Canon.Skein Canon.Skein.RibbonLevel
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {k : Type w} [Field k] [Preadditive C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red red' : C → Prop}
  {I : ObjectProperty C} {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}

/-- **Recoloured graphs**: the value is that for the pulled back red colours. -/
theorem graphValue_substitute (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    (hα : IsReversalFixed j α) {g : C → C} (hb : ∀ X, ¬ red (g X) → g X = X)
    {T T' : ClosedGraph C} (hT : IsAdmissibleGraph (fun X => red (g X)) I T)
    (hT' : IsAdmissibleGraph red I T') (h : T'.IsIsotopic (T.substitute g (substituteBox g))) :
    graphValue j α red t T' = graphValue j α (fun X => red (g X)) t T := by
  obtain ⟨U, d, hiso, hdraw⟩ := exists_isIsotopic_isDrawing T
  have hdraw' : IsDrawing (RibbonPicture.ofGraph (U.substitute g (substituteBox g)).1)
      (d.mapColours g (substituteBox g)) := by
    rw [RibbonPicture.ofGraph_substitute]
    exact hdraw.mapColours
  have hT₁ : (Prod.map g _root_.id : TangleEnd C → TangleEnd C) = redirectEnd g fun _ => false :=
    funext fun a => by simp [redirectEnd, Prod.map]
  have hslices : (d.mapColours g (substituteBox g)).slices =
      d.slices.map (redirectSlice g fun _ => false) :=
    List.map_congr_left fun x _ => (Slice.mapColours_eq_mapEnds x).trans
      (congrArg (fun T => x.mapEnds T (castBox T)) hT₁)
  rw [graphValue_eq_of_isDrawing hj hI ht hT'
      (.trans _ _ _ h (hiso.substitute (f := g) (g := substituteBox g))) hdraw',
    graphValue_eq_of_isDrawing hj hI ht hT hiso hdraw, hslices]
  exact value_redirect hj hα (fun X hX => ⟨hb X hX, rfl⟩) d.isPath
    (isAdmissible_of_isDrawing (hT.of_isIsotopic hiso) hdraw).1

variable {σ : C → C} {c : C}

/-- **A red loop of a colour of its own is traded for a blue one with a coupon.** -/
theorem graphValue_redToBlue (hσ : IsBlueing red red' σ c) (hj : IsRightDualCoend F j)
    (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {T RX : ClosedGraph C} (hT : IsAdmissibleGraph red I T) (hRX : IsAdmissibleGraph red' I RX)
    (i : Fin T.1.numLoops) (hi : T.1.loopColour i = c)
    (huniq : ∀ e, T.1.strandColour e = c → e = Sum.inl i)
    {p : TangleEnd C} (hp : ¬ red p.1) (hpI : I p.1) {d : Bool}
    {h : Box C [p] [(σ c, !d), (σ c, d), p]} {f : Box C [(σ c, d), p] [(σ c, d), p]}
    (hh : Same [(⟨[], .coupon h, []⟩ : Sl C), legS j [] [p] (!d) (σ c)] [pointS [] [p] α])
    (hf : Same [(⟨[], .cup (σ c, !d), [p]⟩ : Sl C), ⟨[(σ c, !d)], .coupon f, []⟩]
      [(⟨[], .coupon h, []⟩ : Sl C)])
    {δ : ℝ} (hδ : 0 < δ) {x x' : Fin 2 → ℝ}
    (hin : IsDrawing ((RibbonPicture.ofGraph T.1).restrict closedBox)
      (SlicedTangle.id (Coupon := Box C) [(c, d), p]))
    (hrow : IsStraightRow (RibbonPicture.ofGraph T.1) [(c, d), p] x (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph T.1) [(c, d), p] x' 1 (1 + δ))
    (hout : ((RibbonPicture.ofGraph T.1).mapColours σ (substituteBox σ)).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph RX.1).restrict closedBoxᶜ)
    (hinX : IsDrawing ((RibbonPicture.ofGraph RX.1).restrict closedBox)
      (SlicedTangle.couponDiagram f))
    (hrowX : IsStraightRow (RibbonPicture.ofGraph RX.1) [(σ c, d), p] x (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph RX.1) [(σ c, d), p] x' 1 (1 + δ)) :
    graphValue j α red t T = graphValue j α red' t RX := by
  classical
  let s : List (TangleEnd C) := [(c, d), p]
  let s' : List (TangleEnd C) := [(σ c, d), p]
  have hs' : s.map (Prod.map σ _root_.id) = s' := by
    simp [s, s', Prod.map, hσ.fix _ (hσ.ne_of_blue hp)]
  have hslice : ∀ {u : List (TangleEnd C)} (q : Box C u u),
      (SlicedTangle.couponDiagram q).slices = [(⟨[], .coupon q, []⟩ : Sl C)] := fun q => by
    simp [ofGenerator]
  -- the loop in its colour with a coupon in the cube
  obtain ⟨T', hout', hin', hlo, hhi⟩ := exists_graph_replace_in_cube T hin hδ hrow.1 hrow.2
    (SlicedTangle.couponDiagram (𝟙 (lineObj s) : Box C s s))
  obtain ⟨b, a, hb, ha, hD⟩ := exists_common_surroundings ![T, T']
    ![SlicedTangle.id (Coupon := Box C) s, SlicedTangle.couponDiagram (𝟙 (lineObj s) : Box C s s)]
    (fun m n => by
      fin_cases m <;> fin_cases n <;> first | rfl | exact hout' | exact hout'.symm)
    (fun m => by fin_cases m <;> assumption)
    hδ (x := x) (x' := x') (Fin.forall_fin_two.2 ⟨hrow, hlo, hhi⟩)
  set r := turnEnds s with hr
  obtain ⟨U₀, D₀, iso₀, draw₀, sl₀⟩ := hD 0
  obtain ⟨U₁, D₁, iso₁, draw₁, sl₁⟩ := hD 1
  replace sl₀ : D₀.slices = b ++ a := by simpa [SlicedTangle.id] using sl₀
  replace sl₁ : D₁.slices = b ++ (⟨[], .coupon (𝟙 (lineObj s) : Box C s s), r⟩ :: a) := by
    refine sl₁.trans ?_
    simp [hslice, Slice.whisker]
  have hA : IsAdmissible red I (b ++ a) :=
    sl₀ ▸ isAdmissible_of_isDrawing (hT.of_isIsotopic iso₀) draw₀
  obtain ⟨sb, sa⟩ := isSeparated_append.1 hA.1
  rw [graphValue_eq_of_isDrawing hj hI ht hT iso₀ draw₀, sl₀,
    value_redToBlue hσ hj hI ht hp hpI (l := []) (r := r) (d := d) (by simpa [s] using hb)
      (by simpa [s] using ha) sb sa
      (fun b' y a' e₁ e hk he => mate_ne_movedWord iso₀ draw₀ hσ.red_colour i hi huniq
        (s := s) ⟨(c, d), by simp [s], rfl⟩ (by simpa [s] using hb) (by simpa [s] using ha)
        sb sa sl₀ e₁ hk he) hh hf]
  -- new colours, and the coupon of the trade for the one in the cube
  let g : ∀ {s₀ t₀ : List (TangleEnd C)}, Box C s₀ t₀ →
      Box C (s₀.map (Prod.map σ _root_.id)) (t₀.map (Prod.map σ _root_.id)) :=
    fun {s₀ t₀} box => if e : s₀ = s ∧ t₀ = s then
      eqToHom (congrArg lineObj ((congrArg _ e.1).trans hs')) ≫ f ≫
        eqToHom (congrArg lineObj ((congrArg _ e.2).trans hs')).symm
    else substituteBox σ box
  have hgne : ∀ {s₀ t₀ : List (TangleEnd C)} (box : Box C s₀ t₀),
      (∀ z ∈ s₀ ++ t₀, ¬ red z.1) → g box = substituteBox σ box := fun {s₀ t₀} box hz =>
    dif_neg fun (e : s₀ = s ∧ t₀ = s) => hz (c, d)
      (List.mem_append_left _ (by rw [e.1]; simp [s])) hσ.red_colour
  have hmap : ∀ {w : List (Sl C)}, IsSeparated red w →
      w.map (Slice.mapColours σ g) = w.map (blueSlice σ) := fun {w} hw =>
    List.map_congr_left fun y hy => by
      obtain ⟨l₀, q, r₀⟩ := y
      cases q with
      | coupon box =>
        simp [blueSlice, Slice.mapColours, Generator.mapColours,
          hgne box (isSeparated_iff.1 hw _ hy _ _ box rfl)]
      | _ => rfl
  have key : ∀ {u v : List (TangleEnd C)} (eu : u = [(σ c, d), p])
      (ev : v = [(σ c, d), p]) (l₀ r₀ : List (TangleEnd C)),
      (⟨l₀, .coupon (eqToHom (congrArg lineObj eu) ≫ f ≫
        eqToHom (congrArg lineObj ev).symm : Box C u v), r₀⟩ : Sl C) =
        ⟨l₀, .coupon f, r₀⟩ := by
    rintro _ _ rfl rfl l₀ r₀
    exact congrArg (fun q : Box C [(σ c, d), p] [(σ c, d), p] => (⟨l₀, .coupon q, r₀⟩ : Sl C))
      ((Category.id_comp _).trans (Category.comp_id _))
  have hcp : ∀ l₀ r₀ : List (TangleEnd C),
      (⟨l₀, .coupon (𝟙 (lineObj s) : Box C s s), r₀⟩ : Sl C).mapColours σ g =
        ⟨l₀.map (Prod.map σ _root_.id), .coupon f, r₀.map (Prod.map σ _root_.id)⟩ := fun l₀ r₀ => by
    simp only [Slice.mapColours, Generator.mapColours, g, and_self, dite_true]
    exact key hs' hs' _ _
  -- the graph to which the coupon belongs
  have oX : (RibbonPicture.ofGraph (T'.substitute σ g).1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph RX.1).restrict closedBoxᶜ := by
    rw [RibbonPicture.ofGraph_substitute, RibbonPicture.restrict_mapColours, hout', ← hout,
      RibbonPicture.restrict_mapColours]
    refine Prod.ext rfl (Set.image_congr fun q hq => ?_)
    obtain ⟨⟨m, rfl⟩, -⟩ := hq
    exact Prod.ext rfl (by simp [hgne (T.1.label m).box (hT.1 m)])
  have hdr : ∀ {u : List (TangleEnd C)} (_ : u = s') {P : SpacePicture C (Box C)}
      (D : SlicedTangle C (Box C) u u),
      D.slices = [(⟨[], .coupon f, []⟩ : Sl C)] → IsDrawing P D →
        IsDrawing P (SlicedTangle.couponDiagram f) := by
    rintro _ rfl P D hD₂ h₂
    rwa [show SlicedTangle.couponDiagram f = D from SlicedTangle.ext ((hslice f).trans hD₂.symm)]
  have iX : IsDrawing ((RibbonPicture.ofGraph (T'.substitute σ g).1).restrict closedBox)
      (SlicedTangle.couponDiagram f) := by
    rw [RibbonPicture.ofGraph_substitute, RibbonPicture.restrict_mapColours]
    refine hdr hs' _ ?_ hin'.mapColours
    simp [SlicedTangle.mapColours, hslice, hcp]
  have hrow' : ∀ {u : List (TangleEnd C)} (e : u = s') {P : SpacePicture C (Box C)}
      {y : Fin 2 → ℝ} {lo hi : ℝ}, IsStraightRow P u (y ∘ Fin.cast (by rw [e]; rfl)) lo hi →
        IsStraightRow P s' y lo hi := by
    rintro _ rfl P y lo hi h₂
    exact h₂
  obtain ⟨b₂, a₂, hb₂, ha₂, hD'⟩ := exists_common_surroundings ![RX, T'.substitute σ g]
    (fun _ => SlicedTangle.couponDiagram f)
    (fun m n => by fin_cases m <;> fin_cases n <;> first | rfl | exact oX.symm | exact oX)
    (fun m => by fin_cases m <;> assumption) hδ (x := x) (x' := x')
    (Fin.forall_fin_two.2 ⟨hrowX,
      hrow' hs' (by
        show IsStraightRow (RibbonPicture.ofGraph (T'.substitute σ g).1) _ _ _ _
        rw [RibbonPicture.ofGraph_substitute]
        exact hlo.mapColours),
      hrow' hs' (by
        show IsStraightRow (RibbonPicture.ofGraph (T'.substitute σ g).1) _ _ _ _
        rw [RibbonPicture.ofGraph_substitute]
        exact hhi.mapColours)⟩)
  obtain ⟨V₀, E₀, jso₀, kdraw₀, tl₀⟩ := hD' 0
  obtain ⟨V₁, E₁, jso₁, kdraw₁, tl₁⟩ := hD' 1
  obtain rfl : E₀ = E₁ := SlicedTangle.ext (tl₀.trans tl₁.symm)
  have iso : RX.IsIsotopic (U₁.substitute σ g) :=
    .trans _ _ _ (.trans _ _ _ jso₀ (OneWord.isIsotopic_of_isDrawing kdraw₀ kdraw₁))
      (.trans _ _ _ (.symm _ _ jso₁) (iso₁.substitute (f := σ) (g := g)))
  have draw : IsDrawing (RibbonPicture.ofGraph (U₁.substitute σ g).1) (D₁.mapColours σ g) := by
    rw [RibbonPicture.ofGraph_substitute]
    exact draw₁.mapColours
  rw [graphValue_eq_of_isDrawing hj hI ht hRX iso draw]
  refine congrArg (value j α red' t) ?_
  show _ = D₁.slices.map (Slice.mapColours σ g)
  rw [sl₁, List.map_append, List.map_cons, hmap sb, hmap sa, hcp, List.map_nil]

/-- **One of several red loops of one colour is traded for a coupon in a cube.** The loop is
the left one of two strands in the cube, the right one having a colour in the ideal. -/
theorem graphValue_redLoops_redToBlue (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    (hα : IsReversalFixed j α) {ρ G : C} (hρ : red ρ) (hG : ¬ red G)
    (hfresh : ∀ S : Set C, S.Finite → ∃ X, X ∉ S) {p : TangleEnd C} (hp : ¬ red p.1)
    (hpI : I p.1) {d : Bool}
    {h : Box C [p] [(G, !d), (G, d), p]} {f : Box C [(G, d), p] [(G, d), p]}
    (hh : Same [(⟨[], .coupon h, []⟩ : Sl C), legS j [] [p] (!d) G] [pointS [] [p] α])
    (hf : Same [(⟨[], .cup (G, !d), [p]⟩ : Sl C), ⟨[(G, !d)], .coupon f, []⟩]
      [(⟨[], .coupon h, []⟩ : Sl C)])
    {R RX : ClosedGraph C} (hR : IsAdmissibleGraph red I R) (hRX : IsAdmissibleGraph red I RX)
    (K L : SpatialFramedLink) (hK : K.numComponents = 1)
    (hdK : Disjoint K.toFramedLink.image R.1.image)
    (hdL : Disjoint L.toFramedLink.image (RibbonValue.redLoops ρ R K hdK).1.image)
    (hdX : Disjoint L.toFramedLink.image RX.1.image)
    {δ : ℝ} (hδ : 0 < δ) {x x' : Fin 2 → ℝ}
    (hout : (RibbonPicture.ofGraph (RibbonValue.withLoops R K.toFramedLink (fun _ => G) hdK).1
        ).restrict closedBoxᶜ = (RibbonPicture.ofGraph RX.1).restrict closedBoxᶜ)
    (hin : ∀ X : C, IsDrawing ((RibbonPicture.ofGraph
        (RibbonValue.withLoops R K.toFramedLink (fun _ => X) hdK).1).restrict closedBox)
      (SlicedTangle.id (Coupon := Box C) [(X, d), p]))
    (hrow : ∀ X : C,
      IsStraightRow (RibbonPicture.ofGraph
        (RibbonValue.withLoops R K.toFramedLink (fun _ => X) hdK).1)
        [(X, d), p] x (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph
        (RibbonValue.withLoops R K.toFramedLink (fun _ => X) hdK).1) [(X, d), p] x' 1 (1 + δ))
    (hinX : IsDrawing ((RibbonPicture.ofGraph RX.1).restrict closedBox)
      (SlicedTangle.couponDiagram f))
    (hrowX : IsStraightRow (RibbonPicture.ofGraph RX.1) [(G, d), p] x (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph RX.1) [(G, d), p] x' 1 (1 + δ))
    (hL : Disjoint L.toFramedLink.image (columnBox (-(1 + δ)) (1 + δ))) :
    graphValue j α red t
        (RibbonValue.redLoops ρ (RibbonValue.redLoops ρ R K hdK) L hdL) =
      graphValue j α red t (RibbonValue.redLoops ρ RX L hdX) := by
  classical
  obtain ⟨c, hc⟩ := hfresh ({ρ, G, p.1} ∪ (Set.range R.1.strandColour ∪
    Set.range RX.1.strandColour)) (Set.Finite.union (by simp)
      ((Set.finite_range _).union (Set.finite_range _)))
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, not_or,
    not_exists] at hc
  obtain ⟨⟨hcρ, hcG, hcp⟩, hcR, hcX⟩ := hc
  let g : C → C := fun X => if X = c then ρ else X
  let σ : C → C := fun X => if X = c then G else X
  have hgR : ∀ e, g (R.1.strandColour e) = R.1.strandColour e := fun e => if_neg (hcR e)
  have hgX : ∀ e, g (RX.1.strandColour e) = RX.1.strandColour e := fun e => if_neg (hcX e)
  have hb : ∀ X, ¬ red (g X) → g X = X := fun X hX => by
    by_cases e : X = c
    · exact absurd (by simpa [g, e] using hρ) hX
    · exact if_neg e
  have hσc : σ c = G := if_pos rfl
  have hσ : IsBlueing (fun X => red (g X)) (fun X => red (g X) ∧ X ≠ c) σ c := by
    refine ⟨by simpa [g] using hρ, fun hh => hG ?_, fun X hX => if_neg hX, fun X hX => ?_⟩
    · simpa [hσc, g, Ne.symm hcG] using hh.1
    · exact and_iff_left hX
  have hp' : ¬ red (g p.1) := by simpa [g, Ne.symm hcp] using hp
  -- the loop in a colour of its own
  have im : ∀ col, (RibbonValue.withLoops R K.toFramedLink col hdK).1.image =
      K.toFramedLink.image ∪ R.1.image := fun col => RibbonValue.image_withLoops R _ col hdK
  let T₁ := RibbonValue.withLoops R K.toFramedLink (fun _ => c) hdK
  have hd₁ : Disjoint L.toFramedLink.image T₁.1.image :=
    (im _).symm ▸ (im (fun _ => ρ) ▸ hdL)
  let T := RibbonValue.withLoops T₁ L.toFramedLink (fun _ => ρ) hd₁
  have hT : IsAdmissibleGraph (fun X => red (g X)) I T :=
    ((hR.comap hgR).withLoops _ _ _).withLoops _ _ _
  have hX₁ := (hRX.comap hgX).withLoops L.toFramedLink (fun _ => ρ) hdX
  have hX' : IsAdmissibleGraph (fun X => red (g X) ∧ X ≠ c) I (RibbonValue.redLoops ρ RX L hdX) :=
    ⟨fun m a ha h' => hX₁.1 m a ha h'.1,
      let ⟨e, he, heI⟩ := hX₁.2; ⟨e, fun h' => he h'.1, heI⟩⟩
  have hiso : (RibbonValue.redLoops ρ (RibbonValue.redLoops ρ R K hdK) L hdL).IsIsotopic
      (T.substitute g (substituteBox g)) := by
    refine .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
      ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun i => ?_, fun i => ?_, fun m => ?_,
        fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    · refine Fin.addCases (m := L.numComponents)
        (n := (RibbonValue.redLoops ρ R K hdK).1.numLoops) (fun i => ?_) (fun i => ?_) i
      · show g (Fin.append _ _ (Fin.castAdd _ i)) = Fin.append _ _ (Fin.castAdd _ i)
        erw [Fin.append_left, Fin.append_left]
        exact if_neg (Ne.symm hcρ)
      · show g (Fin.append _ _ (Fin.natAdd _ i)) = Fin.append _ _ (Fin.natAdd _ i)
        erw [Fin.append_right, Fin.append_right]
        refine Fin.addCases (m := K.numComponents) (n := R.1.numLoops) (fun i => ?_) (fun i => ?_) i
        · show g (Fin.append _ _ (Fin.castAdd _ i)) = Fin.append _ _ (Fin.castAdd _ i)
          erw [Fin.append_left, Fin.append_left]
          exact if_pos rfl
        · show g (Fin.append _ _ (Fin.natAdd _ i)) = Fin.append _ _ (Fin.natAdd _ i)
          erw [Fin.append_right, Fin.append_right]
          exact hgR (.inl i)
    · show g (Sum.elim _ _ (finSumFinEquiv.symm i)) = Sum.elim _ _ (finSumFinEquiv.symm i)
      rcases finSumFinEquiv.symm i with l | l
      · exact l.elim0
      · show g (Sum.elim _ _ (finSumFinEquiv.symm l)) = Sum.elim _ _ (finSumFinEquiv.symm l)
        rcases finSumFinEquiv.symm l with l | l
        · exact l.elim0
        · exact hgR (.inr l)
    · show CouponLabel.mapColours g (substituteBox g) (Sum.elim _ _ (finSumFinEquiv.symm m)) =
        Sum.elim _ _ (finSumFinEquiv.symm m)
      rcases finSumFinEquiv.symm m with l | l
      · exact l.elim0
      · show CouponLabel.mapColours g (substituteBox g) (Sum.elim _ _ (finSumFinEquiv.symm l)) =
          Sum.elim _ _ (finSumFinEquiv.symm l)
        rcases finSumFinEquiv.symm l with l | l
        · exact l.elim0
        · refine CouponLabel.mapColours_substituteBox _ fun a ha => ?_
          obtain ⟨e, he⟩ := R.1.exists_edgeColour_eq l ha
          rw [← he]
          exact hgR (.inr e)
  rw [graphValue_substitute hj hI ht hα hb hT ((hR.withLoops _ _ _).withLoops _ _ _) hiso]
  -- the trade
  let i₀ : Fin T.1.numLoops :=
    Fin.natAdd L.numComponents
      (Fin.castAdd R.1.numLoops (⟨0, hK ▸ Nat.one_pos⟩ : Fin K.numComponents))
  have hi₀ : T.1.loopColour i₀ = c := by
    show Fin.append _ (Fin.append _ _) (Fin.natAdd _ (Fin.castAdd _ _)) = c
    erw [Fin.append_right, Fin.append_left]
    rfl
  have huniq : ∀ e, T.1.strandColour e = c → e = Sum.inl i₀ := by
    rintro (e | e) he
    · refine congrArg Sum.inl ?_
      revert he
      refine Fin.addCases (m := L.numComponents) (n := T₁.1.numLoops) (fun e => ?_) (fun e => ?_) e
      · show Fin.append _ _ (Fin.castAdd _ e) = c → _
        erw [Fin.append_left]
        exact fun he => absurd he.symm hcρ
      · refine Fin.addCases (m := K.numComponents) (n := R.1.numLoops) (fun e => ?_) (fun e => ?_) e
        · intro _
          refine congrArg (Fin.natAdd L.numComponents ∘ Fin.castAdd R.1.numLoops) ?_
          exact Fin.ext (by have := e.isLt; omega)
        · show Fin.append _ (Fin.append _ _) (Fin.natAdd _ (Fin.natAdd _ e)) = c → _
          erw [Fin.append_right, Fin.append_right]
          exact fun he => absurd he (hcR (.inl e))
    · exfalso
      revert he
      show Sum.elim _ _ (finSumFinEquiv.symm e) = c → _
      rcases finSumFinEquiv.symm e with l | l
      · exact l.elim0
      · show Sum.elim _ _ (finSumFinEquiv.symm l) = c → _
        rcases finSumFinEquiv.symm l with l | l
        · exact l.elim0
        · exact hcR (.inr l)
  have hcube : Disjoint L.toFramedLink.image closedBox :=
    hL.mono_right (closedBox_subset_columnBox hδ.le)
  have hlo := hL.mono_right (columnBox_subset (le_refl (-(1 + δ))) (by linarith : -1 ≤ 1 + δ))
  have hhi := hL.mono_right (columnBox_subset (by linarith : -(1 + δ) ≤ 1) (le_refl (1 + δ)))
  have fit : ∀ {Y : C}, Y = G →
      ∃ (h' : Box C [p] [(Y, !d), (Y, d), p]) (f' : Box C [(Y, d), p] [(Y, d), p]),
        Same [(⟨[], .coupon h', []⟩ : Sl C), legS j [] [p] (!d) Y] [pointS [] [p] α] ∧
        Same [(⟨[], .cup (Y, !d), [p]⟩ : Sl C), ⟨[(Y, !d)], .coupon f', []⟩]
          [(⟨[], .coupon h', []⟩ : Sl C)] ∧
        IsDrawing ((RibbonPicture.ofGraph (RibbonValue.redLoops ρ RX L hdX).1).restrict closedBox)
          (SlicedTangle.couponDiagram f') ∧
        IsStraightRow (RibbonPicture.ofGraph (RibbonValue.redLoops ρ RX L hdX).1) [(Y, d), p] x
          (-(1 + δ)) (-1) ∧
        IsStraightRow (RibbonPicture.ofGraph (RibbonValue.redLoops ρ RX L hdX).1) [(Y, d), p] x'
          1 (1 + δ) := by
    rintro _ rfl
    exact ⟨h, f, hh, hf, by rw [restrict_withLoops _ _ _ _ hcube]; exact hinX,
      isStraightRow_withLoops hrowX.1 hlo, isStraightRow_withLoops hrowX.2 hhi⟩
  obtain ⟨h', f', hh', hf', hinX', hrowX'⟩ := fit hσc
  rw [graphValue_redToBlue hσ hj hI ht hT hX' i₀ hi₀ huniq hp' hpI hh' hf' hδ
    (x := x) (x' := x') ?_ ⟨?_, ?_⟩ ?_ hinX' hrowX']
  · refine graphValue_congr_red _ fun e => ?_
    have hne : (RibbonValue.redLoops ρ RX L hdX).1.strandColour e ≠ c := by
      rcases e with e | e
      · refine Fin.addCases (m := L.numComponents) (n := RX.1.numLoops) (fun e => ?_)
          (fun e => ?_) e
        · show Fin.append _ _ (Fin.castAdd _ e) ≠ c
          erw [Fin.append_left]
          exact Ne.symm hcρ
        · show Fin.append _ _ (Fin.natAdd _ e) ≠ c
          erw [Fin.append_right]
          exact hcX (.inl e)
      · show Sum.elim _ _ (finSumFinEquiv.symm e) ≠ c
        rcases finSumFinEquiv.symm e with l | l
        · exact l.elim0
        · exact hcX (.inr l)
    simp [g, hne]
  · rw [restrict_withLoops _ _ _ _ hcube]
    exact hin c
  · exact isStraightRow_withLoops (hrow c).1 hlo
  · exact isStraightRow_withLoops (hrow c).2 hhi
  · rw [mapColours_withLoops, mapColours_withLoops,
      RibbonPicture.mapColours_ofGraph_eq_self R.1 fun e => if_neg (hcR e),
      show σ ∘ (fun _ : Fin K.toFramedLink.numComponents => c) = fun _ => G from
        funext fun _ => hσc,
      show σ ∘ (fun _ : Fin L.toFramedLink.numComponents => ρ) = fun _ => ρ from
        funext fun _ => if_neg (Ne.symm hcρ),
      ← RibbonPicture.ofGraph_union _ R.1 (by rwa [FramedLink.image_toRibbonGraph]),
      RibbonPicture.restrict_union]
    simp only [RibbonValue.redLoops, RibbonValue.withLoops] at hout ⊢
    rw [RibbonPicture.ofGraph_union _ RX.1, RibbonPicture.restrict_union, hout]

end Lyubashenko.Bichrome

end
