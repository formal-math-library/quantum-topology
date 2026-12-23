/-
The value of a band carried from the slid left tree to the slid right tree.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.CircleSpine
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SeamedStep
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.StarBand
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.TreeSpine

/-!
# From the slid left tree to the slid right tree

On each seamed tree one path has slid to a chord, so that the paths form a star, and the labels of
the two stars agree.  A band along the left star which is also on the right one, with the same
labels, has on the right the value it has on the left.

## Main results

* `hasBandValue_of_slid_trees`: the statement.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Set Function Manifold TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open BordismB Oriented Oriented.CobBicat BordismPresentation.Model PlanarDomain
open ShortProofs.TuraevViro TuraevViro.Surfaces
open scoped Manifold ContDiff ComplexConjugate unitInterval

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

/-- Of a path every vertex is an end or an inner one. -/
private theorem forall_vertex {L : ℕ} {P : Fin (L + 1 + 1) → Prop} (h₀ : P 0)
    (h₁ : P (Fin.last (L + 1))) (h : ∀ c : Fin L, P c.castSucc.succ) (a : Fin (L + 1 + 1)) :
    P a := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
  · exact h₀
  · by_cases hb : b = Fin.last L
    · subst hb
      rw [Fin.succ_last]
      exact h₁
    · obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 hb
      exact h c

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {Rm RmR : Type} [Finite Rm] [Nonempty Rm] {κ : Type} [Fintype κ] {Sh : BandShape C Rm κ}
  {idx : κ → ι} {V : Type*} [LinearOrder V] [Infinite V] {ΓV : Set (V × V)} {jV : Rm → V × V}
  {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ιm : BordismB.carrier m → ℂ} {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}
  {P : CollarDiffeo (leftTree m) (BordismB.readIn (rightTree m)
    (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)))}
  {reversed : Bool} {p : ι → (circle.sum ((circle.sum circle).sum circle).reverse).carrier}
  {S₀ : BordismB (ClosedOrientedManifold.empty 1)
    (circle.sum ((circle.sum circle).sum circle).reverse)}
  {W₁ : TwoBordism S₀ (seamedLeft m).bendIn} {W : TwoBordism S₀ (seamedRight m).bendIn}
  {T₀ : SurfaceTriangulation reversed S₀ p}
  {F₀ : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)} {L : ℕ}

open Classical in
/-- **From the left star to the right star.**  `TL`, `TR` are the trees before the slides, with
the paths `v`, `w` and labels that agree on the circles and along the third paths; the left slide
gives the labels of the first right path to its chord, the right slide those of the second left
one.  `Q` holds the labels of the steps of the second right path that the slide removed. -/
theorem hasBandValue_of_slid_trees [Nonempty ι] [PreconnectedSpace (seamedRight m).carrier]
    (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree) (hM : IsTreeModels m ιm ιC ιL ιR) {F : ℂ → ℂ}
    (hF : ∀ z, F (conj z) = conj (F z)) (hP : ∀ z, ιR (P z) = F (ιL z))
    (hW : TwoBordism.Class.mk W = TwoBordism.Class.vcomp (TwoBordism.Class.mk W₁)
      (TwoBordism.Class.ofDiffeo (Pieces.bendInDiffeo (regroupSeamed P))))
    -- the trees before the slides
    {TL T : SurfaceTriangulation reversed (seamedLeft m).bendIn p}
    {TR T₂ : SurfaceTriangulation reversed (seamedRight m).bendIn p}
    {ρL : Fin TL.triangulation.numVertices → V} {ρR : Fin TR.triangulation.numVertices → V}
    {φ : Fin TL.triangulation.numVertices → Fin TR.triangulation.numVertices}
    (hφ : SurfaceTriangulation.IsCircleMap TL TR φ)
    (hρφ : ∀ i, TL.OnCircles {i} → ρR (φ i) = ρL i)
    {v : Fin 3 → Fin (L + 1 + 1) → Fin TL.triangulation.numVertices}
    {w : Fin 3 → Fin (L + 1 + 1) → Fin TR.triangulation.numVertices}
    (hends : ∀ l, ρR (w l 0) = ρL (v l 0) ∧
      ρR (w l (Fin.last (L + 1))) = ρL (v l (Fin.last (L + 1))))
    (hpath : ∀ c, ρR (w 2 c) = ρL (v 2 c))
    {zL zR : Fin L → V} (hzL : ∀ c : Fin L, ρR (w 0 c.castSucc.succ) = zL c)
    (hzR : ∀ c : Fin L, ρL (v 1 c.castSucc.succ) = zR c)
    {ΓL : Set TL.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hsL : IsSphereSpine TL.closure.toMap (range Sum.inl) ΓL)
    {ΓR : Set TR.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hsR : IsSphereSpine TR.closure.toMap (range Sum.inl) ΓR)
    {U U₂ : Type} {π : U → Fin TL.triangulation.numVertices} {w₁ : List U}
    {π₂ : U₂ → Fin TR.triangulation.numVertices} {w₂ : List U₂}
    (hpairs : pairEdges _ (sides (w₁.map π)) = ΓL) (hpairs₂ : pairEdges _ (sides (w₂.map π₂)) = ΓR)
    (hcovR : ∀ d : TR.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ ΓR →
      (∃ l, ∃ a : Fin (L + 1),
        ({d.1.1, d.1.2} : Finset _) = {w l a.castSucc, w l a.succ}) ∨
      TR.OnCircles {d.1.1, d.1.2})
    {jR : RmR → TR.triangulation.complex.toPreAbstractSimplicialComplex.Dart} {jVR : RmR → V × V}
    (hjRΓ : ∀ b, (jR b).edge ∈ ΓR) (hjR : ∀ b, (ρR (jR b).1.1, ρR (jR b).1.2) = jVR b)
    {Q : List (V × V)}
    (hQ : ∀ c : Fin (L + 1), (w 1 c.castSucc = w 2 c.castSucc ∧ w 1 c.succ = w 2 c.succ) ∨
      (ρR (w 1 c.castSucc), ρR (w 1 c.succ)) ∈ Q ∨ (ρR (w 1 c.succ), ρR (w 1 c.castSucc)) ∈ Q)
    -- the slid left tree
    {α : Fin 3 → ℝ → (seamedLeft m).carrier}
    (hmark : ∀ l, (ιL ∘ seamedLeftMap m) (leftMark m l) = ((leftCentres l + 1 / 144 : ℝ) : ℂ) ∧
      leftMark m l ∈ rimPoints (ιL ∘ seamedLeftMap m) leftCentres fun _ => 1 / 144)
    (hα' : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t)
    {ρ : Fin T.triangulation.numVertices → V} (hρ : StrictMono ρ)
    (hsame : SamePoints TL.triangulation T.triangulation ρL ρ
      {y | ∃ s ∈ sides (w₁.map (ρL ∘ π)), y = {s.1, s.2}})
    {v' : Fin 3 → Fin (L + 1 + 1) → Fin T.triangulation.numVertices}
    (hv' : ∀ l a, ρ (v' l a) = ρL (v l a))
    (hαv : ∀ l,
      IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (v' l) (α l))
    {vc : Fin (L + 2) → Fin T.triangulation.numVertices}
    (hvc : ρ (vc 0) = ρL (v 0 0) ∧ ρ (vc (Fin.last (L + 1))) = ρL (v 0 (Fin.last (L + 1))) ∧
      ∀ a : Fin L, ρ (vc a.castSucc.succ) = zL a)
    {β : ℝ → (seamedLeft m).carrier}
    (hβ : IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph vc β)
    {A : I → (seamedLeft m).carrier → (seamedLeft m).carrier}
    (hA : IsIsotopyFixing (rimPoints (ιL ∘ seamedLeftMap m) leftCentres fun _ => 1 / 144) A)
    (hβl : IsLowerArc (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144)
      ((seamedLeft m).outCollar (halfLineMk 0, (1 : Circle))) (leftMark m 0) (A 1 ∘ β))
    (hαl : ∀ l, IsLowerArc (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144)
      ((seamedLeft m).outCollar (halfLineMk 0, (1 : Circle))) (leftMark m l) (A 1 ∘ α l))
    (hoff : ∀ s ∈ Ioo (0 : ℝ) 1,
      β s ∉ rimPoints (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144) ∧
      ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, β s ≠ α l t)
    (hfull : IsFullSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hΓV : ∀ e ∈ ΓV, ∃ x ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex
      ρ ΓV, (ρ x.1.1, ρ x.1.2) = e)
    -- the slid right tree
    {α₂ : Fin 3 → ℝ → (seamedRight m).carrier}
    (hmark₂ : ∀ l, (ιR ∘ seamedRightMap m) (rightMark m l) =
        ((rightCentres l + 1 / 144 : ℝ) : ℂ) ∧
      rightMark m l ∈ rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144)
    (hα₂' : ∀ i j, i ≠ j → i = 0 ∨ j = 0 →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α₂ i s ≠ α₂ j t)
    {ρ₂ : Fin T₂.triangulation.numVertices → V} (hρ₂ : StrictMono ρ₂)
    (hsame₂ : SamePoints TR.triangulation T₂.triangulation ρR ρ₂
      {y | ∃ s ∈ sides (w₂.map (ρR ∘ π₂)), y = {s.1, s.2}})
    {w' : Fin 3 → Fin (L + 1 + 1) → Fin T₂.triangulation.numVertices}
    (hw' : ∀ l a, ρ₂ (w' l a) = ρR (w l a))
    (hαv₂ : ∀ l,
      IsPathCurve (L := T₂.triangulation.complex) T₂.triangulation.toHomeomorph (w' l) (α₂ l))
    {vc₂ : Fin (L + 2) → Fin T₂.triangulation.numVertices}
    (hvc₂ : ρ₂ (vc₂ 0) = ρR (w 1 0) ∧ ρ₂ (vc₂ (Fin.last (L + 1))) = ρR (w 1 (Fin.last (L + 1))) ∧
      ∀ a : Fin L, ρ₂ (vc₂ a.castSucc.succ) = zR a)
    {β₂ : ℝ → (seamedRight m).carrier}
    (hβ₂ : IsPathCurve (L := T₂.triangulation.complex) T₂.triangulation.toHomeomorph vc₂ β₂)
    {B : I → (seamedRight m).carrier → (seamedRight m).carrier}
    (hB : IsIsotopyFixing (rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144) B)
    (hβl₂ : IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
      ((seamedRight m).outCollar (halfLineMk 0, (1 : Circle))) (rightMark m 1) (B 1 ∘ β₂))
    (hαl₂ : ∀ l, IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
      ((seamedRight m).outCollar (halfLineMk 0, (1 : Circle))) (rightMark m l) (B 1 ∘ α₂ l))
    (hoff₂ : ∀ s ∈ Ioo (0 : ℝ) 1,
      β₂ s ∉ rimPoints (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144) ∧
      ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, β₂ s ≠ α₂ l t)
    (hfull₂ : IsFullSpine T₂.closure.toMap (range Sum.inl)
      (labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV))
    (hs₂ : IsSphereSpine T₂.closure.toMap (range Sum.inl)
      (labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV))
    (hstar : ∀ x, T₂.closure.toMap.edge x ∈
        labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV →
      ((ρ₂ x.1.1, ρ₂ x.1.2) ∈ range jVR ∨ (ρ₂ x.1.2, ρ₂ x.1.1) ∈ range jVR) ∧
          (ρ₂ x.1.1, ρ₂ x.1.2) ∉ Q ∧ (ρ₂ x.1.2, ρ₂ x.1.1) ∉ Q ∨
        ∃ i : Fin (L + 1), x.1 = (vc₂ i.castSucc, vc₂ i.succ) ∨
          x.1 = (vc₂ i.succ, vc₂ i.castSucc))
    {j₂ : Rm → T₂.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h₂ : IsBandIn Sh T₂.closure.toMap T₂.closure.orientation T₂.closure.base
      (T₂.closure.colours Y)
      (labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV) j₂
      fun i => Sum.inr (idx i))
    (hj₂ : ∀ b, (ρ₂ (j₂ b).1.1, ρ₂ (j₂ b).1.2) = jV b)
    (h : HasBandValue W₁ T₀ Y r D Sh idx ΓV jV F₀ T ρ) :
    HasBandValue W T₀ Y r D Sh idx ΓV jV F₀ T₂ ρ₂ := by
  obtain ⟨j, hband, -, hj, -, -⟩ := id h
  -- the collars
  obtain ⟨δ, hδ, hd⟩ := (regroupSeamed P).inCollar
  obtain ⟨η, hη, he⟩ := (regroupSeamed P).outCollar
  have hd₀ := fun y => hd (halfLineMk 0, y)
    (show halfLineCoord (halfLineMk 0) < δ by simpa using hδ)
  have he₀ := fun y => he (halfLineMk 0, y)
    (show halfLineCoord (halfLineMk 0) < η by simpa using hη)
  have hreg : ∀ l, regroupSeamed P (leftMark m l) = rightMark m l := fun l => by
    fin_cases l <;> exact hd₀ _
  have hreg₀ : regroupSeamed P ((seamedLeft m).outCollar (halfLineMk 0, (1 : Circle))) =
      (seamedRight m).outCollar (halfLineMk 0, (1 : Circle)) := he₀ _
  -- the stars
  set vs : Fin 3 → Fin (L + 1 + 1) → Fin T.triangulation.numVertices := update v' 0 vc
  set ws : Fin 3 → Fin (L + 1 + 1) → Fin T₂.triangulation.numVertices := update w' 1 vc₂
  have hlab : ∀ l a, ρ (vs l a) = ρ₂ (ws l a) := fun l a => by
    fin_cases l
    · show ρ (update v' 0 vc 0 a) = ρ₂ (update w' 1 vc₂ 0 a)
      rw [update_self, update_of_ne (by decide), hw']
      exact forall_vertex (P := fun a => ρ (vc a) = ρR (w 0 a))
        (hvc.1.trans (hends 0).1.symm) (hvc.2.1.trans (hends 0).2.symm)
        (fun c => (hvc.2.2 c).trans (hzL c).symm) a
    · show ρ (update v' 0 vc 1 a) = ρ₂ (update w' 1 vc₂ 1 a)
      rw [update_self, update_of_ne (by decide), hv']
      exact forall_vertex (P := fun a => ρL (v 1 a) = ρ₂ (vc₂ a))
        (hvc₂.1.trans (hends 1).1).symm (hvc₂.2.1.trans (hends 1).2).symm
        (fun c => (hzR c).trans (hvc₂.2.2 c).symm) a
    · show ρ (update v' 0 vc 2 a) = ρ₂ (update w' 1 vc₂ 2 a)
      rw [update_of_ne (by decide), update_of_ne (by decide), hv', hw', hpath]
  have hαs : ∀ l, IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (vs l)
      (update α 0 β l) := fun l => by
    obtain rfl | hl := eq_or_ne l 0
    · simpa [vs] using hβ
    · simpa [vs, hl] using hαv l
  have hβs : ∀ l, IsPathCurve (L := T₂.triangulation.complex) T₂.triangulation.toHomeomorph (ws l)
      (update α₂ 1 β₂ l) := fun l => by
    obtain rfl | hl := eq_or_ne l 1
    · simpa [ws] using hβ₂
    · simpa [ws, hl] using hαv₂ l
  have hΓV₂ : ∀ e ∈ ΓV, e.1 ∈ ρ₂ '' {x | OnSpine T₂.closure.toMap
        (labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV) x} ∧
      e.2 ∈ ρ₂ '' {x | OnSpine T₂.closure.toMap
        (labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV) x} := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := hΓV e he
    let d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart := ⟨x.1, x.2.1.ne, x.2.2⟩
    have hd' : d.edge = x := Subtype.ext (congrArg Subtype.val (dif_pos x.2.1 : d.edge = _))
    have hon : ∀ b, (j₂ b).1.1 ∈ {y | OnSpine T₂.closure.toMap
          (labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV) y} ∧
        (j₂ b).1.2 ∈ {y | OnSpine T₂.closure.toMap
          (labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV) y} :=
      fun b => ⟨⟨j₂ b, rfl, h₂.cutRim.edge_rim b⟩, T₂.closure.toMap.flip (j₂ b), rfl,
        by rw [CombinatorialMapB.edge_flip_eq]; exact h₂.cutRim.edge_rim b⟩
    rcases exists_rim_label hfull hband hj (hd'.symm ▸ hx : d.edge ∈ _) with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      rw [← hj₂ b, Prod.mk.injEq] at hb
    exacts [⟨⟨_, (hon b).1, hb.1⟩, _, (hon b).2, hb.2⟩,
      ⟨⟨_, (hon b).2, hb.2⟩, _, (hon b).1, hb.1⟩]
  refine hasBandValue_of_slid_stars Y r D hD hT₀ hM hF hP hW hφ hρφ hρ hρ₂
    (samePoints_circles hsL hpairs hsame) (fun i j i' j' hi hj' ⟨a, b, hne, hab, e⟩ => ?_) hfull hs
    hfull₂ hs₂ h₂ hj₂ hΓV₂ (n := 3) (x := leftMark m)
    (a := fun l => rightCentres l + 1 / 144)
    ((congrArg _ hreg₀).trans (outCollar_zero_of_isAxialModel (isAxialModel_seamedRight hM) 1))
    (fun l => hreg l ▸ (hmark₂ l).1)
    (fun l => (hmark l).2) (fun l => ?_) ?_ hαs hβs hlab hA hB
    (isLowerArc_update hβl hαl)
    (fun l => hreg₀.symm ▸ (hreg l).symm ▸ isLowerArc_update hβl₂ hαl₂ l)
    (fun _ _ hij _ hs _ ht => apart_update hβl hαl (fun l => (hmark l).2)
      (fun s hs => (hoff s hs).2) hα' hij hs ht)
    (fun _ _ hij _ hs _ ht => apart_update hβl₂ hαl₂ (fun l => (hmark₂ l).2)
      (fun s hs => (hoff₂ s hs).2) (fun i j hi hj hij => hα₂' i j hij (by
        revert hi hj hij; fin_cases i <;> fin_cases j <;> simp)) hij hs ht)
    (fun d hd => ?_) h
  · -- edges on the circles of the right tree
    refine samePoints_circles hsR hpairs₂ hsame₂ i j i' j' hi hj' ⟨φ a, φ b, ?_, ?_, ?_⟩
    · have ha : TL.OnCircles {a} := by
        obtain ⟨x, y, hxy, hpos⟩ := hab
        exact ⟨x, y, hxy, fun u hu => hpos u (by simp [Finset.mem_singleton.1 hu])⟩
      have hb : TL.OnCircles {b} := by
        obtain ⟨x, y, hxy, hpos⟩ := hab
        exact ⟨x, y, hxy, fun u hu => hpos u (by simp [Finset.mem_singleton.1 hu])⟩
      exact hφ.1.injOn.ne ha hb hne
    · simpa [Finset.image_insert] using hφ.onCircles_image hab
    · have hsub : ∀ u ∈ ({a, b} : Finset _), TL.OnCircles {u} := by
        obtain ⟨x, y, hxy, hpos⟩ := hab
        exact fun u hu => ⟨x, y, hxy, fun q hq => hpos q (Finset.mem_singleton.1 hq ▸ hu)⟩
      rw [e, hρφ a (hsub a (by simp)), hρφ b (hsub b (by simp))]
  · fin_cases l <;> exact (seamedLeft m).inCollar_ne_outCollar _ _
  · intro l l' e
    have e' := congrArg (ιL ∘ seamedLeftMap m) e
    rw [(hmark l).1, (hmark l').1, Complex.ofReal_inj] at e'
    revert e'
    fin_cases l <;> fin_cases l' <;> norm_num [leftCentres]
  · -- the edges of the right star
    have hordered : ∀ l (c : Fin (L + 1)),
        ({ρ₂ d.1.1, ρ₂ d.1.2} : Set V) = {ρ (vs l c.castSucc), ρ (vs l c.succ)} →
        ∃ l, ∃ e : Fin (L + 1),
          ρ₂ d.1.1 = ρ (vs l e.castSucc) ∧ ρ₂ d.1.2 = ρ (vs l e.succ) ∨
          ρ₂ d.1.1 = ρ (vs l e.succ) ∧ ρ₂ d.1.2 = ρ (vs l e.castSucc) := fun l c e =>
      ⟨l, c, (Set.pair_eq_pair_iff.1 e).imp id id⟩
    rcases hstar d hd with ⟨hr, hq₁, hq₂⟩ | ⟨c, hc⟩
    · obtain ⟨b, hb⟩ : ∃ b, ({ρR (jR b).1.1, ρR (jR b).1.2} : Set V) =
          {ρ₂ d.1.1, ρ₂ d.1.2} := by
        rcases hr with ⟨b, hb⟩ | ⟨b, hb⟩ <;> rw [← hjR b, Prod.mk.injEq] at hb <;>
          refine ⟨b, ?_⟩ <;> rw [hb.1, hb.2]
        exact Set.pair_comm _ _
      rcases hcovR (jR b) (hjRΓ b) with ⟨l, c, e⟩ | e
      · have e' : ({ρ₂ d.1.1, ρ₂ d.1.2} : Set V) = {ρR (w l c.castSucc), ρR (w l c.succ)} := by
          have := congrArg (Set.image ρR) (Finset.coe_inj.2 e)
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair] at this
          exact hb.symm.trans this
        have hlift : ∀ l, l ≠ 1 → ({ρ₂ d.1.1, ρ₂ d.1.2} : Set V) =
            {ρR (w l c.castSucc), ρR (w l c.succ)} →
            ({ρ₂ d.1.1, ρ₂ d.1.2} : Set V) = {ρ (vs l c.castSucc), ρ (vs l c.succ)} :=
          fun l hl e => by simpa [hlab, ws, hl, hw'] using e
        by_cases hl : l = 1
        · subst hl
          rcases hQ c with ⟨h1, h2⟩ | hmem
          · rw [h1, h2] at e'
            exact Or.inl (hordered 2 c (hlift 2 (by decide) e'))
          · exfalso
            rcases Set.pair_eq_pair_iff.1 e' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rcases hmem with h3 | h3 <;> rw [← h1, ← h2] at h3
            exacts [hq₁ h3, hq₂ h3, hq₂ h3, hq₁ h3]
        · exact Or.inl (hordered l c (hlift l hl e'))
      · obtain ⟨s, hs', himg⟩ := hφ.exists_preimage e
        have hset : (s : Set _).image φ = {(jR b).1.1, (jR b).1.2} := by
          rw [← Finset.coe_image, himg]
          simp
        have hsub : ∀ u ∈ s, TL.OnCircles {u} := by
          obtain ⟨x, y, hxy, hpos⟩ := hs'
          exact fun u hu => ⟨x, y, hxy, fun q hq => hpos q (Finset.mem_singleton.1 hq ▸ hu)⟩
        obtain ⟨a, ha, ea⟩ : (jR b).1.1 ∈ (s : Set _).image φ := hset ▸ Or.inl rfl
        obtain ⟨a', ha', ea'⟩ : (jR b).1.2 ∈ (s : Set _).image φ := hset ▸ Or.inr rfl
        have hpair : TL.OnCircles {a, a'} := by
          obtain ⟨x, y, hxy, hpos⟩ := hs'
          refine ⟨x, y, hxy, fun q hq => hpos q ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          exacts [ha, ha']
        refine Or.inr ⟨a, a', hpair, Finset.coe_inj.1 ?_⟩
        simp only [Finset.coe_insert, Finset.coe_singleton]
        rw [← hρφ a (hsub a ha), ← hρφ a' (hsub a' ha'), ea, ea', hb]
    · refine Or.inl (hordered 1 c ?_)
      rw [hlab, hlab]
      rcases hc with hc | hc <;> simp [hc, ws, Set.pair_comm]

end ShortProofs.TuraevViroExtended

end
