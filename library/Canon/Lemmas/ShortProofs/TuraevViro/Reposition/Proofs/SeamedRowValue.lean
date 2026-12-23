/-
The values of the seamed trees in the row of their discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RowValue
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SeamedRows

/-!
# The seamed trees in a row

The states of the triangulations of the two seamed trees are read linearly in the row of the
colours of the discs, by the tree values in any tree over the rims.  The regrouping carries the
readings of the left tree to those of the right tree up to the weights of the slid branches.

## Main results

* `exists_rowValues_of_seamed_trees`: **the two readings.**
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Set Function Manifold TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open BordismB Oriented Oriented.CobBicat BordismPresentation.Model PlanarDomain
open ShortProofs.TuraevViro TuraevViro.Surfaces
open TuraevViro.Excision (leftDualColours)
open scoped Manifold ContDiff ComplexConjugate unitInterval

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open TreeShape DiscMoves

/-- The second of three paths may be listed first. -/
private theorem mem_of_mem_front {α : Type*} {a b c : α} {l : List α} {x : α}
    (h : x ∈ c :: a :: b :: l) : x ∈ a :: b :: c :: l := by
  simp only [List.mem_cons] at h ⊢
  rcases h with h | h | h | h <;> simp [h]

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  {Y : ι → Center C}
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ιm : BordismB.carrier m → ℂ} {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}
  {P : CollarDiffeo (leftTree m) (BordismB.readIn (rightTree m)
    (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)))}
  {p : ι → (circle.sum ((circle.sum circle).sum circle).reverse).carrier}
  {S₀ : BordismB (ClosedOrientedManifold.empty 1)
    (circle.sum ((circle.sum circle).sum circle).reverse)}
  {W₁ : TwoBordism S₀ (seamedLeft m).bendIn} {W : TwoBordism S₀ (seamedRight m).bendIn}
  {T₀ : SurfaceTriangulation false S₀ p} {N : ℕ}
  {RmL RmR κL κR : Type} [Finite RmL] [Finite RmR] [Fintype κL] [Fintype κR] [Nonempty κL]
  [Nonempty κR]

open Classical in
/-- **The readings of the seamed trees.** -/
theorem exists_rowValues_of_seamed_trees [Nonempty ι] [T2Space (seamedLeft m).carrier]
    [PreconnectedSpace (seamedLeft m).carrier] [T2Space (seamedRight m).carrier]
    [PreconnectedSpace (seamedRight m).carrier] (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree)
    (hM : IsTreeModels m ιm ιC ιL ιR) {F : ℂ → ℂ} (hF : ∀ z, F (conj z) = conj (F z))
    (hP : ∀ z, ιR (P z) = F (ιL z))
    (hW : TwoBordism.Class.mk W = TwoBordism.Class.vcomp (TwoBordism.Class.mk W₁)
      (TwoBordism.Class.ofDiffeo (Pieces.bendInDiffeo (regroupSeamed P))))
    {TL : SurfaceTriangulation false (seamedLeft m).bendIn p}
    {TR : SurfaceTriangulation false (seamedRight m).bendIn p}
    (KL : CobordismTriangulation W₁ T₀ TL) (KR : CobordismTriangulation W T₀ TR)
    {φ : Fin TL.triangulation.numVertices → Fin TR.triangulation.numVertices}
    (hφ : SurfaceTriangulation.IsCircleMap TL TR φ) (hN : 2 ≤ N)
    -- the paths
    {v : Fin 3 → Fin (N + N + 1 + 1) → Fin TL.triangulation.numVertices}
    {w : Fin 3 → Fin (N + N + 1 + 1) → Fin TR.triangulation.numVertices}
    (hv : ∀ l, Function.Injective (v l)) (hw : ∀ l, Function.Injective (w l))
    {α : Fin 3 → ℝ → (seamedLeft m).carrier} {β : Fin 3 → ℝ → (seamedRight m).carrier}
    (hαv : ∀ l,
      IsPathCurve (L := TL.triangulation.complex) TL.triangulation.toHomeomorph (v l) (α l))
    (hβw : ∀ l,
      IsPathCurve (L := TR.triangulation.complex) TR.triangulation.toHomeomorph (w l) (β l))
    (hα : ∀ l, IsLowerArc (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144)
      ((seamedLeft m).outCollar (halfLineMk 0, (1 : Circle))) (leftMark m l) (α l))
    (hβ : ∀ l, IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
      ((seamedRight m).outCollar (halfLineMk 0, (1 : Circle))) (rightMark m l) (β l))
    (hmarkL : ∀ l, (ιL ∘ seamedLeftMap m) (leftMark m l) = ((leftCentres l + 1 / 144 : ℝ) : ℂ) ∧
      leftMark m l ∈ rimPoints (ιL ∘ seamedLeftMap m) leftCentres fun _ => 1 / 144)
    (hmarkR : ∀ l, (ιR ∘ seamedRightMap m) (rightMark m l) =
        ((rightCentres l + 1 / 144 : ℝ) : ℂ) ∧
      rightMark m l ∈ rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144)
    (hbranchL : ∀ l, l ≠ 0 → leftCentres l + 1 / 144 ∈ Ioo (leftCentres 0 + 1 / 144) 1 ∧
      ∃ t ∈ Ico (0 : ℝ) 1, MapsTo (α l) (Icc 0 t) (α 0 '' Icc 0 1) ∧
        ∀ s ∈ Ioo t 1, α l s ∉ α 0 '' Icc 0 1)
    (hbranchR : ∀ l, l ≠ 1 → l ≠ 0 → rightCentres l + 1 / 144 ∈ Ioo (rightCentres 1 + 1 / 144) 1 ∧
      ∃ t ∈ Ico (0 : ℝ) 1, MapsTo (β l) (Icc 0 t) (β 1 '' Icc 0 1) ∧
        ∀ s ∈ Ioo t 1, β l s ∉ β 1 '' Icc 0 1)
    (hapartL : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t)
    (hapartR : ∀ i j, i ≠ j → i = 0 ∨ j = 0 →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, β i s ≠ β j t)
    (hv₁ : ∀ c : Fin (N + N), v 1 c.castSucc.succ ∉ range (v 2))
    (hw₀ : ∀ c : Fin (N + N), w 0 c.castSucc.succ ∉ range (w 2)) (hw₀' : w 0 0 = w 2 0)
    (hshared : ∀ c : Fin (N + N + 1 + 1), (c : ℕ) ≤ N + 1 → w 1 c = w 2 c)
    (hw₁ : ∀ c : Fin (N + N), N + 1 ≤ (c : ℕ) → w 1 c.castSucc.succ ∉ range (w 2))
    (hupv : ∀ l (c : Fin (N + N + 1)),
      v l c.castSucc < v l c.succ ↔ (c : ℕ) + 1 ≠ N ∧ (c : ℕ) + 1 ≠ N + N + 1)
    (hupw : ∀ l (c : Fin (N + N + 1)),
      w l c.castSucc < w l c.succ ↔ (c : ℕ) + 1 ≠ N ∧ (c : ℕ) + 1 ≠ N + N + 1)
    -- the spines
    {ΓL : Set TL.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hfullL : IsFullSpine TL.closure.toMap (range Sum.inl) ΓL)
    (hsL : IsSphereSpine TL.closure.toMap (range Sum.inl) ΓL)
    (hveL : ∀ l (a : Fin (N + N + 1)),
      ∃ d : TL.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ ΓL ∧ d.1 = (v l a.castSucc, v l a.succ))
    (hcovL : ∀ d : TL.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ ΓL →
      (∃ l, ∃ a : Fin (N + N + 1),
        ({d.1.1, d.1.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∨
      TL.OnCircles {d.1.1, d.1.2})
    {ΓR : Set TR.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hfullR : IsFullSpine TR.closure.toMap (range Sum.inl) ΓR)
    (hsR : IsSphereSpine TR.closure.toMap (range Sum.inl) ΓR)
    (hveR : ∀ l (a : Fin (N + N + 1)),
      ∃ d : TR.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ ΓR ∧ d.1 = (w l a.castSucc, w l a.succ))
    (hcovR : ∀ d : TR.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ ΓR →
      (∃ l, ∃ a : Fin (N + N + 1),
        ({d.1.1, d.1.2} : Finset _) = {w l a.castSucc, w l a.succ}) ∨
      TR.OnCircles {d.1.1, d.1.2})
    -- the bands
    {ShL : BandShape C RmL κL} {idxL : κL → ι}
    {jL : RmL → TL.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hL : IsBandIn ShL TL.closure.toMap TL.closure.orientation TL.closure.base
      (TL.closure.colours Y)
      ΓL jL fun i => Sum.inr (idxL i))
    (hcutL : hL.cutRim.IsCutSphere k C TL.closure.orientation TL.closure.base)
    {pairL : RmL → RmL} {bL : RmL}
    {oL c₁L c₂L c₃L APL AQL RL QL : List RmL} {csL : List κL}
    (hrimL : IsSubdividedRim ShL pairL bL
      ((leaf nil).append (spike (spike (leaf nil) (spike (leaf nil) nil)) (spike (leaf nil) nil)))
      [APL, AQL, RL, QL] csL
      [oL, APL, AQL, c₁L, (AQL.map pairL).reverse, RL, c₂L, (RL.map pairL).reverse,
        (APL.map pairL).reverse, QL, c₃L, (QL.map pairL).reverse])
    (hcircL : [oL, c₁L, c₂L, c₃L] = csL.map fun i => (ShL.side i).reverse)
    (hpL : ∀ b, pairL b ≠ b → TL.closure.toMap.flip (jL b) = jL (pairL b))
    (hpL' : ∀ b, pairL b = b →
      TL.closure.colours Y (TL.closure.toMap.face (TL.closure.toMap.flip (jL b))) ≠ none)
    (hv₀L : (APL ++ AQL).map (fun b => (jL b).1) = pairs (List.ofFn (v 0)))
    (hv₁L : (APL ++ RL).map (fun b => (jL b).1) = pairs (List.ofFn (v 1)))
    (hv₂L : QL.map (fun b => (jL b).1) = pairs (List.ofFn (v 2)))
    (hlongL : APL.tail ≠ []) (hQL : AQL.tail ≠ [])
    {ShR : BandShape C RmR κR} {idxR : κR → ι}
    {jR : RmR → TR.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hR : IsBandIn ShR TR.closure.toMap TR.closure.orientation TR.closure.base
      (TR.closure.colours Y)
      ΓR jR fun i => Sum.inr (idxR i))
    (hcutR : hR.cutRim.IsCutSphere k C TR.closure.orientation TR.closure.base)
    {pairR : RmR → RmR} {bR : RmR}
    {oR c₁R c₂R c₃R PR APR AQR RR : List RmR} {csR : List κR}
    (hrimR : IsSubdividedRim ShR pairR bR
      ((leaf (spike (leaf nil) nil)).append (spike (spike (leaf nil) (spike (leaf nil) nil)) nil))
      [PR, APR, AQR, RR] csR
      [oR, PR, c₁R, (PR.map pairR).reverse, APR, AQR, c₂R, (AQR.map pairR).reverse, RR, c₃R,
        (RR.map pairR).reverse, (APR.map pairR).reverse])
    (hcircR : [oR, c₁R, c₂R, c₃R] = csR.map fun i => (ShR.side i).reverse)
    (hpR : ∀ b, pairR b ≠ b → TR.closure.toMap.flip (jR b) = jR (pairR b))
    (hpR' : ∀ b, pairR b = b →
      TR.closure.colours Y (TR.closure.toMap.face (TR.closure.toMap.flip (jR b))) ≠ none)
    (hw₀R : PR.map (fun b => (jR b).1) = pairs (List.ofFn (w 0)))
    (hw₁R : (APR ++ AQR).map (fun b => (jR b).1) = pairs (List.ofFn (w 1)))
    (hw₂R : (APR ++ RR).map (fun b => (jR b).1) = pairs (List.ofFn (w 2)))
    (hlongR : APR.tail ≠ []) (hQR : AQR.tail ≠ [])
    -- the circles
    (hcircles : [oR, c₁R, c₂R, c₃R].map (·.map fun b => (jR b).1) =
      [oL, c₁L, c₂L, c₃L].map (·.map fun b => (φ (jL b).1.1, φ (jL b).1.2)))
    (hcs : csR.map idxR = csL.map idxL)
    :
    let zL : κL → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (ShL.colour i)) i)
    let zR : κR → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (ShR.colour i)) i)
    ∃ (ΨL : LinearMap.range (TL.closure.projector k Y ⟨r.1, r.2.1⟩) →ₗ[k]
          (𝟙_ (DrinfeldCenter C) ⟶ listObj id (csL.map zL)))
      (ΨR : LinearMap.range (TR.closure.projector k Y ⟨r.1, r.2.1⟩) →ₗ[k]
          (𝟙_ (DrinfeldCenter C) ⟶ listObj id (csR.map zR)))
      (hrow : csL.map zL = csR.map zR),
      (∀ (x : LinearMap.range (TL.closure.projector k Y ⟨r.1, r.2.1⟩)) (T' : TreeShape)
          (s t : RmL → RmL) (d : RmL → κL) (a : List RmL),
        (∀ b ∈ a, pairL (ShL.next b) ≠ ShL.next b) →
        IsTreePathShape { ShL with sign := rimSign pairL [APL, AQL, RL, QL] } pairL
          (((csL.map fun i => (ShL.side i).reverse).map fun A => A.tail.reverse).flatten ++ a)
          bL T' s t d →
        ∀ (f : 𝟙_ C ⟶ (T'.block s (fun b => zL (d b)) bL).1)
          (e : (T'.leaves s bL).map (fun b => zL (d b)) = csL.map zL),
        IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ ShL pairL bL (rimSign pairL [APL, AQL, RL, QL])
          (((csL.map fun i => (ShL.side i).reverse).map fun A => A.tail.reverse).flatten ++ a) T'
          (fun g θ => hL.bandFunctional hcutL g θ r.1 D.1⁻¹ x.1)
          (T'.block s (fun b => zL (d b)) bL) f →
        (DrinfeldCenter.forget C).map (ΨL x) =
          f ≫ ((TreeShape.flatIso s (fun b => zL (d b)) T' bL).hom ≫
            eqToHom (congrArg (listObj id) e)).f) ∧
      (∀ (x : LinearMap.range (TR.closure.projector k Y ⟨r.1, r.2.1⟩)) (T' : TreeShape)
          (s t : RmR → RmR) (d : RmR → κR) (a : List RmR),
        (∀ b ∈ a, pairR (ShR.next b) ≠ ShR.next b) →
        IsTreePathShape { ShR with sign := rimSign pairR [PR, APR, AQR, RR] } pairR
          (((csR.map fun i => (ShR.side i).reverse).map fun A => A.tail.reverse).flatten ++ a)
          bR T' s t d →
        ∀ (f : 𝟙_ C ⟶ (T'.block s (fun b => zR (d b)) bR).1)
          (e : (T'.leaves s bR).map (fun b => zR (d b)) = csR.map zR),
        IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ ShR pairR bR (rimSign pairR [PR, APR, AQR, RR])
          (((csR.map fun i => (ShR.side i).reverse).map fun A => A.tail.reverse).flatten ++ a) T'
          (fun g θ => hR.bandFunctional hcutR g θ r.1 D.1⁻¹ x.1)
          (T'.block s (fun b => zR (d b)) bR) f →
        (DrinfeldCenter.forget C).map (ΨR x) =
          f ≫ ((TreeShape.flatIso s (fun b => zR (d b)) T' bR).hom ≫
            eqToHom (congrArg (listObj id) e)).f) ∧
      ∀ x : LinearMap.range (T₀.closure.projector k Y ⟨r.1, r.2.1⟩),
        D.1⁻¹ ^ AQL.tail.length • (ΨL (rangeValue k r D KL Y x) ≫
            eqToHom (congrArg (listObj id) hrow)) =
          D.1⁻¹ ^ AQR.tail.length • ΨR (rangeValue k r D KR Y x) := by
  intro zL zR
  have hdim := categoryDim_ne_zero k D.2 hD
  obtain ⟨ΨL, hΨL⟩ := hL.exists_rowValue (pair := pairL) ⟨r.1, r.2.1⟩ r.2.2.1 D.1⁻¹ (inv_ne_zero hD)
    hdim hcutL (by rw [setOf_colours_eq_none]; exact hfullL) hsL.component_eq hsL.eulerChar
    hsL.joined (fun e => (jL bL).2.1 e) hrimL hpL hpL' ⟨APL, by simp, hlongL⟩
  obtain ⟨ΨR, hΨR⟩ := hR.exists_rowValue (pair := pairR) ⟨r.1, r.2.1⟩ r.2.2.1 D.1⁻¹ (inv_ne_zero hD)
    hdim hcutR (by rw [setOf_colours_eq_none]; exact hfullR) hsR.component_eq hsR.eulerChar
    hsR.joined (fun e => (jR bR).2.1 e) hrimR hpR hpR' ⟨APR, by simp, hlongR⟩
  have hcolL : ∀ i, ShL.colour i = Y (idxL i) := fun i =>
    (Option.some_injective _ (hL.colour_eq i)).symm
  have hcolR : ∀ i, ShR.colour i = Y (idxR i) := fun i =>
    (Option.some_injective _ (hR.colour_eq i)).symm
  let g : ι → DrinfeldCenter C := fun i =>
    treeColour (leftDualColours (fun i => some (Y i)) i)
  have hrow : csL.map zL = csR.map zR := by
    have hgL : zL = g ∘ idxL := funext fun i => by
      show zL i = g (idxL i)
      simp only [zL, g, leftDualColours, hcolL]
      rfl
    have hgR : zR = g ∘ idxR := funext fun i => by
      show zR i = g (idxR i)
      simp only [zR, g, leftDualColours, hcolR]
      rfl
    rw [hgL, hgR, ← List.map_map, ← List.map_map, hcs]
  refine ⟨ΨL, ΨR, hrow, hΨL, hΨR, fun x => ?_⟩
  have hmap : ∀ {S' : BordismB (ClosedOrientedManifold.empty 1)
      (circle.sum ((circle.sum circle).sum circle).reverse)} {T : SurfaceTriangulation false S' p}
      {W' : TwoBordism S₀ S'} (K : CobordismTriangulation W' T₀ T),
      (rangeValue k r D K Y x).1 = K.relative.map k Y r D x.1 := fun K =>
    (LinearMap.congr_fun (projector_comp_map k K.relative Y r D hD) x.1).trans
      (congrArg (K.relative.map k Y r D) ((mem_range_projector_iff k _ _ hdim Y _).1 x.2))
  obtain ⟨σ₁, τ₁, d₁, l₁, rfl, hS₁, hlv₁, σ₂, τ₂, d₂, l₂, rfl, hS₂, hlv₂, f₁, f₂, e, hf₁, hf₂,
    key⟩ := exists_rows_of_seamed_trees hD hT₀ hM hF hP hW KL KR hφ hN hv hw hαv hβw hα hβ hmarkL
      hmarkR hbranchL hbranchR hapartL hapartR hv₁ hw₀ hw₀' hshared hw₁ hupv hupw hfullL hsL hveL
      hcovL hfullR hsR hveR hcovR hL hcutL hrimL hcircL hpL hpL' hv₀L hv₁L hv₂L hlongL hQL hR
      hcutR hrimR hcircR hpR hpR' hw₀R hw₁R hw₂R hlongR hQR hcircles hcs x.2
  have e₁ : (((leaf nil).append (spike (spike (leaf nil) (spike (leaf nil) nil))
      (spike (leaf nil) nil))).leaves σ₁ bL).map (fun b => zL (d₁ b)) = csL.map zL := by
    rw [← hlv₁, List.map_map]
    rfl
  have e₂ : (((leaf (spike (leaf nil) nil)).append
      (spike (spike (leaf nil) (spike (leaf nil) nil)) nil)).leaves σ₂ bR).map
        (fun b => zR (d₂ b)) = csR.map zR := by
    rw [← hlv₂, List.map_map]
    rfl
  have hL₁ := hΨL (rangeValue k r D KL Y x) _ σ₁ τ₁ d₁ _ (fun b hb => ?_) hS₁ f₁ e₁ ?_
  have hR₁ := hΨR (rangeValue k r D KR Y x) _ σ₂ τ₂ d₂ _ (fun b hb => ?_) hS₂ f₂ e₂ ?_
  · apply (DrinfeldCenter.forget C).map_injective
    show D.1⁻¹ ^ AQL.tail.length • (DrinfeldCenter.forget C).map
        (ΨL (rangeValue k r D KL Y x) ≫ eqToHom (congrArg (listObj id) hrow)) =
      D.1⁻¹ ^ AQR.tail.length • (DrinfeldCenter.forget C).map (ΨR (rangeValue k r D KR Y x))
    have key' := congrArg (fun t => t ≫ (eqToHom (congrArg (listObj id) e₂)).f) key
    erw [Linear.smul_comp, Linear.smul_comp, Category.assoc, Category.assoc] at key'
    refine Eq.trans (congrArg (D.1⁻¹ ^ AQL.tail.length • ·)
      (((DrinfeldCenter.forget C).map_comp _ _).trans ((congrArg (fun t => t ≫
        (DrinfeldCenter.forget C).map (eqToHom (congrArg (listObj id) hrow))) hL₁).trans ?_)))
      (key'.trans (congrArg (D.1⁻¹ ^ AQR.tail.length • ·) (Eq.trans ?_ hR₁.symm)))
    · refine (Category.assoc _ _ _).trans (congrArg (f₁ ≫ ·) ?_)
      refine (Category.assoc _ _ _).trans (congrArg
        (CategoryStruct.comp (TreeShape.flatIso σ₁ _ _ bL).hom.f) ?_)
      exact (Center.comp_f _ _).symm.trans ((congrArg Center.Hom.f
        ((eqToHom_trans _ _).trans (eqToHom_trans _ _).symm)).trans (Center.comp_f _ _))
    · exact (Category.assoc _ _ _).trans rfl
  · obtain ⟨L, hLm, hbL⟩ := List.mem_flatten.1 hb
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hLm
    exact (hrimR.pair_ne_of_mem_tail (mem_of_mem_front hA) (List.mem_reverse.1 hbL)).1
  · rw [hmap KR]
    exact hf₂
  · obtain ⟨L, hLm, hbL⟩ := List.mem_flatten.1 hb
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hLm
    exact (hrimL.pair_ne_of_mem_tail (((List.Perm.swap _ _ _).mem_iff).1 hA)
      (List.mem_reverse.1 hbL)).1
  · rw [hmap KL]
    exact hf₁

end ShortProofs.TuraevViroExtended

end
