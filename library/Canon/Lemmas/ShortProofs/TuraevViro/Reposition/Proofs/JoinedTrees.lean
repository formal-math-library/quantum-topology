/-
The rows of two trees slid to one star.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.StarJoin
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SlidStarValues
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.StarBand

/-!
# Two slid trees with one star

Two trees are slid to stars whose rims read the same labels, and the value of a band passes from
the one star to the other.  Then the values of the bands of the two trees agree in the row of the
discs, up to the weights of the slid branches and chords.

## Main results

* `length_pairs`: the steps of a list.
* `swap_labels_of_pairing`: paired sides by the labels.
* `exists_rows_of_slid_trees`: **the rows of the two trees.**
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Set Function Manifold TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open ShortProofs.TuraevViro TuraevViro.Surfaces
open TuraevViro.Excision (leftDualColours)
open scoped Manifold

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open TreeShape DiscMoves

/-- The steps of a list. -/
theorem length_pairs {U : Type*} : ∀ l : List U, (pairs l).length = l.length - 1
  | [] => rfl
  | [_] => by rw [pairs_singleton]; rfl
  | a :: b :: l => by simp [pairs_cons_cons, length_pairs (b :: l)]

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  {Y : ι → Center C}
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {V : Type*} [LinearOrder V] {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool}
  {p : ι → N.carrier} {S₀ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {T₀ : SurfaceTriangulation reversed S₀ p}

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  [Fintype ι] [LinearOrder V] in
/-- **Paired sides by the labels.**  A pairing of the sides of a band pairs reversed labels and
leaves alone what has no reversed label. -/
theorem swap_labels_of_pairing {Rm κ : Type} [Finite Rm] {Sh : BandShape C Rm κ} {idx : κ → ι}
    {ΓV : Set (V × V)} {jV : Rm → V × V} {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
    {T : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    (hρ : Function.Injective ρ) {pair : Rm → Rm}
    {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) j
      fun i => Sum.inr (idx i))
    (hj : ∀ b, (ρ (j b).1.1, ρ (j b).1.2) = jV b)
    (hp : ∀ b, pair b ≠ b → T.closure.toMap.flip (j b) = j (pair b))
    (hp' : ∀ b, pair b = b →
      T.closure.colours Y (T.closure.toMap.face (T.closure.toMap.flip (j b))) ≠ none) :
    Function.Injective jV ∧ (∀ b, pair b ≠ b → jV (pair b) = (jV b).swap) ∧
      ∀ b, pair b = b → (jV b).swap ∉ Set.range jV := by
  have hinj : ∀ {d d' : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart},
      (ρ d.1.1, ρ d.1.2) = (ρ d'.1.1, ρ d'.1.2) → d = d' := fun e => Subtype.ext (Prod.ext
    (hρ (congrArg Prod.fst e)) (hρ (congrArg Prod.snd e)))
  refine ⟨fun b c e => h.cutRim.injective (hinj (by rw [hj, hj, e])), fun b hb => ?_,
    fun b hb ⟨c, hc⟩ => hp' b hb ?_⟩
  · rw [← hj, ← hj, ← hp b hb]
    rfl
  · rw [show T.closure.toMap.flip (j b) = j c from hinj
      (((congrArg Prod.swap (hj b)).trans hc.symm).trans (hj c).symm)]
    exact h.face_side c

variable
  {RmL κL : Type} [Finite RmL] [Fintype κL] [Nonempty κL]
  {ShL : BandShape C RmL κL}
  {idxL : κL → ι} {jVL : RmL → V × V} {pairL : RmL → RmL} {bL : RmL}
  {qL aL rL cL : TreeShape} {WqL WaL WrL WcL aqL aaL arL acL : List (List RmL)}
  {APL AQL : List RmL} {csL : List κL} {zcL : List V}
  {SL : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {WL : TwoBordism S₀ SL}
  {FL : (∀ lam q, 𝟙_ C ⟶ ShL.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ ShL.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
  {TL : SurfaceTriangulation reversed SL p} {ρL : Fin TL.triangulation.numVertices → V}
  {ΓL : Set TL.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
  {RmR κR : Type} [Finite RmR] [Fintype κR] [Nonempty κR]
  {ShR : BandShape C RmR κR}
  {idxR : κR → ι} {jVR : RmR → V × V} {pairR : RmR → RmR} {bR : RmR}
  {qR aR rR cR : TreeShape} {WqR WaR WrR WcR aqR aaR arR acR : List (List RmR)}
  {APR AQR : List RmR} {csR : List κR} {zcR : List V}
  {SR : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {WR : TwoBordism S₀ SR}
  {FR : (∀ lam q, 𝟙_ C ⟶ ShR.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ ShR.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
  {TR : SurfaceTriangulation reversed SR p} {ρR : Fin TR.triangulation.numVertices → V}
  {ΓR : Set TR.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}

omit [Nonempty κL] [Nonempty κR] in
open Classical in
/-- **The rows of the two trees.** -/
theorem exists_rows_of_slid_trees [Nonempty ι] (hD : D.1 ≠ 0) (hρL : StrictMono ρL)
    (hρR : StrictMono ρR) (hfL : IsFullSpine TL.closure.toMap (range Sum.inl) ΓL)
    (hsL : IsSphereSpine TL.closure.toMap (range Sum.inl) ΓL)
    (hKL : Nonempty (CobordismTriangulation WL T₀ TL))
    (hfR : IsFullSpine TR.closure.toMap (range Sum.inl) ΓR)
    (hsR : IsSphereSpine TR.closure.toMap (range Sum.inl) ΓR)
    (hKR : Nonempty (CobordismTriangulation WR T₀ TR))
    (hstarL : HasStarRows Y r D idxL jVL WL T₀ pairL bL qL aL rL cL WqL WaL WrL WcL aqL aaL arL acL
      APL AQL csL FL zcL TL ρL ΓL)
    (hstarR : HasStarRows Y r D idxR jVR WR T₀ pairR bR qR aR rR cR WqR WaR WrR WcR aqR aaR arR acR
      APR AQR csR FR zcR TR ρR ΓR)
    (hword : WqR.flatten.map jVR ++ (pairs zcR ++ (WaR.flatten.map jVR ++
      (((pairs zcR).map Prod.swap).reverse ++ (APR.map jVR ++ (WrR.flatten.map jVR ++
        ((APR.map pairR).reverse.map jVR ++ WcR.flatten.map jVR)))))) =
      WqL.flatten.map jVL ++ (pairs zcL ++ (WaL.flatten.map jVL ++
      (((pairs zcL).map Prod.swap).reverse ++ (APL.map jVL ++ (WrL.flatten.map jVL ++
        ((APL.map pairL).reverse.map jVL ++ WcL.flatten.map jVL)))))))
    (harcs : aqR.flatten.map jVR ++ (pairs zcR ++ (aaR.flatten.map jVR ++
      (APR.map jVR ++ (arR ++ acR).flatten.map jVR))) =
      aqL.flatten.map jVL ++ (pairs zcL ++ (aaL.flatten.map jVL ++
      (APL.map jVL ++ (arL ++ acL).flatten.map jVL))))
    (hcs : csR.map idxR = csL.map idxL)
    (hbase : ∀ i, (ρR (TR.closure.base.1 (Sum.inr i)).1.1,
        ρR (TR.closure.base.1 (Sum.inr i)).1.2) =
      (ρL (TL.closure.base.1 (Sum.inr i)).1.1, ρL (TL.closure.base.1 (Sum.inr i)).1.2))
    (hstep : ∀ {Rm : Type} [Finite Rm] [Nonempty Rm] (Sh : BandShape C Rm ι) (ΓV : Set (V × V))
      (jV : Rm → V × V) (F : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
        (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k))
      (j : Rm → TR.triangulation.complex.toPreAbstractSimplicialComplex.Dart),
      labelledEdges TL.triangulation.complex.toPreAbstractSimplicialComplex ρL ΓV = ΓL →
      labelledEdges TR.triangulation.complex.toPreAbstractSimplicialComplex ρR ΓV = ΓR →
      (∀ e ∈ ΓV, ∃ y ∈ ΓL, (ρL y.1.1, ρL y.1.2) = e) →
      IsBandIn Sh TR.closure.toMap TR.closure.orientation TR.closure.base (TR.closure.colours Y)
        (labelledEdges TR.triangulation.complex.toPreAbstractSimplicialComplex ρR ΓV) j
        (fun i => Sum.inr (id i)) →
      (∀ b, (ρR (j b).1.1, ρR (j b).1.2) = jV b) →
      HasBandValue WL T₀ Y r D Sh id ΓV jV F TL ρL → HasBandValue WR T₀ Y r D Sh id ΓV jV F TR ρR)
    {x : T₀.closure.space k Y}
    (hx : x ∈ LinearMap.range (T₀.closure.projector k Y ⟨r.1, r.2.1⟩)) :
      ∃ (σ₁ τ₁ : RmL → RmL) (d₁ : RmL → κL) (l₁ : List RmL),
        l₁ = ((csL.map fun i => (ShL.side i).reverse).map fun A => A.tail.reverse).flatten ++
          ((AQL :: (aqL ++ APL :: ((aaL ++ arL) ++ acL))).map
            fun A => A.tail.reverse).flatten ∧
        IsTreePathShape
          { ShL with sign := rimSign pairL (aqL ++ APL :: AQL :: ((aaL ++ arL) ++ acL)) }
          pairL l₁ bL (qL.append (spike (spike aL rL) cL)) σ₁ τ₁ d₁ ∧
        ((qL.append (spike (spike aL rL) cL)).leaves σ₁ bL).map d₁ = csL ∧
      ∃ (σ₂ τ₂ : RmR → RmR) (d₂ : RmR → κR) (l₂ : List RmR),
        l₂ = ((csR.map fun i => (ShR.side i).reverse).map fun A => A.tail.reverse).flatten ++
          ((AQR :: (aqR ++ APR :: ((aaR ++ arR) ++ acR))).map
            fun A => A.tail.reverse).flatten ∧
        IsTreePathShape
          { ShR with sign := rimSign pairR (aqR ++ APR :: AQR :: ((aaR ++ arR) ++ acR)) }
          pairR l₂ bR (qR.append (spike (spike aR rR) cR)) σ₂ τ₂ d₂ ∧
        ((qR.append (spike (spike aR rR) cR)).leaves σ₂ bR).map d₂ = csR ∧
        let z₁ := fun b => treeColour (leftDualColours (fun i => some (ShL.colour i)) (d₁ b))
        let z₂ := fun b => treeColour (leftDualColours (fun i => some (ShR.colour i)) (d₂ b))
        ∃ (f₁ : 𝟙_ C ⟶ ((qL.append (spike (spike aL rL) cL)).block σ₁ z₁ bL).1)
          (f₂ : 𝟙_ C ⟶ ((qR.append (spike (spike aR rR) cR)).block σ₂ z₂ bR).1)
          (e : ((qL.append (spike (spike aL rL) cL)).leaves σ₁ bL).map z₁ =
            ((qR.append (spike (spike aR rR) cR)).leaves σ₂ bR).map z₂),
          IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ ShL pairL bL
              (rimSign pairL (aqL ++ APL :: AQL :: ((aaL ++ arL) ++ acL))) l₁
              (qL.append (spike (spike aL rL) cL)) (fun g θ => FL g θ x) _ f₁ ∧
            IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ ShR pairR bR
              (rimSign pairR (aqR ++ APR :: AQR :: ((aaR ++ arR) ++ acR))) l₂
              (qR.append (spike (spike aR rR) cR)) (fun g θ => FR g θ x) _ f₂ ∧
            D.1⁻¹ ^ ((zcR.length - 2) + AQL.tail.length) • (f₁ ≫ ((flatIso σ₁ z₁
                (qL.append (spike (spike aL rL) cL)) bL).hom ≫
                  eqToHom (congrArg (listObj id) e)).f) =
              D.1⁻¹ ^ ((zcL.length - 2) + AQR.tail.length) •
                (f₂ ≫ (flatIso σ₂ z₂ (qR.append (spike (spike aR rR) cR)) bR).hom.f) := by
  obtain ⟨Rm, hfin, Sh, ΓV, jV, F, hΓ, hΓV, hv⟩ :=
    exists_hasBandValue_of_spine Y r D hD hρL.injective hKL hsL
  obtain ⟨j, h, -, hj, -, -⟩ := id hv
  obtain ⟨pair, b₀, aq, R₁, R₂, segs, AP, CH, cs, hrim, hp, hp', hw₁, ha₁, hc₁, hz₁, -, -, hrows⟩ :=
    hstarL hΓ h hj hv
  obtain ⟨Rm₂, hfin₂, S₂, ΓV₂, jV₂, F₂, hΓ₂, -, hv₂⟩ :=
    exists_hasBandValue_of_spine Y r D hD hρR.injective hKR hsR
  obtain ⟨j₂, h₂, -, hj₂, -, -⟩ := id hv₂
  obtain ⟨pair₂, b₂, aq₂, R₃, R₄, segs₂, AP₂, CH₂, cs₂, hrim₂, hp₂, hp₂', hw₂, -, hc₂, -, -, -,
      -⟩ :=
    hstarR hΓ₂ h₂ hj₂ hv₂
  have hΓVL : ∀ e ∈ ΓV, ∃ y ∈ labelledEdges TL.triangulation.complex.toPreAbstractSimplicialComplex
      ρL ΓV, (ρL y.1.1, ρL y.1.2) = e := hΓ.symm ▸ hΓV
  obtain ⟨hΓeq, j', h', hj', hq, hq'⟩ := exists_common_band hρL hρR (hΓ.symm ▸ hfL) hΓVL h hj hrim
    hp hp' (hΓ₂.symm ▸ hfR) h₂ hj₂ hrim₂ hp₂ hp₂' (by rw [hw₁, hw₂, hword])
    (hc₂.trans (hcs.trans hc₁.symm)) hbase
  have : Nonempty Rm := ⟨b₀⟩
  have hΓR := hΓeq.trans hΓ₂
  have hv' := hstep Sh ΓV jV F j' hΓ hΓR hΓV h' hj' hv
  obtain ⟨pair', b', aq', R₁', R₂', segs', AP', CH', cs', hrim', hp₃, hp₃', hw', ha', hc', hz', hl',
    -, hrows'⟩ := hstarR hΓR h' hj' hv'
  obtain ⟨σ₁, τ₁, d₁, l₁, σ, τ, d, l, el₁, el, hS₁, hS, hlv₁, -, f₁, f, e₁, hf₁, hf, he₁⟩ :=
    hrows x hx
  obtain ⟨σ₂, τ₂, d₂, l₂, σ', τ', d', l', el₂, el', hS₂, hS', hlv₂, -, f₂, f', e₂, hf₂, hf', he₂⟩ :=
    hrows' x hx
  obtain ⟨hinj, hmoved, hfixed⟩ := swap_labels_of_pairing hρL.injective h hj hp hp'
  obtain ⟨-, hmoved', hfixed'⟩ := swap_labels_of_pairing hρR.injective h' hj' hp₃ hp₃'
  obtain ⟨eq, key⟩ := rows_of_slides (categoryDim_ne_zero k D.2 hD) (r := ⟨r.1, r.2.1⟩) r.2.2.1
    (inv_ne_zero hD) hinj (idx := id) Function.injective_id hrim hrim' hmoved hfixed hmoved' hfixed'
    (by rw [hw₁, hw', hword]) (by rw [ha₁, ha', harcs]) (hc'.trans (hcs.trans hc₁.symm)) hl'
    el el' hS hS'
    (g := f₁ ≫ (flatIso σ₁ _ (qL.append (spike (spike aL rL) cL)) bL).hom.f)
    (g' := f₂ ≫ (flatIso σ₂ _ (qR.append (spike (spike aR rR) cR)) bR).hom.f)
    f f' e₁ e₂ hf hf' (he₁.trans (by rw [Category.assoc]; rfl))
    (he₂.trans (by rw [Category.assoc]; rfl))
  refine ⟨σ₁, τ₁, d₁, l₁, el₁, hS₁, hlv₁, σ₂, τ₂, d₂, l₂, el₂, hS₂, hlv₂, f₁, f₂, eq, hf₁, hf₂, ?_⟩
  have hlen : ∀ {R : Type} {A : List R} {lab : R → V × V} {zc : List V},
      A.map lab = pairs zc → A.tail.length = zc.length - 2 := fun {R A lab zc} e => by
    have := congrArg List.length e
    rw [List.length_map, length_pairs] at this
    rw [List.length_tail]
    omega
  rw [hlen hz₁, hlen hz', Category.assoc] at key
  exact key

end ShortProofs.TuraevViroExtended

end
