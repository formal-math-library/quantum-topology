/-
The class step between slid trees with bands of one shape at their stars.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineMatch
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.CircleEdges
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SlidStar
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.StarClass

/-!
# The class step between slid trees

Triangulations of the seamed trees after slides keep the points of edges on the circles of the
first triangulations, which cut the circles alike.  If they have bands of one shape along their
stars with one labelling of the rims, the value of the band passes from the left star to the right
one.

## Main results

* `hasBandValue_of_slid_stars`: the statement.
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

/-- Vertices on the circles with a common point there span a simplex. -/
private theorem mem_faces_of_onCircles {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type}
    {p : ι → N.carrier} {S : BordismB (ClosedOrientedManifold.empty 1) N}
    {T : SurfaceTriangulation reversed S p} {a : Finset (Fin T.triangulation.numVertices)}
    (h : T.OnCircles a) (hne : a.Nonempty) : a ∈ T.triangulation.faces := by
  obtain ⟨x, y, ⟨hx, -⟩, hpos⟩ := h
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  exact T.triangulation.down_closed s hs a
    (fun v hv => by_contra fun e => (hpos v hv).ne' (hxs.2 v e)) hne

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {Rm : Type} [Finite Rm] [Nonempty Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι'']
  {idx : ι'' → ι} {V : Type*} {ΓV : Set (V × V)} {jV : Rm → V × V}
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
    (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}

open Classical in
/-- **The class step between slid trees.**  `TL`, `TR` are the triangulations before the slides,
`φ` matches them on the circles with the labels kept, and every edge of the right star is on a
path of the star or has the labels of an edge on the circles. -/
theorem hasBandValue_of_slid_stars [Nonempty ι] [LinearOrder V] [Infinite V]
    [PreconnectedSpace (seamedRight m).carrier] (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree)
    (hM : IsTreeModels m ιm ιC ιL ιR) {F : ℂ → ℂ} (hF : ∀ z, F (conj z) = conj (F z))
    (hP : ∀ z, ιR (P z) = F (ιL z))
    (hW : TwoBordism.Class.mk W = TwoBordism.Class.vcomp (TwoBordism.Class.mk W₁)
      (TwoBordism.Class.ofDiffeo (Pieces.bendInDiffeo (regroupSeamed P))))
    {TL T : SurfaceTriangulation reversed (seamedLeft m).bendIn p}
    {TR T₂ : SurfaceTriangulation reversed (seamedRight m).bendIn p}
    {ρL : Fin TL.triangulation.numVertices → V} {ρR : Fin TR.triangulation.numVertices → V}
    {φ : Fin TL.triangulation.numVertices → Fin TR.triangulation.numVertices}
    (hφ : SurfaceTriangulation.IsCircleMap TL TR φ)
    (hρφ : ∀ i, TL.OnCircles {i} → ρR (φ i) = ρL i)
    {ρ : Fin T.triangulation.numVertices → V} {ρ₂ : Fin T₂.triangulation.numVertices → V}
    (hρ : StrictMono ρ) (hρ₂ : StrictMono ρ₂)
    (hTL : SamePoints TL.triangulation T.triangulation ρL ρ
      {e | ∃ i j, i ≠ j ∧ TL.OnCircles {i, j} ∧ e = {ρL i, ρL j}})
    (hTR : SamePoints TR.triangulation T₂.triangulation ρR ρ₂
      {e | ∃ i j, i ≠ j ∧ TL.OnCircles {i, j} ∧ e = {ρL i, ρL j}})
    (hfull : IsFullSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hfull₂ : IsFullSpine T₂.closure.toMap (range Sum.inl)
      (labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV))
    (hs₂ : IsSphereSpine T₂.closure.toMap (range Sum.inl)
      (labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV))
    {j₂ : Rm → T₂.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h₂ : IsBandIn Sh T₂.closure.toMap T₂.closure.orientation T₂.closure.base
      (T₂.closure.colours Y)
      (labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV) j₂
      fun i => Sum.inr (idx i))
    (hj₂ : ∀ b, (ρ₂ (j₂ b).1.1, ρ₂ (j₂ b).1.2) = jV b)
    (hΓV : ∀ e ∈ ΓV, e.1 ∈ ρ₂ '' {x | OnSpine T₂.closure.toMap
        (labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV) x} ∧
      e.2 ∈ ρ₂ '' {x | OnSpine T₂.closure.toMap
        (labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV) x})
    {n : ℕ} {o : (seamedLeft m).carrier} {x : Fin n → (seamedLeft m).carrier} {a : Fin n → ℝ}
    (ho : (ιR ∘ seamedRightMap m) (regroupSeamed P o) = 1)
    (ha : ∀ i, (ιR ∘ seamedRightMap m) (regroupSeamed P (x i)) = a i)
    (hax : ∀ i, x i ∈ rimPoints (ιL ∘ seamedLeftMap m) leftCentres fun _ => 1 / 144)
    (hxo : ∀ i, x i ≠ o) (hxi : Injective x) {len : Fin n → ℕ}
    {v : ∀ i, Fin (len i + 1) → Fin T.triangulation.numVertices}
    {v₂ : ∀ i, Fin (len i + 1) → Fin T₂.triangulation.numVertices}
    {α : Fin n → ℝ → (seamedLeft m).carrier} {β : Fin n → ℝ → (seamedRight m).carrier}
    (hαv : ∀ i, IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph
      (v i) (α i))
    (hβv : ∀ i, IsPathCurve (L := T₂.triangulation.complex) T₂.triangulation.toHomeomorph
      (v₂ i) (β i))
    (hlab : ∀ i l, ρ (v i l) = ρ₂ (v₂ i l))
    {A : I → (seamedLeft m).carrier → (seamedLeft m).carrier}
    {B : I → (seamedRight m).carrier → (seamedRight m).carrier}
    (hA : IsIsotopyFixing (rimPoints (ιL ∘ seamedLeftMap m) leftCentres fun _ => 1 / 144) A)
    (hB : IsIsotopyFixing (rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144) B)
    (hα : ∀ i, IsLowerArc (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144) o (x i)
      (A 1 ∘ α i))
    (hβ : ∀ i, IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
      (regroupSeamed P o) (regroupSeamed P (x i)) (B 1 ∘ β i))
    (hα' : ∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t)
    (hβ' : ∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, β i s ≠ β j t)
    (hcov : ∀ d : T₂.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV →
      (∃ l, ∃ e : Fin (len l),
          ρ₂ d.1.1 = ρ (v l e.castSucc) ∧ ρ₂ d.1.2 = ρ (v l e.succ) ∨
          ρ₂ d.1.1 = ρ (v l e.succ) ∧ ρ₂ d.1.2 = ρ (v l e.castSucc)) ∨
        ∃ i j, TL.OnCircles {i, j} ∧ ({ρ₂ d.1.1, ρ₂ d.1.2} : Finset V) = {ρL i, ρL j})
    (h : HasBandValue W₁ T₀ Y r D Sh idx ΓV jV F₀ T ρ) :
    HasBandValue W T₀ Y r D Sh idx ΓV jV F₀ T₂ ρ₂ := by
  obtain ⟨j, hband, -, hj, -, -⟩ := id h
  have hnone : ∀ (f : T.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ⊕ ι),
      f ∈ range Sum.inl → T.closure.colours Y f = none := by rintro _ ⟨t, rfl⟩; rfl
  have hnone₂ : ∀ (f : T₂.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ⊕ ι),
      f ∈ range Sum.inl → T₂.closure.colours Y f = none := by rintro _ ⟨t, rfl⟩; rfl
  have hflip : ∀ b b', T.closure.toMap.flip (j b) = j b' ↔
      T₂.closure.toMap.flip (j₂ b) = j₂ b' := fun b b' => by
    have e : (ρ (j b).1.1, ρ (j b).1.2) = (ρ₂ (j₂ b).1.1, ρ₂ (j₂ b).1.2) :=
      (hj b).trans (hj₂ b).symm
    have e' : (ρ (j b').1.1, ρ (j b').1.2) = (ρ₂ (j₂ b').1.1, ρ₂ (j₂ b').1.2) :=
      (hj b').trans (hj₂ b').symm
    simp only [Prod.mk.injEq] at e e'
    constructor
    · intro he
      have h1 : (j b).1.2 = (j b').1.1 := congrArg (fun d => d.1.1) he
      have h2 : (j b).1.1 = (j b').1.2 := congrArg (fun d => d.1.2) he
      refine Subtype.ext (Prod.ext (hρ₂.injective ?_) (hρ₂.injective ?_))
      · exact e.2.symm.trans ((congrArg ρ h1).trans e'.1)
      · exact e.1.symm.trans ((congrArg ρ h2).trans e'.2)
    · intro he
      have h1 : (j₂ b).1.2 = (j₂ b').1.1 := congrArg (fun d => d.1.1) he
      have h2 : (j₂ b).1.1 = (j₂ b').1.2 := congrArg (fun d => d.1.2) he
      refine Subtype.ext (Prod.ext (hρ.injective ?_) (hρ.injective ?_))
      · exact e.2.trans ((congrArg ρ₂ h1).trans e'.1.symm)
      · exact e.1.trans ((congrArg ρ₂ h2).trans e'.2.symm)
  let pair : Rm → Rm := fun b => if hb : ∃ b', T.closure.toMap.flip (j b) = j b' then hb.choose
    else b
  have hpair : ∀ b, pair b ≠ b → T.closure.toMap.flip (j b) = j (pair b) := fun b hb => by
    by_cases h' : ∃ b', T.closure.toMap.flip (j b) = j b'
    · simp only [pair, dif_pos h']
      exact h'.choose_spec
    · exact absurd (by simp only [pair, dif_neg h']) hb
  have hself : ∀ b, pair b = b → ∀ b', T.closure.toMap.flip (j b) ≠ j b' := fun b hb b' e => by
    have h' : ∃ b', T.closure.toMap.flip (j b) = j b' := ⟨b', e⟩
    simp only [pair, dif_pos h'] at hb
    exact T.closure.toMap.flip_ne (j b) (h'.choose_spec.trans (congrArg j hb))
  obtain ⟨g, hg, hgj⟩ := hband.exists_spineMap h₂
    (fun d hd => (hfull.face_or d hd).imp (hnone _) (hnone _))
    (fun d hd => (hfull₂.face_or d hd).imp (hnone₂ _) (hnone₂ _)) hpair
    (fun b hb hn => by
      obtain ⟨b', hb'⟩ := hband.cutRim.mem_range.2
        ⟨hn, by rw [CombinatorialMapB.edge_flip_eq]; exact hband.cutRim.edge_rim b⟩
      exact hself b hb b' hb'.symm)
    (fun b hb => (hflip _ _).1 (hpair b hb))
    (fun b hb hn => by
      obtain ⟨b', hb'⟩ := h₂.cutRim.mem_range.2
        ⟨hn, by rw [CombinatorialMapB.edge_flip_eq]; exact h₂.cutRim.edge_rim b⟩
      exact hself b hb b' ((hflip _ _).2 hb'.symm))
  simp only [setOf_colours_eq_none] at hg
  have hlabel : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈
      labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV →
      ρ₂ (g d).1.1 = ρ d.1.1 := fun d hd => by
    rcases hfull.face_or d hd with e | e
    · obtain ⟨b, rfl⟩ := hband.cutRim.mem_range.2 ⟨hnone _ e, hd⟩
      rw [(hgj b).1]
      exact (congrArg Prod.fst ((hj b).trans (hj₂ b).symm)).symm
    · obtain ⟨b, hb⟩ := hband.cutRim.mem_range.2 ⟨hnone _ e,
        by rw [CombinatorialMapB.edge_flip_eq]; exact hd⟩
      obtain rfl : d = T.closure.toMap.flip (j b) := by rw [hb, CombinatorialMapB.flip_flip]
      rw [(hgj b).2]
      exact (congrArg Prod.snd ((hj b).trans (hj₂ b).symm)).symm
  refine hasBandValue_of_seamed_stars Y r D hD hT₀ hM hF hP hW hρ hρ₂ hfull hs hfull₂ hs₂ hg
    hlabel ho ha hax hxo hxi hαv hβv hlab hA hB hα hβ hα' hβ' (fun i j i' j' hi hj he => ?_) hΓV h
  obtain ⟨d, hd, he⟩ := he
  rcases hcov d hd with ⟨l, e, hl⟩ | ⟨u, w, huw, e⟩
  · refine Or.inl ⟨l, e, ?_⟩
    have hset : ({ρ i, ρ j} : Set V) = {ρ₂ d.1.1, ρ₂ d.1.2} := by
      simpa using congrArg (fun s : Finset V => (s : Set V)) he
    rcases Set.pair_eq_pair_iff.1 hset with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
      rcases hl with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
    exacts [Or.inl ⟨a₁.trans b₁, a₂.trans b₂⟩, Or.inr ⟨a₁.trans b₁, a₂.trans b₂⟩,
      Or.inr ⟨a₁.trans b₂, a₂.trans b₁⟩, Or.inl ⟨a₁.trans b₂, a₂.trans b₁⟩]
  · refine Or.inr fun z hz hz' => ?_
    have hsub : ∀ {u w}, TL.OnCircles {u, w} → TL.OnCircles {u} := fun {u w} ⟨x, y, hxy, hpos⟩ =>
      ⟨x, y, hxy, fun v hv => hpos v (by simp [Finset.mem_singleton.1 hv])⟩
    have hne : u ≠ w := fun h => by
      subst h
      have := congrArg Finset.card e
      rw [Finset.card_pair (hρ₂.injective.ne d.2.1)] at this
      simp at this
    refine kept_of_samePoints (e := regroupSeamed P) hTL hTR (fun a b hab => ?_) hi hj
      ⟨u, w, hne, huw, he.trans e⟩ z hz hz'
    obtain ⟨c, c', -, hc, hcc⟩ := hab
    have hset : ({a, b} : Set V) = {ρL c, ρL c'} := by
      simpa using congrArg (fun s : Finset V => (s : Set V)) hcc
    obtain ⟨i, j, hij, rfl, rfl⟩ : ∃ i j, TL.OnCircles {i, j} ∧ ρL i = a ∧ ρL j = b := by
      rcases Set.pair_eq_pair_iff.1 hset with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [⟨c, c', hc, h1.symm, h2.symm⟩,
        ⟨c', c, Finset.pair_comm c c' ▸ hc, h1.symm, h2.symm⟩]
    have himg : TR.OnCircles {φ i, φ j} := by
      simpa [Finset.image_insert] using hφ.onCircles_image hij
    refine ⟨i, j, φ i, φ j, rfl, rfl, hρφ i (hsub hij),
      hρφ j (hsub (Finset.pair_comm i j ▸ hij)),
      mem_faces_of_onCircles hij (Finset.insert_nonempty _ _),
      mem_faces_of_onCircles himg (Finset.insert_nonempty _ _), fun z hz hz' => ?_⟩
    obtain ⟨y, e₁, e₂⟩ := circleEdge_map (Pieces.bendInDiffeo (regroupSeamed P)) hφ hij z hz hz'
    refine ⟨e₁, ?_⟩
    refine e₂.symm ▸ ?_
    have h0 : halfLineMk 0 = (⟨0, le_rfl⟩ : EuclideanHalfSpace 1) :=
      Subtype.ext (by ext l; simp [halfLineMk])
    rw [← h0]
    refine (mem_rimPoints_seamedRight_iff hM _).2 ?_
    rcases y with y | y
    exacts [Or.inr ⟨y, rfl⟩, Or.inl ⟨y, rfl⟩]

end ShortProofs.TuraevViroExtended
