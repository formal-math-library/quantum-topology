/-
The value of a band along a star on the seamed left tree, read on the seamed right tree.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.ClassTransport
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BentDiffeo
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamedStars

/-!
# The class step between two stars

The spines of triangulations of the two bent seamed trees are their ends and stars of paths with
the same labels, which isotopies fixed on the ends lower.  Then the value of a band along the left
star, after the mapping cylinder of the regrouping, is the value along the right star.

## Main results

* `hasBandValue_of_seamed_stars`: the statement.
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

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι''] {idx : ι'' → ι}
  {V : Type*} {ΓV : Set (V × V)} {jV : Rm → V × V}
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

/-- **The class step between the stars of the seamed trees.**  Every edge of the spine of the
right star is on a path of the star or is kept, with its points, on the ends. -/
theorem hasBandValue_of_seamed_stars [Nonempty ι] [LinearOrder V] [Infinite V]
    [PreconnectedSpace (seamedRight m).carrier] (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree)
    (hM : IsTreeModels m ιm ιC ιL ιR) {F : ℂ → ℂ} (hF : ∀ z, F (conj z) = conj (F z))
    (hP : ∀ z, ιR (P z) = F (ιL z))
    (hW : TwoBordism.Class.mk W = TwoBordism.Class.vcomp (TwoBordism.Class.mk W₁)
      (TwoBordism.Class.ofDiffeo (Pieces.bendInDiffeo (regroupSeamed P))))
    {T : SurfaceTriangulation reversed (seamedLeft m).bendIn p}
    {T₂ : SurfaceTriangulation reversed (seamedRight m).bendIn p}
    {ρ : Fin T.triangulation.numVertices → V} {ρ₂ : Fin T₂.triangulation.numVertices → V}
    (hρ : StrictMono ρ) (hρ₂ : StrictMono ρ₂)
    {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {Γ₂ : Set T₂.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hfull : IsFullSpine T.closure.toMap (range Sum.inl) Γ)
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl) Γ)
    (hfull₂ : IsFullSpine T₂.closure.toMap (range Sum.inl) Γ₂)
    (hs₂ : IsSphereSpine T₂.closure.toMap (range Sum.inl) Γ₂)
    {g : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart →
      T₂.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hg : IsSpineMap T.closure.toMap (range Sum.inl) Γ T₂.closure.toMap (range Sum.inl) Γ₂ g)
    (hlabel : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ Γ →
      ρ₂ (g d).1.1 = ρ d.1.1)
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
    (hE : ∀ i j i' j', ρ i = ρ₂ i' → ρ j = ρ₂ j' → ({ρ i, ρ j} : Finset V) ∈
        {e | ∃ d : T₂.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
          d.edge ∈ Γ₂ ∧ e = {ρ₂ d.1.1, ρ₂ d.1.2}} →
      (∃ l, ∃ e : Fin (len l), ρ i = ρ (v l e.castSucc) ∧ ρ j = ρ (v l e.succ) ∨
        ρ i = ρ (v l e.succ) ∧ ρ j = ρ (v l e.castSucc)) ∨
      ∀ (z : stdSimplex ℝ (Fin 2))
        (hz : (stdSimplex.map ![i, j] z : _ → ℝ) ∈ T.triangulation.complex.stdRealization)
        (hz' : (stdSimplex.map ![i', j'] z : _ → ℝ) ∈ T₂.triangulation.complex.stdRealization),
        regroupSeamed P (T.triangulation.toHomeomorph ⟨_, hz⟩) =
            T₂.triangulation.toHomeomorph ⟨_, hz'⟩ ∧
          T₂.triangulation.toHomeomorph ⟨_, hz'⟩ ∈
            rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144)
    (hΓV : ∀ e ∈ ΓV, e.1 ∈ ρ₂ '' {x | OnSpine T₂.closure.toMap Γ₂ x} ∧
      e.2 ∈ ρ₂ '' {x | OnSpine T₂.closure.toMap Γ₂ x})
    (h : HasBandValue W₁ T₀ Y r D Sh idx ΓV jV F₀ T ρ) :
    HasBandValue W T₀ Y r D Sh idx ΓV jV F₀ T₂ ρ₂ := by
  have : PreconnectedSpace (seamedRight m).bendIn.carrier :=
    inferInstanceAs (PreconnectedSpace (seamedRight m).carrier)
  have hι := (isAxialModel_seamedRight hM).isPlanarEmbedding
  obtain ⟨G, hG, -, hspine⟩ := exists_isotopy_seamed_stars hM hF hP
    (K := T.triangulation.complex) (K₂ := T₂.triangulation.complex) T.triangulation.toHomeomorph
    T₂.triangulation.toHomeomorph hρ.injective hρ₂.injective ho ha hax hxo hxi hαv hβv hlab hA hB
    hα hβ hα' hβ' hE
  have h0 : halfLineMk 0 = (⟨0, le_rfl⟩ : EuclideanHalfSpace 1) :=
    Subtype.ext (by ext i; simp [halfLineMk])
  refine hasBandValue_of_transported_spineMap Y r D hD hT₀ (f := ιR ∘ seamedRightMap m)
    (hι.2.1.of_le (by simp)) hι.1 (fun z => (hι.preserves z).bijective_mfderiv)
    (Pieces.bendInDiffeo (regroupSeamed P)) hW hρ hρ₂ hfull hs hfull₂ hs₂ hg hlabel
    hG.continuous hG.bijective hG.zero (fun t y => hG.fixed t _ ?_) hspine hΓV h
  rw [← h0]
  refine (mem_rimPoints_seamedRight_iff hM _).2 ?_
  rcases y with y | y
  exacts [Or.inr ⟨y, rfl⟩, Or.inl ⟨y, rfl⟩]

end ShortProofs.TuraevViroExtended
