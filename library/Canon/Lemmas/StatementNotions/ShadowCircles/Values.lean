/-
Weights of the colourings of some shadows.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SuspendedTetrahedron.Contraction
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SuspendedTetrahedron.Regions
import Canon.Lemmas.StatementNotions.ShadowCircles.Weight

/-!
# Weights of the colourings of some shadows

The suspended tetrahedral graph has two true vertices, joined by four edges.  If at most one vector,
up to scalars, is admissible at each edge, the contraction of a colouring is the product of the
6j-symbols at the two vertices, and it vanishes if there is no vector at one of the edges.

## Main definitions

* `StatementNotions.ShadowCircles.edgeLegs`: the colours at the four edges.
* `StatementNotions.ShadowCircles.symbolProduct`: the 6j-symbols at the two true vertices.

## Main results

* `StatementNotions.ShadowCircles.vertexEdgeFactor_eq_symbolProduct`: the contraction over the two
  vertices.
* `StatementNotions.ShadowCircles.vertexEdgeFactor_eq_zero`: colours that are not admissible.
* `StatementNotions.ShadowCircles.shadowWeight_eq_of_valence`: the weight by the contraction, for
  complexes that need not be closed polyhedra.
* `StatementNotions.ShadowCircles.exists_shadowWeight_suspendedGraph_eq`: the weight of a colouring of
  the suspended tetrahedral graph.
-/

noncomputable section

namespace StatementNotions.ShadowCircles

open CategoryTheory MonoidalCategory TensorCat Shadow TensorNetwork Geometry
  Geometry.SimplicialComplex Geometry.SimplicialComplex.TriangleModel
  Geometry.SimplicialComplex.ShadowModels FurtherTheory FurtherTheory.ShadowFrames
  FurtherTheory.SuspendedTetrahedron FurtherTheory.TetrahedralSymbol

universe w v u

/-! ### The four edges -/

section Edges

variable {ι : Type*} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (k : Type w) [Field k] [Preadditive C] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C)
  (V : ι → C) (φ : Fin 6 → ι) (e : Fin 4)

/-- The colours `φ i` of the three regions at each of the four edges of the suspended tetrahedral
graph.  The value `false` marks a region whose orientation induces the opposite direction. -/
def edgeLegs : Fin 4 → Fin 3 → ι × Bool :=
  ![![(φ 0, true), (φ 1, true), (φ 2, true)], ![(φ 2, false), (φ 3, true), (φ 4, true)],
    ![(φ 4, false), (φ 5, true), (φ 0, false)], ![(φ 5, false), (φ 3, false), (φ 1, false)]]

/-- The multiplicity space at one end of the edge `e`. -/
abbrev edgeSpace : Type v :=
  multiplicitySpace V (edgeLegs φ e 0) (edgeLegs φ e 1) (edgeLegs φ e 2)

/-- The multiplicity space at the other end of the edge `e`. -/
abbrev oppositeSpace : Type v :=
  multiplicitySpace V (negLeg (edgeLegs φ e 2)) (negLeg (edgeLegs φ e 1)) (negLeg (edgeLegs φ e 0))

variable {φ}

/-- The product of the 6j-symbols at the two true vertices. -/
def symbolProduct (f : ∀ e, edgeSpace V φ e) (f' : ∀ e, oppositeSpace V φ e) : k :=
  normalisedSixJ k θ V (a := (φ 0, true)) (b := (φ 1, true)) (c := (φ 2, true)) (d := (φ 3, true))
      (e := (φ 4, true)) (f := (φ 5, true)) (f 0) (f 1) (f 2) (f 3) *
    normalisedSixJ k θ V (a := (φ 0, true)) (b := (φ 5, false)) (c := (φ 4, true))
      (d := (φ 3, false)) (e := (φ 2, true)) (f := (φ 1, false)) (f' 2) (f' 1) (f' 0) (f' 3)

end Edges

/-! ### Dual families in spaces of dimension at most one -/

section Families

variable {k : Type*} [Field k] {κ : Type*} [Fintype κ]

/-- In a space of dimension at most one a dual family may be replaced by one vector. -/
theorem sum_mul_eq_of_finrank_le_one {X Y : Type*} [AddCommGroup X] [Module k X]
    [Module.Finite k X] [AddCommGroup Y] [Module k Y] {p : X →ₗ[k] Y →ₗ[k] k} {b : κ → X}
    {b' : κ → Y} (h : IsDualPair p b b') (hX : Module.finrank k X ≤ 1) {f : X} {g : Y}
    (hfg : p f g = 1) {A : X → k} {B : Y → k} (hA : IsLinearMap k A) (hB : IsLinearMap k B) :
    ∑ i, A (b i) * B (b' i) = A f * B g := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hfg
  have hb : ∀ i, b i = p (b i) g • f := fun i => by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
      (hX.antisymm (Module.finrank_pos_iff.2 ⟨f, 0, hf⟩)) hf (b i)
    rw [← hc, map_smul, LinearMap.smul_apply, hfg, smul_eq_mul, mul_one]
  have hg : B (∑ i, p (b i) g • b' i) = ∑ i, p (b i) g * B (b' i) :=
    (map_sum (hB.mk' B) _ _).trans (Finset.sum_congr rfl fun i _ => hB.map_smul _ _)
  rw [h.2 g] at hg
  rw [hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [hb i, hA.map_smul, smul_eq_mul]
  ring

/-- Four dual families in such spaces, and functions that are linear in each of four vectors. -/
theorem sum_four_mul_eq {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : Type*}
    [AddCommGroup X₀] [Module k X₀] [Module.Finite k X₀] [AddCommGroup Y₀] [Module k Y₀]
    [AddCommGroup X₁] [Module k X₁] [Module.Finite k X₁] [AddCommGroup Y₁] [Module k Y₁]
    [AddCommGroup X₂] [Module k X₂] [Module.Finite k X₂] [AddCommGroup Y₂] [Module k Y₂]
    [AddCommGroup X₃] [Module k X₃] [Module.Finite k X₃] [AddCommGroup Y₃] [Module k Y₃]
    {p₀ : X₀ →ₗ[k] Y₀ →ₗ[k] k} {b₀ : κ → X₀} {b₀' : κ → Y₀} (h₀ : IsDualPair p₀ b₀ b₀')
    {p₁ : X₁ →ₗ[k] Y₁ →ₗ[k] k} {b₁ : κ → X₁} {b₁' : κ → Y₁} (h₁ : IsDualPair p₁ b₁ b₁')
    {p₂ : X₂ →ₗ[k] Y₂ →ₗ[k] k} {b₂ : κ → X₂} {b₂' : κ → Y₂} (h₂ : IsDualPair p₂ b₂ b₂')
    {p₃ : X₃ →ₗ[k] Y₃ →ₗ[k] k} {b₃ : κ → X₃} {b₃' : κ → Y₃} (h₃ : IsDualPair p₃ b₃ b₃')
    (d₀ : Module.finrank k X₀ ≤ 1) (d₁ : Module.finrank k X₁ ≤ 1) (d₂ : Module.finrank k X₂ ≤ 1)
    (d₃ : Module.finrank k X₃ ≤ 1) {f₀ : X₀} {g₀ : Y₀} (e₀ : p₀ f₀ g₀ = 1) {f₁ : X₁} {g₁ : Y₁}
    (e₁ : p₁ f₁ g₁ = 1) {f₂ : X₂} {g₂ : Y₂} (e₂ : p₂ f₂ g₂ = 1) {f₃ : X₃} {g₃ : Y₃}
    (e₃ : p₃ f₃ g₃ = 1) {A : X₀ → X₁ → X₂ → X₃ → k} {B : Y₀ → Y₁ → Y₂ → Y₃ → k}
    (hA₀ : ∀ x₁ x₂ x₃, IsLinearMap k fun x => A x x₁ x₂ x₃)
    (hA₁ : ∀ x₀ x₂ x₃, IsLinearMap k fun x => A x₀ x x₂ x₃)
    (hA₂ : ∀ x₀ x₁ x₃, IsLinearMap k fun x => A x₀ x₁ x x₃)
    (hA₃ : ∀ x₀ x₁ x₂, IsLinearMap k fun x => A x₀ x₁ x₂ x)
    (hB₀ : ∀ y₁ y₂ y₃, IsLinearMap k fun y => B y y₁ y₂ y₃)
    (hB₁ : ∀ y₀ y₂ y₃, IsLinearMap k fun y => B y₀ y y₂ y₃)
    (hB₂ : ∀ y₀ y₁ y₃, IsLinearMap k fun y => B y₀ y₁ y y₃)
    (hB₃ : ∀ y₀ y₁ y₂, IsLinearMap k fun y => B y₀ y₁ y₂ y) :
    ∑ p, ∑ q, ∑ s, ∑ t, A (b₀ p) (b₁ q) (b₂ s) (b₃ t) * B (b₀' p) (b₁' q) (b₂' s) (b₃' t) =
      A f₀ f₁ f₂ f₃ * B g₀ g₁ g₂ g₃ := by
  simp only [sum_mul_eq_of_finrank_le_one h₃ d₃ e₃ (hA₃ _ _ _) (hB₃ _ _ _),
    sum_mul_eq_of_finrank_le_one h₂ d₂ e₂ (hA₂ _ _ _) (hB₂ _ _ _),
    sum_mul_eq_of_finrank_le_one h₁ d₁ e₁ (hA₁ _ _ _) (hB₁ _ _ _),
    sum_mul_eq_of_finrank_le_one h₀ d₀ e₀ (hA₀ _ _ _) (hB₀ _ _ _)]

end Families

/-! ### The contraction -/

section Contraction

variable {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The 6j-symbol of six legs as a function that is linear in each of its vectors. -/
theorem exists_normalisedSixJ_eq [IsTensor k C] (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C)
    (a b c d e f : ι × Bool) :
    ∃ A : multiplicitySpace V a b c → multiplicitySpace V (negLeg c) d e →
        multiplicitySpace V (negLeg e) f (negLeg a) →
          multiplicitySpace V (negLeg f) (negLeg d) (negLeg b) → k,
      (∀ x₀ x₁ x₂ x₃, normalisedSixJ k θ V x₀ x₁ x₂ x₃ = A x₀ x₁ x₂ x₃) ∧
        (∀ x₁ x₂ x₃, IsLinearMap k fun x => A x x₁ x₂ x₃) ∧
        (∀ x₀ x₂ x₃, IsLinearMap k fun x => A x₀ x x₂ x₃) ∧
        (∀ x₀ x₁ x₃, IsLinearMap k fun x => A x₀ x₁ x x₃) ∧
        ∀ x₀ x₁ x₂, IsLinearMap k fun x => A x₀ x₁ x₂ x :=
  ⟨_, fun _ _ _ _ => rfl, isLinearMap_normalisedSixJ_first V θ,
    isLinearMap_normalisedSixJ_second V θ, isLinearMap_normalisedSixJ_third V θ,
    isLinearMap_normalisedSixJ_fourth V θ⟩

variable {θ : 𝟭 C ≅ 𝟭 C} {V : ι → C} {r : ι → k} (hθ : IsRibbon θ)
  (hr : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (h0 : ∀ i, r i ≠ 0)

include hθ hr h0

/-- The mirror image of the tetrahedral graph, read from another node. -/
theorem normalisedSixJ_turn {a b c d e f : ι}
    (y₀ : multiplicitySpace V (c, false) (b, false) (a, false))
    (y₁ : multiplicitySpace V (e, false) (d, false) (c, true))
    (y₂ : multiplicitySpace V (a, true) (f, false) (e, true))
    (y₃ : multiplicitySpace V (b, true) (d, true) (f, true)) :
    normalisedSixJ k θ V (a := (e, false)) (b := (d, false)) (c := (c, true)) (d := (b, false))
        (e := (a, false)) (f := (f, false)) y₁ y₀ y₂
          (turn θ (y₃ ≫ (α_ (V b) (V d) (V f)).inv)) =
      normalisedSixJ k θ V (a := (a, true)) (b := (f, false)) (c := (e, true)) (d := (d, false))
        (e := (c, true)) (f := (b, false)) y₂ y₁ y₀ y₃ := by
  rw [← ShadowFrames.normalisedSixJ_rotate (a := (a, true)) (b := (f, false)) (c := (e, true))
    (d := (d, false)) (e := (c, true)) (f := (b, false)) hθ hr h0, swapFirst_swapLast hθ hr h0]
  exact congrArg (fun y => normalisedSixJ k θ V (a := (e, false)) (b := (d, false)) (c := (c, true))
    (d := (b, false)) (e := (a, false)) (f := (f, false)) y₁ y₀ y _) (recast_self _ _).symm

variable [IsFusion k C] [Finite ι] {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
  {T : Geometry.SimplicialComplex ℝ E} {p : Fin 6 → E} (h : IsListed T suspensionTriangles p)
  {col : Finset E → ι} {φ : Fin 6 → ι}
  (hcol : ∀ t ∈ suspensionTriangles, col (t.image p) = φ (edgeIndex t))

include hcol

/-- **Two vertices without multiplicities.**  The vectors `f e` at one vertex pair to `1` with the
vectors `f' e` at the other ends of the four edges, and the multiplicity spaces have no others.  The
contraction is the product of the 6j-symbols of the two vertices. -/
theorem vertexEdgeFactor_eq_symbolProduct {f : ∀ e, edgeSpace V φ e}
    {f' : ∀ e, oppositeSpace V φ e} (hf : ∀ e, Module.finrank k (edgeSpace V φ e) ≤ 1 ∧
      multiplicityPairing k θ V (f e) (f' e) = 1) :
    vertexEdgeFactor k θ V r (regionOrientation h) (mirrorFrame h) col =
      symbolProduct k θ V f f' := by
  obtain ⟨n, u, u', hu⟩ := exists_isDualPair_legs (k := k) θ V
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨A, hA, hA₀, hA₁, hA₂, hA₃⟩ := exists_normalisedSixJ_eq (k := k) θ V
    (φ 0, true) (φ 1, true) (φ 2, true) (φ 3, true) (φ 4, true) (φ 5, true)
  obtain ⟨B, hB, hB₂, hB₁, hB₀, hB₃⟩ := exists_normalisedSixJ_eq (k := k) θ V
    (φ 0, true) (φ 5, false) (φ 4, true) (φ 3, false) (φ 2, true) (φ 1, false)
  simp only [multiplicityPairing_eq_pairForm] at hf
  have e := sum_four_mul_eq (hu (φ 0, true) (φ 1, true) (φ 2, true))
    (hu (φ 2, false) (φ 3, true) (φ 4, true)) (hu (φ 4, false) (φ 5, true) (φ 0, false))
    (hu (φ 5, false) (φ 3, false) (φ 1, false)) (hf 0).1 (hf 1).1 (hf 2).1 (hf 3).1 (hf 0).2
    (hf 1).2 (hf 2).2 (hf 3).2 (A := A) (B := fun y₀ y₁ y₂ y₃ => B y₂ y₁ y₀ y₃) hA₀ hA₁ hA₂ hA₃
    (fun _ _ _ => hB₀ _ _ _) (fun _ _ _ => hB₁ _ _ _) (fun _ _ _ => hB₂ _ _ _)
    fun _ _ _ => hB₃ _ _ _
  rw [vertexEdgeFactor_eq h u u' hcol hθ hr h0 hu]
  refine Eq.trans ?_ (e.trans (congrArg₂ _ (hA _ _ _ _) (hB _ _ _ _)).symm)
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [← hA, ← hB]
  exact congrArg _ (normalisedSixJ_turn (a := φ 0) (b := φ 1) (c := φ 2) (d := φ 3) (e := φ 4)
    (f := φ 5) hθ hr h0 _ _ _ _)

/-- **Colours that are not admissible** at one of the four edges have the contraction `0`. -/
theorem vertexEdgeFactor_eq_zero {e : Fin 4} (h' : Subsingleton (edgeSpace V φ e)) :
    vertexEdgeFactor k θ V r (regionOrientation h) (mirrorFrame h) col = 0 := by
  obtain ⟨n, u, u', hu⟩ := exists_isDualPair_legs (k := k) θ V
  obtain ⟨A, hA, hA₀, hA₁, hA₂, hA₃⟩ := exists_normalisedSixJ_eq (k := k) θ V
    (φ 0, true) (φ 1, true) (φ 2, true) (φ 3, true) (φ 4, true) (φ 5, true)
  rw [vertexEdgeFactor_eq h u u' hcol hθ hr h0 hu]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun s _ =>
    Finset.sum_eq_zero fun t _ => mul_eq_zero_of_left ((hA _ _ _ _).trans ?_) _
  match e, h' with
  | 0, h' => exact (congrArg (A · _ _ _) (h'.elim _ _)).trans (hA₀ _ _ _).map_zero
  | 1, h' => exact (congrArg (A _ · _ _) (h'.elim _ _)).trans (hA₁ _ _ _).map_zero
  | 2, h' => exact (congrArg (A _ _ · _) (h'.elim _ _)).trans (hA₂ _ _ _).map_zero
  | 3, h' => exact (congrArg (A _ _ _ ·) (h'.elim _ _)).trans (hA₃ _ _ _).map_zero

end Contraction

/-! ### The weight -/

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsModular k θ)
  (hS : ∀ X : C, Simple X → IsSimpleObject k X) {r : TensorCat.SimpleClass C → k}
  (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
  (hr' : haveI := hC.1.1; ∀ a, r (TensorCat.SimpleClass.dual k a) = r a)

include hS

/-- The weight of a colouring by its contraction, for complexes that need not be closed polyhedra:
their singular edges pass through vertices of valence two and four. -/
theorem shadowWeight_eq_of_valence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {T : SimplicialComplex ℝ E} [IsFusion k C] (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (ε : T.RegionOrientation) (F : T.GermFrame) (g : Regions T.space → ℤ)
    (φ : Regions T.space → TensorCat.SimpleClass C) (hcol : ∀ u s t, T.SameCorner u s t →
      faceColour φ (TensorCat.SimpleClass.unit k C) s =
        faceColour φ (TensorCat.SimpleClass.unit k C) t)
    (hs : KeepsSheets T) : shadowWeight hC r ε F g φ =
      (∏ᶠ Y, ribbonScalarDim k θ (φ Y).out ^ regionEuler T Y.1 * r (φ Y) ^ g Y) *
        contraction k hC.1.2 TensorCat.SimpleClass.out r ε F
          (faceColour φ (TensorCat.SimpleClass.unit k C)) := by
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h := twist_eq_and_root_ne_zero hS hr
  rw [shadowWeight, mul_assoc, contraction_eq_mul_finprod hC.1.2 (fun a => (h a).1)
    (fun a => (h a).2) hT hval hcol F hs]

open SpineModels in
/-- The weight of the suspended tetrahedral graph with the colours `φ i` and the gleams `g i / 2` is
given by the contraction of a colouring of its triangles. -/
theorem exists_shadowWeight_suspendedGraph_eq (F : suspendedGraph.GermFrame) (g : Fin 6 → ℤ)
    (φ : Fin 6 → TensorCat.SimpleClass C) (hs : KeepsSheets suspendedGraph) :
    haveI := hC.1.1
    ∃ col : Finset (Fin 6 → ℝ) → TensorCat.SimpleClass C,
      (∀ t ∈ suspensionTriangles, col (t.image corner) = φ (edgeIndex t)) ∧
        shadowWeight hC r (regionOrientation isListed_suspendedGraph) F (g ∘ regionsEquiv)
          (φ ∘ regionsEquiv) = (∏ i, ribbonScalarDim k θ (φ i).out * r (φ i) ^ g i) *
            vertexEdgeFactor k θ TensorCat.SimpleClass.out r
              (regionOrientation isListed_suspendedGraph) (mirrorFrame isListed_suspendedGraph)
              col := by
  have := hC.1.1
  have hL := isListed_suspendedGraph
  have hX := isClosedPLSimplePolyhedron_suspendedGraph
  refine ⟨faceColour (φ ∘ regionsEquiv) (TensorCat.SimpleClass.unit k C), fun t ht => ?_, ?_⟩
  · have ht' : t.image corner ∈ suspendedGraph.faces :=
      (hL.image_mem_faces t).2 ⟨by revert t; decide, t, ht, subset_rfl⟩
    have h3 : (t.image corner).card = 3 := by
      rw [Finset.card_image_of_injective _ corner_injective, card_suspensionTriangles t ht]
    let Y : Regions suspendedGraph.space := ⟨regionAt suspendedGraph.space
      ((t.image corner).centroid ℝ id), _, SimpleComplex.centroid_mem_discPoints hL.finite_faces hX
        ht' h3, rfl⟩
    exact (colours_faceColour (φ ∘ regionsEquiv) _ _ ht' h3 Y rfl).trans
      (congrArg φ (regionsEquiv_eq_edgeIndex ht rfl))
  · rw [← shadowWeight_eq_of_frames hL.finite_faces hX hC hS hr hr' _ _ F (mirrorFrame hL) _ hs,
      shadowWeight_eq hL.finite_faces hX hC hS hr hr' _ _ _ _ hs, ← finprod_eq_prod_of_fintype]
    refine congrArg (· * _) (finprod_eq_of_bijective _ regionsEquiv.bijective fun Y => ?_)
    have hχ : regionEuler suspendedGraph Y.1 = 1 := (finsum_subtype_eq_finsum_cond
      (f := fun s : Finset (Fin 6 → ℝ) => (-1 : ℤ) ^ (s.card + 1)) _).trans
        ((finsum_faces_region (fun n => (-1 : ℤ) ^ (n + 1)) Y).trans (by norm_num))
    rw [hχ, zpow_one]
    rfl

end StatementNotions.ShadowCircles
