/-
The contraction of a colouring as a product over arcs and circles.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.Choices
import Canon.Lemmas.FurtherTheory.ShadowStateSum.Contraction
import Canon.Lemmas.FurtherTheory.ShadowStateSum.LinkStates
import Canon.Lemmas.StatementNotions.ShadowCircles.Dimension
import Canon.Lemmas.TensorCat.SMatrixSymmetry
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.StatementNotions.ShadowWeight
import Canon.TensorCat.SemisimpleSpherical

/-!
# Arcs and circles in the contraction of a colouring

Where no circle edge permutes its sheets, the contraction of a colouring of a shadow is that along
the arcs times the dimensions of the circle edges.

## Main results

* `StatementNotions.ShadowCircles.eq_of_keepsSheets`: numbered sheets come back to themselves.
* `StatementNotions.ShadowCircles.contraction_eq_mul_finprod`: the contraction as a product.
* `StatementNotions.ShadowCircles.shadowWeight_eq_of_orientations`: regions that are turned round get
  the dual colours.
* `StatementNotions.ShadowCircles.shadowStateSum_eq_finsum_shadowWeight`: the sum of the weights.
-/

open CategoryTheory MonoidalCategory TensorCat Set

noncomputable section

namespace StatementNotions.ShadowCircles

open Geometry Geometry.SimplicialComplex FurtherTheory FurtherTheory.ShadowFrames

universe w v u

section Sheets

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}

/-- Numbered sheets come back to themselves. -/
theorem eq_of_keepsSheets (h : KeepsSheets T) {w x y y' : E} (hw : OnCircleEdge T w)
    (hx : T.IsSingularEdge w x) (hy : T.IsOrderedFace ![w, x, y])
    (h' : Relation.ReflTransGen (SheetStep T) (w, x, y) (w, x, y')) : y = y' := by
  obtain ⟨sheet, hs⟩ := h
  have mem : ∀ {w x y : E}, T.IsOrderedFace ![w, x, y] → {w, x, y} ∈ edgeTriangles T w x :=
    fun h => by
      obtain ⟨h1, h2, h3, h4⟩ := isOrderedFace_triple.1 h
      exact ⟨h4, Finset.card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩, by simp, by simp⟩
  have key : ∀ q, Relation.ReflTransGen (SheetStep T) (w, x, y) q → OnCircleEdge T q.1 ∧
      T.IsSingularEdge q.1 q.2.1 ∧ T.IsOrderedFace ![q.1, q.2.1, q.2.2] ∧
        sheet q.1 {q.1, q.2.1, q.2.2} = sheet w {w, x, y} := fun q hq => by
    induction hq with
    | refl => exact ⟨hw, hx, hy, rfl⟩
    | tail _ h ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      cases h with
      | turn w' x' y' =>
        refine ⟨fun z hz => h1 z (.head h2 hz), isSingularEdge_symm h2, ?_, ?_⟩
        · obtain ⟨e1, e2, e3, e4⟩ := isOrderedFace_triple.1 h3
          exact isOrderedFace_triple.2 ⟨e1.symm, e3, e2, by rwa [Finset.insert_comm]⟩
        · rw [← h4, Finset.insert_comm]
          exact (((hs _ h1).2 _ h2).2 (mem h3)).symm
      | corner w' x' y' x'' y'' _ h5 h6 h7 =>
        exact ⟨h1, h5, h6, (((hs _ h1).1 _ _ h7).symm.trans h4)⟩
  obtain ⟨-, -, h3, h4⟩ := key _ h'
  have e := ((hs w hw).2 x hx).1.injOn (mem h3) (mem hy) h4
  obtain ⟨h1, h2, h5, -⟩ := isOrderedFace_triple.1 hy
  have hy' : y ∈ ({w, x, y'} : Finset E) := e ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
  exact (hy'.resolve_left h2.symm).resolve_left h5.symm

end Sheets

section Contraction

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {V : ι → C} {r : ι → k} {ε : T.RegionOrientation} {col : Finset E → ι}

omit [DecidableEq E] in
/-- The circles of singular edges are the components of their points. -/
theorem circleEdges_eq :
    circleEdges T = {c | ∃ w, OnCircleEdge T w ∧ c = singularComponent T w} := by
  ext K
  constructor
  · rintro ⟨a, -, rfl, h2⟩
    exact ⟨a, h2, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have h2 := hw w .refl
    exact ⟨w, nonempty_of_ncard_ne_zero (s := T.branches w) (by rw [h2]; decide), rfl, hw⟩

omit [DecidableEq E] in
/-- The points of the circles of singular edges. -/
theorem compl_sUnion_circleEdges : (⋃₀ circleEdges T)ᶜ = {w | ¬OnCircleEdge T w} := by
  rw [circleEdges_eq]
  ext w
  refine not_congr ⟨?_, fun h => ⟨_, ⟨w, h, rfl⟩, .refl⟩⟩
  rintro ⟨_, ⟨a, ha, rfl⟩, hw⟩
  exact fun x hx => ha x (.trans hw hx)

variable (hθ : IsRibbon θ)

/-- For given vectors at the germs of a vertex, the number there is the value of its node. -/
theorem numberAt_eq_nodeValue (F : T.GermFrame) (vec : ∀ w x, germSpace V ε F col w x) :
    ∀ n, numberAt k hθ V ε F col vec n = nodeValue k θ V ε F col vec n
  | .inl _ => germPairing_eq k hθ V _ _
  | .inr _ => rfl

/-- The contraction along the arcs is that over the points that lie on no circle. -/
theorem arcContraction_eq (F : T.GermFrame) : arcContraction k hθ V r ε F col =
    partFactor k θ V r ε F col {w | ¬OnCircleEdge T w} := by
  refine finsum_congr fun s => finprod_congr fun n => ?_
  rw [numberAt_eq_nodeValue]
  congr 2 <;> ext e : 1 <;> by_cases h : OnCircleEdge T e.1.1
  · rw [dif_pos h, onPart, dif_neg fun h' => h' h]
  · rw [dif_neg h, onPart, dif_pos (show e.1.1 ∈ {w | ¬OnCircleEdge T w} from h)]
  · rw [dif_pos h, onPart, dif_neg fun h' => h' h]
  · rw [dif_neg h, onPart, dif_pos (show e.1.1 ∈ {w | ¬OnCircleEdge T w} from h), dualVector_eq]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

variable (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)

include h hr in
/-- **Arcs and circles.**  Where no circle edge permutes its sheets, the contraction of a colouring
is that along the arcs times the dimensions of the circle edges. -/
theorem contraction_eq_mul_finprod (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) (F : T.GermFrame) (hs : KeepsSheets T) :
    contraction k hθ V r ε F col = arcContraction k hθ V r ε F col *
      ∏ᶠ c : {c // ∃ w, OnCircleEdge T w ∧ c = singularComponent T w},
        (circleDim k V ε F col c.1 : k) := by
  have hs' : ∀ K ∈ circleEdges T, ∀ w ∈ K, ∀ x y y', T.IsSingularEdge w x →
      T.IsOrderedFace ![w, x, y] →
        Relation.ReflTransGen (SheetStep T) (w, x, y) (w, x, y') → y = y' := by
    rintro K hK w hw x y y' hx hy
    refine eq_of_keepsSheets hs ?_ hx hy
    by_contra hn
    exact compl_sUnion_circleEdges.symm.subset hn ⟨K, hK, hw⟩
  rw [contraction_eq, vertexEdgeFactor_eq_mul_finprod hθ h hr hT hval hcol F hs'
    (d := fun K => circleDim k V ε F col K.1) ?_, compl_sUnion_circleEdges, arcContraction_eq,
    circleEdges_eq]
  · rfl
  intro K w hw x hx
  obtain ⟨n, c, hc⟩ := exists_circle_of_mem_circleEdges hT F K.2 (hs' K K.2)
  have : Nonempty {e : E × E // e.1 ∈ K.1 ∧ T.IsSingularEdge e.1 e.2} := ⟨⟨(w, x), hw, hx⟩⟩
  refine (iSup_congr fun e => ?_).trans ciSup_const
  rw [c.finrank_germSpace hθ h hr F hcol e.2.2 (hc.symm.subset e.2.1),
    c.finrank_germSpace hθ h hr F hcol hx (hc.symm.subset hw)]

end Contraction

section StateSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {r : TensorCat.SimpleClass C → k}

omit [DecidableEq E] in
/-- The colour of a triangle is that of its region. -/
theorem colours_faceColour {ι : Type*} (φ : Regions T.space → ι) (a : ι) :
    SimpleComplex.Colours φ (faceColour φ a) := fun t _ _ Y hY => by
  have h : t.centroid ℝ id ∈ discPoints T.space := by
    obtain ⟨_, x, hx, rfl⟩ := Y
    by_contra h
    exact (connectedComponentIn_eq_empty h).subset (hY.subset (mem_connectedComponentIn hx))
  rw [faceColour, dif_pos h]
  exact congrArg φ (Subtype.ext hY.symm)

variable (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space) (hC : IsModular k θ)
  (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
  (hr' : haveI := hC.1.1; ∀ a, r (TensorCat.SimpleClass.dual k a) = r a)
  (ε : T.RegionOrientation) (g : Regions T.space → ℤ) (F : T.GermFrame)

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
include hS hr in
/-- The twists of the simple objects are the squares of the roots, which are not zero. -/
theorem twist_eq_and_root_ne_zero (a : TensorCat.SimpleClass C) :
    θ.hom.app a.out = r a ^ 2 • 𝟙 a.out ∧ r a ≠ 0 := by
  have hS' := hS a.out inferInstance
  refine ⟨by rw [hr, twistScalar_smul_id k θ hS'], fun h => ?_⟩
  exact twistScalar_ne_zero k θ hS' (by rw [← hr, h, zero_pow two_ne_zero])

include hT hX hS

/-- The weight of a colouring is the summand of the state sum. -/
theorem shadowWeight_eq (φ : Regions T.space → TensorCat.SimpleClass C) (hs : KeepsSheets T) :
    haveI := hC.1.1
    shadowWeight hC r ε F g φ =
      (∏ᶠ Y, ribbonScalarDim k θ (φ Y).out ^ regionEuler T Y.1 * r (φ Y) ^ g Y) *
        vertexEdgeFactor k θ TensorCat.SimpleClass.out r ε F
          (faceColour φ (TensorCat.SimpleClass.unit k C)) := by
  have := hC.1.1
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h := twist_eq_and_root_ne_zero hS hr
  rw [shadowWeight, mul_assoc, ← FurtherTheory.contraction_eq k hC.1.2]
  exact congrArg _ (contraction_eq_mul_finprod hC.1.2 (fun a => (h a).1) (fun a => (h a).2) hT
    (fun w x => SimpleComplex.ncard_branches hT hX)
    (fun u s t => (colours_faceColour φ _).eq_of_sameCorner hT hX) F hs).symm

/-- **The orientations of the regions and the frame do not matter** for the weight of a colouring,
if the regions that are turned round get the dual colours. -/
theorem shadowWeight_eq_of_orientations (ε' : T.RegionOrientation) (F' : T.GermFrame)
    {φ φ' : Regions T.space → TensorCat.SimpleClass C} (hs : KeepsSheets T)
    (hφ : haveI := hC.1.1; ∀ Y, φ' Y =
      bif SimpleComplex.regionAgree ε ε' Y then φ Y else TensorCat.SimpleClass.dual k (φ Y)) :
    shadowWeight hC r ε' F' g φ' = shadowWeight hC r ε F g φ := by
  have := hC.1.1
  rw [shadowWeight_eq hT hX hC hS hr hr' _ _ _ _ hs, shadowWeight_eq hT hX hC hS hr hr' _ _ _ _ hs]
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h := twist_eq_and_root_ne_zero hS hr
  have hY : ∀ Y, r (φ' Y) = r (φ Y) ∧ Nonempty
      (legObj TensorCat.SimpleClass.out (φ Y, SimpleComplex.regionAgree ε ε' Y) ≅ (φ' Y).out) ∧
        ribbonScalarDim k θ (φ' Y).out = ribbonScalarDim k θ (φ Y).out := fun Y => by
    rw [hφ]
    cases SimpleComplex.regionAgree ε ε' Y
    · exact ⟨hr' _, (TensorCat.SimpleClass.nonempty_dual_out_iso k (φ Y) ((φ Y).outᘁ : C)).map
        Iso.symm, hC.1.2.ribbonScalarDim_dual_out k _⟩
    · exact ⟨rfl, ⟨Iso.refl _⟩, rfl⟩
  congr 1
  · exact finprod_congr fun Y => by rw [(hY Y).1, (hY Y).2.2]
  · exact SimpleComplex.vertexEdgeFactor_eq_of_colours hT hX hC.1.2 (fun a => (h a).1)
      (fun a => (h a).2) F F' (colours_faceColour φ _) (colours_faceColour φ' _)
      fun Y => ⟨(hY Y).1, (hY Y).2.1⟩

/-- **The frame does not matter** for the weight of a colouring. -/
theorem shadowWeight_eq_of_frames (F' : T.GermFrame)
    (φ : Regions T.space → TensorCat.SimpleClass C) (hs : KeepsSheets T) :
    shadowWeight hC r ε F' g φ = shadowWeight hC r ε F g φ := by
  have := hC.1.1
  rw [shadowWeight_eq hT hX hC hS hr hr' _ _ _ _ hs, shadowWeight_eq hT hX hC hS hr hr' _ _ _ _ hs]
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have h := twist_eq_and_root_ne_zero hS hr
  rw [vertexEdgeFactor_eq_of_frames hC.1.2 (fun a => (h a).1) (fun a => (h a).2) hT
    (fun w x => SimpleComplex.ncard_branches hT hX)
    (fun u s t => (colours_faceColour φ _).eq_of_sameCorner hT hX) F F']

/-- **The state sum as a sum of weights**, where no circle edge permutes its sheets. -/
theorem shadowStateSum_eq_finsum_shadowWeight (hs : KeepsSheets T) :
    FurtherTheory.shadowStateSum hC r ε F g = ∑ᶠ φ, shadowWeight hC r ε F g φ := by
  rw [FurtherTheory.shadowStateSum_of_closed hC hr hr' ε F g _ hT hX]
  refine finsum_congr fun φ => ?_
  rw [shadowWeight_eq hT hX hC hS hr hr' _ _ _ _ hs, ← FurtherTheory.contraction_eq k hC.1.2]

end StateSum

end StatementNotions.ShadowCircles

end
