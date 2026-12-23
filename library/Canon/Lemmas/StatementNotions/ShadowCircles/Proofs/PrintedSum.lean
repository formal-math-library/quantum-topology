/-
The state sum of a shadow with dimensions at all circle edges.
-/
import Canon.Bridge.Proofs.Export.Invariant.RTValueFunction
import Canon.Lemmas.StatementNotions.ShadowCircles.Proofs.FlatPlane
import Canon.Lemmas.StatementNotions.ShadowCircles.Proofs.Thickening
import Canon.Lemmas.StatementNotions.ShadowCircles.SwappedRoots
import Canon.Lemmas.StatementNotions.ShadowCircles.Weight
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.Topology.PiecewiseLinear.EuclideanOrientation
import Canon.Topology.PiecewiseLinear.Shadow.StateSum.Proofs

/-!
# Dimensions at all circle edges

In the shadow formula for the Reshetikhin–Turaev invariant a circle edge counts by the dimension of
its multiplicity space if it does not permute its sheets.  Here the dimension is taken at all circle
edges.  This gives a wrong value for a projective plane in `ℝ⁴` with a disc on a line: vector spaces
with the trivial twist have the two roots `1` and `-1`, and the sums for them differ.

## Main definitions

* `StatementNotions.ShadowCircles.dimensionSum`: the state sum with dimensions at all circle edges.

## Main results

* `StatementNotions.ShadowCircles.dimensionSum_eq`: it is the sum of the weights where no circle edge
  permutes its sheets.
* `StatementNotions.ShadowCircles.exists_not_isInvariant_dimensionSum`: it need not be the invariant.
-/

noncomputable section

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat Geometry Geometry.SimplicialComplex FurtherTheory
  FurtherTheory.ShadowFrames TriangleModel
open scoped Manifold

namespace StatementNotions.ShadowCircles

universe w v u

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : SimplicialComplex ℝ E}
  [DecidableEq E] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The sum over the colourings in which every circle edge counts by the dimension of its
multiplicity space, also where it permutes its sheets. -/
def dimensionSum (hC : IsModular k θ) (r : SimpleClass C → k) (ε : T.RegionOrientation)
    (F : T.GermFrame) (g : Regions T.space → ℤ) : k :=
  have := hC.1.1
  ∑ᶠ φ : Regions T.space → SimpleClass C,
    let col := faceColour φ (SimpleClass.unit k C)
    (∏ᶠ Y, ribbonScalarDim k θ (φ Y).out ^ regionEuler T Y.1 * r (φ Y) ^ g Y) *
      arcContraction k hC.1.2 SimpleClass.out r ε F col *
        ∏ᶠ c : {c // ∃ w, OnCircleEdge T w ∧ c = singularComponent T w},
          (circleDim k SimpleClass.out ε F col c.1 : k)

/-- Where no circle edge permutes its sheets, this is the sum of the weights. -/
theorem dimensionSum_eq (hC : IsModular k θ) (r : SimpleClass C → k) (ε : T.RegionOrientation)
    (F : T.GermFrame) (g : Regions T.space → ℤ) (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
    (hr' : haveI := hC.1.1; ∀ a, r (SimpleClass.dual k a) = r a) (hs : KeepsSheets T) :
    dimensionSum hC r ε F g = ∑ᶠ φ, shadowWeight hC r ε F g φ :=
  rfl

end Sum

section Line

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {p : Fin 7 → E} (h : IsListed T planeTriangles p)

include h in
/-- The line is a circle edge. -/
theorem onCircleEdge_of_isListed {w x : E} (hx : T.IsSingularEdge w x) : OnCircleEdge T w :=
  fun y hy => by
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ ({0, 1, 2} : Finset (Fin 7)), p i = y := by
    have hmem : ∀ i j, i ≠ j ∧ 3 ≤ (planeTriangles.filter fun t => i ∈ t ∧ j ∈ t).card →
        i ∈ ({0, 1, 2} : Finset (Fin 7)) ∧ j ∈ ({0, 1, 2} : Finset (Fin 7)) := by
      decide +kernel
    induction hy with
    | refl =>
      obtain ⟨i, j, rfl, -, hj⟩ := (h.isSingularEdge_iff card_planeTriangles _ _).1 hx
      exact ⟨i, (hmem i j hj).1, rfl⟩
    | tail _ hy ih =>
      obtain ⟨i, j, -, rfl, hj⟩ := (h.isSingularEdge_iff card_planeTriangles _ _).1 hy
      exact ⟨j, (hmem i j hj).2, rfl⟩
  rw [h.ncard_branches card_planeTriangles]
  exact (by decide +kernel : ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), (nbrs planeTriangles i).card = 2)
    i hi

variable {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : IsRibbon θ} {V : ι → C} {r : ι → k} {ε : T.RegionOrientation} {F : T.GermFrame}
  {col : Finset E → ι}

include h in
/-- There is nothing to contract along arcs. -/
theorem arcContraction_of_isListed : arcContraction k hθ V r ε F col = 1 := by
  have h1 : IsEmpty {e : FirstEnds F // ¬OnCircleEdge T e.1.1} :=
    ⟨fun e => e.2 (onCircleEdge_of_isListed h e.1.2.1)⟩
  have h2 : ∀ n : ShadowFrames.Nodes T, OnCircleEdge T (ShadowFrames.nodePoint n) := fun n => by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := T.branches (ShadowFrames.nodePoint n)) (by
      rcases n with ⟨w, hw⟩ | ⟨w, hw⟩ <;> simp [ShadowFrames.nodePoint, hw])
    exact onCircleEdge_of_isListed h hx
  have h3 : IsEmpty {n : ShadowFrames.Nodes T // ¬OnCircleEdge T (ShadowFrames.nodePoint n)} :=
    ⟨fun n => n.2 (h2 _)⟩
  rw [arcContraction, finsum_unique, finprod_of_isEmpty]

omit [BraidedCategory C] in
/-- If all multiplicity spaces are lines, the dimensions of the circle edges are one. -/
theorem circleDim_eq_one (hV : ∀ x y z, Module.finrank k (multiplicitySpace V x y z) = 1) {w : E}
    (hw : OnCircleEdge T w) : circleDim k V ε F col (singularComponent T w) = 1 := by
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := T.branches w) (by rw [hw w .refl]; decide)
  have : Nonempty {e : E × E // e.1 ∈ singularComponent T w ∧ T.IsSingularEdge e.1 e.2} :=
    ⟨⟨(w, x), .refl, hx⟩⟩
  rw [circleDim, iSup_congr fun e => hV _ _ _, ciSup_const]

end Line

section VectorSpaces

variable (k : Type u) [Field k]

/-- The multiplicity spaces of lines are lines. -/
theorem finrank_multiplicitySpace_vec {ι : Type*} {V : ι → FGModuleCat.{u} k}
    (hV : ∀ i, Module.finrank k (V i) = 1) (x y z : ι × Bool) :
    Module.finrank k (multiplicitySpace V x y z) = 1 := by
  have h : ∀ x, Module.finrank k (legObj V x : FGModuleCat.{u} k) = 1
    | (i, true) => hV i
    | (i, false) => Subspace.dual_finrank_eq.trans (hV i)
  have ht : ∀ X Y : FGModuleCat.{u} k, Module.finrank k (X ⊗ Y : FGModuleCat.{u} k) =
      Module.finrank k X * Module.finrank k Y := fun X Y => Module.finrank_tensorProduct
  rw [fgModuleCat_finrank_hom, ht, ht, h, h, h, mul_one, mul_one, mul_one]
  exact Module.finrank_self k

variable {k} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {ε : T.RegionOrientation} {F : T.GermFrame} {g : Regions T.space → ℤ}

/-- The quantum dimensions of the simple vector spaces. -/
theorem ribbonScalarDim_out_vec (a : SimpleClass (FGModuleCat.{u} k)) :
    ribbonScalarDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) a.out = 1 := by
  rw [ribbonScalarDim, fgModuleCat_endScalar_ribbonDim_refl, fgModuleCat_finrank_simpleClass_out,
    Nat.cast_one]

/-- For vector spaces and the line in the projective plane only the gleams count in the sum with
dimensions. -/
theorem dimensionSum_vec {p : Fin 7 → E} (h : IsListed T planeTriangles p) (c : k) :
    dimensionSum (fgModuleCat_isModular_refl k) (fun _ => c) ε F g = ∏ᶠ Y, c ^ g Y := by
  let _ := fgModuleCatSimpleClassUnique k
  rw [dimensionSum, finsum_unique]
  simp only [ribbonScalarDim_out_vec, one_zpow, one_mul, arcContraction_of_isListed h, mul_one]
  refine (congrArg (_ * ·) (finprod_eq_one_of_forall_eq_one ?_)).trans (mul_one _)
  rintro ⟨_, w, hw, rfl⟩
  rw [circleDim_eq_one (finrank_multiplicitySpace_vec k (fgModuleCat_finrank_simpleClass_out k)) hw,
    Nat.cast_one]

/-- The state sum for vector spaces. -/
theorem shadowStateSum_vec (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space) (c : k)
    (hr : ∀ a : SimpleClass (FGModuleCat.{u} k),
      c ^ 2 = twistScalar k (Iso.refl (𝟭 (FGModuleCat.{u} k))) a.out) :
    FurtherTheory.shadowStateSum (fgModuleCat_isModular_refl k) (fun _ => c) ε F g
        (_hr' := fun _ => rfl) =
      (∏ᶠ Y, c ^ g Y) * vertexEdgeFactor k (Iso.refl (𝟭 (FGModuleCat.{u} k))) SimpleClass.out
        (fun _ => c) ε F fun _ => (fgModuleCatSimpleClassUnique k).default := by
  let _ := fgModuleCatSimpleClassUnique k
  rw [FurtherTheory.shadowStateSum_of_closed (fgModuleCat_isModular_refl k) hr (fun _ => rfl) ε F g
    _ hT hX, finsum_unique, FurtherTheory.contraction_eq]
  simp only [ribbonScalarDim_out_vec, one_zpow, one_mul]
  congr 2
  exact Subsingleton.elim _ _

end VectorSpaces

/-- **A circle edge that permutes its sheets does not count by a dimension.**  For vector spaces
over any field with `2 ≠ 0`, the trivial twist and `D = 1` there is a 4-manifold with a shadow whose
regions are orientable, such that with dimensions at all circle edges Turaev's formula does not give
the invariant of the boundary.  The sums for the roots `1` and `-1` of the twist are not the same,
and the invariant does not depend on the root. -/
theorem exists_not_isInvariant_dimensionSum (k : Type u) [Field k] (h0 : (2 : k) ≠ 0) :
    haveI := (fgModuleCat_isModular_refl k).1.1
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) (⊤ : ℕ∞) M) (o : Manifold.Orientation (𝓡 3) M)
      (W T : SimplicialComplex ℝ (Fin 4 → ℝ)) (oW : W.Orientation 4)
      (h : (W.boundary 4).space ≃ₜ M) (ε : T.RegionOrientation) (F : T.GermFrame)
      (g : Regions T.space → ℤ) (r : SimpleClass (FGModuleCat.{u} k) → k),
      W.IsCombinatorialManifoldWithBoundary 4 ∧ oW.IsBoundarySmoothing h o ∧ T.faces.Finite ∧
        IsFlatSimpleSubpolyhedron T.space W.space ∧ PolyhedronCollapses W.space T.space ∧
        (∀ Y, ∃ L : RegionLineField oW T.space Y.1, (g Y : ℝ) = 2 * L.gleam) ∧
        (∀ a, r a ^ 2 = twistScalar k (Iso.refl (𝟭 (FGModuleCat.{u} k))) a.out) ∧
        (∀ a, r (SimpleClass.dual k a) = r a) ∧
        ¬ReshetikhinTuraev.IsInvariant k (Iso.refl (𝟭 (FGModuleCat.{u} k))) 1 M o
          (gaussSum k (Iso.refl (𝟭 (FGModuleCat.{u} k))) (-1) ^ oW.signature *
            1 ^ (-oW.signature - W.eulerChar) *
              dimensionSum (fgModuleCat_isModular_refl k) r ε F g) := by
  have := (fgModuleCat_isModular_refl k).1.1
  obtain ⟨W, hW, hnhd, hcol⟩ := exists_manifold_polyhedronCollapses
    ⟨flatPlane, finite_faces_flatPlane, rfl⟩
  have hflat := isFlatSimpleSubpolyhedron_flatPlane hnhd
  let ε : flatPlane.RegionOrientation := isListed_flatPlane.orientation card_planeTriangles
    planeSign (fun a _ _ => by unfold planeSign; split_ifs <;> simp) planeSign_comp_perm
    planeSign_opposite
  have ht : ∀ a : SimpleClass (FGModuleCat.{u} k),
      twistScalar k (Iso.refl (𝟭 (FGModuleCat.{u} k))) a.out = 1 := fun a =>
    endScalar_id k (id_nonzero a.out)
  have hD : (1 : k) ^ 2 = ∑ᶠ a : SimpleClass (FGModuleCat.{u} k),
      a.quantumDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) ^ 2 := by
    let _ := fgModuleCatSimpleClassUnique k
    rw [finsum_unique, SimpleClass.quantumDim, if_pos (fgModuleCat_isModular_refl k),
      ribbonScalarDim_out_vec]
  have hS : ∀ X : FGModuleCat.{u} k, Simple X → IsSimpleObject k X := Fact.out
  have key := fun (c : k) (hc : c ^ 2 = 1) => isInvariant_shadowStateSum_proved k (Iso.refl _)
    (fgModuleCat_isModular_refl k) hS 1 hD (fun _ => c) (fun a => hc.trans (ht a).symm) fun _ => rfl
  obtain ⟨-, ⟨M, _, _, _, o, h, hsm⟩, hT⟩ := (key 1 (one_pow 2)).1 W W.euclideanOrientation hW
  obtain ⟨-, -, g, hg⟩ := hT _ finite_faces_flatPlane ⟨ε⟩ hflat hcol
  by_contra! hn
  have : CompactSpace (W.boundary 4).space := isCompact_iff_compactSpace.1
    (isCompact_space_of_finite_faces (hW.1.subset fun _ h => h.1))
  have := h.compactSpace
  have := h.t2Space
  obtain ⟨x, hx, -⟩ := Export.exists_forall_isInvariant_iff (M := M) (o := o)
    (fgModuleCat_isModular_refl k) hS
    ((one_pow 2).trans (fgModuleCat_premodularDim_refl k).symm)
  have hp : ∀ c : k, c ^ 2 = 1 → ∏ᶠ Y, c ^ g Y = x := fun c hc => by
    have := (hx _).1 (hn M _ _ inferInstance o W flatPlane W.euclideanOrientation h ε
      (listedFrame isListed_flatPlane) g (fun _ => c) hW hsm finite_faces_flatPlane hflat hcol hg
      (fun a => hc.trans (ht a).symm) fun _ => rfl)
    rwa [fgModuleCat_gaussSum_refl, one_zpow, one_zpow, one_mul, one_mul,
      dimensionSum_vec isListed_flatPlane] at this
  have hq : ∀ c : k, c ^ 2 = 1 → x * vertexEdgeFactor k (Iso.refl (𝟭 (FGModuleCat.{u} k)))
      SimpleClass.out (fun _ => c) ε (listedFrame isListed_flatPlane)
        (fun _ => (fgModuleCatSimpleClassUnique k).default) = x := fun c hc => by
    obtain ⟨τ, hτ⟩ := (key c hc).2 M o
    obtain ⟨h1, h2, -⟩ := hτ W W.euclideanOrientation h flatPlane ε (listedFrame isListed_flatPlane)
      g hW hsm finite_faces_flatPlane hflat hcol hg
    rw [(hx _).1 h1, fgModuleCat_gaussSum_refl, one_zpow, one_zpow, one_mul, one_mul,
      shadowStateSum_vec finite_faces_flatPlane hflat.1, hp c hc] at h2
    exact h2.symm
  have h1 : x = 1 := by rw [← hp 1 (one_pow 2)]; simp
  have h3 := hq 1 (one_pow 2)
  have h4 := hq (-1) neg_one_sq
  have h5 := vertexEdgeFactor_neg isListed_flatPlane (k := k)
    (θ := Iso.refl (𝟭 (FGModuleCat.{u} k))) (V := SimpleClass.out) (ε := ε)
    (col := fun _ => (fgModuleCatSimpleClassUnique k).default) fun _ => 1
  rw [h5, mul_neg, h3, h1] at h4
  exact h0 (by linear_combination -h4)

end StatementNotions.ShadowCircles

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
