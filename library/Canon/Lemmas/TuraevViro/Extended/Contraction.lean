/-
The cylinder over an extended surface as the state sum of its prisms and tubes.
-/
import Canon.Lemmas.StringNet.ExtendedCylinderDualPair
import Canon.Lemmas.TuraevViro.Extended.FacePairing
import Canon.Lemmas.TuraevViro.Extended.VerticalPairing
import Canon.TuraevViro.Extended.LabelledCylinder

/-!
# The cylinder as the state sum of its prisms and tubes

The cylinder over an extended surface has a prism over every 2-cell outside the embedded discs and a
tube over every disc.  The vector of such a 3-cell is given by the values of the graph dual to its
boundary.  The vectors of the 3-cells, contracted along the vertical 2-cells, give the labelled
cylinder, and the sum over the labels, with the weights of the state sum, gives the operator of the
cylinder.

## Main results

* `TuraevViro.Cylinder.labelledCylinder_tprod_eq_contraction`: the labelled cylinder is the
  contraction of the vectors of its 3-cells.
* `TuraevViro.Cylinder.cylinderOperator_tprod_eq_stateSum`: the operator of the cylinder is the
  state sum.
-/

universe w v u t

namespace TuraevViro.Cylinder

open CategoryTheory hiding SimpleClass
open MonoidalCategory PivotalCategoryB StringDiagram Autonomous TensorCat StringNet
open scoped TensorProduct DirectSum

open Classical in
/-- A map between direct sums that is given by a sum of maps of the summands. -/
private theorem smul_toModule_lof {k Λ σ : Type*} [Field k] [Finite Λ] [Finite σ]
    {H : Λ → Type*} [∀ l, AddCommGroup (H l)] [∀ l, Module k (H l)] (c : k) (a : Λ → Λ → σ → k)
    (G : ∀ l l', σ → H l →ₗ[k] H l') (l : Λ) (x : H l) :
    (c • (DirectSum.toModule k Λ (⨁ l, H l) fun l =>
        ∑ᶠ l', ∑ᶠ i, a l l' i • (DirectSum.lof k Λ H l' ∘ₗ G l l' i) : (⨁ l, H l) →ₗ[k] ⨁ l, H l))
          (DirectSum.lof k Λ H l x) =
      c • ∑ᶠ l', ∑ᶠ i, a l l' i • DirectSum.lof k Λ H l' (G l l' i x) := by
  let _ : Fintype Λ := Fintype.ofFinite _
  let _ : Fintype σ := Fintype.ofFinite _
  rw [LinearMap.smul_apply, DirectSum.toModule_lof]
  simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply]

private theorem discMap_comp {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    ∀ (y : Option (Center C)) {W W' W'' : C} (g : W ⟶ W') (h : W' ⟶ W''),
      discMap y g ≫ discMap y h = discMap y (g ≫ h)
  | none, _, _, _, _, _ => rfl
  | some y, _, _, _, g, h => (whiskerLeft_comp y.1 g h).symm

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSphericalFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- **The labelled cylinder is the contraction of its prisms and tubes.**  Let the vectors `v e i`
be dual bases of the spaces of the two sides of the vertical 2-cell over the edge `e`, for every
`e`, and let `φ f` be the vectors at the bottom.  A choice `s` of an element of every basis gives a
vector `z s f` of the 3-cell over `f`: its pairings with the vectors `ψ` are the values of the graph
dual to the boundary of the 3-cell, with `φ f` at the bottom, `ψ` at the top and the chosen vectors
on the vertical 2-cells.  The sum of the products of these vectors is the image of the product of
the `φ f`. -/
theorem labelledCylinder_tprod_eq_contraction [Fintype E] [DecidableEq E]
    (Y : F → Option (Center C)) (X : E → C) (a : V → C) (X' : E → C)
    {ι : E → Type*} [∀ e, Fintype (ι e)]
    (v : ∀ e, ι e → ∀ d, VertexSpace (verticalEnds M o X a X' d))
    (hv : ∀ d, o.1 d = true →
      (∀ x, ∑ i, reshetikhinTuraevWithArcs k
        (verticalGraph M o X a X' d x (v (M.edge d) i (M.flip d))) • v (M.edge d) i d = x) ∧
      ∀ y, ∑ i, reshetikhinTuraevWithArcs k
        (verticalGraph M o X a X' d (v (M.edge d) i d) y) • v (M.edge d) i (M.flip d) = y)
    (φ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 X f)) :
    ∃ z : (∀ e, ι e) → ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 X' f),
      (∀ s f x, x = z s f ↔ ∀ ψ,
        reshetikhinTuraevWithArcs k (faceGraph _ (x ≫ (discWordIso M o X' _ (Y f)).hom) ψ) =
          reshetikhinTuraevWithArcs k (dualGraph M o X a X' (Y f) (base.1 f)
            (φ f ≫ (discWordIso M o X _ (Y f)).hom) (fun d => v (M.edge d) (s (M.edge d)) d) ψ)) ∧
      labelledCylinder k M o base Y X a X' (⨂ₜ[k] f, φ f) = ∑ s, ⨂ₜ[k] f, z s f := by
  obtain ⟨b, b', hb, hs⟩ := exists_isDualPair_of_verticalPairing k M o X a X' v hv
  refine ⟨fun s f => discCornerVertex o base.1 a X f (Y f) (φ f) ≫ discMap (Y f) (listMap (fun d =>
    signedMap (o.1 d) (b (M.edge d) (s (M.edge d))) (b' (M.edge d) (s (M.edge d))))
      (walk M (base.1 f))), fun s f x => ?_, ?_⟩
  · refine (eq_iff_faceGraph k (discWordIso M o X' _ (Y f)) x _).trans
      (forall_congr' fun ψ => iff_of_eq (congrArg (_ = ·) ?_))
    refine Eq.trans ?_ (reshetikhinTuraevWithArcs_closeBy k _ _ ψ).symm
    rw [denote_openDualGraph]
    refine congrArg (fun t => reshetikhinTuraevWithArcs k (faceGraph _ (t ≫ _) ψ)) ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (discMap_comp (Y f) _ _).trans (congrArg (discMap (Y f)) ?_)
    refine (listMap_comp _ _ _).symm.trans (congrArg (fun g => listMap g (walk M (base.1 f))) ?_)
    exact funext fun d => (hs d (s (M.edge d))).symm
  · change discProject k M o base.1 Y (loopColour o a X) X'
      (discLoopsTensor k M o base.1 Y a X (PiTensorProduct.tprod k φ)) = _
    rw [discProject_eq_sum k M o base.1 base.2 Y _ _ b b' hb, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [discLoopsTensor, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
    rfl

/-- **The operator of the cylinder is the state sum of its prisms and tubes**: the sum over the
labels `l'` of the edges at the top and `κ` of the vertical edges, with the weights `(dim C)⁻¹` of a
vertex, the dimension of `κ x` and the square roots `r` of the dimensions for the edges of the
boundary, of the contractions of the vectors of the 3-cells. -/
theorem cylinderOperator_tprod_eq_stateSum [Fintype E] [DecidableEq E]
    (Y : F → Option (Center C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (l : E → SimpleClass C) {ι : (E → SimpleClass C) → (V → SimpleClass C) → E → Type*}
    [∀ l' κ e, Fintype (ι l' κ e)]
    (v : ∀ l' κ e, ι l' κ e → ∀ d, VertexSpace
      (verticalEnds M o (fun e => (l e).out) (fun x => (κ x).out) (fun e => (l' e).out) d))
    (hv : ∀ l' κ d, o.1 d = true →
      (∀ x, ∑ i, reshetikhinTuraevWithArcs k (verticalGraph M o _ _ _ d x
        (v l' κ (M.edge d) i (M.flip d))) • v l' κ (M.edge d) i d = x) ∧
      ∀ y, ∑ i, reshetikhinTuraevWithArcs k (verticalGraph M o _ _ _ d
        (v l' κ (M.edge d) i d) y) • v l' κ (M.edge d) i (M.flip d) = y)
    (φ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)) :
    ∃ z : ∀ l' κ, (∀ e, ι l' κ e) →
        ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l' e).out) f),
      (∀ l' κ s f x, x = z l' κ s f ↔ ∀ ψ,
        reshetikhinTuraevWithArcs k (faceGraph _ (x ≫ (discWordIso M o _ _ (Y f)).hom) ψ) =
          reshetikhinTuraevWithArcs k (dualGraph M o _ _ _ (Y f) (base.1 f)
            (φ f ≫ (discWordIso M o _ _ (Y f)).hom)
            (fun d => v l' κ (M.edge d) (s (M.edge d)) d) ψ)) ∧
      cylinderOperator k M o base Y r (discLabelIncl k M o base Y l (⨂ₜ[k] f, φ f)) =
        (∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
          ∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
            ((∏ᶠ x, scalarDim k (κ x).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
              ∑ s, discLabelIncl k M o base Y l' (⨂ₜ[k] f, z l' κ s f) := by
  have : Finite V := Finite.of_surjective M.vert M.vert_surjective
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  choose z hz h using fun l' κ => labelledCylinder_tprod_eq_contraction k M o base Y
    (fun e => (l e).out) (fun x => (κ x).out) (fun e => (l' e).out) (v l' κ) (hv l' κ) φ
  refine ⟨z, hz, (smul_toModule_lof
    (H := fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base Y fun e => (l e).out)
    ((∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V)
    (fun l l' (κ : V → SimpleClass C) =>
      (∏ᶠ x, scalarDim k (κ x).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e))
    (fun l l' κ => labelledCylinder k M o base Y (fun e => (l e).out) (fun x => (κ x).out)
      fun e => (l' e).out) l _).trans (congrArg (_ • ·)
        (finsum_congr fun l' => finsum_congr fun κ => congrArg (_ • ·) ?_))⟩
  exact (congrArg _ (h l' κ)).trans (map_sum _ _ _)

end TuraevViro.Cylinder
