/-
The vector of a labelled triangulated 3-manifold in terms of states.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Value
import Canon.Lemmas.TuraevViro.Simplicial.InnerTriangles
import Canon.Lemmas.TuraevViro.Simplicial.StateVertices

/-!
# The vector of a labelled triangulated 3-manifold in terms of states

The tetrahedra of a labelled triangulated 3-manifold have vectors in the products of the state
spaces of their triangles, which are contracted along the triangles inside.  In the bases of the
states the contraction is the sum over the states inside of the products of the partition functions.

## Main definitions

* `PreAbstractSimplicialComplex.stateEquiv`: the states inside and on the boundary are the states.

## Main results

* `TuraevViro.CombinatorialThreeManifold.sidePairing_eq_sum_modelBasis`: the pairing of the two
  sides of an inner triangle.
* `PreAbstractSimplicialComplex.dualDistrib_labelledInvariant_cellManifold`: the vector in terms of
  states.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet PivotalCategoryB StateSum
open TuraevViro
open ShortProofs.TuraevViroExtended (tracePairing_modelDualBasis)
open scoped TensorProduct

namespace TuraevViro.CombinatorialThreeManifold

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)
  (X : M.toCellGluing.MEdge → C)

/-- **The pairing of the two sides of an inner triangle** is the sum over the states. -/
theorem sidePairing_eq_sum_modelBasis {i : Σ p, M.Face p} (h : M.partner b i ≠ i)
    {p q r : {X : C // IsSimpleObject k X}}
    (hl : faceLetters (M.sphere (M.partner b i).1) (o.onCell _) (M.cellLabel X _) (b.1 _).1
      (M.partner b i).2 = [(true, p.1), (true, r.1), (false, q.1)])
    {x : _ → M.outerColours o b X i}
    (hx : ∀ a, HEq (x a) (turnOutgoing k p.1 q.1 r.1 (modelBasis k p q r a)))
    {y : _ → M.outerColours o b X (M.partner b i)}
    (hy : ∀ a, HEq (y a) (turnMerging k p.1 q.1 r.1 (modelDualBasis k p q r a))) (u v) :
    M.sidePairing o b X k i h u v =
      ∑ a, M.coFaceColours k o b X i.1 i.2 (x a) u * M.coFaceColours k o b X _ _ (y a) v := by
  have hW : boundaryWord (M.sphere (M.partner b i).1) (o.onCell _) (b.1 _).1 (M.cellLabel X _)
      (M.partner b i).2 = (p.1 ⊗ r.1 ⊗ (q.1ᘁ : C) ⊗ 𝟙_ C : C) := by
    rw [boundaryWord_eq_letters, hl]
    rfl
  obtain ⟨g, hg⟩ := (bijective_turnOutgoing k p.1 q.1 r.1).2 (v ≫ eqToHom hW)
  have hv : HEq v (turnOutgoing k p.1 q.1 r.1 g) := hg ▸ (comp_eqToHom_heq _ _).symm
  have hc : ∀ a, M.coFaceColours k o b X _ _ (y a) v = (modelBasis k p q r).repr g a := fun a => by
    refine (faceDuality_turnMerging k hl (hy a) hv).trans
      (Eq.trans ?_ (tracePairing_modelDualBasis k p q r g a))
    rw [sphericalTrace_eq_scalarTraceForm]
    rfl
  have hW' := hW.symm.trans (M.partnerWord_eq o b X h)
  let T := Linear.rightComp k (𝟙_ C) (eqToHom hW') ∘ₗ turnOutgoing k p.1 q.1 r.1
  have hs : v ≫ eqToHom (M.partnerWord_eq o b X h) =
      ∑ a, M.coFaceColours k o b X _ _ (y a) v • x a := by
    refine Eq.trans (eq_of_heq ((comp_eqToHom_heq _ _).trans
      (hv.trans (comp_eqToHom_heq _ _).symm)) : _ = T g) ?_
    refine (congrArg T ((modelBasis k p q r).sum_repr g).symm).trans ((map_sum T _ _).trans ?_)
    refine Finset.sum_congr rfl fun a _ => (map_smul T _ _).trans (congrArg₂ (· • ·) (hc a).symm ?_)
    exact eq_of_heq ((comp_eqToHom_heq _ _).trans (hx a).symm)
  refine (congrArg (fun z => M.coFaceColours k o b X i.1 i.2 z u) hs).trans ?_
  refine (congrArg (fun z => z u) (map_sum (M.coFaceColours k o b X i.1 i.2) _ _)).trans ?_
  refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
  exact (congrArg (fun z => z u) (map_smul (M.coFaceColours k o b X i.1 i.2) _ _)).trans
    (mul_comm _ _)

end TuraevViro.CombinatorialThreeManifold

namespace PreAbstractSimplicialComplex

variable {m : ℕ} {K : PreAbstractSimplicialComplex (Fin m)} {P : Set (Fin 4 → Fin m)}
  {hP : K.IsOrientation P} (hL : ∀ v, ((cellGluing hP).IsBoundaryVertex v →
    (cellGluing hP).twiceLinkEulerChar v = 2) ∧ (¬ (cellGluing hP).IsBoundaryVertex v →
    (cellGluing hP).twiceLinkEulerChar v = 4)) {c : K.OrdTriangle → Fin m}
  (hc : ∀ t, c t ∈ t.verts)
  (hK : ∀ t : K.OrdTriangle, ∃ σ : K.OrdTetrahedron, t.verts ⊆ σ.verts)
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (l : K.OrdEdge → SimpleClass C)

/-- The labels of the edges of the manifold. -/
abbrev cellColours (e : (cellManifold hL).toCellGluing.MEdge) : C :=
  (l (cellEdge hP e)).out

variable {U : Type} (e : U ≃ (cellManifold hL).BoundaryFace) {T : U → K.OrdTriangle}
  (hT : ∀ u, faceTriangle hL (e u).1 = T u)

include hK hT in
/-- The triangles of the complex are those inside, each on its chosen side, and the free ones. -/
theorem bijective_sumElim_faceTriangle_of_equiv :
    Function.Bijective (Sum.elim (fun i : (splitSides hL hc).chosen => faceTriangle hL i.1) T) := by
  convert (bijective_sumElim_faceTriangle hL hc hK).comp
    ((Equiv.refl (splitSides hL hc).chosen).sumCongr e).bijective using 1
  ext1 x
  rcases x with i | u
  exacts [rfl, (hT u).symm]

/-- States on the chosen sides and on the free triangles are states of the complex. -/
def stateEquiv : ((∀ i : (splitSides hL hc).chosen, DiscClosure.State k l (faceTriangle hL i.1)) ×
    ∀ u, DiscClosure.State k l (T u)) ≃ ∀ t, DiscClosure.State k l t :=
  (Equiv.sumPiEquivProdPi fun x => DiscClosure.State k l
      (Equiv.ofBijective _ (bijective_sumElim_faceTriangle_of_equiv hL hc hK e hT) x)).symm.trans
    (Equiv.piCongrLeft (DiscClosure.State k l)
      (Equiv.ofBijective _ (bijective_sumElim_faceTriangle_of_equiv hL hc hK e hT)))

/-- The state on a chosen side. -/
theorem stateEquiv_chosen (s) (i : (splitSides hL hc).chosen) :
    stateEquiv hL hc hK k l e hT s (faceTriangle hL i.1) = s.1 i :=
  Equiv.piCongrLeft_apply_apply (DiscClosure.State k l)
    (Equiv.ofBijective _ (bijective_sumElim_faceTriangle_of_equiv hL hc hK e hT)) _ (.inl i)

/-- The state on a free triangle. -/
theorem stateEquiv_free (s) (u : U) : stateEquiv hL hc hK k l e hT s (T u) = s.2 u :=
  Equiv.piCongrLeft_apply_apply (DiscClosure.State k l)
    (Equiv.ofBijective _ (bijective_sumElim_faceTriangle_of_equiv hL hc hK e hT)) _ (.inr u)

variable [CharZero k]

open Classical in
/-- **The vector of a labelled triangulated 3-manifold**, paired with the vertices of states on the
boundary, is the sum over the states inside of the products of the partition functions. -/
theorem dualDistrib_labelledInvariant_cellManifold [Fintype K.OrdTetrahedron]
    [Fintype (splitSides hL hc).chosen]
    (hlast : ∀ i : (splitSides hL hc).chosen, c (faceTriangle hL i.1) = (faceTriangle hL i.1).1.2.2)
    (s : ∀ u, DiscClosure.State k l (T u))
    (h : ∀ f : (cellManifold hL).BoundaryFace, faceTriangle hL f.1 = T (e.symm f)) :
    PiTensorProduct.dualDistrib (⨂ₜ[k] f : (cellManifold hL).BoundaryFace,
        (cellManifold hL).coFaceColours k (cellOrientation hL) (cellFirstSides hL hc)
          (cellColours hL l) f.1.1 f.1.2 (stateVertex P k l hc (h f) (s (e.symm f))))
      ((cellManifold hL).labelledInvariant k (cellOrientation hL) (cellFirstSides hL hc)
        (cellColours hL l)) =
      ∑ a, ∏ σ, (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Pᶜ
        (fun e => label k (l e)) (stateEquiv hL hc hK k l e hT (a, s)) σ := by
  let _ : Fintype (cellManifold hL).Cell := ‹Fintype K.OrdTetrahedron›
  have hE := stateEquiv_chosen hL hc hK k l e hT
  have ht := faceTriangle_partner hL hc
  refine ((cellManifold hL).dualDistrib_labelledInvariant k (cellOrientation hL)
    (cellFirstSides hL hc) (cellColours hL l) (splitSides hL hc)
    (fun i a => stateVertex P k l hc rfl a) (fun i a => stateVertex P k l hc (ht i.1) a) ?_ _
    (fun a i => stateVertex P k l hc rfl (stateEquiv hL hc hK k l e hT (a, s) (faceTriangle hL i)))
    ?_ ?_ ?_).trans ?_
  · intro i u v
    have hi := (splitSides hL hc).partner_ne i.1 i.2
    have hs := mt (isSplit_partner hL hc hi).1 (not_not_intro i.2.2)
    refine (cellManifold hL).sidePairing_eq_sum_modelBasis k (cellOrientation hL)
      (cellFirstSides hL hc) (cellColours hL l) hi (p := label k (l (faceTriangle hL i.1).edge0))
      (q := label k (l (faceTriangle hL i.1).edge1)) (r := label k (l (faceTriangle hL i.1).edge2))
      ?_ (heq_stateVertex_of_isSplit hc rfl (hlast i) i.2.2)
      (heq_stateVertex_of_not_isSplit hc (ht i.1) (hlast i) hs) u v
    exact (faceLetters_inner hc (fun e => (l e).out) (ht i.1) (p := False) ((hlast i).trans
      (if_neg not_false).symm) (iff_of_false hs not_false)).trans (if_neg not_false)
  · exact fun a f => (stateVertex_apply hc (h f) _).symm.trans
      (congrArg _ (stateEquiv_free hL hc hK k l e hT (a, s) (e.symm f)))
  · exact fun a i => congrArg _ (hE (a, s) i)
  · exact fun a i => (stateVertex_apply hc (ht i.1) _).symm.trans (congrArg _ (hE (a, s) i))
  · exact Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun σ _ =>
      graphEvaluation_stateVertex hc _ σ

end PreAbstractSimplicialComplex
