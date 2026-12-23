/-
The erasure of an edge and the change of orientation of the edges on extended surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.NetRelabel
import Canon.Lemmas.StringNet.EdgeMoveChoices
import Canon.Lemmas.StringNet.ExtendedEdgeNet
import Canon.Lemmas.StringNet.ExtendedReorient

/-!
# Erasing an edge and changing the orientation on an extended surface

Contracting along an edge between two ordinary cells commutes with reading the coloured graphs
for another orientation of the edges.

## Main results

* `extendedEraseVertex_reverseLegIso`: the new vertices.
* `extendedReorient_extendedEraseEdgeNet`: the two operations commute.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o p : Orientation M} {o' p' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y' : F' → Option (Center C)}
  (hc : EraseCompatible M M' ι d o o' base base') (hcp : EraseCompatible M M' ι d p p' base base')
  (hY : Y' (hc.1.faceMap (M.face d)) = none)

/-- **The vertices with the edge erased, read for another orientation.** -/
theorem extendedEraseVertex_reverseLegIso (X : E → C)
    (ψ : ∀ f, discSource (Y' (hc.1.faceMap f)) ⟶ boundaryWord M o base X f) (f' : F')
    (e : ∀ x, leg M' p' (reverseColour M' o' p' fun e => X (hc.1.edgeMap e)) x =
      leg M' p' (fun e => reverseColour M o p X (hcp.1.edgeMap e)) x) :
    extendedEraseVertex hcp hY (fun b g => signed b (reverseColour M o p X g))
        (legPairing p (reverseColour M o p X) d)
        (fun f => ψ f ≫ listMap (fun y => (reverseLegIso M o p X y).hom) (walk M (base f))) f' =
      extendedEraseVertex hc hY (fun b g => signed b (X g)) (legPairing o X d) ψ f' ≫
        listMap (fun x => (reverseLegIso M' o' p' (fun e => X (hc.1.edgeMap e)) x).hom ≫
          eqToHom (e x)) (walk M' (base' f')) := by
  have hg : ∀ x, ∃ (a : leg M' o' (fun e => X (hc.1.edgeMap e)) x = leg M o X (ι x))
      (b : leg M' p' (fun e => reverseColour M o p X (hcp.1.edgeMap e)) x =
        leg M p (reverseColour M o p X) (ι x)),
      ((reverseLegIso M' o' p' (fun e => X (hc.1.edgeMap e)) x).hom ≫ eqToHom (e x)) ≫ eqToHom b =
        eqToHom a ≫ (reverseLegIso M o p X (ι x)).hom := by
    intro x
    have key : ∀ (b b' c c' : Bool) (A A' : C) (t t' : Bool) (_ : b = c) (_ : b' = c')
        (_ : A = A') (_ : t = t') (h₁ : (b == b') = t) (h₂ : (c == c') = t')
        (a : signed b A = signed c A')
        (q : signed b' (cond t A (Aᘁ : C)) = signed c' (cond t' A' (A'ᘁ : C))),
        (reverseLeg b b' t h₁ A).hom ≫ eqToHom q =
          eqToHom a ≫ (reverseLeg c c' t' h₂ A').hom := by
      rintro b b' c c' A A' t t' rfl rfl rfl rfl h₁ h₂ a q
      simp
    refine ⟨leg_eraseEdge hc.1 hc.2.1 X x, leg_eraseEdge hcp.1 hcp.2.1 _ x, ?_⟩
    rw [Category.assoc, eqToHom_trans]
    exact key _ _ _ _ _ _ _ _ (hc.2.1 x) (hcp.2.1 x) (congrArg X (hc.1.edgeMap_edge x))
      ((agree_edgeMap o p o' p' hc.1 hc.2.1 hcp.2.1 _).trans
        (congrArg _ (hc.1.edgeMap_edge x))) _ _ _ _
  by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
  · simp only [extendedEraseVertex, dif_pos hx]
    rw [← eraseEdgeVertex_eq hcp, ← eraseEdgeVertex_eq hc, Category.assoc,
      show hollowVertex (fun f => Y' (hc.1.faceMap f))
          (fun f => ψ f ≫ listMap (fun y => (reverseLegIso M o p X y).hom) (walk M (base f))) =
        fun f => hollowVertex (fun f => Y' (hc.1.faceMap f)) ψ f ≫
          listMap (fun y => (reverseLegIso M o p X y).hom) (walk M (base f)) from
        funext fun f => hollowVertex_comp _ ψ _ f]
    refine congrArg (_ ≫ ·) (eraseEdgeVertex_natural hc.1 hc.2.1 hcp.2.1 hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2.2 hc.2.2.2.2.1 X _ _ _ (fun x => ?_)
      (reverseLegIso_tensor_comp_legPairing M o p X d) _ f')
    obtain ⟨a, b, h⟩ := hg x
    exact h
  · simp only [extendedEraseVertex, dif_neg hx, Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    have := listMap_eqToHom_map ι
      (fun x => (reverseLegIso M' o' p' (fun e => X (hc.1.edgeMap e)) x).hom ≫ eqToHom (e x))
      (fun y => (reverseLegIso M o p X y).hom) hg (hc.map_walk_old f' hx)
      (hc.listObj_old (fun b g => signed b (X g)) f' hx)
      (hcp.listObj_old (fun b g => signed b (reverseColour M o p X g)) f' hx)
    rw [← cancel_epi (eqToHom (hc.listObj_old (fun b g => signed b (X g)) f' hx)),
      ← reassoc_of% this]
    simp

variable (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **Contracting along an edge commutes with reading for another orientation.** -/
theorem extendedReorient_extendedEraseEdgeNet
    (z : extendedSpace k C M o base fun f => Y' (hc.1.faceMap f)) :
    extendedReorient k M' o' p' base' Y' (extendedEraseEdgeNet k hc hY z) =
      extendedEraseEdgeNet k hcp hY
        (extendedReorient k M o p base (fun f => Y' (hcp.1.faceMap f)) z) := by
  suffices key : (extendedReorient k M' o' p' base' Y').toLinearMap ∘ₗ
      extendedEraseEdgeNet k hc hY = extendedEraseEdgeNet k hcp hY ∘ₗ
        (extendedReorient k M o p base fun f => Y' (hcp.1.faceMap f)).toLinearMap from
    LinearMap.congr_fun key z
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedEraseEdgeNet_mk,
    extendedReorient_mk]
  have hX : reverseColour M' o' p' (fun e => X (hc.1.edgeMap e)) =
      fun e => reverseColour M o p X (hcp.1.edgeMap e) := funext fun e => by
    rw [reverseColour, reverseColour, agree_edgeMap o p o' p' hc.1 hc.2.1 hcp.2.1]
  refine extendedMk_eq_extendedMk_of_eqToHom k _ hX _ _ fun f e => ?_
  rw [extendedEraseVertex_reverseLegIso hc hcp hY X ψ f fun x =>
    congrArg (fun W => leg M' p' W x) hX, listMap_comp, Category.assoc]
  obtain ⟨q, hq⟩ := exists_listMap_eq_eqToHom
    (fun x => eqToHom (congrArg (fun W => leg M' p' W x) hX)) (walk M' (base' f))
    fun x _ => ⟨_, rfl⟩
  rw [hq]

end ShortProofs.TuraevViroExtended
