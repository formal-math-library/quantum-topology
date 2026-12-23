/-
Erasing an edge between two ordinary 2-cells, on the state spaces of extended surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.NetTransfer

/-!
# The states of an extended surface and the erasure of an edge

For an edge between two different ordinary 2-cells of an extended surface, the contraction of the
two vertices along the edge, weighted by the root of the dimension of its colour, is an
isomorphism of the state spaces that intertwines the cylinder operators, for discs of any
colours and in every characteristic. The other 2-cells keep their vertices.

* `TuraevViro.Excision.discEraseVertex`: the vertices with the edge erased.
* `TuraevViro.Excision.eraseEdgeState`, `TuraevViro.Excision.eraseEdgeState_tprod`: the
  isomorphism and its value on the vertices of a labelling.
* `TuraevViro.Excision.eraseEdgeState_comp_cylinder`, `map_range_cylinder_eraseEdgeState`: it
  intertwines the cylinder operators and so carries the one range onto the other.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

universe w v u t

noncomputable section

namespace TuraevViro.Excision

open ShortProofs.TuraevViroExtended

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

omit [Preadditive C] in
/-- The word of an ordinary 2-cell is the word of its sides. -/
theorem discWord_of_eq_none {y : Option (Center C)} (h : y = none) (W : C) : discWord y W = W := by
  subst h
  rfl

/-- The vertex colours of the ordinary 2-cells, and zero in the discs. -/
def discHollow {W : F → C} (Y : F → Option (Center C)) (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (W f))
    (f : F) : 𝟙_ C ⟶ W f :=
  open Classical in
  if h : Y f = none then ψ f ≫ eqToHom (discWord_of_eq_none h _) else 0

/-- The vertex colours with the edge erased: the two vertices at the edge are contracted, the
other vertices are kept. -/
def discEraseVertex (hc : EraseCompatible M M' ι d o o' base base')
    {Y' : F' → Option (Center C)} (hY : Y' (hc.1.faceMap (M.face d)) = none) (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ discWord (Y' (hc.1.faceMap f))
      (listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f)))) (f' : F') :
    𝟙_ C ⟶ discWord (Y' f')
      (listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f'))) :=
  open Classical in
  if hx : ι (base' f') = (M.rot⁻¹ * M.flip) d then
    eraseVertex hc Q ev (discHollow (fun f => Y' (hc.1.faceMap f)) ψ) f' ≫
      eqToHom (discWord_of_eq_none (by rw [hc.eq_faceMap_of_new f' hx, hY]) _).symm
  else
    ψ (M.face (ι (base' f'))) ≫
      eqToHom (by rw [hc.faceMap_face_base' f', hc.listObj_old Q f' hx])

/-- Morphisms of the colours of the discs pass through the erasure of an edge. -/
theorem discEraseVertex_comp_discWordMap (hc : EraseCompatible M M' ι d o o' base base')
    {Y₁ Y₂ : F' → Option (Center C)} (h₁ : Y₁ (hc.1.faceMap (M.face d)) = none)
    (h₂ : Y₂ (hc.1.faceMap (M.face d)) = none) (g : ∀ f', DiscHom (Y₁ f') (Y₂ f'))
    (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ discWord (Y₁ (hc.1.faceMap f))
      (listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f)))) (f' : F') :
    discEraseVertex hc h₂ Q ev (fun f => ψ f ≫ discWordMap (g (hc.1.faceMap f)) _) f' =
      discEraseVertex hc h₁ Q ev ψ f' ≫ discWordMap (g f') _ := by
  have hnone : ∀ {y₁ y₂ : Option (Center C)} (γ : DiscHom y₁ y₂) (e₁ : y₁ = none)
      (e₂ : y₂ = none) (W : C), discWordMap γ W =
        eqToHom (discWord_of_eq_none e₁ W) ≫ eqToHom (discWord_of_eq_none e₂ W).symm := by
    intro y₁ y₂ γ e₁ e₂ W
    subst e₁ e₂
    exact ((Category.id_comp _).trans (eqToHom_refl _ rfl)).symm
  by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
  · have hf₁ : Y₁ f' = none := by rw [hc.eq_faceMap_of_new f' hx, h₁]
    have hf₂ : Y₂ f' = none := by rw [hc.eq_faceMap_of_new f' hx, h₂]
    have hd₁ : Y₁ (hc.1.faceMap (M.face (M.flip d))) = none := by rw [hc.faceMap_face_flip, h₁]
    have hd₂ : Y₂ (hc.1.faceMap (M.face (M.flip d))) = none := by rw [hc.faceMap_face_flip, h₂]
    simp only [discEraseVertex, dif_pos hx]
    rw [eraseVertex_congr_of_new hc Q ev
        (χ₂ := discHollow (fun f => Y₁ (hc.1.faceMap f)) ψ) ?_ ?_ hx, hnone (g f') hf₁ hf₂]
    · simp
    · simp only [discHollow, dif_pos h₁, dif_pos h₂, hnone _ h₁ h₂, Category.assoc, eqToHom_trans]
    · simp only [discHollow, dif_pos hd₁, dif_pos hd₂, hnone _ hd₁ hd₂, Category.assoc,
        eqToHom_trans]
  · simp only [discEraseVertex, dif_neg hx, Category.assoc]
    have key : ∀ {a b : F'} (h : a = b) {W W₂ : C} (hW : W = W₂)
        (e₁ : discWord (Y₁ a) W = discWord (Y₁ b) W₂)
        (e₂ : discWord (Y₂ a) W = discWord (Y₂ b) W₂),
        discWordMap (g a) W ≫ eqToHom e₂ = eqToHom e₁ ≫ discWordMap (g b) W₂ := by
      intro a b h W W₂ hW e₁ e₂
      subst h hW
      simp
    rw [key (hc.faceMap_face_base' f') (hc.listObj_old Q f' hx).symm]

end Vertex

section Adjunct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [Preadditive C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The string-net vertices of the erased vertex colours are the erased string-net vertices. -/
theorem discAdjunct_discEraseVertex (hc : EraseCompatible M M' ι d o o' base base')
    {Y' : F' → Option (DrinfeldCenter C)} (hY : Y' (hc.1.faceMap (M.face d)) = none)
    (hYd : (Y' (hc.1.faceMap (M.face d))).map (fun Z => (Zᘁ : DrinfeldCenter C)) = none)
    (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ discWord ((Y' (hc.1.faceMap f)).map fun Z => (Zᘁ : DrinfeldCenter C))
      (listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f)))) (f' : F') :
    discAdjunct (Y' f') (discEraseVertex hc
        (Y' := fun g => (Y' g).map fun Z => (Zᘁ : DrinfeldCenter C)) hYd Q ev ψ f') =
      extendedEraseVertex hc hY Q ev (fun f => discAdjunct (Y' (hc.1.faceMap f)) (ψ f)) f' := by
  have hnone : ∀ (y : Option (DrinfeldCenter C)) (hy : y = none) {W : C} (χ : 𝟙_ C ⟶ W)
      (e : W = discWord (y.map fun Z => (Zᘁ : DrinfeldCenter C)) W),
      discAdjunct y (χ ≫ eqToHom e) = eqToHom (discSource_eq_unit hy) ≫ χ := by
    intro y hy W χ e
    subst hy
    exact ((congrArg (χ ≫ ·) (eqToHom_refl _ e)).trans (Category.comp_id χ)).trans
      (Category.id_comp χ).symm
  have hhollow : ∀ f, discHollow (fun f => (Y' (hc.1.faceMap f)).map fun Z =>
        (Zᘁ : DrinfeldCenter C)) ψ f =
      hollowVertex (fun f => Y' (hc.1.faceMap f))
        (fun f => discAdjunct (Y' (hc.1.faceMap f)) (ψ f)) f := by
    intro f
    have key : ∀ (y : Option (DrinfeldCenter C)) (hy : y = none) {W : C}
        (χ : 𝟙_ C ⟶ discWord (y.map fun Z => (Zᘁ : DrinfeldCenter C)) W)
        (e : discWord (y.map fun Z => (Zᘁ : DrinfeldCenter C)) W = W),
        χ ≫ eqToHom e = eqToHom (discSource_eq_unit hy).symm ≫ discAdjunct y χ := by
      intro y hy W χ e
      subst hy
      exact ((congrArg (χ ≫ ·) (eqToHom_refl _ e)).trans (Category.comp_id χ)).trans
        (Category.id_comp _).symm
    have hiff : (Y' (hc.1.faceMap f)).map (fun Z => (Zᘁ : DrinfeldCenter C)) = none ↔
        Y' (hc.1.faceMap f) = none := Option.map_eq_none_iff
    by_cases hf : Y' (hc.1.faceMap f) = none
    · refine (dif_pos (hiff.2 hf)).trans (Eq.trans ?_ (dif_pos hf).symm)
      exact key _ hf _ _
    · refine (dif_neg (hiff.not.2 hf)).trans ?_
      unfold hollowVertex
      rw [dif_neg]
      exact hf
  by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
  · simp only [discEraseVertex, extendedEraseVertex, dif_pos hx]
    rw [hnone _ (by rw [hc.eq_faceMap_of_new f' hx, hY])]
    exact congrArg (eqToHom _ ≫ ·) (eraseVertex_congr_of_new hc Q ev (hhollow _) (hhollow _) hx)
  · simp only [discEraseVertex, extendedEraseVertex, dif_neg hx]
    have key : ∀ {a b : F'} (h : a = b) {W W₂ : C} (hW : W = W₂)
        (χ : 𝟙_ C ⟶ discWord ((Y' a).map fun Z => (Zᘁ : DrinfeldCenter C)) W)
        (e : discWord ((Y' a).map fun Z => (Zᘁ : DrinfeldCenter C)) W =
          discWord ((Y' b).map fun Z => (Zᘁ : DrinfeldCenter C)) W₂)
        (e₁ : discSource (Y' b) = discSource (Y' a)),
        discAdjunct (Y' b) (χ ≫ eqToHom e) =
          eqToHom e₁ ≫ discAdjunct (Y' a) χ ≫ eqToHom hW := by
      intro a b h W W₂ hW χ e e₁
      subst h hW
      simp
    exact key (hc.faceMap_face_base' f') (hc.listObj_old Q f' hx).symm _ _ _

end Adjunct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- Every colour is the right dual of its left dual up to isomorphism of the centre. -/
theorem exists_discHom_rightDual_leftDual (y : Option (DrinfeldCenter C)) :
    ∃ (g : DiscHom y ((y.map fun Z => (ᘁZ : DrinfeldCenter C)).map
          fun Z => (Zᘁ : DrinfeldCenter C)))
      (g' : DiscHom ((y.map fun Z => (ᘁZ : DrinfeldCenter C)).map
          fun Z => (Zᘁ : DrinfeldCenter C)) y),
      (∀ W, discWordMap g W ≫ discWordMap g' W = 𝟙 _) ∧
        ∀ W, discWordMap g' W ≫ discWordMap g W = 𝟙 _ := by
  refine exists_discHom_inverse ?_
  have h := rel_map_leftDual_map_rightDual y
  rcases y with _ | y
  · exact Or.inl ⟨rfl, rfl⟩
  · cases h with
    | some he => exact Or.inr ⟨y, _, rfl, rfl, he⟩

/-- The left duals of the colours, in the centre. -/
abbrev leftDualColours {F : Type t} (Y : F → Option (Center C)) : F → Option (DrinfeldCenter C) :=
  fun f => (show Option (DrinfeldCenter C) from Y f).map fun Z => (ᘁZ : DrinfeldCenter C)

section Colours

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))

omit [IsSpherical C] in
/-- The states with discs coloured `Y` as states with discs coloured by duals. -/
def dualColourEquiv :
    extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base
      (fun f => (leftDualColours Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) :=
  LinearEquiv.ofLinearMap
    (extendedStateSpaceMap k M o base fun f => (exists_discHom_rightDual_leftDual (Y f)).choose)
    (extendedStateSpaceMap k M o base fun f =>
      (exists_discHom_rightDual_leftDual (Y f)).choose_spec.choose)
    (extendedStateSpaceMap_comp_eq_id k M o base _ _ fun f =>
      (exists_discHom_rightDual_leftDual (Y f)).choose_spec.choose_spec.2)
    (extendedStateSpaceMap_comp_eq_id k M o base _ _ fun f =>
      (exists_discHom_rightDual_leftDual (Y f)).choose_spec.choose_spec.1)

/-- The change of colours intertwines the cylinder operators. -/
theorem dualColourEquiv_comp_cylinder
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    (dualColourEquiv k M o base Y).toLinearMap ∘ₗ cylinderOperator k M o base Y r =
      cylinderOperator k M o base
          (fun f => (leftDualColours Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) r ∘ₗ
        (dualColourEquiv k M o base Y).toLinearMap :=
  extendedStateSpaceMap_comp_cylinder k M o base _ r

omit [IsSpherical C] in
omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- The change of colours on the vertices of a labelling. -/
theorem dualColourEquiv_tprod (l : E → SimpleClass C)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)) :
    dualColourEquiv k M o base Y (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
      discLabelIncl k M o base (fun f => (leftDualColours Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
        l (PiTensorProduct.tprod k fun f =>
          ψ f ≫ discWordMap (exists_discHom_rightDual_leftDual (Y f)).choose _) := by
  refine (extendedStateSpaceMap_discLabelIncl k M o base _ l _).trans ?_
  rw [discWordMapTensor, PiTensorProduct.map_tprod]
  rfl

end Colours

section Erase

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (hc : EraseCompatible M M' ι d o o' base base') (Y' : F' → Option (Center C))
  (hY : Y' (hc.1.faceMap (M.face d)) = none)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
include hY in
/-- The new 2-cell stays ordinary when the colours are replaced by left duals. -/
theorem leftDualColours_faceMap_face : leftDualColours Y' (hc.1.faceMap (M.face d)) = none := by
  simp only [leftDualColours, hY]
  rfl

/-- The erasure of an edge between two ordinary 2-cells, on the state spaces. -/
def eraseEdgeState :
    extendedStateSpace k C M o ⟨base, hc.face_base⟩ (fun f => Y' (hc.1.faceMap f)) ≃ₗ[k]
      extendedStateSpace k C M' o' ⟨base', hc.2.2.2.2.1⟩ Y' :=
  (dualColourEquiv k M o ⟨base, hc.face_base⟩ fun f => Y' (hc.1.faceMap f)).trans <|
    (netTransfer k r (base := ⟨base, hc.face_base⟩) (base' := ⟨base', hc.2.2.2.2.1⟩)
      (eraseEdgeNetEquiv k hc (leftDualColours_faceMap_face hc Y' hY))).trans
      (dualColourEquiv k M' o' ⟨base', hc.2.2.2.2.1⟩ Y').symm

/-- **The erasure of an edge intertwines the cylinder operators**, in every characteristic. -/
theorem eraseEdgeState_comp_cylinder :
    (eraseEdgeState k hc Y' hY r).toLinearMap ∘ₗ cylinderOperator k M o ⟨base, hc.face_base⟩
        (fun f => Y' (hc.1.faceMap f)) r =
      cylinderOperator k M' o' ⟨base', hc.2.2.2.2.1⟩ Y' r ∘ₗ
        (eraseEdgeState k hc Y' hY r).toLinearMap := by
  have h1 := dualColourEquiv_comp_cylinder k M o ⟨base, hc.face_base⟩
    (fun f => Y' (hc.1.faceMap f)) r
  have h2 := netTransfer_comp_cylinder k r (base := ⟨base, hc.face_base⟩)
    (base' := ⟨base', hc.2.2.2.2.1⟩)
    (eraseEdgeNetEquiv k hc (leftDualColours_faceMap_face hc Y' hY)) hc.1.vertEquiv
    (eraseEdgeNetEquiv_comp_loops k hc (leftDualColours_faceMap_face hc Y' hY))
  have h3 := dualColourEquiv_comp_cylinder k M' o' ⟨base', hc.2.2.2.2.1⟩ Y' r
  refine LinearMap.ext fun x => (dualColourEquiv k M' o' ⟨base', hc.2.2.2.2.1⟩ Y').injective ?_
  have e3 := LinearMap.congr_fun h3 (eraseEdgeState k hc Y' hY r x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e3 ⊢
  rw [e3]
  unfold eraseEdgeState
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact (congrArg _ (LinearMap.congr_fun h1 x)).trans (LinearMap.congr_fun h2 _)

/-- The erasure of an edge carries the space of the one decomposition onto that of the other. -/
theorem map_range_cylinder_eraseEdgeState :
    (LinearMap.range (cylinderOperator k M o ⟨base, hc.face_base⟩
        (fun f => Y' (hc.1.faceMap f)) r)).map (eraseEdgeState k hc Y' hY r).toLinearMap =
      LinearMap.range (cylinderOperator k M' o' ⟨base', hc.2.2.2.2.1⟩ Y' r) := by
  rw [← LinearMap.range_comp, eraseEdgeState_comp_cylinder, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top]

omit [IsSpherical C] in
/-- The contraction of states with discs coloured by duals, on the vertices of a labelling. -/
theorem netTransfer_eraseEdge_tprod {W : F' → Option (DrinfeldCenter C)}
    (hW : W (hc.1.faceMap (M.face d)) = none)
    (hWd : (W (hc.1.faceMap (M.face d))).map (fun Z => (Zᘁ : DrinfeldCenter C)) = none)
    (l : E → SimpleClass C)
    (φ : ∀ f, 𝟙_ C ⟶ discWord ((W (hc.1.faceMap f)).map fun Z => (Zᘁ : DrinfeldCenter C))
      (boundaryWord M o base (fun e => (l e).out) f)) :
    netTransfer k r (base := ⟨base, hc.face_base⟩) (base' := ⟨base', hc.2.2.2.2.1⟩)
        (eraseEdgeNetEquiv k hc hW)
        (discLabelIncl k M o ⟨base, hc.face_base⟩ (fun f => (W (hc.1.faceMap f)).map fun Z =>
          (Zᘁ : DrinfeldCenter C)) l (PiTensorProduct.tprod k φ)) =
      r.1 (l (M.edge d)) • discLabelIncl k M' o' ⟨base', hc.2.2.2.2.1⟩
        (fun f => (W f).map fun Z => (Zᘁ : DrinfeldCenter C)) (fun e => l (hc.1.edgeMap e))
        (PiTensorProduct.tprod k
          (discEraseVertex hc (Y' := fun f => (W f).map fun Z => (Zᘁ : DrinfeldCenter C)) hWd
            (fun b e => signed b (l e).out) (legPairing o (fun e => (l e).out) d) φ)) := by
  apply (graphMapEquiv k M' o' ⟨base', hc.2.2.2.2.1⟩ W r).injective
  rw [graphMapEquiv_apply, weightedMap_netTransfer, map_smul, graphMapEquiv_apply,
    extendedWeightedDualGraphMap_discLabelIncl, extendedWeightedDualGraphMap_discLabelIncl,
    map_smul, smul_smul, hc.1.mul_finprod_edgeMap fun e => r.1 (l e), discGraphClass_tprod,
    discGraphClass_tprod]
  refine congrArg (_ • ·) ((extendedEraseEdgeNet_mk k hc hW _ _).trans ?_)
  congr 1
  funext f'
  exact (discAdjunct_discEraseVertex hc hW hWd (fun b e => signed b (l e).out)
    (legPairing o (fun e => (l e).out) d) φ f').symm

omit [IsSpherical C] in
/-- **The value on the vertices of a labelling**: the two vertices at the edge are contracted,
with the root of the dimension of the colour of the edge, the others are kept. -/
theorem eraseEdgeState_tprod (l : E → SimpleClass C)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y' (hc.1.faceMap f))
      (boundaryWord M o base (fun e => (l e).out) f)) :
    eraseEdgeState k hc Y' hY r (discLabelIncl k M o ⟨base, hc.face_base⟩
        (fun f => Y' (hc.1.faceMap f)) l (PiTensorProduct.tprod k ψ)) =
      r.1 (l (M.edge d)) • discLabelIncl k M' o' ⟨base', hc.2.2.2.2.1⟩ Y'
        (fun e => l (hc.1.edgeMap e)) (PiTensorProduct.tprod k
          (discEraseVertex hc hY (fun b e => signed b (l e).out)
            (legPairing o (fun e => (l e).out) d) ψ)) := by
  have hW := leftDualColours_faceMap_face hc Y' hY
  have hWd : (leftDualColours Y' (hc.1.faceMap (M.face d))).map
      (fun Z => (Zᘁ : DrinfeldCenter C)) = none := by rw [hW]; rfl
  apply (dualColourEquiv k M' o' ⟨base', hc.2.2.2.2.1⟩ Y').injective
  rw [eraseEdgeState, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, dualColourEquiv_tprod, map_smul, dualColourEquiv_tprod]
  refine (netTransfer_eraseEdge_tprod k hc r hW hWd l _).trans ?_
  congr 3
  funext f'
  exact discEraseVertex_comp_discWordMap hc hY hWd
    (fun f => (exists_discHom_rightDual_leftDual (Y' f)).choose) (fun b e => signed b (l e).out)
    (legPairing o (fun e => (l e).out) d) ψ f'

end Erase

end TuraevViro.Excision
