/-
The state spaces of two isomorphic cell decompositions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Operator
import Canon.Lemmas.StringNet.ExtendedColourMap

/-!
# States along an isomorphism of cell decompositions

A cell embedding that is bijective on vertices, edges and 2-cells carries the states of the one
decomposition to those of the other, the operator of the cylinder and the maps of morphisms of
colours included.

## Main definitions

* `ShortProofs.TuraevViro.CellEmbedding.IsIso`: the embedding is bijective on the cells.
* `ShortProofs.TuraevViro.CellEmbedding.pushState`: the isomorphism of the state spaces.

## Main results

* `ShortProofs.TuraevViro.CellEmbedding.pushState_comp_cylinder`: the operators correspond.
* `ShortProofs.TuraevViro.CellEmbedding.pushState_comp_map`: so do morphisms of colours.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViro.CellEmbedding

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat
open scoped TensorProduct

variable {D₁ V₁ E₁ F₁ D V E F : Type t} [Finite D₁] [Finite D]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {ι : CellEmbedding M₁ o₁ base₁.1 M o base.1}

/-- The embedding is bijective on vertices, edges and 2-cells. -/
structure IsIso (ι : CellEmbedding M₁ o₁ base₁.1 M o base.1) : Prop where
  vert : Function.Bijective ι.vert
  edge : Function.Bijective ι.edge
  face : Function.Bijective ι.face

variable (h : IsIso ι) (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]

section Tensor

variable {X₁ X₁' : E₁ → C} {X X' : E → C} (hX : ∀ e, X₁ e = X (ι.edge e))
  (hX' : ∀ e, X₁' e = X' (ι.edge e)) {Y₁ Y₁' : F₁ → Option (Center C)}
  {Y Y' : F → Option (Center C)} (hY : ∀ f, Y₁ f = Y (ι.face f))
  (hY' : ∀ f, Y₁' f = Y' (ι.face f))

/-- The vectors on the 2-cells as vectors on their images. -/
def cellTensor :
    (⨂[k] f, (𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁.1 X₁ f))) ≃ₗ[k]
      ⨂[k] f, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 X f)) :=
  (PiTensorProduct.congr fun f => LinearEquiv.ofBijective (ι.factorMap hX hY k f)
      (ι.bijective_factorMap hX hY k f)).trans
    (PiTensorProduct.reindex k
      (fun f => (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 X f)))
      (Equiv.ofBijective _ h.face).symm).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- A pure tensor goes to the pure tensor of the images of its factors. -/
theorem cellTensor_tprod (x₁ : ∀ f, 𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁.1 X₁ f))
    (x : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 X f))
    (hx : ∀ f, x (ι.face f) = ι.factorMap hX hY k f (x₁ f)) :
    cellTensor h k hX hY (PiTensorProduct.tprod k x₁) = PiTensorProduct.tprod k x := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  refine (PiTensorProduct.congr_tprod _ _).trans ((congrArg _ (funext fun f => ?_)).trans
    (PiTensorProduct.reindex_tprod (R := k) (Equiv.ofBijective _ h.face).symm x).symm)
  exact (hx f).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- Maps of the factors that correspond give maps of the tensor products that correspond. -/
theorem map_cellTensor
    (u : ∀ f, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 X f)) →ₗ[k]
      (𝟙_ C ⟶ discWord (Y' f) (boundaryWord M o base.1 X' f)))
    (u₁ : ∀ f, (𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁.1 X₁ f)) →ₗ[k]
      (𝟙_ C ⟶ discWord (Y₁' f) (boundaryWord M₁ o₁ base₁.1 X₁' f)))
    (hu : ∀ f x, u (ι.face f) (ι.factorMap hX hY k f x) = ι.factorMap hX' hY' k f (u₁ f x))
    (y : ⨂[k] f, (𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁.1 X₁ f))) :
    PiTensorProduct.map u (cellTensor h k hX hY y) =
      cellTensor h k hX' hY' (PiTensorProduct.map u₁ y) := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod s x₁ =>
    obtain ⟨x, hx⟩ : ∃ x : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 X f),
        ∀ f, x (ι.face f) = ι.factorMap hX hY k f (x₁ f) := by
      let e := Equiv.piCongrLeft (fun f => 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 X f))
        (Equiv.ofBijective _ h.face)
      exact ⟨e fun f => ι.factorMap hX hY k f (x₁ f),
        fun f => Equiv.piCongrLeft_apply_apply _ _ _ f⟩
    simp only [map_smul, cellTensor_tprod h k hX hY x₁ x hx, PiTensorProduct.map_tprod]
    congr 1
    exact (cellTensor_tprod h k hX' hY' _ _ fun f => (congrArg _ (hx f)).trans (hu f _)).symm
  | add y y' hy hy' => simp only [map_add, hy, hy']

/-- The prisms and the tubes correspond. -/
theorem discLoopsTensor_cellTensor {a₁ : V₁ → C} {a : V → C} (ha : ∀ v, a₁ v = a (ι.vert v))
    (y : ⨂[k] f, (𝟙_ C ⟶ discWord ((Y ∘ ι.face) f) (boundaryWord M₁ o₁ base₁.1 X₁ f))) :
    discLoopsTensor k M o base.1 Y a X (cellTensor h k hX (fun _ => rfl) y) =
      cellTensor h k (ι.loopColour_eq hX ha) (fun _ => rfl)
        (discLoopsTensor k M₁ o₁ base₁.1 (Y ∘ ι.face) a₁ X₁ y) :=
  map_cellTensor h k _ _ _ _ _ _
    (fun f ψ => factorMap_discCornerVertex k hX (fun _ => rfl) ha f ψ) y

end Tensor

section States

variable {Y₁ Y₁' : F₁ → Option (Center C)} {Y Y' : F → Option (Center C)}
  (hY : ∀ f, Y₁ f = Y (ι.face f)) (hY' : ∀ f, Y₁' f = Y' (ι.face f))

/-- A labelling of the edges read on their images. -/
def pushLabel (S : Type*) : (E₁ → S) ≃ (E → S) :=
  (Equiv.ofBijective _ h.edge).arrowCongr (Equiv.refl S)

/-- The labelling of the image of an edge is that of the edge. -/
theorem pushLabel_edge {S : Type*} (l : E₁ → S) (e : E₁) : pushLabel h S l (ι.edge e) = l e :=
  congrFun ((pushLabel h S).symm_apply_apply l) e

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The states of the one decomposition as states of the other, with their values. -/
theorem exists_pushState :
    ∃ T : extendedStateSpace k C M₁ o₁ base₁ Y₁ ≃ₗ[k] extendedStateSpace k C M o base Y,
      ∀ l x, T (discLabelIncl k M₁ o₁ base₁ Y₁ l x) =
        discLabelIncl k M o base Y (pushLabel h _ l)
          (cellTensor h k (fun e => congrArg (fun i : SimpleClass C => i.out)
            (pushLabel_edge h l e).symm) hY x) := by
  classical
  exact DirectSum.exists_linearEquiv_lof
    (fun l : E₁ → SimpleClass C =>
      ⨂[k] f, (𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁.1 (fun e => (l e).out) f)))
    (fun l : E → SimpleClass C =>
      ⨂[k] f, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)))
    (pushLabel h (SimpleClass C)) fun l => cellTensor h k
      (fun e => congrArg (fun i : SimpleClass C => i.out) (pushLabel_edge h l e).symm) hY

/-- The states of the one decomposition as states of the other. -/
def pushState : extendedStateSpace k C M₁ o₁ base₁ Y₁ ≃ₗ[k] extendedStateSpace k C M o base Y :=
  (exists_pushState h k hY).choose

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The states of a labelling go to those of the same labelling. -/
theorem pushState_incl {l₁ : E₁ → SimpleClass C} {l : E → SimpleClass C}
    (hl : ∀ e, l₁ e = l (ι.edge e))
    (x : ⨂[k] f, (𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁.1 (fun e => (l₁ e).out) f))) :
    pushState h k hY (discLabelIncl k M₁ o₁ base₁ Y₁ l₁ x) =
      discLabelIncl k M o base Y l
        (cellTensor h k (fun e => congrArg (fun i : SimpleClass C => i.out) (hl e)) hY x) := by
  obtain rfl : pushLabel h _ l₁ = l := funext fun e => by
    obtain ⟨e, rfl⟩ := h.edge.2 e
    exact (pushLabel_edge h l₁ e).trans (hl e)
  exact (exists_pushState h k hY).choose_spec l₁ x

variable [IsAlgClosed k] [IsSpherical C] [IsFusion k C]

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- **Morphisms of colours correspond.** -/
theorem pushState_comp_map (g₁ : ∀ f, DiscHom (Y₁ f) (Y₁' f)) (g : ∀ f, DiscHom (Y f) (Y' f))
    (hg : ∀ f W, discWordMap (g₁ f) W ≫ eqToHom (congrArg (fun y => discWord y W) (hY' f)) =
      eqToHom (congrArg (fun y => discWord y W) (hY f)) ≫ discWordMap (g (ι.face f)) W) :
    (pushState h k hY').toLinearMap ∘ₗ extendedStateSpaceMap k M₁ o₁ base₁ g₁ =
      extendedStateSpaceMap k M o base g ∘ₗ (pushState h k hY).toLinearMap := by
  refine discLabelIncl_hom_ext k M₁ o₁ base₁ Y₁ fun l x => ?_
  have hl := fun e => (pushLabel_edge h l e).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [extendedStateSpaceMap_discLabelIncl, pushState_incl h k hY' hl,
    pushState_incl h k hY hl, extendedStateSpaceMap_discLabelIncl]
  refine congrArg _ ?_
  unfold discWordMapTensor
  refine (map_cellTensor h k _ _ hY hY' _ _ (fun f ψ => ?_) x).symm
  have key : ∀ {W₀ W : C} (hW : W₀ = W),
      discWordMap (g₁ f) W₀ ≫ eqToHom (congrArg₂ discWord (hY' f) hW) =
        eqToHom (congrArg₂ discWord (hY f) hW) ≫ discWordMap (g (ι.face f)) W := by
    rintro W₀ W rfl
    exact hg f W₀
  exact (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·)
    (key (ι.boundaryWord_eq (fun e => congrArg (fun i : SimpleClass C => i.out) (hl e)) f)).symm
      ).trans (Category.assoc _ _ _).symm)

variable (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- **The operators of the cylinders correspond.** -/
theorem pushState_comp_cylinder :
    (pushState h k hY).toLinearMap ∘ₗ _root_.TuraevViro.cylinderOperator k M₁ o₁ base₁ Y₁ r =
      _root_.TuraevViro.cylinderOperator k M o base Y r ∘ₗ (pushState h k hY).toLinearMap := by
  classical
  obtain rfl : Y₁ = Y ∘ ι.face := funext hY
  let _ : Fintype (SimpleClass C) :=
    @Fintype.ofFinite _ (SimpleClass.finite_of_isFiniteAbelian k C)
  let _ : Fintype E := @Fintype.ofFinite _ (Finite.of_surjective M.edge M.edge_surjective)
  let _ : Fintype V := @Fintype.ofFinite _ (Finite.of_surjective M.vert M.vert_surjective)
  let _ : Fintype E₁ := @Fintype.ofFinite _ (Finite.of_surjective M₁.edge M₁.edge_surjective)
  let _ : Fintype V₁ := @Fintype.ofFinite _ (Finite.of_surjective M₁.vert M₁.vert_surjective)
  refine discLabelIncl_hom_ext k M₁ o₁ base₁ _ fun l x => ?_
  set L := pushLabel h (SimpleClass C) l with hL
  have hl : ∀ e, l e = L (ι.edge e) := fun e => (pushLabel_edge h l e).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [pushState_incl h k hY hl, cylinderOperator_incl, cylinderOperator_incl]
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, map_smul, map_sum,
    ← Fintype.sum_prod_type']
  rw [Nat.card_congr (Equiv.ofBijective _ h.vert)]
  refine congrArg _ (Fintype.sum_equiv ((pushLabel h (SimpleClass C)).prodCongr
    ((Equiv.ofBijective _ h.vert).arrowCongr (Equiv.refl _))) _ _ fun p => ?_)
  obtain ⟨l', κ⟩ := p
  set L' := pushLabel h (SimpleClass C) l'
  set K := (Equiv.ofBijective _ h.vert).arrowCongr (Equiv.refl (SimpleClass C)) κ
  have hl' : ∀ e, l' e = L' (ι.edge e) := fun e => (pushLabel_edge h l' e).symm
  have hκ : ∀ v, κ v = K (ι.vert v) := fun v =>
    (congrArg κ ((Equiv.ofBijective _ h.vert).symm_apply_apply v)).symm
  have ha : ∀ v, (κ v).out = (K (ι.vert v)).out := fun v =>
    congrArg (fun i : SimpleClass C => i.out) (hκ v)
  have hx : ∀ e, (l e).out = (L (ι.edge e)).out := fun e =>
    congrArg (fun i : SimpleClass C => i.out) (hl e)
  have hx' : ∀ e, (l' e).out = (L' (ι.edge e)).out := fun e =>
    congrArg (fun i : SimpleClass C => i.out) (hl' e)
  refine congrArg₂ (fun (c : k) (z : extendedStateSpace k C M o base Y) => c • z) ?_ ?_
  · refine congrArg₂ (· * ·) ?_ ?_
    · refine Fintype.prod_equiv (Equiv.ofBijective _ h.vert) _ _ fun v => ?_
      exact congrArg (fun i : SimpleClass C => PivotalCategoryB.scalarDim k i.out) (hκ v)
    · refine Fintype.prod_equiv (Equiv.ofBijective _ h.edge) _ _ fun e => ?_
      exact congrArg₂ (fun i i' => r.1 i * r.1 i') (hl e) (hl' e)
  · show pushState h k _ (discLabelIncl k M₁ o₁ base₁ _ l' _) = discLabelIncl k M o base Y L' _
    rw [pushState_incl h k _ hl']
    refine congrArg _ ?_
    refine Eq.trans ?_ (congrArg (discProject k M o base.1 Y _ _)
      (discLoopsTensor_cellTensor h k hx ha x).symm)
    generalize discLoopsTensor k M₁ o₁ base₁.1 (Y ∘ ι.face) _ _ x = y
    have key : ∀ {Z₁ Z₁' : E₁ → C} {Z Z' : E → C} (hZ : ∀ e, Z₁ e = Z (ι.edge e))
        (hZ' : ∀ e, Z₁' e = Z' (ι.edge e))
        (y : ⨂[k] f, (𝟙_ C ⟶ discWord ((Y ∘ ι.face) f) (boundaryWord M₁ o₁ base₁.1 Z₁ f))),
        cellTensor h k hZ' (fun _ => rfl)
            (discProject k M₁ o₁ base₁.1 (Y ∘ ι.face) Z₁ Z₁' y) =
          discProject k M o base.1 Y Z Z' (cellTensor h k hZ (fun _ => rfl) y) := by
      intro Z₁ Z₁' Z Z' hZ hZ' y
      obtain rfl : Z₁ = Z ∘ ι.edge := funext hZ
      obtain rfl : Z₁' = Z' ∘ ι.edge := funext hZ'
      simp only [discProject, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum]
      refine Fintype.sum_equiv (Equiv.piCongrLeft
        (fun e => Fin (Module.finrank k (Z e ⟶ Z' e))) (Equiv.ofBijective _ h.edge)) _ _
        fun α => ?_
      set β := Equiv.piCongrLeft
        (fun e => Fin (Module.finrank k (Z e ⟶ Z' e))) (Equiv.ofBijective _ h.edge) α
      have hα : α = fun e => β (ι.edge e) := funext fun e =>
        (Equiv.piCongrLeft_apply_apply (fun e => Fin (Module.finrank k (Z e ⟶ Z' e)))
          (Equiv.ofBijective _ h.edge) α e).symm
      rw [hα]
      exact (map_cellTensor h k _ _ _ _ _ _ (fun f ψ => factorMap_discMap k β f ψ) y).symm
    exact key _ hx' y

end States

end ShortProofs.TuraevViro.CellEmbedding
