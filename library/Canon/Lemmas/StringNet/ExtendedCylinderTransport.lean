import Canon.Lemmas.StringNet.ExtendedCylinder

/-!
# The cylinder operator of an extended surface and isomorphic colours of the discs

The colours of the embedded discs of an extended surface are objects of the Drinfeld centre. A
morphism of the centre between two colours of a disc acts on the vertex colours of the disc by
composition on the leg to the marked point. Because a morphism of the centre commutes with the
half-braidings, this commutes with the tubes of the cylinder over the discs, and it commutes
with the vertical 2-cells, which do not touch the leg. Hence isomorphic colours have isomorphic
state spaces, by an isomorphism that carries the cylinder operator of the one to that of the
other.

## Main definitions and results

* `StringNet.discRecolour`: the action of a family of morphisms of the centre on the word of a
  2-cell.
* `StringNet.discDressWord_comp_discRecolour`, `StringNet.discCornerVertex_comp_discRecolour`:
  it commutes with a strand laid around the vertex and with the loops around the vertices.
* `StringNet.exists_linearEquiv_comp_cylinderOperator_map`,
  `StringNet.exists_linearEquiv_comp_cylinderOperator_of_rel`: isomorphic colours of
  the discs give state spaces with conjugate cylinder operators.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

section Recolour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The action on the word of a 2-cell of a family of morphisms `η y : y ⟶ Φ y` of the
Drinfeld centre: for an embedded disc coloured by `y` the morphism under `η y` on the leg to
the marked point, and the identity for an ordinary 2-cell. -/
def discRecolour (Φ : Center C → Center C) (η : ∀ y, y ⟶ Φ y) :
    ∀ (y : Option (Center C)) (W : C), discWord y W ⟶ discWord (y.map Φ) W
  | none, W => 𝟙 W
  | some y, W => (η y).f ▷ W

/-- The action of a family of morphisms of the centre on the word of a 2-cell commutes with the
morphisms that act on the sides of the 2-cell. -/
theorem discMap_comp_discRecolour (Φ : Center C → Center C) (η : ∀ y, y ⟶ Φ y) :
    ∀ (y : Option (Center C)) {W W' : C} (g : W ⟶ W'),
      discMap y g ≫ discRecolour Φ η y W' = discRecolour Φ η y W ≫ discMap (y.map Φ) g
  | none, _, _, g => (Category.comp_id g).trans (Category.id_comp g).symm
  | some y, _, _, g => whisker_exchange (η y).f g

/-- A strand `P` that crosses a leg `H` by the inverse of `c` and is carried through the other
legs by `t` commutes with a morphism `g` of the leg that commutes with the crossings. -/
theorem crossing_comp_whiskerRight {H H' : C} (g : H ⟶ H') {P W W' P' : C}
    (c : H ⊗ P ≅ P ⊗ H) (c' : H' ⊗ P ≅ P ⊗ H') (hg : g ▷ P ≫ c'.hom = c.hom ≫ P ◁ g)
    (t : P ⊗ W ⟶ W' ⊗ P') :
    (α_ P H W).inv ≫ c.inv ▷ W ≫ (α_ H P W).hom ≫ H ◁ t ≫ (α_ H W' P').inv ≫ (g ▷ W') ▷ P' =
      P ◁ g ▷ W ≫ (α_ P H' W).inv ≫ c'.inv ▷ W ≫ (α_ H' P W).hom ≫ H' ◁ t ≫
        (α_ H' W' P').inv := by
  have hg' : c.inv ≫ g ▷ P = P ◁ g ≫ c'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hg
  rw [← associator_inv_naturality_left, whisker_exchange_assoc,
    ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, hg',
    comp_whiskerRight_assoc, ← associator_inv_naturality_middle_assoc]

/-- A vertex `ψ` with a first leg `H` inside a strand that crosses this leg by the inverse of
`c`, is carried through the other legs by `t` and is closed around the vertex: a morphism `g`
of the leg that commutes with the crossings may be applied before or after the strand is laid
around the vertex. -/
theorem loop_crossing_comp_whiskerRight {H H' : C} (g : H ⟶ H') {P Q W W' P' : C}
    (c : H ⊗ P ≅ P ⊗ H) (c' : H' ⊗ P ≅ P ⊗ H') (hg : g ▷ P ≫ c'.hom = c.hom ≫ P ◁ g)
    (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P' ⊗ Q ⟶ 𝟙_ C) (t : P ⊗ W ⟶ W' ⊗ P') (ψ : 𝟙_ C ⟶ H ⊗ W) :
    (cl ≫ ((ρ_ P).inv ≫ P ◁ ψ ≫ (α_ P H W).inv ≫ c.inv ▷ W ≫ (α_ H P W).hom ≫ H ◁ t ≫
          (α_ H W' P').inv) ▷ Q ≫
        (α_ (H ⊗ W') P' Q).hom ≫ (H ⊗ W') ◁ ev ≫ (ρ_ (H ⊗ W')).hom) ≫ g ▷ W' =
      cl ≫ ((ρ_ P).inv ≫ P ◁ (ψ ≫ g ▷ W) ≫ (α_ P H' W).inv ≫ c'.inv ▷ W ≫
          (α_ H' P W).hom ≫ H' ◁ t ≫ (α_ H' W' P').inv) ▷ Q ≫
        (α_ (H' ⊗ W') P' Q).hom ≫ (H' ⊗ W') ◁ ev ≫ (ρ_ (H' ⊗ W')).hom := by
  have h := crossing_comp_whiskerRight g c c' hg t
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc,
    ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc]
  simp only [Category.assoc, whiskerLeft_comp]
  rw [h]

/-- The vertex of a 2-cell dressed by strands between its legs commutes with the action of a
family of morphisms of the centre on the word of the 2-cell: the strand that crosses the leg
of an embedded disc passes the morphism on the leg. -/
theorem discDressWord_comp_discRecolour {ι : Type t} {A P S : ι → C} (s : ι → ι)
    (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (n : ℕ) (i : ι) {Q : C} (cl : 𝟙_ C ⟶ P i ⊗ Q)
    (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C) (Φ : Center C → Center C) (η : ∀ y, y ⟶ Φ y) :
    ∀ (y : Option (Center C)) (ψ : 𝟙_ C ⟶ discWord y (listObj A (List.iterate s i n))),
      discDressWord s κ n i cl ev y ψ ≫ discRecolour Φ η y _ =
        discDressWord s κ n i cl ev (y.map Φ) (ψ ≫ discRecolour Φ η y _)
  | none, ψ => (Category.comp_id _).trans (congrArg _ (Category.comp_id ψ).symm)
  | some y, ψ =>
      loop_crossing_comp_whiskerRight (η y).f (y.2.β (P i)) ((Φ y).2.β (P i)) ((η y).comm (P i))
        cl ev (thread (A := A) s κ n i) ψ

/-- The isomorphism between the words of a 2-cell given by a family of isomorphisms
`η y : y ≅ Φ y` of the Drinfeld centre. -/
def discRecolourIso (Φ : Center C → Center C) (η : ∀ y, y ≅ Φ y) :
    ∀ (y : Option (Center C)) (W : C), discWord y W ≅ discWord (y.map Φ) W
  | none, W => Iso.refl W
  | some y, W =>
    { hom := (η y).hom.f ▷ W
      inv := (η y).inv.f ▷ W
      hom_inv_id :=
        have h : (η y).hom.f ≫ (η y).inv.f = 𝟙 y.1 := by
          rw [← Center.comp_f, Iso.hom_inv_id, Center.id_f]
        (comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ W) h).trans (id_whiskerRight _ _))
      inv_hom_id :=
        have h : (η y).inv.f ≫ (η y).hom.f = 𝟙 (Φ y).1 := by
          rw [← Center.comp_f, Iso.inv_hom_id, Center.id_f]
        (comp_whiskerRight _ _ _).symm.trans
          ((congrArg (· ▷ W) h).trans (id_whiskerRight _ _)) }

/-- The isomorphism between the words of a 2-cell given by a family of isomorphisms of the
centre is the action of the family. -/
theorem discRecolourIso_hom (Φ : Center C → Center C) (η : ∀ y, y ≅ Φ y) :
    ∀ (y : Option (Center C)) (W : C),
      (discRecolourIso Φ η y W).hom = discRecolour Φ (fun y => (η y).hom) y W
  | none, _ => rfl
  | some _, _ => rfl

end Recolour

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The vertex colour of a 2-cell with loops around the vertices commutes with the action of a
family of morphisms of the centre on the word of the 2-cell. -/
theorem discCornerVertex_comp_discRecolour (a : V → C) (X : E → C) (f : F)
    (Φ : Center C → Center C) (η : ∀ y, y ⟶ Φ y) (y : Option (Center C))
    (ψ : 𝟙_ C ⟶ discWord y (boundaryWord M o base X f)) :
    discCornerVertex o base a X f y ψ ≫ discRecolour Φ η y _ =
      discCornerVertex o base a X f (y.map Φ) (ψ ≫ discRecolour Φ η y _) := by
  unfold discCornerVertex
  rw [Category.assoc, discMap_comp_discRecolour, ← Category.assoc]
  exact congrArg (· ≫ _) (discDressWord_comp_discRecolour _ _ _ _ _ _ Φ η y ψ)

end Vertex

section Tensor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D) (Φ : F → Center C → Center C) (η : ∀ f y, y ≅ Φ f y)
  (Y : F → Option (Center C))

/-- The action of isomorphisms of the centre between the colours of the embedded discs, on the
tensor product over the 2-cells of the spaces of vertex colours. -/
noncomputable def discRecolourEquiv (X : E → C) :
    (⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f))) ≃ₗ[k]
      ⨂[k] f : F, (𝟙_ C ⟶ discWord ((Y f).map (Φ f)) (boundaryWord M o base X f)) :=
  PiTensorProduct.congr fun f =>
    Linear.homCongr k (Iso.refl (𝟙_ C)) (discRecolourIso (Φ f) (η f) (Y f) _)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The action of isomorphisms of the centre on a pure tensor of vertex colours. -/
theorem discRecolourEquiv_tprod (X : E → C)
    (x : ∀ f : F, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f)) :
    discRecolourEquiv (k := k) o base Φ η Y X (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k fun f =>
        x f ≫ discRecolour (Φ f) (fun y => (η f y).hom) (Y f) _ := by
  rw [discRecolourEquiv, PiTensorProduct.congr_tprod]
  congr 1
  funext f
  rw [Linear.homCongr_apply, Iso.refl_inv, Category.id_comp, discRecolourIso_hom]

/-- The prisms and the tubes of the cylinder commute with the action of isomorphisms of the
centre between the colours of the embedded discs. -/
theorem discRecolourEquiv_discLoopsTensor (a : V → C) (X : E → C)
    (y : ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f))) :
    discRecolourEquiv o base Φ η Y (loopColour o a X) (discLoopsTensor k M o base Y a X y) =
      discLoopsTensor k M o base (fun f => (Y f).map (Φ f)) a X
        (discRecolourEquiv o base Φ η Y X y) := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod s x =>
    simp only [map_smul, discLoopsTensor, PiTensorProduct.map_tprod, discRecolourEquiv_tprod,
      LinearMap.coe_mk, AddHom.coe_mk]
    congr 2
    funext f
    exact discCornerVertex_comp_discRecolour o base a X f (Φ f) (fun y => (η f y).hom) (Y f)
      (x f)
  | add x y hx hy => simp only [map_add, hx, hy]

end Tensor

section Project

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Φ : F → Center C → Center C) (η : ∀ f y, y ≅ Φ f y)
  (Y : F → Option (Center C))

/-- The vertical 2-cells of the cylinder commute with the action of isomorphisms of the centre
between the colours of the embedded discs. -/
theorem discRecolourEquiv_discProject (X X' : E → C)
    (y : ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f))) :
    discRecolourEquiv o base Φ η Y X' (discProject k M o base Y X X' y) =
      discProject k M o base (fun f => (Y f).map (Φ f)) X X'
        (discRecolourEquiv o base Φ η Y X y) := by
  classical
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  let _ : Fintype E := Fintype.ofFinite E
  unfold discProject
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  induction y using PiTensorProduct.induction_on with
  | smul_tprod s x =>
    simp only [map_smul, PiTensorProduct.map_tprod, discRecolourEquiv_tprod,
      Linear.rightComp_apply]
    congr 2
    funext f
    rw [Category.assoc, Category.assoc, discMap_comp_discRecolour]
  | add x y hx hy => simp only [map_add, hx, hy]

end Project

section Incl

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Φ : F → Center C → Center C)
  (η : ∀ f y, y ≅ Φ f y) (Y : F → Option (Center C))

omit [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsSpherical C] [IsFusion k C] in
/-- Isomorphisms of the centre between the colours of the embedded discs give an isomorphism
of the state spaces, which on the summand of every labelling is the action of the isomorphisms
on the vertex colours. -/
theorem exists_discRecolour_linearEquiv :
    ∃ T : extendedStateSpace k C M o base Y ≃ₗ[k]
        extendedStateSpace k C M o base fun f => (Y f).map (Φ f),
      ∀ (l : E → SimpleClass C)
        (y : ⨂[k] f : F, (𝟙_ C ⟶
          discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))),
        T (discLabelIncl k M o base Y l y) =
          discLabelIncl k M o base (fun f => (Y f).map (Φ f)) l
            (discRecolourEquiv o base.1 Φ η Y (fun e => (l e).out) y) := by
  classical
  exact DirectSum.exists_linearEquiv_lof
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base Y fun e => (l e).out)
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base
      (fun f => (Y f).map (Φ f)) fun e => (l e).out) (Equiv.refl _)
    fun l => discRecolourEquiv o base.1 Φ η Y fun e => (l e).out

include η in
/-- **The cylinder operator does not depend on the colours of the discs up to isomorphism.**
Isomorphisms `η f y : y ≅ Φ f y` of the Drinfeld centre between the colours of the embedded
discs give an isomorphism of the state spaces of the extended surface that carries the cylinder
operator for the colours `Y` to the cylinder operator for the colours `Φ f (Y f)`. -/
theorem exists_linearEquiv_comp_cylinderOperator_map
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    ∃ T : extendedStateSpace k C M o base Y ≃ₗ[k]
        extendedStateSpace k C M o base fun f => (Y f).map (Φ f),
      T.toLinearMap ∘ₗ TuraevViro.cylinderOperator k M o base Y r =
        TuraevViro.cylinderOperator k M o base (fun f => (Y f).map (Φ f)) r ∘ₗ T.toLinearMap := by
  classical
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨T, hT⟩ := exists_discRecolour_linearEquiv k M o base Φ η Y
  refine ⟨T, discLabelIncl_hom_ext k M o base _ fun l y => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hT,
    cylinderOperator_discLabelIncl, cylinderOperator_discLabelIncl, map_smul]
  congr 1
  simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun κ _ => ?_
  rw [hT, discRecolourEquiv_discProject, discRecolourEquiv_discLoopsTensor]

/-- **Isomorphic colours of the discs give conjugate cylinder operators.** Two colourings of
an extended surface that have embedded discs at the same 2-cells, with colours that are
isomorphic in the Drinfeld centre, have isomorphic state spaces, by an isomorphism that carries
the cylinder operator of the one to the cylinder operator of the other. -/
theorem exists_linearEquiv_comp_cylinderOperator_of_rel {Y Y' : F → Option (Center C)}
    (h : ∀ f, Option.Rel (fun y y' => Nonempty (y ≅ y')) (Y f) (Y' f))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    ∃ T : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base Y',
      T.toLinearMap ∘ₗ TuraevViro.cylinderOperator k M o base Y r =
        TuraevViro.cylinderOperator k M o base Y' r ∘ₗ T.toLinearMap := by
  classical
  have key : ∀ a b : Option (Center C), Option.Rel (fun y y' => Nonempty (y ≅ y')) a b →
      ∃ Φ : Center C → Center C, (∀ y, Nonempty (y ≅ Φ y)) ∧ b = a.map Φ := by
    intro a b hab
    cases hab with
    | @some y y' he =>
      refine ⟨fun z => if z = y then y' else z, fun z => ?_, ?_⟩
      · by_cases hz : z = y
        · subst hz
          exact (congrArg (fun w => Nonempty (z ≅ w)) (if_pos rfl)).mpr he
        · exact (congrArg (fun w => Nonempty (z ≅ w)) (if_neg hz)).mpr ⟨Iso.refl z⟩
      · exact congrArg some (if_pos rfl).symm
    | none => exact ⟨id, fun y => ⟨Iso.refl y⟩, rfl⟩
  choose Φ η hΦ using fun f => key (Y f) (Y' f) (h f)
  obtain rfl : Y' = fun f => (Y f).map (Φ f) := funext hΦ
  exact exists_linearEquiv_comp_cylinderOperator_map k M o base Φ
    (fun f y => (η f y).some) Y r

end Incl

end StringNet
