import Canon.Lemmas.StringNet.ExtendedCylinderCells
import Canon.Lemmas.StringNet.StateSumLoops
import Canon.Lemmas.StringNet.ExtendedStateSpace
import Canon.Lemmas.StringNet.Weights
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.Coherence

/-!
# State sums over the cylinder of an extended surface: discs coloured by the unit object

A state sum over the cylinder of an extended surface, with the tubes over the embedded discs
(`StringNet.discLoopsTensor`) and the vertical 2-cells (`StringNet.discProject`), is computed
here when every embedded disc is coloured by the unit object with a half-braiding that is a
scalar at the duals of the chosen simple objects. The leg of such a disc can be removed, and
the tube over the disc then differs from the prism over an ordinary 2-cell by the scalar of
the crossing of the loop around the marked point with the leg. So the operator becomes a state
sum over the surface without discs, with the scalars of the crossings as additional weights of
the colours of the loops, and the results on sums of this form apply.

## Main definitions

* `StringNet.unitDisc`, `StringNet.unitDiscIso`, `StringNet.unitDiscEquiv`: discs coloured by
  the unit object with a half-braiding, and the removal of their legs.
* `StringNet.IsCrossScalar`: the scalar of the crossing of a strand with the leg of a disc.
* `StringNet.discLabelIncl`: the inclusion of the summand of a labelling in the state space of
  an extended surface.

## Main statements

* `StringNet.unitDisc_apply_discLabelIncl`: a state sum over the cylinder after the removal of
  the legs of discs coloured by the unit object.
* `StringNet.apply_discLabelIncl_loopSphere_unitDisc`: on the sphere with one vertex, one edge
  and two faces such a state sum is a scalar on the summand of every labelling.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

section Unit

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A strand crosses the leg of a disc coloured by the unit object with a half-braiding that is
the scalar `c` at the strand: the crossing is `c` times the unit isomorphisms of the leg. -/
theorem crossing_unit (β : HalfBraiding (𝟙_ C)) {P W W' P' : C} (c : k)
    (hc : (β.β P).inv = c • ((ρ_ P).hom ≫ (λ_ P).inv)) (t : P ⊗ W ⟶ W' ⊗ P') :
    (α_ P (𝟙_ C) W).inv ≫ (β.β P).inv ▷ W ≫ (α_ (𝟙_ C) P W).hom ≫ 𝟙_ C ◁ t ≫
        (α_ (𝟙_ C) W' P').inv =
      c • (P ◁ (λ_ W).hom ≫ t ≫ (λ_ W').inv ▷ P') := by
  have h : (α_ P (𝟙_ C) W).inv ≫ ((ρ_ P).hom ≫ (λ_ P).inv) ▷ W ≫ (α_ (𝟙_ C) P W).hom ≫
      𝟙_ C ◁ t ≫ (α_ (𝟙_ C) W' P').inv = P ◁ (λ_ W).hom ≫ t ≫ (λ_ W').inv ▷ P' := by
    have h1 : (α_ P (𝟙_ C) W).inv ≫ ((ρ_ P).hom ≫ (λ_ P).inv) ▷ W ≫ (α_ (𝟙_ C) P W).hom =
        P ◁ (λ_ W).hom ≫ (λ_ (P ⊗ W)).inv := by monoidal
    have h2 : (λ_ (W' ⊗ P')).inv ≫ (α_ (𝟙_ C) W' P').inv = (λ_ W').inv ▷ P' := by monoidal
    rw [reassoc_of% h1, ← leftUnitor_inv_naturality_assoc, h2]
  rw [hc, ← h, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- A vertex inside a loop that crosses the leg of a disc coloured by the unit object with a
half-braiding that is the scalar `c` at the strand of the loop: after the removal of the leg it
is `c` times the vertex inside the loop. -/
theorem loop_crossing_unit (β : HalfBraiding (𝟙_ C)) {P Q W W' P' : C} (c : k)
    (hc : (β.β P).inv = c • ((ρ_ P).hom ≫ (λ_ P).inv))
    (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P' ⊗ Q ⟶ 𝟙_ C) (t : P ⊗ W ⟶ W' ⊗ P') (ψ : 𝟙_ C ⟶ 𝟙_ C ⊗ W) :
    (cl ≫ ((ρ_ P).inv ≫ P ◁ ψ ≫ (α_ P (𝟙_ C) W).inv ≫ (β.β P).inv ▷ W ≫
          (α_ (𝟙_ C) P W).hom ≫ 𝟙_ C ◁ t ≫ (α_ (𝟙_ C) W' P').inv) ▷ Q ≫
        (α_ (𝟙_ C ⊗ W') P' Q).hom ≫ (𝟙_ C ⊗ W') ◁ ev ≫ (ρ_ (𝟙_ C ⊗ W')).hom) ≫ (λ_ W').hom =
      c • (cl ≫ ((ρ_ P).inv ≫ P ◁ (ψ ≫ (λ_ W).hom) ≫ t) ▷ Q ≫ (α_ W' P' Q).hom ≫ W' ◁ ev ≫
        (ρ_ W').hom) := by
  rw [crossing_unit β c hc]
  simp only [Linear.comp_smul, Linear.smul_comp, MonoidalLinear.smul_whiskerRight,
    Category.assoc]
  congr 2
  have h : ((λ_ W').inv ▷ P') ▷ Q ≫ (α_ (𝟙_ C ⊗ W') P' Q).hom ≫ (𝟙_ C ⊗ W') ◁ ev ≫
      (ρ_ (𝟙_ C ⊗ W')).hom ≫ (λ_ W').hom = (α_ W' P' Q).hom ≫ W' ◁ ev ≫ (ρ_ W').hom := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp, h]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A morphism into a product with the unit object that is `c` times a morphism `g` after the
removal of the unit factor stays so after a morphism behind the unit factor. -/
theorem comp_whiskerLeft_comp_leftUnitor {Z W W' : C} (c : k) (f : Z ⟶ 𝟙_ C ⊗ W) (g : Z ⟶ W)
    (L : W ⟶ W') (h : f ≫ (λ_ W).hom = c • g) :
    (f ≫ 𝟙_ C ◁ L) ≫ (λ_ W').hom = c • (g ≫ L) := by
  rw [Category.assoc, leftUnitor_naturality, ← Category.assoc, h, Linear.smul_comp]

/-- The vertex of an embedded disc coloured by the unit object with a half-braiding that is the
scalar `c` at the strand that enters on the left, dressed by strands between its legs: after
the removal of the leg of the disc it is `c` times the dressed vertex of the ordinary
2-cell. -/
theorem discDressWord_unit {ι : Type t} {A P S : ι → C} (s : ι → ι)
    (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (n : ℕ) (i : ι) {Q : C} (cl : 𝟙_ C ⟶ P i ⊗ Q)
    (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C) (β : HalfBraiding (𝟙_ C)) (c : k)
    (hc : (β.β (P i)).inv = c • ((ρ_ (P i)).hom ≫ (λ_ (P i)).inv))
    (ψ : 𝟙_ C ⟶ 𝟙_ C ⊗ listObj A (List.iterate s i n)) :
    discDressWord s κ n i cl ev (some (⟨𝟙_ C, β⟩ : Center C)) ψ ≫ (λ_ _).hom =
      c • dressWord s κ n i cl ev (ψ ≫ (λ_ _).hom) :=
  loop_crossing_unit β c hc cl ev (thread s κ n i) ψ

/-- The colour of a 2-cell that is an ordinary 2-cell, or an embedded disc coloured by the unit
object with a half-braiding. -/
def unitDisc : Option (HalfBraiding (𝟙_ C)) → Option (Center C)
  | none => none
  | some β => some ⟨𝟙_ C, β⟩

/-- The removal of the leg of an embedded disc coloured by the unit object with a
half-braiding. -/
def unitDiscIso : ∀ (b : Option (HalfBraiding (𝟙_ C))) (W : C), discWord (unitDisc b) W ≅ W
  | none, W => Iso.refl W
  | some _, W => λ_ W

/-- The scalar `c` is the scalar of the crossing of the strand `P` with the leg of a 2-cell:
`1` for an ordinary 2-cell, and for an embedded disc coloured by the unit object with the
half-braiding `β` the scalar by which the inverse of `β` at `P` differs from the unit
isomorphisms. -/
def IsCrossScalar (k : Type w) [Field k] [Linear k C] :
    Option (HalfBraiding (𝟙_ C)) → C → k → Prop
  | none, _, c => c = 1
  | some β, P, c => (β.β P).inv = c • ((ρ_ P).hom ≫ (λ_ P).inv)

variable (k) in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The half-braiding of the unit object of the Drinfeld centre is the unit isomorphisms: the
scalar of every crossing with the leg of a disc coloured by it is `1`. -/
theorem isCrossScalar_tensorUnit (P : C) : IsCrossScalar k (some (𝟙_ (Center C)).2) P 1 :=
  (one_smul k ((ρ_ P).hom ≫ (λ_ P).inv)).symm

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The removal of the leg of a disc coloured by the unit object is natural in the product of
the labels of the sides. -/
theorem discMap_unitDiscIso : ∀ (b : Option (HalfBraiding (𝟙_ C))) {W W' : C} (g : W ⟶ W'),
    discMap (unitDisc b) g ≫ (unitDiscIso b W').hom = (unitDiscIso b W).hom ≫ g
  | none, _, _, g => (Category.comp_id g).trans (Category.id_comp g).symm
  | some _, _, _, g => leftUnitor_naturality g

variable [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The vertex colour with loops of an embedded disc coloured by the unit object with a
half-braiding that is a scalar at the colour of the loop around the marked point: the scalar
times the vertex colour with loops of the ordinary 2-cell. -/
theorem discCornerVertex_unitDisc (a : V → C) (X : E → C) (f : F) :
    ∀ (b : Option (HalfBraiding (𝟙_ C))) (c : k)
      (_ : IsCrossScalar k b ((a (M.vert (base f)))ᘁ) c)
      (ψ : 𝟙_ C ⟶ discWord (unitDisc b) (boundaryWord M o base X f)),
      discCornerVertex o base a X f (unitDisc b) ψ ≫ (unitDiscIso b _).hom =
        c • cornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f
          (ψ ≫ (unitDiscIso b _).hom)
  | none, c, hc, ψ => by
      obtain rfl : c = 1 := hc
      rw [one_smul]
      exact (Category.comp_id _).trans (congrArg _ (Category.comp_id ψ).symm)
  | some β, c, hc, ψ => by
      have h := discDressWord_unit (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
        (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip))
        (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
        (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)
        (pivotalCoevaluation (a (M.vert (base f))))
        (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert (base f)))
            (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f))) ≫
          ε_ (a (M.vert (base f))) ((a (M.vert (base f)))ᘁ)) β c hc ψ
      exact comp_whiskerLeft_comp_leftUnitor c _ _ _ h

/-- The removal of the legs of the embedded discs coloured by the unit object, on the tensor
product over the 2-cells of the spaces of vertex colours. -/
noncomputable def unitDiscEquiv (b : F → Option (HalfBraiding (𝟙_ C))) (X : E → C) :
    (⨂[k] f : F, (𝟙_ C ⟶ discWord (unitDisc (b f)) (boundaryWord M o base X f))) ≃ₗ[k]
      ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base X f) :=
  PiTensorProduct.congr fun f => Linear.homCongr k (Iso.refl (𝟙_ C)) (unitDiscIso (b f) _)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The removal of the legs on a pure tensor of vertex colours. -/
theorem unitDiscEquiv_tprod (b : F → Option (HalfBraiding (𝟙_ C))) (X : E → C)
    (x : ∀ f : F, 𝟙_ C ⟶ discWord (unitDisc (b f)) (boundaryWord M o base X f)) :
    unitDiscEquiv (k := k) o base b X (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k fun f => x f ≫ (unitDiscIso (b f) _).hom := by
  rw [unitDiscEquiv, PiTensorProduct.congr_tprod]
  congr 1
  funext f
  rw [Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]

/-- Loops around the vertices and the removal of the unit legs: the tubes over the embedded
discs give the scalars of the crossings. -/
theorem unitDiscEquiv_discLoopsTensor [Fintype F] (b : F → Option (HalfBraiding (𝟙_ C)))
    (a : V → C) (X : E → C) (c : F → k)
    (hc : ∀ f, IsCrossScalar k (b f) ((a (M.vert (base f)))ᘁ) (c f))
    (y : ⨂[k] f : F, (𝟙_ C ⟶ discWord (unitDisc (b f)) (boundaryWord M o base X f))) :
    unitDiscEquiv o base b (loopColour o a X)
        (discLoopsTensor k M o base (fun f => unitDisc (b f)) a X y) =
      (∏ f, c f) • loopsTensor k M o base a X (unitDiscEquiv o base b X y) := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod s x =>
    simp only [map_smul, discLoopsTensor, loopsTensor, PiTensorProduct.map_tprod,
      unitDiscEquiv_tprod, LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_comm]
    congr 1
    rw [← MultilinearMap.map_smul_univ]
    congr 1
    funext f
    exact discCornerVertex_unitDisc o base a X f (b f) (c f) (hc f) (x f)
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

end Unit

section Project

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The change of the colours of the strands commutes with the removal of the unit legs. -/
theorem unitDiscEquiv_discProject (b : F → Option (HalfBraiding (𝟙_ C))) (X X' : E → C)
    (y : ⨂[k] f : F, (𝟙_ C ⟶ discWord (unitDisc (b f)) (boundaryWord M o base X f))) :
    unitDiscEquiv o base b X' (discProject k M o base (fun f => unitDisc (b f)) X X' y) =
      project k M o base X X' (unitDiscEquiv o base b X y) := by
  classical
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  let _ : Fintype E := Fintype.ofFinite E
  unfold discProject project
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  induction y using PiTensorProduct.induction_on with
  | smul_tprod s x =>
    simp only [map_smul, PiTensorProduct.map_tprod, unitDiscEquiv_tprod, Linear.rightComp_apply]
    congr 2
    funext f
    rw [Category.assoc, Category.assoc, discMap_unitDiscIso]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The change of the colours of the strands between two different labellings of the edges by
classes of simple objects is zero, on an extended surface as on a surface without discs. -/
theorem discProject_out_of_ne (Y : F → Option (Center C)) {l l' : E → SimpleClass C}
    (h : l ≠ l') :
    discProject k M o base Y (fun e => (l e).out) (fun e => (l' e).out) = 0 := by
  obtain ⟨e, he⟩ := Function.ne_iff.1 h
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  have hsub : Subsingleton ((l e).out ⟶ (l' e).out) := SimpleClass.homOrthogonal_out he
  have : IsEmpty (∀ e, Fin (Module.finrank k ((l e).out ⟶ (l' e).out))) :=
    isEmpty_pi.2 ⟨e, by rw [Module.finrank_zero_of_subsingleton]; exact Fin.isEmpty'⟩
  unfold discProject
  exact finsum_of_isEmpty _

end Project

section Incl

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

open Classical in
/-- The inclusion of the summand of the labelling `l` in the state space of an extended
surface. -/
noncomputable def discLabelIncl (Y : F → Option (Center C)) (l : E → SimpleClass C) :
    (⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))) →ₗ[k]
      extendedStateSpace k C M o base Y :=
  DirectSum.lof k (E → SimpleClass C)
    (fun l => extendedLabelledStateSpace k M o base Y fun e => (l e).out) l

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFusion k C] in
/-- Two linear maps on the state space of an extended surface that agree on the summands of
all labellings are equal. -/
theorem discLabelIncl_hom_ext (Y : F → Option (Center C)) {N : Type*} [AddCommGroup N]
    [Module k N] {S T : extendedStateSpace k C M o base Y →ₗ[k] N}
    (h : ∀ (l : E → SimpleClass C)
      (y : ⨂[k] f : F, (𝟙_ C ⟶
        discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))),
      S (discLabelIncl k M o base Y l y) = T (discLabelIncl k M o base Y l y)) : S = T := by
  classical
  exact DirectSum.linearMap_ext k fun l => LinearMap.ext fun y => h l y

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFusion k C] in
/-- The state space of an extended surface whose embedded discs are coloured by the unit
object with half-braidings is the state space of the surface, by the removal of the legs of
the discs on the summand of every labelling. -/
theorem exists_unitDisc_linearEquiv (b : F → Option (HalfBraiding (𝟙_ C))) :
    ∃ Φ : extendedStateSpace k C M o base (fun f => unitDisc (b f)) ≃ₗ[k]
        stateSpace k C M o base,
      ∀ (l : E → SimpleClass C)
        (y : ⨂[k] f : F, (𝟙_ C ⟶
          discWord (unitDisc (b f)) (boundaryWord M o base.1 (fun e => (l e).out) f))),
        Φ (discLabelIncl k M o base (fun f => unitDisc (b f)) l y) =
          labelIncl k C M o base.1 l (unitDiscEquiv o base.1 b (fun e => (l e).out) y) := by
  classical
  exact DirectSum.exists_linearEquiv_lof
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base
      (fun f => unitDisc (b f)) fun e => (l e).out)
    (fun l : E → SimpleClass C => labelSpace k C M o base.1 l) (Equiv.refl _)
    fun l => unitDiscEquiv o base.1 b fun e => (l e).out

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFusion k C] in
/-- The state space of an extended surface whose embedded discs are all coloured by the unit
object, with any half-braidings, is isomorphic to the state space of the surface without
discs. -/
theorem nonempty_linearEquiv_extendedStateSpace_of_unit (Y : F → Option (Center C))
    (hY : ∀ f, Y f = none ∨ ∃ β : HalfBraiding (𝟙_ C), Y f = some ⟨𝟙_ C, β⟩) :
    Nonempty (extendedStateSpace k C M o base Y ≃ₗ[k] stateSpace k C M o base) := by
  have hex : ∀ f, ∃ bf : Option (HalfBraiding (𝟙_ C)), Y f = unitDisc bf := fun f => by
    rcases hY f with h | ⟨β, h⟩
    · exact ⟨none, h⟩
    · exact ⟨some β, h⟩
  choose b hb using hex
  obtain rfl : Y = fun f => unitDisc (b f) := funext hb
  exact ⟨(exists_unitDisc_linearEquiv k M o base b).choose⟩

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- For an extended surface whose embedded discs are coloured by the unit object with
half-braidings, the summand of a labelling of the edges by classes of objects isomorphic to the
unit object has a vector that is not zero. -/
theorem exists_discLabelIncl_unitDisc_ne_zero (b : F → Option (HalfBraiding (𝟙_ C)))
    (l : E → SimpleClass C) (hl : ∀ e, Nonempty ((l e).out ≅ 𝟙_ C)) :
    ∃ y : ⨂[k] f : F, (𝟙_ C ⟶
        discWord (unitDisc (b f)) (boundaryWord M o base.1 (fun e => (l e).out) f)),
      discLabelIncl k M o base (fun f => unitDisc (b f)) l y ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_unitDisc_linearEquiv k M o base b
  obtain ⟨x, hx⟩ := exists_labelIncl_ne_zero k M o base.1 l hl
  refine ⟨(unitDiscEquiv o base.1 b fun e => (l e).out).symm x, fun h => hx ?_⟩
  have h2 := congrArg Φ h
  rwa [hΦ, LinearEquiv.apply_symm_apply, map_zero] at h2

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The state space of an extended surface whose embedded discs are coloured by the unit object
with half-braidings is not zero, for a fusion category: the summand of the labelling of all
edges by the class of the unit object has a vector that is not zero. -/
theorem exists_ne_zero_extendedStateSpace_unitDisc (b : F → Option (HalfBraiding (𝟙_ C))) :
    ∃ v : extendedStateSpace k C M o base (fun f => unitDisc (b f)), v ≠ 0 := by
  have := IsFusion.simple_unit k C
  obtain ⟨y, hy⟩ := exists_discLabelIncl_unitDisc_ne_zero k M o base b
    (fun _ => SimpleClass.unit k C) fun _ => SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  exact ⟨_, hy⟩

/-- **A state sum over the cylinder for discs coloured by the unit object.**  Let the embedded
discs of an extended surface be coloured by the unit object with half-braidings that are
scalars at the duals of the chosen simple objects: `c f i` at the class `i`, for the disc `f`.
Let `T` be an operator on the state space that sends a vector with the labelling `l` to the
sum, over the labellings `l'` of the edges and the colourings `κ` of the vertices, of its image
under the prisms and the tubes with a loop coloured `κ v` around every vertex `v`, followed by
the change of the colours to `l'`, with the weight `w l l' κ`. After the removal of the legs of
the discs, `T` is the sum of the vertex colours with loops followed by the change of the
colours, on the surface without discs, with the weights `w l l' κ` times the scalars of the
loops around the marked points. -/
theorem unitDisc_apply_discLabelIncl
    (b : F → Option (HalfBraiding (𝟙_ C))) (c : F → SimpleClass C → k)
    (hc : ∀ f i, IsCrossScalar k (b f) ((i.out)ᘁ) (c f i))
    (w : (E → SimpleClass C) → (E → SimpleClass C) → (V → SimpleClass C) → k)
    (T : extendedStateSpace k C M o base (fun f => unitDisc (b f)) →ₗ[k]
      extendedStateSpace k C M o base (fun f => unitDisc (b f)))
    (hT : ∀ (l : E → SimpleClass C)
      (y : ⨂[k] f : F, (𝟙_ C ⟶
        discWord (unitDisc (b f)) (boundaryWord M o base.1 (fun e => (l e).out) f))),
      T (discLabelIncl k M o base (fun f => unitDisc (b f)) l y) =
        (∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C, w l l' κ •
          (discLabelIncl k M o base (fun f => unitDisc (b f)) l' ∘ₗ
            discProject k M o base.1 (fun f => unitDisc (b f))
              (loopColour o (fun v => (κ v).out) fun e => (l e).out) (fun e => (l' e).out) ∘ₗ
            discLoopsTensor k M o base.1 (fun f => unitDisc (b f)) (fun v => (κ v).out)
              fun e => (l e).out)) y)
    (Φ : extendedStateSpace k C M o base (fun f => unitDisc (b f)) →ₗ[k]
      stateSpace k C M o base)
    (hΦ : ∀ (l : E → SimpleClass C)
      (y : ⨂[k] f : F, (𝟙_ C ⟶
        discWord (unitDisc (b f)) (boundaryWord M o base.1 (fun e => (l e).out) f))),
      Φ (discLabelIncl k M o base (fun f => unitDisc (b f)) l y) =
        labelIncl k C M o base.1 l (unitDiscEquiv o base.1 b (fun e => (l e).out) y))
    (l : E → SimpleClass C)
    (y : ⨂[k] f : F, (𝟙_ C ⟶
      discWord (unitDisc (b f)) (boundaryWord M o base.1 (fun e => (l e).out) f))) :
    Φ (T (discLabelIncl k M o base (fun f => unitDisc (b f)) l y)) =
      (∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
        (w l l' κ * ∏ᶠ f, c f (κ (M.vert (base.1 f)))) •
          (labelIncl k C M o base.1 l' ∘ₗ
            project k M o base.1 (loopColour o (fun v => (κ v).out) fun e => (l e).out)
              (fun e => (l' e).out) ∘ₗ
            loopsTensor k M o base.1 (fun v => (κ v).out) fun e => (l e).out))
        (unitDiscEquiv o base.1 b (fun e => (l e).out) y) := by
  classical
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  have hfinF : Finite F := Finite.of_surjective M.face M.face_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype F := Fintype.ofFinite F
  rw [hT]
  simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun κ _ => ?_
  rw [hΦ, unitDiscEquiv_discProject,
    unitDiscEquiv_discLoopsTensor o base b _ _ (fun f => c f (κ (M.vert (base.1 f))))
      (fun f => hc f _), map_smul]
  erw [LinearMap.map_smul (labelIncl k C M o base.1 l')]
  rw [smul_smul]
  congr 1
  rw [finprod_eq_prod_of_fintype (f := fun f => c f (κ (M.vert (base.1 f))))]

end Incl

section LoopSphere

open CombinatorialMapB

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]

/-- The first sides of the two faces of the sphere with one vertex, one edge and two faces: the
dart `f` for the face `f`. -/
abbrev loopSphereBase : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f} := ⟨id, by decide⟩

/-- **A state sum over the cylinder of the sphere with discs coloured by the unit object.**  On
the sphere with one vertex, one edge and two faces, each of the two faces an ordinary 2-cell or
an embedded disc coloured by the unit object with a half-braiding that is the scalar `c f i` at
the dual of the chosen object of the class `i`, an operator `T` on the state space that sends a
vector with the labelling `l` to the sum, over the labellings `l'` of the edge and the classes
`κ`, of its image under the cells over the two faces with a loop coloured `κ` around the
vertex, followed by the change of the colours to `l'`, with the weight
`u κ * (r₁ l * r₂ l')`, is on the summand of every labelling `l` the multiplication by the sum
over the classes `i` of `u i * (c 0 i * c 1 i)` times the dimension of `i`, times
`r₁ l / ρ l`, for any nowhere zero `ρ` with `r₂ i * ρ i` the dimension of `i`. -/
theorem apply_discLabelIncl_loopSphere_unitDisc
    (b : Fin 2 → Option (HalfBraiding (𝟙_ C))) (c : Fin 2 → SimpleClass C → k)
    (hc : ∀ f i, IsCrossScalar k (b f) ((i.out)ᘁ) (c f i))
    (ρ r₁ r₂ : SimpleClass C → k)
    (hρ : ∀ i, r₂ i * ρ i = PivotalCategoryB.scalarDim k i.out) (hρ0 : ∀ i, ρ i ≠ 0)
    (u : SimpleClass C → k)
    (w : (Fin 1 → SimpleClass C) → (Fin 1 → SimpleClass C) → (Fin 1 → SimpleClass C) → k)
    (hw : ∀ l l' κ, w l l' κ = u (κ 0) * (r₁ (l 0) * r₂ (l' 0)))
    (T : extendedStateSpace k C loopSphere loopSphereOrientation loopSphereBase
        (fun f => unitDisc (b f)) →ₗ[k]
      extendedStateSpace k C loopSphere loopSphereOrientation loopSphereBase
          (fun f => unitDisc (b f)))
    (hT : ∀ (l : Fin 1 → SimpleClass C)
      (y : ⨂[k] f : Fin 2, (𝟙_ C ⟶ discWord (unitDisc (b f))
        (boundaryWord loopSphere loopSphereOrientation id (fun e => (l e).out) f))),
      T (discLabelIncl k loopSphere loopSphereOrientation loopSphereBase
          (fun f => unitDisc (b f)) l y) =
        (∑ᶠ l' : Fin 1 → SimpleClass C, ∑ᶠ κ : Fin 1 → SimpleClass C, w l l' κ •
          (discLabelIncl k loopSphere loopSphereOrientation loopSphereBase
              (fun f => unitDisc (b f)) l' ∘ₗ
            discProject k loopSphere loopSphereOrientation id (fun f => unitDisc (b f))
              (loopColour loopSphereOrientation (fun v => (κ v).out) fun e => (l e).out)
              (fun e => (l' e).out) ∘ₗ
            discLoopsTensor k loopSphere loopSphereOrientation id (fun f => unitDisc (b f))
              (fun v => (κ v).out) fun e => (l e).out)) y)
    (l : Fin 1 → SimpleClass C)
    (y : ⨂[k] f : Fin 2, (𝟙_ C ⟶ discWord (unitDisc (b f))
      (boundaryWord loopSphere loopSphereOrientation id (fun e => (l e).out) f))) :
    T (discLabelIncl k loopSphere loopSphereOrientation loopSphereBase
        (fun f => unitDisc (b f)) l y) =
      ((∑ᶠ i : SimpleClass C, u i * (c 0 i * c 1 i) * PivotalCategoryB.scalarDim k i.out) *
        (r₁ (l 0) / ρ (l 0))) •
        discLabelIncl k loopSphere loopSphereOrientation loopSphereBase
            (fun f => unitDisc (b f)) l y := by
  classical
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨Φ, hΦ⟩ := exists_unitDisc_linearEquiv k loopSphere loopSphereOrientation loopSphereBase b
  have hsymm : ∀ (l : Fin 1 → SimpleClass C)
      (x : ⨂[k] f : Fin 2, (𝟙_ C ⟶
        boundaryWord loopSphere loopSphereOrientation id (fun e => (l e).out) f)),
      Φ.symm (labelIncl k C loopSphere loopSphereOrientation id l x) =
        discLabelIncl k loopSphere loopSphereOrientation loopSphereBase (fun f => unitDisc (b f)) l
          ((unitDiscEquiv loopSphereOrientation id b fun e => (l e).out).symm x) := fun l x => by
    rw [LinearEquiv.symm_apply_eq, hΦ, LinearEquiv.apply_symm_apply]
  have hv : ∀ f : Fin 2, loopSphere.vert (id f) = 0 := fun f => Subsingleton.elim _ _
  have hS := apply_labelIncl_loopSphere k ρ r₁ r₂ hρ hρ0 (fun i => u i * (c 0 i * c 1 i))
    (fun l l' κ => w l l' κ * ∏ᶠ f, c f (κ (loopSphere.vert (id f))))
    (fun l l' κ => by
      rw [hw, finprod_eq_prod_of_fintype, Fin.prod_univ_two, hv, hv]
      ring)
    (Φ.toLinearMap ∘ₗ T ∘ₗ Φ.symm.toLinearMap)
    (fun l x => by
      have h := unitDisc_apply_discLabelIncl k loopSphere loopSphereOrientation loopSphereBase
          b c hc w T hT
        Φ.toLinearMap hΦ l ((unitDiscEquiv loopSphereOrientation id b fun e => (l e).out).symm x)
      rw [LinearEquiv.apply_symm_apply] at h
      exact (congrArg (fun z => Φ (T z)) (hsymm l x)).trans h)
    l (unitDiscEquiv loopSphereOrientation id b (fun e => (l e).out) y)
  have h1 : Φ.symm (labelIncl k C loopSphere loopSphereOrientation id l
      (unitDiscEquiv loopSphereOrientation id b (fun e => (l e).out) y)) =
      discLabelIncl k loopSphere loopSphereOrientation loopSphereBase
          (fun f => unitDisc (b f)) l y := by
    rw [LinearEquiv.symm_apply_eq, hΦ]
  have h2 : Φ (T (Φ.symm (labelIncl k C loopSphere loopSphereOrientation id l
      (unitDiscEquiv loopSphereOrientation id b (fun e => (l e).out) y)))) = _ := hS
  rw [h1, ← hΦ, ← map_smul] at h2
  exact Φ.injective h2

end LoopSphere

end StringNet
