/-
The operator of a labelled cobordism in arbitrary bases.
-/
import Canon.Lemmas.FurtherTheory.DefectTQFT.FreeLegs
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Proofs.RenumberSlots
import Canon.Lemmas.TuraevViro.Extended.Composition.BasisStates
import Canon.Lemmas.StateSum.ModelBasis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The operator of a labelled cobordism in arbitrary bases

The operator that a state sum gives a labelled triangulated cobordism is computed in bases of the
spaces of the triangles.  It is the same in all of them: every triangle inside lies in two
tetrahedra, one of which takes a basis vector and the other the coordinate with respect to it, and
a triangle of an end lies in one tetrahedron, the other side being a vector or a coordinate of the
space of the surface.

## Main results

* `TuraevViro.RelativeComplex.labelledMap_eq_finsum`: the operator in arbitrary bases.
-/

universe w v u

noncomputable section

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum PreAbstractSimplicialComplex
open TensorNetwork
open StringNet (boundaryWord)
open scoped TensorProduct

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {κ : {X : C // IsSimpleObject k X} → {X : C // IsSimpleObject k X} →
    {X : C // IsSimpleObject k X} → Type*}
  (b : ∀ x y z, Module.Basis (κ x y z) k ((categoryModel k C).H x y z))

omit [IsAlgClosed k] in
/-- The coordinates with respect to the image of a basis. -/
theorem inverseOrZero_linearCombination_apply {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ι : Type*} [Fintype ι] (G : V ≃ₗ[k] W) (β : Module.Basis ι k V)
    {x : ι → W} (hx : ∀ i, x i = G (β i)) (z : W) (i : ι) :
    inverseOrZero (Fintype.linearCombination k x) z i = β.repr (G.symm z) i := by
  have hb := bijective_linearCombination_of_basis k G.toLinearMap G.bijective β x hx
  rw [inverseOrZero, dif_pos hb]
  have hz : z = Fintype.linearCombination k x (β.repr (G.symm z)) := by
    refine (G.apply_symm_apply z).symm.trans ((congrArg G (β.sum_repr (G.symm z)).symm).trans ?_)
    simp [-Module.Basis.sum_repr, Fintype.linearCombination_apply, hx]
  conv_lhs => rw [hz]
  exact congrFun ((LinearEquiv.ofBijective _ hb).symm_apply_apply _) i

omit [IsAlgClosed k] in
/-- A sum of linear maps between two others. -/
theorem sum_smul_comp_comp {σ : Type*} [Fintype σ] {A B X Z : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
    (E : B →ₗ[k] Z) (E' : X →ₗ[k] A) (w : σ → k) (F : σ → A →ₗ[k] B) :
    E ∘ₗ (∑ s, w s • F s) ∘ₗ E' = ∑ s, w s • (E ∘ₗ F s ∘ₗ E') :=
  LinearMap.ext fun x => by simp

omit [IsAlgClosed k] in
/-- Two combinations of pure tensors are equal when all products of forms agree on them. -/
theorem sum_smul_tprod_eq {T σ σ' : Type*} [Fintype T] [Fintype σ] [Fintype σ'] {X : T → Type*}
    [∀ t, AddCommGroup (X t)] [∀ t, Module k (X t)] (w : σ → k) (x : σ → ∀ t, X t) (w' : σ' → k)
    (x' : σ' → ∀ t, X t) (h : ∀ ψ : ∀ t, X t →ₗ[k] k,
      ∑ s, w s * ∏ t, ψ t (x s t) = ∑ s, w' s * ∏ t, ψ t (x' s t)) :
    ∑ s, w s • PiTensorProduct.tprod k (x s) = ∑ s, w' s • PiTensorProduct.tprod k (x' s) :=
  (Basis.piTensorProduct fun t => Module.Basis.ofVectorSpace k (X t)).ext_elem fun τ => by
    simpa using h fun t => (Module.Basis.ofVectorSpace k (X t)).coord (τ t)

/-- A unique element of a disjoint union lies on one side. -/
theorem or_of_existsUnique_sum {α β : Type*} {A : α → Prop} {B : β → Prop}
    (h : ∃! x : α ⊕ β, Sum.elim A B x) :
    (∃! a, A a) ∧ (∀ x, ¬B x) ∨ (∀ a, ¬A a) ∧ ∃ x, B x := by
  obtain ⟨a | x, hx, hu⟩ := h
  · exact .inl ⟨⟨a, hx, fun a' h => Sum.inl_injective (hu (.inl a') h)⟩,
      fun x h => by simpa using hu (.inr x) h⟩
  · exact .inr ⟨fun a h => by simpa using hu (.inl a) h, x, hx⟩

namespace DiscClosure

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) (l : K.OrdEdge → SimpleClass C)

/-- The space of the model for a triangle. -/
abbrev ModelSpace (t : K.OrdTriangle) : Type v :=
  (categoryModel k C).H (label k (l t.edge0)) (label k (l t.edge1)) (label k (l t.edge2))

/-- The forms on the space of the model are the vectors of a positively ordered triangle. -/
def turnedForm (t : K.OrdTriangle) (h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P) :
    Module.Dual k (ModelSpace (k := k) l t) ≃ₗ[k]
      (𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inl t)) :=
  (LinearEquiv.ofBijective _ (bijective_tracePairing_sphericalTrace k _ _)).symm ≪≫ₗ
    LinearEquiv.ofBijective _ (bijective_turnIncoming k (l t.edge0).out (l t.edge1).out
      (l t.edge2).out) ≪≫ₗ
    LinearEquiv.ofBijective (Linear.rightComp k (𝟙_ C)
      (eqToHom (S.boundaryWord_of_mem (fun e => (l e).out) t h).symm))
      ((eqToIso (S.boundaryWord_of_mem (fun e => (l e).out) t h).symm).homToEquiv).bijective

/-- The vectors of the model are the vectors of a negatively ordered triangle. -/
def turnedVector (t : K.OrdTriangle) (h : ![t.1.1, t.1.2.1, t.1.2.2] ∉ P) :
    ModelSpace (k := k) l t ≃ₗ[k]
      (𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inl t)) :=
  LinearEquiv.ofBijective _ (bijective_turnOutgoing k (l t.edge0).out (l t.edge1).out
      (l t.edge2).out) ≪≫ₗ
    LinearEquiv.ofBijective (Linear.rightComp k (𝟙_ C)
      (eqToHom (S.boundaryWord_of_notMem (fun e => (l e).out) t h).symm))
      ((eqToIso (S.boundaryWord_of_notMem (fun e => (l e).out) t h).symm).homToEquiv).bijective

/-- The vector of a state of a positively ordered triangle. -/
theorem basisVector_of_mem (t : K.OrdTriangle) (h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P)
    (i : κ (label k (l t.edge0)) (label k (l t.edge1)) (label k (l t.edge2))) :
    S.basisVector b l t i = S.turnedForm l t h ((b _ _ _).coord i) := by
  rw [basisVector, dif_pos h, inverseOrZero,
    dif_pos (bijective_tracePairing_sphericalTrace k _ _)]
  rfl

/-- The vector of a state of a negatively ordered triangle. -/
theorem basisVector_of_notMem (t : K.OrdTriangle) (h : ![t.1.1, t.1.2.1, t.1.2.2] ∉ P)
    (i : κ (label k (l t.edge0)) (label k (l t.edge1)) (label k (l t.edge2))) :
    S.basisVector b l t i = S.turnedVector l t h (b _ _ _ i) := by
  rw [basisVector, dif_neg h]
  rfl

/-- The coordinates of a vector of a positively ordered triangle. -/
theorem basisCoordinates_of_mem [∀ x y z, Fintype (κ x y z)] (t : K.OrdTriangle)
    (h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P) (z) (i) :
    S.basisCoordinates b l t z i = (S.turnedForm l t h).symm z (b _ _ _ i) := by
  classical
  refine (inverseOrZero_linearCombination_apply (S.turnedForm l t h) (b _ _ _).dualBasis
    (fun i => ?_) z i).trans ?_
  · rw [Module.Basis.coe_dualBasis]
    exact S.basisVector_of_mem b l t h i
  · exact Module.Basis.dualBasis_repr _ _ _

/-- The coordinates of a vector of a negatively ordered triangle. -/
theorem basisCoordinates_of_notMem [∀ x y z, Fintype (κ x y z)] (t : K.OrdTriangle)
    (h : ![t.1.1, t.1.2.1, t.1.2.2] ∉ P) (z) (i) :
    S.basisCoordinates b l t z i = (b _ _ _).coord i ((S.turnedVector l t h).symm z) :=
  inverseOrZero_linearCombination_apply (S.turnedVector l t h) (b _ _ _)
    (S.basisVector_of_notMem b l t h) z i

end DiscClosure

namespace RelativeComplex

variable [∀ x y z, Fintype (κ x y z)] {n n' m : ℕ} {ι : Type}
  {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q) (ℓ : L.OrdEdge → SimpleClass C)

open ShortProofs.TuraevViroExtended

section Legs

variable (z : ∀ t : K.OrdTriangle, 𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1
      (fun e => (ℓ (W.sourceEdge e)).out) (Sum.inl t))
    (ψ : ∀ t : K'.OrdTriangle, (𝟙_ C ⟶ boundaryWord S'.toMap S'.orientation S'.base.1
      (fun e => (ℓ (W.targetEdge e)).out) (Sum.inl t)) →ₗ[k] k)

open Classical in
/-- The vectors at the free legs: those of the vectors `z` on the negative triangles of the source,
and those that represent the forms `ψ` on the positive triangles of the target. -/
def endVector : ∀ e, DiscClosure.ModelSpace (k := k) ℓ (endTriangle W e)
  | .inl t => if h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P then 0 else
      (S.turnedVector (ℓ ∘ W.sourceEdge) t h).symm (z t)
  | .inr t => if h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P' then
      (Module.evalEquiv k (DiscClosure.ModelSpace (ℓ ∘ W.targetEdge) t)).symm
        (ψ t ∘ₗ (S'.turnedForm (ℓ ∘ W.targetEdge) t h).toLinearMap) else 0

open Classical in
/-- The forms at the other free legs. -/
def endForm : ∀ e, Module.Dual k (DiscClosure.ModelSpace (k := k) ℓ (endTriangle W e))
  | .inl t => if h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P then
      (S.turnedForm (ℓ ∘ W.sourceEdge) t h).symm (z t) else 0
  | .inr t => if h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P' then 0 else
      ψ t ∘ₗ (S'.turnedVector (ℓ ∘ W.targetEdge) t h).toLinearMap

open Classical in
/-- A state has on the free legs its coordinates on the source and its vectors on the target. -/
theorem prod_legWeight [Fintype K.OrdTriangle] [Fintype K'.OrdTriangle]
    (s : ∀ t : L.OrdTriangle,
      κ (label k (ℓ t.edge0)) (label k (ℓ t.edge1)) (label k (ℓ t.edge2))) :
    ∏ e, FurtherTheory.legWeight ⟨endTriangle W, injective_endTriangle W⟩
        (fun e => ¬IsVectorEnd K P K' P' e)
        (fun t => Module.Dual.eval k (DiscClosure.ModelSpace (k := k) ℓ t))
        (W.endVector ℓ z ψ) (W.endForm ℓ z ψ) e
        (fun t => b _ _ _ (s t)) (fun t => (b _ _ _).coord (s t)) =
      (∏ t, S.basisCoordinates b (ℓ ∘ W.sourceEdge) t (z t)
          (s (mapTriangle W.source W.source_strictMono W.image_source_mem t))) *
        ∏ t, ψ t (S'.basisVector b (ℓ ∘ W.targetEdge) t
          (s (mapTriangle W.target W.target_strictMono W.image_target_mem t))) := by
  rw [Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun t _ => ?_)
    (Finset.prod_congr rfl fun t _ => ?_)
  · by_cases h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P
    · refine Eq.trans ?_ (S.basisCoordinates_of_mem b (ℓ ∘ W.sourceEdge) t h (z t) _).symm
      refine (if_neg (not_not.2 h)).trans ?_
      exact congrArg (fun φ => Module.Dual.eval k _ (b _ _ _ _) φ) (dif_pos h)
    · refine Eq.trans ?_ (S.basisCoordinates_of_notMem b (ℓ ∘ W.sourceEdge) t h (z t) _).symm
      refine (if_pos h).trans ?_
      exact congrArg (fun x => Module.Dual.eval k _ x ((b _ _ _).coord _)) (dif_neg h)
  · by_cases h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P'
    · refine Eq.trans ?_ (congrArg (ψ t) (S'.basisVector_of_mem b (ℓ ∘ W.targetEdge) t h _)).symm
      refine (if_pos (not_not.2 h)).trans ?_
      refine (congrArg (fun x => Module.Dual.eval k _ x ((b _ _ _).coord _)) (dif_pos h)).trans ?_
      exact LinearMap.congr_fun ((Module.evalEquiv k (DiscClosure.ModelSpace (k := k)
        (ℓ ∘ W.targetEdge) t)).apply_symm_apply _) _
    · refine Eq.trans ?_
        (congrArg (ψ t) (S'.basisVector_of_notMem b (ℓ ∘ W.targetEdge) t h _)).symm
      refine (if_neg (not_not.2 h)).trans ?_
      exact congrArg (fun φ => Module.Dual.eval k _ (b _ _ _ _) φ) (dif_neg h)

variable {κ' : {X : C // IsSimpleObject k X} → {X : C // IsSimpleObject k X} →
    {X : C // IsSimpleObject k X} → Type*}
  (c : ∀ x y z, Module.Basis (κ' x y z) k ((categoryModel k C).H x y z))
  [∀ x y z, Fintype (κ' x y z)]

open Classical in
/-- The number that a labelled cobordism gives for vectors on the source and forms on the target is
the same in all bases. -/
theorem sum_tetrahedronWeight_mul_eq [Fintype L.OrdTriangle] [Fintype L.OrdTetrahedron]
    [Fintype K.OrdTriangle] [Fintype K'.OrdTriangle] :
    ∑ s : ∀ t : L.OrdTriangle, κ (label k (ℓ t.edge0)) (label k (ℓ t.edge1)) (label k (ℓ t.edge2)),
      (∏ σ, (categoryModel k C).tetrahedronWeight b Qᶜ (fun e => label k (ℓ e)) s σ) *
        ((∏ t, S.basisCoordinates b (ℓ ∘ W.sourceEdge) t (z t)
            (s (mapTriangle W.source W.source_strictMono W.image_source_mem t))) *
          ∏ t, ψ t (S'.basisVector b (ℓ ∘ W.targetEdge) t
            (s (mapTriangle W.target W.target_strictMono W.image_target_mem t)))) =
    ∑ s : ∀ t : L.OrdTriangle,
        κ' (label k (ℓ t.edge0)) (label k (ℓ t.edge1)) (label k (ℓ t.edge2)),
      (∏ σ, (categoryModel k C).tetrahedronWeight c Qᶜ (fun e => label k (ℓ e)) s σ) *
        ((∏ t, S.basisCoordinates c (ℓ ∘ W.sourceEdge) t (z t)
            (s (mapTriangle W.source W.source_strictMono W.image_source_mem t))) *
          ∏ t, ψ t (S'.basisVector c (ℓ ∘ W.targetEdge) t
            (s (mapTriangle W.target W.target_strictMono W.image_target_mem t)))) := by
  let M := categoryModel k C
  have key := FurtherTheory.sum_prod_weight_mul_legWeight_eq
    (fun σ : L.OrdTetrahedron => σ.toFun ∈ Qᶜ)
    OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
    (X := DiscClosure.ModelSpace (k := k) ℓ)
    (Y := fun t => Module.Dual k (DiscClosure.ModelSpace (k := k) ℓ t))
    (fun σ => coeffForm (M.pos (label k (ℓ σ.face3.edge2)) (label k (ℓ σ.face3.edge1))
      (label k (ℓ σ.face3.edge0)) (label k (ℓ σ.face0.edge0)) (label k (ℓ σ.face0.edge1))
      (label k (ℓ σ.face1.edge1))))
    (fun σ => coeffForm (M.neg (label k (ℓ σ.face3.edge2)) (label k (ℓ σ.face3.edge1))
      (label k (ℓ σ.face3.edge0)) (label k (ℓ σ.face0.edge0)) (label k (ℓ σ.face0.edge1))
      (label k (ℓ σ.face1.edge1))))
    ⟨endTriangle W, injective_endTriangle W⟩ (fun e => ¬IsVectorEnd K P K' P' e)
    (fun t => Module.Dual.eval k (DiscClosure.ModelSpace (k := k) ℓ t))
    (W.endVector ℓ z ψ) (W.endForm ℓ z ψ) (fun σ => ⟨σ.face0_ne_face2, σ.face1_ne_face3⟩) ?_ ?_
    (fun t i => b _ _ _ i) (fun t i => (b _ _ _).coord i)
    (fun t i => c _ _ _ i) (fun t i => (c _ _ _).coord i)
    (fun t => isDualPair_coord _) (fun t => isDualPair_coord _)
  · simp only [prod_legWeight] at key
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_)
      (key.trans (Finset.sum_congr rfl fun s _ => ?_))
    · refine congrArg (· * _) (Finset.prod_congr rfl fun σ _ => ?_)
      by_cases h : σ.toFun ∈ Qᶜ
      · exact (if_pos h).trans ((coeffForm_coord _ _ _ _ _ _ _).symm.trans (if_pos h).symm)
      · exact (if_neg h).trans ((coeffForm_coord _ _ _ _ _ _ _).symm.trans (if_neg h).symm)
    · refine congrArg (· * _) (Finset.prod_congr rfl fun σ _ => ?_)
      by_cases h : σ.toFun ∈ Qᶜ
      · exact (if_pos h).trans ((coeffForm_coord _ _ _ _ _ _ _).trans (if_pos h).symm)
      · exact (if_neg h).trans ((coeffForm_coord _ _ _ _ _ _ _).trans (if_neg h).symm)
  · refine fun t => (or_of_existsUnique_sum (existsUnique_vectorSlot_or_end W t)).imp ?_ ?_
    · exact fun h => ⟨h.1, fun e he hv => h.2 e ⟨he, hv⟩⟩
    · exact fun h => ⟨h.1, h.2.imp fun e he => ⟨he.1, not_not.2 he.2⟩⟩
  · refine fun t => (or_of_existsUnique_sum (existsUnique_covectorSlot_or_end W t)).imp ?_ ?_
    · exact fun h => ⟨h.1, fun e he hv => h.2 e ⟨he, hv⟩⟩
    · exact fun h => h

end Legs

open Classical in
/-- The operator of a labelled cobordism is the same in all bases. -/
theorem finsum_basisStateMap_eq [Fintype ι] {κ' : {X : C // IsSimpleObject k X} →
      {X : C // IsSimpleObject k X} → {X : C // IsSimpleObject k X} → Type*}
    (c : ∀ x y z, Module.Basis (κ' x y z) k ((categoryModel k C).H x y z))
    [∀ x y z, Fintype (κ' x y z)] (Y : ι → Center C) :
    ∑ᶠ s : ∀ t : L.OrdTriangle,
        κ (label k (ℓ t.edge0)) (label k (ℓ t.edge1)) (label k (ℓ t.edge2)),
      (∏ᶠ σ : L.OrdTetrahedron, (categoryModel k C).tetrahedronWeight b Qᶜ
        (fun e => label k (ℓ e)) s σ) • W.basisStateMap b Y ℓ s =
    ∑ᶠ s : ∀ t : L.OrdTriangle,
        κ' (label k (ℓ t.edge0)) (label k (ℓ t.edge1)) (label k (ℓ t.edge2)),
      (∏ᶠ σ : L.OrdTetrahedron, (categoryModel k C).tetrahedronWeight c Qᶜ
        (fun e => label k (ℓ e)) s σ) • W.basisStateMap c Y ℓ s := by
  have : Finite L.OrdTriangle := Subtype.finite
  have : Finite L.OrdTetrahedron := Subtype.finite
  have : Finite K.OrdTriangle := Subtype.finite
  have : Finite K'.OrdTriangle := Subtype.finite
  let _ := Fintype.ofFinite L.OrdTriangle
  let _ := Fintype.ofFinite L.OrdTetrahedron
  let _ := Fintype.ofFinite K.OrdTriangle
  let _ := Fintype.ofFinite K'.OrdTriangle
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  refine (sum_smul_comp_comp _ _ _ _).symm.trans (Eq.trans ?_ (sum_smul_comp_comp _ _ _ _))
  refine congrArg (fun f => _ ∘ₗ f ∘ₗ _) (TensorProduct.ext' fun x y => ?_)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
    TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
  refine congrArg (· ⊗ₜ[k] _) ?_
  simp only [← LinearMap.smul_apply, ← LinearMap.sum_apply]
  refine LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext fun z => ?_)) x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, LinearMap.toSpanSingleton_apply, smul_smul]
  refine sum_smul_tprod_eq _ _ _ _ fun ψ => ?_
  simp only [mul_assoc]
  exact W.sum_tetrahedronWeight_mul_eq b ℓ z ψ c

/-- **The operator of a labelled cobordism does not depend on the bases.**  In any bases `b` of the
spaces of the triangles it is the sum over the states of the products of the partition functions of
the tetrahedra, each times the component of its state on the boundary. -/
theorem labelledMap_eq_finsum [Fintype ι] (Y : ι → Center C) :
    W.labelledMap k Y ℓ =
      ∑ᶠ s : ∀ t : L.OrdTriangle,
          κ (label k (ℓ t.edge0)) (label k (ℓ t.edge1)) (label k (ℓ t.edge2)),
        (∏ᶠ σ : L.OrdTetrahedron, (categoryModel k C).tetrahedronWeight b Qᶜ
          (fun e => label k (ℓ e)) s σ) • W.basisStateMap b Y ℓ s :=
  W.finsum_basisStateMap_eq (fun x y z => modelBasis k x y z) ℓ b Y

end RelativeComplex

end TuraevViro
