/-
Dimodules of a Lie bialgebra and their infinitesimal braiding.
-/
import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.LinearCombination

/-!
# Drinfeld–Yetter modules of a Lie bialgebra

A dimodule structure of a Lie bialgebra `(g, δ)` on a module `V` is an action of `g` and a
coaction `V → g ⊗ V` of the Lie coalgebra `(g, δ)` related by `δ`.  Two structures on one module
commute if each commutes with the action and the coaction of the other; their sum is then a
structure, and they define an endomorphism, the infinitesimal braiding, that is a morphism for
the sum and for every structure commuting with both.  These facts give the infinitesimal braid
relations for tensor products of dimodules.

## Main definitions

* `LieBialgebra.Dimodule`: dimodule structures.
* `LieBialgebra.Dimodule.Commutes`, `LieBialgebra.Dimodule.add`: commuting structures and sums.
* `LieBialgebra.Dimodule.casimir`: the infinitesimal braiding of two structures.
-/

open TensorProduct

universe u v v' w w' w''

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace LieBialgebra

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {g' : Type v'} [LieRing g'] [LieAlgebra k g']
  {V : Type w} [AddCommGroup V] [Module k V] {W : Type w'} [AddCommGroup W] [Module k W]
  {Z : Type w''} [AddCommGroup Z] [Module k Z]

/-- The bracket of `g` as a linear map `g ⊗ g → g`. -/
noncomputable def bracketMap (k : Type u) (g : Type v) [CommRing k] [LieRing g] [LieAlgebra k g] :
    g ⊗[k] g →ₗ[k] g :=
  TensorProduct.lift (LieModule.toEnd k g g : g →ₗ⁅k⁆ Module.End k g).toLinearMap

/-- On a pure tensor the bracket map is the bracket of the two factors. -/
@[simp]
theorem bracketMap_tmul (x y : g) : bracketMap k g (x ⊗ₜ[k] y) = ⁅x, y⁆ := by
  simp [bracketMap]

/-- For an action, the map that sends `p ⊗ q` to `v ↦ p ⊗ q v`. -/
noncomputable def insertAct (act : g →ₗ[k] Module.End k V) :
    g ⊗[k] g →ₗ[k] V →ₗ[k] g ⊗[k] V :=
  TensorProduct.lift (((LinearMap.llcomp k V V (g ⊗[k] V)).comp
    (TensorProduct.mk k g V)).compl₂ act)

/-- On a pure tensor `insertAct` keeps the first factor and lets the second act on the vector. -/
@[simp]
theorem insertAct_tmul (act : g →ₗ[k] Module.End k V) (p q : g) (v : V) :
    insertAct act (p ⊗ₜ[k] q) v = p ⊗ₜ[k] act q v := by
  simp [insertAct]

/-- A dimodule structure of a Lie bialgebra on a module: an action and a coaction. -/
structure Dimodule (L : LieBialgebra k g) (V : Type w) [AddCommGroup V] [Module k V] where
  /-- The action. -/
  act : g →ₗ[k] Module.End k V
  /-- The coaction. -/
  coact : V →ₗ[k] g ⊗[k] V
  act_lie : ∀ x y, act ⁅x, y⁆ = act x * act y - act y * act x
  coact_act : ∀ x, coact ∘ₗ act x =
    ((LieModule.toEnd k g g x).rTensor V + (act x).lTensor g) ∘ₗ coact +
      insertAct act (L.cobracket x)
  coassoc : coact.lTensor g ∘ₗ coact =
    (TensorProduct.assoc k g g V).toLinearMap ∘ₗ L.cobracket.rTensor V ∘ₗ coact +
      (TensorProduct.leftComm k g g V).toLinearMap ∘ₗ coact.lTensor g ∘ₗ coact

namespace Dimodule

variable {L : LieBialgebra k g} {L' : LieBialgebra k g'}

/-- The map `g ⊗ V → V` of the action. -/
noncomputable def actMap (a : Dimodule L V) : g ⊗[k] V →ₗ[k] V :=
  TensorProduct.lift a.act

/-- On a pure tensor the action map is the action. -/
@[simp]
theorem actMap_tmul (a : Dimodule L V) (x : g) (v : V) : a.actMap (x ⊗ₜ[k] v) = a.act x v :=
  TensorProduct.lift.tmul x v

/-- A linear map over a linear map `φ` of the Lie algebras respects two structures. -/
structure IsHom (φ : g →ₗ[k] g') (a : Dimodule L V) (b : Dimodule L' W) (h : V →ₗ[k] W) : Prop where
  map_act : ∀ x, h ∘ₗ a.act x = b.act (φ x) ∘ₗ h
  map_coact : TensorProduct.map φ h ∘ₗ a.coact = b.coact ∘ₗ h

/-- The zero structure. -/
noncomputable def trivial (L : LieBialgebra k g) (V : Type w) [AddCommGroup V] [Module k V] :
    Dimodule L V where
  act := 0
  coact := 0
  act_lie := by simp
  coact_act x := by
    have h : insertAct (0 : g →ₗ[k] Module.End k V) = 0 := by ext; simp
    simp [h]
  coassoc := by simp

/-- The zero structure acts by zero. -/
@[simp] theorem trivial_act : (trivial L V).act = 0 := rfl

/-- The zero structure coacts by zero. -/
@[simp] theorem trivial_coact : (trivial L V).coact = 0 := rfl

/-- Two structures on one module commute. -/
structure Commutes (a b : Dimodule L V) : Prop where
  act_act : ∀ x y, Commute (a.act x) (b.act y)
  coact_act : ∀ x, b.coact ∘ₗ a.act x = (a.act x).lTensor g ∘ₗ b.coact
  coact_act' : ∀ x, a.coact ∘ₗ b.act x = (b.act x).lTensor g ∘ₗ a.coact
  coact_coact : b.coact.lTensor g ∘ₗ a.coact =
    (TensorProduct.leftComm k g g V).toLinearMap ∘ₗ a.coact.lTensor g ∘ₗ b.coact

/-- Exchanging the two copies of `g` in `g ⊗ (g ⊗ V)` twice is the identity. -/
theorem leftComm_comp_leftComm :
    (TensorProduct.leftComm k g g V).toLinearMap ∘ₗ
      (TensorProduct.leftComm k g g V).toLinearMap = LinearMap.id := by
  ext x y v
  simp

/-- Commuting is a symmetric relation between structures. -/
theorem Commutes.symm {a b : Dimodule L V} (h : Commutes a b) : Commutes b a where
  act_act x y := (h.act_act y x).symm
  coact_act := h.coact_act'
  coact_act' := h.coact_act
  coact_coact := by
    rw [h.coact_coact, ← LinearMap.comp_assoc, leftComm_comp_leftComm, LinearMap.id_comp]

/-- The map `insertAct` is additive in the action. -/
theorem insertAct_add (f f' : g →ₗ[k] Module.End k V) :
    insertAct (f + f') = insertAct f + insertAct f' := by
  ext p q v
  simp [tmul_add]

/-- The sum of two commuting structures. -/
noncomputable def add (a b : Dimodule L V) (h : Commutes a b) : Dimodule L V where
  act := a.act + b.act
  coact := a.coact + b.coact
  act_lie x y := by
    simp only [LinearMap.add_apply, a.act_lie, b.act_lie, mul_add, add_mul]
    rw [(h.act_act x y).eq, (h.act_act y x).eq]
    abel
  coact_act x := by
    simp only [LinearMap.add_apply, LinearMap.comp_add, LinearMap.add_comp, LinearMap.lTensor_add,
      insertAct_add, a.coact_act, b.coact_act, h.coact_act, h.coact_act']
    abel
  coassoc := by
    simp only [LinearMap.lTensor_add, LinearMap.comp_add, LinearMap.add_comp]
    linear_combination (norm := abel)
      a.coassoc + b.coassoc + h.coact_coact + h.symm.coact_coact

/-- The action of a sum of structures is the sum of the actions. -/
@[simp] theorem add_act (a b : Dimodule L V) (h : Commutes a b) :
    (a.add b h).act = a.act + b.act := rfl

/-- The coaction of a sum of structures is the sum of the coactions. -/
@[simp] theorem add_coact (a b : Dimodule L V) (h : Commutes a b) :
    (a.add b h).coact = a.coact + b.coact := rfl

/-- A structure that commutes with two commuting structures commutes with their sum. -/
theorem Commutes.add_left {a b c : Dimodule L V} (h : Commutes a b) (hac : Commutes a c)
    (hbc : Commutes b c) : Commutes (a.add b h) c where
  act_act x y := by
    rw [add_act, LinearMap.add_apply]
    exact (hac.act_act x y).add_left (hbc.act_act x y)
  coact_act x := by
    simp only [add_act, LinearMap.add_apply, LinearMap.comp_add, LinearMap.lTensor_add,
      LinearMap.add_comp, hac.coact_act, hbc.coact_act]
  coact_act' x := by
    simp only [add_coact, LinearMap.comp_add, LinearMap.add_comp, hac.coact_act',
      hbc.coact_act']
  coact_coact := by
    simp only [add_coact, LinearMap.lTensor_add, LinearMap.comp_add, LinearMap.add_comp,
      hac.coact_coact, hbc.coact_coact]

namespace IsHom

variable {φ : g →ₗ[k] g'} {a : Dimodule L V} {b : Dimodule L' W} {h h' : V →ₗ[k] W}

/-- The identity is a morphism from a structure to itself. -/
theorem id (a : Dimodule L V) : IsHom LinearMap.id a a LinearMap.id :=
  ⟨fun _ => rfl, by simp⟩

/-- The zero map is a morphism between any two structures. -/
theorem zero : IsHom φ a b 0 :=
  ⟨fun x => by simp, by simp⟩

/-- A sum of two morphisms is a morphism. -/
theorem map_add (hh : IsHom φ a b h) (hh' : IsHom φ a b h') : IsHom φ a b (h + h') :=
  ⟨fun x => by simp [LinearMap.add_comp, LinearMap.comp_add, hh.map_act, hh'.map_act],
    by simp [TensorProduct.map_add_right, LinearMap.add_comp, LinearMap.comp_add, hh.map_coact,
      hh'.map_coact]⟩

/-- A scalar multiple of a morphism is a morphism. -/
theorem smul (hh : IsHom φ a b h) (c : k) : IsHom φ a b (c • h) :=
  ⟨fun x => by simp [LinearMap.smul_comp, LinearMap.comp_smul, hh.map_act],
    by simp [TensorProduct.map_smul_right, LinearMap.smul_comp, LinearMap.comp_smul, hh.map_coact]⟩

/-- A finite sum of morphisms is a morphism. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → V →ₗ[k] W} (hf : ∀ i ∈ s, IsHom φ a b (f i)) :
    IsHom φ a b (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsHom φ a b) (fun _ _ => map_add) zero hf

/-- A composite of morphisms is a morphism over the composite map of Lie algebras. -/
theorem comp {g'' : Type*} [LieRing g''] [LieAlgebra k g''] {L'' : LieBialgebra k g''}
    {c : Dimodule L'' Z} {ψ : g' →ₗ[k] g''} {f : W →ₗ[k] Z} (hf : IsHom ψ b c f)
    (hh : IsHom φ a b h) : IsHom (ψ ∘ₗ φ) a c (f ∘ₗ h) where
  map_act x := by
    rw [LinearMap.comp_assoc, hh.map_act, ← LinearMap.comp_assoc, hf.map_act,
      LinearMap.comp_assoc, LinearMap.comp_apply]
  map_coact := by
    rw [TensorProduct.map_comp, LinearMap.comp_assoc, hh.map_coact, ← LinearMap.comp_assoc,
      hf.map_coact, LinearMap.comp_assoc]

/-- The inverse of an isomorphism over the identity is a morphism. -/
theorem symm {a : Dimodule L V} {b : Dimodule L W} {e : V ≃ₗ[k] W}
    (hh : IsHom LinearMap.id a b e.toLinearMap) :
    IsHom LinearMap.id b a e.symm.toLinearMap where
  map_act x := by
    ext w
    apply e.injective
    have h := LinearMap.congr_fun (hh.map_act x) (e.symm w)
    simp_all
  map_coact := by
    ext w
    have h := LinearMap.congr_fun hh.map_coact (e.symm w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] at h ⊢
    rw [← h, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    simp

/-- A morphism for two pairs of commuting structures is one for their sums. -/
theorem add_structure {a a' : Dimodule L V} {b b' : Dimodule L' W} {ha : Commutes a a'}
    {hb : Commutes b b'} (h₁ : IsHom φ a b h) (h₂ : IsHom φ a' b' h) :
    IsHom φ (a.add a' ha) (b.add b' hb) h :=
  ⟨fun x => by simp [LinearMap.add_comp, LinearMap.comp_add, h₁.map_act, h₂.map_act],
    by simp [LinearMap.add_comp, LinearMap.comp_add, h₁.map_coact, h₂.map_coact]⟩

/-- A morphism intertwines the action maps. -/
theorem comp_actMap (hh : IsHom φ a b h) :
    h ∘ₗ a.actMap = b.actMap ∘ₗ TensorProduct.map φ h := by
  ext x v
  simpa using LinearMap.congr_fun (hh.map_act x) v

end IsHom

/-- The action of the first structure on the coaction of the second. -/
noncomputable def contract (a b : Dimodule L V) : Module.End k V :=
  a.actMap ∘ₗ b.coact

/-- The infinitesimal braiding of two structures. -/
noncomputable def casimir (a b : Dimodule L V) : Module.End k V :=
  contract a b + contract b a

/-- The infinitesimal braiding is symmetric in the two structures. -/
theorem casimir_comm (a b : Dimodule L V) : casimir a b = casimir b a :=
  add_comm _ _

/-- The infinitesimal braiding is additive in the first structure. -/
theorem casimir_add_left (a b c : Dimodule L V) (h : Commutes a b) :
    casimir (a.add b h) c = casimir a c + casimir b c := by
  ext v
  simp only [casimir, contract, actMap, add_act, add_coact, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_add]
  have : TensorProduct.lift (a.act + b.act) = TensorProduct.lift a.act + TensorProduct.lift b.act :=
    TensorProduct.ext' fun x w => by simp
  rw [this, LinearMap.add_apply]
  abel

/-- The infinitesimal braiding is additive in the second structure. -/
theorem casimir_add_right (a b c : Dimodule L V) (h : Commutes b c) :
    casimir a (b.add c h) = casimir a b + casimir a c := by
  rw [casimir_comm, casimir_add_left, casimir_comm b, casimir_comm c]

/-- The zero structure has zero infinitesimal braiding with every structure. -/
theorem casimir_trivial_left (b : Dimodule L V) : casimir (trivial L V) b = 0 := by
  have : TensorProduct.lift (0 : g →ₗ[k] Module.End k V) = 0 := TensorProduct.ext' (by simp)
  simp [casimir, contract, actMap, this]

/-- A map that is a morphism for both structures intertwines the contractions. -/
theorem IsHom.contract {φ : g →ₗ[k] g'} {a b : Dimodule L V} {a' b' : Dimodule L' W}
    {h : V →ₗ[k] W} (ha : IsHom φ a a' h) (hb : IsHom φ b b' h) :
    h ∘ₗ contract a b = Dimodule.contract a' b' ∘ₗ h := by
  rw [Dimodule.contract, Dimodule.contract, ← LinearMap.comp_assoc, ha.comp_actMap,
    LinearMap.comp_assoc, hb.map_coact, LinearMap.comp_assoc]

/-- A morphism intertwines the infinitesimal braidings. -/
theorem IsHom.casimir {φ : g →ₗ[k] g'} {a b : Dimodule L V} {a' b' : Dimodule L' W}
    {h : V →ₗ[k] W} (ha : IsHom φ a a' h) (hb : IsHom φ b b' h) :
    h ∘ₗ casimir a b = Dimodule.casimir a' b' ∘ₗ h := by
  rw [Dimodule.casimir, Dimodule.casimir, LinearMap.comp_add, LinearMap.add_comp,
    ha.contract hb, hb.contract ha]

/-- The contraction commutes with a structure that commutes with both. -/
theorem isHom_contract_of_commutes {a b l : Dimodule L V} (ha : Commutes l a)
    (hb : Commutes l b) : IsHom LinearMap.id l l (contract a b) where
  map_act x := by
    have h₁ : a.actMap ∘ₗ (l.act x).lTensor g = l.act x ∘ₗ a.actMap :=
      TensorProduct.ext' fun y v => by
        simpa using (LinearMap.congr_fun (ha.act_act x y) v).symm
    simp only [LinearMap.id_coe, id_eq, contract]
    rw [LinearMap.comp_assoc, hb.coact_act, ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc]
  map_coact := by
    have h₁ : l.coact ∘ₗ a.actMap = a.actMap.lTensor g ∘ₗ
        (TensorProduct.leftComm k g g V).toLinearMap ∘ₗ l.coact.lTensor g :=
      TensorProduct.ext' fun y v => by
        have h := LinearMap.congr_fun (ha.coact_act' y) v
        simp only [LinearMap.comp_apply] at h
        simp only [LinearMap.comp_apply, actMap_tmul, h, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
        induction l.coact v using TensorProduct.induction_on with
        | zero => simp
        | tmul z w => simp
        | add z w hz hw => simp [map_add, tmul_add, hz, hw]
    rw [contract, ← LinearMap.lTensor_def, LinearMap.lTensor_comp, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc (f := b.coact), h₁, LinearMap.comp_assoc, LinearMap.comp_assoc,
      hb.coact_coact]

/-- The infinitesimal braiding is a morphism of every structure that commutes with both. -/
theorem isHom_casimir_of_commutes {a b l : Dimodule L V} (ha : Commutes l a)
    (hb : Commutes l b) : IsHom LinearMap.id l l (casimir a b) :=
  (isHom_contract_of_commutes ha hb).map_add (isHom_contract_of_commutes hb ha)

/-- The action of `a` on the first and of `b` on the second factor. -/
noncomputable def actPair (a b : Dimodule L V) : g ⊗[k] g →ₗ[k] Module.End k V :=
  TensorProduct.lift (((LinearMap.mul k (Module.End k V)).comp a.act).compl₂ b.act)

/-- The contraction commutes with the total action up to the two actions applied to the cobracket.
-/
theorem contract_commutator {a b : Dimodule L V} (h : Commutes a b) (x : g) :
    contract a b ∘ₗ (a.act x + b.act x) =
      (a.act x + b.act x) ∘ₗ contract a b + actPair a b (L.cobracket x) := by
  have h₁ : a.actMap ∘ₗ (a.act x).lTensor g =
      a.act x ∘ₗ a.actMap - a.actMap ∘ₗ (LieModule.toEnd k g g x).rTensor V :=
    TensorProduct.ext' fun y v => by
      simp [a.act_lie x y]
  have h₂ : a.actMap ∘ₗ (b.act x).lTensor g = b.act x ∘ₗ a.actMap :=
    TensorProduct.ext' fun y v => by simpa using LinearMap.congr_fun (h.act_act y x) v
  have h₃ : ∀ t : g ⊗[k] g, a.actMap ∘ₗ insertAct b.act t = actPair a b t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => ext v; simp [actPair]
    | add t t' ht ht' => simp [map_add, LinearMap.comp_add, ht, ht']
  rw [contract, LinearMap.comp_add, LinearMap.comp_assoc, h.coact_act, LinearMap.comp_assoc,
    b.coact_act, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_add, h₃]
  simp only [← LinearMap.comp_assoc, h₁, h₂, LinearMap.sub_comp]
  simp only [LinearMap.add_comp, LinearMap.comp_assoc]
  abel

/-- Exchanging two commuting structures in the paired action flips the tensor. -/
theorem actPair_comm {a b : Dimodule L V} (h : Commutes a b) (t : g ⊗[k] g) :
    actPair b a t = actPair a b (TensorProduct.comm k g g t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [actPair, (h.act_act q p).eq]
  | add t t' ht ht' => simp [map_add, ht, ht']

end Dimodule

/-- The cobracket is antisymmetric. -/
theorem comm_cobracket (L : LieBialgebra k g) (x : g) :
    TensorProduct.comm k g g (L.cobracket x) = -L.cobracket x := by
  have hx := L.cobracket_mem_span x
  generalize L.cobracket x = t at hx ⊢
  induction hx using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, q, rfl⟩ := ht
    simp
  | zero => simp
  | add s t _ _ hs ht => rw [map_add, hs, ht, neg_add]
  | smul c t _ ht => rw [map_smul, ht, smul_neg]

namespace Dimodule

variable {L : LieBialgebra k g}

/-- The infinitesimal braiding commutes with the action of the sum of the two structures. -/
theorem casimir_map_act {a b : Dimodule L V} (h : Commutes a b) (x : g) :
    casimir a b ∘ₗ (a.add b h).act x = (a.add b h).act x ∘ₗ casimir a b := by
  have h₁ := contract_commutator h x
  have h₂ := contract_commutator h.symm x
  rw [add_comm (b.act x)] at h₂
  rw [casimir, add_act, LinearMap.add_apply, LinearMap.add_comp, h₁, h₂, actPair_comm h,
    L.comm_cobracket, map_neg, LinearMap.comp_add]
  abel

/-- The bracket of the first two factors of `g ⊗ (g ⊗ V)`. -/
noncomputable def bracketFst (k : Type u) (g : Type v) (V : Type w) [CommRing k] [LieRing g]
    [LieAlgebra k g] [AddCommGroup V] [Module k V] : g ⊗[k] (g ⊗[k] V) →ₗ[k] g ⊗[k] V :=
  (bracketMap k g).rTensor V ∘ₗ (TensorProduct.assoc k g g V).symm.toLinearMap

/-- Exchanging the first two factors changes the sign of their bracket. -/
theorem bracketFst_comp_leftComm :
    bracketFst k g V ∘ₗ (TensorProduct.leftComm k g g V).toLinearMap = -bracketFst k g V := by
  ext x y v
  simp [bracketFst, ← neg_tmul, lie_skew]

/-- The total coaction after the contraction is the contraction after it plus the bracket of the two
coactions. -/
theorem coact_contract {a b : Dimodule L V} (h : Commutes a b) :
    (a.coact + b.coact) ∘ₗ contract a b =
      bracketFst k g V ∘ₗ a.coact.lTensor g ∘ₗ b.coact +
        (contract a b).lTensor g ∘ₗ (a.coact + b.coact) := by
  have hb : b.coact ∘ₗ a.actMap = a.actMap.lTensor g ∘ₗ
      (TensorProduct.leftComm k g g V).toLinearMap ∘ₗ b.coact.lTensor g :=
    TensorProduct.ext' fun y v => by
      have h' := LinearMap.congr_fun (h.coact_act y) v
      simp only [LinearMap.comp_apply] at h'
      simp only [LinearMap.comp_apply, actMap_tmul, h', LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
      induction b.coact v using TensorProduct.induction_on with
      | zero => simp
      | tmul z w => simp
      | add z w hz hw => simp [map_add, tmul_add, hz, hw]
  have ha : a.coact ∘ₗ a.actMap = bracketFst k g V ∘ₗ a.coact.lTensor g +
      a.actMap.lTensor g ∘ₗ (TensorProduct.leftComm k g g V).toLinearMap ∘ₗ a.coact.lTensor g +
      a.actMap.lTensor g ∘ₗ (TensorProduct.assoc k g g V).toLinearMap ∘ₗ
        L.cobracket.rTensor V :=
    TensorProduct.ext' fun y v => by
      have h' := LinearMap.congr_fun (a.coact_act y) v
      simp only [LinearMap.comp_apply, LinearMap.add_apply] at h'
      simp only [LinearMap.comp_apply, LinearMap.add_apply, actMap_tmul, h',
        LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
      congr 1
      · congr 1
        · induction a.coact v using TensorProduct.induction_on with
          | zero => simp
          | tmul z w => simp [bracketFst]
          | add z w hz hw => simp [map_add, tmul_add, hz, hw]
        · induction a.coact v using TensorProduct.induction_on with
          | zero => simp
          | tmul z w => simp
          | add z w hz hw => simp [map_add, tmul_add, hz, hw]
      · induction L.cobracket y using TensorProduct.induction_on with
        | zero => simp
        | tmul z w => simp
        | add z w hz hw => simp [map_add, add_tmul, hz, hw]
  rw [contract, LinearMap.lTensor_comp, LinearMap.add_comp, ← LinearMap.comp_assoc, ha,
    ← LinearMap.comp_assoc b.coact a.actMap b.coact, hb]
  simp only [LinearMap.comp_assoc, LinearMap.comp_add, LinearMap.add_comp]
  conv_rhs => rw [h.coact_coact]; enter [2, 2, 2]; rw [b.coassoc]
  simp only [LinearMap.comp_add]
  abel

/-- The infinitesimal braiding is a morphism of the sum of the two structures. -/
theorem isHom_casimir_add {a b : Dimodule L V} (h : Commutes a b) :
    IsHom LinearMap.id (a.add b h) (a.add b h) (casimir a b) where
  map_act x := casimir_map_act h x
  map_coact := by
    have h₁ := coact_contract h
    have h₂ := coact_contract h.symm
    rw [add_comm b.coact] at h₂
    have h₃ : bracketFst k g V ∘ₗ a.coact.lTensor g ∘ₗ b.coact +
        bracketFst k g V ∘ₗ b.coact.lTensor g ∘ₗ a.coact = 0 := by
      ext v
      have e := LinearMap.congr_fun (bracketFst_comp_leftComm (k := k) (g := g) (V := V))
        (a.coact.lTensor g (b.coact v))
      simp only [LinearMap.neg_apply, LinearMap.comp_apply] at e
      simp only [h.coact_coact, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
      rw [e, add_neg_cancel]
    have h₄ : (a.coact + b.coact) ∘ₗ (contract a b + contract b a) =
        (a.coact + b.coact) ∘ₗ contract a b + (a.coact + b.coact) ∘ₗ contract b a :=
      LinearMap.comp_add _ _ _
    rw [casimir, add_coact, ← LinearMap.lTensor_def, LinearMap.lTensor_add, h₄, h₁, h₂,
      LinearMap.add_comp]
    linear_combination (norm := abel) (-1 : ℤ) • h₃

end Dimodule

end LieBialgebra
