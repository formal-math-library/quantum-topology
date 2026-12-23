/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.EquivariantConstantMap
import Canon.Lemmas.OblomkovRozansky.PushInvariants

/-!
# Two push-forwards of equivariant factorizations commute

When two copies of the Borel subgroup are forgotten in the two orders, the two iterated derived
quotients agree by the exchange of the two fibres, with the sign of passing the generators of one
copy by those of the other.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `MatrixFactorization.BorelSpace.PushExchange.isConstantMap_exchangeEquiv`.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable {U : BorelSpace G R₀ n (ℓ + 1 + 1)} {A B : BorelSpace G R₀ n (ℓ + 1)}
  {S : BorelSpace G R₀ n ℓ}

/-- Two ways of forgetting the same two copies. -/
structure PushExchange (P₁ : Projection A S) (Q₁ : Projection U A) (P₂ : Projection B S)
    (Q₂ : Projection U B) where
  /-- The fibre that is forgotten last on the first way. -/
  outerEquiv : P₁.fibre.Point ≃ Q₂.fibre.Point
  /-- The fibre that is forgotten first on the first way. -/
  innerEquiv : Q₁.fibre.Point ≃ P₂.fibre.Point
  equiv_symm : ∀ x a b, Q₁.equiv.symm (P₁.equiv.symm (x, a), b) =
    Q₂.equiv.symm (P₂.equiv.symm (x, innerEquiv b), outerEquiv a)
  copy_outer : Q₁.copy.succAbove P₁.copy = Q₂.copy
  copy_inner : Q₂.copy.succAbove P₂.copy = Q₁.copy
  copies : ∀ j, Q₁.copy.succAbove (P₁.copy.succAbove j) = Q₂.copy.succAbove (P₂.copy.succAbove j)
  outer_smul : ∀ (h : EquivGroup G n (ℓ + 1 + 1)) a,
    outerEquiv (restrictHom G n (Fin.succAboveOrderEmb Q₁.copy) h • a) = h • outerEquiv a
  inner_smul : ∀ (h : EquivGroup G n (ℓ + 1 + 1)) b,
    innerEquiv (h • b) = restrictHom G n (Fin.succAboveOrderEmb Q₂.copy) h • innerEquiv b
  outer_ring : ∀ f, f ∈ Q₂.fibre.ring ↔ (fun a => f (outerEquiv a)) ∈ P₁.fibre.ring
  inner_ring : ∀ f, f ∈ P₂.fibre.ring ↔ (fun b => f (innerEquiv b)) ∈ Q₁.fibre.ring

namespace PushExchange

variable {P₁ : Projection A S} {Q₁ : Projection U A} {P₂ : Projection B S} {Q₂ : Projection U B}
  (c : PushExchange P₁ Q₁ P₂ Q₂)

/-- The two ways in the other order. -/
def symm : PushExchange P₂ Q₂ P₁ Q₁ where
  outerEquiv := c.innerEquiv.symm
  innerEquiv := c.outerEquiv.symm
  equiv_symm x a b := by
    rw [c.equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  copy_outer := c.copy_inner
  copy_inner := c.copy_outer
  copies j := (c.copies j).symm
  outer_smul h a := by
    rw [Equiv.symm_apply_eq, c.inner_smul, Equiv.apply_symm_apply]
  inner_smul h b := by
    rw [Equiv.symm_apply_eq, c.outer_smul, Equiv.apply_symm_apply]
  outer_ring f := by simpa using (c.inner_ring fun b => f (c.innerEquiv.symm b)).symm
  inner_ring f := by simpa using (c.outer_ring fun a => f (c.outerEquiv.symm a)).symm

include c in
theorem extendHom_extendHom (h : EquivGroup G n ℓ) :
    extendHom G n Q₁.copy (extendHom G n P₁.copy h) =
      extendHom G n Q₂.copy (extendHom G n P₂.copy h) := by
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
  cases j using Fin.succAboveCases Q₁.copy with
  | x =>
    conv_rhs => rw [← c.copy_inner]
    simp [extendHom]
  | p j =>
    cases j using Fin.succAboveCases P₁.copy with
    | x =>
      conv_rhs => rw [c.copy_outer]
      simp [extendHom]
    | p j =>
      conv_rhs => rw [c.copies]
      simp [extendHom]

include c in
theorem extendStrong_copyTorus (d : Fin n → ℂˣ) :
    extendStrong G n Q₁.copy (copyTorus G P₁.copy d) = copyTorus G Q₂.copy d := by
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
  cases j using Fin.succAboveCases Q₁.copy with
  | x =>
    simp [extendStrong, copyTorus,
      (show Q₁.copy ≠ Q₂.copy from fun h => Fin.succAbove_ne Q₁.copy P₁.copy
        (c.copy_outer.trans h.symm))]
  | p j =>
    cases j using Fin.succAboveCases P₁.copy with
    | x => simp [extendStrong, copyTorus, c.copy_outer]
    | p j =>
      simp only [extendStrong, copyTorus, MonoidHom.coe_mk, OneHom.coe_mk,
        Fin.insertNth_apply_succAbove, Function.update_of_ne (Fin.succAbove_ne P₁.copy j)]
      rw [c.copies, Function.update_of_ne (Fin.succAbove_ne _ _)]
      rfl

include c in
theorem map_inner (V : Finset (Root n 1)) :
    (V.map (Root.inner P₁.copy)).map (Root.outer Q₁.copy) = V.map (Root.inner Q₂.copy) := by
  rw [Finset.map_map]
  congr 1
  exact Function.Embedding.ext fun b => Root.ext c.copy_outer rfl rfl

include c in
theorem monomialWeight_inner (V : Finset (Root n 1)) (d : Fin n → ℂˣ) :
    monomialWeight G (V.map (Root.inner Q₂.copy)) (copyTorus G Q₂.copy d) =
      monomialWeight G (V.map (Root.inner P₁.copy)) (copyTorus G P₁.copy d) := by
  rw [← c.map_inner, ← c.extendStrong_copyTorus d,
    show Root.outer Q₁.copy = Root.mapCopy (n := n) (Fin.succAboveOrderEmb Q₁.copy) from rfl,
    monomialWeight_map, restrictStrong_extendStrong]

theorem outer_symm_smul_inv (h : EquivGroup G n (ℓ + 1 + 1)) (a : Q₂.fibre.Point) :
    c.outerEquiv.symm (h⁻¹ • a) =
      (restrictHom G n (Fin.succAboveOrderEmb Q₁.copy) h)⁻¹ • c.outerEquiv.symm a := by
  rw [Equiv.symm_apply_eq, ← map_inv, c.outer_smul, Equiv.apply_symm_apply]

theorem inner_symm_smul_inv (h : EquivGroup G n (ℓ + 1 + 1)) (b : P₂.fibre.Point) :
    c.innerEquiv.symm ((restrictHom G n (Fin.succAboveOrderEmb Q₂.copy) h)⁻¹ • b) =
      h⁻¹ • c.innerEquiv.symm b := by
  rw [Equiv.symm_apply_eq, ← map_inv, c.inner_smul, Equiv.apply_symm_apply]

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup G n (ℓ + 1 + 1)) W}

/-- The exchanged form, at a point of the new outer fibre. -/
def exchangeInner (w : P₁.fibreModule (Q₁.fibreRep ρ)) (V : Finset (Root n 1))
    (y : P₂.fibre.Point) : Q₂.fibreModule ρ :=
  ⟨fun V' y' => (-1 : ℂ) ^ (V.card * V'.card) •
      (w.1 V' (c.outerEquiv.symm y')).1 V (c.innerEquiv.symm y),
    fun V' => Submodule.smul_mem _ ((-1 : ℂ) ^ (V.card * V'.card)) (linearMap_comp_mem_regularMaps
      ((LinearMap.proj (c.innerEquiv.symm y)).comp
        ((LinearMap.proj V).comp (Q₁.fibreModule ρ).subtype))
      (comp_mem_regularMaps c.outerEquiv.symm
        (fun f hf => (c.outer_ring _).2 (by simpa using hf)) (w.2.1 V'))),
    fun d => funext fun V' => funext fun y' => by
      have h := congrFun (congrFun (congrArg Subtype.val (congrFun (congrFun (w.2.2 d) V')
        (c.outerEquiv.symm y'))) V) (c.innerEquiv.symm y)
      simp only [Projection.torusAction, Submodule.coe_smul, Pi.smul_apply] at h ⊢
      rw [map_smul, c.monomialWeight_inner, c.outer_symm_smul_inv, restrictHom_strongIncl,
        ← c.extendStrong_copyTorus d, restrictStrong_extendStrong, smul_comm]
      conv_rhs => rw [← h]
      congr 2
      have hr : ∀ (g : EquivGroup G n (ℓ + 1)) (v : Q₁.fibreModule ρ),
          (Q₁.fibreRep ρ g v).1 = Q₁.rawRep ρ g v.1 := fun _ _ => rfl
      rw [hr, Projection.rawRep_apply, extendHom_strongIncl,
        ← c.inner_symm_smul_inv, restrictHom_strongIncl]
      have h1 : restrictStrong G n (Fin.succAboveOrderEmb Q₂.copy)
          (extendStrong G n Q₁.copy (copyTorus G P₁.copy d)) = 1 := by
        rw [c.extendStrong_copyTorus, restrictStrong_copyTorus]
      rw [h1, map_one, inv_one, one_smul]
      simp [strongIncl, copyTorus]⟩

@[simp] theorem exchangeInner_apply (w : P₁.fibreModule (Q₁.fibreRep ρ)) (V V' : Finset (Root n 1))
    (y : P₂.fibre.Point) (y' : Q₂.fibre.Point) :
    (c.exchangeInner w V y).1 V' y' = (-1 : ℂ) ^ (V.card * V'.card) •
      (w.1 V' (c.outerEquiv.symm y')).1 V (c.innerEquiv.symm y) :=
  rfl

theorem exchangeInner_regular (w : P₁.fibreModule (Q₁.fibreRep ρ)) (V : Finset (Root n 1)) :
    c.exchangeInner w V ∈ regularMaps P₂.fibre.ring (Q₂.fibreModule ρ) := by
  refine codRestrict_mem_regularMaps (f := fun y => (c.exchangeInner w V y).1)
    (regularMaps_pi fun V' => ?_) _
  refine Submodule.smul_mem _ ((-1 : ℂ) ^ (V.card * V'.card)) ?_
  refine regularMaps_induction (P := fun f : P₁.fibre.Point → Q₁.fibreModule ρ =>
    (fun (y : P₂.fibre.Point) (y' : Q₂.fibre.Point) =>
      (f (c.outerEquiv.symm y')).1 V (c.innerEquiv.symm y)) ∈
        regularMaps P₂.fibre.ring (Q₂.fibre.Point → W)) (w.2.1 V') (fun f _ u => ?_)
    fun f g hf hg => add_mem hf hg
  exact linearMap_comp_mem_regularMaps
    (LinearMap.pi fun y' => f (c.outerEquiv.symm y') • (LinearMap.id : W →ₗ[ℂ] W) :
      W →ₗ[ℂ] Q₂.fibre.Point → W)
    (comp_mem_regularMaps c.innerEquiv.symm
      (fun g hg => (c.inner_ring _).2 (by simpa using hg)) (u.2.1 V))

theorem exchangeInner_torus (w : P₁.fibreModule (Q₁.fibreRep ρ)) (d : Fin n → ℂˣ) :
    P₂.torusAction (Q₂.fibreRep ρ) d (c.exchangeInner w) = c.exchangeInner w := by
  funext V y
  refine Subtype.ext (funext fun V' => funext fun y' => ?_)
  have h := congrFun (congrFun ((w.1 V' (c.outerEquiv.symm y')).2.2 d) V) (c.innerEquiv.symm y)
  have hr : ∀ (g : EquivGroup G n (ℓ + 1)) (v : Q₂.fibreModule ρ),
      (Q₂.fibreRep ρ g v).1 = Q₂.rawRep ρ g v.1 := fun _ _ => rfl
  have hstrong := c.symm.extendStrong_copyTorus d
  simp only [Projection.torusAction, Submodule.coe_smul, Pi.smul_apply, hr,
    Projection.rawRep_apply, exchangeInner_apply] at h ⊢
  rw [extendHom_strongIncl, hstrong, c.outer_symm_smul_inv, restrictHom_copyTorus, inv_one,
    one_smul, ← c.symm.monomialWeight_inner, map_smul,
    show strongIncl G n (ℓ + 1) (copyTorus G P₂.copy d) =
      restrictHom G n (Fin.succAboveOrderEmb Q₂.copy)
        (strongIncl G n (ℓ + 1 + 1) (copyTorus G Q₁.copy d)) by
      rw [restrictHom_strongIncl, ← hstrong, restrictStrong_extendStrong],
    c.inner_symm_smul_inv]
  conv_rhs => rw [← h]
  simp only [smul_smul]
  congr 1
  simp [copyTorus, strongIncl]
  ring

/-- The exchange of the two fibres, with the Koszul sign. -/
def exchangeMap : P₁.fibreModule (Q₁.fibreRep ρ) →ₗ[ℂ] P₂.fibreModule (Q₂.fibreRep ρ) where
  toFun w := ⟨c.exchangeInner w, c.exchangeInner_regular w, c.exchangeInner_torus w⟩
  map_add' v w := Subtype.ext (funext fun V => funext fun y =>
    Subtype.ext (funext fun V' => funext fun y' => by simp))
  map_smul' r w := Subtype.ext (funext fun V => funext fun y =>
    Subtype.ext (funext fun V' => funext fun y' => by simp [smul_comm r]))

@[simp] theorem exchangeMap_apply (w : P₁.fibreModule (Q₁.fibreRep ρ)) (V V' : Finset (Root n 1))
    (y : P₂.fibre.Point) (y' : Q₂.fibre.Point) :
    ((c.exchangeMap w).1 V y).1 V' y' = (-1 : ℂ) ^ (V.card * V'.card) •
      (w.1 V' (c.outerEquiv.symm y')).1 V (c.innerEquiv.symm y) :=
  rfl

theorem symm_exchangeMap (w : P₁.fibreModule (Q₁.fibreRep ρ)) :
    c.symm.exchangeMap (c.exchangeMap w) = w :=
  Subtype.ext (funext fun V => funext fun y => Subtype.ext (funext fun V' => funext fun y' => by
    rw [exchangeMap_apply, exchangeMap_apply, mul_comm V.card, smul_smul, ← pow_add,
      (Even.add_self _).neg_one_pow, one_smul]
    exact congrArg₂ (fun a b => (w.1 V a).1 V' b) (c.outerEquiv.symm_apply_apply y)
      (c.innerEquiv.symm_apply_apply y')))

/-- The exchange of the two fibres, as an equivalence. -/
def exchangeEquiv : P₁.fibreModule (Q₁.fibreRep ρ) ≃ₗ[ℂ] P₂.fibreModule (Q₂.fibreRep ρ) :=
  LinearEquiv.ofLinearMap c.exchangeMap c.symm.exchangeMap
    (LinearMap.ext fun w => c.symm.symm_exchangeMap w) (LinearMap.ext fun w => c.symm_exchangeMap w)

@[simp] theorem exchangeEquiv_apply (w : P₁.fibreModule (Q₁.fibreRep ρ))
    (V V' : Finset (Root n 1)) (y : P₂.fibre.Point) (y' : Q₂.fibre.Point) :
    ((c.exchangeEquiv w).1 V y).1 V' y' = (-1 : ℂ) ^ (V.card * V'.card) •
      (w.1 V' (c.outerEquiv.symm y')).1 V (c.innerEquiv.symm y) :=
  rfl

include c in
theorem map_outer (U₀ : Finset (Root n ℓ)) :
    (U₀.map (Root.outer P₁.copy)).map (Root.outer Q₁.copy) =
      (U₀.map (Root.outer P₂.copy)).map (Root.outer Q₂.copy) := by
  rw [Finset.map_map, Finset.map_map]
  congr 1
  exact Function.Embedding.ext fun a => Root.ext (c.copies a.copy) rfl rfl

include c in
theorem join_join (U₀ : Finset (Root n ℓ)) (V₁ V₂ : Finset (Root n 1)) :
    Root.join Q₁.copy (Root.join P₁.copy U₀ V₁) V₂ =
      Root.join Q₂.copy (Root.join P₂.copy U₀ V₂) V₁ := by
  simp only [Root.join, Finset.map_union, c.map_outer, c.map_inner, c.symm.map_inner,
    Finset.union_assoc, Finset.union_comm (V₁.map (Root.inner Q₂.copy))]

/-- The two iterated flattenings agree through the exchange. -/
theorem flattenFibre_exchangeEquiv
    (a : Finset (Root n ℓ) → S.Point → P₁.fibreModule (Q₁.fibreRep ρ)) :
    Q₂.flattenFibre ρ (P₂.flattenFibre (Q₂.fibreRep ρ) fun T z => c.exchangeEquiv (a T z)) =
      Q₁.flattenFibre ρ (P₁.flattenFibre (Q₁.fibreRep ρ) a) := by
  funext T z
  obtain ⟨UA, V₂, rfl⟩ : ∃ UA V₂, Root.join Q₁.copy UA V₂ = T :=
    ⟨_, _, Root.join_parts Q₁.copy T⟩
  obtain ⟨U₀, V₁, rfl⟩ : ∃ U₀ V₁, Root.join P₁.copy U₀ V₁ = UA :=
    ⟨_, _, Root.join_parts P₁.copy UA⟩
  obtain ⟨⟨za, b⟩, rfl⟩ := Q₁.equiv.symm.surjective z
  obtain ⟨⟨x, a'⟩, rfl⟩ := P₁.equiv.symm.surjective za
  conv_lhs => rw [c.join_join, c.equiv_symm]
  rw [Q₂.flatten_apply_join, P₂.flatten_apply_join, Q₁.flatten_apply_join, P₁.flatten_apply_join,
    Submodule.coe_smul, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, exchangeEquiv_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [Pi.smul_apply, smul_smul]
  congr 1
  simp only [Root.joinSign, Root.join, Finset.map_union]
  rw [Forms.shuffle_union_left (by
      rw [Finset.disjoint_map]; exact Root.disjoint_outer_inner P₂.copy U₀ V₂),
    Forms.shuffle_union_left (by
      rw [Finset.disjoint_map]; exact Root.disjoint_outer_inner P₁.copy U₀ V₁),
    c.map_outer, c.symm.map_inner, c.map_inner,
    ← Forms.shuffle_map (e := Root.outer Q₁.copy) (Root.mapCopy_strictMono _)
      (U₀.map (Root.outer P₁.copy)),
    ← Forms.shuffle_map (e := Root.outer Q₂.copy) (Root.mapCopy_strictMono _)
      (U₀.map (Root.outer P₂.copy)),
    c.map_outer, c.symm.map_inner, c.map_inner]
  have hd : Disjoint (V₂.map (Root.inner Q₁.copy)) (V₁.map (Root.inner Q₂.copy)) := by
    rw [← c.map_inner V₁]
    exact (Root.disjoint_outer_inner Q₁.copy _ _).symm
  rw [Forms.shuffle_comm hd, Finset.card_map, Finset.card_map]
  ring

variable {F : S.Point → ℂ}
  (X : MixedFactorization U fun z =>
    (fun a => F (P₁.toMorphism.toFun a)) (Q₁.toMorphism.toFun z))

include c in
theorem potential_exchange (z : U.Point) :
    F (P₁.toMorphism.toFun (Q₁.toMorphism.toFun z)) =
      F (P₂.toMorphism.toFun (Q₂.toMorphism.toFun z)) := by
  obtain ⟨⟨za, b⟩, rfl⟩ := Q₁.equiv.symm.surjective z
  obtain ⟨⟨x, a⟩, rfl⟩ := P₁.equiv.symm.surjective za
  show F (P₁.equiv (Q₁.equiv (Q₁.equiv.symm (P₁.equiv.symm (x, a), b))).1).1 =
    F (P₂.equiv (Q₂.equiv (Q₁.equiv.symm (P₁.equiv.symm (x, a), b))).1).1
  conv_rhs => rw [c.equiv_symm]
  simp

/-- The same factorization over the potential pulled back along the second way. -/
abbrev exchangeObj : MixedFactorization U fun z =>
    (fun a => F (P₂.toMorphism.toFun a)) (Q₂.toMorphism.toFun z) :=
  EquivariantFactorization.ofPotentialEqObj c.potential_exchange X

theorem map_total_exchangeEquiv (w : P₁.fibreModule (Q₁.fibreRep X.rep)) :
    Q₂.flattenFibre X.rep (P₂.flattenFibre (Q₂.fibreRep X.rep) fun T z => c.exchangeEquiv
        ((P₁.pushObj (Q₁.pushObj (F := fun a => F (P₁.toMorphism.toFun a)) X)).total
          (Forms.single ∅ fun _ => w) T z)) =
      X.total (Q₂.flattenFibre X.rep (P₂.flattenFibre (Q₂.fibreRep X.rep)
        (Forms.single ∅ fun _ => c.exchangeEquiv w))) := by
  have hw := const_mem_cochains (S := S) (W := P₁.fibreModule (Q₁.fibreRep X.rep)) w
  have hw1 := P₁.flatten_mem_cochains (Q₁.fibreRep X.rep) hw
  refine (c.flattenFibre_exchangeEquiv
    ((P₁.pushObj (Q₁.pushObj (F := fun a => F (P₁.toMorphism.toFun a)) X)).total
      (Forms.single ∅ fun _ => w))).trans ?_
  refine (congrArg (Q₁.flattenFibre X.rep)
    (P₁.flatten_total (Q₁.pushObj (F := fun a => F (P₁.toMorphism.toFun a)) X) hw)).trans ?_
  refine (Q₁.flatten_total (F := fun a => F (P₁.toMorphism.toFun a)) X hw1).trans
    (congrArg X.total ?_)
  rw [← c.flattenFibre_exchangeEquiv]
  refine congrArg _ (congrArg _ (funext fun T => funext fun z => ?_))
  by_cases hT : T = ∅
  · subst hT
    refine (congrArg c.exchangeEquiv (congrFun (Forms.single_apply_self _ _) z)).trans ?_
    exact (congrFun (Forms.single_apply_self ∅ fun _ : S.Point => c.exchangeEquiv w) z).symm
  · exact ((congrArg c.exchangeEquiv (congrFun (Forms.single_apply_ne hT _) z)).trans
      c.exchangeEquiv.map_zero).trans (congrFun (Forms.single_apply_ne hT _) z).symm

/-- **Two push-forwards commute.** -/
theorem isConstantMap_exchangeEquiv :
    EquivariantFactorization.IsConstantMap
      (P₁.pushObj (Q₁.pushObj (F := fun a => F (P₁.toMorphism.toFun a)) X))
      (P₂.pushObj (Q₂.pushObj (F := fun a => F (P₂.toMorphism.toFun a)) (c.exchangeObj X)))
      (c.exchangeEquiv (ρ := X.rep)).toLinearMap where
  map_rep h (w : P₁.fibreModule (Q₁.fibreRep X.rep)) := by
    refine Subtype.ext (funext fun V => funext fun y =>
      Subtype.ext (funext fun V' => funext fun y' => ?_))
    show (-1 : ℂ) ^ (V.card * V'.card) •
        (P₁.rawRep (Q₁.fibreRep X.rep) h w.1 V' (c.outerEquiv.symm y')).1 V
          (c.innerEquiv.symm y) =
      (P₂.rawRep (Q₂.fibreRep X.rep) h (c.exchangeEquiv w).1 V y).1 V' y'
    have hr₁ : ∀ (g : EquivGroup G n (ℓ + 1)) (v : Q₁.fibreModule X.rep),
        (Q₁.fibreRep X.rep g v).1 = Q₁.rawRep X.rep g v.1 := fun _ _ => rfl
    have hr₂ : ∀ (g : EquivGroup G n (ℓ + 1)) (v : Q₂.fibreModule X.rep),
        (Q₂.fibreRep X.rep g v).1 = Q₂.rawRep X.rep g v.1 := fun _ _ => rfl
    simp only [Projection.rawRep_apply, Submodule.coe_smul, Pi.smul_apply, hr₁, hr₂,
      exchangeEquiv_apply, map_smul]
    rw [c.extendHom_extendHom, c.outer_symm_smul_inv, ← c.extendHom_extendHom,
      restrictHom_extendHom, c.extendHom_extendHom]
    conv_rhs => rw [← restrictHom_extendHom Q₂.copy (extendHom G n P₂.copy h),
      c.inner_symm_smul_inv, restrictHom_extendHom]
    simp only [smul_smul]
    congr 1
    simp [extendHom]
    ring
  map_sign (w : P₁.fibreModule (Q₁.fibreRep X.rep)) := by
    refine Subtype.ext (funext fun V => funext fun y =>
      Subtype.ext (funext fun V' => funext fun y' => ?_))
    show (-1 : ℂ) ^ (V.card * V'.card) • ((-1 : ℂ) ^ V'.card • ((-1 : ℂ) ^ V.card •
        X.sign ((w.1 V' (c.outerEquiv.symm y')).1 V (c.innerEquiv.symm y)))) =
      (-1 : ℂ) ^ V.card • ((-1 : ℂ) ^ V'.card • X.sign ((-1 : ℂ) ^ (V.card * V'.card) •
        (w.1 V' (c.outerEquiv.symm y')).1 V (c.innerEquiv.symm y)))
    simp only [map_smul, smul_smul]
    congr 1
    ring
  map_total (w : P₁.fibreModule (Q₁.fibreRep X.rep)) T z := by
    have hL := const_mem_cochains (S := S) (W := P₂.fibreModule (Q₂.fibreRep X.rep))
      (c.exchangeEquiv w)
    refine (congrFun (congrFun (P₂.flattenFibre_injective (Q₂.fibreRep X.rep)
      (Q₂.flattenFibre_injective X.rep ((c.map_total_exchangeEquiv X w).trans
        ((Q₂.flatten_total (F := fun a => F (P₂.toMorphism.toFun a)) (c.exchangeObj X)
          (P₂.flatten_mem_cochains (Q₂.fibreRep X.rep) hL)).symm.trans
          (congrArg (Q₂.flattenFibre X.rep) (P₂.flatten_total
            (Q₂.pushObj (F := fun a => F (P₂.toMorphism.toFun a)) (c.exchangeObj X))
            hL).symm))))) T) z :)

end PushExchange

end BorelSpace

end MatrixFactorization
