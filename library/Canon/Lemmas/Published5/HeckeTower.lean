/-
Consequences of a Hecke tower.
-/
import Canon.Lemmas.Hecke.ShiftOne
import Canon.Lemmas.Published5.PathIdempotent
import Canon.Published5.KazhdanWenzl.HeckeTower
import Canon.Published5.KazhdanWenzl.PathIdempotents
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Consequences of a Hecke tower

Let `H` be a Hecke tower on an object `X` of a linear monoidal category.

* `Published5.KazhdanWenzl.HeckeTower.op_quadratic`, `op_braid`: the automorphism of `X ⊗ X` has the
  eigenvalues `q` and `-1` and satisfies the braid relation.
* `Published5.KazhdanWenzl.HeckeTower.hom_incl`, `hom_shiftOne`: the Hecke algebra on the first and
  on the last `m` of `m + 1` strands acts through `f ↦ f ⊗ X` and `f ↦ X ⊗ f`.
* `Published5.KazhdanWenzl.HeckeTower.hom_pathIdempotent_eq_zero_iff`: the path idempotent of a
  standard tableau acts as zero exactly when the tableau has more than `n` rows.
* `Published5.KazhdanWenzl.HeckeTower.pathIdempotents`: the path idempotents of the standard
  tableaux with at most `n` rows are a system of path idempotents for the paths in Young's graph.
-/

namespace Published5.KazhdanWenzl

open CategoryTheory MonoidalCategory BraidRep FrobeniusSchur HeckeAlgebraB.Seminormal Pair

universe w v u

section Strands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} {m : ℕ}

/-- An automorphism placed on two neighbouring factors passes a rebracketing of one more factor on
the right. -/
theorem atPair_whiskerRight_comp_shift (J : X ⊗ X ≅ X ⊗ X) : ∀ (m : ℕ) (i : Fin m),
    (atPair J m i).hom ▷ X ≫ (tensorPowShift X (m + 1)).hom =
      (tensorPowShift X (m + 1)).hom ≫ (atPair J (m + 1) i.castSucc).hom
  | 0, i => i.elim0
  | m + 1, i => by
    induction i using Fin.cases with
    | zero =>
      have key : ∀ {P Q : C} (s : P ⊗ X ⟶ Q),
          ((α_ X X P).inv ≫ J.hom ▷ P ≫ (α_ X X P).hom) ▷ X ≫ (α_ X (X ⊗ P) X).hom ≫
              X ◁ ((α_ X P X).hom ≫ X ◁ s) =
            ((α_ X (X ⊗ P) X).hom ≫ X ◁ ((α_ X P X).hom ≫ X ◁ s)) ≫
              (α_ X X Q).inv ≫ J.hom ▷ Q ≫ (α_ X X Q).hom := by
        intro P Q s
        have h : X ◁ X ◁ s ≫ (α_ X X Q).inv ≫ J.hom ▷ Q ≫ (α_ X X Q).hom =
            (α_ X X (P ⊗ X)).inv ≫ J.hom ▷ (P ⊗ X) ≫ (α_ X X (P ⊗ X)).hom ≫ X ◁ X ◁ s := by
          rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
            associator_naturality_right]
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, h]
        monoidal
      exact key (tensorPowShift X m).hom
    | succ j =>
      change (X ◁ (atPair J m j).hom) ▷ X ≫ (α_ X (tensorPow X (m + 1)) X).hom ≫
          X ◁ (tensorPowShift X (m + 1)).hom =
        ((α_ X (tensorPow X (m + 1)) X).hom ≫ X ◁ (tensorPowShift X (m + 1)).hom) ≫
          X ◁ (atPair J (m + 1) j.castSucc).hom
      rw [associator_naturality_middle_assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        atPair_whiskerRight_comp_shift J m j]
      exact congrArg _ (MonoidalCategory.whiskerLeft_comp _ _ _)

/-- An automorphism placed on two neighbouring factors, with one more factor on the right. -/
theorem addStrand_atPair (J : X ⊗ X ≅ X ⊗ X) (m : ℕ) (i : Fin m) :
    addStrand (atPair J m i).hom = (atPair J (m + 1) i.castSucc).hom :=
  (Iso.inv_comp_eq _).2 (atPair_whiskerRight_comp_shift J m i)

/-- The identity with one more factor on the right. -/
@[simp]
theorem addStrand_id : addStrand (𝟙 (tensorPow X m)) = 𝟙 (tensorPow X (m + 1)) :=
  have key : ∀ {P Q : C} (e : P ⊗ X ≅ Q), e.inv ≫ 𝟙 P ▷ X ≫ e.hom = 𝟙 Q := by simp
  key (tensorPowShift X m)

/-- A composite with one more factor on the right. -/
theorem addStrand_comp (f g : tensorPow X m ⟶ tensorPow X m) :
    addStrand (f ≫ g) = addStrand f ≫ addStrand g :=
  have key : ∀ {P Q : C} (e : P ⊗ X ≅ Q) (f g : P ⟶ P), e.inv ≫ (f ≫ g) ▷ X ≫ e.hom =
      (e.inv ≫ f ▷ X ≫ e.hom) ≫ e.inv ≫ g ▷ X ≫ e.hom := by simp
  key (tensorPowShift X m) f g

end Strands

/-- A homomorphism to the endomorphisms of an object sends a product to the composite in the other
order. -/
theorem algHom_mul {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    {A : Type*} [Ring A] [Algebra k A] {Y : C} (f : A →ₐ[k] End Y) (x y : A) :
    f (x * y) = f y ≫ f x :=
  map_mul f x y

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} {m : ℕ}

omit [Linear k C] [MonoidalLinear k C] in
/-- A sum with one more factor on the right. -/
theorem addStrand_add (f g : tensorPow X m ⟶ tensorPow X m) :
    addStrand (f + g) = addStrand f + addStrand g :=
  have key : ∀ {P Q : C} (e : P ⊗ X ≅ Q) (f g : P ⟶ P), e.inv ≫ (f + g) ▷ X ≫ e.hom =
      e.inv ≫ f ▷ X ≫ e.hom + e.inv ≫ g ▷ X ≫ e.hom := by simp
  key (tensorPowShift X m) f g

omit [Linear k C] [MonoidalLinear k C] in
/-- A finite sum with one more factor on the right. -/
theorem addStrand_sum {ι : Type*} (s : Finset ι) (f : ι → (tensorPow X m ⟶ tensorPow X m)) :
    addStrand (∑ i ∈ s, f i) = ∑ i ∈ s, addStrand (f i) :=
  map_sum (AddMonoidHom.mk' addStrand addStrand_add) f s

/-- A scalar multiple with one more factor on the right. -/
theorem addStrand_smul (c : k) (f : tensorPow X m ⟶ tensorPow X m) :
    addStrand (c • f) = c • addStrand f :=
  have key : ∀ {P Q : C} (e : P ⊗ X ≅ Q) (f : P ⟶ P), e.inv ≫ (c • f) ▷ X ≫ e.hom =
      c • (e.inv ≫ f ▷ X ≫ e.hom) := by simp
  key (tensorPowShift X m) f

end Linear

section OfHom

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {q : k} {X : C} {op : X ⊗ X ≅ X ⊗ X}

section Relations

variable {hom : ∀ m, HeckeAlgebraB k (q - 1) q m →ₐ[k] End (tensorPow X m)}
  (hom_T : ∀ (m : ℕ) (i : Fin m),
    hom (m + 1) (HeckeAlgebraB.T (q - 1) q (n := m + 1) i) = (atPair op m i).hom)

include hom_T

/-- If the Hecke algebras act on the tensor powers with generators acting by an automorphism of
`X ⊗ X`, then the automorphism satisfies the quadratic relation. -/
theorem quadratic_of_hom_T : op.hom ≫ op.hom = (q - 1) • op.hom + q • 𝟙 (X ⊗ X) := by
  have h := congrArg (hom 2) (HeckeAlgebraB.T_mul_self (n := 2) (q - 1) q (0 : Fin 1))
  have h0 : hom 2 (HeckeAlgebraB.T (q - 1) q (n := 2) (0 : Fin 1)) =
      X ◁ (ρ_ X).hom ≫ op.hom ≫ X ◁ (ρ_ X).inv := by
    refine (hom_T 1 0).trans ?_
    change (α_ X X (𝟙_ C)).inv ≫ op.hom ▷ 𝟙_ C ≫ (α_ X X (𝟙_ C)).hom = _
    simp
  have h1 : hom 2 (algebraMap k _ q) = q • 𝟙 (tensorPow X 2) := by
    rw [AlgHom.commutes]
    rfl
  rw [algHom_mul, map_add, map_smul, h1, h0] at h
  have key : ∀ {P Q : C} (e : P ≅ Q) (f : Q ⟶ Q), (e.hom ≫ f ≫ e.inv) ≫ e.hom ≫ f ≫ e.inv =
      (q - 1) • (e.hom ≫ f ≫ e.inv) + q • 𝟙 P → f ≫ f = (q - 1) • f + q • 𝟙 Q := by
    intro P Q e f h
    have h1 := congrArg (fun g => e.inv ≫ g ≫ e.hom) h
    simpa using h1
  exact key (whiskerLeftIso X (ρ_ X)) _ h

/-- If the Hecke algebras act on the tensor powers with generators acting by an automorphism of
`X ⊗ X`, then the automorphism satisfies the braid relation. -/
theorem braid_of_hom_T : firstTwo op.hom ≫ X ◁ op.hom ≫ firstTwo op.hom =
    X ◁ op.hom ≫ firstTwo op.hom ≫ X ◁ op.hom := by
  have h := congrArg (hom 3)
    (HeckeAlgebraB.T_braid (n := 3) (q - 1) q (0 : Fin 2) (1 : Fin 2) rfl)
  let e : X ⊗ (X ⊗ (X ⊗ 𝟙_ C)) ≅ X ⊗ (X ⊗ X) := whiskerLeftIso X (whiskerLeftIso X (ρ_ X))
  have h0 : hom 3 (HeckeAlgebraB.T (q - 1) q (n := 3) (0 : Fin 2)) =
      e.hom ≫ firstTwo op.hom ≫ e.inv := by
    refine (hom_T 2 0).trans ?_
    change (α_ X X (X ⊗ 𝟙_ C)).inv ≫ op.hom ▷ (X ⊗ 𝟙_ C) ≫ (α_ X X (X ⊗ 𝟙_ C)).hom =
      X ◁ X ◁ (ρ_ X).hom ≫ ((α_ X X X).inv ≫ op.hom ▷ X ≫ (α_ X X X).hom) ≫ X ◁ X ◁ (ρ_ X).inv
    monoidal
  have h1 : hom 3 (HeckeAlgebraB.T (q - 1) q (n := 3) (1 : Fin 2)) =
      e.hom ≫ X ◁ op.hom ≫ e.inv := by
    refine (hom_T 2 1).trans ?_
    change X ◁ ((α_ X X (𝟙_ C)).inv ≫ op.hom ▷ 𝟙_ C ≫ (α_ X X (𝟙_ C)).hom) = _
    simp [e]
  rw [algHom_mul, algHom_mul, algHom_mul, algHom_mul, h0, h1] at h
  have key : ∀ {P Q : C} (e : P ≅ Q) (f g : Q ⟶ Q),
      (e.hom ≫ f ≫ e.inv) ≫ (e.hom ≫ g ≫ e.inv) ≫ e.hom ≫ f ≫ e.inv =
        (e.hom ≫ g ≫ e.inv) ≫ (e.hom ≫ f ≫ e.inv) ≫ e.hom ≫ g ≫ e.inv →
      f ≫ g ≫ f = g ≫ f ≫ g := by
    intro P Q e f g h
    have h1 := congrArg (fun g => e.inv ≫ g ≫ e.hom) h
    simpa using h1
  exact key e _ _ h

end Relations

/-- The morphism `(q - op) / (1 + q)`. -/
def projOfIso (q : k) (op : X ⊗ X ≅ X ⊗ X) : X ⊗ X ⟶ X ⊗ X :=
  (1 + q)⁻¹ • (q • 𝟙 (X ⊗ X) - op.hom)

/-- If `op` satisfies the quadratic relation, then `(q - op) / (1 + q)` is an idempotent. -/
theorem projOfIso_comp_self (hq : IsGeneric q)
    (h : op.hom ≫ op.hom = (q - 1) • op.hom + q • 𝟙 (X ⊗ X)) :
    projOfIso q op ≫ projOfIso q op = projOfIso q op := by
  have h1 := inv_mul_cancel₀ hq.one_add_ne_zero
  simp only [projOfIso, Preadditive.sub_comp, Linear.comp_smul, Preadditive.comp_sub,
    Linear.smul_comp, Category.id_comp, Category.comp_id, h]
  linear_combination (norm := module) (1 + q)⁻¹ • h1 • (q • 𝟙 (X ⊗ X) - op.hom)

/-- The automorphism that belongs to the idempotent `(q - op) / (1 + q)` is `op`. -/
theorem projectionIso_projOfIso (hq : IsGeneric q)
    (h : projOfIso q op ≫ projOfIso q op = projOfIso q op) :
    projectionIso hq (projOfIso q op) h = op := by
  have h1 := inv_mul_cancel₀ hq.one_add_ne_zero
  ext
  simp only [projectionIso_hom, projOfIso]
  linear_combination (norm := module) -(h1 • (q • 𝟙 (X ⊗ X) - op.hom))

end OfHom

namespace HeckeTower

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {q : k} {hq : IsGeneric q}
  {n : ℕ} {X : C}

section OfHom

variable (op : X ⊗ X ≅ X ⊗ X) (hom : ∀ m, HeckeAlgebraB k (q - 1) q m →ₐ[k] End (tensorPow X m))
  (hT : ∀ (m : ℕ) (i : Fin m),
    hom (m + 1) (HeckeAlgebraB.T (q - 1) q (n := m + 1) i) = (atPair op m i).hom)

include hT in
/-- The action that the idempotent `(q - op) / (1 + q)` defines. -/
theorem heckeRep_projOfIso (hq : IsGeneric q)
    (h : projOfIso q op ≫ projOfIso q op = projOfIso q op)
    (h' : firstTwo (projOfIso q op) ≫ X ◁ projOfIso q op ≫ firstTwo (projOfIso q op) -
        (q / (1 + q) ^ 2) • firstTwo (projOfIso q op) =
      X ◁ projOfIso q op ≫ firstTwo (projOfIso q op) ≫ X ◁ projOfIso q op -
        (q / (1 + q) ^ 2) • X ◁ projOfIso q op) (m : ℕ) :
    heckeRep hq (projOfIso q op) h h' m = hom m := by
  refine HeckeAlgebraB.algHom_ext _ _ fun i => ?_
  cases m with
  | zero => exact i.elim0
  | succ m =>
    refine (heckeRep_T hq _ h h' m i).trans ?_
    rw [projectionIso_projOfIso]
    exact (hT m i).symm

/-- A Hecke tower from actions of the Hecke algebras on the tensor powers, in which the generators
act by an automorphism of `X ⊗ X` on neighbouring factors. -/
noncomputable def ofHom (hs : ∀ m, Function.Surjective (hom m))
    (h0 : ∀ (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m), hom m x = 0 ↔
      ∀ (μ : YoungDiagram) (hμ : μ.card = m), μ.colLen 0 ≤ n → seminormalRep hq hμ x = 0) :
    HeckeTower hq n X where
  proj := projOfIso q op
  proj_comp_proj := projOfIso_comp_self hq (quadratic_of_hom_T hT)
  proj_relation := (projectionIso_braid_iff hq _
    (projOfIso_comp_self hq (quadratic_of_hom_T hT))).1 (by
      rw [projectionIso_projOfIso]
      exact braid_of_hom_T hT)
  surjective m := by
    rw [heckeRep_projOfIso op hom hT]
    exact hs m
  hom_eq_zero_iff m x := by
    rw [heckeRep_projOfIso op hom hT]
    exact h0 m x

variable {op hom} (hs : ∀ m, Function.Surjective (hom m))
  (h0 : ∀ (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m), hom m x = 0 ↔
    ∀ (μ : YoungDiagram) (hμ : μ.card = m), μ.colLen 0 ≤ n → seminormalRep hq hμ x = 0)

/-- The automorphism of a Hecke tower from actions of the Hecke algebras. -/
@[simp]
theorem op_ofHom : (ofHom op hom hT hs h0).op = op :=
  projectionIso_projOfIso hq _

/-- The actions of a Hecke tower from actions of the Hecke algebras. -/
@[simp]
theorem hom_ofHom : (ofHom op hom hT hs h0).hom = hom :=
  funext fun m => heckeRep_projOfIso op hom hT hq _ _ m

end OfHom

/-- The automorphism of `X ⊗ X` determines the tower. -/
theorem eq_of_op_eq {H H' : HeckeTower hq n X} (h : H.op = H'.op) : H = H' := by
  have h1 : (q + 1) • H.proj = (q + 1) • H'.proj := sub_right_injective (congrArg Iso.hom h)
  have h2 : H.proj = H'.proj :=
    smul_right_injective _ ((add_comm q 1).trans_ne hq.one_add_ne_zero) h1
  cases H
  cases H'
  cases h2
  rfl

variable (H : HeckeTower hq n X)

/-- Scalars act on the tensor powers as scalars. -/
theorem hom_algebraMap (m : ℕ) (c : k) :
    H.hom m (algebraMap k _ c) = c • 𝟙 (tensorPow X m) := by
  rw [AlgHom.commutes]
  rfl

/-- A product acts as a composite, the second factor first. -/
theorem hom_mul (m : ℕ) (x y : HeckeAlgebraB k (q - 1) q m) :
    H.hom m (x * y) = H.hom m y ≫ H.hom m x :=
  algHom_mul _ x y

/-- The generator of the Hecke algebra on two strands acts as `op`. -/
theorem hom_two : H.hom 2 (HeckeAlgebraB.T (q - 1) q (n := 2) (0 : Fin 1)) =
    X ◁ (ρ_ X).hom ≫ H.op.hom ≫ X ◁ (ρ_ X).inv := by
  refine (H.hom_T 1 0).trans ?_
  change (α_ X X (𝟙_ C)).inv ≫ H.op.hom ▷ 𝟙_ C ≫ (α_ X X (𝟙_ C)).hom = _
  simp

/-- The quadratic relation of `op`: its eigenvalues are `q` and `-1`. -/
theorem op_quadratic :
    H.op.hom ≫ H.op.hom = (q - 1) • H.op.hom + q • 𝟙 (X ⊗ X) :=
  projectionIso_quadratic hq _ _

/-- The braid relation of `op`. -/
theorem op_braid : firstTwo H.op.hom ≫ X ◁ H.op.hom ≫ firstTwo H.op.hom =
    X ◁ H.op.hom ≫ firstTwo H.op.hom ≫ X ◁ H.op.hom :=
  (projectionIso_braid_iff hq _ _).2 H.proj_relation

include H in
/-- The endomorphisms of the unit object and of `X` are scalars. -/
theorem exists_eq_smul_id_of_le_one {m : ℕ} (hm : m ≤ 1) (f : tensorPow X m ⟶ tensorPow X m) :
    ∃ c : k, f = c • 𝟙 (tensorPow X m) := by
  obtain ⟨x, rfl⟩ := H.surjective m f
  suffices h : ∃ c : k, x = algebraMap k _ c by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c, H.hom_algebraMap m c⟩
  induction x using HeckeAlgebraB.induction_on with
  | scalar c => exact ⟨c, rfl⟩
  | gen i => exact absurd i.isLt (by omega)
  | add x y hx hy =>
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hx hy
    exact ⟨a + b, (map_add _ a b).symm⟩
  | mul x y hx hy =>
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hx hy
    exact ⟨a * b, (map_mul _ a b).symm⟩

include H in
/-- The endomorphisms of `X` are scalars. -/
theorem exists_eq_smul_id (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X := by
  obtain ⟨c, hc⟩ := H.exists_eq_smul_id_of_le_one le_rfl ((ρ_ X).hom ≫ f ≫ (ρ_ X).inv)
  have key : ∀ {P : C} (e : P ≅ X), e.hom ≫ f ≫ e.inv = c • 𝟙 P → f = c • 𝟙 X := by
    intro P e h
    have h1 := congrArg (fun g => e.inv ≫ g ≫ e.hom) h
    simpa using h1
  exact ⟨c, key (ρ_ X) hc⟩

section Strands

/-- The Hecke algebra on the first `m` of `m + 1` strands acts on the first `m` factors. -/
theorem hom_incl (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m) :
    H.hom (m + 1) (HeckeAlgebraB.incl (q - 1) q (Nat.le_succ m) x) = addStrand (H.hom m x) := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar c =>
    rw [AlgHom.commutes, hom_algebraMap, hom_algebraMap, addStrand_smul, addStrand_id]
  | gen i =>
    match m, i with
    | 0, i => exact i.elim0
    | m + 1, i =>
      rw [HeckeAlgebraB.incl_T]
      exact (H.hom_T (m + 1) _).trans
        ((addStrand_atPair H.op m i).symm.trans (congrArg addStrand (H.hom_T m i).symm))
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    exact (addStrand_add _ _).symm
  | mul x y hx hy =>
    rw [map_mul, hom_mul, hx, hy, hom_mul, addStrand_comp]

/-- The Hecke algebra on the last `m` of `m + 1` strands acts on the last `m` factors. -/
theorem hom_shiftOne (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m) :
    H.hom (m + 1) (HeckeAlgebraB.shiftOne (q - 1) q m x) = X ◁ H.hom m x := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar c =>
    rw [AlgHom.commutes, hom_algebraMap, hom_algebraMap, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id]
    rfl
  | gen i =>
    match m, i with
    | 0, i => exact i.elim0
    | m + 1, i =>
      rw [HeckeAlgebraB.shiftOne_T]
      exact (H.hom_T (m + 1) (Fin.succ (n := m) i)).trans (congrArg (X ◁ ·) (H.hom_T m i).symm)
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    exact (MonoidalPreadditive.whiskerLeft_add _ _).symm
  | mul x y hx hy =>
    rw [map_mul, hom_mul, hx, hy, hom_mul]
    exact (MonoidalCategory.whiskerLeft_comp _ _ _).symm

end Strands

/-- A path idempotent acts as zero exactly when its tableau has more than `n` rows. -/
theorem hom_matrixUnit_self_eq_zero_iff {m : ℕ} {μ : YoungDiagram} (hμ : μ.card = m)
    (T : StandardYoungTableau μ) : H.hom m (matrixUnit hq.isUnit hμ T T) = 0 ↔ n < μ.colLen 0 := by
  rw [H.hom_eq_zero_iff]
  constructor
  · intro h
    by_contra hn
    have h1 := LinearMap.congr_fun (h μ hμ (not_lt.1 hn)) (Finsupp.single T 1)
    rw [seminormalRep_matrixUnit_self] at h1
    simp at h1
  · intro hn ν hν hν'
    exact seminormalRep_matrixUnit_of_ne hq hμ T T hν fun h => by subst h; omega

/-- A path idempotent acts as zero exactly when its tableau has more than `n` rows. -/
theorem hom_pathIdempotent_eq_zero_iff {m : ℕ} (U : YoungDiagram.Std m) :
    H.hom m (pathIdempotent hq U) = 0 ↔ n < U.shape.colLen 0 :=
  H.hom_matrixUnit_self_eq_zero_iff _ _

include H in
/-- If one row is allowed, no tensor power of `X` is a zero object. -/
theorem id_tensorPow_ne_zero (hn : 1 ≤ n) (m : ℕ) : 𝟙 (tensorPow X m) ≠ 0 := by
  intro h
  have h1 : H.hom m (pathIdempotent hq (YoungDiagram.Std.row m)) = 0 :=
    (Category.comp_id _).symm.trans ((congrArg _ h).trans Limits.comp_zero)
  obtain ⟨j, hj⟩ := YoungDiagram.Std.mem_shape.1
    (YoungDiagram.mem_iff_lt_colLen.2 ((H.hom_pathIdempotent_eq_zero_iff _).1 h1))
  have h2 : 0 = n := congrArg Prod.fst hj
  omega

include H in
/-- If one row is allowed, the object `X` is not a zero object. -/
theorem id_ne_zero (hn : 1 ≤ n) : 𝟙 X ≠ 0 := by
  intro h
  refine H.id_tensorPow_ne_zero hn 1 ?_
  change 𝟙 (X ⊗ 𝟙_ C) = 0
  rw [← (ρ_ X).hom_inv_id, ← Category.id_comp (ρ_ X).inv, h, Limits.zero_comp, Limits.comp_zero]

end HeckeTower

/-- **Young's graph** with at most `n` rows: the vertices are the Young diagrams with at most `n`
rows. -/
@[ext]
structure YoungGraph (n : ℕ) where
  /-- The Young diagram of a vertex. -/
  diagram : YoungDiagram
  /-- The diagram has at most `n` rows. -/
  colLen_le : diagram.colLen 0 ≤ n

namespace YoungGraph

open Quiver

variable {n m : ℕ}

/-- An arrow of Young's graph adds one cell. -/
instance : Quiver (YoungGraph n) := ⟨fun μ ν => PLift (μ.diagram ⋖ ν.diagram)⟩

/-- The empty Young diagram. -/
def root (n : ℕ) : YoungGraph n :=
  ⟨⊥, not_lt.1 fun h => YoungDiagram.notMem_bot (0, 0)
    (YoungDiagram.mem_iff_lt_colLen.2 (Nat.zero_lt_of_lt h))⟩

/-- There is at most one arrow between two Young diagrams. -/
theorem hom_ext {μ ν : YoungGraph n} (e e' : μ ⟶ ν) : e = e' := by
  obtain ⟨e⟩ := e
  obtain ⟨e'⟩ := e'
  rfl

/-- Arrows out of a Young diagram with the same end are equal. -/
theorem star_ext {μ : YoungGraph n} {e e' : Star μ} (h : e.1.diagram = e'.1.diagram) :
    e = e' := by
  obtain ⟨ν, e⟩ := e
  obtain ⟨ν', e'⟩ := e'
  obtain rfl : ν = ν' := YoungGraph.ext h
  rw [hom_ext e e']

/-- Finitely many arrows leave a Young diagram. -/
noncomputable instance (μ : YoungGraph n) : Fintype (Star μ) :=
  Fintype.ofInjective (fun e : Star μ => (⟨e.1.diagram, YoungDiagram.mem_upperCovers.2
    ⟨(YoungDiagram.covBy_iff.1 e.2.down).1, (YoungDiagram.covBy_iff.1 e.2.down).2⟩⟩ :
      {ν // ν ∈ μ.diagram.upperCovers})) fun _ _ h =>
        star_ext (congrArg (fun ν : {ν // ν ∈ μ.diagram.upperCovers} => ν.1) h)

/-- The standard sequence of cells that a path from the empty diagram adds one by one. -/
noncomputable def cellSeq' : ∀ {μ : YoungGraph n} (t : Path (root n) μ),
    {U : YoungDiagram.Std t.length // U.shape = μ.diagram}
  | _, .nil => ⟨(default : YoungDiagram.Std 0), YoungDiagram.Std.shape_eq_bot _⟩
  | ν, .cons t e => ⟨(cellSeq' t).1.snoc (ν := ν.diagram) (by rw [(cellSeq' t).2]; exact e.down),
      YoungDiagram.Std.shape_snoc _ _⟩

/-- The standard sequence of cells that a path of length `m` from the empty diagram adds one by
one. -/
noncomputable def cellSeq {μ : YoungGraph n} (t : Path (root n) μ) (ht : t.length = m) :
    YoungDiagram.Std m :=
  ht ▸ (cellSeq' t).1

/-- The cells of a path form its end. -/
theorem shape_cellSeq {μ : YoungGraph n} (t : Path (root n) μ) (ht : t.length = m) :
    (cellSeq t ht).shape = μ.diagram := by
  subst ht
  exact (cellSeq' t).2

/-- The sequence of cells of a path without its last arrow. -/
theorem trunc_cellSeq_cons {μ ν : YoungGraph n} (t : Path (root n) μ) (ht : t.length = m)
    (e : μ ⟶ ν) (ht' : (t.cons e).length = m + 1) :
    (cellSeq (t.cons e) ht').trunc = cellSeq t ht := by
  subst ht
  exact YoungDiagram.Std.trunc_snoc _ _

/-- A path is determined by its sequence of cells. -/
theorem sigma_eq_of_cellSeq_eq {μ ν : YoungGraph n} (s : Path (root n) μ) (t : Path (root n) ν)
    (hs : s.length = m) (ht : t.length = m) (h : cellSeq s hs = cellSeq t ht) :
    (⟨μ, s⟩ : Σ ρ, Path (root n) ρ) = ⟨ν, t⟩ := by
  induction s generalizing m ν with
  | nil =>
    subst hs
    cases t with
    | nil => rfl
    | cons t e => exact absurd ht (Nat.succ_ne_zero _)
  | cons s e ih =>
    subst hs
    cases t with
    | nil => exact absurd ht.symm (Nat.succ_ne_zero _)
    | cons t e' =>
      have ht' : t.length = s.length := Nat.succ_injective ht
      have h1 := ih t rfl ht' ((trunc_cellSeq_cons s rfl e rfl).symm.trans
        ((congrArg YoungDiagram.Std.trunc h).trans (trunc_cellSeq_cons t ht' e' ht)))
      have h2 := (shape_cellSeq (s.cons e) rfl).symm.trans
        ((congrArg YoungDiagram.Std.shape h).trans (shape_cellSeq (t.cons e') ht))
      cases h1
      obtain rfl := YoungGraph.ext h2
      rw [hom_ext e e']

end YoungGraph

namespace HeckeTower

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {q : k} {hq : IsGeneric q}
  {n : ℕ} {X : C} (H : HeckeTower hq n X)

open YoungGraph Quiver

/-- The path idempotent of a path in Young's graph, with one more factor on the right, is the sum
over all ways to go on. -/
theorem addStrand_hom_pathIdempotent {m : ℕ} {μ : YoungGraph n} (t : Path (root n) μ)
    (ht : t.length = m) : addStrand (H.hom m (pathIdempotent hq (cellSeq t ht))) =
      ∑ e : Star μ,
        H.hom (m + 1) (pathIdempotent hq (cellSeq (t.cons e.2) (congrArg (· + 1) ht))) := by
  rw [← H.hom_incl, incl_pathIdempotent, map_sum]
  refine (Finset.sum_of_injOn
    (fun e : Star μ => cellSeq (t.cons e.2) (congrArg (· + 1) ht)) ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro e _ e' _ h
    refine star_ext ?_
    rw [← shape_cellSeq (t.cons e.2) (congrArg (· + 1) ht),
      ← shape_cellSeq (t.cons e'.2) (congrArg (· + 1) ht)]
    exact congrArg YoungDiagram.Std.shape h
  · intro e _
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, trunc_cellSeq_cons t ht e.2 _⟩)
  · intro V hV hV'
    rw [hom_pathIdempotent_eq_zero_iff]
    by_contra hn
    refine hV' ?_
    have h1 : V.trunc = cellSeq t ht := (Finset.mem_filter.1 hV).2
    have h2 : μ.diagram ⋖ V.shape := by
      rw [← shape_cellSeq t ht, ← h1]
      exact V.shape_trunc_covBy
    exact ⟨⟨⟨V.shape, not_lt.1 hn⟩, ⟨h2⟩⟩, Finset.mem_coe.2 (Finset.mem_univ _),
      YoungDiagram.Std.ext_trunc_shape ((trunc_cellSeq_cons t ht _ _).trans h1.symm)
        (shape_cellSeq _ _)⟩

include H in
/-- The object `X` may be moved from the left of all endomorphisms of a tensor power to their
right: the product of all generators of the Hecke algebra on one more strand does it. -/
theorem exists_swap (m : ℕ) : ∃ s : X ⊗ tensorPow X m ≅ tensorPow X m ⊗ X,
    ∀ f : tensorPow X m ⟶ tensorPow X m, X ◁ f ≫ s.hom = s.hom ≫ f ▷ X := by
  obtain ⟨y, hy, hy'⟩ := isUnit_iff_exists.1
    (HeckeAlgebraB.isUnit_braidElt (q - 1) q (IsUnit.mk0 q hq.1) m)
  let e : X ⊗ tensorPow X m ≅ X ⊗ tensorPow X m :=
    { hom := H.hom (m + 1) (HeckeAlgebraB.braidElt (q - 1) q m)
      inv := H.hom (m + 1) y
      hom_inv_id := (H.hom_mul (m + 1) _ _).symm.trans (by rw [hy', map_one]; rfl)
      inv_hom_id := (H.hom_mul (m + 1) _ _).symm.trans (by rw [hy, map_one]; rfl) }
  refine ⟨e ≪≫ (tensorPowShift X m).symm, fun f => ?_⟩
  obtain ⟨x, rfl⟩ := H.surjective m f
  have h := congrArg (H.hom (m + 1)) (HeckeAlgebraB.braidElt_mul_shiftOne (q - 1) q m x)
  rw [hom_mul, hom_mul, hom_shiftOne, hom_incl] at h
  have key : ∀ {P Q : C} (s : P ⊗ X ≅ Q) (u v : Q ⟶ Q) (f : P ⟶ P),
      u ≫ v = v ≫ s.inv ≫ f ▷ X ≫ s.hom → u ≫ v ≫ s.inv = (v ≫ s.inv) ≫ f ▷ X := by
    intro P Q s u v f h
    rw [← Category.assoc, h]
    simp
  exact key (tensorPowShift X m) _ _ _ h

/-- **The path idempotents of a Hecke tower.** The path idempotents of the Hecke algebras act on the
tensor powers of `X` as a system of path idempotents for Young's graph with at most `n` rows. -/
noncomputable def pathIdempotents : PathIdempotents k X (root n) where
  idem t _ ht := H.hom _ (pathIdempotent hq (cellSeq t ht))
  idem_nil :=
    have key : ∀ U : YoungDiagram.Std 0, H.hom 0 (pathIdempotent hq U) = 𝟙 (tensorPow X 0) := by
      intro U
      have h := sum_pathIdempotent hq (m := 0)
      rw [Fintype.sum_unique] at h
      rw [Subsingleton.elim U default, h, map_one]
      rfl
    key _
  addStrand_idem t _ ht := H.addStrand_hom_pathIdempotent t ht
  idem_comp_self t _ ht := by rw [← H.hom_mul, pathIdempotent_mul_self]
  idem_ne_zero {μ} t _ ht := by
    rw [Ne, hom_pathIdempotent_eq_zero_iff, shape_cellSeq]
    exact not_lt.2 μ.2
  idem_comp_of_ne {μ s t} h _ hs ht := by
    rw [← H.hom_mul, pathIdempotent_mul_of_ne, map_zero]
    intro h'
    have h1 := sigma_eq_of_cellSeq_eq t s ht hs h'
    cases h1
    exact h rfl
  exists_eq_smul t m ht f := by
    obtain ⟨x, rfl⟩ := H.surjective m f
    obtain ⟨c, hc⟩ := exists_pathIdempotent_mul_mul_eq_smul hq (cellSeq t ht) x
    refine ⟨c, ?_⟩
    rw [← H.hom_mul, ← H.hom_mul, hc, map_smul]
  equivalent s t m hs ht := by
    obtain ⟨a, b, h, h'⟩ := exists_mul_eq_pathIdempotent hq
      ((shape_cellSeq t ht).trans (shape_cellSeq s hs).symm)
    exact ⟨H.hom m a, H.hom m b, by rw [← H.hom_mul, h'], by rw [← H.hom_mul, h]⟩
  idem_comp_comp_of_ne {μ ν} h s t m hs ht f := by
    obtain ⟨x, rfl⟩ := H.surjective m f
    rw [← H.hom_mul, ← H.hom_mul, pathIdempotent_mul_mul_of_shape_ne, map_zero]
    rw [shape_cellSeq, shape_cellSeq]
    exact fun h' => h (YoungGraph.ext h').symm

end HeckeTower

end Published5.KazhdanWenzl
