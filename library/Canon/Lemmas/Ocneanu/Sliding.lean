/-
The sliding lemma for weighted sums of partial traces over a frame of split objects.
-/
import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.SquaredNorm.Decomp
import Canon.Lemmas.SquaredNorm.Twist
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# The sliding lemma

Let `S i` be a finite family of split, pairwise disjoint objects of a `k`-linear monoidal
category with two-sided duals `S' i`, the duals forming such a family too, and let `w i` be
scalars. For a family `t U : U ⊗ B ⟶ U ⊗ B'` natural in `U` the weighted sum of partial traces
`∑ i, w i • tr_{S i} (t (S i))` is an averaging operator. The sliding lemma
`TensorCat.Ocneanu.sum_smul_leftPartialTrace_tensor` says that an object `X` may be pulled out
of the first variable,

`∑ i, w i • tr_{S i} (t (S i ⊗ X)) = X ◁ ∑ j, w j • tr_{S j} (t (S j))`,

as soon as the objects `S i ⊗ X` and `X ⊗ S' j` decompose into members of the two families and
the weights are linked: `w i * s = w j * t` whenever `S j` occurs in some `S i ⊗ X` and
`s • d i = t • d j`, where `d i` is the right trace of the identity of `S i`.

This is the one step of the averaging homotopy for the Davydov–Yetter complex of a multifusion
category that is not formal (Etingof–Nikshych–Ostrik, On fusion categories, Section 7). No
pivotal structure, simple unit or characteristic assumption is used.

## Proof

Decompose `S i ⊗ X` with inclusions `ι : S j ⟶ S i ⊗ X` and projections `π`. Bending with the
pairings turns them into `bendHom ι : S' i ⟶ X ⊗ S' j` and `bendProj π : X ⊗ S' j ⟶ S' i`, and
the partial trace over `S i` of `t (S j)` conjugated by `π`, `ι` becomes `slide` of the
endomorphism `bendProj π ≫ bendHom ι` of `X ⊗ S' j` (`leftPartialTrace_conj`). The trace
identity `leftTrace_bendHom_comp_bendProj` and the link condition make the bent morphisms
orthogonal with the weights (`smul_bendHom_comp_bendProj`), and since bending is bijective they
exhaust `X ⊗ S' j` (`sum_smul_bendProj_comp_bendHom`).
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat.Ocneanu

section Bend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Bending a morphism `f : B ⟶ A ⊗ X` into `A' ⟶ X ⊗ B'`: first with the evaluation of the
pairing `(A, A')`, then with the coevaluation of the pairing `(B, B')`. -/
def bendHom (A A' B B' : C) [ExactPairing A A'] [ExactPairing B B'] (X : C) :
    (B ⟶ A ⊗ X) ≃ (A' ⟶ X ⊗ B') :=
  (tensorLeftHomEquiv B A A' X).symm.trans (tensorRightHomEquiv A' B B' X)

/-- Bending a morphism `p : A ⊗ X ⟶ B` into `X ⊗ B' ⟶ A'`: first with the coevaluation of the
pairing `(A', A)`, then with the evaluation of the pairing `(B', B)`. -/
def bendProj (A A' B B' : C) [ExactPairing A' A] [ExactPairing B' B] (X : C) :
    (A ⊗ X ⟶ B) ≃ (X ⊗ B' ⟶ A') :=
  (tensorLeftHomEquiv X A' A B).trans (tensorRightHomEquiv X B' B A').symm

variable (A A' B B' : C) [ExactPairing A A'] [ExactPairing A' A] [ExactPairing B B']
  [ExactPairing B' B]

/-- The bent morphisms compose to the partial trace over `B` of the half-bent ones. -/
theorem bendHom_comp_bendProj {X : C} (f : B ⟶ A ⊗ X) (p : A ⊗ X ⟶ B) :
    bendHom A A' B B' X f ≫ bendProj A A' B B' X p =
      Pivotal.rightPartialTrace B B'
        ((tensorLeftHomEquiv B A A' X).symm f ≫ tensorLeftHomEquiv X A' A B p) := by
  simp [bendHom, bendProj, tensorRightHomEquiv, Pivotal.rightPartialTrace]

/-- **Trace identity.** The left trace of the composite of the bent morphisms is the right
trace of the composite of the original ones. -/
theorem leftTrace_bendHom_comp_bendProj {X : C} (f : B ⟶ A ⊗ X) (p : A ⊗ X ⟶ B) :
    Pivotal.leftTrace A' A (bendHom A A' B B' X f ≫ bendProj A A' B B' X p) =
      Pivotal.rightTrace B B' (f ≫ p) := by
  rw [bendHom_comp_bendProj, ← Pivotal.rightTrace_leftPartialTrace A' A B B']
  congr 1
  have h1 : tensorLeftHomEquiv B A A' X ((tensorLeftHomEquiv B A A' X).symm f) = f :=
    Equiv.apply_symm_apply _ _
  have h2 : (tensorLeftHomEquiv X A' A B).symm (tensorLeftHomEquiv X A' A B p) = p :=
    Equiv.symm_apply_apply _ _
  conv_rhs => rw [← h1, ← h2]
  simp [tensorLeftHomEquiv, Pivotal.leftPartialTrace]

/-- The morphism `X ⊗ V ⟶ X ⊗ W` obtained from `u : B ⊗ V ⟶ B ⊗ W` and an endomorphism `e` of
`X ⊗ B'`: the strand `B` of `u` is closed on the left through the dual `B'`, and `e` is
applied to `X ⊗ B'` between `u` and the evaluation. For `e = 𝟙` this is `X ◁` the left partial
trace of `u`. -/
def slide {X V W : C} (e : X ⊗ B' ⟶ X ⊗ B') (u : B ⊗ V ⟶ B ⊗ W) : X ⊗ V ⟶ X ⊗ W :=
  X ◁ ((λ_ V).inv ≫ η_ B' B ▷ V ≫ (α_ B' B V).hom ≫ B' ◁ u) ≫ (α_ X B' (B ⊗ W)).inv ≫
    e ▷ (B ⊗ W) ≫ (α_ X B' (B ⊗ W)).hom ≫ X ◁ ((α_ B' B W).inv ≫ ε_ B B' ▷ W ≫ (λ_ W).hom)

/-- For the identity of `X ⊗ B'`, `slide` is the left partial trace whiskered by `X`. -/
theorem slide_id {X V W : C} (u : B ⊗ V ⟶ B ⊗ W) :
    slide B B' (𝟙 (X ⊗ B')) u = X ◁ Pivotal.leftPartialTrace B B' u := by
  simp [slide, Pivotal.leftPartialTrace]

/-- The left partial trace over `A` of `u` conjugated by `p : A ⊗ X ⟶ B` and `f : B ⟶ A ⊗ X`,
in terms of the bent morphisms. -/
theorem leftPartialTrace_conj {X V W : C} (p : A ⊗ X ⟶ B) (u : B ⊗ V ⟶ B ⊗ W)
    (f : B ⟶ A ⊗ X) :
    Pivotal.leftPartialTrace A A'
        ((α_ A X V).inv ≫ p ▷ V ≫ u ≫ f ▷ W ≫ (α_ A X W).hom) =
      slide B B' (bendProj A A' B B' X p ≫ bendHom A A' B B' X f) u := by
  have hκ : tensorLeftHomEquiv X A' A B p =
      tensorRightHomEquiv X B' B A' (bendProj A A' B B' X p) :=
    (Equiv.apply_symm_apply _ _).symm
  have hθ : (tensorLeftHomEquiv B A A' X).symm f =
      (tensorRightHomEquiv A' B B' X).symm (bendHom A A' B B' X f) :=
    (Equiv.symm_apply_apply _ _).symm
  generalize bendProj A A' B B' X p = κ at hκ ⊢
  generalize bendHom A A' B B' X f = θ at hθ ⊢
  calc
    _ = tensorLeftHomEquiv X A' A B p ▷ V ≫ (α_ A' B V).hom ≫ A' ◁ u ≫ (α_ A' B W).inv ≫
          (tensorLeftHomEquiv B A A' X).symm f ▷ W := by
      dsimp only [Pivotal.leftPartialTrace, tensorLeftHomEquiv, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ η_ B' B ▷ V ⊗≫ (κ ▷ (B ⊗ V) ≫ A' ◁ u) ⊗≫ θ ▷ B ▷ W ⊗≫
          X ◁ ε_ B B' ▷ W ⊗≫ 𝟙 _ := by
      rw [hκ, hθ]
      dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      dsimp only [slide]
      monoidal

end Bend

section Linear

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

section

variable (A A' B B' : C) [ExactPairing A A'] [ExactPairing B B']

omit [Linear k C] [MonoidalLinear k C] in
/-- Bending is additive. -/
theorem bendHom_add {X : C} (f g : B ⟶ A ⊗ X) :
    bendHom A A' B B' X (f + g) = bendHom A A' B B' X f + bendHom A A' B B' X g := by
  simp [bendHom, tensorLeftHomEquiv, tensorRightHomEquiv]

omit [Linear k C] [MonoidalLinear k C] in
/-- Bending the zero morphism gives zero. -/
theorem bendHom_zero {X : C} : bendHom A A' B B' X (0 : B ⟶ A ⊗ X) = 0 := by
  simp [bendHom, tensorLeftHomEquiv, tensorRightHomEquiv]

/-- Bending is `k`-linear. -/
theorem bendHom_smul {X : C} (a : k) (f : B ⟶ A ⊗ X) :
    bendHom A A' B B' X (a • f) = a • bendHom A A' B B' X f := by
  simp [bendHom, tensorLeftHomEquiv, tensorRightHomEquiv]

omit [Linear k C] [MonoidalLinear k C] in
/-- Bending commutes with finite sums. -/
theorem bendHom_sum {X : C} {J : Type*} (s : Finset J) (f : J → (B ⟶ A ⊗ X)) :
    bendHom A A' B B' X (∑ j ∈ s, f j) = ∑ j ∈ s, bendHom A A' B B' X (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bendHom_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bendHom_add, ih]

end

section

variable (B B' : C) [ExactPairing B B'] [ExactPairing B' B]

omit [Linear k C] [MonoidalLinear k C] in
/-- `slide` is additive in the endomorphism. -/
theorem slide_add {X V W : C} (e e' : X ⊗ B' ⟶ X ⊗ B') (u : B ⊗ V ⟶ B ⊗ W) :
    slide B B' (e + e') u = slide B B' e u + slide B B' e' u := by
  simp [slide]

omit [Linear k C] [MonoidalLinear k C] in
/-- `slide` of the zero endomorphism is zero. -/
theorem slide_zero {X V W : C} (u : B ⊗ V ⟶ B ⊗ W) :
    slide B B' (0 : X ⊗ B' ⟶ X ⊗ B') u = 0 := by
  simp [slide]

/-- `slide` is `k`-linear in the endomorphism. -/
theorem slide_smul {X V W : C} (a : k) (e : X ⊗ B' ⟶ X ⊗ B') (u : B ⊗ V ⟶ B ⊗ W) :
    slide B B' (a • e) u = a • slide B B' e u := by
  simp [slide]

omit [Linear k C] [MonoidalLinear k C] in
/-- `slide` commutes with finite sums in the endomorphism. -/
theorem slide_sum {X V W : C} {J : Type*} (s : Finset J) (e : J → (X ⊗ B' ⟶ X ⊗ B'))
    (u : B ⊗ V ⟶ B ⊗ W) :
    slide B B' (∑ j ∈ s, e j) u = ∑ j ∈ s, slide B B' (e j) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [slide_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, slide_add, ih]

end

open SquaredNorm

variable {I : Type*} [Fintype I] (S S' : I → C) [∀ i, ExactPairing (S i) (S' i)]
  [∀ i, ExactPairing (S' i) (S i)]

/-- Orthogonality of the bent inclusions and projections of a decomposition of `S i ⊗ X`,
with the weights. -/
theorem smul_bendHom_comp_bendProj (hS : IsFrame k S) (hS' : IsFrame k S') (w : I → k)
    (link : ∀ (i j : I) (X : C) (f : S j ⟶ S i ⊗ X), f ≠ 0 → ∀ s t : k,
      s • Pivotal.rightTrace (S i) (S' i) (𝟙 (S i)) =
        t • Pivotal.rightTrace (S j) (S' j) (𝟙 (S j)) → w i * s = w j * t)
    {i j : I} {X : C} (D : Decomp S (S i ⊗ X)) (a b : Fin (D.m j)) :
    w i • (bendHom (S i) (S' i) (S j) (S' j) X (D.ι j b) ≫
        bendProj (S i) (S' i) (S j) (S' j) X (D.π j a)) =
      (if a = b then w j else 0) • 𝟙 (S' i) := by
  set g := bendHom (S i) (S' i) (S j) (S' j) X (D.ι j b) ≫
    bendProj (S i) (S' i) (S j) (S' j) X (D.π j a) with hg
  have hgc : g = coeff k g • 𝟙 (S' i) := (hS'.split i).eq_smul g
  have hT := leftTrace_bendHom_comp_bendProj (S i) (S' i) (S j) (S' j) (D.ι j b) (D.π j a)
  rw [← hg, D.ι_π] at hT
  have h1 : Pivotal.leftTrace (S' i) (S i) g =
      coeff k g • Pivotal.rightTrace (S i) (S' i) (𝟙 (S i)) := by
    conv_lhs => rw [hgc, Pivotal.leftTrace_smul]
    congr 1
    simp [Pivotal.leftTrace, Pivotal.rightTrace]
  have h2 : Pivotal.rightTrace (S j) (S' j) (if b = a then 𝟙 (S j) else 0) =
      (if b = a then (1 : k) else 0) • Pivotal.rightTrace (S j) (S' j) (𝟙 (S j)) := by
    split_ifs
    · rw [one_smul]
    · rw [zero_smul, Pivotal.rightTrace_zero]
  have hne : D.ι j b ≠ 0 := by
    intro h0
    have h3 := D.ι_π j b b
    rw [h0, Limits.zero_comp, if_pos rfl] at h3
    exact (hS.split j).id_ne_zero h3.symm
  have h4 := link i j X (D.ι j b) hne (coeff k g) (if b = a then 1 else 0)
    (by rw [← h1, hT, h2])
  rw [hgc, smul_smul, h4]
  congr 1
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg hab, if_neg (Ne.symm hab), mul_zero]

/-- Completeness: the weighted sum over all `i` of the idempotent-like endomorphisms of
`X ⊗ S' j` made of the bent projections and inclusions of decompositions of the `S i ⊗ X` is
`w j` times the identity. -/
theorem sum_smul_bendProj_comp_bendHom (hS : IsFrame k S) (hS' : IsFrame k S') (w : I → k)
    (link : ∀ (i j : I) (X : C) (f : S j ⟶ S i ⊗ X), f ≠ 0 → ∀ s t : k,
      s • Pivotal.rightTrace (S i) (S' i) (𝟙 (S i)) =
        t • Pivotal.rightTrace (S j) (S' j) (𝟙 (S j)) → w i * s = w j * t)
    {X : C} (D : ∀ i, Decomp S (S i ⊗ X)) (j : I) (D' : Decomp S' (X ⊗ S' j)) :
    ∑ i, ∑ a : Fin ((D i).m j), w i • (bendProj (S i) (S' i) (S j) (S' j) X ((D i).π j a) ≫
        bendHom (S i) (S' i) (S j) (S' j) X ((D i).ι j a)) = w j • 𝟙 (X ⊗ S' j) := by
  classical
  set E := ∑ i, ∑ a : Fin ((D i).m j),
    w i • (bendProj (S i) (S' i) (S j) (S' j) X ((D i).π j a) ≫
      bendHom (S i) (S' i) (S j) (S' j) X ((D i).ι j a)) with hE
  have key : ∀ (i : I) (g : S' i ⟶ X ⊗ S' j), g ≫ E = w j • g := by
    intro i g
    obtain ⟨f, rfl⟩ := (bendHom (S i) (S' i) (S j) (S' j) X).surjective g
    have hb : ∀ b : Fin ((D i).m j),
        bendHom (S i) (S' i) (S j) (S' j) X ((D i).ι j b) ≫ E =
          w j • bendHom (S i) (S' i) (S j) (S' j) X ((D i).ι j b) := by
      intro b
      rw [hE, Preadditive.comp_sum, Finset.sum_eq_single i]
      · have h5 : ∀ a : Fin ((D i).m j),
            bendHom (S i) (S' i) (S j) (S' j) X ((D i).ι j b) ≫
              (w i • (bendProj (S i) (S' i) (S j) (S' j) X ((D i).π j a) ≫
                bendHom (S i) (S' i) (S j) (S' j) X ((D i).ι j a))) =
            (if a = b then w j else 0) •
              bendHom (S i) (S' i) (S j) (S' j) X ((D i).ι j a) := by
          intro a
          rw [Linear.comp_smul, ← Category.assoc, ← Linear.smul_comp,
            smul_bendHom_comp_bendProj S S' hS hS' w link (D i) a b, Linear.smul_comp,
            Category.id_comp]
        rw [Preadditive.comp_sum]
        simp only [h5, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · intro i' _ hi'
        rw [Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Linear.comp_smul, ← Category.assoc,
          hS'.disjoint i i' (Ne.symm hi') (_ ≫ _), Limits.zero_comp, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
    conv_lhs => rw [(D i).hom_eq_sum hS f]
    conv_rhs => rw [(D i).hom_eq_sum hS f]
    simp only [bendHom_sum, bendHom_smul, Preadditive.sum_comp, Linear.smul_comp, hb,
      Finset.smul_sum, smul_smul, mul_comm]
  calc
    E = (∑ i, ∑ c, D'.π i c ≫ D'.ι i c) ≫ E := by rw [D'.total, Category.id_comp]
    _ = ∑ i, ∑ c, D'.π i c ≫ (w j • D'.ι i c) := by
      simp only [Preadditive.sum_comp, Category.assoc, key]
    _ = w j • 𝟙 (X ⊗ S' j) := by
      simp only [Linear.comp_smul, ← Finset.smul_sum, D'.total]

/-- **Sliding lemma.** Let `S`, `S'` be frames of split, pairwise disjoint objects, `S' i` a
two-sided dual of `S i`, and `w` weights satisfying the link condition. If the objects
`S i ⊗ X` decompose into members of `S` and the objects `X ⊗ S' j` into members of `S'`, then
for every family `t U : U ⊗ B ⟶ U ⊗ B'` natural in `U` the weighted sum over `i` of the
partial traces over `S i` of `t (S i ⊗ X)` is `X ◁` the weighted sum of the partial traces
of the `t (S j)`. -/
theorem sum_smul_leftPartialTrace_tensor (hS : IsFrame k S) (hS' : IsFrame k S') (w : I → k)
    (link : ∀ (i j : I) (X : C) (f : S j ⟶ S i ⊗ X), f ≠ 0 → ∀ s t : k,
      s • Pivotal.rightTrace (S i) (S' i) (𝟙 (S i)) =
        t • Pivotal.rightTrace (S j) (S' j) (𝟙 (S j)) → w i * s = w j * t)
    (X : C) (hD : ∀ i, Nonempty (Decomp S (S i ⊗ X)))
    (hD' : ∀ j, Nonempty (Decomp S' (X ⊗ S' j))) {B B' : C} (t : ∀ U : C, U ⊗ B ⟶ U ⊗ B')
    (ht : ∀ {U U' : C} (g : U ⟶ U'), g ▷ B ≫ t U' = t U ≫ g ▷ B') :
    ∑ i, w i • Pivotal.leftPartialTrace (S i) (S' i)
        ((α_ (S i) X B).inv ≫ t (S i ⊗ X) ≫ (α_ (S i) X B').hom) =
      X ◁ ∑ j, w j • Pivotal.leftPartialTrace (S j) (S' j) (t (S j)) := by
  have D : ∀ i, Decomp S (S i ⊗ X) := fun i => (hD i).some
  have D' : ∀ j, Decomp S' (X ⊗ S' j) := fun j => (hD' j).some
  have h1 : ∀ i, t (S i ⊗ X) =
      ∑ j, ∑ a, (D i).π j a ▷ B ≫ t (S j) ≫ (D i).ι j a ▷ B' := by
    intro i
    calc
      t (S i ⊗ X) = (∑ j, ∑ a, (D i).π j a ≫ (D i).ι j a) ▷ B ≫ t (S i ⊗ X) := by
        rw [(D i).total, id_whiskerRight, Category.id_comp]
      _ = ∑ j, ∑ a, (D i).π j a ▷ B ≫ (D i).ι j a ▷ B ≫ t (S i ⊗ X) := by
        simp only [sum_whiskerRight, Preadditive.sum_comp, comp_whiskerRight, Category.assoc]
      _ = _ := by simp only [ht]
  have h2 : ∀ i, Pivotal.leftPartialTrace (S i) (S' i)
        ((α_ (S i) X B).inv ≫ t (S i ⊗ X) ≫ (α_ (S i) X B').hom) =
      ∑ j, ∑ a, slide (S j) (S' j)
        (bendProj (S i) (S' i) (S j) (S' j) X ((D i).π j a) ≫
          bendHom (S i) (S' i) (S j) (S' j) X ((D i).ι j a)) (t (S j)) := by
    intro i
    rw [h1 i]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Pivotal.leftPartialTrace_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← leftPartialTrace_conj]
    simp only [Category.assoc]
  calc
    _ = ∑ j, slide (S j) (S' j)
          (∑ i, ∑ a, w i • (bendProj (S i) (S' i) (S j) (S' j) X ((D i).π j a) ≫
            bendHom (S i) (S' i) (S j) (S' j) X ((D i).ι j a))) (t (S j)) := by
      simp only [h2, Finset.smul_sum, slide_sum, slide_smul]
      rw [Finset.sum_comm]
    _ = ∑ j, w j • X ◁ Pivotal.leftPartialTrace (S j) (S' j) (t (S j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sum_smul_bendProj_comp_bendHom S S' hS hS' w link D j (D' j), slide_smul, slide_id]
    _ = _ := by
      simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul]

end Linear

end TensorCat.Ocneanu
