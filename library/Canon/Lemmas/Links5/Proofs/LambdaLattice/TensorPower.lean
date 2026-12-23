import Canon.Lemmas.Links5.Proofs.LambdaLattice.Parity
import Canon.Lemmas.Links5.Proofs.LambdaLattice.UnitaryAction

/-!
# Alternating products and tensor powers

An isomorphism `b` of `conj.obj X = X ⊗ X̄` with an object `A` identifies the alternating products
of `2 n` factors with the tensor powers of `A`. If `A` is the internal endomorphism object of `X`
and `b` carries its evaluation to the adjoint of `r`, the structure maps of `A` become those of the
solution.
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Canon (tensorPow tensorPowSuccIso)
open Canon.Subfactor.StandardLambdaLattice (evalLast insertLast mulFirst)

section Power

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u} [Category.{v} M]
  [MonoidalLeftAction C M] {X : M} {conj : M ⥤ C} [conj.LeftLinear C]

theorem evenLeft_succ_hom (n : ℕ) : (evenLeft C X conj (n + 1)).hom =
    conj.map ((evenLeft C X conj n).hom ⊵ₗ X ≫ (αₗ (conj.obj X) (evenObj C X conj n) X).hom) ≫
      (conjMul conj (conj.obj X) (evenObj C X conj n ⊙ₗ X)).inv :=
  rfl

variable {A : C} (b : conj.obj X ≅ A)

/-- The alternating product of `2 n` factors is the tensor power of `A ≅ X ⊗ X̄`. -/
noncomputable def evenPower : ∀ n : ℕ, evenObj C X conj n ≅ tensorPow A n
  | 0 => Iso.refl _
  | n + 1 => evenLeft C X conj n ≪≫ whiskerRightIso b (evenObj C X conj n) ≪≫
      whiskerLeftIso A (evenPower n)

/-- Tensoring with `X ⊗ X̄` on the right is the next tensor power. -/
theorem conjMul_comp_evenPower (n : ℕ) :
    (conjMul conj (evenObj C X conj n) X).hom ≫ (evenPower b (n + 1)).hom =
      (evenPower b n).hom ▷ conj.obj X ≫ tensorPow A n ◁ b.hom ≫ (tensorPowSuccIso A n).hom := by
  induction n with
  | zero =>
    change (conjMul conj (𝟙_ C) X).hom ≫ (conj.map (λₗ[C] X).hom ≫ (ρ_ (conj.obj X)).inv) ≫
      b.hom ▷ 𝟙_ C ≫ A ◁ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ▷ conj.obj X ≫ 𝟙_ C ◁ b.hom ≫ (λ_ A).hom ≫ (ρ_ A).inv
    rw [whiskerLeft_id, Category.comp_id, Category.assoc,
      reassoc_of% (conjMul_unitality (conj := conj) X), id_whiskerRight, Category.id_comp]
    simp
  | succ n ih =>
    change (conjMul conj (evenObj C X conj (n + 1)) X).hom ≫ (evenLeft C X conj (n + 1)).hom ≫
        b.hom ▷ evenObj C X conj (n + 1) ≫ A ◁ (evenPower b (n + 1)).hom =
      ((evenLeft C X conj n).hom ≫ b.hom ▷ evenObj C X conj n ≫ A ◁ (evenPower b n).hom) ▷
        conj.obj X ≫ (A ⊗ tensorPow A n) ◁ b.hom ≫ (α_ A (tensorPow A n) A).hom ≫
          A ◁ (tensorPowSuccIso A n).hom
    rw [evenLeft_succ_hom, conj.map_comp, Category.assoc, Category.assoc,
      ← reassoc_of% (conjMul_naturality_left (conj := conj) (evenLeft C X conj n).hom X),
      reassoc_of% (conjMul_associativity (conj := conj) (conj.obj X) (evenObj C X conj n) X),
      Iso.hom_inv_id_assoc, whisker_exchange_assoc, ← whiskerLeft_comp, ih]
    simp

theorem evenPower_succ_comp (n : ℕ) :
    (evenPower b (n + 1)).hom ≫ (tensorPowSuccIso A n).inv =
      (conjMul conj (evenObj C X conj n) X).inv ≫ (evenPower b n).hom ▷ conj.obj X ≫
        tensorPow A n ◁ b.hom := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, ← conjMul_comp_evenPower,
    Iso.inv_hom_id_assoc]

end Power

section Solution

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M] [DaggerCategory M] {X : M} {conj : M ⥤ C} [conj.LeftLinear C]
  {rbar : ∀ c : C, c ⟶ conj.obj (c ⊙ₗ X)} {r : ∀ m : M, m ⟶ conj.obj m ⊙ₗ X} {d : ℝ}
  {U : Canon.UnitaryModuleStructure C M}

/-- The first conjugate equation, with adjoints. -/
theorem IsSolution.rbar_action_comp (h : IsSolution X conj rbar r d) (hU : HasDaggers U) (c : C) :
    rbar c ⊵ₗ X ≫ dagger (r (c ⊙ₗ X)) = 𝟙 (c ⊙ₗ X) := by
  have h1 := congrArg dagger (h.r_comp c)
  rwa [dagger_comp, hU.dagger_actionHomLeft, dagger_dagger, dagger_id] at h1

/-- A morphism to `conj m` is determined by its action on `X`, followed by the adjoint of `r`. -/
theorem IsSolution.rbar_comp_map (h : IsSolution X conj rbar r d) {c : C} {m : M}
    (f : c ⟶ conj.obj m) : rbar c ≫ conj.map (f ⊵ₗ X ≫ dagger (r m)) = f := by
  rw [conj.map_comp, ← reassoc_of% (h.naturality_rbar f), h.rbar_comp, Category.comp_id]

theorem IsSolution.rbar_comp_map_action_comp (h : IsSolution X conj rbar r d) (hU : HasDaggers U)
    {c : C} (g : c ⊙ₗ X ⟶ X) : (rbar c ≫ conj.map g) ⊵ₗ X ≫ dagger (r X) = g := by
  rw [comp_actionHomLeft, Category.assoc, h.naturality_dagger_r hU,
    reassoc_of% (h.rbar_action_comp hU c)]

/-- The object `conj.obj X = X ⊗ X̄` of `C` is the internal endomorphism object of `X`, through the
adjoint of `r`. -/
def endRep (h : IsSolution X conj rbar r d) (hU : HasDaggers U) :
    ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy (conj.obj X) where
  homEquiv {c} :=
    { toFun := fun f => (f ⊵ₗ X ≫ dagger (r X) : c ⊙ₗ X ⟶ X)
      invFun := fun g => rbar c ≫ conj.map (g : c ⊙ₗ X ⟶ X)
      left_inv := fun f => h.rbar_comp_map f
      right_inv := fun g => h.rbar_comp_map_action_comp hU g }
  homEquiv_comp {c c'} f g := by
    change (f ≫ g) ⊵ₗ X ≫ dagger (r X) = f ⊵ₗ X ≫ g ⊵ₗ X ≫ dagger (r X)
    rw [comp_actionHomLeft, Category.assoc]

/-- The unit of the internal endomorphism object gives `rbar`. -/
theorem IsSolution.rbar_eq (h : IsSolution X conj rbar r d) (c : C) : rbar c =
    (ρ_ c).inv ≫ c ◁ (rbar (𝟙_ C) ≫ conj.map (λₗ[C] X).hom) ≫ (conjMul conj c X).hom := by
  have h1 := h.naturality_rbar (ρ_ c).inv
  have h2 : rbar c = (ρ_ c).inv ≫ rbar (c ⊗ 𝟙_ C) ≫ conj.map ((ρ_ c).hom ⊵ₗ X) := by
    rw [reassoc_of% h1, ← conj.map_comp, ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft,
      conj.map_id, Category.comp_id]
  rw [h2, h.rbar_tensor, rightUnitor_actionHom, whiskerLeft_comp, Category.assoc, Category.assoc,
    Category.assoc, conjMul_naturality_right, ← conj.map_comp, Iso.inv_hom_id_assoc]

variable {A : C} (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) (b : conj.obj X ≅ A)

/-- The evaluation of an internal endomorphism object. -/
def evalMap : A ⊙ₗ X ⟶ X := e.homEquiv (𝟙 A)

/-- The morphism to the internal endomorphism object with a given action on `X`. -/
def transpose {c : C} (g : c ⊙ₗ X ⟶ X) : c ⟶ A := e.homEquiv.symm g

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [Preadditive M] [Linear ℂ M]
  [DaggerCategory M] in
theorem transpose_eq_iff {c : C} {g : c ⊙ₗ X ⟶ X} {f : c ⟶ A} :
    transpose e g = f ↔ f ⊵ₗ X ≫ evalMap e = g :=
  (Equiv.symm_apply_eq e.homEquiv).trans
    ((Eq.congr_right (e.homEquiv_eq f)).trans eq_comm)

/-- The isomorphism `b` carries the evaluation of the internal endomorphism object `A` of `X` to the
adjoint of `r`. -/
def IsComparison (r : ∀ m : M, m ⟶ conj.obj m ⊙ₗ X) : Prop :=
  b.hom ⊵ₗ X ≫ evalMap e = dagger (r X)

variable {e b} (h : IsSolution X conj rbar r d) (hU : HasDaggers U) (hb : IsComparison e b r)

include h hU in
/-- An internal endomorphism object is isomorphic to `X ⊗ X̄`, with its evaluation. -/
theorem exists_isComparison (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) :
    ∃ b : conj.obj X ≅ A, IsComparison e b r := by
  refine ⟨(endRep h hU).uniqueUpToIso e, (transpose_eq_iff e).1 ?_⟩
  refine congrArg e.homEquiv.symm (?_ : dagger (r X) = 𝟙 (conj.obj X) ⊵ₗ X ≫ dagger (r X))
  rw [id_actionHomLeft, Category.id_comp]

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [conj.LeftLinear C] in
include hb in
/-- The morphism to `A` with a given action on `X`, through `X ⊗ X̄`. -/
theorem IsComparison.transpose_eq {c : C} {f : c ⟶ conj.obj X} {g : c ⊙ₗ X ⟶ X}
    (hf : f ⊵ₗ X ≫ dagger (r X) = g) : transpose e g = f ≫ b.hom := by
  rw [transpose_eq_iff, comp_actionHomLeft, Category.assoc, ← hf]
  exact congrArg (f ⊵ₗ X ≫ ·) hb

include h hU hb in
/-- The evaluation of the last factor is the adjoint of `r`. -/
theorem evenPower_comp_evalLast (n : ℕ) :
    (evenPower b (n + 1)).hom ⊵ₗ X ≫ evalLast e n =
      dagger (r (evenObj C X conj n ⊙ₗ X)) ≫ (evenPower b n).hom ⊵ₗ X := by
  have h1 : evalLast e n = (tensorPowSuccIso A n).inv ⊵ₗ X ≫ (αₗ (tensorPow A n) A X).hom ≫
    tensorPow A n ⊴ₗ evalMap e := rfl
  rw [h1, ← comp_actionHomLeft_assoc, evenPower_succ_comp, h.dagger_r_action hU,
    comp_actionHomLeft, comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp, show b.hom ⊵ₗ X ≫ evalMap e = _ from hb, action_exchange]

include h hU hb in
/-- The insertion of the unit as last factor is `rbar`. -/
theorem evenPower_comp_insertLast (n : ℕ) :
    (evenPower b n).hom ≫ insertLast e n =
      rbar (evenObj C X conj n) ≫ (evenPower b (n + 1)).hom := by
  have h1 : insertLast e n = (ρ_ (tensorPow A n)).inv ≫
      tensorPow A n ◁ ((rbar (𝟙_ C) ≫ conj.map (λₗ[C] X).hom) ≫ b.hom) ≫
        (tensorPowSuccIso A n).hom := by
    rw [← hb.transpose_eq (h.rbar_comp_map_action_comp hU _)]
    rfl
  rw [h1, h.rbar_eq (evenObj C X conj n), whiskerLeft_comp]
  simp only [Category.assoc]
  rw [conjMul_comp_evenPower, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

include h hU in
/-- The multiplication of the internal endomorphism object evaluates the middle factors. -/
theorem altMul_action_comp : altMul (dagger (r X)) ⊵ₗ X ≫ dagger (r X) =
    (αₗ (conj.obj X) (conj.obj X) X).hom ≫ conj.obj X ⊴ₗ dagger (r X) ≫ dagger (r X) := by
  change ((conjMul conj (conj.obj X) X).hom ≫ conj.map (dagger (r X))) ⊵ₗ X ≫ dagger (r X) = _
  rw [comp_actionHomLeft, Category.assoc, h.naturality_dagger_r hU, h.dagger_r_action hU,
    Category.assoc, Category.assoc, hom_inv_actionHomLeft_assoc]

include h hU hb in
/-- The isomorphism `b` carries the multiplication of `A` to the one of `X ⊗ X̄`. -/
theorem IsComparison.comp_mul : conj.obj X ◁ b.hom ≫ b.hom ▷ A ≫
      transpose e ((αₗ A A X).hom ≫ A ⊴ₗ evalMap e ≫ evalMap e) =
    altMul (dagger (r X)) ≫ b.hom := by
  rw [← hb.transpose_eq (altMul_action_comp h hU), eq_comm, transpose_eq_iff, comp_actionHomLeft,
    comp_actionHomLeft, Category.assoc, Category.assoc, (transpose_eq_iff e).1 rfl,
    whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [action_exchange_assoc, ← actionHomRight_comp_assoc]
  rw [show b.hom ⊵ₗ X ≫ evalMap e = _ from hb, ← action_exchange_assoc,
    show b.hom ⊵ₗ X ≫ evalMap e = _ from hb]

include h hU hb in
/-- The action of `X ⊗ X̄` on the first factor is the multiplication of the internal endomorphism
object. -/
theorem evenPower_comp_mulFirst (n : ℕ) :
    conj.obj X ◁ (evenPower b (n + 1)).hom ≫ b.hom ▷ tensorPow A (n + 1) ≫ mulFirst e n =
      evenAct (dagger (r X)) n ≫ (evenPower b (n + 1)).hom := by
  have key : ∀ {B A Z E P : C} (l : Z ≅ B ⊗ E) (f : B ⟶ A) (t : E ⟶ P) (m : A ⊗ A ⟶ A)
      (m' : B ⊗ B ⟶ B), B ◁ f ≫ f ▷ A ≫ m = m' ≫ f →
      B ◁ (l.hom ≫ f ▷ E ≫ A ◁ t) ≫ f ▷ (A ⊗ P) ≫ (α_ A A P).inv ≫ m ▷ P =
        (B ◁ l.hom ≫ (α_ B B E).inv ≫ m' ▷ E ≫ l.inv) ≫ l.hom ≫ f ▷ E ≫ A ◁ t := by
    intro B A Z E P l f t m m' hm
    have h1 : m' ▷ E ≫ f ▷ E = (B ◁ f ≫ f ▷ A ≫ m) ▷ E := by rw [hm, comp_whiskerRight]
    have h2 : A ◁ A ◁ t ≫ (α_ A A P).inv ≫ m ▷ P = (α_ A A E).inv ≫ m ▷ E ≫ A ◁ t := by
      rw [← whisker_exchange]
      simp
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]
    rw [reassoc_of% h1, whisker_exchange_assoc, h2]
    simp
  exact key (evenLeft C X conj n) b.hom (evenPower b n).hom _ _ (hb.comp_mul h hU)

include h hU in
/-- The first two factors split off by a unitary. -/
theorem dagger_evenLeft_hom (n : ℕ) :
    dagger (evenLeft C X conj n).hom = (evenLeft C X conj n).inv := by
  induction n with
  | zero =>
    change dagger (conj.map (λₗ[C] X).hom ≫ (ρ_ (conj.obj X)).inv) =
      (ρ_ (conj.obj X)).hom ≫ conj.map (λₗ[C] X).inv
    rw [dagger_comp, ← h.map_dagger, hU.dagger_actionUnitIso_hom,
      dagger_inv_of_dagger_hom _ (hU.dagger_rightUnitor_hom _)]
  | succ n ih =>
    rw [← Iso.comp_hom_eq_id, evenLeft_succ_hom, dagger_comp, ← h.map_dagger, dagger_comp,
      hU.dagger_actionAssocIso_hom, hU.dagger_actionHomLeft, ih,
      dagger_inv_of_dagger_hom _ (h.dagger_conjMul _ _), Category.assoc, ← conj.map_comp_assoc,
      Category.assoc, inv_hom_actionHomLeft_assoc, Iso.inv_hom_id, conj.map_id, Category.id_comp,
      Iso.hom_inv_id]

include h hU in
/-- The comparison with the tensor powers is unitary if `b` is. -/
theorem dagger_evenPower_hom (hb' : dagger b.hom = b.inv) (n : ℕ) :
    dagger (evenPower b n).hom = (evenPower b n).inv := by
  induction n with
  | zero => exact dagger_id _
  | succ n ih =>
    change dagger ((evenLeft C X conj n).hom ≫ b.hom ▷ evenObj C X conj n ≫
      A ◁ (evenPower b n).hom) = (A ◁ (evenPower b n).inv ≫ b.inv ▷ evenObj C X conj n) ≫
        (evenLeft C X conj n).inv
    rw [dagger_comp, dagger_comp, hU.dagger_whiskerLeft, hU.dagger_whiskerRight, ih, hb',
      dagger_evenLeft_hom h hU]

end Solution

end Links5
