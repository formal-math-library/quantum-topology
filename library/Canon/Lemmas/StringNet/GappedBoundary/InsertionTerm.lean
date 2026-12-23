/-
Operators that insert morphisms at the vertices and resolve the labels of the edges.
-/
import Canon.Lemmas.StringNet.GappedBoundary.Site
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.GappedBoundary.LoopResolution
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Insertions at the vertices, resolved on the edges

An insertion at a labelling `l` gives an object on every edge and sends the spin at every vertex
to a morphism between the objects at its edges; at a vertex outside a chosen set of vertices it
only weighs the ends of the edges by scalars. With a resolution of every object into simple
objects it gives an operator, linear in the morphisms at each end of each edge.

* `StringNet.SurfaceLattice.Insertion`, `StringNet.SurfaceLattice.insertionTerm`: the data and
  one term of the operator.
* `StringNet.SurfaceLattice.sumTerm_dinatural`: the sum over resolutions is dinatural.
* `StringNet.SurfaceLattice.sumTerm_eq_resolved`: it depends only on the endomorphisms along
  the edges.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat
open BoundaryLattice (endEdgeOf leavesOf)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A resolution of the identity of `X` into simple objects, by any finite family. -/
structure Resolution {D : Type u₂} [Category.{v₂} D] [Preadditive D] (X : D) where
  /-- The indices of the family. -/
  index : Type
  [fintype : Fintype index]
  /-- The simple label of a member. -/
  idx : index → SimpleClass D
  /-- The morphism into `X`. -/
  ι : ∀ t, (idx t).out ⟶ X
  /-- The morphism out of `X`. -/
  π : ∀ t, X ⟶ (idx t).out
  total : ∑ t, π t ≫ ι t = 𝟙 X

/-- The family of a resolution is finite. -/
instance {D : Type u₂} [Category.{v₂} D] [Preadditive D] {X : D} (R : Resolution X) :
    Fintype R.index :=
  R.fintype

/-- A chosen resolution of an object of a semisimple category. -/
def someResolution {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
    [IsLocallyFinite k D] [IsSemisimple D] (X : D) : Resolution X where
  index := Fin (nonempty_decomposition_out k X).some.n
  idx := (nonempty_decomposition_out k X).some.idx
  ι := (nonempty_decomposition_out k X).some.ι
  π := (nonempty_decomposition_out k X).some.π
  total := (nonempty_decomposition_out k X).some.total

variable [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

/-- A spin at a bulk vertex composed with one morphism at each of its edges, the one in or the
one out of the pair according to the direction of the edge. -/
def bulkSandwich (split : Bool) {A B D a b c : C} (r₀ : (a ⟶ A) × (A ⟶ a))
    (r₁ : (b ⟶ B) × (B ⟶ b)) (r₂ : (c ⟶ D) × (D ⟶ c)) :
    bulkSpin k split A B D →ₗ[k] bulkSpin k split a b c :=
  match split with
  | true => sandwich k r₀.1 (r₁.2 ⊗ₘ r₂.2)
  | false => sandwich k (r₁.1 ⊗ₘ r₂.1) r₀.2

/-- A spin at a boundary vertex composed with one morphism at each of its edges. -/
def boundarySandwich (split : Bool) {X x : C} {A B a b : M} (r : (x ⟶ X) × (X ⟶ x))
    (r₁ : (a ⟶ A) × (A ⟶ a)) (r₂ : (b ⟶ B) × (B ⟶ b)) :
    boundarySpin k split X A B →ₗ[k] boundarySpin k split x a b :=
  match split with
  | true => sandwich k r₁.1 (r.2 ⊙ₗₘ r₂.2)
  | false => sandwich k (r.1 ⊙ₗₘ r₁.1) r₂.2

namespace SurfaceLattice

variable (C M) {V W E : Type*} (L : SurfaceLattice V W E)

/-- A labelling of the bulk and the boundary edges by simple objects. -/
abbrev Labels : Type _ := (E → SimpleClass C) × (W → SimpleClass M)

/-- Objects on the edges, the maps of the spins of a labelling to the morphisms between them,
and weights of the ends of the edges, for the vertices where nothing is inserted. -/
structure Insertion (l : Labels C M (W := W) (E := E)) where
  /-- The object on a bulk edge. -/
  obj : E → C
  /-- The object on a boundary edge. -/
  bdryObj : W → M
  /-- The map of the spins at a bulk vertex. -/
  bulk (v : V) : bulkSpin k (L.split v) (l.1 (L.leg v 0)).out (l.1 (L.leg v 1)).out
      (l.1 (L.leg v 2)).out →ₗ[k]
    bulkSpin k (L.split v) (obj (L.leg v 0)) (obj (L.leg v 1)) (obj (L.leg v 2))
  /-- The map of the spins at a boundary vertex. -/
  bdry (w : W) : boundarySpin k (L.boundarySplit w) (l.1 (L.boundaryLeg w)).out
      (l.2 (L.next.symm w)).out (l.2 w).out →ₗ[k]
    boundarySpin k (L.boundarySplit w) (obj (L.boundaryLeg w)) (bdryObj (L.next.symm w))
      (bdryObj w)
  /-- The weight of an end where a bulk edge comes in. -/
  endIn (e : E) (y : SimpleClass C) : (y.out ⟶ obj e) →ₗ[k] k
  /-- The weight of an end where a bulk edge leaves. -/
  endOut (e : E) (y : SimpleClass C) : (obj e ⟶ y.out) →ₗ[k] k
  /-- The weight of an end where a boundary edge comes in. -/
  bdryEndIn (w : W) (m : SimpleClass M) : (m.out ⟶ bdryObj w) →ₗ[k] k
  /-- The weight of an end where a boundary edge leaves. -/
  bdryEndOut (w : W) (m : SimpleClass M) : (bdryObj w ⟶ m.out) →ₗ[k] k

variable {k C M L} (act : V → Prop) (actB : W → Prop) {l : Labels C M (W := W) (E := E)}
  (I : L.Insertion k C M l) (l' : Labels C M (W := W) (E := E))
  (ι : ∀ e, (l'.1 e).out ⟶ I.obj e) (π : ∀ e, I.obj e ⟶ (l'.1 e).out)
  (κ : ∀ w, (l'.2 w).out ⟶ I.bdryObj w) (ρ : ∀ w, I.bdryObj w ⟶ (l'.2 w).out)

/-- The weight of an end of a bulk edge. -/
def Insertion.endWeight (x : V × Fin 3 ⊕ W) : k :=
  bif leavesOf L.split L.boundarySplit x then
    I.endOut _ _ (π (endEdgeOf L.leg L.boundaryLeg x))
  else I.endIn _ _ (ι (endEdgeOf L.leg L.boundaryLeg x))

open Classical in
/-- The factor of a term at a bulk vertex. -/
def bulkFactor (v : V) : Module.End k (L.BulkSite k C v) :=
  if act v then
    LinearMap.single k _ (fun i => l'.1 (L.leg v i)) ∘ₗ
      bulkSandwich k (L.split v) (ι (L.leg v 0), π (L.leg v 0)) (ι (L.leg v 1), π (L.leg v 1))
        (ι (L.leg v 2), π (L.leg v 2)) ∘ₗ
      I.bulk v ∘ₗ LinearMap.proj fun i => l.1 (L.leg v i)
  else (I.endWeight l' ι π (.inl (v, 0)) * I.endWeight l' ι π (.inl (v, 1)) *
    I.endWeight l' ι π (.inl (v, 2))) • 1

open Classical in
/-- The factor of a term at a boundary vertex. -/
def bdryFactor (w : W) : Module.End k (L.BoundarySite k C M w) :=
  if actB w then
    LinearMap.single k _ (l'.1 (L.boundaryLeg w), l'.2 (L.next.symm w), l'.2 w) ∘ₗ
      boundarySandwich k (L.boundarySplit w) (ι (L.boundaryLeg w), π (L.boundaryLeg w))
        (κ (L.next.symm w), ρ (L.next.symm w)) (κ w, ρ w) ∘ₗ
      I.bdry w ∘ₗ LinearMap.proj (l.1 (L.boundaryLeg w), l.2 (L.next.symm w), l.2 w)
  else (I.endWeight l' ι π (.inr w) * I.bdryEndIn _ _ (κ (L.next.symm w)) *
    I.bdryEndOut _ _ (ρ w)) • 1

/-- The term of an insertion for morphisms between the objects and simple labels. -/
def insertionTerm : Module.End k (L.Space k C M) :=
  L.siteMap k C M (fun e => relabel k (l.1 e) (l'.1 e)) (fun w => relabel k (l.2 w) (l'.2 w))
    (bulkFactor act I l' ι π) (bdryFactor actB I l' ι π κ ρ)

section Linear

variable {A : Type*} [AddCommGroup A] [Module k A]
  {fE : E → Module.End k (SimpleClass C → k)} {fW : W → Module.End k (SimpleClass M → k)}

/-- An operator made of site operators is linear in a parameter of one bulk vertex. -/
theorem isLinearMap_siteMap_bulk (v : V) (fV : A → ∀ v, Module.End k (L.BulkSite k C v))
    (fB : ∀ w, Module.End k (L.BoundarySite k C M w)) (hne : ∀ a v', v' ≠ v → fV a v' = fV 0 v')
    (hv : IsLinearMap k fun a => fV a v) :
    IsLinearMap k fun a => L.siteMap k C M fE fW (fV a) fB := by
  classical
  have h : ∀ a, fV a = Function.update (fV 0) v (fV a v) := fun a => by
    funext v'
    rcases eq_or_ne v' v with rfl | hv'
    · simp
    · simp [hv', hne a v' hv']
  constructor <;> intros
  · rw [siteMap, h, hv.map_add, PiTensorProduct.map_update_add]
    simp only [← h, siteMap, TensorProduct.map_add_left, TensorProduct.map_add_right]
    rfl
  · rw [siteMap, h, hv.map_smul, PiTensorProduct.map_update_smul]
    simp only [← h, siteMap, TensorProduct.map_smul_left, TensorProduct.map_smul_right]
    rfl

/-- An operator made of site operators is linear in a parameter of one boundary vertex. -/
theorem isLinearMap_siteMap_bdry (w : W) (fV : ∀ v, Module.End k (L.BulkSite k C v))
    (fB : A → ∀ w, Module.End k (L.BoundarySite k C M w))
    (hne : ∀ a w', w' ≠ w → fB a w' = fB 0 w') (hw : IsLinearMap k fun a => fB a w) :
    IsLinearMap k fun a => L.siteMap k C M fE fW fV (fB a) := by
  classical
  have h : ∀ a, fB a = Function.update (fB 0) w (fB a w) := fun a => by
    funext w'
    rcases eq_or_ne w' w with rfl | hw'
    · simp
    · simp [hw', hne a w' hw']
  constructor <;> intros
  · rw [siteMap, h, hw.map_add, PiTensorProduct.map_update_add]
    simp only [← h, siteMap, TensorProduct.map_add_right]
    rfl
  · rw [siteMap, h, hw.map_smul, PiTensorProduct.map_update_smul]
    simp only [← h, siteMap, TensorProduct.map_smul_right]
    rfl

end Linear

variable [MonoidalPreadditive C] [MonoidalLinear k C] [ActionLinear k C M]

section Sandwich

section Add

variable {D : Type*} [Category D] [Preadditive D] [Linear k D] {A B A' B' : D}

/-- Sandwiching is additive on the left. -/
theorem sandwich_add_left (i i' : A' ⟶ A) (P : B ⟶ B') :
    sandwich k (i + i') P = sandwich k i P + sandwich k i' P := by
  ext φ
  simp [sandwich]

/-- Sandwiching is additive on the right. -/
theorem sandwich_add_right (i : A' ⟶ A) (P P' : B ⟶ B') :
    sandwich k i (P + P') = sandwich k i P + sandwich k i P' := by
  ext φ
  simp [sandwich]

/-- Sandwiching is homogeneous on the left. -/
theorem sandwich_smul_left (r : k) (i : A' ⟶ A) (P : B ⟶ B') :
    sandwich k (r • i) P = r • sandwich k i P := by
  ext φ
  simp [sandwich]

/-- Sandwiching is homogeneous on the right. -/
theorem sandwich_smul_right (r : k) (i : A' ⟶ A) (P : B ⟶ B') :
    sandwich k i (r • P) = r • sandwich k i P := by
  ext φ
  simp [sandwich]

end Add

variable {b : Bool} {A B D a c d : C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A bulk sandwich is linear in the morphism of the single edge where it comes in. -/
theorem isLinearMap_bulkSandwich₀ (hb : b = true) (π : A ⟶ a) (r₁ : (c ⟶ B) × (B ⟶ c))
    (r₂ : (d ⟶ D) × (D ⟶ d)) :
    IsLinearMap k fun f : a ⟶ A => bulkSandwich k b (f, π) r₁ r₂ := by
  subst hb
  constructor <;> intros <;> simp [bulkSandwich, sandwich_add_left, sandwich_smul_left] <;> rfl

/-- A bulk sandwich is linear in the morphism of the left edge where it comes in. -/
theorem isLinearMap_bulkSandwich₁ (hb : b = false) (π : B ⟶ c) (r₀ : (a ⟶ A) × (A ⟶ a))
    (r₂ : (d ⟶ D) × (D ⟶ d)) :
    IsLinearMap k fun f : c ⟶ B => bulkSandwich k b r₀ (f, π) r₂ := by
  subst hb
  constructor <;> intros <;>
    simp [bulkSandwich, tensorHom_def, sandwich_add_left, sandwich_smul_left] <;> rfl

/-- A bulk sandwich is linear in the morphism of the right edge where it comes in. -/
theorem isLinearMap_bulkSandwich₂ (hb : b = false) (π : D ⟶ d) (r₀ : (a ⟶ A) × (A ⟶ a))
    (r₁ : (c ⟶ B) × (B ⟶ c)) :
    IsLinearMap k fun f : d ⟶ D => bulkSandwich k b r₀ r₁ (f, π) := by
  subst hb
  constructor <;> intros <;>
    simp [bulkSandwich, tensorHom_def, sandwich_add_left, sandwich_smul_left] <;> rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A bulk sandwich only uses the morphisms in the directions of the edges. -/
theorem bulkSandwich_congr {r₀ r₀' : (a ⟶ A) × (A ⟶ a)} {r₁ r₁' : (c ⟶ B) × (B ⟶ c)}
    {r₂ r₂' : (d ⟶ D) × (D ⟶ d)} (h₀ : bif b then r₀.1 = r₀'.1 else r₀.2 = r₀'.2)
    (h₁ : bif b then r₁.2 = r₁'.2 else r₁.1 = r₁'.1)
    (h₂ : bif b then r₂.2 = r₂'.2 else r₂.1 = r₂'.1) :
    bulkSandwich k b r₀ r₁ r₂ = bulkSandwich k b r₀' r₁' r₂' := by
  cases b <;> simp only [cond_true, cond_false] at * <;> simp only [bulkSandwich, h₀, h₁, h₂] <;> rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A bulk sandwich is linear in the morphism of the single edge where it leaves. -/
theorem isLinearMap_bulkSandwich₀' (hb : b = false) (ι : a ⟶ A) (r₁ : (c ⟶ B) × (B ⟶ c))
    (r₂ : (d ⟶ D) × (D ⟶ d)) :
    IsLinearMap k fun f : A ⟶ a => bulkSandwich k b (ι, f) r₁ r₂ := by
  subst hb
  constructor <;> intros <;> simp [bulkSandwich, sandwich_add_right, sandwich_smul_right] <;> rfl

/-- A bulk sandwich is linear in the morphism of the left edge where it leaves. -/
theorem isLinearMap_bulkSandwich₁' (hb : b = true) (ι : c ⟶ B) (r₀ : (a ⟶ A) × (A ⟶ a))
    (r₂ : (d ⟶ D) × (D ⟶ d)) :
    IsLinearMap k fun f : B ⟶ c => bulkSandwich k b r₀ (ι, f) r₂ := by
  subst hb
  constructor <;> intros <;>
    simp [bulkSandwich, tensorHom_def, sandwich_add_right, sandwich_smul_right] <;> rfl

/-- A bulk sandwich is linear in the morphism of the right edge where it leaves. -/
theorem isLinearMap_bulkSandwich₂' (hb : b = true) (ι : d ⟶ D) (r₀ : (a ⟶ A) × (A ⟶ a))
    (r₁ : (c ⟶ B) × (B ⟶ c)) :
    IsLinearMap k fun f : D ⟶ d => bulkSandwich k b r₀ r₁ (ι, f) := by
  subst hb
  constructor <;> intros <;>
    simp [bulkSandwich, tensorHom_def, sandwich_add_right, sandwich_smul_right] <;> rfl

variable {X x : C} {P Q p q : M}

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [ActionLinear k C M] in
/-- A boundary sandwich only uses the morphisms in the directions of the edges. -/
theorem boundarySandwich_congr {r r' : (x ⟶ X) × (X ⟶ x)} {r₁ r₁' : (p ⟶ P) × (P ⟶ p)}
    {r₂ r₂' : (q ⟶ Q) × (Q ⟶ q)} (h : bif b then r.2 = r'.2 else r.1 = r'.1)
    (h₁ : r₁.1 = r₁'.1) (h₂ : r₂.2 = r₂'.2) :
    boundarySandwich k b r r₁ r₂ = boundarySandwich k b r' r₁' r₂' := by
  cases b <;> simp only [cond_true, cond_false] at * <;> simp only [boundarySandwich, h, h₁, h₂] <;> rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A boundary sandwich is linear in the morphism of the bulk edge where it comes in. -/
theorem isLinearMap_boundarySandwich_ι (hb : b = false) (π : X ⟶ x) (r₁ : (p ⟶ P) × (P ⟶ p))
    (r₂ : (q ⟶ Q) × (Q ⟶ q)) :
    IsLinearMap k fun f : x ⟶ X => boundarySandwich k b (f, π) r₁ r₂ := by
  subst hb
  constructor <;> intros <;>
    simp [boundarySandwich, actionHom_def, sandwich_add_left, sandwich_smul_left,
      ActionLinear.add_actionHomLeft (k := k), ActionLinear.smul_actionHomLeft] <;> rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A boundary sandwich is linear in the morphism of the bulk edge where it leaves. -/
theorem isLinearMap_boundarySandwich_π (hb : b = true) (ι : x ⟶ X) (r₁ : (p ⟶ P) × (P ⟶ p))
    (r₂ : (q ⟶ Q) × (Q ⟶ q)) :
    IsLinearMap k fun f : X ⟶ x => boundarySandwich k b (ι, f) r₁ r₂ := by
  subst hb
  constructor <;> intros <;>
    simp [boundarySandwich, actionHom_def, sandwich_add_right, sandwich_smul_right,
      ActionLinear.add_actionHomLeft (k := k), ActionLinear.smul_actionHomLeft] <;> rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A boundary sandwich is linear in the morphism of the boundary edge that comes in. -/
theorem isLinearMap_boundarySandwich_κ (ρ : P ⟶ p) (r : (x ⟶ X) × (X ⟶ x))
    (r₂ : (q ⟶ Q) × (Q ⟶ q)) :
    IsLinearMap k fun f : p ⟶ P => boundarySandwich k b r (f, ρ) r₂ := by
  cases b <;> constructor <;> intros <;>
    simp [boundarySandwich, actionHom_def, sandwich_add_left, sandwich_smul_left,
      ActionLinear.actionHomRight_add (k := k), ActionLinear.actionHomRight_smul] <;> rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A boundary sandwich is linear in the morphism of the boundary edge that goes out. -/
theorem isLinearMap_boundarySandwich_ρ (κ : q ⟶ Q) (r : (x ⟶ X) × (X ⟶ x))
    (r₁ : (p ⟶ P) × (P ⟶ p)) :
    IsLinearMap k fun f : Q ⟶ q => boundarySandwich k b r r₁ (κ, f) := by
  cases b <;> constructor <;> intros <;>
    simp [boundarySandwich, actionHom_def, sandwich_add_right, sandwich_smul_right,
      ActionLinear.actionHomRight_add (k := k), ActionLinear.actionHomRight_smul] <;> rfl

end Sandwich

open Classical in
/-- A map switching between a composite and a multiple of the identity is linear when both
are. -/
theorem isLinearMap_ite {A S S' Q : Type*} [AddCommGroup A] [Module k A] [AddCommGroup S]
    [Module k S] [AddCommGroup S'] [Module k S'] [AddCommGroup Q] [Module k Q] (P : Prop)
    (F : S' →ₗ[k] Q) (G : Q →ₗ[k] S) {f : A → (S →ₗ[k] S')} {c : A → k}
    (hf : IsLinearMap k f) (hc : IsLinearMap k c) :
    IsLinearMap k fun a => if P then F ∘ₗ f a ∘ₗ G else c a • (1 : Module.End k Q) := by
  refine ⟨fun a a' => ?_, fun r a => ?_⟩ <;> split_ifs
  · simp [hf.map_add, LinearMap.add_comp, LinearMap.comp_add]
  · simp [hc.map_add, add_smul]
  · simp [hf.map_smul, LinearMap.smul_comp, LinearMap.comp_smul]
  · simp [hc.map_smul, smul_smul]

open Function in
/-- A term is linear in the morphism at the end where a bulk edge comes in. -/
theorem isLinearMap_insertionTerm_ι [DecidableEq E] (e : E) :
    IsLinearMap k fun a => insertionTerm act actB I l' (update ι e a) π κ ρ := by
  obtain ⟨x, ⟨he, hb⟩, -⟩ := L.existsUnique_end e false
  have hu : ∀ y, leavesOf L.split L.boundarySplit y = false → y ≠ x →
      endEdgeOf L.leg L.boundaryLeg y ≠ e := fun y h₁ hne h₂ =>
    hne (L.end_unique (h₂.trans he.symm) (h₁.trans hb.symm))
  have hw : ∀ a y, y ≠ x → I.endWeight l' (update ι e a) π y = I.endWeight l' ι π y := by
    intro a y hy
    unfold Insertion.endWeight
    cases hl : leavesOf L.split L.boundarySplit y
    · rw [update_of_ne (hu y hl hy)]
    · rfl
  have hV : ∀ a v', (∀ j, (.inl (v', j) : V × Fin 3 ⊕ W) ≠ x) →
      bulkFactor act I l' (update ι e a) π v' = bulkFactor act I l' ι π v' := by
    intro a v' hv'
    have h := fun j => hu (.inl (v', j))
    simp only [bulkFactor, hw a _ (hv' _)]
    rw [bulkSandwich_congr (r₀' := (ι (L.leg v' 0), π (L.leg v' 0)))
      (r₁' := (ι (L.leg v' 1), π (L.leg v' 1))) (r₂' := (ι (L.leg v' 2), π (L.leg v' 2)))]
    all_goals (cases hs : L.split v' <;> simp only [cond_true, cond_false])
    all_goals exact update_of_ne (h _ (by simp [leavesOf, hs]) (hv' _)) _ _
  have hB : ∀ a w', (.inr w' : V × Fin 3 ⊕ W) ≠ x →
      bdryFactor actB I l' (update ι e a) π κ ρ w' = bdryFactor actB I l' ι π κ ρ w' := by
    intro a w' hw'
    have h := hu (.inr w')
    simp only [bdryFactor, hw a _ hw']
    rw [boundarySandwich_congr (r' := (ι (L.boundaryLeg w'), π (L.boundaryLeg w'))) ?_ rfl rfl]
    cases hs : L.boundarySplit w' <;> simp only [cond_true, cond_false]
    exact update_of_ne (h (by simp [leavesOf, hs]) hw') _ _
  rcases x with ⟨v, i⟩ | w
  · simp only [endEdgeOf, Sum.elim_inl] at he
    subst he
    have hT : (fun a => insertionTerm act actB I l' (update ι _ a) π κ ρ) = fun a =>
        L.siteMap k C M (fun e => relabel k (l.1 e) (l'.1 e))
          (fun w => relabel k (l.2 w) (l'.2 w))
          (bulkFactor act I l' (update ι (L.leg v i) a) π)
          (bdryFactor actB I l' ι π κ ρ) :=
      funext fun a => by
        unfold insertionTerm
        rw [funext fun w' => hB a w' (by simp)]
    rw [hT]
    refine isLinearMap_siteMap_bulk v _ _
      (fun a v' hv' => (hV a v' (by simp [hv'])).trans (hV 0 v' (by simp [hv'])).symm) ?_
    have hn := fun j => hu (.inl (v, j))
    simp only [leavesOf, endEdgeOf, Sum.elim_inl, ne_eq, Sum.inl.injEq, Prod.mk.injEq,
      true_and] at hn hb
    match i, hb with
    | 0, hb =>
      simp only [Fin.isValue, ↓reduceIte, Bool.not_eq_false'] at hb
      have h1 : ∀ a, I.endWeight l' (update ι (L.leg v 0) a) π (.inl (v, 1)) = _ := fun a =>
        hw a (.inl (v, 1)) (by simp)
      have h2 : ∀ a, I.endWeight l' (update ι (L.leg v 0) a) π (.inl (v, 2)) = _ := fun a =>
        hw a (.inl (v, 2)) (by simp)
      have h0 : ∀ a, I.endWeight l' (update ι (L.leg v 0) a) π (.inl (v, 0)) = I.endIn _ _ a :=
        fun a => by simp [Insertion.endWeight, leavesOf, endEdgeOf, hb]; rfl
      have hs : ∀ a, bulkSandwich k (L.split v)
          (update ι (L.leg v 0) a (L.leg v 0), π (L.leg v 0))
          (update ι (L.leg v 0) a (L.leg v 1), π (L.leg v 1))
          (update ι (L.leg v 0) a (L.leg v 2), π (L.leg v 2)) =
        bulkSandwich k (L.split v) (a, π (L.leg v 0)) (ι (L.leg v 1), π (L.leg v 1))
          (ι (L.leg v 2), π (L.leg v 2)) := fun a =>
        bulkSandwich_congr (by simp [hb]) (by simp [hb]) (by simp [hb])
      simp only [bulkFactor, h0, h1, h2, hs]
      exact isLinearMap_ite _ _ _ (isLinearMap_bulkSandwich₀ hb _ _ _)
        ⟨fun a b => by simp [add_mul], fun c a => by simp [mul_assoc]⟩
    | 1, hb =>
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at hb
      have hne : L.leg v 2 ≠ L.leg v 1 := hn 2 (by simp [hb]) (by simp)
      have h1 : ∀ a, I.endWeight l' (update ι (L.leg v 1) a) π (.inl (v, 0)) = _ := fun a =>
        hw a (.inl (v, 0)) (by simp)
      have h2 : ∀ a, I.endWeight l' (update ι (L.leg v 1) a) π (.inl (v, 2)) = _ := fun a =>
        hw a (.inl (v, 2)) (by simp)
      have h0 : ∀ a, I.endWeight l' (update ι (L.leg v 1) a) π (.inl (v, 1)) = I.endIn _ _ a :=
        fun a => by simp [Insertion.endWeight, leavesOf, endEdgeOf, hb]; rfl
      have hs : ∀ a, bulkSandwich k (L.split v)
          (update ι (L.leg v 1) a (L.leg v 0), π (L.leg v 0))
          (update ι (L.leg v 1) a (L.leg v 1), π (L.leg v 1))
          (update ι (L.leg v 1) a (L.leg v 2), π (L.leg v 2)) =
        bulkSandwich k (L.split v) (ι (L.leg v 0), π (L.leg v 0)) (a, π (L.leg v 1))
          (ι (L.leg v 2), π (L.leg v 2)) := fun a =>
        bulkSandwich_congr (by simp [hb]) (by simp [hb]) (by simp [hb, hne])
      simp only [bulkFactor, h0, h1, h2, hs]
      exact isLinearMap_ite _ _ _ (isLinearMap_bulkSandwich₁ hb _ _ _)
        ⟨fun a b => by simp [add_mul, mul_add], fun c a => by simp [mul_assoc, mul_left_comm]⟩
    | 2, hb =>
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at hb
      have hne : L.leg v 1 ≠ L.leg v 2 := hn 1 (by simp [hb]) (by simp)
      have h1 : ∀ a, I.endWeight l' (update ι (L.leg v 2) a) π (.inl (v, 0)) = _ := fun a =>
        hw a (.inl (v, 0)) (by simp)
      have h2 : ∀ a, I.endWeight l' (update ι (L.leg v 2) a) π (.inl (v, 1)) = _ := fun a =>
        hw a (.inl (v, 1)) (by simp)
      have h0 : ∀ a, I.endWeight l' (update ι (L.leg v 2) a) π (.inl (v, 2)) = I.endIn _ _ a :=
        fun a => by simp [Insertion.endWeight, leavesOf, endEdgeOf, hb]; rfl
      have hs : ∀ a, bulkSandwich k (L.split v)
          (update ι (L.leg v 2) a (L.leg v 0), π (L.leg v 0))
          (update ι (L.leg v 2) a (L.leg v 1), π (L.leg v 1))
          (update ι (L.leg v 2) a (L.leg v 2), π (L.leg v 2)) =
        bulkSandwich k (L.split v) (ι (L.leg v 0), π (L.leg v 0)) (ι (L.leg v 1), π (L.leg v 1))
          (a, π (L.leg v 2)) := fun a =>
        bulkSandwich_congr (by simp [hb]) (by simp [hb, hne]) (by simp [hb])
      simp only [bulkFactor, h0, h1, h2, hs]
      exact isLinearMap_ite _ _ _ (isLinearMap_bulkSandwich₂ hb _ _ _)
        ⟨fun a b => by simp [mul_add], fun c a => by simp [mul_assoc, mul_left_comm]⟩
  · simp only [endEdgeOf, leavesOf, Sum.elim_inr] at he hb
    subst he
    have hT : (fun a => insertionTerm act actB I l' (update ι _ a) π κ ρ) = fun a =>
        L.siteMap k C M (fun e => relabel k (l.1 e) (l'.1 e))
          (fun w => relabel k (l.2 w) (l'.2 w)) (bulkFactor act I l' ι π)
          (bdryFactor actB I l' (update ι (L.boundaryLeg w) a) π κ ρ) :=
      funext fun a => by
        unfold insertionTerm
        rw [funext fun v' => hV a v' (by simp)]
    rw [hT]
    refine isLinearMap_siteMap_bdry w _ _
      (fun a w' hw' => (hB a w' (by simp [hw'])).trans (hB 0 w' (by simp [hw'])).symm) ?_
    have h0 : ∀ a, I.endWeight l' (update ι (L.boundaryLeg w) a) π (.inr w) = I.endIn _ _ a :=
      fun a => by simp [Insertion.endWeight, leavesOf, endEdgeOf, hb]; rfl
    simp only [bdryFactor, h0, update_self]
    exact isLinearMap_ite _ _ _ (isLinearMap_boundarySandwich_ι hb _ _ _)
      ⟨fun a b => by simp [add_mul], fun c a => by simp [mul_assoc]⟩

open Function in
/-- A term is linear in the morphism at the end where a bulk edge leaves. -/
theorem isLinearMap_insertionTerm_π [DecidableEq E] (e : E) :
    IsLinearMap k fun a => insertionTerm act actB I l' ι (update π e a) κ ρ := by
  obtain ⟨x, ⟨he, hb⟩, -⟩ := L.existsUnique_end e true
  have hu : ∀ y, leavesOf L.split L.boundarySplit y = true → y ≠ x →
      endEdgeOf L.leg L.boundaryLeg y ≠ e := fun y h₁ hne h₂ =>
    hne (L.end_unique (h₂.trans he.symm) (h₁.trans hb.symm))
  have hw : ∀ a y, y ≠ x → I.endWeight l' ι (update π e a) y = I.endWeight l' ι π y := by
    intro a y hy
    unfold Insertion.endWeight
    cases hl : leavesOf L.split L.boundarySplit y
    · rfl
    · rw [update_of_ne (hu y hl hy)]
  have hV : ∀ a v', (∀ j, (.inl (v', j) : V × Fin 3 ⊕ W) ≠ x) →
      bulkFactor act I l' ι (update π e a) v' = bulkFactor act I l' ι π v' := by
    intro a v' hv'
    have h := fun j => hu (.inl (v', j))
    simp only [bulkFactor, hw a _ (hv' _)]
    rw [bulkSandwich_congr (r₀' := (ι (L.leg v' 0), π (L.leg v' 0)))
      (r₁' := (ι (L.leg v' 1), π (L.leg v' 1))) (r₂' := (ι (L.leg v' 2), π (L.leg v' 2)))]
    all_goals (cases hs : L.split v' <;> simp only [cond_true, cond_false])
    all_goals exact update_of_ne (h _ (by simp [leavesOf, hs]) (hv' _)) _ _
  have hB : ∀ a w', (.inr w' : V × Fin 3 ⊕ W) ≠ x →
      bdryFactor actB I l' ι (update π e a) κ ρ w' = bdryFactor actB I l' ι π κ ρ w' := by
    intro a w' hw'
    have h := hu (.inr w')
    simp only [bdryFactor, hw a _ hw']
    rw [boundarySandwich_congr (r' := (ι (L.boundaryLeg w'), π (L.boundaryLeg w'))) ?_ rfl rfl]
    cases hs : L.boundarySplit w' <;> simp only [cond_true, cond_false]
    exact update_of_ne (h (by simp [leavesOf, hs]) hw') _ _
  rcases x with ⟨v, i⟩ | w
  · simp only [endEdgeOf, Sum.elim_inl] at he
    subst he
    have hT : (fun a => insertionTerm act actB I l' ι (update π _ a) κ ρ) = fun a =>
        L.siteMap k C M (fun e => relabel k (l.1 e) (l'.1 e))
          (fun w => relabel k (l.2 w) (l'.2 w))
          (bulkFactor act I l' ι (update π (L.leg v i) a))
          (bdryFactor actB I l' ι π κ ρ) :=
      funext fun a => by
        unfold insertionTerm
        rw [funext fun w' => hB a w' (by simp)]
    rw [hT]
    refine isLinearMap_siteMap_bulk v _ _
      (fun a v' hv' => (hV a v' (by simp [hv'])).trans (hV 0 v' (by simp [hv'])).symm) ?_
    have hn := fun j => hu (.inl (v, j))
    simp only [leavesOf, endEdgeOf, Sum.elim_inl, ne_eq, Sum.inl.injEq, Prod.mk.injEq,
      true_and] at hn hb
    match i, hb with
    | 0, hb =>
      simp only [Fin.isValue, ↓reduceIte, Bool.not_eq_true'] at hb
      have h1 : ∀ a, I.endWeight l' ι (update π (L.leg v 0) a) (.inl (v, 1)) = _ := fun a =>
        hw a (.inl (v, 1)) (by simp)
      have h2 : ∀ a, I.endWeight l' ι (update π (L.leg v 0) a) (.inl (v, 2)) = _ := fun a =>
        hw a (.inl (v, 2)) (by simp)
      have h0 : ∀ a, I.endWeight l' ι (update π (L.leg v 0) a) (.inl (v, 0)) = I.endOut _ _ a :=
        fun a => by simp [Insertion.endWeight, leavesOf, endEdgeOf, hb]; rfl
      have hs : ∀ a, bulkSandwich k (L.split v)
          (ι (L.leg v 0), update π (L.leg v 0) a (L.leg v 0))
          (ι (L.leg v 1), update π (L.leg v 0) a (L.leg v 1))
          (ι (L.leg v 2), update π (L.leg v 0) a (L.leg v 2)) =
        bulkSandwich k (L.split v) (ι (L.leg v 0), a) (ι (L.leg v 1), π (L.leg v 1))
          (ι (L.leg v 2), π (L.leg v 2)) := fun a =>
        bulkSandwich_congr (by simp [hb]) (by simp [hb]) (by simp [hb])
      simp only [bulkFactor, h0, h1, h2, hs]
      exact isLinearMap_ite _ _ _ (isLinearMap_bulkSandwich₀' hb _ _ _)
        ⟨fun a b => by simp [add_mul], fun c a => by simp [mul_assoc]⟩
    | 1, hb =>
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at hb
      have hne : L.leg v 2 ≠ L.leg v 1 := hn 2 (by simp [hb]) (by simp)
      have h1 : ∀ a, I.endWeight l' ι (update π (L.leg v 1) a) (.inl (v, 0)) = _ := fun a =>
        hw a (.inl (v, 0)) (by simp)
      have h2 : ∀ a, I.endWeight l' ι (update π (L.leg v 1) a) (.inl (v, 2)) = _ := fun a =>
        hw a (.inl (v, 2)) (by simp)
      have h0 : ∀ a, I.endWeight l' ι (update π (L.leg v 1) a) (.inl (v, 1)) = I.endOut _ _ a :=
        fun a => by simp [Insertion.endWeight, leavesOf, endEdgeOf, hb]; rfl
      have hs : ∀ a, bulkSandwich k (L.split v)
          (ι (L.leg v 0), update π (L.leg v 1) a (L.leg v 0))
          (ι (L.leg v 1), update π (L.leg v 1) a (L.leg v 1))
          (ι (L.leg v 2), update π (L.leg v 1) a (L.leg v 2)) =
        bulkSandwich k (L.split v) (ι (L.leg v 0), π (L.leg v 0)) (ι (L.leg v 1), a)
          (ι (L.leg v 2), π (L.leg v 2)) := fun a =>
        bulkSandwich_congr (by simp [hb]) (by simp [hb]) (by simp [hb, hne])
      simp only [bulkFactor, h0, h1, h2, hs]
      exact isLinearMap_ite _ _ _ (isLinearMap_bulkSandwich₁' hb _ _ _)
        ⟨fun a b => by simp [add_mul, mul_add], fun c a => by simp [mul_assoc, mul_left_comm]⟩
    | 2, hb =>
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at hb
      have hne : L.leg v 1 ≠ L.leg v 2 := hn 1 (by simp [hb]) (by simp)
      have h1 : ∀ a, I.endWeight l' ι (update π (L.leg v 2) a) (.inl (v, 0)) = _ := fun a =>
        hw a (.inl (v, 0)) (by simp)
      have h2 : ∀ a, I.endWeight l' ι (update π (L.leg v 2) a) (.inl (v, 1)) = _ := fun a =>
        hw a (.inl (v, 1)) (by simp)
      have h0 : ∀ a, I.endWeight l' ι (update π (L.leg v 2) a) (.inl (v, 2)) = I.endOut _ _ a :=
        fun a => by simp [Insertion.endWeight, leavesOf, endEdgeOf, hb]; rfl
      have hs : ∀ a, bulkSandwich k (L.split v)
          (ι (L.leg v 0), update π (L.leg v 2) a (L.leg v 0))
          (ι (L.leg v 1), update π (L.leg v 2) a (L.leg v 1))
          (ι (L.leg v 2), update π (L.leg v 2) a (L.leg v 2)) =
        bulkSandwich k (L.split v) (ι (L.leg v 0), π (L.leg v 0)) (ι (L.leg v 1), π (L.leg v 1))
          (ι (L.leg v 2), a) := fun a =>
        bulkSandwich_congr (by simp [hb]) (by simp [hb, hne]) (by simp [hb])
      simp only [bulkFactor, h0, h1, h2, hs]
      exact isLinearMap_ite _ _ _ (isLinearMap_bulkSandwich₂' hb _ _ _)
        ⟨fun a b => by simp [mul_add], fun c a => by simp [mul_assoc, mul_left_comm]⟩
  · simp only [endEdgeOf, leavesOf, Sum.elim_inr] at he hb
    subst he
    have hT : (fun a => insertionTerm act actB I l' ι (update π _ a) κ ρ) = fun a =>
        L.siteMap k C M (fun e => relabel k (l.1 e) (l'.1 e))
          (fun w => relabel k (l.2 w) (l'.2 w)) (bulkFactor act I l' ι π)
          (bdryFactor actB I l' ι (update π (L.boundaryLeg w) a) κ ρ) :=
      funext fun a => by
        unfold insertionTerm
        rw [funext fun v' => hV a v' (by simp)]
    rw [hT]
    refine isLinearMap_siteMap_bdry w _ _
      (fun a w' hw' => (hB a w' (by simp [hw'])).trans (hB 0 w' (by simp [hw'])).symm) ?_
    have h0 : ∀ a, I.endWeight l' ι (update π (L.boundaryLeg w) a) (.inr w) = I.endOut _ _ a :=
      fun a => by simp [Insertion.endWeight, leavesOf, endEdgeOf, hb]; rfl
    simp only [bdryFactor, h0, update_self]
    exact isLinearMap_ite _ _ _ (isLinearMap_boundarySandwich_π hb _ _ _)
      ⟨fun a b => by simp [add_mul], fun c a => by simp [mul_assoc]⟩

open Function in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A term is linear in the morphism at the end where a boundary edge comes in. -/
theorem isLinearMap_insertionTerm_κ [DecidableEq W] (w : W) :
    IsLinearMap k fun a => insertionTerm act actB I l' ι π (update κ w a) ρ := by
  obtain ⟨v, rfl⟩ : ∃ v, L.next.symm v = w := ⟨L.next w, by simp⟩
  unfold insertionTerm
  refine isLinearMap_siteMap_bdry v _ _ (fun a v' hv' => ?_) ?_
  · have h : L.next.symm v' ≠ L.next.symm v := fun h => hv' (L.next.symm.injective h)
    have g : ∀ c : (l'.2 v').out ⟶ I.bdryObj v', boundarySandwich k (L.boundarySplit v')
        (ι (L.boundaryLeg v'), π (L.boundaryLeg v')) (κ (L.next.symm v'), ρ (L.next.symm v'))
        (c, ρ v') =
      boundarySandwich k (L.boundarySplit v') (ι (L.boundaryLeg v'), π (L.boundaryLeg v'))
        (κ (L.next.symm v'), ρ (L.next.symm v')) (κ v', ρ v') := fun c =>
      boundarySandwich_congr (by cases L.boundarySplit v' <;> rfl) rfl rfl
    simp only [bdryFactor, update_of_ne h, g]
  · simp only [bdryFactor, update_self]
    have h : ∀ a, boundarySandwich k (L.boundarySplit v) (ι (L.boundaryLeg v), π (L.boundaryLeg v))
        (a, ρ (L.next.symm v)) (update κ (L.next.symm v) a v, ρ v) =
      boundarySandwich k (L.boundarySplit v) (ι (L.boundaryLeg v), π (L.boundaryLeg v))
        (a, ρ (L.next.symm v)) (κ v, ρ v) := fun a =>
      boundarySandwich_congr (by cases L.boundarySplit v <;> rfl) rfl rfl
    simp only [h]
    exact isLinearMap_ite _ _ _ (isLinearMap_boundarySandwich_κ _ _ _)
      ⟨fun a b => by simp [mul_add, add_mul], fun c a => by simp [mul_assoc, mul_left_comm]⟩

open Function in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A term is linear in the morphism at the end where a boundary edge leaves. -/
theorem isLinearMap_insertionTerm_ρ [DecidableEq W] (w : W) :
    IsLinearMap k fun a => insertionTerm act actB I l' ι π κ (update ρ w a) := by
  unfold insertionTerm
  refine isLinearMap_siteMap_bdry w _ _ (fun a v' hv' => ?_) ?_
  · simp only [bdryFactor, update_of_ne hv']
    congr 1
  · simp only [bdryFactor, update_self]
    have h : ∀ a, boundarySandwich k (L.boundarySplit w) (ι (L.boundaryLeg w), π (L.boundaryLeg w))
        (κ (L.next.symm w), update ρ w a (L.next.symm w)) (κ w, a) =
      boundarySandwich k (L.boundarySplit w) (ι (L.boundaryLeg w), π (L.boundaryLeg w))
        (κ (L.next.symm w), ρ (L.next.symm w)) (κ w, a) := fun a =>
      boundarySandwich_congr (by cases L.boundarySplit w <;> rfl) rfl rfl
    simp only [h]
    exact isLinearMap_ite _ _ _ (isLinearMap_boundarySandwich_ρ _ _ _)
      ⟨fun a b => by simp [mul_add], fun c a => by simp [mul_assoc, mul_left_comm]⟩

section Sum

variable {X X' : E → C} {Y Y' : W → M}

open Function in
/-- A term as a multilinear function of the two halves of the resolutions of the bulk edges. -/
def bulkHalves (a : ∀ e, X' e ⟶ I.obj e) (b : ∀ e, I.obj e ⟶ X e) (m : W → SimpleClass M)
    (κ : ∀ w, (m w).out ⟶ I.bdryObj w) (ρ : ∀ w, I.bdryObj w ⟶ (m w).out)
    (y : E → SimpleClass C) :
    MultilinearMap k (fun e => X e ⟶ (y e).out)
      (MultilinearMap k (fun e => (y e).out ⟶ X' e) (Module.End k (L.Space k C M))) where
  toFun p :=
    { toFun := fun i => insertionTerm act actB I (y, m) (fun e => i e ≫ a e)
        (fun e => b e ≫ p e) κ ρ
      map_update_add' := fun i e f g => by
        have h : ∀ f, (fun e' => update i e f e' ≫ a e') =
            update (fun e' => i e' ≫ a e') e (f ≫ a e) := fun f =>
          funext fun e' => apply_update (fun e i => i ≫ a e) i e f e'
        simp only [h, Preadditive.add_comp]
        exact (isLinearMap_insertionTerm_ι act actB I (y, m) _ _ κ ρ e).map_add _ _
      map_update_smul' := fun i e c f => by
        have h : ∀ f, (fun e' => update i e f e' ≫ a e') =
            update (fun e' => i e' ≫ a e') e (f ≫ a e) := fun f =>
          funext fun e' => apply_update (fun e i => i ≫ a e) i e f e'
        simp only [h, Linear.smul_comp]
        exact (isLinearMap_insertionTerm_ι act actB I (y, m) _ _ κ ρ e).map_smul _ _ }
  map_update_add' p e f g := by
    ext1 i
    have h : ∀ f, (fun e' => b e' ≫ update p e f e') =
        update (fun e' => b e' ≫ p e') e (b e ≫ f) := fun f =>
      funext fun e' => apply_update (fun e p => b e ≫ p) p e f e'
    simp only [MultilinearMap.coe_mk, add_apply, h, Preadditive.comp_add]
    exact (isLinearMap_insertionTerm_π act actB I (y, m) _ _ κ ρ e).map_add _ _
  map_update_smul' p e c f := by
    ext1 i
    have h : ∀ f, (fun e' => b e' ≫ update p e f e') =
        update (fun e' => b e' ≫ p e') e (b e ≫ f) := fun f =>
      funext fun e' => apply_update (fun e p => b e ≫ p) p e f e'
    simp only [MultilinearMap.coe_mk, smul_apply, h, Linear.comp_smul]
    exact (isLinearMap_insertionTerm_π act actB I (y, m) _ _ κ ρ e).map_smul _ _

open Function in
/-- A term as a multilinear function of the two halves of the resolutions of the boundary
edges. -/
def bdryHalves (a : ∀ w, Y' w ⟶ I.bdryObj w) (b : ∀ w, I.bdryObj w ⟶ Y w)
    (y : E → SimpleClass C) (ι : ∀ e, (y e).out ⟶ I.obj e) (π : ∀ e, I.obj e ⟶ (y e).out)
    (m : W → SimpleClass M) :
    MultilinearMap k (fun w => Y w ⟶ (m w).out)
      (MultilinearMap k (fun w => (m w).out ⟶ Y' w) (Module.End k (L.Space k C M))) where
  toFun p :=
    { toFun := fun i => insertionTerm act actB I (y, m) ι π (fun w => i w ≫ a w)
        (fun w => b w ≫ p w)
      map_update_add' := fun i w f g => by
        have h : ∀ f, (fun w' => update i w f w' ≫ a w') =
            update (fun w' => i w' ≫ a w') w (f ≫ a w) := fun f =>
          funext fun w' => apply_update (fun w i => i ≫ a w) i w f w'
        simp only [h, Preadditive.add_comp]
        exact (isLinearMap_insertionTerm_κ act actB I (y, m) ι π _ _ w).map_add _ _
      map_update_smul' := fun i w c f => by
        have h : ∀ f, (fun w' => update i w f w' ≫ a w') =
            update (fun w' => i w' ≫ a w') w (f ≫ a w) := fun f =>
          funext fun w' => apply_update (fun w i => i ≫ a w) i w f w'
        simp only [h, Linear.smul_comp]
        exact (isLinearMap_insertionTerm_κ act actB I (y, m) ι π _ _ w).map_smul _ _ }
  map_update_add' p w f g := by
    ext1 i
    have h : ∀ f, (fun w' => b w' ≫ update p w f w') =
        update (fun w' => b w' ≫ p w') w (b w ≫ f) := fun f =>
      funext fun w' => apply_update (fun w p => b w ≫ p) p w f w'
    simp only [MultilinearMap.coe_mk, add_apply, h, Preadditive.comp_add]
    exact (isLinearMap_insertionTerm_ρ act actB I (y, m) ι π _ _ w).map_add _ _
  map_update_smul' p w c f := by
    ext1 i
    have h : ∀ f, (fun w' => b w' ≫ update p w f w') =
        update (fun w' => b w' ≫ p w') w (b w ≫ f) := fun f =>
      funext fun w' => apply_update (fun w p => b w ≫ p) p w f w'
    simp only [MultilinearMap.coe_mk, smul_apply, h, Linear.comp_smul]
    exact (isLinearMap_insertionTerm_ρ act actB I (y, m) ι π _ _ w).map_smul _ _

variable [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W]

/-- The sum of the terms over resolutions of objects, composed with maps to and from the objects
of the insertion. -/
def sumTerm (R : ∀ e, Resolution (X e)) (S : ∀ w, Resolution (Y w)) (a : ∀ e, X e ⟶ I.obj e)
    (b : ∀ e, I.obj e ⟶ X e) (a' : ∀ w, Y w ⟶ I.bdryObj w) (b' : ∀ w, I.bdryObj w ⟶ Y w) :
    Module.End k (L.Space k C M) :=
  ∑ i : (∀ e, (R e).index), ∑ j : (∀ w, (S w).index),
    insertionTerm act actB I (fun e => (R e).idx (i e), fun w => (S w).idx (j w))
      (fun e => (R e).ι (i e) ≫ a e) (fun e => b e ≫ (R e).π (i e))
      (fun w => (S w).ι (j w) ≫ a' w) (fun w => b' w ≫ (S w).π (j w))

variable [IsAlgClosed k] [IsLocallyFinite k C] [IsLocallyFinite k M]

/-- **The sum over resolutions is dinatural**: morphisms along the edges may be composed on the
side of either end. -/
theorem sumTerm_dinatural (R : ∀ e, Resolution (X e)) (R' : ∀ e, Resolution (X' e))
    (S : ∀ w, Resolution (Y w)) (S' : ∀ w, Resolution (Y' w)) (f : ∀ e, X e ⟶ X' e)
    (g : ∀ w, Y w ⟶ Y' w) (a : ∀ e, X' e ⟶ I.obj e) (b : ∀ e, I.obj e ⟶ X e)
    (a' : ∀ w, Y' w ⟶ I.bdryObj w) (b' : ∀ w, I.bdryObj w ⟶ Y w) :
    sumTerm act actB I R S (fun e => f e ≫ a e) b (fun w => g w ≫ a' w) b' =
      sumTerm act actB I R' S' a (fun e => b e ≫ f e) a' fun w => b' w ≫ g w := by
  have : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  have : Limits.HasKernels M := IsLocallyFinite.hasKernels k M
  have hsC : ∀ (y : SimpleClass C) (φ : y.out ⟶ y.out), ∃ c : k, φ = c • 𝟙 y.out := fun y φ =>
    have ⟨c, hc⟩ := (IsLocallyFinite.bijective_algebraMap_end k y.out).2 φ
    ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  have hsM : ∀ (y : SimpleClass M) (φ : y.out ⟶ y.out), ∃ c : k, φ = c • 𝟙 y.out := fun y φ =>
    have ⟨c, hc⟩ := (IsLocallyFinite.bijective_algebraMap_end k y.out).2 φ
    ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  have hE := fun j : (∀ w, (S w).index) => GappedBoundary.sum_resolution_dinatural_pi
    (fun _ : E => SimpleClass.homOrthogonal_out) (fun _ => hsC)
    (bulkHalves act actB I a b (fun w => (S w).idx (j w)) (fun w => (S w).ι (j w) ≫ g w ≫ a' w)
      fun w => b' w ≫ (S w).π (j w))
    _ _ _ (fun e => (R e).total) _ _ _ (fun e => (R' e).total) f
  have hW := fun i : (∀ e, (R' e).index) => GappedBoundary.sum_resolution_dinatural_pi
    (fun _ : W => SimpleClass.homOrthogonal_out) (fun _ => hsM)
    (bdryHalves act actB I a' b' (fun e => (R' e).idx (i e)) (fun e => (R' e).ι (i e) ≫ a e)
      fun e => b e ≫ f e ≫ (R' e).π (i e))
    _ _ _ (fun w => (S w).total) _ _ _ (fun w => (S' w).total) g
  simp only [bulkHalves, bdryHalves, MultilinearMap.coe_mk, Category.assoc] at hE hW
  simp only [sumTerm, Category.assoc]
  rw [Finset.sum_comm]
  refine ((Finset.sum_congr rfl fun j _ => hE j).trans Finset.sum_comm).trans ?_
  exact Finset.sum_congr rfl fun i _ => hW i

variable [IsSemisimple C] [IsSemisimple M]

/-- The operator of an insertion, with an endomorphism along every edge. -/
def resolved (θ : ∀ e, I.obj e ⟶ I.obj e) (η : ∀ w, I.bdryObj w ⟶ I.bdryObj w) :
    Module.End k (L.Space k C M) :=
  sumTerm act actB I (fun e => someResolution k (I.obj e))
    (fun w => someResolution k (I.bdryObj w)) (fun _ => 𝟙 _) θ (fun _ => 𝟙 _) η

/-- The sum over resolutions only depends on the endomorphisms along the edges. -/
theorem sumTerm_eq_resolved (R : ∀ e, Resolution (X e)) (S : ∀ w, Resolution (Y w))
    (a : ∀ e, X e ⟶ I.obj e) (b : ∀ e, I.obj e ⟶ X e) (a' : ∀ w, Y w ⟶ I.bdryObj w)
    (b' : ∀ w, I.bdryObj w ⟶ Y w) :
    sumTerm act actB I R S a b a' b' =
      resolved act actB I (fun e => b e ≫ a e) fun w => b' w ≫ a' w := by
  have h := sumTerm_dinatural act actB I R (fun e => someResolution k (I.obj e)) S
    (fun w => someResolution k (I.bdryObj w)) a a' (fun _ => 𝟙 _) b (fun _ => 𝟙 _) b'
  simp only [Category.comp_id] at h
  exact h

end Sum

end SurfaceLattice

end StringNet
