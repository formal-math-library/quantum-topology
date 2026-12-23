/-
States of triangles under isomorphisms of the objects of the directed edges.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipCorner

/-!
# Isomorphic objects on the directed edges

Isomorphisms of the objects of the directed edges that carry coevaluations to coevaluations carry
the states of triangles along.  This commutes with the exchanges of corners and keeps the pairings
and the weights of tetrahedra.  So does the pullback along an injective map of the vertices.

## Main definitions

* `EdgeIso`: isomorphisms of the objects that respect the coevaluations.
* `EdgeIso.push`: the state carried along.
* `edgesComap`, `statesComap`: objects and states pulled back along a map of the vertices.

## Main results

* `EdgeIso.isEquivariant_push`, `EdgeIso.isDualPair_push`: the laws of states are kept.
* `EdgeIso.weightAt_push`: so is the weight of a tetrahedron.
* `EdgeIso.cornerVertex_push`: the vertex of a state is composed with the isomorphisms.
-/

open CategoryTheory MonoidalCategory StateSum TensorNetwork

universe u u₁ v₁ w w'

namespace ShortProofs.TuraevViroExtended

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}

section Bend

variable {A A' A₀ A₀' : C} (D₀ : TraceDual tr A₀ A₀') (D : TraceDual tr A A') (a : A₀ ≅ A)
  (b : A₀' ≅ A')

/-- Duality data that are carried into each other by isomorphisms of the two objects. -/
structure IsCarried : Prop where
  η : D₀.η ≫ (a.hom ⊗ₘ b.hom) = D.η
  η' : D₀.η' ≫ (b.hom ⊗ₘ a.hom) = D.η'

variable {D₀ D a b} (h : IsCarried D₀ D a b)

include h

/-- The evaluation is carried back. -/
theorem IsCarried.comp_ε : (b.inv ⊗ₘ a.inv) ≫ D₀.ε = D.ε := by
  have hzag : D.η ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ ((b.inv ⊗ₘ a.inv) ≫ D₀.ε) =
      (λ_ A).hom ≫ (ρ_ A).inv := by
    rw [← h.η]
    simp only [MonoidalCategory.tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ D₀.η ▷ A ⊗≫ a.hom ▷ A₀' ▷ A ⊗≫ A ◁ (b.hom ≫ b.inv) ▷ A ⊗≫
          A ◁ A₀' ◁ a.inv ⊗≫ A ◁ D₀.ε := by monoidal
      _ = 𝟙 _ ⊗≫ D₀.η ▷ A ⊗≫ (a.hom ▷ (A₀' ⊗ A) ≫ A ◁ (A₀' ◁ a.inv)) ⊗≫ A ◁ D₀.ε := by
        rw [b.hom_inv_id]
        monoidal
      _ = 𝟙 _ ⊗≫ (D₀.η ▷ A ≫ (A₀ ⊗ A₀') ◁ a.inv) ⊗≫
          (a.hom ▷ (A₀' ⊗ A₀) ≫ A ◁ D₀.ε) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ a.inv ⊗≫ (D₀.η ▷ A₀ ≫ (α_ _ _ _).hom ≫ A₀ ◁ D₀.ε) ⊗≫ a.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ (a.inv ≫ a.hom) ⊗≫ 𝟙 _ := by
        rw [D₀.zag]
        monoidal
      _ = _ := by
        rw [a.inv_hom_id]
        monoidal
  calc
    (b.inv ⊗ₘ a.inv) ≫ D₀.ε = 𝟙 _ ⊗≫ (A' ◁ D.η ≫ (α_ _ _ _).inv ≫ D.ε ▷ A') ▷ A ⊗≫
        ((b.inv ⊗ₘ a.inv) ≫ D₀.ε) := by
      rw [D.zig]
      monoidal
    _ = 𝟙 _ ⊗≫ A' ◁ D.η ▷ A ⊗≫
        (D.ε ▷ (A' ⊗ A) ≫ 𝟙_ C ◁ ((b.inv ⊗ₘ a.inv) ≫ D₀.ε)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A' ◁ (D.η ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ ((b.inv ⊗ₘ a.inv) ≫ D₀.ε)) ⊗≫
        D.ε ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = D.ε := by
      rw [hzag]
      monoidal

/-- Being carried does not depend on which of the two objects comes first. -/
theorem IsCarried.symm : IsCarried D₀.symm D.symm b a :=
  ⟨h.η', h.η⟩

/-- The evaluation of the opposite order is carried back. -/
theorem IsCarried.comp_ε' : (a.inv ⊗ₘ b.inv) ≫ D₀.ε' = D.ε' :=
  h.symm.comp_ε

/-- Bending a last factor of the target commutes with the isomorphisms. -/
theorem IsCarried.bendR {P P₀ Q Q₀ : C} (p : P₀ ≅ P) (q : Q₀ ≅ Q) (x : P₀ ⟶ Q₀ ⊗ A₀') :
    D.bendR (p.inv ≫ x ≫ (q.hom ⊗ₘ b.hom)) = (p.inv ⊗ₘ a.inv) ≫ D₀.bendR x ≫ q.hom := by
  simp only [TraceDual.bendR, ← h.comp_ε, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (p.inv ≫ x ≫ q.hom ▷ A₀') ▷ A ⊗≫ Q ◁ (b.hom ≫ b.inv) ▷ A ⊗≫
        Q ◁ A₀' ◁ a.inv ⊗≫ Q ◁ D₀.ε ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((p.inv ≫ x ≫ q.hom ▷ A₀') ▷ A ≫ (Q ⊗ A₀') ◁ a.inv) ⊗≫ Q ◁ D₀.ε ⊗≫ 𝟙 _ := by
      rw [b.hom_inv_id]
      monoidal
    _ = 𝟙 _ ⊗≫ P ◁ a.inv ⊗≫ p.inv ▷ A₀ ⊗≫ x ▷ A₀ ⊗≫
        (q.hom ▷ (A₀' ⊗ A₀) ≫ Q ◁ D₀.ε) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      rw [show p.inv ▷ A ≫ P₀ ◁ a.inv = P ◁ a.inv ≫ p.inv ▷ A₀ from (whisker_exchange _ _).symm]
      monoidal

/-- Unbending a last factor of the source commutes with the isomorphisms. -/
theorem IsCarried.unbendR {P P₀ Q Q₀ : C} (p : P₀ ≅ P) (q : Q₀ ≅ Q) (y : Q₀ ⊗ A₀' ⟶ P₀) :
    D.unbendR ((q.inv ⊗ₘ b.inv) ≫ y ≫ p.hom) = q.inv ≫ D₀.unbendR y ≫ (p.hom ⊗ₘ a.hom) := by
  simp only [TraceDual.unbendR, ← h.η', MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ Q ◁ D₀.η' ⊗≫ Q ◁ (b.hom ▷ A₀ ≫ A' ◁ a.hom) ⊗≫
        (q.inv ▷ A' ≫ Q₀ ◁ b.inv) ▷ A ⊗≫ (y ≫ p.hom) ▷ A := by monoidal
    _ = 𝟙 _ ⊗≫ Q ◁ D₀.η' ⊗≫ (Q ⊗ A₀') ◁ a.hom ⊗≫
        (Q ◁ (b.hom ≫ b.inv) ≫ q.inv ▷ A₀') ▷ A ⊗≫ (y ≫ p.hom) ▷ A := by
      rw [← whisker_exchange b.hom a.hom, ← whisker_exchange q.inv b.inv]
      monoidal
    _ = 𝟙 _ ⊗≫ (Q ◁ D₀.η' ≫ q.inv ▷ (A₀' ⊗ A₀)) ⊗≫ y ▷ A₀ ⊗≫ p.hom ▷ A₀ ⊗≫ P ◁ a.hom := by
      rw [b.hom_inv_id]
      calc
        _ = 𝟙 _ ⊗≫ Q ◁ D₀.η' ⊗≫
            ((Q ⊗ A₀') ◁ a.hom ≫ (q.inv ▷ A₀' ≫ y ≫ p.hom) ▷ A) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by
          rw [whisker_exchange]
          monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

/-- Bending a first factor of the target commutes with the isomorphisms. -/
theorem IsCarried.bendL {R R₀ Q Q₀ : C} (p : R₀ ≅ R) (q : Q₀ ≅ Q) (x : R₀ ⟶ A₀' ⊗ Q₀) :
    D.bendL (p.inv ≫ x ≫ (b.hom ⊗ₘ q.hom)) = (a.inv ⊗ₘ p.inv) ≫ D₀.bendL x ≫ q.hom := by
  simp only [TraceDual.bendL, ← h.comp_ε', MonoidalCategory.tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (p.inv ≫ x ≫ A₀' ◁ q.hom) ⊗≫ A ◁ (b.hom ≫ b.inv) ▷ Q ⊗≫
        a.inv ▷ A₀' ▷ Q ⊗≫ D₀.ε' ▷ Q ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ (p.inv ≫ x ≫ A₀' ◁ q.hom) ≫ a.inv ▷ (A₀' ⊗ Q)) ⊗≫
        D₀.ε' ▷ Q ⊗≫ 𝟙 _ := by
      rw [b.hom_inv_id]
      monoidal
    _ = 𝟙 _ ⊗≫ a.inv ▷ R ⊗≫ A₀ ◁ (p.inv ≫ x) ⊗≫
        ((A₀ ⊗ A₀') ◁ q.hom ≫ D₀.ε' ▷ Q) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      calc
        _ = 𝟙 _ ⊗≫ (a.inv ▷ R ≫ A₀ ◁ p.inv) ⊗≫ A₀ ◁ x ⊗≫ D₀.ε' ▷ Q₀ ⊗≫ q.hom := by monoidal
        _ = _ := by
          rw [← whisker_exchange]
          monoidal

/-- Unbending a first factor of the source commutes with the isomorphisms. -/
theorem IsCarried.unbendL {R R₀ Q Q₀ : C} (p : R₀ ≅ R) (q : Q₀ ≅ Q) (y : A₀' ⊗ Q₀ ⟶ R₀) :
    D.unbendL ((b.inv ⊗ₘ q.inv) ≫ y ≫ p.hom) = q.inv ≫ D₀.unbendL y ≫ (a.hom ⊗ₘ p.hom) := by
  simp only [TraceDual.unbendL, ← h.η, MonoidalCategory.tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ D₀.η ▷ Q ⊗≫ (A₀ ◁ b.hom ≫ a.hom ▷ A') ▷ Q ⊗≫
        A ◁ (A' ◁ q.inv ≫ b.inv ▷ Q₀) ⊗≫ A ◁ (y ≫ p.hom) := by monoidal
    _ = 𝟙 _ ⊗≫ D₀.η ▷ Q ⊗≫ a.hom ▷ A₀' ▷ Q ⊗≫
        A ◁ ((b.hom ≫ b.inv) ▷ Q ≫ A₀' ◁ q.inv) ⊗≫ A ◁ (y ≫ p.hom) := by
      rw [whisker_exchange, whisker_exchange (f := b.inv) (g := q.inv)]
      monoidal
    _ = 𝟙 _ ⊗≫ (D₀.η ▷ Q ≫ (A₀ ⊗ A₀') ◁ q.inv) ⊗≫ A₀ ◁ y ⊗≫ A₀ ◁ p.hom ⊗≫ a.hom ▷ R := by
      rw [b.hom_inv_id]
      calc
        _ = 𝟙 _ ⊗≫ D₀.η ▷ Q ⊗≫
            (a.hom ▷ (A₀' ⊗ Q) ≫ A ◁ (A₀' ◁ q.inv ≫ y ≫ p.hom)) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by
          rw [← whisker_exchange]
          monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

end Bend

/-- Isomorphisms of the objects of the directed edges that carry the coevaluations along. -/
structure EdgeIso {V : Type w} (O' O : EdgeObjects tr V) where
  /-- The isomorphism at a directed edge. -/
  iso : ∀ x y, O'.obj x y ≅ O.obj x y
  η_comp : ∀ x y (h : x ≠ y),
    (O'.dual x y h).η ≫ ((iso x y).hom ⊗ₘ (iso y x).hom) = (O.dual x y h).η

namespace EdgeIso

variable {V : Type w} {O' O : EdgeObjects tr V} (φ : EdgeIso O' O)

/-- The duality data of an edge are carried along. -/
theorem isCarried (x y : V) (h : x ≠ y) :
    IsCarried (O'.dual x y h) (O.dual x y h) (φ.iso x y) (φ.iso y x) :=
  ⟨φ.η_comp x y h, by
    simpa only [O.dual_symm x y h, O'.dual_symm x y h, TraceDual.symm] using φ.η_comp y x h.symm⟩

/-- A state carried along the isomorphisms. -/
def push {x y z : V} (t : O'.TriState x y z) : O.TriState x y z :=
  ((φ.iso x z).inv ≫ t.1 ≫ ((φ.iso y z).hom ⊗ₘ (φ.iso x y).hom),
    ((φ.iso y z).inv ⊗ₘ (φ.iso x y).inv) ≫ t.2 ≫ (φ.iso x z).hom)

/-- The exchange of the first two corners commutes with the isomorphisms. -/
theorem swapFirst_push {x y z : V} (h : x ≠ y) (t : O'.TriState y x z) :
    O.swapFirst h (φ.push t) = φ.push (O'.swapFirst h t) :=
  Prod.ext ((φ.isCarried x y h).unbendR _ _ t.2) ((φ.isCarried x y h).bendR _ _ t.1)

/-- The exchange of the last two corners commutes with the isomorphisms. -/
theorem swapLast_push {x y z : V} (h : y ≠ z) (t : O'.TriState x z y) :
    O.swapLast h (φ.push t) = φ.push (O'.swapLast h t) :=
  Prod.ext ((φ.isCarried y z h).unbendL _ _ t.2) ((φ.isCarried y z h).bendL _ _ t.1)

variable {T : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → O'.TriState x y z}

/-- States of all orders stay so along the isomorphisms. -/
theorem isEquivariant_push (hT : O'.IsEquivariant T) :
    O.IsEquivariant fun x y z h₁ h₂ h₃ => φ.push (T x y z h₁ h₂ h₃) where
  first x y z hxy hxz hyz := by
    rw [swapFirst_push, hT.first x y z hxy hxz hyz]
  last x y z hxy hxz hyz := by
    rw [swapLast_push, hT.last x y z hxy hxz hyz]

/-- The pairing of two states is kept. -/
theorem tr_push (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    {x y z : V} (t u : O'.TriState x y z) :
    tr _ ((φ.push t).1 ≫ (φ.push u).2) = tr _ (t.1 ≫ u.2) := by
  simp only [push, Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
    id_tensorHom_id, Category.id_comp]
  rw [hcyc]
  simp

/-- The weight of a tetrahedron is kept. -/
theorem weightAt_push (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (w : Fin 4 → V) (hw : Function.Injective w) :
    O.weightAt (fun x y z h₁ h₂ h₃ => φ.push (T x y z h₁ h₂ h₃)) false w hw =
      O'.weightAt T false w hw := by
  simp only [EdgeObjects.weightAt, EdgeObjects.tetWeight, Bool.false_eq_true, if_false,
    negWeight, push]
  generalize (T (w 1) (w 2) (w 3) _ _ _).1 = α
  generalize (T (w 0) (w 1) (w 3) _ _ _).1 = γ
  generalize (T (w 0) (w 2) (w 3) _ _ _).2 = β
  generalize (T (w 0) (w 1) (w 2) _ _ _).2 = δ
  set i01 := φ.iso (w 0) (w 1)
  set i02 := φ.iso (w 0) (w 2)
  set i12 := φ.iso (w 1) (w 2)
  set i23 := φ.iso (w 2) (w 3)
  set i13 := φ.iso (w 1) (w 3)
  set i03 := φ.iso (w 0) (w 3)
  have key : (i03.inv ≫ γ ≫ (i13.hom ⊗ₘ i01.hom)) ≫
      (i13.inv ≫ α ≫ (i23.hom ⊗ₘ i12.hom)) ▷ O.obj (w 0) (w 1) ≫ (α_ _ _ _).hom ≫
      O.obj (w 2) (w 3) ◁ ((i12.inv ⊗ₘ i01.inv) ≫ δ ≫ i02.hom) ≫
      (i23.inv ⊗ₘ i02.inv) ≫ β ≫ i03.hom =
      i03.inv ≫ (γ ≫ α ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ δ ≫ β) ≫ i03.hom := by
    calc
      _ = i03.inv ≫ γ ≫
          ((i13.hom ≫ i13.inv ≫ α ≫ (i23.hom ⊗ₘ i12.hom)) ⊗ₘ i01.hom) ≫ (α_ _ _ _).hom ≫
          O.obj (w 2) (w 3) ◁ ((i12.inv ⊗ₘ i01.inv) ≫ δ ≫ i02.hom) ≫
          (i23.inv ⊗ₘ i02.inv) ≫ β ≫ i03.hom := by
        simp [← tensorHom_id, tensorHom_comp_tensorHom_assoc]
      _ = i03.inv ≫ γ ≫ α ▷ _ ≫
          (((i23.hom ⊗ₘ i12.hom) ⊗ₘ i01.hom) ≫ (α_ _ _ _).hom ≫
            O.obj (w 2) (w 3) ◁ ((i12.inv ⊗ₘ i01.inv) ≫ δ ≫ i02.hom) ≫
            (i23.inv ⊗ₘ i02.inv)) ≫ β ≫ i03.hom := by
        simp only [← tensorHom_id, Category.assoc, Iso.hom_inv_id_assoc,
          tensorHom_comp_tensorHom_assoc, Category.id_comp]
      _ = _ := by
        rw [associator_naturality_assoc]
        simp [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc]
  rw [key, hcyc]
  simp

/-- The vertex of a state carried along is composed with the isomorphisms. -/
theorem cornerVertex_push {x y z : V} (hxz : x ≠ z) (t : O'.TriState x y z) :
    cornerVertex O hxz (φ.push t) = cornerVertex O' hxz t ≫
      ((φ.iso y z).hom ⊗ₘ ((φ.iso x y).hom ⊗ₘ ((φ.iso z x).hom ⊗ₘ 𝟙 _))) := by
  simp only [cornerVertex, ← φ.η_comp x z hxz, push, Category.assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_assoc,
    Category.comp_id]
  congr 1
  calc
    _ = (t.1 ⊗ₘ 𝟙 _) ≫ (((φ.iso y z).hom ⊗ₘ (φ.iso x y).hom) ⊗ₘ (φ.iso z x).hom) ≫
        (α_ _ _ _).hom ≫ O.obj y z ◁ O.obj x y ◁ (ρ_ (O.obj z x)).inv := by
      rw [tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = _ := by
      rw [associator_naturality_assoc, ← tensorHom_id t.1]
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
      rw [tensorHom_id _ (𝟙_ C), ← rightUnitor_inv_naturality]

variable {ι : Type*} [Fintype ι]

/-- Dual pairs stay so along the isomorphisms. -/
theorem isDualPair_push (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    {x y z : V} {t : ι → O'.TriState x y z}
    (ht : IsDualPair (tracePairing tr (O'.obj x z) (O'.obj y z ⊗ O'.obj x y)) (fun i => (t i).1)
      fun i => (t i).2) :
    IsDualPair (tracePairing tr (O.obj x z) (O.obj y z ⊗ O.obj x y))
      (fun i => (φ.push (t i)).1) fun i => (φ.push (t i)).2 := by
  set a := φ.iso x z
  set b := φ.iso y z
  set c := φ.iso x y
  refine ⟨fun f => ?_, fun g => ?_⟩
  · have h := congrArg (fun e => a.inv ≫ e ≫ (b.hom ⊗ₘ c.hom))
      (ht.1 (a.hom ≫ f ≫ (b.inv ⊗ₘ c.inv)))
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
      tracePairing_apply, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, id_tensorHom_id, Category.comp_id] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (· • (φ.push (t i)).1) ?_) h
    simp only [push, tracePairing_apply, a, b, c]
    rw [← Category.assoc f, ← Category.assoc _ _ (φ.iso x z).hom, hcyc]
    simp
  · have h := congrArg (fun e => (b.inv ⊗ₘ c.inv) ≫ e ≫ a.hom)
      (ht.2 ((b.hom ⊗ₘ c.hom) ≫ g ≫ a.inv))
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
      tracePairing_apply, Category.assoc, Iso.inv_hom_id, tensorHom_comp_tensorHom_assoc,
      id_tensorHom_id, Category.comp_id, Category.id_comp] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (· • (φ.push (t i)).2) ?_) h
    simp only [push, tracePairing_apply, a, b, c, Category.assoc]
    rw [hcyc]
    simp

end EdgeIso

section Comap

variable {V : Type w} {V' : Type w'} (O : EdgeObjects tr V') {f : V → V'}
  (hf : Function.Injective f)

/-- The objects of the directed edges pulled back along an injective map of the vertices. -/
def edgesComap : EdgeObjects tr V where
  obj x y := O.obj (f x) (f y)
  dual x y h := O.dual (f x) (f y) (hf.ne h)
  dual_symm x y h := O.dual_symm (f x) (f y) (hf.ne h)

variable (T : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → O.TriState x y z)

/-- States of triangles pulled back along an injective map of the vertices. -/
def statesComap (x y z : V) (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) :
    (edgesComap O hf).TriState x y z :=
  T (f x) (f y) (f z) (hf.ne h₁) (hf.ne h₂) (hf.ne h₃)

/-- States of all orders stay so when pulled back. -/
theorem isEquivariant_statesComap (hT : O.IsEquivariant T) :
    (edgesComap O hf).IsEquivariant (statesComap O hf T) where
  first _ _ _ hxy hxz hyz := hT.first _ _ _ (hf.ne hxy) (hf.ne hxz) (hf.ne hyz)
  last _ _ _ hxy hxz hyz := hT.last _ _ _ (hf.ne hxy) (hf.ne hxz) (hf.ne hyz)

/-- The weight of a tetrahedron at states pulled back is the weight at the images. -/
theorem weightAt_statesComap (σ : Bool) (w : Fin 4 → V) (hw : Function.Injective w) :
    (edgesComap O hf).weightAt (statesComap O hf T) σ w hw =
      O.weightAt T σ (f ∘ w) (hf.comp hw) := by
  cases σ <;> rfl

/-- The vertex of a state pulled back is the vertex at the images. -/
theorem cornerVertex_statesComap {x y z : V} (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) :
    cornerVertex (edgesComap O hf) h₂ (statesComap O hf T x y z h₁ h₂ h₃) =
      cornerVertex O (hf.ne h₂) (T _ _ _ (hf.ne h₁) (hf.ne h₂) (hf.ne h₃)) :=
  rfl

end Comap

end ShortProofs.TuraevViroExtended
