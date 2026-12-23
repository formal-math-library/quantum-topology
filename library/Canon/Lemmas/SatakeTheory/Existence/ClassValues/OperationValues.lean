import Canon.Lemmas.SatakeTheory.Existence.ClassValues.TestValues

/-!
# Values of operators at test points

A section of the family on correspondences over a chain of operators takes, at a test point whose
operation has a part from one level of the chain to a position of a later one, classes at the
inputs of the part to a class at its output.  It is determined by the classes at the inputs, and
operators that follow each other have the values of the values.

## Main definitions

* `SatakeTheory.IsValue`: the value of an operator at a test point.

## Main results

* `SatakeTheory.isValue_restrict_iff`: faces of a chain.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul
  LanglandsTheory LanglandsSpectral

namespace SatakeTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n m : ℕ}

section Parts

variable (σ : ComposableArrows O n) {i j l : Fin (n + 1)} (hij : i ≤ j) (hjl : j ≤ l)

/-- The operation from one level to a position of another one, at its inputs. -/
abbrev intervalPart (b : Fin (π.obj (σ.obj j)).card) : SubOperation π σ :=
  ⟨i, i, j, le_rfl, hij, b⟩

/-- The identity of a colour. -/
abbrev levelPart (i : Fin (n + 1)) (a : Fin (π.obj (σ.obj i)).card) : SubOperation π σ :=
  ⟨i, i, i, le_rfl, le_rfl, a⟩

variable {σ}

/-- The map to an input. -/
def atInput {a : Fin (π.obj (σ.obj i)).card} {b : Fin (π.obj (σ.obj j)).card}
    (ha : positionMap π (σ.map (homOfLE hij)) a = some b) :
    intervalPart σ hij b ⟶ levelPart σ i a :=
  ⟨le_rfl, le_rfl, hij, ha⟩

/-- A position is over itself. -/
theorem positionMap_le_refl (b : Fin (π.obj (σ.obj j)).card) :
    positionMap π (σ.map (homOfLE (le_refl j))) b = some b := by
  rw [show σ.map (homOfLE (le_refl j)) = 𝟙 _ from σ.map_id _, positionMap_id]

/-- The map to the output. -/
def atOutput (b : Fin (π.obj (σ.obj j)).card) : intervalPart σ hij b ⟶ levelPart σ j b :=
  ⟨hij, hij, le_rfl, positionMap_le_refl b⟩

/-- The map to a first operation. -/
def atFirst {b : Fin (π.obj (σ.obj j)).card} {c : Fin (π.obj (σ.obj l)).card}
    (hb : positionMap π (σ.map (homOfLE hjl)) b = some c) :
    intervalPart σ (hij.trans hjl) c ⟶ intervalPart σ hij b :=
  ⟨le_rfl, le_rfl, hjl, hb⟩

/-- The map to the second operation. -/
def atSecond (c : Fin (π.obj (σ.obj l)).card) :
    intervalPart σ (hij.trans hjl) c ⟶ intervalPart σ hjl c :=
  ⟨hij, hij, le_rfl, positionMap_le_refl c⟩

end Parts

variable {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π} {σ : ComposableArrows O n}

/-- The map to a smaller part at one test point. -/
def shrink {z : T} {x y : SubOperation π σ} {g : o.obj z ⟶ (SubOperation.toOperation σ).obj x}
    (h : x ⟶ y) {g' : o.obj z ⟶ (SubOperation.toOperation σ).obj y}
    (w : g ≫ (SubOperation.toOperation σ).map h = g') :
    (⟨z, x, g⟩ : PartTest o σ) ⟶ ⟨z, y, g'⟩ where
  left := 𝟙 z
  right := h
  w := by simp [w]

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {G : nerve (OperationTest o) ⟶ W}
  (hG : G ≫ ω = smallNerveMap (Comma.snd _ _)) {k : Type u} [CommRing k]
  (s : partPoints ω σ ⟶ moduleFamily k) {i j l : Fin (n + 1)} (hij : i ≤ j) (hjl : j ≤ l)

/-- **The value of an operator at a test point**: there are classes at the whole of the operation
with given classes at the inputs and the given class at the output. -/
def IsValue (b : Fin (π.obj (σ.obj j)).card) {z : T}
    (g : o.obj z ⟶ (SubOperation.toOperation σ).obj (intervalPart σ hij b))
    (ξ : Fin (π.obj (σ.obj i)).card → ClassTuple k) (η : ClassTuple k) : Prop :=
  ∃ ζ, (∀ a (ha : positionMap π (σ.map (homOfLE hij)) a = some b),
      Takes (testEdge hG s (shrink (g := g) (atInput hij ha) rfl)) ζ (ξ a)) ∧
    Takes (testEdge hG s (shrink (g := g) (atOutput hij b) rfl)) ζ η

/-- The value of a face. -/
theorem isValue_restrict_iff (τ : Fin (m + 1) →o Fin (n + 1)) {i j : Fin (m + 1)} (hij : i ≤ j)
    (b : Fin (π.obj ((σ.whiskerLeft τ.monotone.functor).obj j)).card) {z : T}
    (g : o.obj z ⟶ (SubOperation.toOperation (σ.whiskerLeft τ.monotone.functor)).obj
      (intervalPart (σ.whiskerLeft τ.monotone.functor) hij b))
    (ξ : Fin (π.obj ((σ.whiskerLeft τ.monotone.functor).obj i)).card → ClassTuple k)
    (η : ClassTuple k) :
    IsValue hG (partPoints.restrict ω σ τ ≫ s) hij b g ξ η ↔
      IsValue hG s (τ.monotone hij) b g ξ η := by
  refine exists_congr fun ζ => and_congr (forall_congr' fun a => forall_congr' fun ha => ?_) ?_
  · exact takes_testEdge_restrict hG s τ _
  · exact takes_testEdge_restrict hG s τ _

section Maps

variable {z : T} {x y y' : SubOperation π σ}
  {g : o.obj z ⟶ (SubOperation.toOperation σ).obj x}

/-- Maps to smaller parts compose. -/
theorem shrink_comp (h : x ⟶ y) (h' : y ⟶ y') {g' : o.obj z ⟶ (SubOperation.toOperation σ).obj y}
    {g'' : o.obj z ⟶ (SubOperation.toOperation σ).obj y'}
    (w : g ≫ (SubOperation.toOperation σ).map h = g')
    (w' : g' ≫ (SubOperation.toOperation σ).map h' = g'')
    (w'' : g ≫ (SubOperation.toOperation σ).map (h ≫ h') = g'') :
    shrink h w ≫ shrink h' w' = shrink (h ≫ h') w'' :=
  CommaMorphism.ext (Category.id_comp _) rfl

variable {s}

/-- The values along a map to a smaller part only depend on the part. -/
theorem takes_shrink_congr {h h' : x ⟶ y} {g' g'' : o.obj z ⟶ (SubOperation.toOperation σ).obj y}
    (w : g ≫ (SubOperation.toOperation σ).map h = g')
    (w' : g ≫ (SubOperation.toOperation σ).map h' = g'') {ξ η : ClassTuple k} :
    Takes (testEdge hG s (shrink h w)) ξ η ↔ Takes (testEdge hG s (shrink h' w')) ξ η := by
  obtain rfl : h = h' := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  subst w w'
  rfl

variable [Algebra ℚ k] {β : W ⟶ DGAlgebra k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s) {ξ η θ : ClassTuple k}

include hs in
/-- Values along maps to smaller parts compose, if one of the maps keeps the level. -/
theorem takes_shrink_comp {t : SubOperation π σ} {h : x ⟶ y} {h' : y ⟶ t} {h'' : x ⟶ t}
    {g₁ : o.obj z ⟶ (SubOperation.toOperation σ).obj y}
    {g₂ g₂' : o.obj z ⟶ (SubOperation.toOperation σ).obj t}
    (w : g ≫ (SubOperation.toOperation σ).map h = g₁)
    (w' : g₁ ≫ (SubOperation.toOperation σ).map h' = g₂)
    (w'' : g ≫ (SubOperation.toOperation σ).map h'' = g₂')
    (hl : x.level = y.level ∨ y.level = t.level) (e : Takes (testEdge hG s (shrink h w)) ξ η)
    (e' : Takes (testEdge hG s (shrink h' w')) η θ) :
    Takes (testEdge hG s (shrink h'' w'')) ξ θ := by
  have w₀ : g ≫ (SubOperation.toOperation σ).map (h ≫ h') = g₂ := by
    rw [Functor.map_comp, ← Category.assoc, w, w']
  refine (takes_shrink_congr hG w₀ w'').1 ?_
  rw [← shrink_comp h h' w w' w₀]
  obtain hl | hl := hl
  exacts [takes_testEdge_comp_left hG hs _ hl e e', takes_testEdge_comp_right hG hs _ hl e e']

include hs in
/-- The second of two maps to smaller parts takes the value of the first to that of the
composite. -/
theorem takes_shrink_of_comp {t : SubOperation π σ} {h : x ⟶ y} {h' : y ⟶ t} {h'' : x ⟶ t}
    {g₁ : o.obj z ⟶ (SubOperation.toOperation σ).obj y}
    {g₂ g₂' : o.obj z ⟶ (SubOperation.toOperation σ).obj t}
    (w : g ≫ (SubOperation.toOperation σ).map h = g₁)
    (w' : g₁ ≫ (SubOperation.toOperation σ).map h' = g₂)
    (w'' : g ≫ (SubOperation.toOperation σ).map h'' = g₂')
    (hl : x.level = y.level ∨ y.level = t.level) (e : Takes (testEdge hG s (shrink h w)) ξ η)
    (e'' : Takes (testEdge hG s (shrink h'' w'')) ξ θ) :
    Takes (testEdge hG s (shrink h' w')) η θ := by
  obtain ⟨θ', e'⟩ := exists_takes (testEdge hG s (shrink h' w')) e.target
  rwa [(takes_shrink_comp hG hs w w' w'' hl e e').unique e''] at e'

end Maps

end SatakeTheory
