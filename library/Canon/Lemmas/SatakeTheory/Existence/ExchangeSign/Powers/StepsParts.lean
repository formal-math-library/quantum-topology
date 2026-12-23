import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignSteps
import Canon.Lemmas.SatakeTheory.Existence.StepMaps

/-!
# Parts of operators between steps

Operators from steps to steps, each at one of its outputs, form a category: a map goes to a part
that has one input below each of its inputs.  All steps are placed at one point, each once.

## Main definitions

* `SatakeTheory.StepsPart`: the parts of operators between steps.
* `SatakeTheory.StepsPart.toFirst`, `SatakeTheory.StepsPart.toSecond`: the factors of a composite.
* `SatakeTheory.StepsPart.placed`, `SatakeTheory.StepsPart.placedMap`: their steps at one point.
-/

noncomputable section

universe u w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperation FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

/-- An operator from steps to steps, at one of its outputs. -/
structure StepsPart where
  /-- The number of inputs. -/
  source : ℕ
  /-- The number of outputs. -/
  size : ℕ
  /-- The operator. -/
  operator : steps.{w} source ⟶ steps size
  /-- The output. -/
  output : Fin size

namespace StepsPart

/-- The part as an operation. -/
@[reducible] def operation (x : StepsPart.{w}) : FactorisationOperation.{w} :=
  partAt x.operator x.output

/-- Maps to parts, with one input below each of their inputs. -/
@[ext]
structure Hom (x y : StepsPart.{w}) where
  /-- The map of operations. -/
  operation : x.operation ⟶ y.operation
  existsUnique_index {b : Fin y.source} (hb : y.operator.index b = some y.output) :
    ∃! a : Fin x.source, operation.pre.index a = some b

/-- The inputs below the inputs of a part. -/
theorem Hom.index_of_pre {x y : StepsPart.{w}} (e : Hom x y) {a : Fin x.source} {b : Fin y.source}
    (ha : e.operation.pre.index a = some b) (hb : y.operator.index b = some y.output) :
    x.operator.index a = some x.output := by
  have h : (e.operation.pre ≫ y.operator ≫ e.operation.post).index a = some x.output :=
    comp_eq_some ha (comp_eq_some hb e.operation.map_root)
  rwa [e.operation.fac] at h

instance : Category StepsPart.{w} where
  Hom := Hom
  id x := ⟨𝟙 _, fun {b} _ => ⟨b, rfl, fun _ h => Option.some_injective _ h⟩⟩
  comp {x y z} e e' := ⟨e.operation ≫ e'.operation, fun {b} hb => by
    obtain ⟨b', hb', hu'⟩ := e'.existsUnique_index hb
    obtain ⟨a, ha, hu⟩ := e.existsUnique_index (e'.index_of_pre hb' hb)
    refine ⟨a, comp_eq_some ha hb', fun a' h => hu _ ?_⟩
    obtain ⟨b'', h₁, h₂⟩ := exists_of_comp_eq_some h
    exact (hu' b'' h₂) ▸ h₁⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

section Factors

variable {p q r : ℕ} {f : steps.{w} p ⟶ steps q} {g : steps.{w} q ⟶ steps r}
  {h : steps.{w} p ⟶ steps r} (w : f ≫ g = h)

/-- The first factor of a composite. -/
def toFirst {b : Fin q} {c : Fin r} (hb : g.index b = some c) :
    (⟨p, r, h, c⟩ : StepsPart.{w}) ⟶ ⟨p, q, f, b⟩ where
  operation := ⟨𝟙 _, g, (Category.id_comp _).trans w, hb⟩
  existsUnique_index {b} _ := ⟨b, rfl, fun _ h => Option.some_injective _ h⟩

/-- The second factor of a composite. -/
def toSecond (c : Fin r) (hc : ∀ b, g.index b = some c → ∃! a : Fin p, f.index a = some b) :
    (⟨p, r, h, c⟩ : StepsPart.{w}) ⟶ ⟨q, r, g, c⟩ where
  operation := ⟨f, 𝟙 _, (congrArg (f ≫ ·) (Category.comp_id g)).trans w, rfl⟩
  existsUnique_index {b} hb := hc b hb

end Factors

/-! ### Their steps at one point -/

variable {k : Type u} [Field k] {K : CommAlgCat.{u} k} (c : K) {x y : StepsPart.{w}}

/-- The steps of a part placed at one point, with multiplicities. -/
def placed (x : StepsPart.{w}) (m : Fin x.source → ℤ) : SpacedSteps.{u, w} c where
  operation := x.operation
  algebra := K
  place _ := 𝟙 K
  isUnit_sub _ _ h := (h trivial).elim
  sub_mem _ _ _ := by simp
  multiplicity (a : Fin x.source) _ := if x.operator.index a = some x.output then m a else 0
  reaches (a : Fin x.source) (j : Fin 1) h := by
    have ha : x.operator.index a = some x.output := by
      by_contra ha
      exact h (if_neg ha)
    exact ⟨ha, 0, Subsingleton.elim (α := Fin 1) _ _⟩

/-- The multiplicity of the steps that go to an input of a part. -/
theorem setMultiplicity_placed {m : Fin x.source → ℤ} {ρ : FactorisationOperation.{w}}
    (e : x.operation ⟶ ρ) {b : Fin ρ.src.index.card} (hb : b ∈ heckeInputs ρ) (j : Fin 1) :
    setMultiplicity (x.placed c m).multiplicity (inputsOver e {b}) j =
      ∑ᶠ a ∈ {a : Fin x.source | e.pre.index a = some b}, m a := by
  refine finsum_mem_congr (Set.ext fun a => ?_) fun a ha => if_pos ?_
  · exact ⟨fun ⟨_, _, hx, ha, _⟩ => ha.trans (congrArg some hx),
      fun ha => ⟨rfl, b, rfl, ha, hb.2⟩⟩
  · have h' : (e.pre ≫ ρ.hom ≫ e.post).index a = some x.output :=
      comp_eq_some ha (comp_eq_some hb.2 e.map_root)
    rwa [e.fac] at h'

/-- A map to steps placed at this point. -/
def placedTo {m : Fin x.source → ℤ} {A : SpacedSteps.{u, w} c} [Subsingleton (Label A.operation)]
    (e : x.operation ⟶ A.operation) (φ : K ⟶ A.algebra) (hφ : ∀ i, φ = A.place i)
    (h : ∀ b ∈ heckeInputs A.operation,
      ∑ᶠ a ∈ {a : Fin x.source | e.pre.index a = some b}, m a = A.multiplicity b 0) :
    (x.placed c m).Hom A where
  operation := e
  map := φ
  place_comp i := (Category.id_comp φ).trans (hφ i)
  multiplicity_eq b hb j := by
    refine (setMultiplicity_placed c e hb j).trans ((h b hb).trans ?_)
    exact (Finset.sum_eq_single_of_mem (0 : Label A.operation)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Subsingleton.elim (α := Fin 1) _ _⟩)
      fun i _ h => (h (Subsingleton.elim i 0)).elim).symm

/-- Maps of parts as maps of spaced steps. -/
def placedMap {m : Fin x.source → ℤ} {m' : Fin y.source → ℤ} (e : x.operation ⟶ y.operation)
    (h : ∀ b, y.operator.index b = some y.output →
      ∑ᶠ a ∈ {a : Fin x.source | e.pre.index a = some b}, m a = m' b) :
    (x.placed c m).Hom (y.placed c m') :=
  have : Subsingleton (Label (y.placed c m').operation) := inferInstanceAs (Subsingleton (Fin 1))
  placedTo c (A := y.placed c m') e (𝟙 K) (fun _ => rfl) fun b hb => (h b hb.2).trans
    (if_pos hb.2).symm

end StepsPart

end SatakeTheory
