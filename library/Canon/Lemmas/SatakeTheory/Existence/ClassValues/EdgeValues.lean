import Canon.Lemmas.SatakeTheory.Existence.ClassValues.DegreeClasses

/-!
# Values of edges of the family of modules on classes

An edge of the family of modules takes tuples of classes of homology, with their degrees, to tuples
of classes.  Along a triangle the values of the long edge are the values of the values of the short
ones, with the sign of regrouping the inputs.

## Main definitions

* `SatakeTheory.ClassTuple k`: classes at all positions of a vertex.
* `SatakeTheory.Takes f ξ η`: the edge `f` takes the classes `ξ` to `η`.

## Main results

* `SatakeTheory.Takes.comp`, `SatakeTheory.Takes.comp_smul`: triangles.
-/

noncomputable section

universe u

open CategoryTheory Simplicial DerivedGeometry DerivedGeometry.Koszul InfinityCat LanglandsTheory

namespace SatakeTheory

variable {k : Type u} [CommRing k] {a b c a' b' : (moduleFamily k) _⦋0⦌}

/-- The classes at a position of a vertex of the family of modules, with their degrees. -/
abbrev VertexClass (a : (moduleFamily k) _⦋0⦌) (i : Fin (vertexTuple a).index.card) : Type u :=
  DegreeClass ((vertexTuple a).obj i)

variable (k) in
/-- Classes with degrees at all positions of a vertex of the family of modules. -/
structure ClassTuple : Type (u + 1) where
  /-- The vertex. -/
  vertex : (moduleFamily k) _⦋0⦌
  /-- The classes. -/
  cls (i : Fin (vertexTuple vertex).index.card) : VertexClass vertex i

/-- A tuple of classes with a sign. -/
def ClassTuple.smul (s : ℤˣ) (ξ : ClassTuple k) : ClassTuple k where
  vertex := ξ.vertex
  cls i := (ξ.cls i).smul s

theorem ClassTuple.smul_one (ξ : ClassTuple k) : ξ.smul 1 = ξ :=
  congrArg (ClassTuple.mk ξ.vertex) (funext fun i => DegreeClass.smul_one (ξ.cls i))

theorem ClassTuple.smul_smul (s t : ℤˣ) (ξ : ClassTuple k) :
    (ξ.smul t).smul s = ξ.smul (s * t) :=
  congrArg (ClassTuple.mk ξ.vertex) (funext fun i => DegreeClass.smul_smul s t (ξ.cls i))

/-- An edge takes a tuple of classes to the tuple of its values. -/
def Takes (f : SSet.Edge a b) (ξ η : ClassTuple k) : Prop :=
  ∃ x, ξ = ⟨a, x⟩ ∧ η = ⟨b, fun j => degreeValue (levelEdgeMap f) j x⟩

variable {ξ ξ' η η' θ : ClassTuple k} {f : SSet.Edge a b}

/-- An edge has values at all classes at its source. -/
theorem exists_takes (f : SSet.Edge a b) (h : ξ.vertex = a) : ∃ η, Takes f ξ η := by
  obtain ⟨_, x⟩ := ξ
  subst h
  exact ⟨_, x, rfl, rfl⟩

/-- The values are determined. -/
theorem Takes.unique (h : Takes f ξ η) (h' : Takes f ξ η') : η = η' := by
  obtain ⟨x, rfl, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := h'
  cases hy
  rfl

theorem Takes.source (h : Takes f ξ η) : ξ.vertex = a := by
  obtain ⟨x, rfl, rfl⟩ := h
  rfl

theorem Takes.target (h : Takes f ξ η) : η.vertex = b := by
  obtain ⟨x, rfl, rfl⟩ := h
  rfl

/-- The values only depend on the simplex of an edge. -/
theorem takes_congr {f' : SSet.Edge a' b'} (h : f.edge = f'.edge) : Takes f ξ η ↔ Takes f' ξ η := by
  obtain rfl : a = a' := f.src_eq.symm.trans ((congrArg _ h).trans f'.src_eq)
  obtain rfl : b = b' := f.tgt_eq.symm.trans ((congrArg _ h).trans f'.tgt_eq)
  obtain rfl : f = f' := SSet.Edge.ext h
  rfl

/-- A degenerate edge keeps all classes. -/
theorem takes_id (h : ξ.vertex = a) : Takes (SSet.Edge.id a) ξ ξ := by
  obtain ⟨_, x⟩ := ξ
  subst h
  refine ⟨x, rfl, congrArg _ (funext fun j => ?_)⟩
  rw [levelEdgeMap_id, degreeValue_id]

variable [Algebra ℚ k] {g : SSet.Edge b c} {h : SSet.Edge a c}

/-- **Along a triangle** the values are values of values, with the sign of regrouping. -/
theorem Takes.comp_smul (T : SSet.Edge.CompStruct f g h) {x : ∀ i, VertexClass a i} {s : ℤˣ}
    (hs : ∀ l, (crossing (levelEdgeMap f).indexHom (fibre (levelEdgeMap h).indexHom l)
      fun i => (x i).1).negOnePow = s) (hf : Takes f ⟨a, x⟩ η) (hg : Takes g η θ) :
    Takes h ⟨a, x⟩ (θ.smul s) := by
  obtain ⟨x', hx, rfl⟩ := hf
  cases hx
  obtain ⟨y, hy, rfl⟩ := hg
  cases hy
  refine ⟨x, rfl, congrArg (ClassTuple.mk c) (funext fun l => ?_)⟩
  have hi := levelEdgeMap_comp_indexHom T
  refine Eq.trans ?_ (degreeValue_eq_of_isHomologousOnCycles l (isHomologousOnCycles_comp T) hi x)
  rw [degreeValue_comp, hi, hs]

/-- Along a triangle where no inputs are regrouped the values are values of values. -/
theorem Takes.comp (T : SSet.Edge.CompStruct f g h)
    (hs : ∀ l v, crossing (levelEdgeMap f).indexHom (fibre (levelEdgeMap h).indexHom l) v = 0)
    (hf : Takes f ξ η) (hg : Takes g η θ) : Takes h ξ θ := by
  obtain ⟨x, rfl, -⟩ := id hf
  have := hf.comp_smul T (s := 1) (fun l => by rw [hs, Int.negOnePow_zero]) hg
  rwa [θ.smul_one] at this

end SatakeTheory
