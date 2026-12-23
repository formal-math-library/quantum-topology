import Canon.DouglasReutter.TenJ
import Canon.Lemmas.DouglasReutter.Locality.Frames
import Canon.Lemmas.DouglasReutter.SimplexBoundary

/-!
# The 10j symbol of a labelled 4-simplex

The invariance proof of Douglas and Reutter evaluates the 10j symbol on labels given by hand: ten
objects and ten 1-morphisms on the edges and the triangles of a single 4-simplex
(`DouglasReutter.Moves.posValue`, `DouglasReutter.Moves.negValue`), or a state on a 4-simplex from a
finite palette (`DouglasReutter.Locality.symbolAt`, `DouglasReutter.Locality.pentValue`).  The
official symbol `DouglasReutter.State.tenJ` belongs to a state of a whole oriented triangulation.

* The symbol of a state at a 4-simplex is the value at the labels of its faces
  (`Published3.Links.LabelledSimplex.symbol_true`, `Published3.Links.LabelledSimplex.symbol_false`).
* Conversely simple labels of one 4-simplex extend to a state of the boundary of the 5-simplex
  (`Published3.Links.LabelledSimplex.Labels.state`) that repeats them on two 4-simplices, one of
  either sign, so every value at simple labels is an official symbol
  (`Published3.Links.LabelledSimplex.posValue_agreement`,
  `Published3.Links.LabelledSimplex.negValue_agreement`), in particular for the labels from a
  palette (`Published3.Links.LabelledSimplex.symbolAt_false_agreement`,
  `Published3.Links.LabelledSimplex.pentValue_false_agreement` and their positive forms).
-/

namespace Published3.Links.LabelledSimplex

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex DouglasReutter
open TriangulationB.simplexBoundaryB

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)]

/-- Simple labels of the edges and the triangles of a 4-simplex with the vertices `0`, …, `4`. -/
structure Labels (M : SemistrictMonoidal B) where
  /-- The objects of the edges. -/
  {o₀₁ o₀₂ o₀₃ o₀₄ o₁₂ o₁₃ o₁₄ o₂₃ o₂₄ o₃₄ : B}
  /-- The 1-morphism of the triangle `012`. -/
  t₀₁₂ : M.tensorObj o₀₁ o₁₂ ⟶ o₀₂
  /-- The 1-morphism of the triangle `013`. -/
  t₀₁₃ : M.tensorObj o₀₁ o₁₃ ⟶ o₀₃
  /-- The 1-morphism of the triangle `014`. -/
  t₀₁₄ : M.tensorObj o₀₁ o₁₄ ⟶ o₀₄
  /-- The 1-morphism of the triangle `023`. -/
  t₀₂₃ : M.tensorObj o₀₂ o₂₃ ⟶ o₀₃
  /-- The 1-morphism of the triangle `024`. -/
  t₀₂₄ : M.tensorObj o₀₂ o₂₄ ⟶ o₀₄
  /-- The 1-morphism of the triangle `034`. -/
  t₀₃₄ : M.tensorObj o₀₃ o₃₄ ⟶ o₀₄
  /-- The 1-morphism of the triangle `123`. -/
  t₁₂₃ : M.tensorObj o₁₂ o₂₃ ⟶ o₁₃
  /-- The 1-morphism of the triangle `124`. -/
  t₁₂₄ : M.tensorObj o₁₂ o₂₄ ⟶ o₁₄
  /-- The 1-morphism of the triangle `134`. -/
  t₁₃₄ : M.tensorObj o₁₃ o₃₄ ⟶ o₁₄
  /-- The 1-morphism of the triangle `234`. -/
  t₂₃₄ : M.tensorObj o₂₃ o₃₄ ⟶ o₂₄
  isSimple : IsSimple o₀₁ ∧ IsSimple o₀₂ ∧ IsSimple o₀₃ ∧ IsSimple o₀₄ ∧ IsSimple o₁₂ ∧
    IsSimple o₁₃ ∧ IsSimple o₁₄ ∧ IsSimple o₂₃ ∧ IsSimple o₂₄ ∧ IsSimple o₃₄
  simple : Simple t₀₁₂ ∧ Simple t₀₁₃ ∧ Simple t₀₁₄ ∧ Simple t₀₂₃ ∧ Simple t₀₂₄ ∧ Simple t₀₃₄ ∧
    Simple t₁₂₃ ∧ Simple t₁₂₄ ∧ Simple t₁₃₄ ∧ Simple t₂₃₄

namespace Labels

variable {M : SemistrictMonoidal B} (L : Labels M)

/-- The object of an edge of the 5-simplex: the vertices `4` and `5` both stand for the vertex `4`
of the 4-simplex, and the edge between them has the unit. -/
def obj : Fin 6 → Fin 6 → B
  | 0, 1 => L.o₀₁
  | 0, 2 => L.o₀₂
  | 0, 3 => L.o₀₃
  | 0, 4 => L.o₀₄
  | 0, 5 => L.o₀₄
  | 1, 2 => L.o₁₂
  | 1, 3 => L.o₁₃
  | 1, 4 => L.o₁₄
  | 1, 5 => L.o₁₄
  | 2, 3 => L.o₂₃
  | 2, 4 => L.o₂₄
  | 2, 5 => L.o₂₄
  | 3, 4 => L.o₃₄
  | 3, 5 => L.o₃₄
  | _, _ => M.tensorUnit

/-- The 1-morphism of a triangle of the 5-simplex. -/
def hom : ∀ x y z : Fin 6, Option (M.tensorObj (L.obj x y) (L.obj y z) ⟶ L.obj x z)
  | 0, 1, 2 => some L.t₀₁₂
  | 0, 1, 3 => some L.t₀₁₃
  | 0, 1, 4 => some L.t₀₁₄
  | 0, 1, 5 => some L.t₀₁₄
  | 0, 2, 3 => some L.t₀₂₃
  | 0, 2, 4 => some L.t₀₂₄
  | 0, 2, 5 => some L.t₀₂₄
  | 0, 3, 4 => some L.t₀₃₄
  | 0, 3, 5 => some L.t₀₃₄
  | 0, 4, 5 => some (eqToHom (M.tensorObj_unit_right _))
  | 1, 2, 3 => some L.t₁₂₃
  | 1, 2, 4 => some L.t₁₂₄
  | 1, 2, 5 => some L.t₁₂₄
  | 1, 3, 4 => some L.t₁₃₄
  | 1, 3, 5 => some L.t₁₃₄
  | 1, 4, 5 => some (eqToHom (M.tensorObj_unit_right _))
  | 2, 3, 4 => some L.t₂₃₄
  | 2, 3, 5 => some L.t₂₃₄
  | 2, 4, 5 => some (eqToHom (M.tensorObj_unit_right _))
  | 3, 4, 5 => some (eqToHom (M.tensorObj_unit_right _))
  | _, _, _ => none

/-- Every triangle has a 1-morphism. -/
theorem isSome_hom {x y z : Fin 6} (hxy : x < y) (hyz : y < z) : (L.hom x y z).isSome := by
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | skip
  all_goals fin_cases z <;> first | exact absurd hyz (by decide) | rfl

variable {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k)

include h in
/-- The objects of the edges are simple. -/
theorem isSimple_obj {x y : Fin 6} (hxy : x < y) : IsSimple (L.obj x y) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₀⟩ := L.isSimple
  fin_cases x <;> fin_cases y <;>
    first | exact absurd hxy (by decide) | assumption | exact h.isSimple_tensorUnit

include h in
/-- The 1-morphisms of the triangles are simple. -/
theorem simple_hom {x y z : Fin 6} (hxy : x < y) (hyz : y < z) :
    Simple ((L.hom x y z).get (L.isSome_hom hxy hyz)) := by
  have := h.locallyLinear
  have key {X Y : B} (hY : IsSimple Y) (e : X = Y) : Simple (eqToHom e) := by
    subst e
    exact h.isPresemisimple.simple_id_of_isSimple hY
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₀⟩ := L.simple
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | skip
  all_goals
    fin_cases z <;> first | exact absurd hyz (by decide) | assumption | skip
  all_goals exact key (L.isSimple_obj h (by decide)) (M.tensorObj_unit_right _)

/-- The state of the boundary of the 5-simplex. -/
def state : State M (TriangulationB.simplexBoundaryB 4).complex.toPreAbstractSimplicialComplex where
  obj e := L.obj e.1.1 e.1.2
  hom t := (L.hom t.1.1 t.1.2.1 t.1.2.2).get (L.isSome_hom t.2.1 t.2.2.1)
  isSimple_obj e := L.isSimple_obj h e.2.1
  simple_hom t := L.simple_hom h t.2.1 t.2.2.1

end Labels

/-- The 4-simplices `01235` and `01234` of the boundary of the 5-simplex. -/
def simplex : Bool → CraneYetter.simplexBoundaryB.complex.OrdFourSimplex
  | true => ⟨(0, 1, 2, 3, 5), by decide, by decide, by decide, by decide,
      Finset.insert_nonempty _ _, by decide⟩
  | false => ⟨(0, 1, 2, 3, 4), by decide, by decide, by decide, by decide,
      Finset.insert_nonempty _ _, by decide⟩

/-- They have the signs `+1` and `-1`. -/
theorem agreesWithOrder_simplex (ε : Bool) : agreesWithOrder (orientation 4) (simplex ε) = ε := by
  have hv : ∀ i, (facet (n := 4) (cond ε 4 5)).vertex i = (simplex ε).toFun i := fun i =>
    (facet_vertex (n := 4) _ i).trans (by cases ε <;> fin_cases i <;> rfl)
  have hs : (orientation 4).sign (facet (n := 4) (cond ε 4 5)) = 1 ↔ ε = true := by
    rw [orientation_sign_facet]
    cases ε <;> decide
  refine Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ⟨fun ⟨s, h, h'⟩ => hs.1 ?_, fun h =>
    ⟨_, hv, hs.2 h⟩⟩)
  exact CraneYetter.simplex_eq_of_vertex_eq (fun i => (hv i).trans (h i).symm) ▸ h'

section Symbol

variable {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {X : Type u₁} [TopologicalSpace X] {T : TriangulationB X} (oT : T.Orientation 4)
  (Γ : State M T.complex.toPreAbstractSimplicialComplex)
  {ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex}

variable (k ξ) in
/-- The maps that are linear in five vectors, one from an associator state space of each face of a
4-simplex, with the spaces that belong to the sign `ε`. -/
abbrev SymbolSpace (ε : Bool) : Type _ :=
  Γ.AssocSpace ε ξ.face0 →ₗ[k] Γ.AssocSpace (!ε) ξ.face1 →ₗ[k] Γ.AssocSpace ε ξ.face2 →ₗ[k]
    Γ.AssocSpace (!ε) ξ.face3 →ₗ[k] Γ.AssocSpace ε ξ.face4 →ₗ[k] k

variable {Γ} in
/-- A 5-linear map for the sign `ε`, its domain written with an equal sign `ε'`. -/
def withSign {ε ε' : Bool} (hε : ε = ε') (z : SymbolSpace k Γ ξ ε) : SymbolSpace k Γ ξ ε' :=
  hε ▸ z

/-- The symbol is the branch of the official definition for the sign. -/
theorem withSign_tenJ {ε : Bool} (hε : agreesWithOrder oT ξ = ε) :
    withSign hε (Γ.tenJ h S oT ξ) = Γ.tenJOfSign h S ξ ε := by
  subst hε
  rfl

/-- **The symbol of a state at a positive 4-simplex** is the value at its labels. -/
theorem symbol_true (hε : agreesWithOrder oT ξ = true) (a₀ : Γ.AssocSpace true ξ.face0)
    (b₁ : Γ.AssocSpace false ξ.face1) (a₂ : Γ.AssocSpace true ξ.face2)
    (b₃ : Γ.AssocSpace false ξ.face3) (a₄ : Γ.AssocSpace true ξ.face4) :
    withSign hε (Γ.tenJ h S oT ξ) a₀ b₁ a₂ b₃ a₄ =
      Moves.posValue h S (Γ.hom ξ.face4.face3) (Γ.hom ξ.face4.face0) (Γ.hom ξ.face0.face0)
        (Γ.hom ξ.face4.face2) (Γ.hom ξ.face4.face1) (Γ.hom ξ.face0.face2) (Γ.hom ξ.face0.face1)
        (Γ.hom ξ.face2.face2) (Γ.hom ξ.face3.face1) (Γ.hom ξ.face1.face1) a₄ a₂ a₀ b₃ b₁ := by
  rw [withSign_tenJ]
  rfl

/-- **The symbol of a state at a negative 4-simplex** is the value at its labels. -/
theorem symbol_false (hε : agreesWithOrder oT ξ = false) (b₀ : Γ.AssocSpace false ξ.face0)
    (a₁ : Γ.AssocSpace true ξ.face1) (b₂ : Γ.AssocSpace false ξ.face2)
    (a₃ : Γ.AssocSpace true ξ.face3) (b₄ : Γ.AssocSpace false ξ.face4) :
    withSign hε (Γ.tenJ h S oT ξ) b₀ a₁ b₂ a₃ b₄ =
      Moves.negValue h S (Γ.hom ξ.face4.face3) (Γ.hom ξ.face4.face0) (Γ.hom ξ.face0.face0)
        (Γ.hom ξ.face4.face2) (Γ.hom ξ.face4.face1) (Γ.hom ξ.face0.face2) (Γ.hom ξ.face0.face1)
        (Γ.hom ξ.face2.face2) (Γ.hom ξ.face3.face1) (Γ.hom ξ.face1.face1) a₁ a₃ b₀ b₂ b₄ := by
  rw [withSign_tenJ]
  rfl

variable (L : Labels M)

/-- **The value of a positive 4-simplex at simple labels is an official symbol**: that of the state
with these labels. -/
theorem posValue_agreement (a₄ : assocLeft M L.t₀₁₂ L.t₀₂₃ ⟶ assocRight M L.t₁₂₃ L.t₀₁₃)
    (a₂ : assocLeft M L.t₀₁₃ L.t₀₃₄ ⟶ assocRight M L.t₁₃₄ L.t₀₁₄)
    (a₀ : assocLeft M L.t₁₂₃ L.t₁₃₄ ⟶ assocRight M L.t₂₃₄ L.t₁₂₄)
    (b₃ : assocRight M L.t₁₂₄ L.t₀₁₄ ⟶ assocLeft M L.t₀₁₂ L.t₀₂₄)
    (b₁ : assocRight M L.t₂₃₄ L.t₀₂₄ ⟶ assocLeft M L.t₀₂₃ L.t₀₃₄) :
    Moves.posValue h S L.t₀₁₂ L.t₁₂₃ L.t₂₃₄ L.t₀₁₃ L.t₀₂₃ L.t₁₂₄ L.t₁₃₄ L.t₀₁₄ L.t₀₂₄ L.t₀₃₄
        a₄ a₂ a₀ b₃ b₁ =
      withSign (agreesWithOrder_simplex true)
        ((L.state h).tenJ h S (orientation 4) (simplex true)) a₀ b₁ a₂ b₃ a₄ :=
  (symbol_true h S (orientation 4) (L.state h) (agreesWithOrder_simplex true) a₀ b₁ a₂ b₃ a₄).symm

/-- **The value of a negative 4-simplex at simple labels is an official symbol**: that of the state
with these labels. -/
theorem negValue_agreement (a₁ : assocLeft M L.t₀₂₃ L.t₀₃₄ ⟶ assocRight M L.t₂₃₄ L.t₀₂₄)
    (a₃ : assocLeft M L.t₀₁₂ L.t₀₂₄ ⟶ assocRight M L.t₁₂₄ L.t₀₁₄)
    (b₀ : assocRight M L.t₂₃₄ L.t₁₂₄ ⟶ assocLeft M L.t₁₂₃ L.t₁₃₄)
    (b₂ : assocRight M L.t₁₃₄ L.t₀₁₄ ⟶ assocLeft M L.t₀₁₃ L.t₀₃₄)
    (b₄ : assocRight M L.t₁₂₃ L.t₀₁₃ ⟶ assocLeft M L.t₀₁₂ L.t₀₂₃) :
    Moves.negValue h S L.t₀₁₂ L.t₁₂₃ L.t₂₃₄ L.t₀₁₃ L.t₀₂₃ L.t₁₂₄ L.t₁₃₄ L.t₀₁₄ L.t₀₂₄ L.t₀₃₄
        a₁ a₃ b₀ b₂ b₄ =
      withSign (agreesWithOrder_simplex false)
        ((L.state h).tenJ h S (orientation 4) (simplex false)) b₀ a₁ b₂ a₃ b₄ :=
  (symbol_false h S (orientation 4) (L.state h) (agreesWithOrder_simplex false) b₀ a₁ b₂ a₃ b₄).symm

/-- The labels of a state on a 4-simplex from a finite palette. -/
def Labels.ofPalette {ω : Locality.Palette M} (Q : Locality.PentLabel ω) : Labels M where
  t₀₁₂ := Q.t₀₁₂.1
  t₀₁₃ := Q.t₀₁₃.1
  t₀₁₄ := Q.t₀₁₄.1
  t₀₂₃ := Q.t₀₂₃.1
  t₀₂₄ := Q.t₀₂₄.1
  t₀₃₄ := Q.t₀₃₄.1
  t₁₂₃ := Q.t₁₂₃.1
  t₁₂₄ := Q.t₁₂₄.1
  t₁₃₄ := Q.t₁₃₄.1
  t₂₃₄ := Q.t₂₃₄.1
  isSimple := by
    have key {A X Y : B} (f : ω.hom A X Y) := ω.mem_obj_of_mem_hom f.2
    exact ⟨ω.isSimple_of_mem (key Q.t₀₁₂).1, ω.isSimple_of_mem (key Q.t₀₁₂).2.2,
      ω.isSimple_of_mem (key Q.t₀₁₃).2.2, ω.isSimple_of_mem (key Q.t₀₁₄).2.2,
      ω.isSimple_of_mem (key Q.t₀₁₂).2.1, ω.isSimple_of_mem (key Q.t₀₁₃).2.1,
      ω.isSimple_of_mem (key Q.t₀₁₄).2.1, ω.isSimple_of_mem (key Q.t₀₂₃).2.1,
      ω.isSimple_of_mem (key Q.t₀₂₄).2.1, ω.isSimple_of_mem (key Q.t₀₃₄).2.1⟩
  simple := ⟨ω.simple_of_mem Q.t₀₁₂.2, ω.simple_of_mem Q.t₀₁₃.2, ω.simple_of_mem Q.t₀₁₄.2,
    ω.simple_of_mem Q.t₀₂₃.2, ω.simple_of_mem Q.t₀₂₄.2, ω.simple_of_mem Q.t₀₃₄.2,
    ω.simple_of_mem Q.t₁₂₃.2, ω.simple_of_mem Q.t₁₂₄.2, ω.simple_of_mem Q.t₁₃₄.2,
    ω.simple_of_mem Q.t₂₃₄.2⟩

variable {ω : Locality.Palette M} (Q : Locality.PentLabel ω)

/-- **The symbol of a state from a palette at given vectors is the official one**, for a positive
4-simplex. -/
theorem symbolAt_true_agreement
    (x : Fin 5 → ∀ τ : Locality.TetLabel ω, τ.left ⟶ τ.right)
    (y : Fin 5 → ∀ τ : Locality.TetLabel ω, τ.right ⟶ τ.left) :
    Locality.symbolAt h S true Q x y =
      withSign (agreesWithOrder_simplex true)
        (((Labels.ofPalette Q).state h).tenJ h S (orientation 4) (simplex true))
        (x 0 Q.face₀) (y 1 Q.face₁) (x 2 Q.face₂) (y 3 Q.face₃) (x 4 Q.face₄) :=
  posValue_agreement h S (Labels.ofPalette Q) _ _ _ _ _

/-- **The symbol of a state from a palette at given vectors is the official one**, for a negative
4-simplex. -/
theorem symbolAt_false_agreement
    (x : Fin 5 → ∀ τ : Locality.TetLabel ω, τ.left ⟶ τ.right)
    (y : Fin 5 → ∀ τ : Locality.TetLabel ω, τ.right ⟶ τ.left) :
    Locality.symbolAt h S false Q x y =
      withSign (agreesWithOrder_simplex false)
        (((Labels.ofPalette Q).state h).tenJ h S (orientation 4) (simplex false))
        (y 0 Q.face₀) (x 1 Q.face₁) (y 2 Q.face₂) (x 3 Q.face₃) (y 4 Q.face₄) :=
  negValue_agreement h S (Labels.ofPalette Q) _ _ _ _ _

variable (c₀ : Fin (Module.finrank k (Q.face₀.left ⟶ Q.face₀.right)))
  (c₁ : Fin (Module.finrank k (Q.face₁.left ⟶ Q.face₁.right)))
  (c₂ : Fin (Module.finrank k (Q.face₂.left ⟶ Q.face₂.right)))
  (c₃ : Fin (Module.finrank k (Q.face₃.left ⟶ Q.face₃.right)))
  (c₄ : Fin (Module.finrank k (Q.face₄.left ⟶ Q.face₄.right)))

/-- **The number of a state from a palette and of five basis vectors is the official symbol** of
these vectors and their duals, for a positive 4-simplex. -/
theorem pentValue_true_agreement :
    Locality.pentValue h S true Q c₀ c₁ c₂ c₃ c₄ =
      withSign (agreesWithOrder_simplex true)
        (((Labels.ofPalette Q).state h).tenJ h S (orientation 4) (simplex true))
        (Q.face₀.posBasis h c₀) (Q.face₁.dualFamily h S c₁) (Q.face₂.posBasis h c₂)
        (Q.face₃.dualFamily h S c₃) (Q.face₄.posBasis h c₄) :=
  posValue_agreement h S (Labels.ofPalette Q) _ _ _ _ _

/-- **The number of a state from a palette and of five basis vectors is the official symbol** of
these vectors and their duals, for a negative 4-simplex. -/
theorem pentValue_false_agreement :
    Locality.pentValue h S false Q c₀ c₁ c₂ c₃ c₄ =
      withSign (agreesWithOrder_simplex false)
        (((Labels.ofPalette Q).state h).tenJ h S (orientation 4) (simplex false))
        (Q.face₀.dualFamily h S c₀) (Q.face₁.posBasis h c₁) (Q.face₂.dualFamily h S c₂)
        (Q.face₃.posBasis h c₃) (Q.face₄.dualFamily h S c₄) :=
  negValue_agreement h S (Labels.ofPalette Q) _ _ _ _ _

end Symbol

end Published3.Links.LabelledSimplex
