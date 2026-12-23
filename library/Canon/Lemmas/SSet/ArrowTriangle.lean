/-
Edges of the simplicial set of arrows of a simplicial set that come from triangles.
-/
import Canon.Lemmas.SSet.ArrowVertex

/-!
# Edges of the simplicial set of arrows given by triangles

A triangle `τ` of a simplicial set `X`, with edges `α : 0 → 1`, `β : 1 → 2` and `0 → 2`, gives
an edge of `Fun(Δ¹, X)` from the arrow `α` to the arrow `0 → 2`: the square whose side of sources
is constant and whose side of targets is `β`.  It is the composite of `τ` with the map
`Δ¹ × Δ¹ ⟶ Δ²` that collapses one side of the square.

## Main definitions and results

* `SSet.ArrowVertex.squareToTriangle`: the map `Δ¹ × Δ¹ ⟶ Δ²`, with its four sides.
* `SSet.ArrowVertex.triangleEdge`: the edge of `Fun(Δ¹, X)` of a triangle, with its two ends
  (`δ_one_triangleEdge`, `δ_zero_triangleEdge`) and its two evaluations
  (`evalAt_zero_triangleEdge`, `evalAt_one_triangleEdge`).
* `SSet.ArrowVertex.mem_largestWith_zero_iff`, `SSet.ArrowVertex.mem_largestWith_zero_of_ends`:
  the simplices of the largest subcomplex whose vertices satisfy a condition.
* `SSet.ArrowVertex.pullbackSimplex`: the simplex of a pullback with given components.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

namespace ArrowVertex

/-- The values of the map from the square to the triangle on vertices: `(0, j) ↦ 0`,
`(1, 0) ↦ 1` and `(1, 1) ↦ 2`. -/
def squareToTriangleFun (i j : Fin 2) : Fin 3 := if i = 0 then 0 else if j = 0 then 1 else 2

/-- The map from the square to the triangle is monotone on vertices. -/
theorem squareToTriangleFun_mono {i i' j j' : Fin 2} (hi : i ≤ i') (hj : j ≤ j') :
    squareToTriangleFun i j ≤ squareToTriangleFun i' j' := by
  revert i i' j j'
  decide

/-- The map `Δ¹ × Δ¹ ⟶ Δ²` that collapses the square onto the triangle. -/
def squareToTriangle : Δ[1] ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) where
  app m := TypeCat.ofHom fun x => stdSimplex.objMk
    ⟨fun k => squareToTriangleFun (stdSimplex.asOrderHom ((fst Δ[1] Δ[1]).app m x) k)
        (stdSimplex.asOrderHom ((snd Δ[1] Δ[1]).app m x) k),
      fun _ _ h => squareToTriangleFun_mono
        ((stdSimplex.asOrderHom ((fst Δ[1] Δ[1]).app m x)).monotone h)
        ((stdSimplex.asOrderHom ((snd Δ[1] Δ[1]).app m x)).monotone h)⟩
  naturality _ _ _ := rfl

/-- The side `Δ¹ × {0}` of the square goes to the edge `0 → 1` of the triangle. -/
theorem lift_id_const_zero_squareToTriangle :
    lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ squareToTriangle.{u} =
      stdSimplex.δ 2 := by
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro k
  fin_cases k <;> rfl

/-- The side `Δ¹ × {1}` of the square goes to the edge `0 → 2` of the triangle. -/
theorem lift_id_const_one_squareToTriangle :
    lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ squareToTriangle.{u} =
      stdSimplex.δ 1 := by
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro k
  fin_cases k <;> rfl

/-- The side `{0} × Δ¹` of the square is collapsed to the vertex `0` of the triangle. -/
theorem lift_const_zero_id_squareToTriangle :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ squareToTriangle.{u} =
      const (stdSimplex.obj₀Equiv.symm 0) := by
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro k
  fin_cases k <;> rfl

/-- The side `{1} × Δ¹` of the square goes to the edge `1 → 2` of the triangle. -/
theorem lift_const_one_id_squareToTriangle :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ squareToTriangle.{u} =
      stdSimplex.δ 0 := by
  apply yonedaEquiv.injective
  apply stdSimplex.ext
  intro k
  fin_cases k <;> rfl

variable {X : SSet.{u}}

/-- The edge of `Fun(Δ¹, X)` given by a triangle `τ` of `X`: from the arrow `0 → 1` of `τ` to
its arrow `0 → 2`, constant on the sources and the edge `1 → 2` of `τ` on the targets. -/
def triangleEdge (τ : X _⦋2⦌) : ((ihom Δ[1]).obj X) _⦋1⦌ :=
  yonedaEquiv (curry (squareToTriangle ≫ yonedaEquiv.symm τ))

/-- Evaluating the arrows along an edge of `Fun(Δ¹, X)` that is given by a map `Δ¹ × Δ¹ ⟶ X`:
at the end `k` this is the restriction to `{k} × Δ¹`. -/
theorem yonedaEquiv_symm_evalAt_app_curry (g : Δ[1] ⊗ Δ[1] ⟶ X) (k : Δ[1] _⦋0⦌) :
    yonedaEquiv.symm ((evalAt X k).app _ (yonedaEquiv (curry g))) =
      lift (const k) (𝟙 Δ[1]) ≫ g := by
  rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, evalAt, ← Category.assoc, comp_lift,
    comp_const, Category.comp_id,
    show lift (const k) (curry g) = lift (const k) (𝟙 Δ[1]) ≫ (Δ[1] ◁ curry g) by
      simp only [lift_whiskerLeft, Category.id_comp],
    Category.assoc, ← uncurry_eq, uncurry_curry]

/-- The arrows along the edge of a triangle have the constant source `0`: evaluation at `0`
gives the degenerate edge at the vertex `0` of the triangle. -/
theorem evalAt_zero_triangleEdge (τ : X _⦋2⦌) :
    (evalAt X (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app _ (triangleEdge τ) =
      X.σ 0 (X.δ 1 (X.δ 2 τ)) := by
  apply yonedaEquiv.symm.injective
  have h : (stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ stdSimplex.δ 2 : Δ[1] ⟶ (Δ[2] : SSet.{u})) =
      const (stdSimplex.obj₀Equiv.symm 0) := by
    apply yonedaEquiv.injective
    apply stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  rw [triangleEdge, yonedaEquiv_symm_evalAt_app_curry, ← Category.assoc,
    lift_const_zero_id_squareToTriangle, ← stdSimplex.σ_comp_yonedaEquiv_symm,
    ← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm, ← h]
  simp only [Category.assoc]

/-- The targets of the arrows along the edge of a triangle run along its edge `1 → 2`. -/
theorem evalAt_one_triangleEdge (τ : X _⦋2⦌) :
    (evalAt X (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app _ (triangleEdge τ) = X.δ 0 τ := by
  apply yonedaEquiv.symm.injective
  rw [triangleEdge, yonedaEquiv_symm_evalAt_app_curry, ← Category.assoc,
    lift_const_one_id_squareToTriangle, stdSimplex.δ_comp_yonedaEquiv_symm]

/-- The vertex at the end `k` of an edge of `Fun(Δ¹, X)` that is given by a map
`Δ¹ × Δ¹ ⟶ X` is the arrow named by the restriction to `Δ¹ × {k}`. -/
theorem yonedaEquiv_symm_vertex_curry (g : Δ[1] ⊗ Δ[1] ⟶ X) (k : Δ[1] _⦋0⦌) :
    yonedaEquiv.symm k ≫ curry g =
      curry (fst Δ[1] Δ[0] ≫ lift (𝟙 Δ[1]) (const k) ≫ g) := by
  rw [← curry_natural_left]
  congr 1
  rw [← Category.assoc]
  congr 1
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
  · simp only [whiskerLeft_snd, Category.assoc, lift_snd, comp_const, SSet.yonedaEquiv_symm_zero]

/-- The edge of a triangle starts at the arrow `0 → 1` of the triangle. -/
theorem δ_one_triangleEdge (τ : X _⦋2⦌) :
    ((ihom Δ[1]).obj X).δ 1 (triangleEdge τ) = ofEdge (X.δ 2 τ) := by
  apply yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, triangleEdge, Equiv.symm_apply_apply,
    stdSimplex.δ_one_eq_const, ← SSet.yonedaEquiv_symm_zero, yonedaEquiv_symm_vertex_curry,
    ← Category.assoc (lift _ _), lift_id_const_zero_squareToTriangle,
    stdSimplex.δ_comp_yonedaEquiv_symm, ofEdge, Equiv.symm_apply_apply]

/-- The edge of a triangle ends at the arrow `0 → 2` of the triangle. -/
theorem δ_zero_triangleEdge (τ : X _⦋2⦌) :
    ((ihom Δ[1]).obj X).δ 0 (triangleEdge τ) = ofEdge (X.δ 1 τ) := by
  apply yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, triangleEdge, Equiv.symm_apply_apply,
    stdSimplex.δ_zero_eq_const, ← SSet.yonedaEquiv_symm_zero, yonedaEquiv_symm_vertex_curry,
    ← Category.assoc (lift _ _), lift_id_const_one_squareToTriangle,
    stdSimplex.δ_comp_yonedaEquiv_symm, ofEdge, Equiv.symm_apply_apply]

/-- A simplex lies in the largest subcomplex all of whose vertices satisfy `R` exactly when
all its vertices satisfy `R`. -/
theorem mem_largestWith_zero_iff {R : X _⦋0⦌ → Prop} {k : ℕ} {s : X _⦋k⦌} :
    s ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋k⦌) ↔ ∀ g : ⦋0⦌ ⟶ ⦋k⦌, R (X.map g.op s) := by
  let A : X.Subcomplex :=
    { obj := fun U => {t | ∀ g : ⦋0⦌ ⟶ U.unop, R (X.map g.op t)}
      map := fun {U V} f t ht g => by
        have := ht (g ≫ f.unop)
        rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this }
  constructor
  · intro h g
    have hs : X.map g.op s ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) :=
      (Subcomplex.largestWith X 0 R).map g.op h
    rw [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hs
    obtain ⟨_, ⟨B, hB, rfl⟩, hs⟩ := hs
    exact hB _ hs
  · intro h
    have hA : A ∈ Set.ofPred fun B : X.Subcomplex => ∀ t ∈ B.obj (op ⦋0⦌), R t := fun t ht => by
      simpa using ht (𝟙 _)
    exact (le_sSup hA : A ≤ Subcomplex.largestWith X 0 R) (op ⦋k⦌) h

/-- An edge lies in the largest subcomplex all of whose vertices satisfy `R` as soon as its two
ends satisfy `R`. -/
theorem mem_largestWith_zero_of_ends {R : X _⦋0⦌ → Prop} {s : X _⦋1⦌} (h₁ : R (X.δ 1 s))
    (h₀ : R (X.δ 0 s)) : s ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋1⦌) := by
  refine mem_largestWith_zero_iff.2 fun g => ?_
  have hy : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
  obtain h | h := hy (g.toOrderHom 0)
  · have hg : g = SimplexCategory.δ 1 := by
      ext j : 3
      fin_cases j
      exact h
    rw [hg]
    exact h₁
  · have hg : g = SimplexCategory.δ 0 := by
      ext j : 3
      fin_cases j
      exact h
    rw [hg]
    exact h₀

/-- The simplex of a pullback of simplicial sets with given components. -/
def pullbackSimplex {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {n : ℕ} (a : A _⦋n⦌) (b : B _⦋n⦌)
    (h : f.app _ a = g.app _ b) : (pullback f g) _⦋n⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b) (by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]))

/-- The first component of the simplex of a pullback with given components. -/
theorem fst_pullbackSimplex {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {n : ℕ} (a : A _⦋n⦌)
    (b : B _⦋n⦌) (h : f.app _ a = g.app _ b) :
    (pullback.fst f g).app _ (pullbackSimplex a b h) = a := by
  rw [pullbackSimplex, ← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- The second component of the simplex of a pullback with given components. -/
theorem snd_pullbackSimplex {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {n : ℕ} (a : A _⦋n⦌)
    (b : B _⦋n⦌) (h : f.app _ a = g.app _ b) :
    (pullback.snd f g).app _ (pullbackSimplex a b h) = b := by
  rw [pullbackSimplex, ← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

end ArrowVertex

end SSet
