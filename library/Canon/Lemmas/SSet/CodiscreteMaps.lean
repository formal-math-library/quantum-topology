import Canon.Lemmas.AlgebraicTopology.CodiscreteSSet
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-! # Maps into a codiscrete simplicial set

Maps into the codiscrete simplicial set `SSet.codisc T` are labellings of vertices: they extend
along monomorphisms, so `codisc T` is a Kan complex for `T` nonempty, and any two of them are
homotopic. A map from `codisc T` to a constant simplicial set takes one value. A homotopy can be
composed with a map. -/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial TypeCat Opposite

namespace SSet

namespace codisc

/-- The map into `codisc T` given by a labelling `g` of the vertices: a `k`-simplex goes to the
tuple of the labels of its vertices. -/
def ofVertices (A : SSet.{u}) {T : Type u} (g : A _⦋0⦌ → T) : A ⟶ codisc T where
  app k := ↾fun a j => g (A.map (SimplexCategory.const ⦋0⦌ k.unop j).op a)
  naturality k k' θ := by
    ext a
    funext j
    exact congrArg g
      (Functor.map_comp_apply A θ (SimplexCategory.const ⦋0⦌ k'.unop j).op a).symm

/-- On vertices, `ofVertices A g` is the labelling `g`. -/
theorem ofVertices_app_zero (A : SSet.{u}) {T : Type u} (g : A _⦋0⦌ → T) (a : A _⦋0⦌) :
    (ofVertices A g).app _ a 0 = g a := by
  change g (A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a) = g a
  rw [SimplexCategory.const_eq_id, op_id]
  simp

/-- Maps into `codisc T` agree as soon as they agree on vertices. -/
theorem hom_ext {A : SSet.{u}} {T : Type u} {f f' : A ⟶ codisc T}
    (h : ∀ a : A _⦋0⦌, f.app _ a 0 = f'.app _ a 0) : f = f' := by
  ext k a
  funext j
  have e : ∀ F : A ⟶ codisc T, F.app k a j =
      F.app _ (A.map (SimplexCategory.const ⦋0⦌ k.unop j).op a) 0 := fun F =>
    (congrFun (ConcreteCategory.congr_hom (F.naturality
      (SimplexCategory.const ⦋0⦌ k.unop j).op) a) 0).symm
  exact (e f).trans ((h _).trans (e f').symm)

/-- The extension of `g : A ⟶ codisc T` along `i : A ⟶ B`: a vertex of `B` in the image of `i`
keeps its label, the others get an arbitrary one. -/
noncomputable def extend {A B : SSet.{u}} {T : Type u} [Nonempty T] (i : A ⟶ B)
    (g : A ⟶ codisc T) : B ⟶ codisc T :=
  ofVertices B fun b => @dite _ (∃ a, i.app _ a = b) (Classical.propDecidable _)
    (fun h => g.app _ h.choose 0) (fun _ => Classical.arbitrary T)

/-- Along a map that is injective on vertices, `extend` extends. -/
theorem comp_extend {A B : SSet.{u}} {T : Type u} [Nonempty T] (i : A ⟶ B)
    (hi : Function.Injective (i.app (op ⦋0⦌))) (g : A ⟶ codisc T) : i ≫ extend i g = g := by
  refine hom_ext fun a => ?_
  change (extend i g).app _ (i.app _ a) 0 = _
  rw [extend, ofVertices_app_zero]
  have h : ∃ a', i.app _ a' = i.app _ a := ⟨a, rfl⟩
  rw [dif_pos h, hi h.choose_spec]

open HomotopicalAlgebra modelCategoryQuillen in
/-- `codisc T` is a Kan complex for `T` nonempty: a horn has the vertices it has, and the filler
labels the vertices of the simplex. -/
theorem kanComplex (T : Type u) [Nonempty T] : KanComplex (codisc T) := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ ↦ ?_⟩
  exact ⟨⟨{ l := extend Λ[n + 1, i].ι t
            fac_left := comp_extend _ (fun _ _ h => Subtype.ext h) t
            fac_right := by subsingleton }⟩⟩

/-- Any two maps into `codisc T` are homotopic: the homotopy labels a vertex `(x, 0)` by the
label of `x` under `a`, and `(x, 1)` by its label under `b`. -/
noncomputable def homotopy {X : SSet.{u}} {T : Type u} (a b : X ⟶ codisc T) :
    RelativeMorphism.Homotopy (RelativeMorphism.botEquiv.symm a)
      (RelativeMorphism.botEquiv.symm b) where
  h := ofVertices (X ⊗ Δ[1]) fun p =>
    if stdSimplex.obj₀Equiv p.2 = 0 then a.app _ p.1 0 else b.app _ p.1 0
  h₀ := hom_ext fun x => by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ofVertices_app_zero]
    change (if stdSimplex.obj₀Equiv (stdSimplex.obj₀Equiv.symm 0) = 0 then a.app _ x 0
      else b.app _ x 0) = a.app _ x 0
    rw [Equiv.apply_symm_apply, if_pos rfl]
  h₁ := hom_ext fun x => by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ofVertices_app_zero]
    change (if stdSimplex.obj₀Equiv (stdSimplex.obj₀Equiv.symm 1) = 0 then a.app _ x 0
      else b.app _ x 0) = b.app _ x 0
    rw [Equiv.apply_symm_apply, if_neg (by decide)]
  rel := by
    ext k p
    exact absurd p.1.2 (by simp)

/-- The vertex `t` of `codisc T`, as a map out of the point. -/
noncomputable def pt {T : Type u} (t : T) : 𝟙_ SSet.{u} ⟶ codisc T := ofVertices _ fun _ => t

/-- A map from `codisc T` to a constant simplicial set takes one value on vertices: the vertices
`a` and `b` are the ends of the edge `(a, b)`. -/
theorem to_const_app_eq {T S : Type u}
    (h : codisc T ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) (a b : T) :
    h.app (op ⦋0⦌) (fun _ => a) = h.app (op ⦋0⦌) (fun _ => b) := by
  let e : (codisc T) _⦋1⦌ := ![a, b]
  have h0 := ConcreteCategory.congr_hom (h.naturality (SimplexCategory.δ (1 : Fin 2)).op) e
  have h1 := ConcreteCategory.congr_hom (h.naturality (SimplexCategory.δ (0 : Fin 2)).op) e
  have ha : (codisc T).map (SimplexCategory.δ (1 : Fin 2)).op e = fun _ => a := by
    funext j; fin_cases j; rfl
  have hb : (codisc T).map (SimplexCategory.δ (0 : Fin 2)).op e = fun _ => b := by
    funext j; fin_cases j; rfl
  exact (congrArg (fun x => h.app (op ⦋0⦌) x) ha.symm).trans
    (h0.trans (h1.symm.trans (congrArg (fun x => h.app (op ⦋0⦌) x) hb)))

end codisc

/-- A homotopy `a ≃ b` composed with `g` is a homotopy `a ≫ g ≃ b ≫ g`. -/
noncomputable def homotopyComp {X Y Z : SSet.{u}} {a b : X ⟶ Y} (H : SSet.Homotopy a b)
    (g : Y ⟶ Z) :
    RelativeMorphism.Homotopy (RelativeMorphism.botEquiv.symm (a ≫ g))
      (RelativeMorphism.botEquiv.symm (b ≫ g)) :=
  RelativeMorphism.Homotopy.postcomp H (RelativeMorphism.botEquiv.symm g) (Subsingleton.elim _ _)

end SSet
