import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.Data.Fintype.Basic

/-!
# Discrete diagrams over Segal's category from commutative monoids

A commutative monoid `M` and a functor `S` give the diagram whose value at `(⟨m⟩, k)` is the
discrete space of `m`-tuples of functions `S k → M`, finite pointed maps acting by summing over
fibres.
-/

open CategoryTheory Limits Simplicial Opposite

namespace Canon

variable {n : ℕ}

/-- Summation over the fibres of a map of finite pointed sets. -/
def fibreSum {M : Type*} [AddCommMonoid M] {m m' : SegalGamma} (f : m ⟶ m') (g : Fin m.card → M)
    (j : Fin m'.card) : M :=
  ∑ i, if f.toFun i = some j then g i else 0

theorem fibreSum_id {M : Type*} [AddCommMonoid M] {m : SegalGamma} (g : Fin m.card → M) :
    fibreSum (𝟙 m) g = g := by
  funext j
  change (∑ i, if some i = some j then g i else 0) = g j
  simp

theorem fibreSum_comp {M : Type*} [AddCommMonoid M] {m m' m'' : SegalGamma} (f : m ⟶ m')
    (h : m' ⟶ m'') (g : Fin m.card → M) : fibreSum (f ≫ h) g = fibreSum h (fibreSum f g) := by
  funext k
  change (∑ i, if (f.toFun i).bind h.toFun = some k then g i else 0) =
    ∑ j, if h.toFun j = some k then (∑ i, if f.toFun i = some j then g i else 0) else 0
  have : ∀ j, (if h.toFun j = some k then (∑ i, if f.toFun i = some j then g i else 0) else 0) =
      ∑ i, if h.toFun j = some k then (if f.toFun i = some j then g i else 0) else 0 := fun j ↦ by
    split <;> simp
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hi : f.toFun i with
  | none => simp
  | some j => rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]; simp

/-- The discrete diagram over Segal's category of tuples of functions into a commutative
monoid. -/
def monoidGammaSpace (M : Type) [AddCommMonoid M] (S : MultiSimplex n ⥤ Type) : GammaSpace n where
  obj p := discreteSSet (Fin p.1.card → S.obj p.2.unop → M)
  map {p q} φ := (Functor.const SimplexCategoryᵒᵖ).map
    (↾fun g j x ↦ fibreSum φ.1 (fun i ↦ g i (S.map φ.2.unop x)) j)
  map_id p := by
    refine Eq.trans ?_ ((Functor.const SimplexCategoryᵒᵖ).map_id _)
    congr 1
    ext g j x
    simp [fibreSum_id]
  map_comp {p q r} φ ψ := by
    refine Eq.trans ?_ ((Functor.const SimplexCategoryᵒᵖ).map_comp _ _)
    congr 1
    ext g j x
    simp [fibreSum_comp]

/-- Tuples of functions into `M`, with multi-indices acting by precomposition. -/
def tupleFunctions (M : Type) (m : ℕ) (S : MultiSimplex n ⥤ Type) :
    (MultiSimplex n)ᵒᵖ ⥤ Type where
  obj k := Fin m → S.obj k.unop → M
  map φ := ↾fun g j x ↦ g j (S.map φ.unop x)
  map_id k := by ext g j x; simp
  map_comp φ ψ := by ext g j x; simp

theorem level_monoidGammaSpace (M : Type) [AddCommMonoid M] (S : MultiSimplex n ⥤ Type) (m : ℕ) :
    (monoidGammaSpace M S).level m = discreteMultiSpace (tupleFunctions M m S) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun k k' φ ↦ by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine congrArg (Functor.const SimplexCategoryᵒᵖ).map ?_
    ext g j x
    exact congrFun (fibreSum_id (m := SegalGamma.mk m) fun i ↦ g i (S.map φ.unop x)) j

/-- The vertices of a one-dimensional multi-index. -/
def multiVertices : MultiSimplex 1 ⥤ Type where
  obj k := Fin ((k 0).len + 1)
  map φ := ↾(φ 0).toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The constant functor on a one-element set. -/
abbrev onePoint (n : ℕ) : MultiSimplex n ⥤ Type := (Functor.const (MultiSimplex n)).obj PUnit

/-- The vertices in the second of two directions. -/
abbrev secondVertices : MultiSimplex 2 ⥤ Type :=
  Functor.pi' (fun _ : Fin 1 ↦ Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 1) ⋙ multiVertices

/-- In the diagram of a monoid the maps to the powers of level `⟨1⟩` are weak equivalences. -/
theorem isWeakEquivalence_monoidGammaSpace (M : Type) [AddCommMonoid M]
    (S : MultiSimplex n ⥤ Type) (m : ℕ) (k : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m ↦
      ((monoidGammaSpace M S).levelMap (SegalGamma.proj m β)).app k) := by
  refine isWeakEquivalence_piLift _ ?_
  have e : ∀ (g : Fin m → S.obj k.unop → M) (β : Fin m) (x : S.obj k.unop),
      fibreSum (SegalGamma.proj m β) (fun i ↦ g i x) (0 : Fin 1) = g β x := by
    intro g β x
    refine (Finset.sum_eq_single β (fun i _ hi ↦ ?_) (by simp)).trans ?_
    · simp [SegalGamma.proj, hi]
    · simp [SegalGamma.proj]
  have key : ∀ (g : Fin m → S.obj k.unop → M) (β : Fin m),
      ((((monoidGammaSpace M S).levelMap (SegalGamma.proj m β)).app k).app (op ⦋0⦌) g :
        Fin 1 → S.obj k.unop → M) = fun _ ↦ g β := by
    intro g β
    funext (j : Fin 1) x
    rw [Subsingleton.elim j 0]
    refine Eq.trans ?_ (e g β x)
    change fibreSum (SegalGamma.proj m β)
      (fun i ↦ g i (S.map (𝟙 k : k ⟶ k).unop x)) (0 : Fin 1) = _
    simp only [unop_id, CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun g g' h ↦ funext fun β ↦ ?_,
    fun y ↦ ⟨fun β ↦ (show Fin 1 → S.obj k.unop → M from y β) 0, funext fun β ↦ ?_⟩⟩
  · exact congrFun (((key g β).symm.trans (congrFun h β)).trans (key g' β)) (0 : Fin 1)
  · exact (key _ β).trans (funext fun (j : Fin 1) ↦
      congrArg (show Fin 1 → S.obj k.unop → M from y β) (Subsingleton.elim 0 j))

end Canon
