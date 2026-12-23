/-
Cones over a diagram in an ∞-category as arrows of the ∞-category of diagrams.
-/
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.Limits.LimitHomotopyCategory
import Canon.Lemmas.Quasicategory.CartesianSquare

/-!
# Cones are arrows from a constant diagram

The legs of a cone over `p : K ⟶ X` are a diagram of edges of `X` indexed by `K`, a map
`Δ¹ ⊗ K ⟶ X`.  Such a map is also an arrow of the ∞-category `Fun(K, X)` of diagrams, and the cones
with apex `x` are the arrows of `Fun(K, X)` from the constant diagram at `x` to `p`.

## Main definitions and results

* `SSet.legsArrow`: the arrow of `Fun(K, X)` that a diagram of edges is.
* `SSet.existsUnique_coneApex_legsArrow_iff`: cones are arrows from a constant diagram.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite InfinityCat

noncomputable section

namespace SSet

variable {K X : SSet.{u}}

/-- The arrow of `Fun(K, X)` that the diagram `a` of edges of `X` is. -/
def legsArrow (a : ((ihom K).obj (sHom Δ[1] X)) _⦋0⦌) : ((ihom K).obj X) _⦋1⦌ :=
  yonedaEquiv (curry (lift (snd K Δ[1]) (fst K Δ[1]) ≫ legsMap a))

/-- An end of an arrow of `Fun(K, X)` is the diagram `q` exactly when the map `K ⊗ Δ¹ ⟶ X` is `q` at
this end. -/
theorem δ_yonedaEquiv_curry_eq_iff {i j : Fin 2} (hij : i ≠ j) (h : K ⊗ Δ[1] ⟶ X) (q : K ⟶ X) :
    ((ihom K).obj X).δ i (yonedaEquiv (curry h)) = diagramVertex q ↔
      lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm j)) ≫ h = q := by
  rw [δ_yonedaEquiv_curry, diagramVertex, yonedaEquiv.injective.eq_iff,
    (curry_injective (A := K)).eq_iff, whiskerLeft_δ_eq_fst_ι i j hij, Category.assoc]
  refine ⟨fun e => ?_, fun e => congrArg (fst K Δ[0] ≫ ·) e⟩
  have := congrArg (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ ·) e
  simpa using this

/-- **Cones are arrows from a constant diagram**: a vertex `x` and an arrow `e` of `Fun(K, X)` are
the apex and the legs of exactly one cone over `p` when `e` runs from the constant diagram at `x` to
`p`, and of none otherwise. -/
theorem existsUnique_coneApex_legsArrow_iff {p : K ⟶ X} (x : X _⦋0⦌) (e : ((ihom K).obj X) _⦋1⦌) :
    (∃! c : (coneSpace p) _⦋0⦌, coneApex c = x ∧ legsArrow (coneLegs c) = e) ↔
      ((ihom K).obj X).δ 1 e = diagramVertex (const x) ∧
        ((ihom K).obj X).δ 0 e = diagramVertex p := by
  obtain ⟨f, rfl⟩ := yonedaEquiv.surjective e
  obtain ⟨h, rfl⟩ : ∃ h, curry h = f := ⟨uncurry f, curry_uncurry f⟩
  have hc (c : (coneSpace p) _⦋0⦌) :
      legsArrow (coneLegs c) = yonedaEquiv (curry h) ↔ coneCylinder c = h := by
    rw [legsArrow, ← coneCylinder_eq_legsMap, yonedaEquiv.injective.eq_iff]
    exact ⟨fun e => curry_injective e, fun e => congrArg curry e⟩
  simp only [hc]
  rw [δ_yonedaEquiv_curry_eq_iff (j := 0) (by decide),
    δ_yonedaEquiv_curry_eq_iff (j := 1) (by decide)]
  constructor
  · rintro ⟨c, ⟨rfl, rfl⟩, -⟩
    exact ⟨ι₀_coneCylinder c, ι₁_coneCylinder c⟩
  · rintro ⟨h₀, h₁⟩
    obtain ⟨c, rfl, rfl⟩ := exists_coneCylinder_eq h x h₀ h₁
    exact ⟨c, ⟨rfl, rfl⟩, fun c' hc' => coneCylinder_injective hc'.2 hc'.1⟩

end SSet

end
