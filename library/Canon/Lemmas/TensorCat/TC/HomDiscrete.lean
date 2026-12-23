/-
The spaces of arrows between equivalent objects.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.ToComponents
import Canon.TensorCat.TC.Presentation

/-!
# The spaces of arrows between equivalent objects

* `TensorCat.LabelComparison.exists_span_homSpace`: the arrows between two objects of an
  `(∞, n + 1)`-category and those between equivalent objects are weakly equivalent.
* `TensorCat.LabelComparison.isHomotopyDiscrete_homSpace`: such spaces of arrows are homotopy
  discrete together.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace TensorCat.LabelComparison

/-- In an `(∞, n + 1)`-category the arrows between two objects and the arrows between equivalent
objects are joined by a span of levelwise weak equivalences. -/
theorem exists_span_homSpace {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsCompleteNFoldSegal X) {x x' y y' : X.Obj} (hx : IsEquivalentObj X x x')
    (hy : IsEquivalentObj X y y') :
    ∃ (H : NUpleSimplicialSpace.{u} n) (φ : H ⟶ X.homSpace x y) (ψ : H ⟶ X.homSpace x' y'),
      (∀ K, SSet.KanComplex (H.obj K)) ∧ (∀ K, IsWeakEquivalence (φ.app K)) ∧
        ∀ K, IsWeakEquivalence (ψ.app K) := by
  let B : NUpleSimplicialSpace.{u} (n + 1) := X ⋙ ihom Δ[1]
  let ev (i : Fin 2) : B ⟶ X :=
    { app M := pathSpace.ev (X.obj M) i
      naturality _ _ φ := pathSpace.map_ev (X.map φ) i }
  have kX M : SSet.KanComplex (X.obj M) := hX.2.1 M.unop
  have kB M : SSet.KanComplex (B.obj M) :=
    have := kX M
    kanComplex_pathSpace _
  have path {a b : X.Obj} (hab : IsEquivalentObj X a b) :
      ∃ γ : B.Obj, objMap (ev 0) γ = a ∧ objMap (ev 1) γ = b := by
    have := kX (op (zeroIndex (n + 1)))
    obtain ⟨c, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge a b).2
      (nonempty_edge_of_π₀_mk_eq _
        ((FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal hX a
          b).1 hab))
    exact ⟨SSet.yonedaEquiv c, (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _)),
      (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _))⟩
  obtain ⟨γ, g₀, g₁⟩ := path hx
  obtain ⟨δ, d₀, d₁⟩ := path hy
  exact ⟨B.homSpace γ δ, homSpaceMapOfEq (ev 0) g₀ d₀, homSpaceMapOfEq (ev 1) g₁ d₁,
    kanComplex_homSpace_obj kB γ δ,
    isWeakEquivalence_homSpaceMapOfEq_app (ev 0) g₀ d₀ kB kX fun _ ↦
      isWeakEquivalence_pathSpace_ev _ 0,
    isWeakEquivalence_homSpaceMapOfEq_app (ev 1) g₁ d₁ kB kX fun _ ↦
      isWeakEquivalence_pathSpace_ev _ 1⟩

/-- In a complete Segal space the space of arrows between two objects is homotopy discrete when
that between two equivalent objects is. -/
theorem isHomotopyDiscrete_homSpace {V : NUpleSimplicialSpace.{u} 1}
    (hV : IsCompleteNFoldSegal V) {x x' y y' : V.Obj} (hx : IsEquivalentObj V x x')
    (hy : IsEquivalentObj V y y') (h : IsHomotopyDiscrete (V.homSpace x y).core) :
    IsHomotopyDiscrete (V.homSpace x' y').core := by
  obtain ⟨H, φ, ψ, -, hφ, hψ⟩ := exists_span_homSpace hV hx hy
  exact (isWeakEquivalence_toComponents_iff_exists _).1
    ((isWeakEquivalence_toComponents_iff_of_isWeakEquivalence (hψ (op (zeroIndex 0)))).1
      ((isWeakEquivalence_toComponents_iff_of_isWeakEquivalence (hφ _)).2
        ((isWeakEquivalence_toComponents_iff_exists _).2 h)))

end TensorCat.LabelComparison
