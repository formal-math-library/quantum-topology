import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic

/-!
# Splittings presented by words of twists

An open set of a three-manifold with a collar of its frontier is one side of a splitting. A word
of twists presents it, relative to a lower and an upper system of curves on the surface, when the
collar carries the image of the lower system under the word to curves bounding discs in the side
and the upper system to curves bounding discs outside it.

## Main definitions

* `IsSideCollar C U`: `C` is a collar of the frontier of `U`, negative times inside;
* `BoundsSmoothDiscIn U S`: `S` is the rim of a smooth embedded disc with its inside in `U`;
* `BoundDisjointDiscsIn U S`: rims of pairwise disjoint discs with their insides in `U`;
* `PresentsSplitting o x y w oX U`: the word `w` presents the side `U`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X]

section Collar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- An embedded product of the surface with the line whose level zero is the frontier of the open
set, which contains exactly the negative levels. -/
structure IsSideCollar (C : F × ℝ → X) (U : Set X) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C
  injective : Injective C
  mem_iff : ∀ p t, C (p, t) ∈ U ↔ t < 0
  isOpen : IsOpen U
  frontier_eq : frontier U = C '' (univ ×ˢ {0})

end Collar

/-- The set is the rim of a smooth disc, embedded up to the rim, with its inside in `U`. -/
def BoundsSmoothDiscIn (U S : Set X) : Prop :=
  ∃ d : ℂ → X, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d ∧
    (∀ z, ‖z‖ ≤ 1 → Injective (differential 𝓘(ℝ, ℂ) (𝓡 3) d z)) ∧
    InjOn d (Metric.closedBall 0 1) ∧
    d '' Metric.sphere 0 1 = S ∧ d '' Metric.ball 0 1 ⊆ U

/-- The sets are rims of discs with their insides in `U` lying in pairwise disjoint sets: of
pairwise disjoint closed discs. -/
def BoundDisjointDiscsIn {n : ℕ} (U : Set X) (S : Fin n → Set X) : Prop :=
  ∃ W : Fin n → Set X, (Pairwise fun i j => Disjoint (W i) (W j)) ∧
    ∀ i, S i ⊆ W i ∧ BoundsSmoothDiscIn (U ∩ W i) (S i)

omit [IsManifold (𝓡 3) ∞ X] in
/-- Each of the sets is the rim of a disc. -/
theorem BoundDisjointDiscsIn.boundsDiscIn {n : ℕ} {U : Set X} {S : Fin n → Set X}
    (h : BoundDisjointDiscsIn U S) (i : Fin n) : BoundsSmoothDiscIn U (S i) := by
  obtain ⟨W, -, hW⟩ := h
  obtain ⟨d, hd, himm, hinj, hrim, hin⟩ := (hW i).2
  exact ⟨d, hd, himm, hinj, hrim, hin.trans inter_subset_left⟩

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {n : ℕ}

/-- An orientation-preserving collar of the frontier of `U` carries the images of the curves `x`
under the word to rims of disjoint discs in `U`, and the curves `y` to rims of disjoint discs
outside it. -/
def PresentsSplitting (o : ManifoldOrientation (𝓡 2) F)
    (x y : Fin n → SimpleClosedCurve (𝓡 2) F) (w : List (SignedBand F))
    (oX : ManifoldOrientation (𝓡 3) X) (U : Set X) : Prop :=
  ∃ C : F × ℝ → X, IsSideCollar C U ∧
    IsOrientationPreserving (o.prod ManifoldOrientation.real) oX C ∧
    BoundDisjointDiscsIn U
      (fun i => (fun p => C (p, 0)) '' (TwistWord.toDiffeomorph w '' (x i).range)) ∧
    BoundDisjointDiscsIn (closure U)ᶜ fun i => (fun p => C (p, 0)) '' (y i).range

end Canon
