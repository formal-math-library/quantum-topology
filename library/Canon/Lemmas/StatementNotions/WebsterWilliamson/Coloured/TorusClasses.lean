import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.SymmetricClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.FreeModule

/-!
# The `ℓ`-adic cohomology of the classifying stacks of tori

A web without vertices in which all strands have the colour one has a torus as its group and a point
as its space. So its `ℓ`-adic cohomology consists of the polynomials in the Chern classes of the
strands in even degrees, and vanishes in odd degrees.

## Main definitions

* `WebsterWilliamson.QuotientStack.ChernClasses.unitClass`: the units of the cohomology in even
  degrees.

## Main results

* `WebsterWilliamson.Web.isFrame_coordinate`: the classifying stack of a torus.
* `WebsterWilliamson.QuotientStack.ChernClasses.subsingleton_flagTheory`: the odd degrees.
-/

open CategoryTheory Abelian MvPolynomial StatementNotions.EtaleCohomology
open scoped DirectSum

noncomputable section

universe w

namespace WebsterWilliamson

namespace Web

variable {N : ℕ} (W : Web N) [IsEmpty W.Vertex] (k : Type) [CommRing k]

/-- The quotient stack of a web without vertices in which all strands have the colour one is the
classifying stack of a torus. -/
theorem isFrame_coordinate :
    QuotientStack.IsFrame (k := k) W.isFlag_fromFlags.coordinate ∅ where
  bijective A _ _ := by
    have h (u : Fin N → Aˣ) (p) : blockSubgroup.entry A p (fun _ ↦ id)
        (blockSubgroup.diagonal id u) = u p :=
      Units.ext (Matrix.diagonal_apply_eq _ _)
    refine ⟨fun g g' hg ↦ (W.flags.group A).injective (funext fun x ↦ ?_), fun t ↦ ?_⟩
    · obtain ⟨u, hu⟩ := blockSubgroup.bijective_diagonal.2 (W.flags.group A g x)
      obtain ⟨u', hu'⟩ := blockSubgroup.bijective_diagonal.2 (W.flags.group A g' x)
      rw [← hu, ← hu']
      refine congrArg _ (funext fun p ↦ ?_)
      rw [← h u, ← h u', hu, hu']
      exact congrFun hg (x, p)
    · exact ⟨(W.flags.group A).symm fun x ↦ blockSubgroup.diagonal id fun p ↦ t (x, p),
        funext fun s ↦ h _ _⟩
  exists_smul_eq_iff x y := ⟨1, fun g ↦ ⟨fun _ ↦ by simp, fun _ ↦
    (W.flags.points _).injective (funext fun a ↦ isEmptyElim (α := W.Vertex) a)⟩⟩

/-- The point of the space of a web without vertices. -/
def flagsPoint : (W.flags.stack k).Points k :=
  (W.flags.points k).symm fun a ↦ isEmptyElim (α := W.Vertex) a

end Web

namespace QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

variable (F ℓ) in
/-- The unit of the cohomology. -/
def unitPiece (S : QuotientStack k) (b : ℤ) : Piece F ℓ S b 0 0 :=
  Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (unitSection ℓ S F (b + (0 : ℕ)))

theorem pullPiece_unitPiece {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) (b : ℤ) :
    pullPiece F ℓ hφ b 0 0 (unitPiece F ℓ T b) = unitPiece F ℓ S b :=
  extMap_mk₀ ℤ_[ℓ] _ rfl

namespace ChernClasses

variable [IsAlgClosed F] (c : ChernClasses.{w} k F ℓ)

theorem exists_evenEquiv (S : QuotientStack k) (b : ℤ) : ∃ (G : GysinTheory.{w} k ℤ_[ℓ])
    (e : ∀ n, G.Even S b n ≃ₗ[ℤ_[ℓ]] Piece F ℓ S b 0 n),
    (∀ χ n y, e (n + 1) (G.evenMul χ n y) = c.mulPiece χ n (e n y)) ∧
    e 0 (G.evenUnit S b) = unitPiece F ℓ S b := by
  obtain ⟨G, e, -, he, -, hu⟩ := c.exists_gysinTheory
  have he' (χ : Character S) {b b'} (h : b + 1 = b') {a a'} (ha : a + 2 = a') (x : G.E S b a) :
      e S b' a' (ha ▸ G.mul χ h a x) = (e S b a x).comp (c.chern χ h) ha := by
    subst ha
    exact he χ h x
  exact ⟨G, fun n ↦ e S (b + n) (2 * n + 0), fun χ n y ↦ he' χ _ (by ring) y, hu S _⟩

/-- The cohomology of the classifying stack of a torus is free over the polynomials in the Chern
classes of the coordinates, and the unit is a basis. -/
theorem bijective_apply {S : QuotientStack k} {κ : Type} [Finite κ] {χ : κ → Character S}
    (h : IsFrame χ ∅) (x₀ : S.Points k) {b : ℤ}
    {φ : MvPolynomial κ ℤ_[ℓ] →ₐ[ℤ_[ℓ]] Module.End ℤ_[ℓ] (⨁ n, Piece F ℓ S b 0 n)}
    (hφ : ∀ s, φ (X s) = c.mulSum (χ s)) : Function.Bijective fun p ↦
      φ p (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b 0) 0 (unitPiece F ℓ S b)) := by
  obtain ⟨G, e, he, hu⟩ := c.exists_evenEquiv S b
  rw [← hu]
  refine G.bijective_apply h x₀ e (m := fun s ↦ c.mulPiece (χ s)) (fun s ↦ he _) fun s n y ↦ ?_
  rw [hφ, c.mulSum_lof]

variable (b : ℤ)

/-- The units generate the cohomology of the classifying stacks of tori. -/
def unitClass : (c.flagTheory b (Nat.zero_le 1)).UnitClass where
  one S := DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b 0) 0 (unitPiece F ℓ S b)
  pull_one hφ := (pullSum_lof F ℓ hφ 0 _).trans (congrArg _ (pullPiece_unitPiece hφ b))
  bijective_eval W _ _ := c.bijective_apply (W.isFrame_coordinate k) (W.flagsPoint k)
    ((c.flagTheory b (Nat.zero_le 1)).eval_X W.isFlag_fromFlags.coordinate)

/-- The cohomology of the classifying stacks of tori vanishes in odd degrees. -/
theorem subsingleton_flagTheory {N : ℕ} (W : Web N) [IsEmpty W.Vertex] [Finite W.Edge] :
    Subsingleton ((c.flagTheory b le_rfl).H (W.flags.stack k)) := by
  have := Fintype.ofFinite W.Edge
  refine subsingleton_of_forall_eq 0 fun x : ⨁ n, Piece F ℓ (W.flags.stack k) b 1 n ↦
    DFinsupp.ext fun n ↦ c.eq_zero_of_odd (W.isFrame_coordinate k) (W.flagsPoint k) (x n)

end ChernClasses

end QuotientStack

end WebsterWilliamson
