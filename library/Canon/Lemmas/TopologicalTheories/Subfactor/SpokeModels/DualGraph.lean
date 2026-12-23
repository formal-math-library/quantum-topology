import Canon.Lemmas.TopologicalTheories.Subfactor.InducedTable
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.PrincipalGraph

/-!
# The dual principal graph of a near group

Inducing the even bimodules of a near group to bimodules over `M` and `N` gives a simple one for
each element of the group, and the one induced from `X` less that of zero is one more. A graph
whose paths of length two between the vertices of one class are their numbers of maps after
tensoring with `M`, and which these determine, is the dual principal graph.

## Main definitions

* `FarTopology.Subfactor.groupInduced`: the combinations that give the induced simples.

## Main statements

* `FarTopology.Subfactor.IsGroupObjects.isDualPrincipalGraph`
-/

open CategoryTheory MonoidalCategory Limits Module Subfactor

universe u

namespace FarTopology.Subfactor

variable {ι : Type} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]

/-- The induced simples as combinations of the induced bimodules. -/
def groupInduced : ι ⊕ Unit → ι ⊕ ι → ℤ :=
  splitCombination (Sum.elim Sum.inl fun _ => Sum.inr 0) (.inr ()) (.inl 0)

variable (ι) in
/-- The three sums that make `groupInduced` orthonormal and closed with the paths of length two
`Q`; they are decidable. -/
structure InducedSums (Q : ι ⊕ Unit → ι ⊕ Unit → ℕ) : Prop where
  /-- Orthonormality. -/
  orth : ∀ i j, ∑ a, ∑ a', groupInduced i a * groupInduced j a' *
    (leftTable (ι := ι) a a' : ℤ) = if i = j then 1 else 0
  /-- The paths of length two. -/
  gram : ∀ i j, ∑ a, ∑ a', groupInduced i a * groupInduced j a' *
    ((∑ c, rightTable (ι := ι) a c * leftTable c a' : ℕ) : ℤ) = (Q i j : ℤ)
  /-- Closedness. -/
  closed : ∀ i, ∑ a, ∑ a', groupInduced i a * groupInduced i a' *
    ((∑ c, rightTable (ι := ι) a c * ∑ c', rightTable a' c' * leftTable c' c : ℕ) : ℤ) =
      ((∑ j, Q i j ^ 2 : ℕ) : ℤ)

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {κ : Type*} [Fintype κ] (b bs : κ → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  {K' : ObjectProperty (BimodCatB ℂ ↥N)} {T : ι ⊕ ι → BimodCatB ℂ ↥N}

include hEN hEl hEr hb hbs

/-- **The dual principal graph of a near group.** A graph with the paths of length two of the
combinations between the vertices of the class `ev`, numbered by the group and one more, and
determined by them, is the dual principal graph. -/
theorem IsGroupObjects.isDualPrincipalGraph
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hTT : TensorPowerSucc.IsSchurSemisimple N ⊤ ⊤)
    (hZ : ∀ z : M, (∀ x, x * z = z * x) → ∃ c : ℂ, z = c • 1)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsGroupObjects K' (inclusionBimodule N) T)
    {V : Type*} [Fintype V] (Γ : PointedGraph V) (ev : V → Prop) (v : ι ⊕ Unit ≃ {w // ev w})
    (hsums : InducedSums ι fun i j => ∑ x, Γ.adj (v i).1 x * Γ.adj (v j).1 x)
    (hbip : ∀ w w', Γ.adj w w' ≠ 0 → (ev w ↔ ¬ ev w'))
    (hrigid : ∀ (m : ℕ) (e : Fin m → {w // ev w} → ℕ), (∀ j, ∃ w, e j w ≠ 0) →
      (∀ w w', ∑ j, e j w * e j w' = ∑ x, Γ.adj w x * Γ.adj w' x) →
      ∃ σ : Fin m ≃ {w // ¬ ev w}, ∀ j w, e j w = Γ.adj (σ j) w)
    (hkey : ∀ w, ¬ ev w → (∀ x : {w // ev w}, x ≠ v (.inl 0) → Γ.adj w x = 0) → w = Γ.base) :
    IsDualPrincipalGraph N Γ :=
  isDualPrincipalGraph_of_induced_table hEN hEl hEr b bs hb hbs hTN hTT hZ hK'
    (hT.isEvenBimodule hK') hT.orth hT.right hT.left (Sum.elim Sum.inl fun _ => Sum.inr 0)
    (.inr ()) (.inl 0) (by simp [leftTable]) (by simp [leftTable]) Γ ev v (.inl 0) Sum.inl_ne_inr
    hT.unit hsums.orth hsums.gram hsums.closed hbip hrigid
    fun w hw h => ⟨Equiv.refl _, (hkey w hw h).symm, fun _ _ => rfl⟩

end FarTopology.Subfactor
