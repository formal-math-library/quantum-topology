/-
The highest class of the signed complex of a pair of families of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Maps
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.GradedTops
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopTransfer

/-!
# Integral top generators

Let the torsion generators of two families of circles lie in one `Spin^c` structure.  With signs,
the discs that avoid the basepoint make them a complex of free abelian groups, with a degree that is
unique up to a constant.  A chain is a hat top when its class generates the classes of its degree
freely and no degree above has a class that is not zero.  It is unique up to its sign and a
boundary.

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule.IsHatTop σ m P θ`: the chain `θ` is a hat top.
* `RefinedNotions.SignedNaturality.SignRule.HasHatTop σ m i j P`: there is one.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.IsHatTop.exists_unit`: uniqueness.
-/

open Set Function HeegaardFloer FloerAnalysis Finsupp
open FurtherProofs.FloerNaturality

noncomputable section

namespace RefinedNotions.SignedNaturality.SignRule

variable {N : ℕ} {D : MultiDiagram N}

section Top

variable (σ : SignRule D.Surface D.d) (m : Fin D.k)

/-- The chain `θ` of torsion generators represents a *hat top* for the path `P`: the generators are
in one `Spin^c` structure, and the class of `θ` generates those of its degree, the highest one with
classes, freely. -/
structure IsHatTop {i j : Fin N} (P : D.PathOn) (θ : torsionGenerators D m i j →₀ ℤ) : Prop where
  /-- The torsion generators are in one structure. -/
  hasOneTorsionClass : HasOneTorsionClass D m i j
  /-- The highest class for a lift of the relative degree. -/
  exists_isGradedTop : ∃ (M : D.Generator i j → ℤ) (e : ℤ),
    IsTorsionDegree (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) M ∧
      IsGradedTop (σ.differential m P (torsionGenerators D m i j)) (fun x => M x.1) e θ

/-- The families `i` and `j` have a hat top for the path `P`. -/
def HasHatTop (i j : Fin N) (P : D.PathOn) : Prop :=
  ∃ θ : torsionGenerators D m i j →₀ ℤ, σ.IsHatTop m P θ

end Top

variable {σ : SignRule D.Surface D.d} {m : Fin D.k} {i j : Fin N} {P : D.PathOn}

/-- A hat top is a cycle. -/
theorem IsHatTop.map_eq_zero {θ : torsionGenerators D m i j →₀ ℤ} (h : σ.IsHatTop m P θ) :
    σ.differential m P (torsionGenerators D m i j) θ = 0 :=
  have ⟨_, _, _, ht⟩ := h.exists_isGradedTop
  ht.isFreeTop.map_eq_zero

/-- **Hat tops are unique** up to their signs and boundaries. -/
theorem IsHatTop.exists_unit {θ θ' : torsionGenerators D m i j →₀ ℤ} (h : σ.IsHatTop m P θ)
    (h' : σ.IsHatTop m P θ') :
    ∃ u : ℤˣ, θ - u • θ' ∈ LinearMap.range (σ.differential m P (torsionGenerators D m i j)) := by
  obtain ⟨hspin, M, e, hM, ht⟩ := h
  obtain ⟨-, M', e', hM', ht'⟩ := h'
  refine ht.exists_unit ht' fun x y => ?_
  obtain ⟨φ, μ, n, hμ, hn⟩ := hspin x.1 y.1 x.2 y.2
  exact (hM' x.1 y.1 x.2 y.2 φ μ n hμ hn).trans (hM x.1 y.1 x.2 y.2 φ μ n hμ hn).symm

/-- A hat top times a sign. -/
theorem IsHatTop.units_smul {θ : torsionGenerators D m i j →₀ ℤ} (h : σ.IsHatTop m P θ) (u : ℤˣ) :
    σ.IsHatTop m P (u • θ) :=
  ⟨h.1, h.2.imp fun _ => Exists.imp fun _ h' => ⟨h'.1, h'.2.units_smul u⟩⟩

variable {M : D.Generator i j → ℤ}

/-- Discs that count lower the degree by one. -/
theorem sub_eq_one_of_discs_ne_zero
    (hM : IsTorsionDegree (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) M)
    {x y : D.Generator i j} (hx : x ∈ torsionGenerators D m i j)
    (hy : y ∈ torsionGenerators D m i j) (h : σ.discs m P x y ≠ 0) : M x - M y = 1 := by
  by_contra hne
  refine h (finsum_eq_zero_of_forall_eq_zero fun t => ?_)
  exact (hne (hM x y hx hy t.1.1.1 1 0 t.1.1.2 t.2)).elim

/-- **The differential** lowers the degree by one. -/
theorem shiftsDegree_differential
    (hM : IsTorsionDegree (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) M) (hij : i ≠ j) :
    ShiftsDegree (fun x : torsionGenerators D m i j => M x.1) (fun x => M x.1) (-1)
      (σ.differential m P (torsionGenerators D m i j)) := fun x => by
  have := (D.pair i j hij).finite_generator
  refine (mem_supported' _ _).2 fun y hy => ?_
  by_contra hne
  rw [differential, matrixMap_single_apply, one_mul] at hne
  have := sub_eq_one_of_discs_ne_zero hM x.2 y.2 hne
  exact hy (by show M y.1 = M x.1 + -1; omega)

end RefinedNotions.SignedNaturality.SignRule
