/-
Relative cohomology classes of a disjoint union of arbitrarily many spaces.
-/
import Canon.AlgebraicTopology.RelativeSum
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.RelativeCohomology.Basic
import Mathlib.Topology.Constructions

/-!
# Relative classes of a disjoint union

A singular simplex of a disjoint union lies in exactly one of the summands.  So a cochain of the
disjoint union is a family of cochains of the summands, and a relative class whose restrictions
to all the summands are zero is zero.

* `AlgebraicTopology.exists_toSSet_map_sigmaMk_eq`: simplices of a disjoint union.
* `AlgebraicTopology.relativeCohomology.eq_zero_of_forall_map_sigmaMk_eq_zero`.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {ι : Type u} {Y : ι → Type u} [∀ a, TopologicalSpace (Y a)]

/-- A singular simplex of a disjoint union comes from the summand of any of its points. -/
theorem exists_toSSet_map_sigmaMk_eq {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of (Σ a, Y a))) _⦋n⦌) :
    ∃ (a : ι) (τ : (TopCat.toSSet.obj (TopCat.of (Y a))) _⦋n⦌),
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.sigmaMk a : C(Y a, Σ b, Y b)))).app
        (op ⦋n⦌) τ = σ := by
  obtain ⟨s⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  exact ⟨(SingularSimplex.toMap σ s).1, exists_toSSet_map_eq_of_mem_range _
    Topology.IsEmbedding.sigmaMk ⟨isClosed_range_sigmaMk, isOpen_range_sigmaMk⟩ σ
    ⟨s, (SingularSimplex.toMap σ s).2, rfl⟩⟩

variable {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- There is a cochain of a disjoint union with any given restrictions to the summands. -/
theorem exists_forall_singularCochainMap_sigmaMk_eq {n : ℕ}
    (f : ∀ a, singularCochain (Y a) A n) :
    ∃ η : singularCochain (Σ a, Y a) A n,
      ∀ a, singularCochainMap R A n (ContinuousMap.sigmaMk a) η = f a := by
  choose a τ hτ using exists_toSSet_map_sigmaMk_eq (Y := Y) (n := n)
  refine ⟨fun σ => f (a σ) (τ σ), fun b => funext fun ρ => ?_⟩
  rw [singularCochainMap_apply]
  set σ := (TopCat.toSSet.map (TopCat.ofHom
    (ContinuousMap.sigmaMk b : C(Y b, Σ c, Y c)))).app (op ⦋n⦌) ρ with hσ
  obtain ⟨s⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  have h := congrArg (fun x => SingularSimplex.toMap x s) (hτ σ)
  have h' : (⟨a σ, SingularSimplex.toMap (τ σ) s⟩ : Σ c, Y c) =
      ⟨b, SingularSimplex.toMap ρ s⟩ := h
  have key : ∀ (c : ι) (t : (TopCat.toSSet.obj (TopCat.of (Y c))) _⦋n⦌), c = b →
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.sigmaMk c : C(Y c, Σ d, Y d)))).app
        (op ⦋n⦌) t = σ → f c t = f b ρ := by
    rintro c t rfl ht
    rw [toSSet_map_injective _ sigma_mk_injective n ht]
  exact key _ _ (congrArg Sigma.fst h') (hτ σ)

/-- A cochain of a disjoint union is determined by its restrictions to the summands. -/
theorem singularCochain_ext_sigmaMk {n : ℕ} {φ ψ : singularCochain (Σ a, Y a) A n}
    (h : ∀ a, singularCochainMap R A n (ContinuousMap.sigmaMk a) φ =
      singularCochainMap R A n (ContinuousMap.sigmaMk a) ψ) : φ = ψ := by
  funext σ
  obtain ⟨a, τ, rfl⟩ := exists_toSSet_map_sigmaMk_eq σ
  exact congrFun (h a) τ

/-- **Classes of a disjoint union.**  A relative class of a disjoint union whose restrictions to
all the summands are zero is zero. -/
theorem relativeCohomology.eq_zero_of_forall_map_sigmaMk_eq_zero {n : ℕ} {T : Set (Σ a, Y a)}
    {c : relativeCohomology R (Σ a, Y a) A T n}
    (h : ∀ a, relativeCohomology.map R A n (ContinuousMap.sigmaMk a)
      (Set.mapsTo_preimage (Sigma.mk a) T) c = 0) : c = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  replace h := fun a => (relativeCohomology.mk_eq_zero_iff _).1 (h a)
  rw [relativeCohomology.mk_eq_zero_iff]
  cases n with
  | zero =>
    rw [mem_relativeCoboundaries_zero_iff]
    refine singularCochain_ext_sigmaMk (R := R) fun a => ?_
    rw [map_zero]
    exact mem_relativeCoboundaries_zero_iff.1 (h a)
  | succ m =>
    choose η hη hηφ using fun a => mem_relativeCoboundaries_succ_iff.1 (h a)
    obtain ⟨χ, hχ⟩ := exists_forall_singularCochainMap_sigmaMk_eq (R := R) η
    refine mem_relativeCoboundaries_succ_iff.2
      ⟨χ, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_,
        singularCochain_ext_sigmaMk (R := R) fun a => ?_⟩
    · obtain ⟨a, τ, rfl⟩ := exists_toSSet_map_sigmaMk_eq σ
      have h1 := congrFun (hχ a) τ
      rw [singularCochainMap_apply] at h1
      rw [h1]
      exact mem_relativeCochains_iff_forall.1 (hη a) τ fun s => hσ s
    · rw [singularCochainMap_singularCoboundary, hχ, hηφ]
      rfl

end AlgebraicTopology
