/-
Inclusions of simplicial sets without relative homology.
-/
import Canon.Lemmas.SingularHomology.ExcisiveCouple
import Canon.Lemmas.SingularHomology.MayerVietoris

/-!
# Inclusions without relative homology

Let `A` be a subcomplex of a simplicial set `S` with the same vertices.  If every integral chain of
`S` with boundary in `A` is homologous to a chain of `A` relative to `A`, then the inclusion is a
homotopy equivalence of chains with all coefficients, as integral chains are free.

## Main results

* `SingularHomology.quasiIso_chainComplexMap_of_relative`: for a monomorphism of simplicial sets.
-/

open CategoryTheory Limits Opposite

universe w v u

noncomputable section

namespace SingularHomology

variable {S : SSet.{w}} (A : S.Subcomplex)

open Classical in
/-- For each simplex outside `A` a chain that joins it, relative to the chains of its boundary, to a
chain of `A`. -/
def relativeFill : ∀ n, (S.obj (op (.mk n)) →₀ ℤ) →ₗ[ℤ] (S.obj (op (.mk (n + 1))) →₀ ℤ)
  | 0 => 0
  | n + 1 => Finsupp.linearCombination ℤ fun x =>
      if h : x ∉ A.obj (op (.mk (n + 1))) ∧ ∃ c, Finsupp.single x 1 -
        relativeFill n (intBoundary S n (.single x 1)) - intBoundary S (n + 1) c ∈
          Finsupp.supported ℤ ℤ (A.obj (op (.mk (n + 1)))) then h.2.choose else 0

open Simplicial

variable {A}

theorem relativeFill_single_eq_zero {n : ℕ} {x : S _⦋n⦌} (hx : x ∈ A.obj (op ⦋n⦌)) :
    relativeFill A n (.single x 1) = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [relativeFill, Finsupp.linearCombination_single, hx]

/-- The faces of the simplices of `A` lie in `A`. -/
theorem relativeFill_intBoundary_eq_zero {n : ℕ} {x : S _⦋n + 1⦌} (hx : x ∈ A.obj (op ⦋n + 1⦌)) :
    relativeFill A n (intBoundary S n (.single x 1)) = 0 := by
  rw [intBoundary_single, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  exact smul_eq_zero_of_right _ (relativeFill_single_eq_zero (A.map (SimplexCategory.δ i).op hx))

/-- The defect of the fillings lies in `A`. -/
theorem intDefect_relativeFill_mem (h0 : ∀ x : S _⦋0⦌, x ∈ A.obj (op ⦋0⦌))
    (h : ∀ n (b : S _⦋n + 1⦌ →₀ ℤ), intBoundary S n b ∈ Finsupp.supported ℤ ℤ (A.obj (op ⦋n⦌)) →
      ∃ c, b - intBoundary S (n + 1) c ∈ Finsupp.supported ℤ ℤ (A.obj (op ⦋n + 1⦌)))
    (n : ℕ) (b : S _⦋n⦌ →₀ ℤ) :
    intDefect S (relativeFill A) n b ∈ Finsupp.supported ℤ ℤ (A.obj (op ⦋n⦌)) := by
  have hsup (n : ℕ) (hn : ∀ x : S _⦋n⦌, intDefect S (relativeFill A) n (.single x 1) ∈
      Finsupp.supported ℤ ℤ (A.obj (op ⦋n⦌))) (b : S _⦋n⦌ →₀ ℤ) :
      intDefect S (relativeFill A) n b ∈ Finsupp.supported ℤ ℤ (A.obj (op ⦋n⦌)) := by
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add c d hc hd => rw [map_add]; exact Submodule.add_mem _ hc hd
    | single x a =>
      rw [← Finsupp.smul_single_one, map_smul]
      exact Submodule.smul_mem _ _ (hn x)
  induction n with
  | zero => exact fun x _ => h0 x
  | succ n ih =>
    refine hsup _ (fun x => ?_) b
    have hb (c : S _⦋n + 1⦌ →₀ ℤ) : intBoundary S n (c - relativeFill A n (intBoundary S n c)) ∈
        Finsupp.supported ℤ ℤ (A.obj (op ⦋n⦌)) := by
      cases n with
      | zero => exact fun x _ => h0 x
      | succ n =>
        have := ih (intBoundary S (n + 1) c)
        rw [intDefect_succ, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, AlgebraicTopology.intBoundary_intBoundary, map_zero,
          sub_zero] at this
        rwa [map_sub]
    rw [intDefect_succ, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.id_apply]
    by_cases hx : x ∈ A.obj (op ⦋n + 1⦌)
    · rw [relativeFill_single_eq_zero hx, relativeFill_intBoundary_eq_zero hx, map_zero, sub_zero,
        sub_zero]
      exact Finsupp.single_mem_supported ℤ 1 hx
    · have hc := h n _ (hb (.single x 1))
      have hfill : relativeFill A (n + 1) (.single x 1) = hc.choose := by
        simp only [relativeFill, Finsupp.linearCombination_single, one_smul]
        exact dif_pos ⟨hx, hc⟩
      rw [hfill, sub_right_comm]
      exact hc.choose_spec

/-- **Inclusions without relative homology.**  A monomorphism of simplicial sets that is onto on
vertices and has no relative homology induces quasi-isomorphisms of chains with all coefficients. -/
theorem quasiIso_chainComplexMap_of_relative {T : SSet.{w}} (f : T ⟶ S) [Mono f]
    (h0 : Function.Surjective (f.app (op ⦋0⦌)))
    (h : ∀ n (b : S _⦋n + 1⦌ →₀ ℤ),
      intBoundary S n b ∈ Finsupp.supported ℤ ℤ (Set.range (f.app (op ⦋n⦌))) →
        ∃ c, b - intBoundary S (n + 1) c ∈
          Finsupp.supported ℤ ℤ (Set.range (f.app (op ⦋n + 1⦌))))
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [CategoryWithHomology C]
    (R : C) : QuasiIso (SSet.chainComplexMap f R) := by
  have h1 : QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.range f).ι R) :=
    (homotopyEquivOfIntOperator S (SSet.Subcomplex.range f) R (relativeFill _)
      (fun _ _ hx => relativeFill_single_eq_zero hx) fun n x _ hy =>
        intDefect_relativeFill_mem (A := SSet.Subcomplex.range f) h0 h n (.single x 1)
          hy).quasiIso_hom
  have h2 := ((SSet.chainComplexFunctor C).obj R).map_comp (SSet.Subcomplex.toRange f)
    (SSet.Subcomplex.range f).ι
  rw [SSet.Subcomplex.toRange_ι] at h2
  rw [SSet.chainComplexMap, h2]
  exact quasiIso_comp _ _

end SingularHomology

end
