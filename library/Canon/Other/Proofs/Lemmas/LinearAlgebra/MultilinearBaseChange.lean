import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.RingTheory.IsTensorProduct

/-!
# Multilinear maps and base change

A multilinear map on modules over `R` extends in exactly one way to their base changes along an
`R`-algebra `K`, and a property of families that is linear in every slot holds everywhere as soon
as it holds for families with entries in spanning sets.

## Main results

* `Canon.exists_multilinearMap_baseChange`
* `Canon.multilinearMap_ext_baseChange`
* `Canon.pi_span_induction`
-/

noncomputable section

open Function

namespace Canon

universe u v w

variable {R : Type u} [CommRing R] {K : Type v} [CommRing K] [Algebra R K] {P : Type w}
  [AddCommGroup P] [Module R P] [Module K P] [IsScalarTower R K P]

omit [Module R P] [IsScalarTower R K P] in
/-- Multilinear maps on base changes that agree on the images are equal. -/
theorem multilinearMap_ext_baseChange : ∀ {m : ℕ} {M N : Fin m → Type w}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (N i)] [∀ i, Module K (N i)] [∀ i, IsScalarTower R K (N i)]
    {ι : ∀ i, M i →ₗ[R] N i}, (∀ i, IsBaseChange K (ι i)) →
    ∀ {F G : MultilinearMap K N P},
      (∀ x : ∀ i, M i, F (fun i => ι i (x i)) = G fun i => ι i (x i)) → F = G
  | 0, M, N, _, _, _, _, _, _, ι, _, F, G, h => MultilinearMap.ext fun x => by
    rw [Subsingleton.elim x fun i => ι i ((fun i => i.elim0 : ∀ i, M i) i)]
    exact h _
  | m + 1, M, N, _, _, _, _, _, _, ι, hι, F, G, h => by
    rw [← F.uncurry_curryLeft, ← G.uncurry_curryLeft]
    congr 1
    refine (hι 0).algHom_ext _ _ fun a => ?_
    refine multilinearMap_ext_baseChange (fun i => hι i.succ) fun x => ?_
    simp only [MultilinearMap.curryLeft_apply]
    convert h (Fin.cons a x) using 2 <;> funext i <;> cases i using Fin.cases <;> simp

/-- A multilinear map extends to base changes. -/
theorem exists_multilinearMap_baseChange : ∀ {m : ℕ} {M N : Fin m → Type w}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (N i)] [∀ i, Module K (N i)] [∀ i, IsScalarTower R K (N i)]
    {ι : ∀ i, M i →ₗ[R] N i}, (∀ i, IsBaseChange K (ι i)) → ∀ f : MultilinearMap R M P,
    ∃ F : MultilinearMap K N P, ∀ x, F (fun i => ι i (x i)) = f x
  | 0, M, N, _, _, _, _, _, _, ι, _, f =>
    ⟨MultilinearMap.constOfIsEmpty K N (f isEmptyElim),
      fun x => congrArg f (Subsingleton.elim _ x)⟩
  | m + 1, M, N, _, _, _, _, _, _, ι, hι, f => by
    choose F hF using fun a =>
      exists_multilinearMap_baseChange (fun i : Fin m => hι i.succ) (f.curryLeft a)
    let g : M 0 →ₗ[R] MultilinearMap K (fun i : Fin m => N i.succ) P :=
      { toFun := F
        map_add' := fun a b => multilinearMap_ext_baseChange (fun i => hι i.succ) fun x => by
          simp only [add_apply, hF, map_add]
        map_smul' := fun c a => multilinearMap_ext_baseChange (K := K) (fun i => hι i.succ)
          fun x => by simp only [smul_apply, hF, map_smul, RingHom.id_apply] }
    have : IsScalarTower R K (MultilinearMap K (fun i : Fin m => N i.succ) P) :=
      ⟨fun r c G => MultilinearMap.ext fun x => smul_assoc r c (G x)⟩
    refine ⟨((hι 0).lift g).uncurryLeft, fun x => ?_⟩
    rw [LinearMap.uncurryLeft_apply, (hι 0).lift_eq g (x 0)]
    show F (x 0) (fun i => ι i.succ (x i.succ)) = _
    rw [hF, MultilinearMap.curryLeft_apply]
    exact congrArg f (Fin.cons_self_tail x)

/-- A property of families that is kept by zero, sums and multiples in each slot holds for every
family, if it holds for all families with entries in spanning sets. -/
theorem pi_span_induction {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Semiring K]
    {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module K (N i)] {s : ∀ i, Set (N i)}
    (hs : ∀ i, Submodule.span K (s i) = ⊤) {P : (∀ i, N i) → Prop}
    (mem : ∀ x, (∀ i, x i ∈ s i) → P x) (zero : ∀ x i, P (update x i 0))
    (add : ∀ x i u v, P (update x i u) → P (update x i v) → P (update x i (u + v)))
    (smul : ∀ x i (c : K) u, P (update x i u) → P (update x i (c • u))) (x : ∀ i, N i) : P x := by
  suffices h : ∀ S : Finset ι, ∀ x, (∀ i ∉ S, x i ∈ s i) → P x from
    h Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi
  intro S
  induction S using Finset.induction with
  | empty => exact fun x hx => mem x fun i => hx i (Finset.notMem_empty i)
  | @insert j S hj ih =>
    intro x hx
    rw [← update_eq_self j x]
    refine Submodule.span_induction (p := fun u _ => P (update x j u)) (fun u hu => ?_) (zero x j)
      (fun u v _ _ => add x j u v) (fun c u _ => smul x j c u)
      (show x j ∈ Submodule.span K (s j) from hs j ▸ Submodule.mem_top)
    refine ih _ fun i hi => ?_
    rcases eq_or_ne i j with rfl | h
    · rwa [update_self]
    · rw [update_of_ne h]
      exact hx i (fun h' => (Finset.mem_insert.1 h').elim h hi)

end Canon

end
