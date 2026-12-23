/-
Classes on products are sums of cross products.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.PairClass
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Even
import Canon.Lemmas.StableMappingClass.Recon.Kunneth.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Exports

/-!
# Spanning by cross products

Where the cohomology of the factors is finite dimensional in each degree, every class of a
product of finitely many spaces is a combination of cross products of homogeneous classes.

## Main results

* `mem_span_pairClass`: the classes of a product of two spaces.
* `mem_span_piClass`: those of a product of finitely many.
* `exists_sign_prod_eq`: a product of homogeneous classes in another order.
-/

open DirectSum AlgebraicTopology StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- **Cross products of homogeneous classes span the classes of a product of two spaces.** -/
theorem mem_span_pairClass {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∀ k, FiniteDimensional ℂ (singularCohomologyB ℂ X ℂ k))
    (x : ComplexCohomology (X × Y)) :
    x ∈ Submodule.span ℂ {z : ComplexCohomology (X × Y) |
      ∃ a b p q, IsPureDegree p a ∧ IsPureDegree q b ∧ pairClass a b = z} := by
  obtain ⟨s, hs⟩ := exists_sum_degreePart x
  rw [hs]
  refine Submodule.sum_mem _ fun k _ => ?_
  obtain ⟨c, hc⟩ := isPureDegree_degreePart k x
  have := fun p : Fin (k + 1) => hX p
  obtain ⟨y, hy⟩ := exists_coordinates
    (fun p : Fin (k + 1) => Module.finBasis ℂ (singularCohomologyB ℂ X ℂ p)) c
  rw [hc, hy]
  exact Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun i _ =>
    Submodule.subset_span ⟨_, _, _, _, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl⟩

/-- The cross product of classes on the factors, in their order. -/
def piClass {N : ℕ} {X : Fin N → Type 1} [∀ i, TopologicalSpace (X i)]
    (a : ∀ i, ComplexCohomology (X i)) : ComplexCohomology (∀ i, X i) :=
  (List.ofFn fun i => ComplexCohomology.pullback
    ⟨fun x : ∀ i, X i => x i, continuous_apply i⟩ (a i)).prod

/-- **Cross products of homogeneous classes span the classes of a finite product.** -/
theorem mem_span_piClass {N : ℕ} {X : Fin N → Type 1} [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i k, FiniteDimensional ℂ (singularCohomologyB ℂ (X i) ℂ k))
    (x : ComplexCohomology (∀ i, X i)) :
    x ∈ Submodule.span ℂ {z : ComplexCohomology (∀ i, X i) |
      ∃ a : ∀ i, ComplexCohomology (X i), (∀ i, ∃ k, IsPureDegree k (a i)) ∧
        piClass a = z} := by
  induction N with
  | zero =>
    rw [eq_valueAt_smul_one (fun i => Fin.elim0 i) x]
    refine Submodule.smul_mem _ _
      (Submodule.subset_span ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩)
    rw [piClass, List.ofFn_zero, List.prod_nil]
  | succ N ih =>
    let e : C((∀ i, X i), X 0 × ∀ i : Fin N, X i.succ) :=
      ⟨fun x => (x 0, fun i => x i.succ), by fun_prop⟩
    let e' : C(X 0 × (∀ i : Fin N, X i.succ), ∀ i, X i) :=
      ⟨fun p => Fin.cons p.1 p.2, continuous_pi fun i => by
        induction i using Fin.cases with
        | zero => simpa using continuous_fst
        | succ i =>
          simp only [Fin.cons_succ]
          exact (continuous_apply i).comp continuous_snd⟩
    have hx : x = ComplexCohomology.pullback e (ComplexCohomology.pullback e' x) := by
      rw [singularCohomologyRingMap_map]
      have h : e'.comp e = ContinuousMap.id (∀ i, X i) :=
        ContinuousMap.ext fun x => Fin.cons_self_tail x
      rw [h, singularCohomologyRingMap_id]
      rfl
    rw [hx]
    generalize ComplexCohomology.pullback e' x = y
    induction mem_span_pairClass (hX 0) y using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, b, p, q, ha, -, rfl⟩ := hz
      induction ih (X := fun i : Fin N => X i.succ) (fun i => hX i.succ) b
        using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨c, hc, rfl⟩ := hz
        refine Submodule.subset_span ⟨Fin.cons a c, fun i => ?_, ?_⟩
        · induction i using Fin.cases with
          | zero => exact ⟨p, by simpa using ha⟩
          | succ i => simpa using hc i
        · rw [piClass, List.ofFn_succ, List.prod_cons, pairClass, map_mul,
            singularCohomologyRingMap_map, singularCohomologyRingMap_map, piClass,
            map_list_prod, List.map_ofFn]
          refine congrArg₂ (· * ·) ?_ (congrArg List.prod (congrArg List.ofFn (funext fun i => ?_)))
          · simp only [Fin.cons_zero]
            rfl
          · simp only [Fin.cons_succ, Function.comp_apply, singularCohomologyRingMap_map]
            rfl
      | zero => simp [pairClass]
      | add z w _ _ hz hw =>
        rw [pairClass_add_right, map_add]
        exact Submodule.add_mem _ hz hw
      | smul t z _ hz =>
        rw [pairClass_smul_right, map_smul]
        exact Submodule.smul_mem _ t hz
    | zero => simp
    | add z w _ _ hz hw =>
      rw [map_add]
      exact Submodule.add_mem _ hz hw
    | smul t z _ hz =>
      rw [map_smul]
      exact Submodule.smul_mem _ t hz

/-- Homogeneous classes commute up to the sign of their degrees. -/
theorem mul_comm_of_isPureDegree {X : Type 1} [TopologicalSpace X] {p q : ℕ}
    {x y : ComplexCohomology X} (hx : IsPureDegree p x)
    (hy : IsPureDegree q y) : x * y = (-1 : ℂ) ^ (p * q) • (y * x) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [of_mul_of_comm, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- **A product of homogeneous classes in another order is a multiple of the product.** -/
theorem exists_sign_prod_eq {X : Type 1} [TopologicalSpace X] {l l' : List (ComplexCohomology X)}
    (h : l.Perm l') (hl : ∀ a ∈ l, ∃ k, IsPureDegree k a) :
    ∃ ε : ℂ, l.prod = ε • l'.prod := by
  induction h with
  | nil => exact ⟨1, (one_smul _ _).symm⟩
  | cons x _ ih =>
    obtain ⟨ε, hε⟩ := ih fun a ha => hl a (List.mem_cons_of_mem x ha)
    exact ⟨ε, by rw [List.prod_cons, List.prod_cons, hε, mul_smul_comm]⟩
  | swap x y l =>
    obtain ⟨p, hp⟩ := hl y List.mem_cons_self
    obtain ⟨q, hq⟩ := hl x (List.mem_cons_of_mem y List.mem_cons_self)
    exact ⟨(-1 : ℂ) ^ (p * q), by
      simp only [List.prod_cons, ← mul_assoc, mul_comm_of_isPureDegree hp hq, smul_mul_assoc]⟩
  | trans h₁ _ ih₁ ih₂ =>
    obtain ⟨ε, hε⟩ := ih₁ hl
    obtain ⟨ε', hε'⟩ := ih₂ fun a ha => hl a (h₁.mem_iff.2 ha)
    exact ⟨ε * ε', by rw [hε, hε', smul_smul]⟩

end StableMappingClass.Recon
