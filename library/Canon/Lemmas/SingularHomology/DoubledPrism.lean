/-
Prisms on tuples with doubled vertices, and chain homotopies of singular chains.
-/
import Canon.Lemmas.SingularHomology.Subdivision

/-!
# Prisms through doubled simplices

On chains of tuples of `V ⊕ V` the two copies of a chain of tuples of `V` are homotopic, naturally
in `V`.  A homotopy of singular simplices is given by simplices of twice the dimension, one for
each simplex, that restrict to the simplex on the first half of their vertices and are compatible
with faces; it gives a chain homotopy.

## Main results

* `TupleComplex.bdry_double`: the homotopy between the two copies.
* `SingularSubdivision.sbdry_prismChain`: the chain homotopy of a family of doubled simplices.
-/

noncomputable section

open Finsupp

namespace TupleComplex

variable {V W : Type*}

/-- The homotopy from the first copy of a tuple to the second: the cone from its first entry in
the first copy over the difference of the copies less the homotopy of its boundary. -/
def double : ∀ k : ℕ, Chain V k →ₗ[ℤ] Chain (V ⊕ V) (k + 1)
  | 0 => 0
  | k + 1 => Finsupp.linearCombination ℤ fun v =>
      cone (Sum.inl (v 0)) (k + 1)
        (map Sum.inr (k + 1) (single v 1) - map Sum.inl (k + 1) (single v 1) -
          double k (bdry V k (single v 1)))

/-- The homotopy on a single tuple. -/
theorem double_single {k : ℕ} (v : Fin (k + 1) → V) :
    double (k + 1) (single v 1) = cone (Sum.inl (v 0)) (k + 1)
      (map Sum.inr (k + 1) (single v 1) - map Sum.inl (k + 1) (single v 1) -
        double k (bdry V k (single v 1))) := by
  simp [double, linearCombination_single]

/-- The homotopy formula. -/
theorem bdry_double (k : ℕ) (c : Chain V (k + 1)) :
    bdry (V ⊕ V) (k + 1) (double (k + 1) c) + double k (bdry V k c) =
      map Sum.inr (k + 1) c - map Sum.inl (k + 1) c := by
  suffices h : bdry (V ⊕ V) (k + 1) ∘ₗ double (k + 1) + double k ∘ₗ bdry V k =
      map Sum.inr (k + 1) - map Sum.inl (k + 1) by simpa using LinearMap.congr_fun h c
  clear c
  induction k with
  | zero =>
    refine hom_ext fun v => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, double_single,
      bdry_cone]
    have h0 : ∀ d : Chain V 0, (double 0 d : Chain (V ⊕ V) 1) = 0 := fun d => rfl
    simp only [h0, sub_zero, add_zero, map_sub, map_single]
    have he : ∀ w : Fin (0 + 1) → V ⊕ V,
        bdry (V ⊕ V) 0 (single w 1) = single Fin.elim0 1 := by
      intro w
      rw [bdry_single]
      rw [Finset.sum_eq_single_of_mem (0 : Fin (0 + 1)) (Finset.mem_univ _)
        fun i _ hi => absurd (Subsingleton.elim (α := Fin 1) i 0) hi, Fin.val_zero, pow_zero,
        one_smul]
      exact congrArg (fun w => single w (1 : ℤ)) (funext fun j => j.elim0)
    rw [he, he, sub_self, sub_zero]
  | succ k ih =>
    refine hom_ext fun v => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, double_single,
      bdry_cone]
    have h := LinearMap.congr_fun ih (bdry V (k + 1) (single v 1))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, bdry_bdry,
      map_zero, add_zero] at h
    rw [map_sub (bdry (V ⊕ V) (k + 1)), map_sub (bdry (V ⊕ V) (k + 1)), ← map_bdry, ← map_bdry,
      h, sub_self, map_zero, sub_zero, sub_add_cancel]

/-- The homotopy commutes with maps of the entries. -/
theorem map_double (φ : V → W) (k : ℕ) (c : Chain V k) :
    map (Sum.map φ φ) (k + 1) (double k c) = double k (map φ k c) := by
  suffices h : map (Sum.map φ φ) (k + 1) ∘ₗ double k = double k ∘ₗ map φ k from
    LinearMap.congr_fun h c
  clear c
  induction k with
  | zero => exact hom_ext fun v => by simp [double]
  | succ k ih =>
    refine hom_ext fun v => ?_
    simp only [LinearMap.comp_apply, double_single, map_single, map_cone, map_sub]
    have h := LinearMap.congr_fun ih (bdry V k (single v 1))
    simp only [LinearMap.comp_apply] at h
    rw [h, map_bdry, map_single]
    rfl

/-- Two maps of entries compose. -/
theorem map_map {U : Type*} (φ : V → W) (ψ : W → U) (k : ℕ) (c : Chain V k) :
    map ψ k (map φ k c) = map (ψ ∘ φ) k c := by
  suffices h : map ψ k ∘ₗ map φ k = map (ψ ∘ φ) k from LinearMap.congr_fun h c
  exact hom_ext fun v => by simp [LinearMap.comp_apply, map_single, Function.comp_assoc]

end TupleComplex

namespace SingularSubdivision

open TupleComplex

variable {X : Type*} [TopologicalSpace X]

/-- The vertices of `Δ^{2n+1}`, named by two copies of those of `Δⁿ`. -/
def doubledVertex (n : ℕ) (x : Fin (n + 1) ⊕ Fin (n + 1)) : Splx (n + 1 + n) :=
  vertices (n + 1 + n) (finSumFinEquiv (m := n + 1) (n := n + 1) x)

/-- The inclusion of the doubled `i`-th face. -/
def doubledFace (n : ℕ) (i : Fin (n + 2)) : C(Splx (n + 1 + n), Splx (n + 2 + (n + 1))) :=
  affine fun l =>
    doubledVertex (n + 1)
      (Sum.map i.succAbove i.succAbove ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm l))

/-- The doubled face sends the doubled vertices to those on the face. -/
theorem doubledFace_doubledVertex (n : ℕ) (i : Fin (n + 2)) :
    doubledFace n i ∘ doubledVertex n =
      doubledVertex (n + 1) ∘ Sum.map i.succAbove i.succAbove :=
  funext fun x => by
    show affine _ (stdSimplex.vertex (finSumFinEquiv (m := n + 1) (n := n + 1) x)) = _
    rw [affine_vertex, Equiv.symm_apply_apply]
    rfl

variable (H : ∀ n, C(Splx n, X) → C(Splx (n + 1 + n), X))

/-- The simplex at the second half of the vertices of the doubled simplex. -/
def moveChain (n : ℕ) : SChain X n →ₗ[ℤ] SChain X n :=
  Finsupp.linearCombination ℤ fun σ =>
    single ((H n σ).comp (affine (doubledVertex n ∘ Sum.inr))) 1

/-- The prism of a family of doubled simplices. -/
def prismChain (n : ℕ) : SChain X n →ₗ[ℤ] SChain X (n + 1) :=
  Finsupp.linearCombination ℤ fun σ =>
    real (H n σ) (n + 1) (TupleComplex.map (doubledVertex n) (n + 2)
      (double (n + 1) (single (id : Fin (n + 1) → Fin (n + 1)) 1)))

variable {H}

/-- The homotopy formula for a simplex on which the family restricts to it on the first half of
the vertices and is compatible with faces. -/
theorem sbdry_prismChain_single (n : ℕ) {σ : C(Splx (n + 1), X)}
    (h₀ : (H (n + 1) σ).comp (affine (doubledVertex (n + 1) ∘ Sum.inl)) = σ)
    (h₁ : ∀ i, (H (n + 1) σ).comp (doubledFace n i) = H n (σ.comp (face n i))) :
    sbdry X (n + 1) (prismChain H (n + 1) (single σ 1)) +
        prismChain H n (sbdry X n (single σ 1)) =
      moveChain H (n + 1) (single σ 1) - single σ 1 := by
  have hd := bdry_double (n + 1) (single (id : Fin (n + 2) → Fin (n + 2)) 1)
  have hP : prismChain H n (sbdry X n (single σ 1)) =
      real (H (n + 1) σ) (n + 1) (TupleComplex.map (doubledVertex (n + 1)) (n + 2)
        (double (n + 1) (bdry (Fin (n + 2)) (n + 1) (single id 1)))) := by
    rw [sbdry_single, bdry_single]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
    rw [show (id : Fin (n + 2) → Fin (n + 2)) ∘ i.succAbove = i.succAbove ∘ id from rfl,
      ← TupleComplex.map_single i.succAbove, ← map_double, TupleComplex.map_map,
      ← doubledFace_doubledVertex, ← TupleComplex.map_map]
    simp only [prismChain, Finsupp.linearCombination_single, one_smul]
    rw [← h₁ i]
    exact real_comp_affine _ _ _ _
  have hS : moveChain H (n + 1) (single σ 1) =
      real (H (n + 1) σ) (n + 1) (TupleComplex.map (doubledVertex (n + 1)) (n + 2)
        (TupleComplex.map Sum.inr (n + 2) (single id 1))) := by
    simp only [moveChain, Finsupp.linearCombination_single, one_smul, TupleComplex.map_single,
      real_single]
    rfl
  have hI : single σ 1 = real (H (n + 1) σ) (n + 1)
      (TupleComplex.map (doubledVertex (n + 1)) (n + 2)
        (TupleComplex.map Sum.inl (n + 2) (single id 1))) := by
    simp only [TupleComplex.map_single, real_single, Function.comp_id, h₀]
  rw [hP, hS]
  conv_rhs => arg 2; rw [hI]
  simp only [prismChain, Finsupp.linearCombination_single, one_smul]
  rw [sbdry_real, ← TupleComplex.map_bdry, ← map_add, ← map_add, hd, map_sub, map_sub]

/-- The homotopy formula on chains of simplices at which the family is a homotopy. -/
theorem sbdry_prismChain (n : ℕ) {c : SChain X (n + 1)}
    (hc : ∀ σ ∈ c.support, (H (n + 1) σ).comp (affine (doubledVertex (n + 1) ∘ Sum.inl)) = σ ∧
      ∀ i, (H (n + 1) σ).comp (doubledFace n i) = H n (σ.comp (face n i))) :
    sbdry X (n + 1) (prismChain H (n + 1) c) + prismChain H n (sbdry X n c) =
      moveChain H (n + 1) c - c := by
  have key : c ∈ LinearMap.eqLocus
      (sbdry X (n + 1) ∘ₗ prismChain H (n + 1) + prismChain H n ∘ₗ sbdry X n)
      (moveChain H (n + 1) - LinearMap.id) := by
    rw [← c.sum_single]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    show single σ (c σ) ∈ _
    rw [← Finsupp.smul_single_one σ (c σ)]
    refine Submodule.smul_mem _ _ ?_
    simpa [LinearMap.mem_eqLocus] using sbdry_prismChain_single n (hc σ hσ).1 (hc σ hσ).2
  simpa [LinearMap.mem_eqLocus] using key

end SingularSubdivision
