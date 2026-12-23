/-
Triangular factors of a point near the unit.
-/
import Canon.Lemmas.LinearAlgebra.TriangularFactors
import Canon.Lemmas.QuantumGroup.LusztigRep.PivotalElement
import Canon.Lemmas.StatementNotions.GenusOne.TriangularPoints
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Triangular factors of a point near the unit

A point of a group over an algebra `S` is near the unit modulo an ideal `J` if its values differ
from those of the unit by members of `J`.

## Main results

* `StatementNotions.GenusOne.mem_of_isTriangular`: triangular factors of a point near the unit.
-/

open AffineGroup ChainFactorization QuantumGroup ReductiveDatum.envelopingAlgebra
open ShortProofs.GoodLocus

namespace StatementNotions.GenusOne

/-- Sums of elements with positive values have positive values. -/
private theorem pos_of_mem_closure {I Λ : Type*} [AddCommGroup Λ] {r : I → Λ} {h : Λ →+ ℤ}
    (hr : ∀ i, 0 < h (r i)) {x : Λ} (hx : x ∈ AddSubmonoid.closure (Set.range r)) :
    x = 0 ∨ 0 < h x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact .inr (hr i)
  | zero => exact .inl rfl
  | add x y _ _ hx hy =>
    obtain rfl | hx := hx
    · rwa [zero_add]
    · obtain rfl | hy := hy
      · exact .inr (by rwa [add_zero])
      · exact .inr (by rw [map_add]; exact add_pos hx hy)

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

/-- The values of a product of points at the coefficients of a representation. -/
private theorem mul_hom_coeffAt {S : Type*} [CommRing S] [Algebra ℂ S]
    (p u : Points ℂ (ClassicalFunctions G) S) {M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)}
    (hM : isGroupRep G M) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ M.V)
    (ψ : Module.Dual ℂ M.V) (v : M.V) : (p * u).hom (coeffAt hM ψ v) =
      ∑ i, p.hom (coeffAt hM ψ (b i)) * u.hom (coeffAt hM (b.coord i) v) := by
  have h : Coalgebra.comul (R := ℂ) (coeffAt hM ψ v) =
      ∑ i, coeffAt hM ψ (b i) ⊗ₜ[ℂ] coeffAt hM (b.coord i) v := by
    refine Hopf.DualSubalgebra.comul_eq
      (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G)) fun x y => ?_
    refine (LinearMap.congr_fun (map_sum (Hopf.DualSubalgebra.tensor
      (Hopf.FDRep.coeffSubalgebra (isGroupRep G))) _ _) _).trans ?_
    rw [LinearMap.sum_apply]
    change ∑ i, ψ (M.ρ x (b i)) * b.repr (M.ρ y v) i = ψ (M.ρ (x * y) v)
    conv_rhs => rw [map_mul, Module.End.mul_apply, ← b.sum_repr (M.ρ y v), map_sum, map_sum]
    simp [mul_comm]
  rw [Points.mul_hom, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, h]
  simp

/-- A basis of weight vectors. -/
private theorem exists_weightBasis {M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)}
    (hM : isGroupRep G M) : ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ M.V) (x : ι → Λ),
      (∀ i, b i ∈ weightSpace G ℂ M.ρ (x i)) ∧
        ∀ i, ∀ z ≠ x i, ∀ w ∈ weightSpace G ℂ M.ρ z, b.coord i w = 0 := by
  classical
  have h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_weightSpace M.ρ) hM
  let b := h.collectedBasis fun x => Module.finBasis ℂ (weightSpace G ℂ M.ρ x)
  have := Module.Finite.finite_basis b
  exact ⟨_, Fintype.ofFinite _, b, Sigma.fst, h.collectedBasis_mem _,
    fun i _ hz _ hw => h.collectedBasis_repr_of_mem_ne
      (fun x => Module.finBasis ℂ (weightSpace G ℂ M.ρ x)) (a := i.2) hz hw⟩

/-- **Triangular factors of a point near `1`** are near `1` if their diagonal is. -/
theorem mem_of_isTriangular {S : Type*} [CommRing S] [Algebra ℂ S] {J : Ideal S}
    {u p : Points ℂ (ClassicalFunctions G) S} {t : Λ → S}
    (hut : IsTriangular (.closure (Set.range fun i => -G.root i)) t u)
    (hpt : IsTriangular (.closure (Set.range G.root)) t p) (ht : ∀ x, t x - 1 ∈ J)
    (h : ∀ f, (p * u).hom f - algebraMap ℂ S (Coalgebra.counit f) ∈ J) (f : ClassicalFunctions G) :
    u.hom f - algebraMap ℂ S (Coalgebra.counit f) ∈ J := by
  classical
  refine span_coeffAt ((J.restrictScalars ℂ).comap
    (u.hom.toLinearMap - Algebra.linearMap ℂ S ∘ₗ Coalgebra.counit)) (fun M hM φ v => ?_) f
  obtain ⟨ι, _, b, x, hb, hb'⟩ := exists_weightBasis hM
  have hroot (i) : 0 < G.twoRhoCoweight (G.root i) := by
    rw [G.twoRhoCoweight_root]
    have := G.cartan.d_pos i
    positivity
  have hone (i j) : Ideal.Quotient.mk J (algebraMap ℂ S (b.coord i (b j))) =
      (1 : Matrix ι ι (S ⧸ J)) i j := by
    obtain rfl | hij := eq_or_ne i j
    · simp
    · simp [hij]
  have hcounit (ψ : Module.Dual ℂ M.V) (w) : Coalgebra.counit (coeffAt hM ψ w) = ψ w :=
    congrArg (fun a : Module.End ℂ M.V => ψ (a w)) (map_one M.ρ)
  have hval {N : AddSubmonoid Λ} {g : Points ℂ (ClassicalFunctions G) S} (hg : IsTriangular N t g)
      (i j) (hij : x i - x j ∈ N → x i = x j) :
      Ideal.Quotient.mk J (g.hom (coeffAt hM (b.coord i) (b j))) =
        (1 : Matrix ι ι (S ⧸ J)) i j := by
    obtain ⟨h1, h2⟩ := hg M hM (x j) (x i) (b j) (hb j) (b.coord i) (hb' i)
    by_cases hx : x j = x i
    · rw [h1 hx, ← hone, Algebra.smul_def, map_mul, Ideal.Quotient.eq.2 (ht _), map_one, mul_one]
    · rw [h2 fun h => hx (hij h).symm, map_zero,
        Matrix.one_apply_ne fun h => hx (congrArg x h.symm)]
  have hmat : (Matrix.of fun i j => Ideal.Quotient.mk J (u.hom (coeffAt hM (b.coord i) (b j)))) =
      1 := by
    refine Matrix.eq_one_of_mul_eq_one_of_triangular (h := fun i => G.twoRhoCoweight (x i))
      (L' := Matrix.of fun i j => Ideal.Quotient.mk J (p.hom (coeffAt hM (b.coord i) (b j))))
      (fun i j hij hne => ?_) (fun i j hij hne => ?_) (fun i => ?_) (fun i => ?_) ?_
    · refine (hval hut i j fun h => ?_).trans (Matrix.one_apply_ne hne)
      have h1 := pos_of_mem_closure (h := -G.twoRhoCoweight) (fun i => by simpa using hroot i) h
      rw [AddMonoidHom.neg_apply, map_sub] at h1
      exact sub_eq_zero.1 (h1.resolve_right (by omega))
    · refine (hval hpt i j fun h => ?_).trans (Matrix.one_apply_ne hne)
      have h1 := pos_of_mem_closure hroot h
      rw [map_sub] at h1
      exact sub_eq_zero.1 (h1.resolve_right (by omega))
    · exact (hval hut i i fun _ => rfl).trans (Matrix.one_apply_eq i)
    · exact (hval hpt i i fun _ => rfl).trans (Matrix.one_apply_eq i)
    · ext i j
      rw [Matrix.mul_apply, ← hone, ← hcounit, ← Ideal.Quotient.eq.2 (h _),
        mul_hom_coeffAt p u hM b]
      simp
  have hφ : coeffAt hM φ v = ∑ i, φ (b i) • ∑ j, b.repr v j • coeffAt hM (b.coord i) (b j) := by
    simp_rw [← map_smul, ← map_sum, b.sum_repr]
    refine functional_injective G (LinearMap.ext fun a => ?_)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, functional_coeffAt]
    conv_lhs => rw [← b.sum_repr (M.ρ a v), map_sum]
    simp [mul_comm]
  rw [hφ]
  refine sum_mem fun i _ => Submodule.smul_mem _ _ (sum_mem fun j _ => Submodule.smul_mem _ _ ?_)
  refine Ideal.Quotient.eq.1 ((congrFun (congrFun hmat i) j).trans ?_)
  rw [← hone, ← hcounit]
  rfl

end StatementNotions.GenusOne
