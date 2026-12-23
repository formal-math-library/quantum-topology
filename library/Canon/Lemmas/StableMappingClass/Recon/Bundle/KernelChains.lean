/-
The chains of the fibre of a semidirect product and the chains of the kernel.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Nerve
import Canon.Lemmas.StableMappingClass.GroupCompletion.WeakEquivalence
import Canon.Lemmas.StableMappingClass.Kappa.FibreNaturality
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The kernel of a semidirect product in homology

For a semidirect product `N ⋊ G` over `G` the chains of `BN` include into the chains of the fibre
and the latter retract onto them: a pair of a point of `G` and a simplex of the product gives the
simplex of the left parts, moved by the points over the vertices.  So when the kernel has the
homology above degree one of a closed surface, detected by a class of the product, so has `BN`,
detected by the class pulled back.

## Main definitions and results

* `StableMappingClass.FibreTransfer.kernelInclusion`, `kernelRetraction`.
* `StableMappingClass.FibreTransfer.exists_chainBoundary_eq_of_cycle`,
  `exists_chainBoundary_eq_of_value_zero`, `exists_cycle_value_one`: the homology of `BN`.
-/

universe u

open CategoryTheory Simplicial Opposite
open groupCohomology (iCocycles)
open groupCohomology.TrivialCup (face)

noncomputable section

namespace StableMappingClass.FibreTransfer

open Classifying

variable {k : Type u} [CommRing k] {N G : Type u} [Group N] [Group G] {φ : G →* MulAut N}

/-- The left parts of the labels, moved by the points over the vertices. -/
def kernelSimplex (γ : G) {n : ℕ} (g : (barSSet (N ⋊[φ] G)) _⦋n⦌) : (barSSet N) _⦋n⦌ :=
  ⟨fun i j => φ (γ * (g.1 0 i).right) (g.1 i j).left, fun i j l => by
    show φ (γ * (g.1 0 i).right) (g.1 i j).left * φ (γ * (g.1 0 j).right) (g.1 j l).left =
      φ (γ * (g.1 0 i).right) (g.1 i l).left
    erw [← g.2 i j l, SemidirectProduct.mul_left, map_mul, ← g.2 0 i j,
      SemidirectProduct.mul_right, ← mul_assoc]
    simp only [map_mul, MulAut.mul_apply]⟩

/-- A face of the simplex of left parts. -/
theorem δ_kernelSimplex (γ : G) {n : ℕ} (g : (barSSet (N ⋊[φ] G)) _⦋n + 1⦌) (i : Fin (n + 2)) :
    (barSSet N).δ i (kernelSimplex γ g) =
      kernelSimplex (γ * (g.1 0 ((SimplexCategory.δ i).toOrderHom 0)).right)
        ((barSSet (N ⋊[φ] G)).δ i g) := by
  refine Subtype.ext (funext fun a => funext fun b => ?_)
  show φ (γ * (g.1 0 ((SimplexCategory.δ i).toOrderHom a)).right) (g.1 _ _).left =
    φ (γ * _ * (g.1 ((SimplexCategory.δ i).toOrderHom 0)
      ((SimplexCategory.δ i).toOrderHom a)).right)
      (g.1 _ _).left
  rw [mul_assoc, ← SemidirectProduct.mul_right, g.2]

/-- The edges of the simplex with given edges. -/
theorem edges_ofEdges {H : Type u} [Group H] {n : ℕ} (x : Fin n → H) : edges (ofEdges x) = x :=
  (edgesEquiv n).right_inv x

/-- A simplex is the one with its edges. -/
theorem ofEdges_edges {H : Type u} [Group H] {n : ℕ} (g : (barSSet H) _⦋n⦌) :
    ofEdges (edges g) = g :=
  (edgesEquiv n).left_inv g

variable (k φ) in
/-- The chains of `BN` as chains of the fibre. -/
def kernelInclusion (n : ℕ) : Chains k (barSSet N) n →ₗ[k] FibreChain k G (N ⋊[φ] G) n :=
  Finsupp.lmapDomain k k fun g =>
    (1, edges ((barMap (SemidirectProduct.inl : N →* N ⋊[φ] G)).app _ g))

variable (k φ) in
/-- The chains of the fibre sent to chains of `BN`. -/
def kernelRetraction (n : ℕ) : FibreChain k G (N ⋊[φ] G) n →ₗ[k] Chains k (barSSet N) n :=
  Finsupp.lmapDomain k k fun b => kernelSimplex b.1 (ofEdges b.2)

/-- The inclusion commutes with the boundaries. -/
theorem fibreBoundary_kernelInclusion {n : ℕ} (z : Chains k (barSSet N) (n + 1)) :
    fibreBoundary (SemidirectProduct.rightHom : N ⋊[φ] G →* G) n (kernelInclusion k φ (n + 1) z) =
      kernelInclusion k φ n (chainBoundary n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single g r =>
    simp only [kernelInclusion, chainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sum, map_zsmul, fibreBoundary_single]
    rw [Fin.sum_univ_succ (n := n + 1)]
    let g' := (barMap (SemidirectProduct.inl : N →* N ⋊[φ] G)).app _ g
    have hface : ∀ i, edges ((barMap (SemidirectProduct.inl : N →* N ⋊[φ] G)).app _
        ((barSSet N).δ i g)) = face i (edges g') := fun i =>
      (congrArg edges (NatTrans.naturality_apply (barMap _) _ g)).trans (edges_δ i g')
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l _ => ?_)
    · rw [Fin.val_zero, pow_zero, one_smul]
      refine congrArg (Finsupp.single · r) (Prod.ext ?_ (hface 0).symm)
      show 1 * SemidirectProduct.rightHom (SemidirectProduct.inl _) = 1
      rw [SemidirectProduct.rightHom_inl, mul_one]
    · rw [Fin.val_succ, ← Int.cast_smul_eq_zsmul k]
      push_cast
      exact congrArg _ (congrArg (Finsupp.single · r) (Prod.ext rfl (hface l.succ).symm))

/-- The retraction commutes with the boundaries. -/
theorem chainBoundary_kernelRetraction {n : ℕ} (z : FibreChain k G (N ⋊[φ] G) (n + 1)) :
    chainBoundary n (kernelRetraction k φ (n + 1) z) = kernelRetraction k φ n
      (fibreBoundary (SemidirectProduct.rightHom : N ⋊[φ] G →* G) n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single b r =>
    obtain ⟨γ, x⟩ := b
    simp only [kernelRetraction, chainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sum, map_add, map_smul,
      fibreBoundary_single, δ_kernelSimplex]
    rw [Fin.sum_univ_succ (n := n + 1)]
    have hface : ∀ i, (barSSet (N ⋊[φ] G)).δ i (ofEdges x) = ofEdges (face i x) := fun i =>
      (ofEdges_edges _).symm.trans (congrArg ofEdges ((edges_δ i _).trans
        (congrArg (face i) (edges_ofEdges x))))
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l _ => ?_)
    · rw [Fin.val_zero, pow_zero, one_smul]
      refine congrArg (Finsupp.single · r) (congrArg₂ (kernelSimplex (φ := φ) ·) ?_ (hface 0))
      exact congrArg (fun t => γ * SemidirectProduct.right t)
        (congrFun (edges_ofEdges x) 0)
    · rw [Fin.val_succ, ← Int.cast_smul_eq_zsmul k]
      push_cast
      refine congrArg _ (congrArg (Finsupp.single · r) (congrArg₂ (kernelSimplex (φ := φ) ·) ?_
        (hface l.succ)))
      rw [show (SimplexCategory.δ l.succ).toOrderHom 0 = 0 from Fin.succ_succAbove_zero l,
        BarSimplex.self (ofEdges x) 0, SemidirectProduct.one_right, mul_one]

/-- The retraction is one. -/
theorem kernelRetraction_kernelInclusion {n : ℕ} (z : Chains k (barSSet N) n) :
    kernelRetraction k φ n (kernelInclusion k φ n z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single g r =>
    simp only [kernelRetraction, kernelInclusion, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    refine congrArg (Finsupp.single · r) ?_
    rw [ofEdges_edges]
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    show φ (1 * (SemidirectProduct.inl (g.1 0 i) : N ⋊[φ] G).right)
      (SemidirectProduct.inl (g.1 i j) : N ⋊[φ] G).left = g.1 i j
    simp

/-- The value of a cochain on an included chain. -/
theorem chainEval_kernelInclusion {n : ℕ} (a : (Fin n → N ⋊[φ] G) → k)
    (z : Chains k (barSSet N) n) :
    chainEval a (kernelInclusion k φ n z) = Finsupp.linearCombination k
      (SSet.pullCochain (barMap SemidirectProduct.inl) (barCochain k n a)) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single g r =>
    rw [kernelInclusion, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, chainEval_single,
      Finsupp.linearCombination_single]
    rfl

/-- On chains of tuples of the kernel the retraction keeps the values. -/
theorem value_kernelRetraction {n : ℕ} (a : (Fin n → N ⋊[φ] G) → k)
    (y : (Fin n → (SemidirectProduct.rightHom : N ⋊[φ] G →* G).ker) →₀ k) :
    Finsupp.linearCombination k (SSet.pullCochain (barMap SemidirectProduct.inl) (barCochain k n a))
        (kernelRetraction k φ n ((toInduced k G (N ⋊[φ] G) n).symm
          (kernelToInducedBarF k SemidirectProduct.rightHom n y))) =
      chainEval a ((toInduced k G (N ⋊[φ] G) n).symm
        (kernelToInducedBarF k SemidirectProduct.rightHom n y)) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single x r =>
    rw [kernelToInducedBarF_single, ← toInduced_single, LinearEquiv.symm_apply_apply,
      chainEval_single, kernelRetraction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, smul_eq_mul]
    refine congrArg (r * ·) ?_
    show a (edges ((barMap (SemidirectProduct.inl : N →* N ⋊[φ] G)).app _
      (kernelSimplex 1 (ofEdges fun i => (x i : N ⋊[φ] G))))) = _
    refine congrArg a (Eq.trans (congrArg edges ?_) (edges_ofEdges _))
    have hpp : ∀ l : Fin (n + 1), (Fin.partialProd (fun i => (x i : N ⋊[φ] G)) l).right = 1 := by
      intro l
      induction l using Fin.induction with
      | zero => simp
      | succ i ih =>
        rw [Fin.partialProd_succ, SemidirectProduct.mul_right, ih, one_mul]
        exact (x i).2
    have hr : ∀ a b, ((ofEdges fun i => (x i : N ⋊[φ] G)).1 a b).right = 1 := fun a b => by
      show ((Fin.partialProd (fun i => (x i : N ⋊[φ] G)) a)⁻¹ *
        Fin.partialProd (fun i => (x i : N ⋊[φ] G)) b).right = 1
      rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, hpp, hpp, inv_one, one_mul]
    refine Subtype.ext (funext fun a => funext fun b => SemidirectProduct.ext ?_ ?_)
    · show φ (1 * ((ofEdges fun i => (x i : N ⋊[φ] G)).1 0 a).right) _ = _
      rw [hr, mul_one, map_one]
      rfl
    · exact (hr a b).symm

/-- **Above degree two the cycles of `BN` bound.** -/
theorem exists_chainBoundary_eq_of_cycle (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology
      (Rep.trivial k (SemidirectProduct.rightHom : N ⋊[φ] G →* G).ker k) i)) {j : ℕ}
    {z : Chains k (barSSet N) (j + 3)} (hz : chainBoundary (j + 2) z = 0) :
    ∃ w, chainBoundary (j + 3) w = z := by
  obtain ⟨b, hb⟩ := exists_fibreBoundary_of_cycle SemidirectProduct.rightHom_surjective hvan
    (c := kernelInclusion k φ (j + 3) z) (by rw [fibreBoundary_kernelInclusion, hz, map_zero])
  exact ⟨kernelRetraction k φ _ b,
    by rw [chainBoundary_kernelRetraction, hb, kernelRetraction_kernelInclusion]⟩

section Field

variable {k : Type u} [Field k]
  (e₂ : groupHomology (Rep.trivial k (SemidirectProduct.rightHom : N ⋊[φ] G →* G).ker k) 2 ≃ₗ[k] k)
  (e : groupCohomology.cocycles (Rep.trivial k (N ⋊[φ] G) k) 2)
  (he : ∃ z, fibreBoundary (SemidirectProduct.rightHom : N ⋊[φ] G →* G) 1 z = 0 ∧
    chainEval (iCocycles (Rep.trivial k (N ⋊[φ] G) k) 2 e) z ≠ 0)

include e₂ he in
/-- **A two-cycle of `BN` of value zero bounds.** -/
theorem exists_chainBoundary_eq_of_value_zero {z : Chains k (barSSet N) 2}
    (hz : chainBoundary 1 z = 0)
    (h : Finsupp.linearCombination k (SSet.pullCochain (barMap SemidirectProduct.inl)
      (barCochain k 2 (iCocycles (Rep.trivial k (N ⋊[φ] G) k) 2 e))) z = 0) :
    ∃ w, chainBoundary 2 w = z := by
  obtain ⟨z₀, hz₀, hne⟩ := he
  obtain ⟨b, hb⟩ := exists_fibreBoundary_eq SemidirectProduct.rightHom_surjective e₂ e hz₀ hne
    (z := kernelInclusion k φ 2 z) (by rw [fibreBoundary_kernelInclusion, hz, map_zero])
    (by rw [chainEval_kernelInclusion, h])
  exact ⟨kernelRetraction k φ _ b,
    by rw [chainBoundary_kernelRetraction, hb, kernelRetraction_kernelInclusion]⟩

include he in
/-- **Some two-cycle of `BN` has value one.** -/
theorem exists_cycle_value_one :
    ∃ z : Chains k (barSSet N) 2, chainBoundary 1 z = 0 ∧
      Finsupp.linearCombination k (SSet.pullCochain (barMap SemidirectProduct.inl)
        (barCochain k 2 (iCocycles (Rep.trivial k (N ⋊[φ] G) k) 2 e))) z = 1 := by
  obtain ⟨z₀, hz₀, hne⟩ := he
  let p : N ⋊[φ] G →* G := SemidirectProduct.rightHom
  obtain ⟨y, hy, b, hb⟩ := exists_cycle_lift (kernelToInducedBar k p) 1
    (isIso_homologyMap_kernelToInducedBar k p SemidirectProduct.rightHom_surjective 2)
    ((inducedBarModules_d k p 1 (toInduced k G (N ⋊[φ] G) 2 z₀)).trans
      (by rw [← toInduced_fibreBoundary, hz₀, map_zero]; rfl))
  let c := (toInduced k G (N ⋊[φ] G) 2).symm (kernelToInducedBarF k p 2 y)
  have hc : fibreBoundary p 1 c = 0 := by
    apply (toInduced k G (N ⋊[φ] G) 1).injective
    rw [toInduced_fibreBoundary, LinearEquiv.apply_symm_apply, kernelToInducedBarF_comm, map_zero,
      ← groupHomology.inhomogeneousChains.d_def (Rep.trivial k p.ker k) 1, hy, map_zero]
  obtain ⟨b', hb'⟩ : ∃ b' : (Fin 3 → N ⋊[φ] G) →₀ MonoidAlgebra k G,
      (inducedBarD k p 2).hom b' =
        toInduced k G (N ⋊[φ] G) 2 z₀ - kernelToInducedBarF k p 2 y :=
    ⟨b, (inducedBarModules_d k p 2 b).symm.trans hb⟩
  have hcb : z₀ - c = fibreBoundary p 2 ((toInduced k G (N ⋊[φ] G) 3).symm b') := by
    apply (toInduced k G (N ⋊[φ] G) 2).injective
    rw [toInduced_fibreBoundary, LinearEquiv.apply_symm_apply, map_sub, hb',
      LinearEquiv.apply_symm_apply]
  have hval : chainEval (iCocycles (Rep.trivial k (N ⋊[φ] G) k) 2 e) c ≠ 0 := by
    refine fun h0 => hne ?_
    rw [← sub_add_cancel z₀ c, map_add, h0, add_zero, hcb, chainEval_fibreBoundary,
      groupCohomology.TrivialCup.d_iCocycles]
    exact chainEval_zero _
  refine ⟨(chainEval (iCocycles (Rep.trivial k (N ⋊[φ] G) k) 2 e) c)⁻¹ •
    kernelRetraction k φ 2 c, ?_, ?_⟩
  · rw [map_smul, chainBoundary_kernelRetraction, hc, map_zero, smul_zero]
  · rw [map_smul, value_kernelRetraction, smul_eq_mul, inv_mul_cancel₀ hval]

end Field

end StableMappingClass.FibreTransfer
