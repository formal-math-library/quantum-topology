/-
The prism of a homotopy on real chains, with its norm and support.
-/
import Canon.Lemmas.SingularHomology.DoubledPrism
import Canon.Lemmas.SingularHomology.SmallChainMap
import Canon.Manifold3.GromovNorm.Proofs.OpenVolume.Chains
import Canon.Manifold3.GromovNorm.Proofs.Straighten.RealChain

/-!
# The prism of a homotopy

For a homotopy `Φ : M × unitInterval → X` there is an operator `P` on real chains with
`∂P + P∂ = Φ₁ - Φ₀`, whose norm is bounded in each degree independently of `Φ`, and which carries
the chains of `A` to those of `Φ (A × unitInterval)`.

## Main results

* `Manifold3.OpenVolume.exists_prism`: the operator.
-/

noncomputable section

open AlgebraicTopology Set SingularSubdivision TopManifold TupleComplex Finsupp
open Manifold3.GromovThurston Manifold3.Straighten


universe u

namespace Manifold3.OpenVolume

variable {M X : Type u} [TopologicalSpace M] [TopologicalSpace X] {n : ℕ}

/-- The projection of the doubled simplex to the simplex. -/
def doubledProj (n : ℕ) : C(Splx (n + 1 + n), Splx n) :=
  affine fun l => vertices n (Sum.elim id id ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm l))

/-- The height on the doubled simplex: the weight of the second copy. -/
def doubledHeight (n : ℕ) : C(Splx (n + 1 + n), unitInterval) :=
  (⟨fun t => ⟨(t : Splx 1) 1, t.2.1 1, stdSimplex.le_one t 1⟩, by
    exact Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _⟩ :
      C(Splx 1, unitInterval)).comp
    (affine fun l => vertices 1 (Sum.elim (fun _ => 0) (fun _ => 1)
      ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm l)))

/-- The projection undoes either copy. -/
theorem doubledProj_copy (e : Fin (n + 1) → Fin (n + 1) ⊕ Fin (n + 1))
    (he : ∀ i, Sum.elim id id (e i) = i) :
    (doubledProj n).comp (affine (doubledVertex n ∘ e)) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun t => ?_
  show doubledProj n (affine (doubledVertex n ∘ e) t) = t
  rw [doubledProj, affine_affine]
  refine Eq.trans ?_ (affine_vertices t)
  congr 2
  funext i
  show affine _ (stdSimplex.vertex (finSumFinEquiv (m := n + 1) (n := n + 1) (e i))) = _
  rw [affine_vertex, Equiv.symm_apply_apply, he]
  rfl

/-- The height is constant on either copy. -/
theorem doubledHeight_copy (e : Fin (n + 1) → Fin (n + 1) ⊕ Fin (n + 1)) (b : Fin 2) (s : unitInterval)
    (hb : ((vertices 1 b : Splx 1) 1 : ℝ) = s)
    (he : ∀ i, Sum.elim (fun _ => 0) (fun _ => 1) (e i) = b) (t : Splx n) :
    doubledHeight n (affine (doubledVertex n ∘ e) t) = s := by
  apply Subtype.ext
  show (affine _ (affine (doubledVertex n ∘ e) t) : Splx 1) 1 = _
  rw [affine_affine, affine_apply]
  have h : ∀ i, (affine (fun l => vertices 1 (Sum.elim (fun _ => 0) (fun _ => 1)
      ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm l))) ((doubledVertex n ∘ e) i) : Splx 1) 1 =
      (s : ℝ) := fun i => by
    show (affine _ (stdSimplex.vertex (finSumFinEquiv (m := n + 1) (n := n + 1) (e i))) : Splx 1) 1 = _
    rw [affine_vertex, Equiv.symm_apply_apply, he, hb]
  refine (Finset.sum_congr rfl fun i _ => congrArg ((t : Splx n) i * ·) (h i)).trans ?_
  rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]

/-- The homotopy on simplices of the product with the interval. -/
def sweep (M : Type u) [TopologicalSpace M] (n : ℕ) (σ : C(Splx n, M × unitInterval)) :
    C(Splx (n + 1 + n), M × unitInterval) :=
  (((ContinuousMap.fst).comp σ).comp (doubledProj n)).prodMk (doubledHeight n)

/-- Sweeping commutes with faces. -/
theorem sweep_comp_doubledFace (n : ℕ) (σ : C(Splx (n + 1), M × unitInterval)) (i : Fin (n + 2)) :
    (sweep M (n + 1) σ).comp (doubledFace n i) = sweep M n (σ.comp (face n i)) := by
  have hproj : ∀ t, doubledProj (n + 1) (doubledFace n i t) = face n i (doubledProj n t) := by
    intro t
    rw [show face n i (doubledProj n t) =
        stdSimplex.map i.succAbove (doubledProj n t) from rfl, map_eq_affine, doubledProj,
      doubledFace, affine_affine, doubledProj, affine_affine]
    congr 2
    funext l
    show affine _ (stdSimplex.vertex (finSumFinEquiv (m := n + 2) (n := n + 2) _)) = _
    rw [affine_vertex, Equiv.symm_apply_apply, show vertices n (Sum.elim id id
      ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm l)) = stdSimplex.vertex _ from rfl,
      affine_vertex]
    rcases (finSumFinEquiv (m := n + 1) (n := n + 1)).symm l with a | a <;> rfl
  have hh : ∀ t, doubledHeight (n + 1) (doubledFace n i t) = doubledHeight n t := by
    intro t
    apply Subtype.ext
    show (affine _ (affine _ t) : Splx 1) 1 = (affine _ t : Splx 1) 1
    rw [affine_affine]
    congr 3
    funext l
    show affine _ (stdSimplex.vertex (finSumFinEquiv (m := n + 2) (n := n + 2) _)) = _
    rw [affine_vertex, Equiv.symm_apply_apply]
    rcases (finSumFinEquiv (m := n + 1) (n := n + 1)).symm l with a | a <;> rfl
  refine ContinuousMap.ext fun t => Prod.ext ?_ (hh t)
  show (σ (doubledProj (n + 1) (doubledFace n i t))).1 = (σ (face n i (doubledProj n t))).1
  rw [hproj]

/-- The image of an integral chain has at most the sum of its absolute coefficients as norm. -/
theorem chainNorm_realChain_le {ι : Type*} (g : ι → C(Splx n, X)) (c : ι →₀ ℤ) :
    relativeChainNorm univ ∅ n (realChain X n (lmapDomain ℤ ℤ g c)) ≤
      c.sum fun _ a => |(a : ℝ)| := by
  conv_lhs => rw [← c.sum_single, Finsupp.sum, map_sum, map_sum]
  refine (relativeChainNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [lmapDomain_apply, mapDomain_single, ← smul_single_one, map_zsmul,
    ← Int.cast_smul_eq_zsmul ℝ, relativeChainNorm_smul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((congrArg _ (realChain_single _)).trans_le (chainNorm_simplexTerm_le _))

/-- The universal prism on one simplex of degree `n`. -/
def prismTuples (n : ℕ) : Chain (Splx (n + 1 + n)) (n + 2) :=
  TupleComplex.map (doubledVertex n) (n + 2)
    (double (n + 1) (single (id : Fin (n + 1) → Fin (n + 1)) 1))

/-- The bound of the prism in degree `n`. -/
def prismBound (n : ℕ) : ℝ :=
  (prismTuples n).sum fun _ a => |(a : ℝ)|

/-- The prism bound is not negative. -/
theorem prismBound_nonneg (n : ℕ) : 0 ≤ prismBound n :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **The prism.** -/
theorem exists_prism (Φ : C(M × unitInterval, X)) (f g : C(M, X)) (h0 : ∀ p, Φ (p, 0) = f p)
    (h1 : ∀ p, Φ (p, 1) = g p) :
    ∃ P : ∀ k, (singularChainComplexB ℝ (univ : Set M)).X k →ₗ[ℝ]
        (singularChainComplexB ℝ (univ : Set X)).X (k + 1),
      (∀ k (C : (singularChainComplexB ℝ (univ : Set M)).X (k + 1)),
        ((singularChainComplexB ℝ (univ : Set X)).d (k + 2) (k + 1)).hom (P (k + 1) C) +
          P k (((singularChainComplexB ℝ (univ : Set M)).d (k + 1) k).hom C) =
          pushUniv ℝ g (k + 1) C - pushUniv ℝ f (k + 1) C) ∧
      (∀ k (C : (singularChainComplexB ℝ (univ : Set M)).X k),
        relativeChainNorm univ ∅ (k + 1) (P k C) ≤
          prismBound k * relativeChainNorm univ ∅ k C) ∧
      ∀ k (A : Set M) (A' : Set X), (∀ p ∈ A, ∀ t, Φ (p, t) ∈ A') →
        ∀ C ∈ chainsOn A k, P k C ∈ chainsOn A' (k + 1) := by
  classical
  let ι₀ : C(M, M × unitInterval) := ⟨fun p => (p, 0), by fun_prop⟩
  let w : ∀ k, C(Splx k, M) → SChain X (k + 1) := fun k σ =>
    push Φ (k + 1) (prismChain (sweep M) k (single (ι₀.comp σ) 1))
  choose P hP using fun k => exists_linearMap (M := M)
    (V := (singularChainComplexB ℝ (univ : Set X)).X (k + 1))
    fun σ : C(Splx k, M) => realChain X (k + 1) (w k σ)
  have hw : ∀ k (σ : C(Splx k, M)), w k σ = lmapDomain ℤ ℤ
      (fun v => (Φ.comp (sweep M k (ι₀.comp σ))).comp (affine v)) (prismTuples k) := by
    intro k σ
    show push Φ (k + 1) (prismChain (sweep M) k (single (ι₀.comp σ) 1)) = _
    simp only [prismChain, Finsupp.linearCombination_single, one_smul, real, push,
      lmapDomain_apply, ← Finsupp.mapDomain_comp]
    rfl
  refine ⟨P, fun k C => ?_, fun k C => chainNorm_map_le (P k) C fun σ _ => ?_,
    fun k A A' hA C hC => ?_⟩
  · refine LinearMap.congr_fun (f := ((singularChainComplexB ℝ (univ : Set X)).d (k + 2)
      (k + 1)).hom.comp (P (k + 1)) +
        (P k).comp ((singularChainComplexB ℝ (univ : Set M)).d (k + 1) k).hom)
      (g := pushUniv ℝ g (k + 1) - pushUniv ℝ f (k + 1)) (linearMap_ext fun σ => ?_) C
    have key := sbdry_prismChain_single (H := sweep M) k (σ := ι₀.comp σ)
      (ContinuousMap.ext fun t => Prod.ext
        (congrArg σ (ContinuousMap.congr_fun (doubledProj_copy Sum.inl fun i => rfl) t))
        (doubledHeight_copy Sum.inl 0 0 (by simp [vertices]) (fun i => rfl) t))
      (fun i => sweep_comp_doubledFace k _ i)
    have hmove : push Φ (k + 1) (moveChain (sweep M) (k + 1) (single (ι₀.comp σ) 1)) =
        single (g.comp σ) 1 := by
      simp only [moveChain, Finsupp.linearCombination_single, one_smul, push_single]
      refine congrArg (single · (1 : ℤ)) (ContinuousMap.ext fun t => ?_)
      show Φ ((σ (doubledProj (k + 1) _)), doubledHeight (k + 1) _) = g (σ t)
      rw [show doubledProj (k + 1) (affine (doubledVertex (k + 1) ∘ Sum.inr) t) = t from
          ContinuousMap.congr_fun (doubledProj_copy Sum.inr fun i => rfl) t,
        doubledHeight_copy Sum.inr 1 1 (by simp [vertices]) (fun i => rfl) t, h1]
    have hf : push Φ (k + 1) (single (ι₀.comp σ) 1) = single (f.comp σ) 1 := by
      rw [push_single]
      exact congrArg (single · (1 : ℤ)) (ContinuousMap.ext fun t => h0 (σ t))
    have hsum : push Φ (k + 1) (prismChain (sweep M) k
        (sbdry (M × unitInterval) k (single (ι₀.comp σ) 1))) =
        ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • w k (σ.comp (face k i)) := by
      rw [sbdry_single]
      simp only [map_sum, map_smul, ContinuousMap.comp_assoc, w]
    have key' := congrArg (fun z => realChain X (k + 1) (push Φ (k + 1) z)) key
    simp only [map_add, map_sub, hmove, hf, hsum] at key'
    rw [push_sbdry, ← d_realChain] at key'
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, hP,
      pushUniv_simplexTerm, d_simplexTerm, map_sum, map_zsmul, show @stdFace k = face k from rfl]
    simp only [map_sum, map_zsmul, realChain_single] at key'
    exact key'
  · rw [hP, hw]
    exact chainNorm_realChain_le _ _
  · rw [eq_sum_simplexTerm C (F := (finite_chainCoefficient_ne_zero k C).toFinset)
      fun σ hσ => (finite_chainCoefficient_ne_zero k C).mem_toFinset.2 hσ, map_sum]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    rw [map_smul, hP, hw]
    refine Submodule.smul_mem _ _ (realChain_mem_range fun ρ hρ => ?_)
    rw [lmapDomain_apply] at hρ
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hρ)
    exact range_subset_iff.2 fun t => hA _
      (range_subset_of_mem hC ((finite_chainCoefficient_ne_zero k C).mem_toFinset.1 hσ)
        ⟨_, rfl⟩) _

end Manifold3.OpenVolume
