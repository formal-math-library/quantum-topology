/-
Singular chains of SL(n, ℂ) in left cosets of the unitriangular group.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.ChainCocycle
import Canon.Lemmas.Gauge.CheegerChernSimons.LowDegreeCycles
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Cycles in cosets

A left coset `a N` of the unitriangular group is an affine subspace of matrices, so a simplex in it
contracts to a point of it. The contraction depends on the coset and on the simplex only, and so
cycles of simplices that each lie in some coset bound chains of such simplices in degrees one and
two. In degree zero two such cycles with the same class in every coset differ by the boundary of
one, and any two points of `SL(n, ℂ)` are the ends of a singular one-simplex.

## Main results

* `Ptolemy.exists_sbdry_eq_of_mem_cosetSimplices`: cycles in cosets bound in cosets.
* `Ptolemy.exists_sbdry_eq_of_vertexCosets_eq_zero`: the statement in degree zero.
* `Ptolemy.exists_edge`: two points are joined by a simplex.
-/

open Finsupp Matrix SingularSubdivision

noncomputable section

namespace Ptolemy

variable {n k q : ℕ}

/-- All values of a simplex lie in one left coset of `N`. -/
def IsInCoset (σ : C(Splx k, SpecialLinearGroup (Fin n) ℂ)) : Prop :=
  ∀ t, (σ t : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = σ (vertices k 0)

theorem isInCoset_of_forall_eq {σ : C(Splx k, SpecialLinearGroup (Fin n) ℂ)}
    (h : ∀ s t, (σ s : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = σ t) : IsInCoset σ :=
  fun t => h t _

theorem IsInCoset.comp {σ : C(Splx k, SpecialLinearGroup (Fin n) ℂ)} (h : IsInCoset σ)
    (f : C(Splx q, Splx k)) : IsInCoset (σ.comp f) := fun t => (h (f t)).trans (h _).symm

/-- A point lies in one coset. -/
theorem isInCoset_zero (σ : C(Splx 0, SpecialLinearGroup (Fin n) ℂ)) : IsInCoset σ := fun t => by
  rw [Subsingleton.elim t (vertices 0 0)]

/-- Left translations permute the simplices in cosets. -/
theorem isInCoset_smul_iff (g : SpecialLinearGroup (Fin n) ℂ)
    (σ : C(Splx k, SpecialLinearGroup (Fin n) ℂ)) : IsInCoset (g • σ) ↔ IsInCoset σ :=
  forall_congr' fun _ =>
    ⟨fun h => MulAction.injective (β := SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) g h,
      congrArg (g • ·)⟩

variable (n k) in
/-- The chains of simplices in cosets. -/
def cosetSimplices : Submodule ℤ (SChain (SpecialLinearGroup (Fin n) ℂ) k) :=
  supported ℤ ℤ {σ | IsInCoset σ}

/-- A linear map that sends the simplices in cosets into a submodule sends their chains there. -/
theorem map_mem_of_mem_cosetSimplices {A : Type*} [AddCommGroup A] {P : Submodule ℤ A}
    {f : SChain (SpecialLinearGroup (Fin n) ℂ) k →ₗ[ℤ] A}
    (hf : ∀ σ, IsInCoset σ → f (single σ 1) ∈ P) {c} (hc : c ∈ cosetSimplices n k) :
    f c ∈ P := by
  rw [cosetSimplices, supported_eq_span_single] at hc
  refine (Submodule.span_le (p := P.comap f)).2 ?_ hc
  rintro _ ⟨σ, hσ, rfl⟩
  exact hf σ hσ

/-- The boundary of a chain in cosets is one. -/
theorem sbdry_mem_cosetSimplices {c : SChain (SpecialLinearGroup (Fin n) ℂ) (k + 1)}
    (hc : c ∈ cosetSimplices n (k + 1)) : sbdry _ k c ∈ cosetSimplices n k := by
  refine map_mem_of_mem_cosetSimplices (fun σ hσ => ?_) hc
  rw [sbdry_single]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (single_mem_supported ℤ _ (hσ.comp _))

/-- A matrix is in the affine plane of a coset exactly when it is in the coset. -/
theorem coe_mem_cosetPlane_iff {a b : SpecialLinearGroup (Fin n) ℂ} :
    (b : Matrix (Fin n) (Fin n) ℂ) ∈ Gauge.cosetPlane a ↔
      (a : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = b := by
  rw [QuotientGroup.eq]
  constructor
  · intro h
    refine ⟨⟨a⁻¹ * b, fun i j hij => ?_⟩, funext fun i => ?_, rfl⟩
    · have hji : j < i := hij
      exact (h i j hji.le).trans (Matrix.one_apply_ne hji.ne')
    · exact (h i i le_rfl).trans (Matrix.one_apply_eq i)
  · rintro ⟨c, hc, he⟩ i j hij
    have e : ((↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (b : Matrix (Fin n) (Fin n) ℂ)) =
        ((c : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
      (congrArg Subtype.val he).symm
    rw [e]
    rcases hij.lt_or_eq with h' | rfl
    · rw [c.2 h', Matrix.one_apply_ne (ne_of_gt h')]
    · rw [Matrix.one_apply_eq]
      exact congrFun hc j

/-- The plane of a coset contains the lines through two of its points. -/
theorem cosetPlane_lineMap {a : SpecialLinearGroup (Fin n) ℂ} {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ Gauge.cosetPlane a) (hY : Y ∈ Gauge.cosetPlane a) (s : ℝ) :
    (1 - s) • X + s • Y ∈ Gauge.cosetPlane a := by
  intro i j hij
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  show (1 - s) • ((↑a⁻¹ : Matrix (Fin n) (Fin n) ℂ) * X) i j + s • _ = _
  rw [hX i j hij, hY i j hij, ← add_smul, sub_add_cancel, one_smul]

/-- The representative of the coset of a simplex. -/
def cosetBase (σ : C(Splx k, SpecialLinearGroup (Fin n) ℂ)) : SpecialLinearGroup (Fin n) ℂ :=
  (σ (vertices k 0) : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n).out

/-- The straight homotopy, in matrices, from a simplex to the representative of its coset. -/
def contractValue (σ : C(Splx k, SpecialLinearGroup (Fin n) ℂ)) (x : Splx (k + 1 + k)) :
    Matrix (Fin n) (Fin n) ℂ :=
  (1 - Manifold.secondWeight k x) • (σ (Manifold.collapse k x) : Matrix (Fin n) (Fin n) ℂ) +
    Manifold.secondWeight k x • (cosetBase σ : Matrix (Fin n) (Fin n) ℂ)

theorem contractValue_mem {σ : C(Splx k, SpecialLinearGroup (Fin n) ℂ)} (h : IsInCoset σ)
    (x : Splx (k + 1 + k)) : contractValue σ x ∈ Gauge.cosetPlane (cosetBase σ) :=
  cosetPlane_lineMap
    (coe_mem_cosetPlane_iff.2 ((QuotientGroup.out_eq' _).trans (h _).symm))
    (coe_mem_cosetPlane_iff.2 rfl) _

open Classical in
/-- The contraction of a simplex in a coset, and a constant for the others. -/
def contractSimplex (k : ℕ) (σ : C(Splx k, SpecialLinearGroup (Fin n) ℂ)) :
    C(Splx (k + 1 + k), SpecialLinearGroup (Fin n) ℂ) :=
  if h : IsInCoset σ then
    ⟨fun x => ⟨contractValue σ x, Gauge.det_of_mem_cosetPlane (contractValue_mem h x)⟩,
      Continuous.subtype_mk (by
        have hw : Continuous fun x : Splx (k + 1 + k) => Manifold.secondWeight k x :=
          continuous_finsetSum _ fun l _ =>
            ((continuous_apply l).comp continuous_subtype_val).mul continuous_const
        have hσ : Continuous fun x : Splx (k + 1 + k) =>
            (σ (Manifold.collapse k x) : Matrix (Fin n) (Fin n) ℂ) :=
          continuous_subtype_val.comp (σ.continuous.comp (Manifold.collapse k).continuous)
        exact ((continuous_const.sub hw).smul hσ).add (hw.smul continuous_const)) _⟩
  else ContinuousMap.const _ 1

theorem coe_contractSimplex {σ : C(Splx k, SpecialLinearGroup (Fin n) ℂ)} (h : IsInCoset σ)
    (x : Splx (k + 1 + k)) :
    (contractSimplex k σ x : Matrix (Fin n) (Fin n) ℂ) = contractValue σ x := by
  rw [contractSimplex, dif_pos h]
  rfl

/-- The contraction stays in the coset. -/
theorem mk_contractSimplex {σ : C(Splx k, SpecialLinearGroup (Fin n) ℂ)} (h : IsInCoset σ)
    (x : Splx (k + 1 + k)) :
    (contractSimplex k σ x : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) =
      σ (vertices k 0) := by
  have h' : (contractSimplex k σ x : Matrix (Fin n) (Fin n) ℂ) ∈
      Gauge.cosetPlane (cosetBase σ) := coe_contractSimplex h x ▸ contractValue_mem h x
  exact (coe_mem_cosetPlane_iff.1 h').symm.trans (QuotientGroup.out_eq' _)

/-- The contraction starts at the simplex. -/
theorem contractSimplex_inl {σ : C(Splx k, SpecialLinearGroup (Fin n) ℂ)} (h : IsInCoset σ) :
    (contractSimplex k σ).comp (affine (doubledVertex k ∘ Sum.inl)) = σ := by
  refine ContinuousMap.ext fun t => Subtype.ext ?_
  rw [ContinuousMap.comp_apply, coe_contractSimplex h, contractValue, Manifold.secondWeight_affine,
    Manifold.collapse_affine]
  simp only [Function.comp_apply, Manifold.secondWeight_doubledVertex, Sum.elim_inl, mul_zero,
    Finset.sum_const_zero, sub_zero, one_smul, zero_smul, add_zero]
  exact congrArg (fun x => (σ x : Matrix (Fin n) (Fin n) ℂ)) (affine_vertices t)

/-- The contraction ends at the representative of the coset. -/
theorem contractSimplex_inr {σ : C(Splx k, SpecialLinearGroup (Fin n) ℂ)} (h : IsInCoset σ) :
    (contractSimplex k σ).comp (affine (doubledVertex k ∘ Sum.inr)) =
      ContinuousMap.const _ (cosetBase σ) := by
  refine ContinuousMap.ext fun t => Subtype.ext ?_
  rw [ContinuousMap.comp_apply, coe_contractSimplex h, contractValue, Manifold.secondWeight_affine]
  simp only [Function.comp_apply, Manifold.secondWeight_doubledVertex, Sum.elim_inr, mul_one,
    stdSimplex.sum_eq_one, sub_self, zero_smul, one_smul, zero_add, ContinuousMap.const_apply]

/-- The contraction is compatible with faces. -/
theorem contractSimplex_doubledFace {σ : C(Splx (k + 1), SpecialLinearGroup (Fin n) ℂ)}
    (h : IsInCoset σ) (i : Fin (k + 2)) :
    (contractSimplex (k + 1) σ).comp (doubledFace k i) =
      contractSimplex k (σ.comp (face k i)) := by
  have hb : cosetBase (σ.comp (face k i)) = cosetBase σ := congrArg Quotient.out (h _)
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  rw [ContinuousMap.comp_apply, coe_contractSimplex h, coe_contractSimplex (h.comp _),
    contractValue, contractValue, Manifold.secondWeight_doubledFace,
    Manifold.collapse_doubledFace, hb]
  rfl

/-- The prism of a chain in cosets is in cosets. -/
theorem prismChain_mem_cosetSimplices {c : SChain (SpecialLinearGroup (Fin n) ℂ) k}
    (hc : c ∈ cosetSimplices n k) :
    prismChain contractSimplex k c ∈ cosetSimplices n (k + 1) := by
  classical
  refine map_mem_of_mem_cosetSimplices (fun σ hσ => ?_) hc
  simp only [prismChain, linearCombination_single, one_smul]
  intro τ hτ
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  exact fun t => (mk_contractSimplex hσ _).trans (mk_contractSimplex hσ _).symm

variable (n k) in
/-- The coset of the first vertex, on chains. -/
def vertexCosets : SChain (SpecialLinearGroup (Fin n) ℂ) k →ₗ[ℤ]
    SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n →₀ ℤ :=
  lmapDomain ℤ ℤ fun σ => σ (vertices k 0)

variable (n k) in
/-- The constant simplices at the representatives. -/
def constantChain : (SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n →₀ ℤ) →ₗ[ℤ]
    SChain (SpecialLinearGroup (Fin n) ℂ) k :=
  lmapDomain ℤ ℤ fun x => ContinuousMap.const _ x.out

theorem constantChain_injective : Function.Injective (constantChain n k) :=
  mapDomain_injective fun x y h => by
    have e : x.out = y.out := DFunLike.congr_fun h (vertices k 0)
    rw [← QuotientGroup.out_eq' x, e, QuotientGroup.out_eq']

theorem constantChain_mem_cosetSimplices
    (m : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n →₀ ℤ) :
    constantChain n k m ∈ cosetSimplices n k := by
  classical
  intro τ hτ
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  exact fun _ => rfl

theorem sbdry_constantChain (m : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n →₀ ℤ) :
    sbdry _ k (constantChain n (k + 1) m) =
      (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ)) • constantChain n k m := by
  suffices h : sbdry _ k ∘ₗ constantChain n (k + 1) =
      (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ)) • constantChain n k from LinearMap.congr_fun h m
  refine Finsupp.lhom_ext fun x a => ?_
  rw [← smul_single_one, map_smul, map_smul]
  refine congrArg (a • ·) ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, constantChain,
    lmapDomain_apply, mapDomain_single, sbdry_single, Finset.sum_smul]
  rfl

/-- Contracting ends at the constant chain of the cosets. -/
theorem moveChain_contractSimplex {c : SChain (SpecialLinearGroup (Fin n) ℂ) k}
    (hc : c ∈ cosetSimplices n k) :
    moveChain contractSimplex k c = constantChain n k (vertexCosets n k c) := by
  refine sub_eq_zero.1 ((Submodule.mem_bot ℤ).1 (map_mem_of_mem_cosetSimplices
    (f := moveChain contractSimplex k - constantChain n k ∘ₗ vertexCosets n k)
    (P := ⊥) (fun σ hσ => ?_) hc))
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero]
  simp only [moveChain, LinearMap.comp_apply, linearCombination_single, one_smul, constantChain,
    vertexCosets, lmapDomain_apply, mapDomain_single, contractSimplex_inr hσ]
  rfl

/-- A zero-chain is homologous in cosets to the constant chain of its cosets. -/
theorem sbdry_prismChain_contract_zero (c : SChain (SpecialLinearGroup (Fin n) ℂ) 0) :
    sbdry _ 0 (prismChain contractSimplex 0 c) = constantChain n 0 (vertexCosets n 0 c) - c := by
  rw [← moveChain_contractSimplex (c := c) fun σ _ => isInCoset_zero σ]
  suffices h : sbdry _ 0 ∘ₗ prismChain contractSimplex 0 =
      moveChain (contractSimplex (n := n)) 0 - LinearMap.id from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  have hd := TupleComplex.bdry_double 0 (single (id : Fin 1 → Fin 1) 1)
  rw [show ∀ d : TupleComplex.Chain (Fin 1) 0, (TupleComplex.double 0 d) = 0 from fun d => rfl,
    add_zero] at hd
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, prismChain, moveChain,
    linearCombination_single, one_smul, sbdry_real, ← TupleComplex.map_bdry, hd, map_sub,
    TupleComplex.map_single, real_single, Function.comp_id]
  rw [contractSimplex_inl (isInCoset_zero σ)]

/-- A zero-chain with zero class in every coset bounds in cosets. -/
theorem exists_sbdry_eq_of_vertexCosets_eq_zero {z : SChain (SpecialLinearGroup (Fin n) ℂ) 0}
    (h : vertexCosets n 0 z = 0) :
    ∃ c ∈ cosetSimplices n 1, sbdry _ 0 c = z := by
  refine ⟨-prismChain contractSimplex 0 z,
    Submodule.neg_mem _ (prismChain_mem_cosetSimplices fun σ _ => isInCoset_zero σ), ?_⟩
  rw [map_neg, sbdry_prismChain_contract_zero, h, map_zero, zero_sub, neg_neg]

/-- **Cycles in cosets bound in cosets**, in degrees one and two. -/
theorem exists_sbdry_eq_of_mem_cosetSimplices (hq : q < 2)
    {z : SChain (SpecialLinearGroup (Fin n) ℂ) (q + 1)} (hz : z ∈ cosetSimplices n (q + 1))
    (h0 : sbdry _ q z = 0) :
    ∃ c ∈ cosetSimplices n (q + 2), sbdry _ (q + 1) c = z := by
  have hp := sbdry_prismChain (H := contractSimplex) q (c := z) fun σ hσ =>
    ⟨contractSimplex_inl (hz hσ), contractSimplex_doubledFace (hz hσ)⟩
  rw [h0, map_zero, add_zero, moveChain_contractSimplex hz] at hp
  refine ⟨constantChain n (q + 2) (vertexCosets n (q + 1) z) -
      prismChain contractSimplex (q + 1) z,
    Submodule.sub_mem _ (constantChain_mem_cosetSimplices _) (prismChain_mem_cosetSimplices hz),
    ?_⟩
  rw [map_sub, hp, sbdry_constantChain]
  interval_cases q
  · simp [Fin.sum_univ_three]
  · have hm0 := congrArg (sbdry _ 1) hp
    rw [sbdry_sbdry, map_sub, h0, sub_zero, sbdry_constantChain,
      show (∑ i : Fin (1 + 2), (-1 : ℤ) ^ (i : ℕ)) = 1 by simp [Fin.sum_univ_three], one_smul]
      at hm0
    rw [constantChain_injective (hm0.symm.trans (map_zero _).symm)]
    simp

/-- **Two points of `SL(n, ℂ)` are the ends of a singular one-simplex.** -/
theorem exists_edge (a b : SpecialLinearGroup (Fin n) ℂ) :
    ∃ σ : C(Splx 1, SpecialLinearGroup (Fin n) ℂ),
      σ (vertices 1 0) = a ∧ σ (vertices 1 1) = b := by
  suffices h : Joined a b by
    refine ⟨⟨fun t => h.somePath.extend (t.1 1), h.somePath.continuous_extend.comp
      ((continuous_apply 1).comp continuous_subtype_val)⟩, ?_, ?_⟩ <;>
    simp [vertices]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim a b]
  -- the line through the two matrices, away from the roots of its determinant
  let M : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => (1 - z) • a.1 + z • b.1
  let p : Polynomial ℂ := Matrix.det (Matrix.of fun i j =>
    Polynomial.C (a.1 i j) + Polynomial.X * Polynomial.C (b.1 i j - a.1 i j))
  have hp : ∀ z, p.eval z = (M z).det := fun z => by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp [M]
    ring
  have hfin : ({z | (M z).det = 0} : Set ℂ).Finite := by
    have h0 : p ≠ 0 := fun h => by simpa [h, M, a.2] using hp 0
    exact (Polynomial.finite_setOfPred_isRoot h0).subset fun z hz => (hp z).trans hz
  obtain ⟨γ, hγ⟩ := (hfin.countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).joinedIn 0
    (show (M 0).det ≠ 0 by simp [M, a.2]) 1 (show (M 1).det ≠ 0 by simp [M, b.2])
  let i₀ : Fin n := ⟨0, hn⟩
  let N : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z =>
    Matrix.updateRow (M z) i₀ ((M z).det⁻¹ • M z i₀)
  have hN : ∀ t, (N (γ t)).det = 1 := fun t => by
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, inv_mul_cancel₀ (hγ t)]
  have hMc : Continuous fun t => M (γ t) := by fun_prop
  have hNc : Continuous fun t => N (γ t) :=
    hMc.matrix_updateRow i₀ ((hMc.matrix_det.inv₀ hγ).smul
      ((continuous_apply i₀).comp hMc))
  exact ⟨{ toFun := fun t => ⟨N (γ t), hN t⟩
           continuous_toFun := Continuous.subtype_mk hNc _
           source' := Subtype.ext <| by simp [N, M, a.2]
           target' := Subtype.ext <| by simp [N, M, b.2] }⟩

end Ptolemy

end
