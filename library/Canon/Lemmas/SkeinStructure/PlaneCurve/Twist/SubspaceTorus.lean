/-
The Euler characteristic of a set of subspaces invariant under a torus of rank one.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.FixedSubspaces
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceSets

/-!
# Sets of subspaces invariant under a torus

A subspace is also given by the projector that kills it, the complement of the orthogonal
projector onto it.  The two coordinates differ by an affine bijection, so the theorem on fixed
tuples of kernels applies to sets of subspaces, dimension by dimension.  The subspaces fixed by
the scalings are those whose projectors are block diagonal for the weights.

## Main results

* `SkeinStructure.PlaneCurve.subspaceChi_eq_fixed`.
-/

open Set Matrix Module Module.Grassmannian
open SkeinStructure.Constructible
open scoped ComplexOrder

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The scaling of the coordinates by the powers of `t` with exponents `w`. -/
def coordScale (w : ι → ℤ) (t : ℂ) : (ι → ℂ) →ₗ[ℂ] ι → ℂ :=
  LinearMap.pi fun i => t ^ w i • LinearMap.proj i

omit [Fintype ι] [DecidableEq ι] in
/-- The scaling, coordinate by coordinate. -/
theorem coordScale_apply (w : ι → ℤ) (t : ℂ) (v : ι → ℂ) (i : ι) :
    coordScale w t v i = t ^ w i * v i := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- A scaled vector lies in the scaled subspace exactly when the vector lies in the subspace. -/
theorem mem_map_coordScale (w : ι → ℤ) {t : ℂ} (ht : t ≠ 0) (W : Submodule ℂ (ι → ℂ))
    (v : ι → ℂ) : (fun i => t ^ w i * v i) ∈ W.map (coordScale w t) ↔ v ∈ W := by
  refine ⟨fun ⟨u, hu, h⟩ => ?_, fun h => ⟨v, h, rfl⟩⟩
  have h' : v = u := funext fun i => (mul_left_cancel₀ (zpow_ne_zero _ ht) (congrFun h i)).symm
  exact h' ▸ hu

/-- A subspace is fixed exactly when its projector is block diagonal for the weights. -/
theorem map_coordScale_eq_self_iff (w : ι → ℤ) (W : Submodule ℂ (ι → ℂ)) :
    (∀ t : ℂ, t ≠ 0 → W.map (coordScale w t) = W) ↔
      ∀ a b, w a ≠ w b → toMatrix (subspaceCoord W) a b = 0 := by
  set P := toMatrix (subspaceCoord W) with hP
  have hfix := toMatrix_subspaceCoord_mulVec_eq_self_iff W
  constructor
  · intro h a b hab
    set D : Matrix ι ι ℂ := Matrix.diagonal fun i => (2 : ℂ) ^ w i with hDdef
    have hD : Dᴴ = D := by
      simp [D, Matrix.diagonal_conjTranspose, Pi.star_def, star_zpow₀]
    have h1 : P * D * P = D * P := Matrix.toLin'.injective <| LinearMap.ext fun v => by
      simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
      have hv : P *ᵥ v ∈ W := (hfix _).1 (by
        rw [mulVec_mulVec, toMatrix_subspaceCoord_mul_self])
      refine (hfix _).2 ?_
      rw [show D *ᵥ (P *ᵥ v) = coordScale w 2 (P *ᵥ v) from
        funext fun i => by simp [D, mulVec_diagonal, coordScale_apply]]
      exact h 2 two_ne_zero ▸ Submodule.mem_map_of_mem hv
    have h2 : P * D * P = P * D := by
      have := congrArg conjTranspose h1
      rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hD,
        conjTranspose_toMatrix_subspaceCoord, ← Matrix.mul_assoc] at this
    have h3 := congrFun (congrFun (h1.symm.trans h2) a) b
    rw [hDdef, diagonal_mul, mul_diagonal] at h3
    have hne : (2 : ℂ) ^ w a ≠ 2 ^ w b := fun h' => hab (by
      have h'' := congrArg norm h'
      rwa [norm_zpow, norm_zpow, Complex.norm_two,
        zpow_right_inj₀ (by norm_num) (by norm_num)] at h'')
    have h4 : ((2 : ℂ) ^ w a - 2 ^ w b) * P a b = 0 := by linear_combination h3
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hne)
  · intro h t ht
    have hle : ∀ t : ℂ, t ≠ 0 → W.map (coordScale w t) ≤ W := by
      rintro t ht _ ⟨v, hv, rfl⟩
      refine (hfix _).1 (funext fun a => ?_)
      rw [coordScale_apply, ← congrFun ((hfix v).2 hv) a]
      simp only [mulVec, dotProduct, coordScale_apply, Finset.mul_sum, ← hP]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : w a = w b
      · rw [hab]; ring
      · simp [h a b hab]
    refine le_antisymm (hle t ht) fun v hv => ?_
    refine ⟨coordScale w t⁻¹ v, hle t⁻¹ (inv_ne_zero ht) ⟨v, hv, rfl⟩, funext fun i => ?_⟩
    simp [coordScale_apply, zpow_ne_zero _ ht]

variable {n : ℕ}

/-- The coordinates of the complementary projector in an enumeration of the coordinates. -/
def complCoord (e : ι ≃ Fin n) (x : ι × ι × Bool → ℝ) : Unit × Fin n × Fin n × Bool → ℝ :=
  fun q => matrixCoord (1 : Matrix (Fin n) (Fin n) ℂ) q.2 -
    x (e.symm q.2.1, e.symm q.2.2.1, q.2.2.2)

/-- The inverse of `complCoord`. -/
def ofComplCoord (e : ι ≃ Fin n) (y : Unit × Fin n × Fin n × Bool → ℝ) : ι × ι × Bool → ℝ :=
  fun t => matrixCoord (1 : Matrix (Fin n) (Fin n) ℂ) (e t.1, e t.2.1, t.2.2) -
    y ((), e t.1, e t.2.1, t.2.2)

variable (e : ι ≃ Fin n)

omit [Fintype ι] [DecidableEq ι] in
/-- `ofComplCoord` is left inverse to `complCoord`. -/
theorem ofComplCoord_complCoord (x : ι × ι × Bool → ℝ) : ofComplCoord e (complCoord e x) = x := by
  funext t
  simp [ofComplCoord, complCoord]

omit [Fintype ι] [DecidableEq ι] in
/-- `ofComplCoord` is right inverse to `complCoord`. -/
theorem complCoord_ofComplCoord (y : Unit × Fin n × Fin n × Bool → ℝ) :
    complCoord e (ofComplCoord e y) = y := by
  funext q
  simp [ofComplCoord, complCoord]

omit [Fintype ι] in
/-- The matrix with the complementary coordinates is that of the complementary projector. -/
theorem toMatrix_complCoord (x : ι × ι × Bool → ℝ) :
    toMatrix (fun s => complCoord e x ((), s)) = (1 - toMatrix x).submatrix e.symm e.symm := by
  ext a b
  rw [submatrix_apply, Matrix.sub_apply, Matrix.one_apply]
  apply Complex.ext <;>
    by_cases hab : a = b <;> simp [toMatrix, complCoord, matrixCoord, Matrix.one_apply, hab]

omit [DecidableEq ι] in
/-- The change of coordinates keeps constructibility and the Euler characteristic. -/
theorem chi_image_complCoord {A : Set (ι × ι × Bool → ℝ)} (hA : IsConstructible A) :
    IsConstructible (complCoord e '' A) ∧ chi (complCoord e '' A) = chi A := by
  have hf : ∀ X, IsRegularOn (complCoord e) X := fun X => isRegularOn_of_polynomial
    (fun q => MvPolynomial.C (matrixCoord (1 : Matrix (Fin n) (Fin n) ℂ) q.2) -
      MvPolynomial.X (e.symm q.2.1, e.symm q.2.2.1, q.2.2.2)) fun x _ q => by simp [complCoord]
  have hg : ∀ X, IsRegularOn (ofComplCoord e) X := fun X => isRegularOn_of_polynomial
    (fun t => MvPolynomial.C (matrixCoord (1 : Matrix (Fin n) (Fin n) ℂ)
      (e t.1, e t.2.1, t.2.2)) - MvPolynomial.X ((), e t.1, e t.2.1, t.2.2))
    fun y _ t => by simp [ofComplCoord]
  have hc : IsConstructible (complCoord e '' A) := by
    have := (hg univ).isConstructible_preimage isConstructible_univ hA
    rwa [univ_inter, ← image_eq_preimage_of_inverse (ofComplCoord_complCoord e)
      (complCoord_ofComplCoord e)] at this
  exact ⟨hc, (chi_eq_of_bijOn hA hc _ _ (hf A) (hg _)
    ⟨fun x _ => ofComplCoord_complCoord e x, fun y _ => complCoord_ofComplCoord e y⟩
    (mapsTo_image _ A) fun y ⟨x, hx, h⟩ => h ▸ (ofComplCoord_complCoord e x).symm ▸ hx).symm⟩

/-- **Fixed subspaces of a torus.**  A constructible set of subspaces invariant under the scaling
of the coordinates with weights `w` has the Euler characteristic of its fixed subspaces. -/
theorem subspaceChi_eq_fixed (w : ι → ℤ) {S : Set (Submodule ℂ (ι → ℂ))}
    (hS : IsConstructible (subspaceCoord '' S))
    (hinv : ∀ t : ℂ, t ≠ 0 → ∀ W ∈ S,
      W.map (LinearMap.pi fun i => t ^ w i • LinearMap.proj i) ∈ S) :
    subspaceChi S = subspaceChi {W ∈ S | ∀ t : ℂ, t ≠ 0 →
      W.map (LinearMap.pi fun i => t ^ w i • LinearMap.proj i) = W} := by
  classical
  change subspaceChi S = subspaceChi {W ∈ S | ∀ t : ℂ, t ≠ 0 → W.map (coordScale w t) = W}
  set n := Fintype.card ι with hn
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let w' : Fin n → ℤ := w ∘ e.symm
  set Y := complCoord e '' (subspaceCoord '' S) with hY
  set B := {y : Unit × Fin n × Fin n × Bool → ℝ |
    ∀ k a b, w' a ≠ w' b → toMatrix (fun s => y (k, s)) a b = 0} with hB
  obtain ⟨hYc, hYchi⟩ := chi_image_complCoord e hS
  -- the part of a given dimension
  let T : ℕ → Set (Unit × Fin n × Fin n × Bool → ℝ) := fun d => Y ∩ tupleSet n fun _ => d
  have htuple : ∀ d, IsConstructible (tupleSet (κ := Unit) n fun _ => d) := fun d => by
    rw [show (tupleSet (κ := Unit) n fun _ => d) =
        {x | (x ∘ fun s => ((), s)) ∈ grassmannianSet n d} by
      ext x
      exact ⟨fun h => h (), fun h _ => h⟩]
    exact (isAlgebraic_grassmannianSet n d).isConstructible.preimage_coordMap _
  have hTc : ∀ d, IsConstructible (T d) := fun d => hYc.inter (htuple d)
  have hkill : ∀ W v, toMatrix (fun s => complCoord e (subspaceCoord W) ((), s)) *ᵥ v = 0 ↔
      v ∘ e ∈ W := fun W v => by
    rw [toMatrix_complCoord, ← toMatrix_subspaceCoord_mulVec_eq_self_iff W,
      submatrix_mulVec_equiv, Equiv.symm_symm, sub_mulVec, one_mulVec]
    constructor
    · intro h
      funext i
      have := congrFun h (e i)
      simp only [Pi.sub_apply, Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] at this
      exact (sub_eq_zero.1 this).symm
    · intro h
      funext a
      simp [h]
  have hproj : ∀ W, (toMatrix fun s => complCoord e (subspaceCoord W) ((), s)) *
        (toMatrix fun s => complCoord e (subspaceCoord W) ((), s)) =
        (toMatrix fun s => complCoord e (subspaceCoord W) ((), s)) ∧
      (toMatrix fun s => complCoord e (subspaceCoord W) ((), s))ᴴ =
        toMatrix fun s => complCoord e (subspaceCoord W) ((), s) := fun W => by
    rw [toMatrix_complCoord, submatrix_mul_equiv, conjTranspose_submatrix, conjTranspose_sub,
      conjTranspose_one, conjTranspose_toMatrix_subspaceCoord, sub_mul, one_mul, mul_sub, mul_one,
      toMatrix_subspaceCoord_mul_self, sub_self, sub_zero]
    exact ⟨rfl, rfl⟩
  have hinvY : ∀ d, ∀ t : ℂ, t ≠ 0 → ∀ x ∈ T d, ∀ y ∈ tupleSet n fun _ => d,
      (∀ (k : Unit) (v : Fin n → ℂ),
        toMatrix (fun s => y (k, s)) *ᵥ (fun i => t ^ w' i * v i) = 0 ↔
          toMatrix (fun s => x (k, s)) *ᵥ v = 0) → y ∈ T d := by
    rintro d t ht _ ⟨⟨_, ⟨W, hW, rfl⟩, rfl⟩, -⟩ y hy hker
    refine ⟨⟨_, ⟨_, hinv t ht W hW, rfl⟩, ?_⟩, hy⟩
    have h := eq_of_forall_mulVec_eq_zero_iff (hproj (W.map (coordScale w t))).1
      (hproj (W.map (coordScale w t))).2 (hy ()).1 (hy ()).2.1 fun u => by
        obtain ⟨v, rfl⟩ : ∃ v, u = fun i => t ^ w' i * v i := ⟨fun i => (t ^ w' i)⁻¹ * u i,
          funext fun i => (mul_inv_cancel_left₀ (zpow_ne_zero _ ht) _).symm⟩
        rw [hker (), hkill, hkill]
        rw [show (fun i => t ^ w' i * v i) ∘ e = fun i => t ^ w i * (v ∘ e) i by
          funext i; simp [w']]
        exact mem_map_coordScale w ht W (v ∘ e)
    funext ⟨k, s⟩
    have h' := congrFun (congrArg matrixCoord h) s
    rwa [matrixCoord_toMatrix, matrixCoord_toMatrix] at h'
  have hBc : IsConstructible B := isConstructible_setOf_blockDiagonal w'
  have hU : Y = ⋃ d ∈ Finset.range (n + 1), T d := by
    ext y
    simp only [mem_iUnion, exists_prop, T, mem_inter_iff]
    refine ⟨fun hy => ?_, fun ⟨_, _, h, _⟩ => h⟩
    obtain ⟨_, ⟨W, hW, rfl⟩, rfl⟩ := hy
    have hle : finrank ℂ W ≤ n := (Submodule.finrank_le _).trans_eq
      (finrank_fintype_fun_eq_card ℂ)
    refine ⟨n - finrank ℂ W, Finset.mem_range.2 (by omega), ⟨_, ⟨W, hW, rfl⟩, rfl⟩,
      fun _ => ⟨(hproj W).1, (hproj W).2, ?_⟩⟩
    rw [toMatrix_complCoord, Matrix.trace]
    refine (Equiv.sum_comp e.symm fun i => diag (1 - toMatrix (subspaceCoord W)) i).trans ?_
    rw [← Matrix.trace, trace_sub, trace_one, trace_toMatrix_subspaceCoord, Nat.cast_sub hle]
  have hd : ∀ A : Set (Unit × Fin n × Fin n × Bool → ℝ),
      ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint fun d => T d ∩ A :=
    fun A d _ d' _ hne => Set.disjoint_left.2 fun y hy hy' => hne (by
      exact_mod_cast (hy.1.2 ()).2.2.symm.trans (hy'.1.2 ()).2.2)
  have hmain : chi Y = chi (Y ∩ B) := by
    have h1 : Y ∩ B = ⋃ d ∈ Finset.range (n + 1), T d ∩ B := by
      conv_lhs => rw [hU, iUnion₂_inter]
    rw [h1, chi_iUnion_finset _ (fun d _ => (hTc d).inter hBc) (hd B)]
    conv_lhs => rw [hU]
    rw [chi_iUnion_finset _ (fun d _ => hTc d) (by simpa using hd univ)]
    exact Finset.sum_congr rfl fun d _ =>
      chi_eq_chi_fixed_tuples w' (hTc d) inter_subset_right (hinvY d)
  have hblock : complCoord e '' (subspaceCoord ''
      {W ∈ S | ∀ t : ℂ, t ≠ 0 → W.map (coordScale w t) = W}) = Y ∩ B := by
    have key : ∀ W, complCoord e (subspaceCoord W) ∈ B ↔
        ∀ t : ℂ, t ≠ 0 → W.map (coordScale w t) = W := fun W => by
      rw [map_coordScale_eq_self_iff, hB, mem_ofPred_eq]
      simp only [toMatrix_complCoord, submatrix_apply, Matrix.sub_apply, w', Function.comp_apply]
      constructor
      · intro h a b hab
        have := h () (e a) (e b) (by simpa using hab)
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Matrix.one_apply_ne (ne_of_apply_ne w hab), zero_sub, neg_eq_zero] at this
        exact this
      · intro h k a b hab
        simp [h _ _ hab, Matrix.one_apply_ne (ne_of_apply_ne w hab)]
    ext y
    constructor
    · rintro ⟨_, ⟨W, ⟨hW, h⟩, rfl⟩, rfl⟩
      exact ⟨mem_image_of_mem _ (mem_image_of_mem _ hW), (key W).2 h⟩
    · rintro ⟨⟨_, ⟨W, hW, rfl⟩, rfl⟩, h⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hW, (key W).1 h⟩)
  have hfixc : IsConstructible (subspaceCoord ''
      {W ∈ S | ∀ t : ℂ, t ≠ 0 → W.map (coordScale w t) = W}) := by
    have h := IsRegularOn.isConstructible_preimage (f := complCoord e)
      (X := (univ : Set (ι × ι × Bool → ℝ))) (isRegularOn_of_polynomial
        (fun q => MvPolynomial.C (matrixCoord (1 : Matrix (Fin n) (Fin n) ℂ) q.2) -
          MvPolynomial.X (e.symm q.2.1, e.symm q.2.2.1, q.2.2.2))
        fun x _ q => by simp [complCoord]) isConstructible_univ (hYc.inter hBc)
    rwa [← hblock, preimage_image_eq _ (Function.LeftInverse.injective
      (ofComplCoord_complCoord e)), univ_inter] at h
  rw [subspaceChi, subspaceChi, ← hYchi, ← (chi_image_complCoord e hfixc).2, hblock]
  exact hmain

end SkeinStructure.PlaneCurve

end
