/-
Operators on one tensor factor of `ℓ²` of a product.
-/
import Canon.Lemmas.VonNeumann.EllTwoReindex
import Canon.Lemmas.VonNeumann.SpatialTensor.Algebra
import Canon.Lemmas.VonNeumann.Transpose

/-!
# Operators on one factor of a split index set

A bijection `e : P × Q ≃ R` makes `ℓ²(R)` the Hilbert tensor product of `ℓ²(P)` and `ℓ²(Q)`. So
every operator on `ℓ²(P)` gives one on `ℓ²(R)`; these are exactly the operators that commute with
those coming from `ℓ²(Q)`.

## Main definitions

* `VonNeumannAlgebra.EllTwo.entry`: a matrix coefficient.
* `VonNeumannAlgebra.EllTwo.splitting`: the unitary of a bijection `P × Q ≃ R`.
* `VonNeumannAlgebra.EllTwo.amp`: the action on one factor.

## Main results

* `VonNeumannAlgebra.EllTwo.exists_amp_swap_eq`: the commutant of the operators on one factor.
-/

open GroupVonNeumann Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.EllTwo

variable {P Q R : Type}

/-- A matrix coefficient of an operator on `ℓ²(R)`. -/
def entry (T : GroupL2 R →L[ℂ] GroupL2 R) (r s : R) : ℂ := ⟪delta r, T (delta s)⟫_ℂ

/-- Operators with the same matrix coefficients are equal. -/
theorem ext_entry {S T : GroupL2 R →L[ℂ] GroupL2 R} (h : ∀ r s, entry S r s = entry T r s) :
    S = T :=
  ext_delta fun s => lp.ext (funext fun r => by
    rw [← inner_delta_left r (S (delta s)), ← inner_delta_left r (T (delta s))]
    exact h r s)

/-- The basis vectors are total. -/
theorem dense_span_delta : Dense (Submodule.span ℂ (Set.range (delta : R → GroupL2 R)) :
    Set (GroupL2 R)) := fun f => by
  classical
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) f) (Eventually.of_forall fun t => ?_)
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : lp.single 2 i (f i) = f i • delta i := by
    unfold delta
    rw [← lp.single_smul]
    simp
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The coefficients of the unit. -/
theorem entry_one [DecidableEq R] (r s : R) :
    entry (1 : GroupL2 R →L[ℂ] GroupL2 R) r s = if r = s then 1 else 0 :=
  orthonormal_iff_ite.1 orthonormal_delta r s

/-- The coefficients of a multiple. -/
theorem entry_smul (c : ℂ) (T : GroupL2 R →L[ℂ] GroupL2 R) (r s : R) :
    entry (c • T) r s = c * entry T r s :=
  inner_smul_right _ _ c

/-- The coefficients of a product. -/
theorem hasSum_entry_mul (S T : GroupL2 R →L[ℂ] GroupL2 R) (r s : R) :
    HasSum (fun q => entry S r q * entry T q s) (entry (S * T) r s) := by
  have h : entry (S * T) r s = ⟪star S (delta r), T (delta s)⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [h]
  refine (lp.hasSum_inner (𝕜 := ℂ) (star S (delta r)) (T (delta s))).congr_fun fun q => ?_
  have hS : entry S r q = starRingEnd ℂ (star S (delta r) q) := by
    rw [entry, ← inner_delta_left q (star S (delta r)), inner_conj_symm,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [hS, entry, inner_delta_left, RCLike.inner_apply, mul_comm]

/-- The adjoint transposes and conjugates the coefficients. -/
theorem entry_star (T : GroupL2 R →L[ℂ] GroupL2 R) (r s : R) :
    entry (star T) r s = starRingEnd ℂ (entry T s r) := by
  rw [entry, entry, inner_conj_symm, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- The coefficients of a reindexing. -/
theorem lpReindex_delta (σ : R ≃ R) (r : R) : lpReindex σ (delta r) = delta (σ r) := by
  refine lp.ext (funext fun i => ?_)
  show delta r (σ.symm i) = delta (σ r) i
  by_cases h : i = σ r
  · rw [h, σ.symm_apply_apply, delta_apply_self, delta_apply_self]
  · rw [delta_apply_ne h, delta_apply_ne fun h' => h (by rw [← h', σ.apply_symm_apply])]

/-! ### Conjugation -/

/-- Entrywise complex conjugation. -/
def conj (R : Type) : GroupL2 R ≃ₗᵢ⋆[ℂ] GroupL2 R := starₗᵢ ℂ

theorem conj_conj (v : GroupL2 R) : conj R (conj R v) = v := star_star v

theorem conj_apply (v : GroupL2 R) (r : R) : conj R v r = starRingEnd ℂ (v r) := rfl

theorem conj_delta (r : R) : conj R (delta r) = delta r := lp.ext (funext fun i => by
  rw [conj_apply]
  by_cases h : i = r
  · rw [h, delta_apply_self, map_one]
  · rw [delta_apply_ne h, map_zero])

/-- The transpose exchanges the indices. -/
theorem entry_transpose (T : GroupL2 R →L[ℂ] GroupL2 R) (r s : R) :
    entry (transpose (conj R) T) r s = entry T s r := by
  rw [entry, inner_transpose_apply conj_conj, conj_delta, conj_delta]
  rfl

/-! ### The splitting -/

/-- The product of two square-summable families along a bijection is square summable. -/
theorem memℓp_mul (e : P × Q ≃ R) (u : GroupL2 P) (v : GroupL2 Q) :
    Memℓp (fun r => u (e.symm r).1 * v (e.symm r).2) 2 := by
  refine memℓp_gen ?_
  have ha : Summable fun i => ‖u i‖ ^ (2 : ℕ) := by
    simpa using (lp.memℓp u).summable (by norm_num)
  have hb : Summable fun j => ‖v j‖ ^ (2 : ℕ) := by
    simpa using (lp.memℓp v).summable (by norm_num)
  simpa [mul_pow, Function.comp_def] using
    e.symm.summable_iff.2 (ha.mul_of_nonneg hb (fun i => sq_nonneg _) fun j => sq_nonneg _)

/-- The product of two square-summable families along a bijection. -/
def pairing (e : P × Q ≃ R) : GroupL2 P →ₗ[ℂ] GroupL2 Q →ₗ[ℂ] GroupL2 R :=
  LinearMap.mk₂ ℂ (fun u v => ⟨_, memℓp_mul e u v⟩)
    (fun _ _ _ => lp.ext (funext fun _ => add_mul _ _ _))
    (fun _ _ _ => lp.ext (funext fun _ => mul_assoc _ _ _))
    (fun _ _ _ => lp.ext (funext fun _ => mul_add _ _ _))
    (fun _ _ _ => lp.ext (funext fun _ => mul_left_comm _ _ _))

theorem pairing_apply (e : P × Q ≃ R) (u : GroupL2 P) (v : GroupL2 Q) (r : R) :
    pairing e u v r = u (e.symm r).1 * v (e.symm r).2 := rfl

theorem pairing_delta (e : P × Q ≃ R) (p : P) (q : Q) :
    pairing e (delta p) (delta q) = delta (e (p, q)) := lp.ext (funext fun r => by
  rw [pairing_apply]
  by_cases h : r = e (p, q)
  · rw [h, e.symm_apply_apply, delta_apply_self, delta_apply_self, delta_apply_self, mul_one]
  · rw [delta_apply_ne h]
    by_cases hp : (e.symm r).1 = p
    · rw [delta_apply_ne (i := q) fun hq => h (e.symm_apply_eq.1 (Prod.ext hp hq)), mul_zero]
    · rw [delta_apply_ne hp, zero_mul])

theorem inner_pairing (e : P × Q ≃ R) (u u' : GroupL2 P) (v v' : GroupL2 Q) :
    ⟪pairing e u v, pairing e u' v'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪v, v'⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (pairing e u v) (pairing e u' v')
  rw [← e.hasSum_iff] at h
  have hp : ∀ p : P × Q, ⟪pairing e u v (e p), pairing e u' v' (e p)⟫_ℂ =
      ⟪u p.1, u' p.1⟫_ℂ * ⟪v p.2, v' p.2⟫_ℂ := fun p => by
    rw [pairing_apply, pairing_apply, e.symm_apply_apply, RCLike.inner_apply, RCLike.inner_apply,
      RCLike.inner_apply, map_mul]
    ring
  exact h.unique (((lp.hasSum_inner (𝕜 := ℂ) u u').mul (lp.hasSum_inner (𝕜 := ℂ) v v')
    (h.summable.congr hp)).congr_fun hp)

theorem dense_span_pairing (e : P × Q ≃ R) :
    Dense (Submodule.span ℂ (Set.range fun p : GroupL2 P × GroupL2 Q => pairing e p.1 p.2) :
      Set (GroupL2 R)) := by
  refine Dense.mono (Submodule.span_mono (R := ℂ) (s := Set.range (delta : R → GroupL2 R)) ?_)
    dense_span_delta
  rintro _ ⟨r, rfl⟩
  exact ⟨(delta (e.symm r).1, delta (e.symm r).2), by
    simp [pairing_delta]⟩

/-- The unitary of a bijection `P × Q ≃ R`. -/
def splitting (e : P × Q ≃ R) : HilbertTensor (GroupL2 P) (GroupL2 Q) ≃ₗᵢ[ℂ] GroupL2 R :=
  (HilbertTensor.exists_isometryEquiv (pairing e) (inner_pairing e) (dense_span_pairing e)).choose

theorem splitting_tensorVector (e : P × Q ≃ R) (u : GroupL2 P) (v : GroupL2 Q) :
    splitting e (tensorVector u v) = pairing e u v :=
  (HilbertTensor.exists_isometryEquiv (pairing e) (inner_pairing e)
    (dense_span_pairing e)).choose_spec u v

/-! ### The action on one factor -/

/-- The amplification as a homomorphism. -/
def leftHom (P Q : Type) : (GroupL2 P →L[ℂ] GroupL2 P) →⋆ₐ[ℂ]
    (HilbertTensor (GroupL2 P) (GroupL2 Q) →L[ℂ] HilbertTensor (GroupL2 P) (GroupL2 Q)) where
  toFun x := leftAmp x
  map_one' := by rw [HilbertTensor.leftAmp_eq_map, HilbertTensor.map_one]
  map_mul' x y := HilbertTensor.ext fun a b => by simp
  map_zero' := HilbertTensor.ext fun a b => by
    simpa using HilbertTensor.smul_tensorVector (0 : ℂ) a b
  map_add' x y := HilbertTensor.ext fun a b => by simp [HilbertTensor.add_tensorVector]
  commutes' c := HilbertTensor.ext fun a b => by
    simp [Algebra.algebraMap_eq_smul_one, HilbertTensor.smul_tensorVector]
  map_star' x := by
    rw [HilbertTensor.leftAmp_eq_map, HilbertTensor.leftAmp_eq_map, HilbertTensor.star_map,
      star_one]

/-- An operator on the first factor, read on `ℓ²(R)`. -/
def amp (e : P × Q ≃ R) :
    (GroupL2 P →L[ℂ] GroupL2 P) →⋆ₐ[ℂ] (GroupL2 R →L[ℂ] GroupL2 R) :=
  ((splitting e).conjStarAlgEquiv : _ →⋆ₐ[ℂ] _).comp (leftHom P Q)

theorem amp_pairing (e : P × Q ≃ R) (x : GroupL2 P →L[ℂ] GroupL2 P) (u : GroupL2 P)
    (v : GroupL2 Q) : amp e x (pairing e u v) = pairing e (x u) v := by
  show splitting e (leftAmp x ((splitting e).symm (pairing e u v))) = _
  rw [← splitting_tensorVector, LinearIsometryEquiv.symm_apply_apply, leftAmp_tensorVector,
    splitting_tensorVector]

/-- The coefficients of an operator on the first factor. -/
theorem entry_amp [DecidableEq Q] (e : P × Q ≃ R) (x : GroupL2 P →L[ℂ] GroupL2 P) (r s : R) :
    entry (amp e x) r s =
      if (e.symm r).2 = (e.symm s).2 then entry x (e.symm r).1 (e.symm s).1 else 0 := by
  conv_lhs => rw [← e.apply_symm_apply r, ← e.apply_symm_apply s]
  rw [entry, ← pairing_delta, ← pairing_delta, amp_pairing, inner_pairing,
    orthonormal_iff_ite.1 orthonormal_delta]
  split_ifs <;> simp [entry]

theorem norm_amp_le (e : P × Q ≃ R) (x : GroupL2 P →L[ℂ] GroupL2 P) : ‖amp e x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (amp e) x

theorem amp_injective [Nonempty Q] (e : P × Q ≃ R) : Function.Injective (amp e) := fun x y h => by
  classical
  obtain ⟨q⟩ := ‹Nonempty Q›
  refine ext_entry fun p p' => ?_
  have h' := congrArg (fun T => entry T (e (p, q)) (e (p', q))) h
  simpa [entry_amp] using h'

/-- A map with continuous matrix coefficients is normal. -/
theorem isNormalMap_of_entry {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H}
    (f : M.toStarSubalgebra → (GroupL2 R →L[ℂ] GroupL2 R))
    (hbound : ∀ x, ‖f x‖ ≤ ‖(x : H →L[ℂ] H)‖)
    (h : ∀ r s x, Tendsto (fun y => entry (f y) r s) (comap toWOT (𝓝 (toWOT x)))
      (𝓝 (entry (f x) r s))) : IsNormalMap f :=
  isNormalMap_of_dense f hbound dense_span_delta fun x _ => by
    rintro _ ⟨s, rfl⟩ _ ⟨r, rfl⟩
    exact (h r s x).mono_left inf_le_left

/-- The coefficients of the elements of an algebra are continuous. -/
theorem tendsto_entry {M : VonNeumannAlgebra (GroupL2 P)} (p q : P) (x : M.toStarSubalgebra) :
    Tendsto (fun y : M.toStarSubalgebra => entry y.1 p q) (comap toWOT (𝓝 (toWOT x)))
      (𝓝 (entry x.1 p q)) :=
  ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    (tendsto_comap (f := (toWOT : M.toStarSubalgebra → GroupL2 P →WOT[ℂ] GroupL2 P))) _ _

/-- An operator on the first factor depends normally on it. -/
theorem isNormalMap_amp (e : P × Q ≃ R) (M : VonNeumannAlgebra (GroupL2 P)) :
    IsNormalMap fun x : M.toStarSubalgebra => amp e x.1 := by
  classical
  refine isNormalMap_of_entry _ (fun x => norm_amp_le e x.1) fun r s x => ?_
  simp only [entry_amp]
  split_ifs
  exacts [tendsto_entry _ _ x, tendsto_const_nhds]

/-- **The commutant of the operators on one factor** consists of the operators on the other. -/
theorem exists_amp_swap_eq [Nonempty P] (e : P × Q ≃ R) (T : GroupL2 R →L[ℂ] GroupL2 R)
    (hT : ∀ x, amp e x * T = T * amp e x) : ∃ y, amp ((Equiv.prodComm Q P).trans e) y = T := by
  classical
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have hshift : ∀ p p' q q', entry T (e (p, q)) (e (p', q')) =
      if p = p' then entry T (e (p₀, q)) (e (p₀, q')) else 0 := fun p p' q q' => by
    let E : P → P → (GroupL2 P →L[ℂ] GroupL2 P) := fun a b =>
      InnerProductSpace.rankOne ℂ (delta a) (delta b)
    have hE : ∀ a b c d, entry (E a b) c d = if c = a ∧ b = d then 1 else 0 := fun a b c d => by
      simp only [entry, E, InnerProductSpace.rankOne_apply, inner_smul_right,
        orthonormal_iff_ite.1 orthonormal_delta]
      split_ifs <;> simp_all
    have h := congrArg (fun S => entry S (e (p₀, q)) (e (p', q'))) (hT (E p₀ p))
    have hl := (hasSum_entry_mul (amp e (E p₀ p)) T (e (p₀, q)) (e (p', q'))).unique
      (hasSum_single (e (p, q)) fun r hr => mul_eq_zero_of_left ?_ _)
    · have hr := (hasSum_entry_mul T (amp e (E p₀ p)) (e (p₀, q)) (e (p', q'))).unique
        (hasSum_single (e (p₀, q')) fun r hr => mul_eq_zero_of_right _ ?_)
      · rw [hl, hr] at h
        simp [entry_amp, hE] at h
        rw [h]
      · rw [entry_amp, hE, e.symm_apply_apply]
        split_ifs with h1 h2
        · exact absurd (e.symm.injective (by rw [e.symm_apply_apply]; exact Prod.ext h2.1 h1)) hr
        all_goals rfl
    · rw [entry_amp, hE, e.symm_apply_apply]
      split_ifs with h1 h2
      · exact absurd (e.symm.injective (by
          rw [e.symm_apply_apply]; exact Prod.ext h2.2.symm h1.symm)) hr
      all_goals rfl
  let V : GroupL2 Q →L[ℂ] GroupL2 R :=
    (splitting e : _ →L[ℂ] _) ∘L HilbertTensor.tensorCLM (delta p₀)
  have hV : ∀ q, V (delta q) = delta (e (p₀, q)) := fun q => by
    show splitting e (tensorVector (delta p₀) (delta q)) = _
    rw [splitting_tensorVector, pairing_delta]
  refine ⟨ContinuousLinearMap.adjoint V ∘L T ∘L V, ext_entry fun r s => ?_⟩
  obtain ⟨⟨p, q⟩, rfl⟩ := e.surjective r
  obtain ⟨⟨p', q'⟩, rfl⟩ := e.surjective s
  have hy : entry (ContinuousLinearMap.adjoint V ∘L T ∘L V) q q' =
      entry T (e (p₀, q)) (e (p₀, q')) := by
    simp only [entry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hV]
  rw [entry_amp, hshift p p' q q', ← hy]
  simp

end VonNeumannAlgebra.EllTwo
