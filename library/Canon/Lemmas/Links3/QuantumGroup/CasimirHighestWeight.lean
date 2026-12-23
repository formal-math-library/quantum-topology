/-
The value of the quadratic Casimir element on the highest weight vectors.
-/
import Canon.Lemmas.DrinfeldCategory.Standard
import Canon.Lemmas.Links3.QuantumGroup.ReductiveLieAlgebraWeights
import Canon.Lemmas.QuantumInvariant.WeightForm
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Trace

/-!
# The Casimir element on highest weight vectors

A nondegenerate invariant symmetric form `κ` on the Lie algebra `𝔤` of a root datum has the
quadratic Casimir element `∑ x_a x^a`, the sum over a basis and its dual basis.  It commutes with
`𝔤` in every representation and multiplies the highest weight vectors of weight `μ` by
`(μ, μ + 2ρ)`.

The parts of the grading by height whose degrees do not cancel are orthogonal.  On a highest weight
vector only the terms in the Cartan subalgebra and the commutators `[x_a, x^a]` with `x_a` of
positive degree are left; the form of their sum with a member `t` of the Cartan subalgebra is the
trace of `ad t` on the part of positive degree, which is the value of `2ρ` on `t`.

## Main results

* `Published3.ReductiveLie.trace_cartan`: the traces of the Cartan subalgebra on the part of
  positive degree are the values of the sum of the positive roots.
* `Published3.ReductiveLie.commute_casimirTensor`: the Casimir element is central.
* `Published3.ReductiveLie.casimirTensor_apply_highest`: its value on highest weight vectors.
-/

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.lieAlgebra Module

namespace Published3.ReductiveLie

section Graded

variable {k L ι : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  {d : L}

variable (b : Basis ι k L) {n : ι → ℤ} (hn : ∀ i, ⁅d, b i⁆ = (n i : k) • b i)
include hn

/-- The coordinates of a homogeneous element are zero in the other degrees. -/
theorem repr_eq_zero_of_degree {m : ℤ} {x : L} (hx : ⁅d, x⁆ = (m : k) • x) {i : ι} (hi : n i ≠ m) :
    b.repr x i = 0 := by
  have h : b.coord i ∘ₗ LieAlgebra.ad k L d = (n i : k) • b.coord i := by
    refine b.ext fun j => ?_
    rw [LinearMap.comp_apply, LieAlgebra.ad_apply, hn, map_smul, LinearMap.smul_apply,
      Basis.coord_apply, b.repr_self]
    by_cases hij : j = i
    · rw [hij]
    · simp [Finsupp.single_eq_of_ne' hij]
  have h1 := LinearMap.congr_fun h x
  rw [LinearMap.comp_apply, LieAlgebra.ad_apply, hx, map_smul, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul, ← sub_eq_zero, ← sub_mul, ← Int.cast_sub] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hi)))

omit hn in
variable (n) in
/-- The projection onto the part of positive degree along the other parts. -/
noncomputable def positiveProj : Module.End k L :=
  b.constr k fun i => if 0 < n i then b i else 0

/-- The projection fixes the homogeneous elements of positive degree and kills the others. -/
theorem positiveProj_apply {m : ℤ} {x : L} (hx : ⁅d, x⁆ = (m : k) • x) :
    positiveProj b n x = if 0 < m then x else 0 := by
  rw [positiveProj, Basis.constr_apply]
  have h (i : ι) : b.repr x i • (if 0 < n i then b i else 0) =
      b.repr x i • (if 0 < m then b i else 0) := by
    by_cases hi : n i = m
    · rw [hi]
    · rw [repr_eq_zero_of_degree b hn hx hi, zero_smul, zero_smul]
  rw [Finsupp.sum, Finset.sum_congr rfl fun i _ => h i]
  split_ifs
  · exact b.linearCombination_repr x
  · simp

/-- The trace of an adjoint action on the part of positive degree. -/
theorem trace_ad_mul_positiveProj [Fintype ι] (t : L) :
    LinearMap.trace k L (LieAlgebra.ad k L t * positiveProj b n) =
      ∑ i with 0 < n i, b.repr ⁅t, b i⁆ i := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.End.mul_apply, positiveProj_apply b hn
    (hn i)]
  split_ifs <;> simp

end Graded

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type*} [Field k] [CharZero k]
  {κ : LinearMap.BilinForm k (G.lieAlgebra k)} {d : G.lieAlgebra k}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The trace of a simple coroot on the part of positive degree is `2`. -/
theorem trace_coroot (hi : κ.lieInvariant (G.lieAlgebra k)) (hs : κ.IsSymm)
    (hd : d ∈ Submodule.span k (Set.range (h G k))) (hde : ∀ i, ⁅d, e G k i⁆ = e G k i)
    (hdf : ∀ i, ⁅d, f G k i⁆ = -f G k i) {ι : Type*} (b : Basis ι k (G.lieAlgebra k)) {n : ι → ℤ}
    (hn : ∀ i, ⁅d, b i⁆ = (n i : k) • b i) {i : I} (hef : κ (e G k i) (f G k i) ≠ 0) :
    LinearMap.trace k _ (LieAlgebra.ad k _ (h G k (G.coroot i)) * positiveProj b n) = 2 := by
  classical
  have key : LieAlgebra.ad k _ (e G k i) * ⁅LieAlgebra.ad k _ (f G k i), positiveProj b n⁆ =
      ((2 / κ (e G k i) (f G k i)) • κ (f G k i)).smulRight (e G k i) := by
    have h1 : ∀ x ∈ Submodule.span k (Set.range (e G k)), ⁅e G k i, ⁅f G k i, x⁆⁆ =
        ((2 / κ (e G k i) (f G k i)) * κ (f G k i) x) • e G k i := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        by_cases hij : j = i
        · rw [hij, ← lie_skew (f G k i), lie_e_f, lie_neg, ← lie_skew (e G k i), neg_neg, lie_h_e,
            G.coroot_root, G.cartan.cartan_diag, hs.eq (f G k i), div_mul_cancel₀ _ hef,
            Int.cast_ofNat]
        · have h0 := hi (e G k j) (f G k i) d
          rw [lie_e_f_of_ne G k hij, map_zero, LinearMap.zero_apply, ← lie_skew, hde, map_neg,
            neg_neg] at h0
          rw [← lie_skew (f G k i), lie_e_f_of_ne G k hij, neg_zero, lie_zero, ← h0, mul_zero,
            zero_smul]
      | zero => simp
      | add x y _ _ hx hy => rw [lie_add, lie_add, hx, hy, map_add, mul_add, add_smul]
      | smul c x _ hx => rw [lie_smul, lie_smul, hx, map_smul, smul_eq_mul, smul_smul,
          mul_left_comm]
    refine b.ext fun j => ?_
    have hf : ⁅d, ⁅f G k i, b j⁆⁆ = ((n j - 1 : ℤ) : k) • ⁅f G k i, b j⁆ := by
      rw [leibniz_lie, hdf, hn, neg_lie, lie_smul, Int.cast_sub, Int.cast_one, sub_smul, one_smul]
      abel
    rw [Module.End.mul_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, positiveProj_apply b hn (hn j), positiveProj_apply b hn hf,
      LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hj : n j = 1
    · have hb : b j ∈ Submodule.span k (Set.range (e G k)) := by
        rw [← degreePart_one (g' := f G k) (h := h G k), ← eigenspace_gradingElement hd hde hdf,
          End.mem_eigenspace_iff, LieAlgebra.ad_apply, hn, hj]
      simpa [hj] using h1 _ hb
    · rw [form_eq_zero_of_degree hi (m := -1) (n := n j) (by omega) (by simp [hdf]) (hn j),
        mul_zero,
        zero_smul]
      by_cases h2 : 0 < n j
      · rw [if_pos h2, if_pos (by omega), sub_self, lie_zero]
      · rw [if_neg h2, if_neg (by omega), lie_zero, sub_zero, lie_zero]
  rw [← lie_e_f, LieHom.map_lie, LinearMap.trace_lie_mul_eq, key, LinearMap.trace_smulRight,
    LinearMap.smul_apply, hs.eq (f G k i), smul_eq_mul, div_mul_cancel₀ _ hef]

/-- The Lie algebra of a root datum has a finite basis of eigenvectors of a grading element. -/
theorem exists_homogeneous_basis (hd : d ∈ Submodule.span k (Set.range (h G k)))
    (hde : ∀ i, ⁅d, e G k i⁆ = e G k i) (hdf : ∀ i, ⁅d, f G k i⁆ = -f G k i) :
    ∃ (m : ℕ) (b : Basis (Fin m) k (G.lieAlgebra k)) (n : Fin m → ℤ),
      ∀ i, ⁅d, b i⁆ = (n i : k) • b i := by
  classical
  let V (n : ℤ) := End.eigenspace (LieAlgebra.ad k (G.lieAlgebra k) d) (n : k)
  have hV : DirectSum.IsInternal V :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top V).2
    ⟨(End.eigenspaces_iSupIndep (LieAlgebra.ad k (G.lieAlgebra k) d)).comp Int.cast_injective, by
      rw [← iSup_degreePart (sup_triangular_eq_top G k)]
      exact iSup_congr (eigenspace_gradingElement hd hde hdf)⟩
  let b := hV.collectedBasis fun n => Basis.ofVectorSpace k (V n)
  have := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite (Σ n, Basis.ofVectorSpaceIndex k (V n))
  let σ := Fintype.equivFin (Σ n, Basis.ofVectorSpaceIndex k (V n))
  refine ⟨_, b.reindex σ, fun i => (σ.symm i).1, fun i => ?_⟩
  rw [b.reindex_apply]
  exact End.mem_eigenspace_iff.1 (hV.collectedBasis_mem _ (σ.symm i))

section TwoRho

variable {r : G.lieAlgebra k} (hr : r ∈ Submodule.span k (Set.range (h G k))) {β : I → ℤ}
  (hrβ : ∀ ν : Λ →+ ℤ, κ r (h G k ν) = (ν (∑ i, β i • G.root i) : k))
  (hβ : ∀ j, ∑ i, β i * G.cartan.cartan j i = 2)
include hrβ hβ

omit hβ in
/-- A combination of simple roots takes on a member of the Cartan subalgebra the value given by the
eigenvalues on the `e i`. -/
theorem exists_root_value_form {z : G.lieAlgebra k} (hz : z ∈ Submodule.span k
    (Set.range (h G k))) :
    ∃ x : I → k, (∀ i, ⁅z, e G k i⁆ = x i • e G k i) ∧ κ r z = ∑ i, (β i : k) * x i := by
  induction hz using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨μ, rfl⟩ := ht
    exact ⟨fun i => μ (G.root i), fun i => lie_h_e G k μ i, by rw [hrβ]; simp⟩
  | zero => exact ⟨0, fun i => by simp, by simp⟩
  | add t u _ _ ht hu =>
    obtain ⟨x, hx, hx'⟩ := ht
    obtain ⟨y, hy, hy'⟩ := hu
    exact ⟨x + y, fun i => by rw [add_lie, hx, hy, Pi.add_apply, add_smul],
      by simp [hx', hy', mul_add, Finset.sum_add_distrib]⟩
  | smul c t _ ht =>
    obtain ⟨x, hx, hx'⟩ := ht
    exact ⟨c • x, fun i => by rw [smul_lie, hx, Pi.smul_apply, smul_assoc],
      by simp [hx', Finset.mul_sum, mul_left_comm]⟩

/-- The value of the sum of the positive roots on a simple coroot is `2`. -/
theorem form_coroot_eq_two (j : I) : κ r (h G k (G.coroot j)) = 2 := by
  rw [hrβ, map_sum, ← Int.cast_ofNat, ← hβ j]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, G.coroot_root, smul_eq_mul]

include hr in
/-- An invariant form with a dual of the sum of the positive roots is not zero on `(e i, f i)`. -/
theorem form_e_f_ne_zero (hi : κ.lieInvariant (G.lieAlgebra k)) (hs : κ.IsSymm) (i : I) :
    κ (e G k i) (f G k i) ≠ 0 := fun h0 => by
  obtain ⟨x, hx⟩ := exists_root_value hr
  have h1 := hi (e G k i) (f G k i) r
  rw [lie_e_f, hs.eq, form_coroot_eq_two hrβ hβ, ← lie_skew, (hx i).1, map_neg, map_smul,
    hs.eq (f G k i), h0,
    smul_zero, neg_zero, neg_zero] at h1
  exact two_ne_zero h1

include hr in
/-- **The sum of the positive roots.** The trace of a member of the Cartan subalgebra on the part of
positive degree is the value of the sum of the positive roots. -/
theorem trace_cartan (hi : κ.lieInvariant (G.lieAlgebra k)) (hs : κ.IsSymm)
    (hd : d ∈ Submodule.span k (Set.range (h G k))) (hde : ∀ i, ⁅d, e G k i⁆ = e G k i)
    (hdf : ∀ i, ⁅d, f G k i⁆ = -f G k i) {ι : Type*} (b : Basis ι k (G.lieAlgebra k)) {n : ι → ℤ}
    (hn : ∀ i, ⁅d, b i⁆ = (n i : k) • b i) {t : G.lieAlgebra k}
    (ht : t ∈ Submodule.span k (Set.range (h G k))) :
    LinearMap.trace k _ (LieAlgebra.ad k _ t * positiveProj b n) = κ r t := by
  have hef := form_e_f_ne_zero hr hrβ hβ hi hs
  obtain ⟨c, hc⟩ := exists_central_split ht
  have hsum : ∑ j, c j • h G k (G.coroot j) ∈ Submodule.span k (Set.range (h G k)) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨x, hx, hx'⟩ := exists_root_value_form hrβ (sub_mem ht hsum)
  have hx0 : x = 0 := funext fun i => by
    have h1 := hx i
    rw [hc, eq_comm, smul_eq_zero] at h1
    exact h1.resolve_right fun h0 => hef i (by rw [h0, map_zero, LinearMap.zero_apply])
  have had : LieAlgebra.ad k (G.lieAlgebra k) t = ∑ j, c j • LieAlgebra.ad k _
    (h G k (G.coroot j)) := by
    refine LinearMap.ext fun y => ?_
    have h1 := hc y
    rw [sub_lie, sub_eq_zero] at h1
    rw [LieAlgebra.ad_apply, h1, sum_lie, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => smul_lie _ _ _
  rw [had, Finset.sum_mul, map_sum, ← sub_add_cancel t (∑ j, c j • h G k (G.coroot j)), map_add,
    hx', hx0]
  simp only [smul_mul_assoc, map_smul, map_sum, trace_coroot hi hs hd hde hdf b hn (hef _),
    form_coroot_eq_two hrβ hβ]
  simp

end TwoRho

section Action

open TensorProduct

variable {S M : Type*} [CommRing S] [Algebra k S] [AddCommGroup M] [Module S M]
  {ρ : G.lieAlgebra k →ₛₗ[algebraMap k S] Module.End S M}
  (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
include hρ

/-- **The Casimir element is central.** The action of the quadratic Casimir element of an invariant
form commutes with the Lie algebra. -/
theorem commute_casimirTensor (hi : κ.lieInvariant (G.lieAlgebra k))
    (Φ : G.lieAlgebra k ⊗[k] G.lieAlgebra k →+ Module.End S M)
    (hΦ : ∀ x y, Φ (x ⊗ₜ y) = ρ x * ρ y) (z : G.lieAlgebra k) :
    Commute (Φ (LieAlgebra.casimirTensor κ)) (ρ z) := by
  have h1 (s : G.lieAlgebra k ⊗[k] G.lieAlgebra k) : ρ z * Φ s - Φ s * ρ z = Φ ⁅z, s⁆ := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [TensorProduct.LieModule.lie_tmul_right, map_add, hΦ, hΦ, hΦ, hρ, hρ]
      noncomm_ring
    | add x y hx hy => rw [lie_add, map_add, map_add, ← hx, ← hy, mul_add, add_mul]; abel
  have h2 := h1 (LieAlgebra.casimirTensor κ)
  rw [LieAlgebra.lie_casimirTensor_of_lieInvariant κ hi, map_zero, sub_eq_zero] at h2
  exact h2.symm

variable {v : M} (hv : ∀ i, ρ (e G k i) v = 0)
include hv

/-- The subalgebra generated by the `e i` kills the vectors that the `e i` kill. -/
theorem apply_eq_zero_of_mem_lieSpan {x : G.lieAlgebra k}
    (hx : x ∈ LieSubalgebra.lieSpan k (G.lieAlgebra k) (Set.range (e G k))) : ρ x v = 0 := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hv i
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add y z _ _ hy hz => rw [map_add, LinearMap.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smulₛₗ, LinearMap.smul_apply, hy, smul_zero]
  | lie y z _ _ hy hz =>
    rw [hρ, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hy, hz, map_zero,
      map_zero, sub_zero]

/-- **The Casimir element on a highest weight vector.** The quadratic Casimir element of a
nondegenerate invariant symmetric form multiplies the highest weight vectors of weight `μ` by
`(μ, μ + 2ρ)`, where `(x, y)` is the form on the members `w x` of the Cartan subalgebra that
correspond to the weights. -/
theorem casimirTensor_apply_highest (hκ : κ.Nondegenerate) (hi : κ.lieInvariant (G.lieAlgebra k))
    (hs : κ.IsSymm) {w : Λ →+ G.lieAlgebra k} (hw : ∀ x, w x ∈ Submodule.span k (Set.range (h G k)))
    (hwμ : ∀ (x : Λ) (ν : Λ →+ ℤ), κ (w x) (h G k ν) = (ν x : k)) {μ : Λ}
    (hμ : ∀ ν : Λ →+ ℤ, ρ (h G k ν) v = ((ν μ : ℤ) : S) • v)
    (Φ : G.lieAlgebra k ⊗[k] G.lieAlgebra k →+ M) (hΦ : ∀ x y, Φ (x ⊗ₜ y) = ρ x (ρ y v)) :
    Φ (LieAlgebra.casimirTensor κ) = algebraMap k S
      (κ (w μ) (w (μ + G.cartan.twoRho.sum fun i n => n • G.root i))) • v := by
  classical
  rw [Finsupp.sum_fintype _ _ fun i => zero_smul ℤ (G.root i), map_add]
  set β : I → ℤ := ⇑G.cartan.twoRho
  have hβ (j : I) : ∑ i, β i * G.cartan.cartan j i = 2 := by
    rw [← G.isFiniteType.toWeight_twoRho_apply j, CartanDatum.toWeight_apply]
  set r := w (∑ i, β i • G.root i)
  have hr : r ∈ Submodule.span k (Set.range (h G k)) := hw _
  have hrβ : ∀ ν : Λ →+ ℤ, κ r (h G k ν) = (ν (∑ i, β i • G.root i) : k) := hwμ _
  set t := w μ
  have ht : t ∈ Submodule.span k (Set.range (h G k)) := hw μ
  have htμ : ∀ ν : Λ →+ ℤ, κ t (h G k ν) = (ν μ : k) := hwμ μ
  obtain ⟨d, hd, hde, hdf⟩ := exists_gradingElement G k
  obtain ⟨m, b, n, hn⟩ := exists_homogeneous_basis hd hde hdf
  have hV := eigenspace_gradingElement hd hde hdf
  let b' := κ.dualBasis hκ b
  have hb (i j) : κ (b' i) (b j) = if i = j then 1 else 0 :=
    (LinearMap.BilinForm.apply_dualBasis_left hκ b i j).trans (if_congr eq_comm rfl rfl)
  -- the dual basis is homogeneous of opposite degree
  have hn' (i) : ⁅d, b' i⁆ = ((-n i : ℤ) : k) • b' i := by
    refine (κ.toDual hκ).injective (b.ext fun j => ?_)
    change κ _ _ = κ _ _
    rw [hi, hn, map_smul, map_smul, LinearMap.smul_apply, hb, smul_eq_mul, smul_eq_mul]
    split_ifs with hij
    · simp [hij]
    · simp
  have hzero {x : G.lieAlgebra k} (hx : ⁅d, x⁆ = ((0 : ℤ) : k) • x) :
      x ∈ Submodule.span k (Set.range (h G k)) := by
    rw [← degreePart_zero (g := e G k) (g' := f G k), ← hV]
    exact End.mem_eigenspace_iff.2 hx
  have hpos {l : ℤ} (hl : 0 < l) {x : G.lieAlgebra k} (hx : ⁅d, x⁆ = (l : k) • x) : ρ x v = 0 :=
    apply_eq_zero_of_mem_lieSpan hρ hv
      (degreePart_le_lieSpan hl (hV l ▸ End.mem_eigenspace_iff.2 hx))
  -- the members of the Cartan subalgebra act by the form with `t`
  have hcart {x} (hx : x ∈ Submodule.span k (Set.range (h G k))) :
      ρ x v = algebraMap k S (κ t x) • v := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ν, rfl⟩ := hx
      rw [hμ, htμ, map_intCast]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add, map_add, add_smul]
    | smul c x _ hx => rw [map_smulₛₗ, LinearMap.smul_apply, hx, map_smul, smul_eq_mul, map_mul,
        mul_smul]
  have hterm (i) : Φ (b' i ⊗ₜ b i) = algebraMap k S (κ t (b i) * κ t (b' i) +
      if 0 < -n i then b'.repr ⁅t, b' i⁆ i else 0) • v := by
    rw [hΦ]
    have ht0 : ⁅d, t⁆ = ((0 : ℤ) : k) • t := by
      rw [lie_eq_zero_of_mem_span hd ht, Int.cast_zero, zero_smul]
    rcases lt_trichotomy (n i) 0 with h0 | h0 | h0
    · have h1 := hi (b' i) t (b i)
      rw [← lie_skew, map_neg, LinearMap.neg_apply, neg_inj] at h1
      have h2 : ⁅d, ⁅b' i, b i⁆⁆ = ((0 : ℤ) : k) • ⁅b' i, b i⁆ := by
        rw [leibniz_lie, hn, hn', smul_lie, lie_smul, ← add_smul, ← Int.cast_add, neg_add_cancel]
      have h3 := LinearMap.congr_fun (hρ (b' i) (b i)) v
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hpos (by omega) (hn' i),
        map_zero,
        sub_zero, hcart (hzero h2)] at h3
      rw [if_pos (by omega), form_eq_zero_of_degree hi (by omega) ht0 (hn i), zero_mul, zero_add,
        LinearMap.BilinForm.dualBasis_repr_apply, h1, h3]
    · rw [if_neg (by omega), add_zero, hcart (hzero (by rw [hn, h0])), map_smul,
        hcart (hzero (by rw [hn', h0, neg_zero])), smul_smul, map_mul]
    · rw [if_neg (by omega), form_eq_zero_of_degree hi (by omega) ht0 (hn i), zero_mul, zero_add,
        map_zero, zero_smul, hpos h0 (hn i), map_zero]
  rw [LieAlgebra.casimirTensor_eq_sum_tmul κ (κ.toDual hκ).bijective b b' hb, map_sum,
    Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_smul, ← map_sum, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← trace_ad_mul_positiveProj b' hn',
    trace_cartan hr hrβ hβ hi hs hd hde hdf b' hn' ht, map_add (κ t), hs.eq t r]
  congr 3
  have h1 := congrArg (κ t) (b'.sum_repr t)
  rw [map_sum] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, smul_eq_mul, LinearMap.BilinForm.dualBasis_repr_apply]

end Action

end Published3.ReductiveLie
