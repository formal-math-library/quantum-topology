/-
Conjugation invariant functionals on a compact group are determined by irreducible characters.
-/
import Canon.Lemmas.WittenVolume.MatrixAverage
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Irreducible characters separate conjugation invariant functionals

Let `G` be a compact group with a faithful continuous matrix representation.  A continuous
functional on `C(G, ℂ)` that is invariant under conjugation and vanishes on all irreducible
characters is zero: it vanishes on all matrix coefficients by an averaged projection onto
invariant subspaces, and these are dense by the theorem of Stone and Weierstrass.

* `WittenVolume.entryMap hπ i j`: a matrix entry of a representation as a continuous function.
* `WittenVolume.charMap hπ`: a character as a continuous function.
* `WittenVolume.functional_eq_zero_of_charMap`: the statement above.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace WittenVolume

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}

/-- A matrix entry of a continuous representation, as a continuous function. -/
def entryMap {π : G →* Matrix (Fin d) (Fin d) ℂ} (hπ : Continuous π) (i j : Fin d) : C(G, ℂ) :=
  ⟨fun g => π g i j, hπ.matrix_elem i j⟩

/-- The character of a continuous representation, as a continuous function. -/
def charMap {π : G →* Matrix (Fin d) (Fin d) ℂ} (hπ : Continuous π) : C(G, ℂ) :=
  ⟨fun g => (π g).trace, hπ.matrix_trace⟩

/-- The function `g ↦ tr (M π g)` belongs to the continuous functions made from some matrix
representation; the predicate for this. -/
def IsRepresentative (f : C(G, ℂ)) : Prop :=
  ∃ (d : ℕ) (π : G →* Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ),
    Continuous π ∧ ∀ g, f g = (M * π g).trace

/-- A representation indexed by any finite type gives representative functions. -/
theorem IsRepresentative.of_fintype {m : Type*} [Fintype m] [DecidableEq m]
    (π : G →* Matrix m m ℂ) (hπ : Continuous π) (M : Matrix m m ℂ) {f : C(G, ℂ)}
    (hf : ∀ g, f g = (M * π g).trace) : IsRepresentative f := by
  let e := Fintype.equivFin m
  refine ⟨_, (Matrix.reindexAlgEquiv ℂ ℂ e).toMonoidHom.comp π,
    Matrix.reindexAlgEquiv ℂ ℂ e M, hπ.matrix_reindex e e, fun g => ?_⟩
  show f g = (Matrix.reindexAlgEquiv ℂ ℂ e M * Matrix.reindexAlgEquiv ℂ ℂ e (π g)).trace
  rw [← map_mul, hf]
  simp only [Matrix.trace, Matrix.diag, coe_reindexAlgEquiv, reindex_apply, submatrix_apply]
  exact (Equiv.sum_comp e.symm fun i => (M * π g) i i).symm

/-- The representative functions form a star subalgebra. -/
def representativeAlgebra (G : Type*) [Group G] [TopologicalSpace G] :
    StarSubalgebra ℂ C(G, ℂ) where
  carrier := {f | IsRepresentative f}
  mul_mem' := by
    rintro f₁ f₂ ⟨d, π, M, hπ, hf⟩ ⟨e, σ, N, hσ, hg⟩
    refine IsRepresentative.of_fintype
      { toFun := fun g => π g ⊗ₖ σ g
        map_one' := by simp
        map_mul' := fun a b => by simp [Matrix.mul_kronecker_mul] }
      (continuous_matrix fun i j => (hπ.matrix_elem i.1 j.1).mul (hσ.matrix_elem i.2 j.2))
      (M ⊗ₖ N) fun g => ?_
    simp [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, hf, hg]
  add_mem' := by
    rintro f₁ f₂ ⟨d, π, M, hπ, hf⟩ ⟨e, σ, N, hσ, hg⟩
    refine IsRepresentative.of_fintype
      { toFun := fun g => Matrix.fromBlocks (π g) 0 0 (σ g)
        map_one' := by simp
        map_mul' := fun a b => by simp [Matrix.fromBlocks_multiply] }
      (hπ.matrix_fromBlocks continuous_const continuous_const hσ) (Matrix.fromBlocks M 0 0 N)
      fun g => ?_
    simp [Matrix.fromBlocks_multiply, hf, hg, Matrix.trace, Fintype.sum_sum_type]
  algebraMap_mem' c := by
    refine ⟨1, 1, Matrix.diagonal fun _ => c, continuous_const, fun g => ?_⟩
    simp
  star_mem' := by
    rintro f ⟨d, π, M, hπ, hf⟩
    refine ⟨d, (RingHom.mapMatrix (starRingEnd ℂ)).toMonoidHom.comp π, M.map star,
      hπ.matrix_map continuous_star, fun g => ?_⟩
    simp [hf, Matrix.trace, Matrix.mul_apply]

/-- With a faithful continuous representation the representative functions separate points. -/
theorem separatesPoints_representativeAlgebra {m : Type*} [Fintype m] [DecidableEq m]
    (ι : G →* Matrix m m ℂ) (hι : Continuous ι) (hinj : Function.Injective ι) :
    (representativeAlgebra G).toSubalgebra.SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, j, hij⟩ : ∃ i j, ι x i j ≠ ι y i j := by
    by_contra! h
    exact hxy (hinj (Matrix.ext h))
  refine ⟨fun g => ι g i j, ⟨⟨fun g => ι g i j, hι.matrix_elem i j⟩, ?_, rfl⟩, hij⟩
  exact IsRepresentative.of_fintype ι hι (Matrix.single j i 1) fun g => by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]

/-- A linear form on column vectors is the sum of its values on the standard basis times the
coordinates. -/
theorem linearForm_apply_eq_sum (φ : (Fin d → ℂ) →ₗ[ℂ] ℂ) (v : Fin d → ℂ) :
    φ v = ∑ i, φ (Pi.single i 1) * v i := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

section Functional

variable [IsTopologicalGroup G] [CompactSpace G] {π : G →* Matrix (Fin d) (Fin d) ℂ}

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Applying a functional to the coordinates of a curve in a subspace gives a vector of the
subspace. -/
theorem functional_mem_submodule (L : C(G, ℂ) →L[ℂ] ℂ) {W : Submodule ℂ (Fin d → ℂ)}
    (F : Fin d → C(G, ℂ)) (hF : ∀ g, (fun i => F i g) ∈ W) : (fun i => L (F i)) ∈ W := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  have hexp := linearForm_apply_eq_sum φ
  have h0 : ∑ i, φ (Pi.single i 1) • F i = 0 := by
    ext g
    have := (Submodule.mem_dualAnnihilator φ).1 hφ _ (hF g)
    rw [hexp] at this
    simpa using this
  rw [hexp]
  simpa using congrArg L h0

variable (L : C(G, ℂ) →L[ℂ] ℂ)
  (hconj : ∀ (a : G) (f : C(G, ℂ)), L ⟨fun g => f (a * g * a⁻¹), by fun_prop⟩ = L f)
  (hchar : ∀ (k : ℕ) (σ : G →* Matrix (Fin k) (Fin k) ℂ) (h : MatrixIrrep σ),
    L (charMap h.continuous) = 0)

include hconj in
omit [CompactSpace G] in
/-- The matrix of values of an invariant functional on the entries commutes with the
representation. -/
theorem functional_entries_commute (hπ : Continuous π) (a : G) :
    π a * (Matrix.of fun i j => L (entryMap hπ i j)) =
      (Matrix.of fun i j => L (entryMap hπ i j)) * π a := by
  set T := Matrix.of fun i j => L (entryMap hπ i j) with hT
  have key : π a * T * π a⁻¹ = T := by
    ext i j
    have hf : (⟨fun g => entryMap hπ i j (a * g * a⁻¹), by fun_prop⟩ : C(G, ℂ)) =
        ∑ l, ∑ k, (π a i k * π a⁻¹ l j) • entryMap hπ k l := by
      ext g
      simp [entryMap, map_mul, Matrix.mul_apply, Finset.mul_sum, mul_comm, mul_left_comm]
    have := hconj a (entryMap hπ i j)
    rw [hf] at this
    simp only [map_sum, map_smul, smul_eq_mul] at this
    simp only [hT, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  conv_rhs => rw [← key]
  rw [Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

include hconj hchar μ in
/-- An invariant functional that vanishes on the irreducible characters vanishes on all matrix
entries. -/
theorem functional_entries_eq_zero (hπ : Continuous π) (i j : Fin d) :
    L (entryMap hπ i j) = 0 := by
  suffices H : ∀ (n : ℕ) (W : Submodule ℂ (Fin d → ℂ)), Module.finrank ℂ W ≤ n →
      (∀ g, ∀ w ∈ W, π g *ᵥ w ∈ W) →
      ∀ w ∈ W, (Matrix.of fun i j => L (entryMap hπ i j)) *ᵥ w = 0 by
    have := congrFun (H d ⊤ (by simp) (fun _ _ _ => Submodule.mem_top) (Pi.single j 1)
      Submodule.mem_top) i
    simpa using this
  intro n
  induction n with
  | zero =>
    intro W hW _ w hw
    rw [Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hW), Submodule.mem_bot] at hw
    simp [hw]
  | succ n ih =>
    intro W hW hinv w hw
    by_cases hproper : ∃ W₁ : Submodule ℂ (Fin d → ℂ), W₁ < W ∧ W₁ ≠ ⊥ ∧
        ∀ g, ∀ w ∈ W₁, π g *ᵥ w ∈ W₁
    · obtain ⟨W₁, hlt, hne, hinv₁⟩ := hproper
      have hr₁ : Module.finrank ℂ W₁ ≤ n := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      obtain ⟨C, hC⟩ := W₁.exists_isCompl
      set P := LinearMap.toMatrix' (W₁.projection C hC) with hP
      have hPmem : ∀ v, P *ᵥ v ∈ W₁ := fun v => by
        rw [hP, LinearMap.toMatrix'_mulVec]
        exact Submodule.projection_apply_mem hC v
      have hPid : ∀ v ∈ W₁, P *ᵥ v = v := fun v hv => by
        rw [hP, LinearMap.toMatrix'_mulVec]
        exact Submodule.projection_apply_of_mem_left hC hv
      set Q := matrixAvg μ fun a => π a * P * π a⁻¹ with hQ
      have hc : Continuous fun a => π a * P * π a⁻¹ :=
        (hπ.matrix_mul continuous_const).matrix_mul (hπ.comp continuous_inv)
      have hQv : ∀ v, Q *ᵥ v = fun i => ∫ a, ((π a * P * π a⁻¹) *ᵥ v) i ∂μ := fun v => by
        ext i
        simp only [hQ, Matrix.mulVec, dotProduct, matrixAvg_apply]
        rw [integral_finsetSum _ fun k _ => (integrable_entry μ hc i k).mul_const _]
        simp only [integral_mul_const]
      have hQmem : ∀ v, Q *ᵥ v ∈ W₁ := fun v => by
        rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
        intro φ hφ
        have hexp := linearForm_apply_eq_sum φ
        rw [hexp, hQv]
        simp only [← integral_const_mul]
        have hint : ∀ i, Integrable (fun a => ((π a * P * π a⁻¹) *ᵥ v) i) μ := fun i =>
          ((continuous_apply i).comp
            (hc.matrix_mulVec continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        rw [← integral_finsetSum _ fun i _ => (hint i).const_mul _]
        simp only [← hexp]
        have : ∀ a, φ ((π a * P * π a⁻¹) *ᵥ v) = 0 := fun a => by
          rw [← mulVec_mulVec, ← mulVec_mulVec]
          exact (Submodule.mem_dualAnnihilator φ).1 hφ _ (hinv₁ a _ (hPmem _))
        simp [this]
      have hQid : ∀ v ∈ W₁, Q *ᵥ v = v := fun v hv => by
        ext i
        rw [hQv]
        have : ∀ a, (π a * P * π a⁻¹) *ᵥ v = v := fun a => by
          rw [← mulVec_mulVec, ← mulVec_mulVec, hPid _ (hinv₁ _ _ hv), mulVec_mulVec, ← map_mul,
            mul_inv_cancel, map_one, one_mulVec]
        simp [this]
      let W₂ := W ⊓ LinearMap.ker Q.mulVecLin
      have hinv₂ : ∀ g, ∀ v ∈ W₂, π g *ᵥ v ∈ W₂ := by
        intro g v hv
        refine ⟨hinv g v hv.1, ?_⟩
        have h0 : Q *ᵥ v = 0 := hv.2
        show Q *ᵥ (π g *ᵥ v) = 0
        rw [mulVec_mulVec, hQ, ← matrixAvg_intertwines μ hπ hπ P g, ← hQ, ← mulVec_mulVec, h0,
          mulVec_zero]
      have hlt₂ : W₂ < W := by
        refine lt_of_le_of_ne inf_le_left fun heq => hne ?_
        rw [eq_bot_iff]
        intro v hv
        have h0 : Q *ᵥ v = 0 := (heq.symm ▸ hlt.le hv : v ∈ W₂).2
        rwa [hQid v hv] at h0
      have hr₂ : Module.finrank ℂ W₂ ≤ n := by
        have := Submodule.finrank_lt_finrank_of_lt hlt₂
        omega
      have h1 := ih W₁ hr₁ hinv₁ _ (hQmem w)
      have h2 := ih W₂ hr₂ hinv₂ (w - Q *ᵥ w) ⟨W.sub_mem hw (hlt.le (hQmem w)), by
        show Q *ᵥ (w - Q *ᵥ w) = 0
        rw [mulVec_sub, hQid _ (hQmem w), sub_self]⟩
      rw [mulVec_sub, h1, sub_zero] at h2
      exact h2
    · by_cases hbot : W = ⊥
      · rw [hbot, Submodule.mem_bot] at hw
        simp [hw]
      let b := Module.finBasis ℂ W
      let σ : G →* Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
        { toFun := fun g => LinearMap.toMatrix b b
            ((π g).mulVecLin.restrict (fun v hv => hinv g v hv))
          map_one' := by
            rw [← LinearMap.toMatrix_one b]
            congr 1
            ext v
            simp
          map_mul' := fun g h => by
            rw [← LinearMap.toMatrix_comp b b b]
            congr 1
            ext v : 2
            simp only [map_mul]
            show (π g * π h) *ᵥ (v : Fin d → ℂ) = π g *ᵥ (π h *ᵥ (v : Fin d → ℂ))
            rw [mulVec_mulVec] }
      have hext : ∀ k, ∃ φ : (Fin d → ℂ) →ₗ[ℂ] ℂ, ∀ v : W, φ v = b.repr v k := fun k => by
        obtain ⟨φ, hφ⟩ := (b.coord k).exists_extend
        exact ⟨φ, fun v => LinearMap.congr_fun hφ v⟩
      choose φ hφ using hext
      have hσ : Continuous σ := continuous_matrix fun k l => by
        have : (fun g => σ g k l) = fun g => φ k (π g *ᵥ (b l : Fin d → ℂ)) := funext fun g => by
          rw [show σ g k l = _ from LinearMap.toMatrix_apply _ _ _ _ _, ← hφ]
          rfl
        rw [this]
        exact (φ k).continuous_of_finiteDimensional.comp
          (hπ.matrix_mulVec continuous_const)
      have hirr : MatrixIrrep σ := by
        refine ⟨Submodule.one_le_finrank_iff.2 hbot, hσ, fun U hU => ?_⟩
        let U' : Submodule ℂ (Fin d → ℂ) :=
          (U.map b.equivFun.symm.toLinearMap).map W.subtype
        have hU' : ∀ g, ∀ v ∈ U', π g *ᵥ v ∈ U' := by
          rintro g _ ⟨v, ⟨u, hu, rfl⟩, rfl⟩
          refine ⟨_, ⟨σ g *ᵥ u, hU g u hu, rfl⟩, ?_⟩
          have h1 := LinearMap.toMatrix_mulVec_repr b b
            ((π g).mulVecLin.restrict (fun v hv => hinv g v hv)) (b.equivFun.symm u)
          rw [← b.equivFun_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply] at h1
          show W.subtype (b.equivFun.symm (σ g *ᵥ u)) = _
          rw [show σ g *ᵥ u = _ from h1, LinearEquiv.symm_apply_apply]
          rfl
        by_cases hU0 : U' = ⊥
        · left
          apply Submodule.map_injective_of_injective (f := b.equivFun.symm.toLinearMap)
            b.equivFun.symm.injective
          apply Submodule.map_injective_of_injective W.injective_subtype
          simpa [U'] using hU0
        · right
          have hle : U' ≤ W := by
            rintro _ ⟨v, -, rfl⟩
            exact v.2
          have hU1 : U' = W := by
            by_contra hne'
            exact hproper ⟨U', lt_of_le_of_ne hle hne', hU0, hU'⟩
          have : U.map b.equivFun.symm.toLinearMap = ⊤ := by
            apply Submodule.map_injective_of_injective W.injective_subtype
            simpa [U', Submodule.range_subtype] using hU1
          simpa using this
      have hzero : (Matrix.of fun k l => L (entryMap hσ k l)) = 0 := by
        rw [hirr.eq_trace_smul_one (functional_entries_commute L hconj hσ)]
        have : (Matrix.of fun k l => L (entryMap hσ k l)).trace = 0 := by
          simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, ← map_sum]
          rw [← hchar _ σ hirr]
          congr 1
          ext g
          simp [entryMap, charMap, Matrix.trace]
        simp [this]
      have hTmem : ∀ v ∈ W, (Matrix.of fun i j => L (entryMap hπ i j)) *ᵥ v ∈ W := fun v hv => by
        have := functional_mem_submodule L (W := W) (fun i => ∑ k, v k • entryMap hπ i k)
          fun g => by
            convert hinv g v hv using 1
            ext i
            simp [entryMap, Matrix.mulVec, dotProduct, mul_comm]
        convert this using 1
        ext i
        simp [Matrix.mulVec, dotProduct, mul_comm]
      have hb : ∀ l, (Matrix.of fun i j => L (entryMap hπ i j)) *ᵥ (b l : Fin d → ℂ) = 0 := by
        intro l
        have hm := hTmem _ (b l).2
        suffices (⟨_, hm⟩ : W) = 0 from congrArg Subtype.val this
        apply b.repr.injective
        ext k
        rw [map_zero, Finsupp.zero_apply, ← hφ]
        have hkl : L (entryMap hσ k l) = 0 := congrFun (congrFun hzero k) l
        refine Eq.trans ?_ hkl
        rw [show entryMap hσ k l = ∑ i, ∑ j, (φ k (Pi.single i 1) * (b l : Fin d → ℂ) j) •
          entryMap hπ i j from ?_]
        · rw [linearForm_apply_eq_sum]
          simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        · ext g
          have : σ g k l = φ k (π g *ᵥ (b l : Fin d → ℂ)) := by
            rw [show σ g k l = _ from LinearMap.toMatrix_apply _ _ _ _ _, ← hφ]
            rfl
          simp only [entryMap, ContinuousMap.coe_mk, this]
          rw [linearForm_apply_eq_sum]
          simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
            smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hwb : w = ∑ l, b.repr ⟨w, hw⟩ l • (b l : Fin d → ℂ) := by
        have := congrArg W.subtype (b.sum_repr ⟨w, hw⟩)
        simp only [map_sum, map_smul, Submodule.subtype_apply] at this
        exact this.symm
      rw [hwb, mulVec_sum]
      simp [mulVec_smul, hb]

include hconj hchar μ in
/-- An invariant continuous functional on the continuous functions of a compact group with a
faithful representation is zero once it vanishes on the irreducible characters. -/
theorem functional_eq_zero_of_charMap [T2Space G] {m : Type*} [Fintype m] [DecidableEq m]
    (ι : G →* Matrix m m ℂ) (hι : Continuous ι) (hinj : Function.Injective ι) : L = 0 := by
  have h0 : ∀ f ∈ representativeAlgebra G, L f = 0 := by
    rintro f ⟨k, σ, M, hσ, hf⟩
    have : f = ∑ i, ∑ j, M i j • entryMap hσ j i := by
      ext g
      simp [hf, entryMap, Matrix.trace, Matrix.mul_apply]
    simp [this, functional_entries_eq_zero L hconj hchar μ hσ]
  have hd := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (representativeAlgebra G) (separatesPoints_representativeAlgebra ι hι hinj)
  ext1 f
  have hf : f ∈ closure (representativeAlgebra G : Set C(G, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hd]
    exact Set.mem_univ _
  exact closure_minimal (s := (representativeAlgebra G : Set C(G, ℂ))) h0
    (isClosed_eq L.continuous continuous_const) hf

end Functional

end WittenVolume
