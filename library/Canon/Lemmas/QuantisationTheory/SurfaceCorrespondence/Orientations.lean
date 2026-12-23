/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Spinors.SpinOrientation
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.Dimensions
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.ProductSpinors

/-!
# Orientations of the restrictions for simply connected groups

Both normal spaces of a surface are orthogonal representations of `G^(m+1)`: the matrices at the
transports are moved by the gauge transformations at their two ends, the Lie algebras by those at
the first base point, the suspensions by none.  For a simply connected compact `G` they have
spinors as soon as their dimensions are even, that is when `dim G + d` is.

## Main results

* `QuantisationTheory.SurfaceCorrespondence.nonempty_normalSpinors`: every surface has an
  orientation.
-/

noncomputable section

open Matrix NormedSpace Filter Topology Module KTheory KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantisationTheory.SurfaceCorrespondence

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}

/-- The entries of a matrix moved by one-parameter subgroups on the two sides. -/
theorem hasDerivAt_mul_entry {X Y : Matrix n n ℂ} {γ δ : ℝ → G}
    (hγ : ∀ t : ℝ, toMatrix G (γ t) = exp (t • X)) (hδ : ∀ t : ℝ, toMatrix G (δ t) = exp (t • Y))
    (A : Matrix n n ℂ) (i j : n) :
    HasDerivAt (fun t => (toMatrix G (γ t) * A * star (toMatrix G (δ t))) i j)
      ((X * A - A * Y) i j) 0 := by
  have hY : Yᴴ = -Y := Gauge.conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t =>
    hδ t ▸ (δ t : Matrix.unitaryGroup n ℂ).2
  have h : HasDerivAt (fun t : ℝ => exp (t • X) * A * exp (t • -Y)) (X * A - A * Y) 0 := by
    refine (((hasDerivAt_exp_smul_const X (0 : ℝ)).mul_const A).mul
      (hasDerivAt_exp_smul_const (-Y) (0 : ℝ))).congr_deriv ?_
    simp only [zero_smul, exp_zero, one_mul, mul_one]
    noncomm_ring
  refine ((LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show (toMatrix G (γ t) * A * star (toMatrix G (δ t))) i j = (exp (t • X) * A * exp (t • -Y)) i j
  rw [hγ, hδ, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial,
    hY]

/-- Unitary matrices on both sides keep the squared length. -/
theorem form_mul_unitary (g g' : G) (A : MatrixConj G) :
    MatrixConj.form (MatrixConj.mk (toMatrix G g * A.out * star (toMatrix G g')) : MatrixConj G) =
      MatrixConj.form A := by
  have key : ∀ M : Matrix n n ℂ, ((∑ i, ∑ j, Complex.normSq (M i j) : ℝ) : ℂ) = (Mᴴ * M).trace :=
    fun M => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
        Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
      exact Finset.sum_comm
  refine Complex.ofReal_injective ?_
  rw [MatrixConj.form, MatrixConj.form, key, key]
  set U := toMatrix G g
  set W := toMatrix G g'
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 (g : Matrix.unitaryGroup n ℂ).2
  have hW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.1 (g' : Matrix.unitaryGroup n ℂ).2
  show ((U * A.out * Wᴴ)ᴴ * (U * A.out * Wᴴ)).trace = _
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    show W * (A.outᴴ * Uᴴ) * (U * A.out * Wᴴ) = W * (A.outᴴ * (Uᴴ * U) * A.out * Wᴴ) by
      noncomm_ring, hU, mul_one, Matrix.trace_mul_comm, mul_assoc, hW, mul_one]

section embedded

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [CompactSpace G]
  [SimplyConnectedSpace (matrixSubmonoid G)]
  {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [MulAction (ι → G) V] {q : V → ℝ}
  {J : Type*} [Fintype J]

/-- Spinors of a representation of a power given inside a complex Euclidean space, with the
derivative of the action entry by entry. -/
theorem nonempty_spinorModule_of_embedding (T : V →ₗ[ℝ] EuclideanSpace ℂ J)
    (hT : Function.Injective T) (hq : ∀ v, q v = ‖T v‖ ^ 2) (heven : Even (finrank ℝ V))
    (hinv : ∀ (u : ι → G) v, q (u • v) = q v)
    (D : (ι → Matrix n n ℂ) →ₗ[ℝ] V →ₗ[ℝ] V)
    (hder : ∀ X, (∀ k, X k ∈ Gauge.lieAlgebra (matrixSubmonoid G)) → ∀ γ : ℝ → ι → G,
      (∀ t k, toMatrix G (γ t k) = exp (t • X k)) →
        ∀ v j, HasDerivAt (fun t => T (γ t • v) j) (T (D X v) j) 0)
    (hbr : ∀ X Y, (∀ k, X k ∈ Gauge.lieAlgebra (matrixSubmonoid G)) →
      (∀ k, Y k ∈ Gauge.lieAlgebra (matrixSubmonoid G)) → ∀ v,
        D (fun k => X k * Y k - Y k * X k) v = D X (D Y v) - D Y (D X v)) :
    Nonempty (SpinorModule (ι → G) V q) := by
  obtain ⟨m, hm⟩ := heven
  obtain ⟨e, he⟩ := KTheory.Spinors.exists_coordinates T hT (p := 2 * m) (by omega)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective T (LinearMap.ker_eq_bot.2 hT)
  let Φ : (J → ℂ) →ₗ[ℝ] (Fin (2 * m) → ℝ) :=
    e.toLinearMap ∘ₗ L ∘ₗ (WithLp.linearEquiv 2 ℝ (J → ℂ)).symm.toLinearMap
  have hΦ : ∀ v, Φ (fun j => T v j) = e v := fun v => congrArg e (LinearMap.congr_fun hL v)
  refine nonempty_spinorModule_pi e (fun v => (hq v).trans (he v).symm) hinv D
    (fun X hX γ hγ v => ?_) hbr
  have h := (LinearMap.toContinuousLinearMap Φ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_pi.2 fun j => hder X hX γ hγ v j)
  rw [show (fun t => e (γ t • v)) = Φ ∘ fun t j => T (γ t • v) j from
    funext fun t => (hΦ _).symm, ← hΦ]
  exact h

end embedded

variable [CompactSpace G] [SimplyConnectedSpace (matrixSubmonoid G)] {g p m d : ℕ}

omit [SimplyConnectedSpace (matrixSubmonoid G)] in
/-- The set of matrices of a compact group is closed. -/
theorem isClosed_matrixSubmonoid : IsClosed (matrixSubmonoid G : Set (Matrix n n ℂ)) := by
  have h : IsCompact (Set.range fun u : G => toMatrix G u) :=
    isCompact_range (continuous_subtype_val.comp continuous_subtype_val)
  convert h.isClosed using 1
  ext A
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a.1, a.2, rfl⟩

omit [SimplyConnectedSpace (matrixSubmonoid G)] in
/-- The Lie algebra is closed under the commutator with its elements. -/
theorem exists_adjointBracket :
    ∃ π : MatrixConj G →ₗ[ℝ] AdjointSpace G,
      ∀ X ∈ Gauge.lieAlgebra (matrixSubmonoid G), ∀ a : AdjointSpace G,
        (π (KTheory.Spinors.bracketOp X a.out)).out = KTheory.Spinors.bracketOp X a.out := by
  let out : AdjointSpace G →ₗ[ℝ] MatrixConj G := (adjointSubspace G).subtype
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective out
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  refine ⟨π, fun X hX a => ?_⟩
  have hcl := isClosed_matrixSubmonoid (G := G)
  have hmem : KTheory.Spinors.bracketOp X a.out ∈ adjointSubspace G :=
    (KTheory.Spinors.mem_adjointSubspace_iff hcl).2
      (JonesRep.lieSet_bracket_mem hcl (fun _ ha _ hb => mul_mem ha hb) hX
        ((KTheory.Spinors.mem_adjointSubspace_iff hcl).1 a.2))
  exact congrArg AdjointSpace.out (LinearMap.congr_fun hπ (⟨_, hmem⟩ : adjointSubspace G))

/-- The normal space of the connections in a complex Euclidean space. -/
def sourceEntries : SourceNormal G g p m d →ₗ[ℝ] EuclideanSpace ℂ
    (((SurfaceSlot g p m × n × n) ⊕ n × n) ⊕ ((Fin g ⊕ Fin g) ⊕ Fin (m + 1) ⊕ Fin m) × Fin d) where
  toFun v := WithLp.toLp 2 (Sum.elim
    (Sum.elim (fun x => (v.out.1 x.1).out x.2.1 x.2.2) fun x => v.out.2.1.out.out x.1 x.2)
    fun x => ((WithTrivialAction.out v.out.2.2 x.1 x.2 : ℝ) : ℂ))
  map_add' v w := PiLp.ext fun x => by
    rcases x with (x | x) | x
    exacts [rfl, rfl, Complex.ofReal_add _ _]
  map_smul' c v := PiLp.ext fun x => by
    rcases x with (x | x) | x
    · rfl
    · rfl
    · exact (Complex.ofReal_mul c (WithTrivialAction.out v.out.2.2 x.1 x.2)).trans
        Complex.real_smul.symm

/-- The thickening in a complex Euclidean space. -/
def targetEntries : TargetNormal G g p m d →ₗ[ℝ] EuclideanSpace ℂ
    (((SurfaceSlot g p m × n × n) ⊕ SurfaceSlot g p m × n × n) ⊕ SurfaceSlot g p m × Fin d) where
  toFun v := WithLp.toLp 2 (Sum.elim
    (Sum.elim (fun x => v.1.out x.1 x.2.1 x.2.2) fun x => (v.2.out.1 x.1).out.out x.2.1 x.2.2)
    fun x => ((WithTrivialAction.out v.2.out.2 x.1 x.2 : ℝ) : ℂ))
  map_add' v w := PiLp.ext fun x => by
    rcases x with (x | x) | x
    exacts [rfl, rfl, Complex.ofReal_add _ _]
  map_smul' c v := PiLp.ext fun x => by
    rcases x with (x | x) | x
    · rfl
    · rfl
    · exact (Complex.ofReal_mul c (WithTrivialAction.out v.2.out.2 x.1 x.2)).trans
        Complex.real_smul.symm

/-- The normal space of the connections has spinors when `dim G + d` is even. -/
theorem nonempty_spinorModule_source (hd : Even (finrank ℝ (AdjointSpace G) + d)) :
    Nonempty (SpinorModule (Fin (m + 1) → G) (SourceNormal G g p m d) sourceForm) := by
  obtain ⟨π, hπ⟩ := exists_adjointBracket (G := G)
  have : IsTopologicalAddGroup (MatrixConj G) :=
    inferInstanceAs (IsTopologicalAddGroup (Matrix n n ℂ))
  have : ContinuousSMul ℝ (MatrixConj G) := inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))
  have : IsTopologicalAddGroup (AdjointSpace G) :=
    inferInstanceAs (IsTopologicalAddGroup ↥(adjointSubspace G))
  have : ContinuousSMul ℝ (AdjointSpace G) :=
    inferInstanceAs (ContinuousSMul ℝ ↥(adjointSubspace G))
  have : IsTopologicalAddGroup (SourceNormal G g p m d) :=
    inferInstanceAs (IsTopologicalAddGroup
      ((SurfaceSlot g p m → MatrixConj G) × AdjointSpace G ×
        ((Fin g ⊕ Fin g) ⊕ Fin (m + 1) ⊕ Fin m → EuclideanSpace ℝ (Fin d))))
  have : ContinuousSMul ℝ (SourceNormal G g p m d) :=
    inferInstanceAs (ContinuousSMul ℝ
      ((SurfaceSlot g p m → MatrixConj G) × AdjointSpace G ×
        ((Fin g ⊕ Fin g) ⊕ Fin (m + 1) ⊕ Fin m → EuclideanSpace ℝ (Fin d))))
  let D : (Fin (m + 1) → Matrix n n ℂ) →ₗ[ℝ]
      SourceNormal G g p m d →ₗ[ℝ] SourceNormal G g p m d :=
    LinearMap.mk₂ ℝ
      (fun X v => (Along.mk _ (fun s => KTheory.Spinors.bracketOp (X 0) (v.out.1 s),
        π (KTheory.Spinors.bracketOp (X 0) v.out.2.1.out), WithTrivialAction.mk 0) :
          SourceNormal G g p m d))
      (fun X Y v => Prod.ext (funext fun s => by simp [map_add]; rfl)
        (Prod.ext (by simp [map_add]; rfl)
          (add_zero (0 : (Fin g ⊕ Fin g) ⊕ Fin (m + 1) ⊕ Fin m → EuclideanSpace ℝ (Fin d))).symm))
      (fun r X v => Prod.ext (funext fun s => by simp [map_smul]; rfl)
        (Prod.ext (by simp [map_smul]; rfl) (smul_zero r).symm))
      (fun X v w => Prod.ext (funext fun s => map_add _ (v.out.1 s) (w.out.1 s))
        (Prod.ext (by
          exact (congrArg π (map_add (KTheory.Spinors.bracketOp (X 0)) v.out.2.1.out
            w.out.2.1.out)).trans (map_add π _ _))
          (add_zero (0 : (Fin g ⊕ Fin g) ⊕ Fin (m + 1) ⊕ Fin m → EuclideanSpace ℝ (Fin d))).symm))
      fun r X v => Prod.ext (funext fun s => map_smul _ r (v.out.1 s))
        (Prod.ext (by
          exact (congrArg π (map_smul (KTheory.Spinors.bracketOp (X 0)) r v.out.2.1.out)).trans
            (map_smul π r _))
          (smul_zero r).symm)
  refine nonempty_spinorModule_of_embedding (sourceEntries (G := G)) (fun v w h => ?_)
    (fun v => ?_) ?_ (fun u v => ?_) D (fun X hX γ hγ v j => ?_) fun X Y hX hY v => ?_
  · refine Prod.ext (funext fun s => Matrix.ext fun a b => ?_)
      (Prod.ext (Subtype.ext (Matrix.ext fun a b => ?_)) (funext fun i => PiLp.ext fun k => ?_))
    · exact congrFun (congrArg WithLp.ofLp h) (.inl (.inl (s, a, b)))
    · exact congrFun (congrArg WithLp.ofLp h) (.inl (.inr (a, b)))
    · exact Complex.ofReal_injective
        (congrFun (congrArg WithLp.ofLp h) (.inr (i, k)))
  · rw [sourceForm, PiLp.norm_sq_eq_of_L2]
    simp only [sourceEntries, Fintype.sum_sum_type, Fintype.sum_prod_type,
      EuclideanSpace.norm_sq_eq, MatrixConj.form,
      Complex.normSq_eq_norm_sq, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
      Complex.norm_real]
  · obtain ⟨k, hk⟩ := hd
    have hM : finrank ℝ (MatrixConj G) = 2 * (Fintype.card n * Fintype.card n) := by
      change finrank ℝ (Matrix n n ℂ) = _
      rw [finrank_real_of_complex, Module.finrank_matrix, Module.finrank_self, mul_one]
    rw [(sourceNormalEquiv G g p m d).finrank_eq]
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, finrank_euclideanSpace_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul, hM]
    exact ⟨(g + g + (p + m)) * (Fintype.card n * Fintype.card n) + (g + m) * d + k, by linarith⟩
  · show (∑ s, MatrixConj.form (u 0 • v.out.1 s)) + MatrixConj.form (u 0 • v.out.2.1.out) + _ = _
    simp only [KTheory.Spinors.form_smul]
    rfl
  · rcases j with (⟨s, a, b⟩ | ⟨a, b⟩) | ⟨i, k⟩
    · exact hasDerivAt_mul_entry (fun t => hγ t 0) (fun t => hγ t 0) (v.out.1 s).out a b
    · show HasDerivAt _ ((π (KTheory.Spinors.bracketOp (X 0) v.out.2.1.out)).out.out a b) 0
      rw [hπ _ (hX 0)]
      exact hasDerivAt_mul_entry (fun t => hγ t 0) (fun t => hγ t 0) v.out.2.1.out.out a b
    · show HasDerivAt (fun _ : ℝ => ((WithTrivialAction.out v.out.2.2 i k : ℝ) : ℂ)) ((0 : ℝ) : ℂ) 0
      rw [Complex.ofReal_zero]
      exact hasDerivAt_const _ _
  · refine Prod.ext (funext fun s => KTheory.Spinors.bracketOp_bracket (X 0) (Y 0) (v.out.1 s))
      (Prod.ext ?_
        (sub_zero (0 : (Fin g ⊕ Fin g) ⊕ Fin (m + 1) ⊕ Fin m → EuclideanSpace ℝ (Fin d))).symm)
    show π (KTheory.Spinors.bracketOp (X 0 * Y 0 - Y 0 * X 0) v.out.2.1.out) =
      π (KTheory.Spinors.bracketOp (X 0) (π (KTheory.Spinors.bracketOp (Y 0) v.out.2.1.out)).out) -
        π (KTheory.Spinors.bracketOp (Y 0) (π (KTheory.Spinors.bracketOp (X 0) v.out.2.1.out)).out)
    rw [hπ _ (hY 0), hπ _ (hX 0), KTheory.Spinors.bracketOp_bracket, map_sub]

/-- The thickening has spinors when `dim G + d` is even. -/
theorem nonempty_spinorModule_target (hd : Even (finrank ℝ (AdjointSpace G) + d)) :
    Nonempty (SpinorModule (Fin (m + 1) → G) (TargetNormal G g p m d) targetForm) := by
  obtain ⟨π, hπ⟩ := exists_adjointBracket (G := G)
  have : IsTopologicalAddGroup (MatrixConj G) :=
    inferInstanceAs (IsTopologicalAddGroup (Matrix n n ℂ))
  have : ContinuousSMul ℝ (MatrixConj G) := inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))
  have : IsTopologicalAddGroup (AdjointSpace G) :=
    inferInstanceAs (IsTopologicalAddGroup ↥(adjointSubspace G))
  have : ContinuousSMul ℝ (AdjointSpace G) :=
    inferInstanceAs (ContinuousSMul ℝ ↥(adjointSubspace G))
  have : IsTopologicalAddGroup (TargetNormal G g p m d) :=
    inferInstanceAs (IsTopologicalAddGroup
      ((SurfaceSlot g p m → MatrixConj G) × ((SurfaceSlot g p m → AdjointSpace G) ×
        (SurfaceSlot g p m → EuclideanSpace ℝ (Fin d)))))
  have : ContinuousSMul ℝ (TargetNormal G g p m d) :=
    inferInstanceAs (ContinuousSMul ℝ
      ((SurfaceSlot g p m → MatrixConj G) × ((SurfaceSlot g p m → AdjointSpace G) ×
        (SurfaceSlot g p m → EuclideanSpace ℝ (Fin d)))))
  let D : (Fin (m + 1) → Matrix n n ℂ) →ₗ[ℝ]
      TargetNormal G g p m d →ₗ[ℝ] TargetNormal G g p m d :=
    LinearMap.mk₂ ℝ
      (fun X v => ((fun s => MatrixConj.mk (X 0 * v.1.out s - v.1.out s * X (slotEnd s)),
        Along.mk _ (fun s => π (KTheory.Spinors.bracketOp (X 0) (v.2.out.1 s).out),
          WithTrivialAction.mk 0)) : TargetNormal G g p m d))
      (fun X Y v => Prod.ext
        (funext fun s => show (X 0 + Y 0) * _ - _ * (X (slotEnd s) + Y (slotEnd s)) =
          (X 0 * _ - _ * X (slotEnd s)) + (Y 0 * _ - _ * Y (slotEnd s)) by noncomm_ring)
        (Prod.ext (funext fun s => by simp [map_add]; rfl)
          (add_zero (0 : SurfaceSlot g p m → EuclideanSpace ℝ (Fin d))).symm))
      (fun r X v => Prod.ext
        (funext fun s => show (r • X 0) * _ - _ * (r • X (slotEnd s)) =
          r • (X 0 * _ - _ * X (slotEnd s)) by rw [smul_mul_assoc, mul_smul_comm, smul_sub])
        (Prod.ext (funext fun s => by simp [map_smul]; rfl) (smul_zero r).symm))
      (fun X v w => Prod.ext
        (funext fun s => show X 0 * (v.1.out s + w.1.out s) - (v.1.out s + w.1.out s) * _ =
          (X 0 * _ - _ * X (slotEnd s)) + (X 0 * _ - _ * X (slotEnd s)) by noncomm_ring)
        (Prod.ext (funext fun s => (congrArg π (map_add (KTheory.Spinors.bracketOp (X 0))
          (v.2.out.1 s).out (w.2.out.1 s).out)).trans (map_add π _ _))
          (add_zero (0 : SurfaceSlot g p m → EuclideanSpace ℝ (Fin d))).symm))
      fun r X v => Prod.ext
        (funext fun s => show X 0 * (r • v.1.out s) - (r • v.1.out s) * _ =
          r • (X 0 * _ - _ * X (slotEnd s)) by rw [smul_mul_assoc, mul_smul_comm, smul_sub])
        (Prod.ext (funext fun s => (congrArg π (map_smul (KTheory.Spinors.bracketOp (X 0)) r
          (v.2.out.1 s).out)).trans (map_smul π r _)) (smul_zero r).symm)
  refine nonempty_spinorModule_of_embedding (targetEntries (G := G)) (fun v w h => ?_)
    (fun v => ?_) ?_ (fun u v => ?_) D (fun X hX γ hγ v j => ?_) fun X Y hX hY v => ?_
  · refine Prod.ext (funext fun s => Matrix.ext fun a b => ?_)
      (Prod.ext (funext fun s => Subtype.ext (Matrix.ext fun a b => ?_))
        (funext fun i => PiLp.ext fun k => ?_))
    · exact congrFun (congrArg WithLp.ofLp h) (.inl (.inl (s, a, b)))
    · exact congrFun (congrArg WithLp.ofLp h) (.inl (.inr (s, a, b)))
    · exact Complex.ofReal_injective
        (congrFun (congrArg WithLp.ofLp h) (.inr (i, k)))
  · rw [targetForm, PiLp.norm_sq_eq_of_L2]
    simp only [targetEntries, Fintype.sum_sum_type, Fintype.sum_prod_type,
      EuclideanSpace.norm_sq_eq, MatrixConj.form,
      Complex.normSq_eq_norm_sq, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
      Complex.norm_real]
    rfl
  · obtain ⟨k, hk⟩ := hd
    have hM : finrank ℝ (MatrixConj G) = 2 * (Fintype.card n * Fintype.card n) := by
      change finrank ℝ (Matrix n n ℂ) = _
      rw [finrank_real_of_complex, Module.finrank_matrix, Module.finrank_self, mul_one]
    rw [(targetNormalEquiv G g p m d).finrank_eq]
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, finrank_euclideanSpace_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul, hM]
    exact ⟨(g + g + (p + m)) * (Fintype.card n * Fintype.card n + k), by
      rw [← mul_add, ← mul_add, hk]; ring⟩
  · show (∑ s, MatrixConj.form ((u • v.1) s)) +
      (∑ s, MatrixConj.form (u 0 • (v.2.out.1 s).out)) + _ = _
    simp only [KTheory.Spinors.form_smul]
    refine congrArg (· + _) (congrArg (· + _) (Finset.sum_congr rfl fun s _ => ?_))
    exact form_mul_unitary (u 0) (u (slotEnd s)) (v.1 s)
  · rcases j with (⟨s, a, b⟩ | ⟨s, a, b⟩) | ⟨i, k⟩
    · exact hasDerivAt_mul_entry (fun t => hγ t 0) (fun t => hγ t (slotEnd s)) (v.1.out s) a b
    · show HasDerivAt _ ((π (KTheory.Spinors.bracketOp (X 0) (v.2.out.1 s).out)).out.out a b) 0
      rw [hπ _ (hX 0)]
      exact hasDerivAt_mul_entry (fun t => hγ t 0) (fun t => hγ t 0) (v.2.out.1 s).out.out a b
    · show HasDerivAt (fun _ : ℝ => ((WithTrivialAction.out v.2.out.2 i k : ℝ) : ℂ)) ((0 : ℝ) : ℂ) 0
      rw [Complex.ofReal_zero]
      exact hasDerivAt_const _ _
  · refine Prod.ext (funext fun s => ?_) (Prod.ext (funext fun s => ?_)
      (sub_zero (0 : SurfaceSlot g p m → EuclideanSpace ℝ (Fin d))).symm)
    · show (X 0 * Y 0 - Y 0 * X 0) * v.1.out s -
          v.1.out s * (X (slotEnd s) * Y (slotEnd s) - Y (slotEnd s) * X (slotEnd s)) =
        (X 0 * (Y 0 * v.1.out s - v.1.out s * Y (slotEnd s)) -
            (Y 0 * v.1.out s - v.1.out s * Y (slotEnd s)) * X (slotEnd s)) -
          (Y 0 * (X 0 * v.1.out s - v.1.out s * X (slotEnd s)) -
            (X 0 * v.1.out s - v.1.out s * X (slotEnd s)) * Y (slotEnd s))
      noncomm_ring
    · show π (KTheory.Spinors.bracketOp (X 0 * Y 0 - Y 0 * X 0) (v.2.out.1 s).out) =
        π (KTheory.Spinors.bracketOp (X 0)
            (π (KTheory.Spinors.bracketOp (Y 0) (v.2.out.1 s).out)).out) -
          π (KTheory.Spinors.bracketOp (Y 0)
            (π (KTheory.Spinors.bracketOp (X 0) (v.2.out.1 s).out)).out)
      rw [hπ _ (hY 0), hπ _ (hX 0), KTheory.Spinors.bracketOp_bracket, map_sub]

/-- **Orientations exist.**  For a simply connected compact group of unitary matrices and a
degree `d` of the parity of its dimension every surface has an orientation of `π₊`. -/
theorem nonempty_normalSpinors (hd : Even (finrank ℝ (AdjointSpace G) + d)) :
    Nonempty (NormalSpinors G g p m d) := by
  obtain ⟨S⟩ := nonempty_spinorModule_source (g := g) (p := p) (m := m) hd
  obtain ⟨T⟩ := nonempty_spinorModule_target (g := g) (p := p) (m := m) hd
  exact ⟨⟨S, T⟩⟩

omit [CompactSpace G] [SimplyConnectedSpace (matrixSubmonoid G)] in
/-- In the degree of the dimension of a simply connected compact form every surface has an
orientation. -/
theorem nonempty_normalSpinors_of_compactForm {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {φ : L →ₗ[ℂ] Matrix n n ℂ} [CompactSpace G]
    (hG : LieAlgebra.IsKilling.IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) :
    Nonempty (NormalSpinors G g p m (finrank ℂ L)) := by
  have := hG.simplyConnectedSpace
  exact nonempty_normalSpinors
    ⟨finrank ℂ L, by rw [KTheory.Spinors.finrank_adjointSubspace hG]⟩

end QuantisationTheory.SurfaceCorrespondence

end
