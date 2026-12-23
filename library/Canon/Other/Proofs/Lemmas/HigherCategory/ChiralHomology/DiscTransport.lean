import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscExtend
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscMap
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FibreTransport
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Transport of discs in a framed member

A transport of the fibres of a framed member carries families of discs in it to families of discs
over the moved parameters. The paths of matrices are multiplied by the matrices of the derivative
of the transport in the framing.

## Main definitions

* `Canon.Bordism.FibreTransport.point`: the moved point of a member.
* `Canon.Bordism.FibreTransport.transition`: the derivative of the transport in the framing.
* `Canon.Bordism.FibreTransport.discMap`: the moved family of discs.

## Main results

* `Canon.Bordism.FibreTransport.liesIn_discMap`: the moved family lies in the member.
-/

open CategoryTheory Set Matrix
open scoped ContDiff unitInterval

namespace Canon.Bordism

/-- The coordinates of vectors as the columns of a matrix. -/
def columnMatrix {N n : ℕ} (v : Fin n → (Fin N → ℝ) × (Fin n → ℝ)) :
    Matrix (Fin N ⊕ Fin n) (Fin n) ℝ :=
  .of fun i e ↦ Sum.elim (v e).1 (v e).2 i

theorem columnMatrix_mul {N n : ℕ} (v : Fin n → (Fin N → ℝ) × (Fin n → ℝ))
    (C : Matrix (Fin n) (Fin n) ℝ) :
    columnMatrix v * C = columnMatrix fun e ↦ ∑ i, C i e • v i := by
  ext i e
  cases i <;> simp [columnMatrix, Matrix.mul_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
    mul_comm]

theorem det_transpose_mul_columnMatrix_ne_zero {N n : ℕ}
    {v : Fin n → (Fin N → ℝ) × (Fin n → ℝ)} (hv : LinearIndependent ℝ v) :
    ((columnMatrix v)ᵀ * columnMatrix v).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h₁ : columnMatrix v *ᵥ c = 0 := dotProduct_self_eq_zero.1 (by
    calc (columnMatrix v *ᵥ c) ⬝ᵥ (columnMatrix v *ᵥ c)
        = c ⬝ᵥ (((columnMatrix v)ᵀ * columnMatrix v) *ᵥ c) := by
          rw [← mulVec_mulVec, dotProduct_mulVec c, vecMul_transpose]
      _ = 0 := by rw [hc0, dotProduct_zero])
  refine hc (funext (Fintype.linearIndependent_iff.1 hv c (Prod.ext (funext fun i ↦ ?_)
    (funext fun i ↦ ?_))))
  · simpa [columnMatrix, mulVec, dotProduct, Prod.fst_sum, Finset.sum_apply, mul_comm]
      using congrFun h₁ (Sum.inl i)
  · simpa [columnMatrix, mulVec, dotProduct, Prod.snd_sum, Finset.sum_apply, mul_comm]
      using congrFun h₁ (Sum.inr i)

/-- The coefficients of vectors in independent ones spanning them, by least squares. -/
noncomputable def coefficientMatrix {N n : ℕ} (v w : Fin n → (Fin N → ℝ) × (Fin n → ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((columnMatrix v)ᵀ * columnMatrix v)⁻¹ * ((columnMatrix v)ᵀ * columnMatrix w)

theorem coefficientMatrix_eq {N n : ℕ} {v w : Fin n → (Fin N → ℝ) × (Fin n → ℝ)}
    (hv : LinearIndependent ℝ v) {C : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ e, w e = ∑ i, C i e • v i) : coefficientMatrix v w = C := by
  have : columnMatrix w = columnMatrix v * C := by rw [columnMatrix_mul]; simp [← hw]
  rw [coefficientMatrix, this, ← Matrix.mul_assoc (columnMatrix v)ᵀ,
    Matrix.nonsing_inv_mul_cancel_left _ _
      (isUnit_iff_ne_zero.2 (det_transpose_mul_columnMatrix_ne_zero hv))]

theorem continuous_coefficientMatrix {N n : ℕ} {X : Type*} [TopologicalSpace X]
    {v w : X → Fin n → (Fin N → ℝ) × (Fin n → ℝ)} (hv : Continuous v) (hw : Continuous w)
    (hvi : ∀ x, LinearIndependent ℝ (v x)) :
    Continuous fun x ↦ coefficientMatrix (v x) (w x) := by
  have hc : ∀ {u : X → Fin n → (Fin N → ℝ) × (Fin n → ℝ)}, Continuous u →
      Continuous fun x ↦ columnMatrix (u x) := fun hu ↦ continuous_matrix fun i e ↦ by
    cases i <;> simp only [columnMatrix, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hG := (hc hv).matrix_transpose.matrix_mul (hc hv)
  refine Continuous.matrix_mul ?_ ((hc hv).matrix_transpose.matrix_mul (hc hw))
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (hG.matrix_det.inv₀ fun x ↦ det_transpose_mul_columnMatrix_ne_zero (hvi x)).smul
    hG.matrix_adjugate

namespace FibreTransport

variable {n N : ℕ} {a : SimplexCategory} {T : FramedMember n a}
  (hN : ∀ p ∈ T.carrier, ∀ j, N ≤ j → p.1.1 j = 0)
  {path : C(TopologicalSimplex a.len × I, TopologicalSimplex a.len)}
  (Φ : FibreTransport (inclPoint N ⁻¹' T.carrier) path)

include hN in
/-- The coordinates of a point of the member. -/
theorem proj_mem {p : Point n a.len} (hp : p ∈ T.carrier) :
    (projLinear n N p.1, p.2) ∈ inclPoint N ⁻¹' T.carrier := by
  show inclPoint N (projLinear n N p.1, p.2) ∈ T.carrier
  rwa [inclPoint_projLinear (hN p hp)]

include hN in
theorem inclLinear_projLinear_of_mem {p : Point n a.len} (hp : p ∈ T.carrier) :
    inclLinear n N (projLinear n N p.1) = p.1 := by
  have := congrArg Prod.fst (inclPoint_projLinear (hN p hp))
  rwa [inclPoint_eq] at this

/-- The transported point of the member. -/
noncomputable def point (q : T.carrier × I) : T.carrier :=
  ⟨(inclLinear n N (Φ.toFun (projLinear n N q.1.1.1, (q.1.1.2, q.2))), path (q.1.1.2, q.2)), by
    have := Φ.mem _ (proj_mem hN q.1.2) q.2
    rwa [mem_preimage, inclPoint_eq] at this⟩

theorem continuous_proj :
    Continuous fun q : T.carrier × I ↦ (projLinear n N q.1.1.1, (q.1.1.2, q.2)) := by
  have := (projLinear n N).continuous
  fun_prop

theorem continuous_point : Continuous (Φ.point hN) := by
  refine (((inclLinear n N).continuous.comp
    (Φ.isSmoothAlongFibres.continuousOn.comp_continuous continuous_proj
      fun q ↦ Φ.mem_domain _ (proj_mem hN q.1.2) q.2)).prodMk ?_).subtype_mk _
  fun_prop

/-- The framing of the member in the first `N` coordinates. -/
noncomputable def frame (p : T.carrier) : Fin n → (Fin N → ℝ) × (Fin n → ℝ) :=
  fun e ↦ projLinear n N (T.framing.vec p e)

theorem continuous_frame : Continuous (frame (N := N) (T := T)) :=
  continuous_pi fun e ↦
    (projLinear n N).continuous.comp ((continuous_apply e).comp T.framing.continuous_vec)

include hN in
theorem inclLinear_frame (p : T.carrier) (e : Fin n) :
    inclLinear n N (frame p e) = T.framing.vec p e := by
  have hvec : T.framing.vec p e ∈ verticalTangent T.carrier p.1 :=
    T.framing.span_eq p ▸ Submodule.subset_span (mem_range_self e)
  rw [← inclPoint_projLinear (hN _ p.2), verticalTangent_inclPoint hN] at hvec
  obtain ⟨v, -, hv⟩ := hvec
  rw [frame, ← hv]
  exact congrArg (inclLinear n N) (projLinear_inclLinear v)

include hN in
theorem linearIndependent_frame (p : T.carrier) :
    LinearIndependent ℝ (frame (N := N) p) :=
  LinearIndependent.of_comp (inclLinear n N).toLinearMap (by
    convert T.framing.linearIndependent p using 1
    exact funext fun e ↦ inclLinear_frame hN p e)

include hN in
theorem span_frame (p : T.carrier) :
    Submodule.span ℝ (range (frame (N := N) p)) = Submodule.span ℝ
      (tangentConeAt ℝ {v | (v, p.1.2) ∈ inclPoint N ⁻¹' T.carrier} (projLinear n N p.1.1)) := by
  have h := T.framing.span_eq p
  rw [← inclPoint_projLinear (hN _ p.2), verticalTangent_inclPoint hN] at h
  refine Submodule.map_injective_of_injective (f := (inclLinear n N).toLinearMap)
    (Function.LeftInverse.injective projLinear_inclLinear) (Eq.trans ?_ h)
  rw [Submodule.map_span, ← range_comp]
  exact congrArg (fun f ↦ Submodule.span ℝ (range f)) (funext fun e ↦ inclLinear_frame hN p e)

/-- The derivative of the transport, read in the framing. -/
noncomputable def transition : C(T.carrier × I, Matrix (Fin n) (Fin n) ℝ) where
  toFun q := coefficientMatrix (frame (N := N) (Φ.point hN q)) fun e ↦
    fibreDeriv Φ.toFun (projLinear n N q.1.1.1, (q.1.1.2, q.2)) (frame q.1 e)
  continuous_toFun := continuous_coefficientMatrix (continuous_frame.comp (Φ.continuous_point hN))
    (continuous_pi fun e ↦ Continuous.clm_apply
      ((Φ.isSmoothAlongFibres.fibreDeriv Φ.isOpen_domain).continuousOn.comp_continuous
        continuous_proj fun q ↦ Φ.mem_domain _ (proj_mem hN q.1.2) q.2)
      ((continuous_apply e).comp (continuous_frame.comp continuous_fst)))
    fun _ ↦ linearIndependent_frame hN _

theorem mapsTo_tangent (q : T.carrier × I) :
    MapsTo (fibreDeriv Φ.toFun (projLinear n N q.1.1.1, (q.1.1.2, q.2)))
      (Submodule.span ℝ (tangentConeAt ℝ {v | (v, q.1.1.2) ∈ inclPoint N ⁻¹' T.carrier}
        (projLinear n N q.1.1.1)))
      (Submodule.span ℝ (range (frame (N := N) (Φ.point hN q)))) := by
  have hq := Φ.mem_domain _ (proj_mem hN q.1.2) q.2
  have h := (Φ.isSmoothAlongFibres.hasFDerivAt hq).hasFDerivWithinAt
    (s := {v | (v, q.1.1.2) ∈ inclPoint N ⁻¹' T.carrier}) |>.mapsTo_tangent_cone
  rw [span_frame hN,
    show projLinear n N (Φ.point hN q).1.1 = Φ.toFun (projLinear n N q.1.1.1, (q.1.1.2, q.2))
      from projLinear_inclLinear _]
  intro v hv
  exact (Submodule.span_le.2 fun w hw ↦ Submodule.subset_span (tangentConeAt_mono
    (by rintro _ ⟨e, he, rfl⟩; exact Φ.mem _ he q.2) (h hw)) :
      _ ≤ (Submodule.span ℝ _).comap _) hv

/-- The columns of the transition are the images of the framing. -/
theorem fibreDeriv_frame (q : T.carrier × I) (e : Fin n) :
    fibreDeriv Φ.toFun (projLinear n N q.1.1.1, (q.1.1.2, q.2)) (frame q.1 e) =
      ∑ i, Φ.transition hN q i e • frame (Φ.point hN q) i := by
  have h : ∀ e, ∃ c : Fin n → ℝ, ∑ i, c i • frame (N := N) (Φ.point hN q) i =
      fibreDeriv Φ.toFun (projLinear n N q.1.1.1, (q.1.1.2, q.2)) (frame q.1 e) := fun e ↦
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (Φ.mapsTo_tangent hN q
      (span_frame hN q.1 ▸ Submodule.subset_span (mem_range_self e)))
  choose c hc using h
  have hC : Φ.transition hN q = Matrix.of fun i e ↦ c e i :=
    coefficientMatrix_eq (linearIndependent_frame hN _) fun e ↦ (hc e).symm
  rw [hC]
  exact (hc e).symm

theorem det_transition_ne_zero (q : T.carrier × I) : (Φ.transition hN q).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hD : fibreDeriv Φ.toFun (projLinear n N q.1.1.1, (q.1.1.2, q.2))
      (∑ e, c e • frame q.1 e) = 0 := by
    simp only [map_sum, map_smul, Φ.fibreDeriv_frame hN, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ∑ e, Φ.transition hN q i e * c e = 0 := congrFun hc0 i
    simp only [mul_comm (c _)]
    rw [← Finset.sum_smul, hi, zero_smul]
  exact hc (funext (Fintype.linearIndependent_iff.1 (linearIndependent_frame hN q.1) c
    (Φ.injective_fibreDeriv _ (proj_mem hN q.1.2) q.2 _ (span_frame hN q.1 ▸
      Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (mem_range_self e))) hD)))

theorem point_eq_self {q : T.carrier × I} (hpath : path (q.1.1.2, q.2) = q.1.1.2)
    (hfix : Φ.toFun (projLinear n N q.1.1.1, (q.1.1.2, q.2)) = projLinear n N q.1.1.1) :
    Φ.point hN q = q.1 := by
  refine Subtype.ext (Prod.ext ?_ hpath)
  show inclLinear n N (Φ.toFun _) = _
  rw [hfix, inclLinear_projLinear_of_mem hN q.1.2]

theorem transition_eq_one {q : T.carrier × I} (hpath : path (q.1.1.2, q.2) = q.1.1.2)
    (hfix : ∀ v, (v, q.1.1.2) ∈ inclPoint N ⁻¹' T.carrier →
      Φ.toFun (v, (q.1.1.2, q.2)) = v) :
    Φ.transition hN q = 1 := by
  have hq := proj_mem hN q.1.2
  have hD := ((Φ.isSmoothAlongFibres.hasFDerivAt (Φ.mem_domain _ hq q.2)).hasFDerivWithinAt
    (s := {v | (v, q.1.1.2) ∈ inclPoint N ⁻¹' T.carrier})).unique_on
      ((hasFDerivWithinAt_id _ _).congr hfix (hfix _ hq))
  refine coefficientMatrix_eq (linearIndependent_frame hN _) fun e ↦ ?_
  rw [Φ.point_eq_self hN hpath (hfix _ hq)]
  refine Eq.trans (LinearMap.eqOn_span (f := (fibreDeriv Φ.toFun _).toLinearMap)
    (g := (ContinuousLinearMap.id ℝ _).toLinearMap) hD
    (span_frame hN q.1 ▸ Submodule.subset_span (mem_range_self e))) ?_
  simp [Matrix.one_apply]

variable {l l' : ℕ} {d : DiscMap n l}
  {base : C(TopologicalSimplex l, TopologicalSimplex a.len)}

include hN in
theorem continuous_discPoint (hd : d.LiesIn T base) :
    Continuous fun q : Disc n × TopologicalSimplex l ↦
      (⟨(d.toFun q.1 q.2, base q.2), hd.mem q.1 q.2⟩ : T.carrier) := by
  refine (Continuous.prodMk ?_ (base.continuous.comp continuous_snd)).subtype_mk _
  have h := (d.smooth N).continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd :
      Continuous fun q : Disc n × TopologicalSimplex l ↦ (q.1.1, q.2))
    fun q ↦ ⟨q.1.2, trivial⟩
  refine ((inclLinear n N).continuous.comp h).congr fun q ↦ ?_
  show inclLinear n N (discExtend _ (q.1.1, q.2)) = _
  rw [discExtend_coe]
  exact inclLinear_projLinear_of_mem hN (p := (d.toFun q.1 q.2, base q.2)) (hd.mem _ _)

/-- The moved family of discs. -/
noncomputable def discMap (hpath : ∀ s, path (s, 0) = s) (hd : d.LiesIn T base)
    (u : C(TopologicalSimplex l, I)) : DiscMap n l where
  toFun x s := inclLinear n N (Φ.toFun (projLinear n N (d.toFun x s), (base s, u s)))
  homotopy :=
    { toFun := fun q ↦ Φ.transition hN
          (⟨(d.toFun q.1.1 q.1.2, base q.1.2), hd.mem q.1.1 q.1.2⟩, q.2 * u q.1.2) *
        d.homotopy q
      continuous_toFun := ((Φ.transition hN).continuous.comp
        (((continuous_discPoint hN hd).comp continuous_fst).prodMk (by fun_prop))).matrix_mul
          d.homotopy.continuous }
  smooth N' := by
    have hball := (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1)).prod
      (isOpen_univ (X := TopologicalSimplex l))
    have hw : Continuous fun s ↦ (base s, u s) := base.continuous.prodMk u.continuous
    have hval : ∀ (M : ℕ) (q : EuclideanSpace ℝ (Fin n) × TopologicalSimplex l)
        (hq : q.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        (f : Disc n → TopologicalSimplex l → Ambient n),
        discExtend (fun x s ↦ projLinear n M (f x s)) q = projLinear n M (f ⟨q.1, hq⟩ q.2) :=
      fun M q hq f ↦ discExtend_coe (fun x s ↦ projLinear n M (f x s)) ⟨q.1, hq⟩ q.2
    have h := (Φ.isSmoothAlongFibres.pullback hw).comp (d.smooth N) hball
      (Φ.isOpen_domain.preimage (continuous_fst.prodMk (hw.comp continuous_snd))) fun q hq ↦ by
        show (discExtend (fun x s ↦ projLinear n N (d.toFun x s)) q, (base q.2, u q.2)) ∈ Φ.domain
        rw [hval N q (mem_prod.1 hq).1]
        exact Φ.mem_domain _ (proj_mem hN (hd.mem _ _)) _
    refine (h.comp_left ((projLinear n N').comp (inclLinear n N))).congr hball fun q hq ↦ ?_
    simp only [hval _ q (mem_prod.1 hq).1, ContinuousLinearMap.comp_apply]
  injective s x y h := by
    have h' := Φ.injOn (base s) (u s) (proj_mem hN (hd.mem x s)) (proj_mem hN (hd.mem y s))
      (Function.LeftInverse.injective projLinear_inclLinear h)
    refine d.injective s ?_
    have := congrArg (inclLinear n N) h'
    rwa [inclLinear_projLinear_of_mem hN (p := (d.toFun x s, base s)) (hd.mem x s),
      inclLinear_projLinear_of_mem hN (p := (d.toFun y s, base s)) (hd.mem y s)] at this
  det_ne_zero q := by
    rw [ContinuousMap.coe_mk, Matrix.det_mul]
    exact mul_ne_zero (Φ.det_transition_ne_zero hN _) (d.det_ne_zero q)
  homotopy_zero p := by
    rw [ContinuousMap.coe_mk, zero_mul, d.homotopy_zero, mul_one]
    refine Φ.transition_eq_one hN (hpath _) fun v hv ↦ ?_
    exact Φ.apply_zero (v, base p.2) hv

/-- The moved family lies in the member over the moved parameters. -/
theorem liesIn_discMap (hpath : ∀ s, path (s, 0) = s) (hd : d.LiesIn T base)
    (u : C(TopologicalSimplex l, I)) :
    (Φ.discMap hN hpath hd u).LiesIn T (path.comp (base.prodMk u)) := by
  refine ⟨fun x s ↦ (Φ.point hN (⟨_, hd.mem x s⟩, u s)).2, fun N' x s e ↦ ?_⟩
  set q : T.carrier × I := (⟨(d.toFun x s, base s), hd.mem x s⟩, u s)
  set L := (projLinear n N').comp (inclLinear n N)
  have hf := (d.smooth N).hasFDerivAt (q := (x.1, s)) ⟨x.2, trivial⟩
  have hq : discExtend (fun x s ↦ projLinear n N (d.toFun x s)) (x.1, s) =
      projLinear n N q.1.1.1 := discExtend_coe _ x s
  have hg : HasFDerivAt (fun v ↦ Φ.toFun (v, (base s, u s)))
      (fibreDeriv Φ.toFun (projLinear n N q.1.1.1, (base s, u s)))
      (discExtend (fun x s ↦ projLinear n N (d.toFun x s)) (x.1, s)) :=
    hq.symm ▸ Φ.isSmoothAlongFibres.hasFDerivAt (Φ.mem_domain _ (proj_mem hN q.1.2) (u s))
  have hD : fibreDeriv (discExtend fun x s ↦
      projLinear n N' ((Φ.discMap hN hpath hd u).toFun x s)) (x.1, s) =
      L.comp ((fibreDeriv Φ.toFun (projLinear n N q.1.1.1, (base s, u s))).comp
        (fibreDeriv (discExtend fun x s ↦ projLinear n N (d.toFun x s)) (x.1, s))) := by
    refine ((L.hasFDerivAt.comp x.1 (hg.comp x.1 hf)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds x.2) fun y hy ↦ ?_)).fderiv
    refine (discExtend_coe _ ⟨y, hy⟩ s).trans ?_
    show _ = L (Φ.toFun (discExtend _ (y, s), (base s, u s)))
    rw [(discExtend_coe _ ⟨y, hy⟩ s : discExtend (fun x s ↦ projLinear n N (d.toFun x s)) (y, s) =
      projLinear n N (d.toFun ⟨y, hy⟩ s))]
    rfl
  rw [hD]
  simp only [ContinuousLinearMap.comp_apply, hd.2 N x s e, map_sum, map_smul]
  show ∑ v, d.homotopy ((x, s), 1) v e • L (fibreDeriv Φ.toFun _ (frame q.1 v)) = ∑ w,
    (Φ.transition hN (q.1, 1 * u s) * d.homotopy ((x, s), 1)) w e • _
  have hfr : ∀ v, fibreDeriv Φ.toFun (projLinear n N q.1.1.1, (base s, u s)) (frame q.1 v) =
      ∑ i, Φ.transition hN q i v • frame (Φ.point hN q) i := Φ.fibreDeriv_frame hN q
  simp only [hfr, map_sum, map_smul, Finset.smul_sum, smul_smul, one_mul, Matrix.mul_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mul_comm]
  exact congrArg _ (congrArg (projLinear n N') (inclLinear_frame hN _ w))

/-- A family over parameters whose paths do not move is not moved, and neither is any family at
time zero. -/
theorem discMap_eq_self (hpath : ∀ s, path (s, 0) = s) (hd : d.LiesIn T base)
    (u : C(TopologicalSimplex l, I))
    (h : ∀ s, u s = 0 ∨ ∀ τ, path (base s, τ) = base s) :
    Φ.discMap hN hpath hd u = d := by
  have hfix : ∀ s (t : I) v, (v, base s) ∈ inclPoint N ⁻¹' T.carrier →
      Φ.toFun (v, (base s, t * u s)) = v := fun s t v hv ↦ by
    rcases h s with h | h
    · rw [h, mul_zero]
      exact Φ.apply_zero (v, base s) hv
    · exact Φ.stationary (v, base s) hv h _
  have hpath' : ∀ s (t : I), path (base s, t * u s) = base s := fun s t ↦ by
    rcases h s with h | h
    · rw [h, mul_zero, hpath]
    · exact h _
  refine DiscMap.ext (funext fun x ↦ funext fun s ↦ ?_) (ContinuousMap.ext fun q ↦ ?_)
  · show inclLinear n N (Φ.toFun _) = _
    have := hfix s 1 _ (proj_mem hN (hd.mem x s))
    rw [one_mul] at this
    rw [this]
    exact inclLinear_projLinear_of_mem hN (p := (d.toFun x s, base s)) (hd.mem x s)
  · show Φ.transition hN _ * d.homotopy q = _
    rw [Φ.transition_eq_one hN (hpath' _ _) (hfix _ _), one_mul]

/-- Moving commutes with precomposition by a rectilinear embedding. -/
theorem discMap_precomp (hpath : ∀ s, path (s, 0) = s) (hd : d.LiesIn T base)
    (u : C(TopologicalSimplex l, I))
    (f : RectilinearFamily n (SegalGamma.mk 1) (SegalGamma.mk 1) l) (hf : f.IsActive) :
    Φ.discMap hN hpath (hd.precomp f hf) u = (Φ.discMap hN hpath hd u).precomp f hf := by
  refine DiscMap.ext rfl (ContinuousMap.ext fun q ↦ ?_)
  simp only [discMap, DiscMap.precomp, DiscMap.precompHomotopy, ContinuousMap.coe_mk]
  exact Matrix.mul_smul _ _ _

end FibreTransport

end Canon.Bordism
