/-
The algebra of forms on `ℂ^d`: degrees, signs, monomials and pullbacks.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Form
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Algebra of forms

* `HodgeRiemann.Form.mem_gr_iff`: the degree is that of the exterior algebra.
* `HodgeRiemann.Form.mul_comm_of_mem_gr`: graded commutativity.
* `HodgeRiemann.Form.pullback_comp`, `HodgeRiemann.Form.pullback_coordForm`: functoriality.
* `HodgeRiemann.Form.top_pullback`: a linear map multiplies the volume form by its determinant.
-/

open Module

noncomputable section

namespace HodgeRiemann

namespace Form

variable {d e l : ℕ}

@[ext]
theorem ext {f g : Form d} (h : ∀ s, f s = g s) : f = g :=
  funext h

theorem add_apply (f g : Form d) (s : Finset (Coord d)) : (f + g) s = f s + g s :=
  rfl

theorem smul_apply (r : ℝ) (f : Form d) (s : Finset (Coord d)) : (r • f) s = r * f s :=
  rfl

theorem zero_apply (s : Finset (Coord d)) : (0 : Form d) s = 0 :=
  rfl

theorem sum_apply {κ : Type*} (t : Finset κ) (f : κ → Form d) (s : Finset (Coord d)) :
    (∑ i ∈ t, f i) s = ∑ i ∈ t, f i s :=
  Finset.sum_apply s t f

theorem monomial_apply (s t : Finset (Coord d)) :
    monomial s t = if t = s then 1 else 0 :=
  Pi.single_apply s 1 t

/-- A form is the combination of the monomials by its coefficients. -/
theorem sum_smul_monomial (f : Form d) : ∑ s, f s • monomial s = f := by
  ext t
  rw [sum_apply, Finset.sum_eq_single t]
  · rw [smul_apply, monomial_apply, if_pos rfl, mul_one]
  · intro s _ hs
    rw [smul_apply, monomial_apply, if_neg hs.symm, mul_zero]
  · simp

theorem exteriorEquiv_symm_monomial (s : Finset (Coord d)) :
    (exteriorEquiv d).symm (monomial s) = (Pi.basisFun ℝ (Coord d)).ExteriorAlgebra s := by
  rw [LinearEquiv.symm_apply_eq]
  ext t
  rw [monomial_apply]
  exact (if_congr eq_comm rfl rfl).trans (Basis.equivFun_self _ s t).symm

theorem coordForm_eq (a : Coord d) :
    coordForm a = exteriorAlgEquiv d (ExteriorAlgebra.ι ℝ (Pi.single a 1)) := by
  have h := ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun ℝ (Coord d))
    (Finset.card_singleton a)
  rw [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one] at h
  have hm : Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (Finset.card_singleton a)) 0 = a :=
    Finset.mem_singleton.mp ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (Set.powersetCard.ofCard (Finset.card_singleton a)) _).mp (Set.mem_range_self 0))
  rw [Function.comp_apply, hm, Pi.basisFun_apply] at h
  rw [coordForm, ← h, ← exteriorEquiv_symm_monomial]
  exact ((exteriorEquiv d).apply_symm_apply _).symm

theorem coordForm_mul_self (a : Coord d) : coordForm a * coordForm a = 0 := by
  rw [coordForm_eq, ← map_mul (exteriorAlgEquiv d), ExteriorAlgebra.ι_sq_zero, map_zero]

theorem coordForm_mul_coordForm (a b : Coord d) :
    coordForm a * coordForm b = -(coordForm b * coordForm a) := by
  rw [eq_neg_iff_add_eq_zero, coordForm_eq, coordForm_eq, ← map_mul (exteriorAlgEquiv d),
    ← map_mul (exteriorAlgEquiv d), ← map_add (exteriorAlgEquiv d),
    ExteriorAlgebra.ι_add_mul_swap, map_zero]

/-! ### Degrees -/

theorem monomial_mem_gr (s : Finset (Coord d)) : monomial s ∈ gr d s.card := by
  intro t ht
  rw [monomial_apply, if_neg]
  rintro rfl
  exact ht rfl

theorem coordForm_mem_gr (a : Coord d) : coordForm a ∈ gr d 1 := by
  simpa [coordForm] using monomial_mem_gr {a}

/-- The degree of forms is that of the exterior algebra. -/
theorem mem_gr_iff {k : ℕ} {f : Form d} :
    f ∈ gr d k ↔ (exteriorEquiv d).symm f ∈ ⋀[ℝ]^k (Coord d → ℝ) := by
  constructor
  · intro hf
    rw [← sum_smul_monomial f, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_smul]
    by_cases hs : s.card = k
    · rw [exteriorEquiv_symm_monomial, ExteriorAlgebra.basis_apply_ofCard _ hs]
      exact Submodule.smul_mem _ _ (ExteriorAlgebra.ιMulti_range ℝ k ⟨_, rfl⟩)
    · rw [hf s hs, zero_smul]
      exact zero_mem _
  · intro hf
    set b := Pi.basisFun ℝ (Coord d)
    have h := congrArg (fun x : ⋀[ℝ]^k (Coord d → ℝ) => (x : ExteriorAlgebra ℝ (Coord d → ℝ)))
      ((b.exteriorPower k).sum_repr ⟨_, hf⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← ExteriorAlgebra.basis_eq_coe_basis,
      b, ← exteriorEquiv_symm_monomial, ← map_smul, ← map_sum] at h
    rw [← (exteriorEquiv d).symm.injective h]
    refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
    have := monomial_mem_gr (s : Finset (Coord d))
    rwa [show (s : Finset (Coord d)).card = k from s.2] at this

theorem mul_mem_gr {k m : ℕ} {a b : Form d} (ha : a ∈ gr d k) (hb : b ∈ gr d m) :
    a * b ∈ gr d (k + m) := by
  rw [mem_gr_iff] at ha hb ⊢
  rw [symm_mul]
  exact SetLike.mul_mem_graded (A := fun i : ℕ => ⋀[ℝ]^i (Coord d → ℝ)) ha hb

theorem algebraMap_mem_gr (r : ℝ) : algebraMap ℝ (Form d) r ∈ gr d 0 := by
  rw [mem_gr_iff]
  have : (exteriorEquiv d).symm (algebraMap ℝ (Form d) r) = algebraMap ℝ _ r :=
    (exteriorAlgEquiv d).symm.commutes r
  rw [this, ExteriorAlgebra.exteriorPower, pow_zero]
  exact Submodule.algebraMap_mem r

theorem one_mem_gr : (1 : Form d) ∈ gr d 0 := by
  simpa using algebraMap_mem_gr (d := d) 1

theorem ι_mul_of_mem (x : Coord d → ℝ) {m : ℕ} {b : ExteriorAlgebra ℝ (Coord d → ℝ)}
    (hb : b ∈ ⋀[ℝ]^m (Coord d → ℝ)) :
    ExteriorAlgebra.ι ℝ x * b = (-1 : ℝ) ^ m • (b * ExteriorAlgebra.ι ℝ x) := by
  refine Submodule.pow_induction_on_left'
    (C := fun i y _ => ExteriorAlgebra.ι ℝ x * y = (-1 : ℝ) ^ i • (y * ExteriorAlgebra.ι ℝ x))
    _ ?_ ?_ ?_ hb
  · intro r
    rw [pow_zero, one_smul, Algebra.commutes]
  · intro y z i _ _ hy hz
    rw [mul_add, hy, hz, add_mul, smul_add]
  · rintro _ ⟨v, rfl⟩ i y _ hy
    have hxv := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ) x v)
    rw [← mul_assoc, hxv, neg_mul, mul_assoc, hy, mul_smul_comm, mul_assoc, pow_succ', mul_smul,
      neg_one_smul]

/-- Forms commute up to the sign of the product of their degrees. -/
theorem mul_comm_of_mem_gr {k m : ℕ} {a b : Form d} (ha : a ∈ gr d k) (hb : b ∈ gr d m) :
    a * b = (-1 : ℝ) ^ (k * m) • (b * a) := by
  rw [mem_gr_iff] at ha hb
  refine (exteriorEquiv d).symm.injective ?_
  rw [symm_mul, map_smul, symm_mul]
  generalize (exteriorEquiv d).symm a = u at ha
  generalize (exteriorEquiv d).symm b = v at hb
  refine Submodule.pow_induction_on_left'
    (C := fun i y _ => y * v = (-1 : ℝ) ^ (i * m) • (v * y)) _ ?_ ?_ ?_ ha
  · intro r
    rw [zero_mul, pow_zero, one_smul, Algebra.commutes]
  · intro y z i _ _ hy hz
    rw [add_mul, hy, hz, mul_add, smul_add]
  · rintro _ ⟨x, rfl⟩ i y _ hy
    rw [mul_assoc, hy, mul_smul_comm, ← mul_assoc, ι_mul_of_mem x hb, smul_mul_assoc, smul_smul,
      ← pow_add, mul_assoc, Nat.succ_mul]

theorem coordForm_mul {k : ℕ} (a : Coord d) {b : Form d} (hb : b ∈ gr d k) :
    coordForm a * b = (-1 : ℝ) ^ k • (b * coordForm a) := by
  simpa using mul_comm_of_mem_gr (coordForm_mem_gr a) hb

theorem top_eq_zero {k : ℕ} (hk : k ≠ 2 * d) {f : Form d} (hf : f ∈ gr d k) : top d f = 0 :=
  hf Finset.univ <| by
    rw [Finset.card_univ]
    simpa [Fintype.card_prod, mul_comm d 2] using hk.symm

/-! ### Coordinates -/

theorem coordFun_coordVec (a b : Coord d) : coordFun a (coordVec b) = if a = b then 1 else 0 := by
  obtain ⟨i, p, rfl⟩ : ∃ i p, a = toLex (i, p) := ⟨(ofLex a).1, (ofLex a).2, rfl⟩
  obtain ⟨j, q, rfl⟩ : ∃ j q, b = toLex (j, q) := ⟨(ofLex b).1, (ofLex b).2, rfl⟩
  simp only [coordFun, coordVec, ofLex_toLex, LinearMap.comp_apply, LinearMap.proj_apply,
    toLex_inj, Prod.mk.injEq]
  by_cases h : i = j
  · subst h
    rw [Pi.single_eq_same]
    fin_cases p <;> fin_cases q <;> simp
  · rw [Pi.single_eq_of_ne h, map_zero, if_neg fun hab => h hab.1]

theorem sum_coordFun (v : Fin d → ℂ) : ∑ a, coordFun a v • coordVec a = v := by
  funext i
  rw [Finset.sum_apply]
  refine (Equiv.sum_comp (toLex : Fin d × Fin 2 ≃ Coord d)
    (fun a => (coordFun a v • coordVec a) i)).symm.trans ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [Finset.sum_eq_single i]
  · simp [coordFun, coordVec, Pi.single_eq_same, Complex.real_smul, Complex.re_add_im]
  · intro j _ hj
    simp [coordVec, Pi.single_eq_of_ne hj.symm]
  · simp

/-- The coordinates as a linear equivalence. -/
def coordEquiv (d : ℕ) : (Fin d → ℂ) ≃ₗ[ℝ] (Coord d → ℝ) where
  toFun v a := coordFun a v
  map_add' v w := funext fun a => map_add _ _ _
  map_smul' r v := funext fun a => map_smul _ _ _
  invFun x := ∑ a, x a • coordVec a
  left_inv := sum_coordFun
  right_inv x := by
    funext a
    simp [map_sum, coordFun_coordVec]

/-! ### Pullback -/

theorem dualMap_apply (f : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) (x : Coord e → ℝ) (b : Coord d) :
    dualMap f x b = ∑ a, x a * coordFun a (f (coordVec b)) :=
  rfl

theorem sum_dualMap_mul (f : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) (x : Coord e → ℝ) (v : Fin d → ℂ) :
    ∑ b, dualMap f x b * coordFun b v = ∑ a, x a * coordFun a (f v) := by
  conv_rhs => rw [← sum_coordFun v]
  simp only [dualMap_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem dualMap_comp (g : (Fin e → ℂ) →ₗ[ℝ] (Fin l → ℂ)) (f : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) :
    dualMap (g ∘ₗ f) = dualMap f ∘ₗ dualMap g := by
  refine LinearMap.ext fun x => funext fun b => ?_
  exact (sum_dualMap_mul g x (f (coordVec b))).symm

theorem dualMap_id : dualMap (LinearMap.id : (Fin d → ℂ) →ₗ[ℝ] Fin d → ℂ) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun b => ?_
  simp [dualMap_apply, coordFun_coordVec]

theorem pullback_exteriorAlgEquiv (f : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ))
    (x : ExteriorAlgebra ℝ (Coord e → ℝ)) :
    pullback f (exteriorAlgEquiv e x) = exteriorAlgEquiv d (ExteriorAlgebra.map (dualMap f) x) := by
  simp [pullback]

theorem pullback_comp (g : (Fin e → ℂ) →ₗ[ℝ] (Fin l → ℂ)) (f : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) :
    pullback (g ∘ₗ f) = (pullback f).comp (pullback g) := by
  refine AlgHom.ext fun a => ?_
  obtain ⟨x, rfl⟩ := (exteriorAlgEquiv l).surjective a
  rw [AlgHom.comp_apply, pullback_exteriorAlgEquiv, pullback_exteriorAlgEquiv,
    pullback_exteriorAlgEquiv, dualMap_comp, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]

theorem pullback_id : pullback (LinearMap.id : (Fin d → ℂ) →ₗ[ℝ] Fin d → ℂ) = AlgHom.id ℝ _ := by
  refine AlgHom.ext fun a => ?_
  obtain ⟨x, rfl⟩ := (exteriorAlgEquiv d).surjective a
  rw [pullback_exteriorAlgEquiv, dualMap_id, ExteriorAlgebra.map_id]
  rfl

/-- The pullback of a coordinate covector is the differential of the coordinate. -/
theorem pullback_coordForm (f : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) (a : Coord e) :
    pullback f (coordForm a) = ∑ b, coordFun a (f (coordVec b)) • coordForm b := by
  simp only [coordForm_eq]
  have hx : dualMap f (Pi.single a 1) =
      ∑ b, coordFun a (f (coordVec b)) • (Pi.single b 1 : Coord d → ℝ) := by
    funext b
    simp [dualMap_apply, Pi.single_apply, Finset.sum_apply]
  rw [pullback_exteriorAlgEquiv, ExteriorAlgebra.map_apply_ι, hx]
  simp only [map_sum, map_smul]

theorem pullback_mem_gr (f : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) {k : ℕ} {a : Form e}
    (ha : a ∈ gr e k) : pullback f a ∈ gr d k := by
  rw [mem_gr_iff] at ha ⊢
  obtain ⟨x, rfl⟩ := (exteriorAlgEquiv e).surjective a
  rw [pullback_exteriorAlgEquiv]
  change (exteriorAlgEquiv e).symm _ ∈ _ at ha
  change (exteriorAlgEquiv d).symm _ ∈ _
  rw [AlgEquiv.symm_apply_apply] at ha ⊢
  have := Submodule.mem_map_of_mem (f := (ExteriorAlgebra.map (dualMap f)).toLinearMap) ha
  rw [ExteriorAlgebra.exteriorPower, Submodule.map_pow] at this
  have hle : Submodule.map (ExteriorAlgebra.map (dualMap f)).toLinearMap
      (LinearMap.range (ExteriorAlgebra.ι ℝ : (Coord e → ℝ) →ₗ[ℝ] _)) ≤
      LinearMap.range (ExteriorAlgebra.ι ℝ : (Coord d → ℝ) →ₗ[ℝ] _) := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨dualMap f v, (ExteriorAlgebra.map_apply_ι _ v).symm⟩
  exact SetLike.le_def.mp (pow_le_pow_left' hle k) this

theorem J_pullback (f : (Fin d → ℂ) →ₗ[ℂ] (Fin e → ℂ)) (a : Form e) :
    J d (pullback (f.restrictScalars ℝ) a) = pullback (f.restrictScalars ℝ) (J e a) := by
  rw [J, J, ← AlgHom.comp_apply, ← pullback_comp, ← AlgHom.comp_apply, ← pullback_comp]
  congr 2
  exact LinearMap.ext fun v => f.map_smul Complex.I v

theorem det_dualMap (f : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)) :
    LinearMap.det (dualMap f) = LinearMap.det f := by
  rw [← LinearMap.det_conj f (coordEquiv d), ← LinearMap.det_toMatrix',
    ← LinearMap.det_toMatrix', ← Matrix.det_transpose]
  congr 1
  ext a b
  simp [LinearMap.toMatrix'_apply, coordEquiv, dualMap_apply, Pi.single_apply]

/-- A linear map multiplies the volume form by its determinant. -/
theorem top_pullback (f : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)) (a : Form d) :
    top d (pullback f a) = LinearMap.det f * top d a := by
  set B := Pi.basisFun ℝ (Coord d)
  have hcard : (Finset.univ : Finset (Coord d)).card = Fintype.card (Coord d) := Finset.card_univ
  set emb := Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.ofCard (α := Coord d) hcard)
  have hbij : Function.Bijective emb := ⟨emb.injective, fun i =>
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ i).mpr (Finset.mem_univ i)⟩
  set A : (Coord d → ℝ) [⋀^Coord d]→ₗ[ℝ] ℝ :=
    ((top d ∘ₗ (exteriorEquiv d).toLinearMap).compAlternatingMap
      (ExteriorAlgebra.ιMulti ℝ _)).domDomCongr (Equiv.ofBijective emb hbij)
  have hA : ∀ v, A v = top d (exteriorEquiv d (ExteriorAlgebra.ιMulti ℝ _ (v ∘ emb))) :=
    fun v => rfl
  have huniv : exteriorEquiv d (ExteriorAlgebra.ιMulti ℝ _ (B ∘ emb)) = monomial Finset.univ := by
    rw [← LinearEquiv.eq_symm_apply, exteriorEquiv_symm_monomial,
      ExteriorAlgebra.basis_apply_ofCard B hcard]
  have hA1 : A B = 1 := by
    rw [hA, huniv]
    exact (monomial_apply Finset.univ Finset.univ).trans (if_pos rfl)
  have key : top d (pullback f (monomial Finset.univ)) = LinearMap.det f := by
    rw [← huniv]
    change top d (pullback f (exteriorAlgEquiv d _)) = _
    rw [pullback_exteriorAlgEquiv, ExteriorAlgebra.map_apply_ιMulti]
    refine (hA (dualMap f ∘ B)).symm.trans ?_
    rw [A.eq_smul_basis_det B, hA1, one_smul, Basis.det_comp, Basis.det_self, mul_one,
      det_dualMap]
  conv_lhs => rw [← sum_smul_monomial a]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single Finset.univ]
  · rw [key, mul_comm]
    rfl
  · intro s _ hs
    rw [top_eq_zero _ (pullback_mem_gr f (monomial_mem_gr s)), mul_zero]
    intro h
    exact hs ((Finset.card_eq_iff_eq_univ s).mp (by rw [h]; simp [Fintype.card_prod, mul_comm]))
  · simp

theorem det_restrictScalars_complex (f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) :
    LinearMap.det (f.restrictScalars ℝ) = Complex.normSq (LinearMap.det f) := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]

theorem top_pullback_complex (f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (a : Form d) :
    top d (pullback (f.restrictScalars ℝ) a) = Complex.normSq (LinearMap.det f) * top d a := by
  rw [top_pullback, det_restrictScalars_complex]

end Form

end HodgeRiemann
