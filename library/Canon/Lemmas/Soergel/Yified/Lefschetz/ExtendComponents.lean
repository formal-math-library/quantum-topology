import Canon.Lemmas.Soergel.Yified.LastVariable
import Canon.Lemmas.Soergel.Extension
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The components of the cohomology of a complex with a variable added

The Hochschild cohomology of `M[x]` over `n + 1` variables is the sum of copies of that of `M`,
one for every power of `x` and each of `1` and the exterior generator of the last variable; the
polynomials in the variables of `ι` are the sum of copies of those in the variables other than one
of them, one for every power of it.

## Main definitions

* `Soergel.BimoduleComplex.hhInclusion`, `Soergel.BimoduleComplex.hhProj`: the components.
* `Soergel.yInclusion`, `Soergel.yProj`: the components of the polynomials.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The coefficients times `x ^ p`. -/
abbrev singleExtend (p : ℕ) : M.carrier →ₗ[k] M.extend.carrier :=
  Finsupp.lsingle p

/-- The coefficient of `x ^ p`. -/
abbrev coeffExtend (p : ℕ) : M.extend.carrier →ₗ[k] M.carrier :=
  Finsupp.lapply p

theorem extend_theta_last : M.extend.theta (Fin.last n) = 0 := by
  rw [theta, extend_xl_last_eq_xr_last, sub_self]

theorem singleExtend_theta (p : ℕ) (i : Fin n) (v : M.carrier) :
    M.singleExtend p (M.theta i v) = M.extend.theta i.castSucc (M.singleExtend p v) := by
  rw [theta_apply, theta_apply, extend_xl_castSucc, extend_xr_castSucc, map_sub]
  exact congrArg₂ (· - ·) (Finsupp.mapRange_single (hf := map_zero _)).symm
    (Finsupp.mapRange_single (hf := map_zero _)).symm

theorem coeffExtend_theta (p : ℕ) (i : Fin n) (u : M.extend.carrier) :
    M.coeffExtend p (M.extend.theta i.castSucc u) = M.theta i (M.coeffExtend p u) := by
  rw [theta_apply, theta_apply, extend_xl_castSucc, extend_xr_castSucc, map_sub]
  rfl

/-- The cochains of `M` times `x ^ p`, and times the generator of the last variable if `e`. -/
def coeffInclusion (e : Bool) (p : ℕ) :
    (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin (n + 1)) → M.extend.carrier) :=
  cond e (inLast k M.extend.carrier) (inRest k M.extend.carrier) ∘ₗ
    LinearMap.compLeft (M.singleExtend p) _

/-- The coefficient of `x ^ p` on the sets that contain the last variable if `e`, and on the
others if not. -/
def coeffProj (e : Bool) (p : ℕ) :
    (Finset (Fin (n + 1)) → M.extend.carrier) →ₗ[k] (Finset (Fin n) → M.carrier) :=
  LinearMap.compLeft (M.coeffExtend p) _ ∘ₗ
    cond e (restrictLast k M.extend.carrier) (restrictFamily k M.extend.carrier (Fin.last n))

theorem koszulD_coeffInclusion (e : Bool) (p : ℕ) (c : Finset (Fin n) → M.carrier) :
    M.extend.koszulD (M.coeffInclusion e p c) = M.coeffInclusion e p (M.koszulD c) := by
  have h := koszulDInit_compLeft_castSucc (N := M.extend) (M.singleExtend_theta p) c
  cases e
  · simp only [coeffInclusion, cond_false, LinearMap.comp_apply, koszulD_inRest, h,
      extend_theta_last]
    refine add_eq_left.mpr ?_
    rw [show LinearMap.compLeft (0 : M.extend.carrier →ₗ[k] M.extend.carrier) (Finset (Fin n))
      (LinearMap.compLeft (M.singleExtend p) _ c) = 0 from rfl, map_zero, map_zero]
  · simp only [coeffInclusion, cond_true, LinearMap.comp_apply, koszulD_inLast, h]

theorem koszulD_coeffProj (e : Bool) (p : ℕ) (φ : Finset (Fin (n + 1)) → M.extend.carrier) :
    M.koszulD (M.coeffProj e p φ) = M.coeffProj e p (M.extend.koszulD φ) := by
  cases e
  · simp only [coeffProj, cond_false, LinearMap.comp_apply, restrictFamily_last_koszulD,
      koszulD_compLeft_castSucc (N := M.extend) (M.coeffExtend_theta p)]
  · simp only [coeffProj, cond_true, LinearMap.comp_apply, restrictLast_koszulD,
      extend_theta_last, map_add,
      koszulD_compLeft_castSucc (N := M.extend) (M.coeffExtend_theta p)]
    refine (add_eq_left.mpr ?_).symm
    rw [show LinearMap.compLeft (0 : M.extend.carrier →ₗ[k] M.extend.carrier) (Finset (Fin n))
      (restrictFamily k M.extend.carrier (Fin.last n) φ) = 0 from rfl, map_zero, map_zero]

theorem coeffProj_coeffInclusion (e e' : Bool) (p p' : ℕ) (c : Finset (Fin n) → M.carrier) :
    M.coeffProj e p (M.coeffInclusion e' p' c) = if e = e' ∧ p = p' then c else 0 := by
  have h : LinearMap.compLeft (M.coeffExtend p) (Finset (Fin n))
      (LinearMap.compLeft (M.singleExtend p') _ c) = if p = p' then c else 0 := by
    funext J
    change (Finsupp.single p' (c J) : ℕ →₀ M.carrier) p = _
    rw [Finsupp.single_apply]
    by_cases hp : p = p'
    · simp [hp]
    · simp [hp, Ne.symm hp]
  cases e <;> cases e' <;>
    simp only [coeffProj, coeffInclusion, cond_false, cond_true, LinearMap.comp_apply,
      restrictFamily_inRest, restrictFamily_inLast, restrictLast_inRest, restrictLast_inLast,
      map_zero, h] <;> simp

/-- The components of the cohomology: the inclusions. -/
def hhInclusion (e : Bool) (p : ℕ) :
    M.HochschildTotal Finset.univ →ₗ[k] M.extend.HochschildTotal Finset.univ :=
  cochainMap (M.coeffInclusion e p) (M.koszulD_coeffInclusion e p)

/-- The components of the cohomology: the projections. -/
def hhProj (e : Bool) (p : ℕ) :
    M.extend.HochschildTotal Finset.univ →ₗ[k] M.HochschildTotal Finset.univ :=
  cochainMap (M.coeffProj e p) (M.koszulD_coeffProj e p)

theorem hhProj_hhInclusion (e e' : Bool) (p p' : ℕ) (z : M.HochschildTotal Finset.univ) :
    M.hhProj e p (M.hhInclusion e' p' z) = if e = e' ∧ p = p' then z else 0 := by
  obtain ⟨φ, rfl⟩ := M.totalClass_surjective z
  rw [hhInclusion, hhProj, cochainMap_totalClass, cochainMap_totalClass]
  simp only [coeffProj_coeffInclusion]
  split_ifs
  · rfl
  · exact map_zero M.totalClass

theorem sum_singleExtend_coeffExtend {s : Finset ℕ} {u : M.extend.carrier}
    (hs : ∀ q, q ∉ s → M.coeffExtend q u = 0) :
    ∑ p ∈ s, M.singleExtend p (M.coeffExtend p u) = u := by
  refine (Finsupp.sum_of_support_subset (show ℕ →₀ M.carrier from u) (fun q hq => ?_)
    (fun p v => M.singleExtend p v) fun p _ => map_zero _).symm.trans (Finsupp.sum_single _)
  exact by_contra fun h => Finsupp.mem_support_iff.mp hq (hs q h)

theorem sum_coeffInclusion_coeffProj {s : Finset ℕ} {φ : Finset (Fin (n + 1)) → M.extend.carrier}
    (hs : ∀ I q, q ∉ s → M.coeffExtend q (φ I) = 0) :
    ∑ p ∈ s, (M.coeffInclusion true p (M.coeffProj true p φ) +
      M.coeffInclusion false p (M.coeffProj false p φ)) = φ := by
  refine ext_last (k := k) (funext fun J => ?_) (funext fun J => ?_)
  · simp only [coeffProj, coeffInclusion, cond_false, cond_true, LinearMap.comp_apply, map_sum,
      map_add, restrictFamily_inLast, restrictFamily_inRest, zero_add, Finset.sum_apply]
    exact M.sum_singleExtend_coeffExtend (hs _)
  · simp only [coeffProj, coeffInclusion, cond_false, cond_true, LinearMap.comp_apply, map_sum,
      map_add, restrictLast_inLast, restrictLast_inRest, add_zero, Finset.sum_apply]
    exact M.sum_singleExtend_coeffExtend (hs _)

theorem exists_sum_hhInclusion_hhProj (z : M.extend.HochschildTotal Finset.univ) :
    ∃ s : Finset ℕ, z = ∑ p ∈ s, ∑ e, M.hhInclusion e p (M.hhProj e p z) := by
  classical
  obtain ⟨φ, rfl⟩ := M.extend.totalClass_surjective z
  refine ⟨Finset.univ.biUnion fun I => (show ℕ →₀ M.carrier from φ.1 I).support, ?_⟩
  simp only [hhInclusion, hhProj, cochainMap_totalClass, ← map_sum]
  refine congrArg M.extend.totalClass (Subtype.ext ?_)
  simp only [AddSubmonoidClass.coe_finsetSum, Fintype.sum_bool, AddMemClass.coe_add]
  refine (M.sum_coeffInclusion_coeffProj fun I q hq => ?_).symm
  refine Finsupp.notMem_support_iff.mp fun h => hq ?_
  exact Finset.mem_biUnion.mpr ⟨I, Finset.mem_univ _, h⟩

/-- An operator that maps the coefficient of `x ^ p` to that of `x ^ p'`, on the inclusions. -/
theorem hochschildEnd_comp_hhInclusion {f : M.biCentralizer} {g : M.extend.biCentralizer}
    {p p' : ℕ} (h : ∀ v, g.1 (M.singleExtend p v) = M.singleExtend p' (f.1 v)) (e : Bool) :
    M.extend.hochschildEnd Finset.univ g ∘ₗ M.hhInclusion e p =
      M.hhInclusion e p' ∘ₗ M.hochschildEnd Finset.univ f := by
  refine totalClass_ext fun φ => ?_
  simp only [LinearMap.comp_apply, hhInclusion]
  rw [hochschildEnd_totalClass f φ (by rw [LinearMap.mem_ker, koszulD_compLeft_of_mem f.2,
      LinearMap.mem_ker.mp φ.2, map_zero]), cochainMap_totalClass, cochainMap_totalClass,
    hochschildEnd_totalClass g _ (by rw [LinearMap.mem_ker, koszulD_compLeft_of_mem g.2,
      koszulD_coeffInclusion, LinearMap.mem_ker.mp φ.2, map_zero, map_zero])]
  refine congrArg M.extend.totalClass (Subtype.ext ?_)
  cases e <;>
    simp only [coeffInclusion, cond_false, cond_true, LinearMap.comp_apply, ← inRest_compLeft,
      ← inLast_compLeft] <;>
    exact congrArg _ (funext fun J => h _)

/-- An operator that acts on the coefficients, on the projections. -/
theorem hochschildEnd_comp_hhProj {f : M.biCentralizer} {g : M.extend.biCentralizer} {p : ℕ}
    (h : ∀ u, M.coeffExtend p (g.1 u) = f.1 (M.coeffExtend p u)) (e : Bool) :
    M.hochschildEnd Finset.univ f ∘ₗ M.hhProj e p =
      M.hhProj e p ∘ₗ M.extend.hochschildEnd Finset.univ g := by
  refine totalClass_ext fun φ => ?_
  simp only [LinearMap.comp_apply, hhProj]
  rw [hochschildEnd_totalClass g φ (by rw [LinearMap.mem_ker, koszulD_compLeft_of_mem g.2,
      LinearMap.mem_ker.mp φ.2, map_zero]), cochainMap_totalClass, cochainMap_totalClass,
    hochschildEnd_totalClass f _ (by rw [LinearMap.mem_ker, koszulD_compLeft_of_mem f.2,
      koszulD_coeffProj, LinearMap.mem_ker.mp φ.2, map_zero, map_zero])]
  refine congrArg M.totalClass (Subtype.ext ?_)
  cases e <;>
    simp only [coeffProj, cond_false, cond_true, LinearMap.comp_apply,
      restrictFamily_compLeft, restrictLast_compLeft] <;>
    exact (funext fun J => (h _).symm)

/-- The Hochschild degree of a component. -/
def componentDegree (e : Bool) : ℤ := cond e 1 0

theorem coeffInclusion_mem_hochschildCochain (e : Bool) (p : ℕ) {a j b : ℤ}
    {c : Finset (Fin n) → M.carrier} (hc : c ∈ M.hochschildCochain a j b) :
    M.coeffInclusion e p c ∈ M.extend.hochschildCochain
      (a + 2 * p - 2 * componentDegree e) (j + componentDegree e) b := by
  have hs : ∀ J, Finsupp.single p (c J) ∈ M.extendPiece (a + 2 * j + 2 * p) b := fun J =>
    M.single_mem_extendPiece p (hc J).1
  intro I
  rw [show a + 2 * (p : ℤ) - 2 * componentDegree e + 2 * (j + componentDegree e) =
    a + 2 * j + 2 * p by ring]
  cases e <;> by_cases hI : Fin.last n ∈ I <;>
    simp only [coeffInclusion, componentDegree, cond_false, cond_true, LinearMap.comp_apply]
  · rw [inRest_apply_of_mem hI]
    exact ⟨zero_mem _, fun _ => rfl⟩
  · rw [inRest_apply_of_notMem hI]
    refine ⟨hs _, fun hj => ?_⟩
    rw [LinearMap.compLeft_apply, Function.comp_apply, (hc _).2 ?_, map_zero]
    rw [card_filter_succAbove_of_notMem hI]
    simpa using hj
  · rw [inLast_apply_of_mem hI]
    refine ⟨hs _, fun hj => ?_⟩
    rw [LinearMap.compLeft_apply, Function.comp_apply, (hc _).2 ?_, map_zero]
    have := card_filter_succAbove_of_mem hI
    omega
  · rw [inLast_apply_of_notMem hI]
    exact ⟨zero_mem _, fun _ => rfl⟩

theorem coeffProj_mem_hochschildCochain (e : Bool) (p : ℕ) {a j b : ℤ}
    {φ : Finset (Fin (n + 1)) → M.extend.carrier} (hφ : φ ∈ M.extend.hochschildCochain a j b) :
    M.coeffProj e p φ ∈ M.hochschildCochain
      (a - 2 * p + 2 * componentDegree e) (j - componentDegree e) b := by
  intro J
  have h : ∀ I, M.coeffExtend p (φ I) ∈ M.piece (a + 2 * j - 2 * p) b := fun I => (hφ I).1 p
  rw [show a - 2 * (p : ℤ) + 2 * componentDegree e + 2 * (j - componentDegree e) =
    a + 2 * j - 2 * p by ring]
  cases e <;> simp only [coeffProj, componentDegree, cond_false, cond_true, LinearMap.comp_apply]
  · refine ⟨h _, fun hj => ?_⟩
    rw [LinearMap.compLeft_apply, Function.comp_apply, restrictFamily_apply, (hφ _).2 ?_,
      map_zero]
    simpa using hj
  · refine ⟨h _, fun hj => ?_⟩
    rw [LinearMap.compLeft_apply, Function.comp_apply, restrictLast_apply, (hφ _).2 ?_, map_zero]
    rw [Finset.card_insert_of_notMem (last_notMem_map J), Finset.card_map]
    push_cast
    omega

theorem hhInclusion_mem_hochschildPiece (e : Bool) (p : ℕ) {a j b : ℤ}
    {z : M.HochschildTotal Finset.univ} (hz : z ∈ M.hochschildPiece Finset.univ a j b) :
    M.hhInclusion e p z ∈ M.extend.hochschildPiece Finset.univ
      (a + 2 * p - 2 * componentDegree e) (j + componentDegree e) b := by
  obtain ⟨φ, hφ, rfl⟩ := mem_hochschildPiece_totalClass hz
  rw [hhInclusion, cochainMap_totalClass]
  exact totalClass_mem_hochschildPiece (M.coeffInclusion_mem_hochschildCochain e p hφ)

theorem hhProj_mem_hochschildPiece (e : Bool) (p : ℕ) {a j b : ℤ}
    {z : M.extend.HochschildTotal Finset.univ}
    (hz : z ∈ M.extend.hochschildPiece Finset.univ a j b) :
    M.hhProj e p z ∈ M.hochschildPiece Finset.univ
      (a - 2 * p + 2 * componentDegree e) (j - componentDegree e) b := by
  obtain ⟨φ, hφ, rfl⟩ := mem_hochschildPiece_totalClass hz
  rw [hhProj, cochainMap_totalClass]
  exact totalClass_mem_hochschildPiece (M.coeffProj_mem_hochschildCochain e p hφ)

end BimoduleComplex

section Polynomial

variable (k : Type) [CommRing k] {ι : Type} (c₀ : ι)

/-- The polynomials in the variables other than `c₀`, times `X c₀ ^ q`. -/
def yInclusion (q : ℕ) : MvPolynomial {c // c ≠ c₀} k →ₗ[k] MvPolynomial ι k :=
  LinearMap.mulRight k (MvPolynomial.X c₀ ^ q) ∘ₗ
    (MvPolynomial.rename (Subtype.val : {c // c ≠ c₀} → ι)).toLinearMap

/-- The coefficient of `X c₀ ^ q`. -/
def yProj (q : ℕ) : MvPolynomial ι k →ₗ[k] MvPolynomial {c // c ≠ c₀} k :=
  (MvPolynomial.basisMonomials ι k).constr k fun m =>
    if m c₀ = q then MvPolynomial.monomial (m.subtypeDomain fun c => c ≠ c₀) 1 else 0

variable {k c₀}

theorem yInclusion_apply (q : ℕ) (P : MvPolynomial {c // c ≠ c₀} k) :
    yInclusion k c₀ q P = MvPolynomial.rename Subtype.val P * MvPolynomial.X c₀ ^ q :=
  rfl

theorem yInclusion_monomial (q : ℕ) (m : {c // c ≠ c₀} →₀ ℕ) :
    yInclusion k c₀ q (MvPolynomial.monomial m 1) =
      MvPolynomial.monomial (m.mapDomain Subtype.val + Finsupp.single c₀ q) 1 := by
  rw [yInclusion_apply, MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, one_mul]

theorem yProj_monomial (q : ℕ) (m : ι →₀ ℕ) :
    yProj k c₀ q (MvPolynomial.monomial m 1) =
      if m c₀ = q then MvPolynomial.monomial (m.subtypeDomain fun c => c ≠ c₀) 1 else 0 := by
  have h : MvPolynomial.monomial m (1 : k) = MvPolynomial.basisMonomials ι k m := rfl
  rw [yProj, h, Module.Basis.constr_basis]

theorem mapDomain_val_apply_self (m : {c // c ≠ c₀} →₀ ℕ) :
    m.mapDomain Subtype.val c₀ = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨c, hc⟩ => c.2 hc

theorem yProj_yInclusion (q q' : ℕ) (P : MvPolynomial {c // c ≠ c₀} k) :
    yProj k c₀ q (yInclusion k c₀ q' P) = if q = q' then P else 0 := by
  suffices h : yProj k c₀ q ∘ₗ yInclusion k c₀ q' =
      if q = q' then LinearMap.id else 0 by
    have := LinearMap.congr_fun h P
    split_ifs at this ⊢ <;> simpa using this
  refine (MvPolynomial.basisMonomials _ k).ext fun m => ?_
  rw [MvPolynomial.coe_basisMonomials, LinearMap.comp_apply, yInclusion_monomial, yProj_monomial,
    Finsupp.add_apply, mapDomain_val_apply_self, zero_add, Finsupp.single_eq_same]
  by_cases h : q = q'
  · rw [if_pos h.symm, if_pos h, LinearMap.id_apply]
    congr 2
    ext c
    simp [Finsupp.mapDomain_apply Subtype.val_injective, Finsupp.single_eq_of_ne c.2]
  · rw [if_neg (Ne.symm h), if_neg h, LinearMap.zero_apply]

/-- An exponent is its part away from `c₀` and its value at `c₀`. -/
theorem mapDomain_val_add_single (m : ι →₀ ℕ) :
    (m.subtypeDomain fun c => c ≠ c₀).mapDomain Subtype.val + Finsupp.single c₀ (m c₀) = m := by
  classical
  ext c
  rcases eq_or_ne c c₀ with rfl | h
  · simp [mapDomain_val_apply_self]
  · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h, add_zero]
    exact Finsupp.mapDomain_apply Subtype.val_injective
      (m.subtypeDomain fun c => c ≠ c₀) ⟨c, h⟩

theorem monomial_eq_yInclusion (m : ι →₀ ℕ) :
    MvPolynomial.monomial m (1 : k) =
      yInclusion k c₀ (m c₀) (MvPolynomial.monomial (m.subtypeDomain fun c => c ≠ c₀) 1) := by
  rw [yInclusion_monomial, mapDomain_val_add_single]

theorem yInclusion_X_mul (q : ℕ) (c : {c // c ≠ c₀}) (P : MvPolynomial {c // c ≠ c₀} k) :
    yInclusion k c₀ q (MvPolynomial.X c * P) = MvPolynomial.X c.1 * yInclusion k c₀ q P := by
  rw [yInclusion_apply, yInclusion_apply, map_mul, MvPolynomial.rename_X, mul_assoc]

theorem yProj_X_mul (q : ℕ) (c : {c // c ≠ c₀}) (P : MvPolynomial ι k) :
    yProj k c₀ q (MvPolynomial.X c.1 * P) = MvPolynomial.X c * yProj k c₀ q P := by
  suffices h : yProj k c₀ q ∘ₗ LinearMap.mulLeft k (MvPolynomial.X c.1) =
      LinearMap.mulLeft k (MvPolynomial.X c) ∘ₗ yProj k c₀ q from LinearMap.congr_fun h P
  refine (MvPolynomial.basisMonomials _ k).ext fun m => ?_
  rw [MvPolynomial.coe_basisMonomials, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, MvPolynomial.X, MvPolynomial.monomial_mul,
    one_mul, yProj_monomial, yProj_monomial, Finsupp.add_apply,
    Finsupp.single_eq_of_ne c.2.symm, zero_add]
  split_ifs
  · rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    congr 2
    ext d
    rw [Finsupp.subtypeDomain_apply, Finsupp.add_apply, Finsupp.add_apply]
    refine congrArg (· + m d.1) ?_
    rcases eq_or_ne d c with rfl | h
    · simp
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (Subtype.coe_injective.ne h)]
  · rw [mul_zero]

theorem pderiv_yInclusion_val (q : ℕ) (c : {c // c ≠ c₀}) (P : MvPolynomial {c // c ≠ c₀} k) :
    MvPolynomial.pderiv c.1 (yInclusion k c₀ q P) =
      yInclusion k c₀ q (MvPolynomial.pderiv c P) := by
  rw [yInclusion_apply, yInclusion_apply, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_rename Subtype.val_injective, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_of_ne c.2.symm, mul_zero, mul_zero, add_zero]

theorem pderiv_yInclusion_self (q : ℕ) (P : MvPolynomial {c // c ≠ c₀} k) :
    MvPolynomial.pderiv c₀ (yInclusion k c₀ q P) = (q : k) • yInclusion k c₀ (q - 1) P := by
  classical
  suffices h : (MvPolynomial.pderiv c₀).toLinearMap ∘ₗ yInclusion k c₀ q =
      (q : k) • yInclusion k c₀ (q - 1) from LinearMap.congr_fun h P
  refine (MvPolynomial.basisMonomials _ k).ext fun m => ?_
  rw [MvPolynomial.coe_basisMonomials, LinearMap.comp_apply, LinearMap.smul_apply,
    yInclusion_monomial, yInclusion_monomial, Derivation.coeFn_coe, MvPolynomial.pderiv_monomial,
    Finsupp.add_apply, mapDomain_val_apply_self, zero_add, Finsupp.single_eq_same, one_mul,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  congr 2
  ext c
  rcases eq_or_ne c c₀ with rfl | h
  · simp [mapDomain_val_apply_self]
  · simp [Finsupp.single_eq_of_ne h]

end Polynomial

end Soergel
