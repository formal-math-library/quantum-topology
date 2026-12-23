/-
The operator `τ_i` of Lusztig's algebra `f` from the braid automorphism of the quantum group.
-/
import Canon.Lemmas.QuantumGroup.LusztigPositive
import Canon.Lemmas.QuantumGroup.PBW.MonomialForm

/-!
# The braid operator of Lusztig's algebra `f`

Let `C` be a Cartan datum of finite type and identify Lusztig's algebra `f` over `ℚ(q)` with the
positive part `U⁺` of the quantum group `U = U_v(𝔤)` at `v = q⁻¹` by `LusztigAlgebraB.toUq`.  The
braid automorphism `T_i = Uq.braid` of `U` maps the kernel of the skew derivation `derL i` in `U⁺`
onto the kernel of `derR i`, and the anti-involution `σ = Uq.sigma` of `U` exchanges the two
kernels.  Hence `σ ∘ T_i ∘ σ` maps the kernel of `derR i` onto the kernel of `derL i`: this is
Lusztig's `T'_{i,-1}` on the kernel of `r_i` in `f`, with values in the kernel of `_i r`.

## Main definitions and results

* `LusztigAlgebraB.braidInv hC i`: a linear endomorphism `τ_i` of `f` whose values on the kernel
  of `r_i` are those of `σ ∘ T_i ∘ σ` (`LusztigAlgebraB.toUq_braidInv`).  Outside the kernel of
  `r_i` its values depend on the choice of a linear retraction of `f → U` and mean nothing.
* `LusztigAlgebraB.der_braidInv`, `LusztigAlgebraB.exists_braidInv_eq`: `τ_i` maps the kernel of
  `r_i` onto the kernel of `_i r`.
* `LusztigAlgebraB.form_braidInv_braidInv`: `τ_i` preserves Lusztig's form on the kernel of `r_i`.
-/

namespace QuantumGroup

open LusztigFree (vParameter)

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {R : LatticeDatum C Λ}

/-- The anti-involution `σ` preserves every homogeneous part of `U_q(𝔤)`. -/
theorem sigma_mem_gradedPart {μ : Λ} {u : Uq k q R} (hu : u ∈ gradedPart k q R μ) :
    sigma k q R u ∈ gradedPart k q R μ := by
  have key : ∀ l : List (I ⊕ I ⊕ Λ), sigma k q R (l.map (generator k q R)).prod ∈
      gradedPart k q R (l.map (symbolDegree R)).sum := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, sigma_one]
      exact SetLike.GradedOne.one_mem
    | cons s l ih =>
      have hs : sigma k q R (generator k q R s) ∈ gradedPart k q R (symbolDegree R s) := by
        rcases s with i | i | ν
        · show sigma k q R (E k q R i) ∈ gradedPart k q R (R.root i)
          rw [sigma_E]
          exact E_mem_gradedPart k q R i
        · show sigma k q R (F k q R i) ∈ gradedPart k q R (-R.root i)
          rw [sigma_F]
          exact F_mem_gradedPart k q R i
        · show sigma k q R (K k q R ν) ∈ gradedPart k q R 0
          rw [sigma_K]
          exact K_mem_gradedPart k q R (-ν)
      simp only [List.map_cons, List.prod_cons, List.sum_cons, sigma_mul]
      rw [add_comm]
      exact SetLike.mul_mem_graded ih hs
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    exact key l
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

end Uq

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The weighted height of an element of the root lattice with natural coordinates. -/
theorem dHeight_mapRange (ν : I →₀ ℕ) :
    C.dHeight (ν.mapRange Int.ofNat rfl) = ((ν.sum fun i m => m * C.d i : ℕ) : ℤ) := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapRange_add (by intro a b; rfl), map_add, hf, hg,
      Finsupp.sum_add_index' (by simp) (by intro i a b; ring)]
    push_cast
    rfl
  | single i n =>
    rw [Finsupp.mapRange_single, dHeight_single, Finsupp.sum_single_index (by simp)]
    push_cast
    rfl

end CartanDatum

namespace LusztigAlgebraB

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-! ### The kernels of the skew derivations -/

/-- The kernel of `r_i` goes to the kernel of `derR i` in the positive part. -/
theorem toUq_mem_kerR (hC : C.IsFiniteType) (i : I) {x : LusztigAlgebraB C}
    (hx : derRight C i x = 0) : toUq hC x ∈ Uq.kerR vParameter (RootDatum.rootLattice C) i :=
  Submodule.mem_inf.2 ⟨toUq_mem_posSub hC x,
    LinearMap.mem_ker.2 (by rw [← toUq_derRight, hx, map_zero])⟩

/-- The kernel of `_i r` goes to the kernel of `derL i` in the positive part. -/
theorem toUq_mem_kerL (hC : C.IsFiniteType) (i : I) {x : LusztigAlgebraB C}
    (hx : der C i x = 0) : toUq hC x ∈ Uq.kerL vParameter (RootDatum.rootLattice C) i :=
  Submodule.mem_inf.2 ⟨toUq_mem_posSub hC x,
    LinearMap.mem_ker.2 (by rw [← toUq_der, hx, map_zero])⟩

/-- Every element of the kernel of `derR i` in the positive part comes from the kernel of
`r_i`. -/
theorem exists_toUq_eq_of_mem_kerR (hC : C.IsFiniteType) (i : I)
    {u : Uq (RatFunc ℚ) vParameter (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.kerR vParameter (RootDatum.rootLattice C) i) :
    ∃ x : LusztigAlgebraB C, derRight C i x = 0 ∧ toUq hC x = u := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hu
  rw [← range_toUq hC] at h1
  obtain ⟨x, rfl⟩ := h1
  refine ⟨x, toUq_injective hC ?_, rfl⟩
  rw [toUq_derRight, map_zero]
  exact LinearMap.mem_ker.1 h2

/-- Every element of the kernel of `derL i` in the positive part comes from the kernel of
`_i r`. -/
theorem exists_toUq_eq_of_mem_kerL (hC : C.IsFiniteType) (i : I)
    {u : Uq (RatFunc ℚ) vParameter (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.kerL vParameter (RootDatum.rootLattice C) i) :
    ∃ x : LusztigAlgebraB C, der C i x = 0 ∧ toUq hC x = u := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hu
  rw [← range_toUq hC] at h1
  obtain ⟨x, rfl⟩ := h1
  refine ⟨x, toUq_injective hC ?_, rfl⟩
  rw [toUq_der, map_zero]
  exact LinearMap.mem_ker.1 h2

/-- The anti-involution `σ` carries the kernel of `derR i` in the positive part into the image
of the kernel of `_i r`. -/
theorem exists_toUq_eq_sigma_of_mem_kerR (hC : C.IsFiniteType) (i : I)
    {u : Uq (RatFunc ℚ) vParameter (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.kerR vParameter (RootDatum.rootLattice C) i) :
    ∃ z : LusztigAlgebraB C, der C i z = 0 ∧
      toUq hC z = Uq.sigma (RatFunc ℚ) vParameter (RootDatum.rootLattice C) u := by
  obtain ⟨x, hx, rfl⟩ := exists_toUq_eq_of_mem_kerR hC i hu
  exact ⟨star C x, by rw [der_star, hx, map_zero], toUq_star hC x⟩

/-- The anti-involution `σ` carries the kernel of `derL i` in the positive part into the image
of the kernel of `r_i`. -/
theorem exists_toUq_eq_sigma_of_mem_kerL (hC : C.IsFiniteType) (i : I)
    {u : Uq (RatFunc ℚ) vParameter (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.kerL vParameter (RootDatum.rootLattice C) i) :
    ∃ z : LusztigAlgebraB C, derRight C i z = 0 ∧
      toUq hC z = Uq.sigma (RatFunc ℚ) vParameter (RootDatum.rootLattice C) u := by
  obtain ⟨x, hx, rfl⟩ := exists_toUq_eq_of_mem_kerL hC i hu
  exact ⟨star C x, by rw [derRight_star, hx, map_zero], toUq_star hC x⟩

/-- The anti-involution `σ` carries the image of the kernel of `r_i` into the kernel of
`derL i`. -/
theorem sigma_toUq_mem_kerL (hC : C.IsFiniteType) (i : I) {x : LusztigAlgebraB C}
    (hx : derRight C i x = 0) :
    Uq.sigma (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (toUq hC x) ∈
      Uq.kerL vParameter (RootDatum.rootLattice C) i := by
  rw [← toUq_star]
  exact toUq_mem_kerL hC i (by rw [der_star, hx, map_zero])

/-! ### The operator `τ_i` -/

/-- The map `f → U_v(𝔤)` has a linear left inverse. -/
theorem exists_leftInverse_toUq (hC : C.IsFiniteType) :
    ∃ s : Uq (RatFunc ℚ) vParameter (RootDatum.rootLattice C) →ₗ[RatFunc ℚ] LusztigAlgebraB C,
      ∀ z : LusztigAlgebraB C, s (toUq hC z) = z := by
  obtain ⟨s, hs⟩ := (toUq (C := C) hC).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (toUq_injective hC))
  exact ⟨s, fun z => LinearMap.congr_fun hs z⟩

/-- The operator `τ_i = T'_{i,-1}` of `f`: a linear endomorphism whose values on the kernel of
`r_i` are those of `σ ∘ T_i ∘ σ`, where `T_i = Uq.braid` and `σ = Uq.sigma`, read in `f` through
a linear left inverse of `f → U_v(𝔤)`.  Its values outside the kernel of `r_i` depend on the
left inverse. -/
noncomputable def braidInv (hC : C.IsFiniteType) (i : I) :
    LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C :=
  Classical.choose (exists_leftInverse_toUq (C := C) hC) ∘ₗ
    Uq.sigma (RatFunc ℚ) vParameter (RootDatum.rootLattice C) ∘ₗ
      (Uq.braid (RatFunc ℚ) vParameter hC inv_mk0_X_pow_ne_one i).toLinearMap ∘ₗ
        Uq.sigma (RatFunc ℚ) vParameter (RootDatum.rootLattice C) ∘ₗ (toUq hC).toLinearMap

/-- On the kernel of `r_i` the operator `τ_i` takes its values in the kernel of `_i r`, and
there it is `σ ∘ T_i ∘ σ`. -/
theorem der_braidInv_and_toUq_braidInv (hC : C.IsFiniteType) (i : I) {x : LusztigAlgebraB C}
    (hx : derRight C i x = 0) :
    der C i (braidInv hC i x) = 0 ∧ toUq hC (braidInv hC i x) =
      Uq.sigma (RatFunc ℚ) vParameter (RootDatum.rootLattice C)
        (Uq.braid (RatFunc ℚ) vParameter hC inv_mk0_X_pow_ne_one i
          (Uq.sigma (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (toUq hC x))) := by
  have h2 := (Uq.isBraidOp_braid hC inv_mk0_X_pow_ne_one i).map_mem_kerR
    (sigma_toUq_mem_kerL hC i hx)
  obtain ⟨z, hz, hzu⟩ := exists_toUq_eq_sigma_of_mem_kerR hC i h2
  have hs : braidInv hC i x = z := by
    have h3 : braidInv hC i x =
        Classical.choose (exists_leftInverse_toUq (C := C) hC) (toUq hC z) := by
      rw [hzu]
      rfl
    rw [h3]
    exact Classical.choose_spec (exists_leftInverse_toUq (C := C) hC) z
  rw [hs]
  exact ⟨hz, hzu⟩

/-- On the kernel of `r_i`, the operator `τ_i` of `f` is `σ ∘ T_i ∘ σ` on the positive part. -/
theorem toUq_braidInv (hC : C.IsFiniteType) (i : I) {x : LusztigAlgebraB C}
    (hx : derRight C i x = 0) :
    toUq hC (braidInv hC i x) =
      Uq.sigma (RatFunc ℚ) _ (RootDatum.rootLattice C)
        (Uq.braid (RatFunc ℚ) _ hC inv_mk0_X_pow_ne_one i
          (Uq.sigma (RatFunc ℚ) _ (RootDatum.rootLattice C) (toUq hC x))) :=
  (der_braidInv_and_toUq_braidInv hC i hx).2

/-- The operator `τ_i` maps the kernel of `r_i` into the kernel of `_i r`. -/
theorem der_braidInv (hC : C.IsFiniteType) (i : I) {x : LusztigAlgebraB C}
    (hx : derRight C i x = 0) : der C i (braidInv hC i x) = 0 :=
  (der_braidInv_and_toUq_braidInv hC i hx).1

/-- The operator `τ_i` maps the kernel of `r_i` onto the kernel of `_i r`. -/
theorem exists_braidInv_eq (hC : C.IsFiniteType) (i : I) {y : LusztigAlgebraB C}
    (hy : der C i y = 0) : ∃ x, derRight C i x = 0 ∧ braidInv hC i x = y := by
  have h1 : Uq.sigma (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (toUq hC y) ∈
      Uq.kerR vParameter (RootDatum.rootLattice C) i := by
    rw [← toUq_star]
    exact toUq_mem_kerR hC i (by rw [derRight_star, hy, map_zero])
  have h2 := (Uq.isBraidOp_braid hC inv_mk0_X_pow_ne_one i).symm_mem_kerL h1
  obtain ⟨x, hx, hxu⟩ := exists_toUq_eq_sigma_of_mem_kerL hC i h2
  refine ⟨x, hx, toUq_injective hC ?_⟩
  rw [toUq_braidInv hC i hx, hxu, Uq.sigma_sigma, AlgEquiv.apply_symm_apply, Uq.sigma_sigma]

/-! ### Homogeneous components -/

/-- The homogeneous components of the image of `f` in `U_v(𝔤)` lie in the image of `f`. -/
theorem degreeProj_toUq_mem_range (hC : C.IsFiniteType) (γ : I →₀ ℤ) (x : LusztigAlgebraB C) :
    Uq.degreeProj (RatFunc ℚ) vParameter (RootDatum.rootLattice C) γ (toUq hC x) ∈
      LinearMap.range (toUq (C := C) hC).toLinearMap := by
  classical
  have hx : x ∈ ⨆ ν : I →₀ ℕ, weightSpace C ν := by
    rw [iSup_weightSpace]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun x =>
    Uq.degreeProj (RatFunc ℚ) vParameter (RootDatum.rootLattice C) γ (toUq hC x) ∈
      LinearMap.range (toUq (C := C) hC).toLinearMap) hx ?_ ?_ ?_
  · intro ν a ha
    rw [Uq.degreeProj_of_mem _ _ _ (toUq_mem_gradedPart hC ha)]
    split_ifs
    · exact LinearMap.mem_range_self _ a
    · exact Submodule.zero_mem _
  · rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  · intro a b ha hb
    rw [map_add, map_add]
    exact Submodule.add_mem _ ha hb

/-- The skew derivation `derR i` commutes with the homogeneous components on the image of
`f`. -/
theorem derRU_degreeProj_toUq (hC : C.IsFiniteType) (i : I) (γ : I →₀ ℤ)
    (x : LusztigAlgebraB C) :
    Uq.derRU vParameter (RootDatum.rootLattice C) i
        (Uq.degreeProj (RatFunc ℚ) vParameter (RootDatum.rootLattice C) γ (toUq hC x)) =
      Uq.degreeProj (RatFunc ℚ) vParameter (RootDatum.rootLattice C)
        (γ - (RootDatum.rootLattice C).root i)
        (Uq.derRU vParameter (RootDatum.rootLattice C) i (toUq hC x)) := by
  classical
  have hx : x ∈ ⨆ ν : I →₀ ℕ, weightSpace C ν := by
    rw [iSup_weightSpace]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun x =>
    Uq.derRU vParameter (RootDatum.rootLattice C) i
        (Uq.degreeProj (RatFunc ℚ) vParameter (RootDatum.rootLattice C) γ (toUq hC x)) =
      Uq.degreeProj (RatFunc ℚ) vParameter (RootDatum.rootLattice C)
        (γ - (RootDatum.rootLattice C).root i)
        (Uq.derRU vParameter (RootDatum.rootLattice C) i (toUq hC x))) hx ?_ ?_ ?_
  · intro ν a ha
    have h1 := toUq_mem_gradedPart hC ha
    have h2 := Uq.derRU_mem_gradedPart inv_mk0_X_pow_ne_one
      (fun _ hx => Uq.eval_E_eq_zero_of_mem_radical hC inv_mk0_X_pow_ne_one hx) i
      (toUq_mem_posSub hC a) h1
    rw [Uq.degreeProj_of_mem _ _ _ h1, Uq.degreeProj_of_mem _ _ _ h2]
    by_cases h : ν.mapRange Int.ofNat rfl = γ
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (fun h' => h (sub_left_injective h')), map_zero]
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]

/-- The homogeneous components of an element of the kernel of `r_i` lie in the kernel of
`r_i`. -/
theorem exists_toUq_eq_degreeProj_of_derRight_eq_zero (hC : C.IsFiniteType) (i : I)
    {x : LusztigAlgebraB C} (hx : derRight C i x = 0) (γ : I →₀ ℤ) :
    ∃ z : LusztigAlgebraB C, derRight C i z = 0 ∧ toUq hC z =
      Uq.degreeProj (RatFunc ℚ) vParameter (RootDatum.rootLattice C) γ (toUq hC x) := by
  obtain ⟨z, hzz⟩ := degreeProj_toUq_mem_range hC γ x
  have hzz' : toUq hC z =
      Uq.degreeProj (RatFunc ℚ) vParameter (RootDatum.rootLattice C) γ (toUq hC x) := hzz
  refine ⟨z, toUq_injective hC ?_, hzz'⟩
  rw [toUq_derRight, map_zero, hzz', derRU_degreeProj_toUq, ← toUq_derRight, hx, map_zero,
    map_zero]

/-- An element of the kernel of `r_i` is a finite sum of elements of the kernel of `r_i` with
homogeneous images in `U_v(𝔤)`. -/
theorem exists_sum_eq_of_derRight_eq_zero (hC : C.IsFiniteType) (i : I) {x : LusztigAlgebraB C}
    (hx : derRight C i x = 0) :
    ∃ (s : Finset (I →₀ ℤ)) (z : (I →₀ ℤ) → LusztigAlgebraB C),
      (∀ γ, toUq hC (z γ) ∈ Uq.gradedPart (RatFunc ℚ) vParameter (RootDatum.rootLattice C) γ) ∧
        (∀ γ, derRight C i (z γ) = 0) ∧ ∑ γ ∈ s, z γ = x := by
  choose z hz hzz using exists_toUq_eq_degreeProj_of_derRight_eq_zero hC i hx
  refine ⟨(Uq.degreeHom (RatFunc ℚ) vParameter (RootDatum.rootLattice C)
    (toUq hC x)).coeff.support, z, fun γ => ?_, hz, toUq_injective hC ?_⟩
  · rw [hzz γ]
    exact Uq.degreeProj_mem γ _
  · rw [map_sum]
    have h := Uq.sum_coeff_degreeHom (RatFunc ℚ) vParameter (RootDatum.rootLattice C)
      (toUq hC x)
    rw [Finsupp.sum] at h
    exact Eq.trans (Finset.sum_congr rfl fun γ _ => hzz γ) h

/-! ### The form -/

/-- Lusztig's form of `f` is the form of `U⁺` up to the factor `v ^ (∑ d_j γ_j)` on the elements
whose image in `U_v(𝔤)` is homogeneous of degree `γ`. -/
theorem form_eq_posForm_of_toUq_mem_gradedPart (hC : C.IsFiniteType) {γ : I →₀ ℤ}
    {z : LusztigAlgebraB C}
    (hz : toUq hC z ∈ Uq.gradedPart (RatFunc ℚ) vParameter (RootDatum.rootLattice C) γ)
    (y : LusztigAlgebraB C) :
    form C z y = ((vParameter ^ C.dHeight γ : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      Uq.posForm vParameter (RootDatum.rootLattice C) (toUq hC z) (toUq hC y) := by
  by_cases hz0 : z = 0
  · simp only [hz0, map_zero, LinearMap.zero_apply, mul_zero]
  · obtain ⟨ν, hν, hzν⟩ := exists_mem_weightSpace_of_toUq_mem_gradedPart hC hz hz0
    rw [form_eq_posForm hC hzν y, ← hν, C.dHeight_mapRange, zpow_natCast,
      Units.val_pow_eq_pow_val]

/-- The form of `U⁺` is invariant under the anti-involution `σ` on the image of `f`. -/
theorem posForm_sigma_sigma (hC : C.IsFiniteType) (a b : LusztigAlgebraB C) :
    Uq.posForm vParameter (RootDatum.rootLattice C)
        (Uq.sigma (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (toUq hC a))
        (Uq.sigma (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (toUq hC b)) =
      Uq.posForm vParameter (RootDatum.rootLattice C) (toUq hC a) (toUq hC b) := by
  have ha : a ∈ ⨆ ν : I →₀ ℕ, weightSpace C ν := by
    rw [iSup_weightSpace]
    exact Submodule.mem_top
  rw [← toUq_star, ← toUq_star]
  refine Submodule.iSup_induction _ (motive := fun a =>
    Uq.posForm vParameter (RootDatum.rootLattice C) (toUq hC (star C a)) (toUq hC (star C b)) =
      Uq.posForm vParameter (RootDatum.rootLattice C) (toUq hC a) (toUq hC b)) ha ?_ ?_ ?_
  · intro ν a ha
    have h1 := form_eq_posForm hC (star_mem_weightSpace C ha) (star C b)
    have h2 := form_eq_posForm hC ha b
    rw [form_star, h2] at h1
    exact (mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero _)) h1).symm
  · rw [map_zero, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  · intro a a' h h'
    simp only [map_add, LinearMap.add_apply, h, h']

/-- `τ_i` moves the degrees of the kernel of `r_i` by the simple reflection `s_i`. -/
theorem toUq_braidInv_mem_gradedPart (hC : C.IsFiniteType) (i : I) {γ : I →₀ ℤ}
    {z : LusztigAlgebraB C}
    (hz : toUq hC z ∈ Uq.gradedPart (RatFunc ℚ) vParameter (RootDatum.rootLattice C) γ)
    (hz' : derRight C i z = 0) :
    toUq hC (braidInv hC i z) ∈ Uq.gradedPart (RatFunc ℚ) vParameter (RootDatum.rootLattice C)
      (C.rootLatticeReflection i γ) := by
  rw [toUq_braidInv hC i hz']
  exact Uq.sigma_mem_gradedPart
    ((Uq.isBraidOp_braid hC inv_mk0_X_pow_ne_one i).map_gradedPart _ _
      (Uq.sigma_mem_gradedPart hz))

/-- `τ_i` preserves the form of an element of the kernel of `r_i` with homogeneous image in
`U_v(𝔤)` and an element of the kernel of `r_i`. -/
theorem form_braidInv_braidInv_of_toUq_mem_gradedPart (hC : C.IsFiniteType) (i : I)
    {γ : I →₀ ℤ} {z y : LusztigAlgebraB C}
    (hz : toUq hC z ∈ Uq.gradedPart (RatFunc ℚ) vParameter (RootDatum.rootLattice C) γ)
    (hz' : derRight C i z = 0) (hy : derRight C i y = 0) :
    form C (braidInv hC i z) (braidInv hC i y) = form C z y := by
  have hZ := sigma_toUq_mem_kerL hC i hz'
  have hY := sigma_toUq_mem_kerL hC i hy
  obtain ⟨a, -, ha⟩ := exists_toUq_eq_of_mem_kerR hC i
    ((Uq.isBraidOp_braid hC inv_mk0_X_pow_ne_one i).map_mem_kerR hZ)
  obtain ⟨b, -, hb⟩ := exists_toUq_eq_of_mem_kerR hC i
    ((Uq.isBraidOp_braid hC inv_mk0_X_pow_ne_one i).map_mem_kerR hY)
  rw [form_eq_posForm_of_toUq_mem_gradedPart hC (toUq_braidInv_mem_gradedPart hC i hz hz'),
    form_eq_posForm_of_toUq_mem_gradedPart hC hz, toUq_braidInv hC i hz', toUq_braidInv hC i hy,
    ← ha, ← hb, posForm_sigma_sigma, ha, hb,
    Uq.posForm_braid_braid hC inv_mk0_X_pow_ne_one i hZ hY,
    ← Uq.posForm_conjK_root (eval_E_eq_zero_iff hC) i (Submodule.mem_inf.1 hZ).1
      (Submodule.mem_inf.1 hY).1,
    Uq.conjK_root_eq_smul i (Uq.sigma_mem_gradedPart hz), map_smul, LinearMap.smul_apply,
    posForm_sigma_sigma, C.dHeight_rootLatticeReflection, smul_eq_mul, ← mul_assoc,
    ← Units.val_mul, ← zpow_add, sub_add_cancel]

/-- The operator `τ_i` preserves Lusztig's form on the kernel of `r_i`. -/
theorem form_braidInv_braidInv (hC : C.IsFiniteType) (i : I) {x y : LusztigAlgebraB C}
    (hx : derRight C i x = 0) (hy : derRight C i y = 0) :
    form C (braidInv hC i x) (braidInv hC i y) = form C x y := by
  obtain ⟨s, z, hz, hz', rfl⟩ := exists_sum_eq_of_derRight_eq_zero hC i hx
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun γ _ =>
    form_braidInv_braidInv_of_toUq_mem_gradedPart hC i (hz γ) (hz' γ) hy

end LusztigAlgebraB

end QuantumGroup
