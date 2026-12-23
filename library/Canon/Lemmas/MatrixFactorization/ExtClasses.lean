import Canon.MatrixFactorization.CohomologyFunctor
import Canon.MatrixFactorization.Ext
import Canon.MatrixFactorization.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Classes in the Ext groups of graded factorizations

Facts about the groups `Ext(M, N)` of `Canon.MatrixFactorization.Ext`: when two cocycles have the
same class, the cocycles that come from homomorphisms and homotopies of graded factorizations,
from the two shifts and from factorizations with zero differential, and a criterion, by reduction
modulo the variables, for a cocycle not to be a coboundary.
-/

open CategoryTheory

namespace MatrixFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- Two cocycles of `Hom_R(M, N)` have the same class in `Ext(M, N)` exactly when their difference
is a coboundary. -/
theorem Ext.mk_eq_mk_iff {M N : GradedFactorization ι n w}
    (f g : LinearMap.ker (homDifferential M N)) :
    Ext.mk f = Ext.mk g ↔ (f.1 - g.1) ∈ LinearMap.range (homDifferential M N) := by
  unfold Ext.mk
  rw [Submodule.Quotient.eq]
  rfl

/-- The class of the negative of a cocycle is the negative of its class. -/
theorem Ext.mk_neg {M N : GradedFactorization ι n w} (f : LinearMap.ker (homDifferential M N)) :
    Ext.mk (-f) = -Ext.mk f :=
  rfl

/-- Every class in `Ext(M, N)` is the class of a cocycle. -/
theorem Ext.mk_surjective {M N : GradedFactorization ι n w} :
    Function.Surjective (Ext.mk (M := M) (N := N)) :=
  Submodule.Quotient.mk_surjective _

/-- The identity map is a cocycle of the complex `Hom_R(M, M)`. -/
theorem homDifferential_id (M : GradedFactorization ι n w) :
    homDifferential M M LinearMap.id = 0 := by
  ext m
  simp [homDifferential_apply]

/-- The multiplication by a polynomial is a cocycle of the complex `Hom_R(M, M)`. -/
theorem homDifferential_smul_id (M : GradedFactorization ι n w) (r : MvPolynomial ι ℚ) :
    homDifferential M M (r • LinearMap.id) = 0 := by
  rw [map_smul, homDifferential_id, smul_zero]

/-- On a factorization with at least one basis element the multiplication by a polynomial is the
zero map only for the zero polynomial. -/
theorem smul_id_eq_zero_iff (M : GradedFactorization ι n w) [Nonempty M.Gen]
    (r : MvPolynomial ι ℚ) :
    (r • LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier) = 0 ↔ r = 0 := by
  constructor
  · intro h
    obtain ⟨g⟩ := (inferInstance : Nonempty M.Gen)
    have h1 := congrArg (fun x => M.basis.repr x g) (LinearMap.congr_fun h (M.basis g))
    simpa using h1
  · rintro rfl
    rw [zero_smul]

/-- Between factorizations with zero differentials the complex `Hom_R(M, N)` has zero
differential. -/
theorem homDifferential_eq_zero_of_d_eq_zero {M N : GradedFactorization ι n w} (hM : M.d = 0)
    (hN : N.d = 0) : homDifferential M N = 0 := by
  ext f m
  simp [homDifferential_apply, hM, hN]

/-- Conjugation by the parity signs multiplies a linear map that shifts parity by `ε` by the sign
`(-1)^ε`: it fixes a map that preserves parity. -/
theorem paritySign_comp_comp_of_isGradedMap_zero {M N : GradedFactorization ι n w}
    {f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier} {k : ℤ}
    (hf : IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg f 0 k) :
    N.paritySign ∘ₗ f ∘ₗ M.paritySign = f := by
  refine M.basis.ext fun g => ?_
  apply N.basis.repr.injective
  refine Finsupp.ext fun h => ?_
  simp only [LinearMap.comp_apply, repr_paritySign, paritySign_basis]
  by_cases hp : N.parity h = M.parity g + 0
  · rw [add_zero] at hp
    by_cases hg : M.parity g = 0
    · rw [if_pos hg, if_pos (hp.trans hg), one_mul]
    · rw [if_neg hg, if_neg (fun hh => hg (hp ▸ hh)), map_neg, map_neg, Finsupp.neg_apply]
      ring
  · have h0 := (hf g h).1 hp
    split_ifs <;> simp [h0]

/-- Conjugation by the parity signs changes the sign of a linear map that reverses parity. -/
theorem paritySign_comp_comp_of_isGradedMap_one {M N : GradedFactorization ι n w}
    {f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier} {k : ℤ}
    (hf : IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg f 1 k) :
    N.paritySign ∘ₗ f ∘ₗ M.paritySign = -f := by
  refine M.basis.ext fun g => ?_
  apply N.basis.repr.injective
  refine Finsupp.ext fun h => ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, Finsupp.neg_apply,
    repr_paritySign, paritySign_basis]
  by_cases hp : N.parity h = M.parity g + 1
  · have h2 : ∀ x y : ZMod 2, y = x + 1 → (x = 0 ↔ ¬ y = 0) := by decide
    have := h2 _ _ hp
    by_cases hg : M.parity g = 0
    · rw [if_pos hg, if_neg (this.1 hg)]
      ring
    · rw [if_neg hg, if_pos (not_not.1 (fun hh => hg (this.2 hh)))]
      simp
  · have h0 := (hf g h).1 hp
    split_ifs <;> simp [h0]

/-- A homomorphism of graded factorizations is a cocycle of the complex `Hom_R(M, N)`. -/
theorem homDifferential_hom {M N : GradedFactorization ι n w} (φ : M ⟶ N) :
    homDifferential M N φ.1 = 0 := by
  show N.d ∘ₗ φ.1 - (N.paritySign ∘ₗ φ.1 ∘ₗ M.paritySign) ∘ₗ M.d = 0
  rw [paritySign_comp_comp_of_isGradedMap_zero φ.2.1, φ.2.2, sub_self]

/-- The difference of two homotopic homomorphisms of graded factorizations is a coboundary of the
complex `Hom_R(M, N)`. -/
theorem sub_mem_range_homDifferential_of_homotopic {M N : GradedFactorization ι n w}
    {φ ψ : M ⟶ N} (h : Homotopic φ ψ) :
    φ.1 - ψ.1 ∈ LinearMap.range (homDifferential M N) := by
  obtain ⟨h, hh, e⟩ := h
  refine ⟨h, ?_⟩
  show N.d ∘ₗ h - (N.paritySign ∘ₗ h ∘ₗ M.paritySign) ∘ₗ M.d = _
  rw [paritySign_comp_comp_of_isGradedMap_one hh, e, LinearMap.neg_comp, sub_neg_eq_add, add_comm]

/-- For a linear map `h` between two factorizations, the anticommutator of `h - σ h σ` with the
differentials is the sum of the coboundary of `h` and its conjugate by the parity signs. -/
theorem sub_conj_comp_d_add (M N : GradedFactorization ι n w)
    (h : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier) :
    (h - N.paritySign ∘ₗ h ∘ₗ M.paritySign) ∘ₗ M.d
        + N.d ∘ₗ (h - N.paritySign ∘ₗ h ∘ₗ M.paritySign)
      = homDifferential M N h + N.paritySign ∘ₗ homDifferential M N h ∘ₗ M.paritySign := by
  ext m
  simp only [homDifferential_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
    map_sub, paritySign_paritySign, paritySign_d, map_neg]
  abel

/-- For a linear map `h` between two factorizations, the anticommutator of `h - σ h σ` with the
differentials is the sum of the anticommutator of `h` and its conjugate by the parity signs. -/
theorem sub_conj_comp_d_add' (M N : GradedFactorization ι n w)
    (h : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier) :
    (h - N.paritySign ∘ₗ h ∘ₗ M.paritySign) ∘ₗ M.d
        + N.d ∘ₗ (h - N.paritySign ∘ₗ h ∘ₗ M.paritySign)
      = (h ∘ₗ M.d + N.d ∘ₗ h) + N.paritySign ∘ₗ (h ∘ₗ M.d + N.d ∘ₗ h) ∘ₗ M.paritySign := by
  ext m
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add,
    paritySign_d, map_neg]
  abel

/-- A linear map that preserves parity is a coboundary of the complex `Hom_R(M, N)` exactly when
it is homotopic to zero as a map of the underlying factorizations: of the form `h d + d h` for a
linear map `h`, on which no condition of degree is put. -/
theorem mem_range_homDifferential_iff_of_isGradedMap_zero {M N : GradedFactorization ι n w}
    {f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier} {k : ℤ}
    (hf : IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg f 0 k) :
    f ∈ LinearMap.range (homDifferential M N)
      ↔ ∃ h : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier, f = h ∘ₗ M.d + N.d ∘ₗ h := by
  have hσ : N.paritySign ∘ₗ f ∘ₗ M.paritySign = f := paritySign_comp_comp_of_isGradedMap_zero hf
  have h2 : (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial ι ℚ) * 2 = 1 := by
    rw [← map_ofNat (MvPolynomial.C (σ := ι)) 2, ← map_mul]
    norm_num
  constructor
  · rintro ⟨h, e⟩
    refine ⟨(MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial ι ℚ) •
      (h - N.paritySign ∘ₗ h ∘ₗ M.paritySign), ?_⟩
    rw [LinearMap.smul_comp, LinearMap.comp_smul, ← smul_add, sub_conj_comp_d_add, e, hσ,
      ← two_smul (MvPolynomial ι ℚ), smul_smul, h2, one_smul]
  · rintro ⟨h, e⟩
    refine ⟨(MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial ι ℚ) •
      (h - N.paritySign ∘ₗ h ∘ₗ M.paritySign), ?_⟩
    rw [map_smul, map_sub, homDifferential_conj, sub_neg_eq_add, ← sub_conj_comp_d_add,
      sub_conj_comp_d_add', ← e, hσ, ← two_smul (MvPolynomial ι ℚ), smul_smul, h2, one_smul]

/-- The identity map of the module of `M`, seen as a linear map from `M` to the shifted
factorization `M⟨1⟩`. -/
noncomputable def toShift (M : GradedFactorization ι n w) :
    M.carrier →ₗ[MvPolynomial ι ℚ] M.shift.carrier :=
  LinearMap.id

/-- The identity map of the module of `M`, seen as a linear map from the shifted factorization
`M⟨1⟩` to `M`. -/
noncomputable def ofShift (M : GradedFactorization ι n w) :
    M.shift.carrier →ₗ[MvPolynomial ι ℚ] M.carrier :=
  LinearMap.id

/-- The maps `M → M⟨1⟩ → M` compose to the identity. -/
@[simp]
theorem ofShift_toShift (M : GradedFactorization ι n w) (m : M.carrier) :
    M.ofShift (M.toShift m) = m :=
  rfl

/-- The differential of `M⟨1⟩` is the negative of that of `M`. -/
theorem shift_d_toShift (M : GradedFactorization ι n w) (m : M.carrier) :
    M.shift.d (M.toShift m) = M.toShift (-(M.d m)) :=
  rfl

/-- The parity sign of `M⟨1⟩` is the negative of that of `M`. -/
theorem shift_paritySign_toShift (M : GradedFactorization ι n w) (m : M.carrier) :
    M.shift.paritySign (M.toShift m) = M.toShift (-(M.paritySign m)) := by
  have key : M.shift.paritySign ∘ₗ M.toShift = M.toShift ∘ₗ (-M.paritySign) := by
    refine M.basis.ext fun g => ?_
    have h2 : ∀ x : ZMod 2, (x + 1 = 0 ↔ ¬ x = 0) := by decide
    refine (show M.shift.paritySign (M.toShift (M.basis g))
      = M.shift.paritySign (M.shift.basis g) from rfl).trans ((paritySign_basis M.shift g).trans ?_)
    rw [LinearMap.comp_apply, LinearMap.neg_apply, paritySign_basis M g]
    show (if M.parity g + 1 = 0 then M.toShift (M.basis g) else -M.toShift (M.basis g)) = _
    by_cases hg : M.parity g = 0
    · rw [if_pos hg, if_neg (fun hh => (h2 _).1 hh hg), map_neg]
    · rw [if_neg hg, if_pos ((h2 _).2 hg), neg_neg]
  exact LinearMap.congr_fun key m

/-- The identity map of the module of `M` is a cocycle of the complex `Hom_R(M, M⟨1⟩)`: seen as a
map to the shifted factorization it reverses parity and anticommutes with the differentials. -/
theorem homDifferential_toShift (M : GradedFactorization ι n w) :
    homDifferential M M.shift M.toShift = 0 := by
  ext m
  rw [homDifferential_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, shift_d_toShift, shift_paritySign_toShift,
    paritySign_paritySign, sub_self, LinearMap.zero_apply]

/-- The identity map of the module of `M` is a cocycle of the complex `Hom_R(M⟨1⟩, M)`. -/
theorem homDifferential_ofShift (M : GradedFactorization ι n w) :
    homDifferential M.shift M M.ofShift = 0 := by
  ext m
  have e₁ : M.shift.d m = M.toShift (-(M.d (M.ofShift m))) := rfl
  rw [homDifferential_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, e₁, shift_paritySign_toShift, ofShift_toShift,
    map_neg, paritySign_paritySign, neg_neg, sub_self, LinearMap.zero_apply]

/-- The identity map of the module of `M`, seen as a linear map from `M` to `M{k}`. -/
noncomputable def toGradingShift (M : GradedFactorization ι n w) (k : ℤ) :
    M.carrier →ₗ[MvPolynomial ι ℚ] (M.gradingShift k).carrier :=
  LinearMap.id

/-- The identity map of the module of `M`, seen as a linear map from `M{k}` to `M`. -/
noncomputable def ofGradingShift (M : GradedFactorization ι n w) (k : ℤ) :
    (M.gradingShift k).carrier →ₗ[MvPolynomial ι ℚ] M.carrier :=
  LinearMap.id

/-- The identity map of the module of `M` is a cocycle of the complex `Hom_R(M, M{k})`: the
degrees of the basis elements do not enter the complex. -/
theorem homDifferential_toGradingShift (M : GradedFactorization ι n w) (k : ℤ) :
    homDifferential M (M.gradingShift k) (M.toGradingShift k) = 0 := by
  ext m
  have e : (M.gradingShift k).paritySign (M.toGradingShift k (M.paritySign (M.d m)))
      = M.toGradingShift k (M.paritySign (M.paritySign (M.d m))) := rfl
  have e' : (M.gradingShift k).d (M.toGradingShift k m) = M.toGradingShift k (M.d m) := rfl
  rw [homDifferential_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, e, e', paritySign_paritySign, sub_self,
    LinearMap.zero_apply]

/-- The identity map of the module of `M` is a cocycle of the complex `Hom_R(M{k}, M)`. -/
theorem homDifferential_ofGradingShift (M : GradedFactorization ι n w) (k : ℤ) :
    homDifferential (M.gradingShift k) M (M.ofGradingShift k) = 0 := by
  ext m
  have e : M.paritySign (M.ofGradingShift k
      ((M.gradingShift k).paritySign ((M.gradingShift k).d m)))
      = M.paritySign (M.paritySign (M.d (M.ofGradingShift k m))) := rfl
  rw [homDifferential_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, e, paritySign_paritySign, sub_self,
    LinearMap.zero_apply]

/-- Between factorizations whose reduced differentials vanish, every coboundary of the complex
`Hom_R(M, N)` reduces to zero modulo the variables. -/
theorem reduce_homDifferential_of_dBar_eq_zero {M N : GradedFactorization ι n w}
    (hM : M.dBar = 0) (hN : N.dBar = 0) (h : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier) :
    reduce M.basis N.basis (homDifferential M N h) = 0 := by
  have e₁ : reduce M.basis N.basis (N.d ∘ₗ h) = 0 := by
    rw [reduce_comp M.basis N.basis N.basis]
    show N.dBar ∘ₗ _ = 0
    rw [hN, LinearMap.zero_comp]
  have e₂ : reduce M.basis N.basis (N.paritySign ∘ₗ h ∘ₗ M.paritySign ∘ₗ M.d) = 0 := by
    rw [reduce_comp M.basis N.basis N.basis, reduce_comp M.basis M.basis N.basis,
      reduce_comp M.basis M.basis M.basis]
    show _ ∘ₗ _ ∘ₗ _ ∘ₗ M.dBar = 0
    rw [hM, LinearMap.comp_zero, LinearMap.comp_zero, LinearMap.comp_zero]
  rw [homDifferential_apply, reduce_sub, e₁, e₂, sub_zero]

/-- If the reduced differential of a factorization with at least one basis element vanishes, the
identity map is not a coboundary of the complex `Hom_R(M, M)`: such a factorization is not
contractible. -/
theorem id_notMem_range_homDifferential {M : GradedFactorization ι n w} (hM : M.dBar = 0)
    [Nonempty M.Gen] : LinearMap.id ∉ LinearMap.range (homDifferential M M) := by
  rintro ⟨h, e⟩
  have := reduce_homDifferential_of_dBar_eq_zero hM hM h
  rw [e, reduce_id] at this
  obtain ⟨g⟩ := (inferInstance : Nonempty M.Gen)
  have h1 := LinearMap.congr_fun this (Finsupp.single g 1)
  have h2 := DFunLike.congr_fun h1 g
  simp at h2

/-- A factorization with a finite basis has finite-dimensional cohomology. -/
theorem finiteDimensional_cohomology_of_finite (M : GradedFactorization ι n w) [Finite M.Gen] :
    FiniteDimensional ℚ
      (↥(LinearMap.ker M.dBar) ⧸ (LinearMap.range M.dBar).submoduleOf (LinearMap.ker M.dBar)) :=
  inferInstance

/-- If the differential of a factorization vanishes, so does its reduced differential. -/
theorem dBar_eq_zero_of_d_eq_zero (M : GradedFactorization ι n w) (hd : M.d = 0) :
    M.dBar = 0 := by
  have e := reduce_sub M.basis M.basis (0 : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier) 0
  rw [sub_self, sub_self] at e
  show reduce M.basis M.basis M.d = 0
  rw [hd, e]

/-- A factorization with zero differential and an infinite basis does not have finite-dimensional
cohomology. -/
theorem not_finiteDimensional_cohomology_of_infinite (M : GradedFactorization ι n w)
    (hd : M.d = 0) [Infinite M.Gen] :
    ¬ FiniteDimensional ℚ
      (↥(LinearMap.ker M.dBar) ⧸ (LinearMap.range M.dBar).submoduleOf (LinearMap.ker M.dBar)) := by
  intro hfin
  have h0 : M.dBar = 0 := dBar_eq_zero_of_d_eq_zero M hd
  let φ : (M.Gen →₀ ℚ) →ₗ[ℚ]
      (↥(LinearMap.ker M.dBar) ⧸ (LinearMap.range M.dBar).submoduleOf (LinearMap.ker M.dBar)) :=
    (Submodule.mkQ _) ∘ₗ (LinearMap.codRestrict (LinearMap.ker M.dBar) LinearMap.id
      (fun x => by rw [LinearMap.mem_ker, h0, LinearMap.zero_apply]))
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : (LinearMap.codRestrict (LinearMap.ker M.dBar) LinearMap.id
        (fun x => by rw [LinearMap.mem_ker, h0, LinearMap.zero_apply]) x)
        ∈ (LinearMap.range M.dBar).submoduleOf (LinearMap.ker M.dBar) :=
      (Submodule.Quotient.mk_eq_zero _).1 hx
    obtain ⟨y, hy⟩ := hx'
    have hx0 : x = M.dBar y := hy.symm
    rw [hx0, h0, LinearMap.zero_apply]
  have : FiniteDimensional ℚ (M.Gen →₀ ℚ) := FiniteDimensional.of_injective φ hφ
  have hf : Finite M.Gen := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ))
  exact not_finite M.Gen

/-- The multiplication by a polynomial on a factorization, as a cocycle of the complex
`Hom_R(M, M)`. -/
noncomputable def smulIdCocycle (M : GradedFactorization ι n w) (r : MvPolynomial ι ℚ) :
    LinearMap.ker (homDifferential M M) :=
  ⟨r • LinearMap.id, LinearMap.mem_ker.2 (homDifferential_smul_id M r)⟩

/-- The underlying map of the multiplication cocycle. -/
theorem smulIdCocycle_val (M : GradedFactorization ι n w) (r : MvPolynomial ι ℚ) :
    (smulIdCocycle M r).1 = r • LinearMap.id :=
  rfl

/-- The negative of the multiplication by `r` is the multiplication by `-r`. -/
theorem neg_smulIdCocycle (M : GradedFactorization ι n w) (r : MvPolynomial ι ℚ) :
    -smulIdCocycle M r = smulIdCocycle M (-r) :=
  Subtype.ext (neg_smul r LinearMap.id).symm

/-- The sum of the multiplications by `r` and by `r'` is the multiplication by `r + r'`. -/
theorem smulIdCocycle_add (M : GradedFactorization ι n w) (r r' : MvPolynomial ι ℚ) :
    smulIdCocycle M r + smulIdCocycle M r' = smulIdCocycle M (r + r') :=
  Subtype.ext (add_smul r r' LinearMap.id).symm

/-- The composite of the multiplications by `r` and by `r'` is the multiplication by `r * r'`. -/
theorem cocycleComp_smulIdCocycle (M : GradedFactorization ι n w) (r r' : MvPolynomial ι ℚ) :
    cocycleComp (smulIdCocycle M r) (smulIdCocycle M r') = smulIdCocycle M (r * r') := by
  refine Subtype.ext ?_
  show (r' • LinearMap.id) ∘ₗ (r • LinearMap.id)
    = ((r * r') • LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)
  rw [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, smul_smul, mul_comm]

/-- Between factorizations with zero differentials two cocycles have the same class in `Ext`
only if they are equal. -/
theorem Ext.mk_eq_mk_iff_of_d_eq_zero {M N : GradedFactorization ι n w} (hM : M.d = 0)
    (hN : N.d = 0) (f g : LinearMap.ker (homDifferential M N)) :
    Ext.mk f = Ext.mk g ↔ f.1 = g.1 := by
  have hr : ∀ x, x ∈ LinearMap.range (homDifferential M N) ↔ x = 0 := by
    intro x
    rw [homDifferential_eq_zero_of_d_eq_zero hM hN, LinearMap.range_zero, Submodule.mem_bot]
  rw [Ext.mk_eq_mk_iff, hr, sub_eq_zero]

/-- On a factorization with zero differential and at least one basis element the multiplications
by two polynomials have the same class in `Ext` only for equal polynomials. -/
theorem Ext.mk_smulIdCocycle_eq_iff (M : GradedFactorization ι n w) (hM : M.d = 0)
    [Nonempty M.Gen] (r r' : MvPolynomial ι ℚ) :
    Ext.mk (smulIdCocycle M r) = Ext.mk (smulIdCocycle M r') ↔ r = r' := by
  rw [Ext.mk_eq_mk_iff_of_d_eq_zero hM hM, smulIdCocycle_val, smulIdCocycle_val, ← sub_eq_zero,
    ← sub_smul, smul_id_eq_zero_iff, sub_eq_zero]

/-- The polynomial ring in parity `0` and degree `0` with zero differential, as a factorization
of a potential that is zero. -/
noncomputable def unitFactorization (ι : Type) (n : ℕ) {w : MvPolynomial ι ℚ} (h : 0 = w) :
    GradedFactorization ι n w :=
  (zeroDifferential ι n Unit (fun _ => 0) fun _ => 0).ofEq h

/-- The factorization `unitFactorization ι n h` has at least one basis element. -/
instance (ι : Type) (n : ℕ) {w : MvPolynomial ι ℚ} (h : 0 = w) :
    Nonempty (unitFactorization ι n h).Gen :=
  inferInstanceAs (Nonempty Unit)

/-- The factorization `unitFactorization ι n h` has finitely many basis elements. -/
instance (ι : Type) (n : ℕ) {w : MvPolynomial ι ℚ} (h : 0 = w) :
    Finite (unitFactorization ι n h).Gen :=
  inferInstanceAs (Finite Unit)

end GradedFactorization

end MatrixFactorization
