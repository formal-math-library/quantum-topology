import Canon.Lemmas.Soergel.BlockBimodule.Absorption
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.Symmetrizer.WordAction

/-!
# The bimodule `R ⊗ R` over the polynomials that are symmetric in blocks

For a subalgebra `S` of the polynomial ring `R` in `n` variables that is closed under taking
homogeneous components, `R ⊗_S R` is a graded bimodule, `Soergel.subalgebraTensor`, with `1 ⊗ 1`
in degree zero.  For a colouring `c` of the variables, `Soergel.blockBimodule k c` is the case of
the polynomials that are symmetric in the variables of each colour: it is `R ⊗_{R^P} R` for the
parabolic subgroup `P` with these blocks.

The divided difference of two variables of one colour acts on the left factor and is a descent,
so on `blockBimodule k c ⊗ M` a braid word inside the blocks acts as the shift of the internal
degree by its exponent sum (`Soergel.htpyEquiv_wordTensor_blockBimodule_tensor`,
`Soergel.htpyEquiv_rouquierEH_tensor_blockBimodule`).
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

section Subalgebra

/-- A subalgebra of the polynomial ring is graded when it contains the homogeneous components of
its elements. -/
def IsGradedSubalgebra (S : Subalgebra k (MvPolynomial (Fin n) k)) : Prop :=
  ∀ (a : ℤ) f, f ∈ S → Internal.proj (polyPiece k n) (isInternal_polyPiece k n) a f ∈ S

variable (S : Subalgebra k (MvPolynomial (Fin n) k))

/-- The part of internal degree `a` of `R ⊗_S R`. -/
def subalgebraTensorPiece (a : ℤ) :
    Submodule k (MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k) :=
  Submodule.span k {t | ∃ (p : ℤ) (f g : MvPolynomial (Fin n) k),
    f ∈ polyPiece k n p ∧ g ∈ polyPiece k n (a - p) ∧ f ⊗ₜ[S] g = t}

/-- The canonical map from `R ⊗ R` over the ground ring to `R ⊗_S R`. -/
def subalgebraTensorQuot :
    MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k →ₗ[k]
      MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k :=
  TensorProduct.mapOfCompatibleSMul S k k _ _

/-- The homogeneous relations of `R ⊗_S R`. -/
def subalgebraTensorRel : Set (MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :=
  {t | ∃ (e p q : ℤ) (s f g : MvPolynomial (Fin n) k), s ∈ S ∧
    s ∈ polyPiece k n e ∧ f ∈ polyPiece k n p ∧ g ∈ polyPiece k n q ∧
    (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) = t}

variable {S}

/-- Every relation of `R ⊗_S R` is a combination of the homogeneous ones. -/
theorem rel_mem_span_subalgebraTensorRel (hS : IsGradedSubalgebra S)
    (s f g : MvPolynomial (Fin n) k) (hs : s ∈ S) :
    (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) ∈ Submodule.span k (subalgebraTensorRel S) := by
  have key : ∀ (e : ℤ) (s : MvPolynomial (Fin n) k), s ∈ S → s ∈ polyPiece k n e →
      ∀ f g, (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) ∈
        Submodule.span k (subalgebraTensorRel S) := by
    intro e s hs hse f g
    refine Internal.induction_of_isInternal (polyPiece k n) (isInternal_polyPiece k n)
      (motive := fun f => (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) ∈
        Submodule.span k (subalgebraTensorRel S)) ?_ ?_ ?_ f
    · simp
    · intro p f hf
      refine Internal.induction_of_isInternal (polyPiece k n) (isInternal_polyPiece k n)
        (motive := fun g => (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) ∈
          Submodule.span k (subalgebraTensorRel S)) ?_ ?_ ?_ g
      · simp
      · intro q g hg
        exact Submodule.subset_span ⟨e, p, q, s, f, g, hs, hse, hf, hg, rfl⟩
      · intro v w hv hw
        convert add_mem hv hw using 1
        rw [mul_add, tmul_add, tmul_add]
        abel
    · intro v w hv hw
      convert add_mem hv hw using 1
      rw [mul_add, add_tmul, add_tmul]
      abel
  obtain ⟨F, hF⟩ :=
    Internal.exists_finset_sum_proj (polyPiece k n) (isInternal_polyPiece k n) s
  have hsum : (s * f) ⊗ₜ[k] g - f ⊗ₜ[k] (s * g) = ∑ a ∈ F,
      ((Internal.proj (polyPiece k n) (isInternal_polyPiece k n) a s * f) ⊗ₜ[k] g -
        f ⊗ₜ[k] (Internal.proj (polyPiece k n) (isInternal_polyPiece k n) a s * g)) := by
    rw [Finset.sum_sub_distrib, ← TensorProduct.sum_tmul, ← TensorProduct.tmul_sum,
      ← Finset.sum_mul, ← Finset.sum_mul, ← hF]
  rw [hsum]
  exact Submodule.sum_mem _ fun a _ =>
    key a _ (hS a _ hs) (Internal.proj_mem _ _ a s) f g

/-- The kernel of the canonical map onto `R ⊗_S R` is spanned by the homogeneous relations. -/
theorem ker_subalgebraTensorQuot (hS : IsGradedSubalgebra S) :
    LinearMap.ker (subalgebraTensorQuot S) = Submodule.span k (subalgebraTensorRel S) := by
  let K := Submodule.span k (subalgebraTensorRel S)
  apply le_antisymm
  · let β : MvPolynomial (Fin n) k →+ MvPolynomial (Fin n) k →+
        (MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) ⧸ K :=
      { toFun := fun f =>
          { toFun := fun g => K.mkQ (f ⊗ₜ[k] g)
            map_zero' := by simp
            map_add' := fun x y => by simp [tmul_add] }
        map_zero' := by ext g; simp
        map_add' := fun x y => by ext g; simp [add_tmul] }
    have hβ : ∀ (r : S) (f g : MvPolynomial (Fin n) k), β (r • f) g = β f (r • g) := by
      intro r f g
      change K.mkQ ((r • f) ⊗ₜ[k] g) = K.mkQ (f ⊗ₜ[k] (r • g))
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact rel_mem_span_subalgebraTensorRel hS r.1 f g r.2
    let ψ := TensorProduct.liftAddHom β hβ
    have hψ : ∀ t, ψ (subalgebraTensorQuot S t) = K.mkQ t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f g => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    intro t ht
    rw [LinearMap.mem_ker] at ht
    have := hψ t
    rw [ht, map_zero] at this
    exact (Submodule.Quotient.mk_eq_zero K).mp this.symm
  · rw [Submodule.span_le]
    rintro _ ⟨e, p, q, s, f, g, hs, -, -, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    change ((⟨s, hs⟩ : S) • f) ⊗ₜ[S] g = f ⊗ₜ[S] ((⟨s, hs⟩ : S) • g)
    exact TensorProduct.smul_tmul _ _ _

/-- The pieces of `R ⊗_S R` form an internal direct sum. -/
theorem isInternal_subalgebraTensorPiece (hS : IsGradedSubalgebra S) :
    DirectSum.IsInternal (subalgebraTensorPiece S) := by
  have hhom : ∀ t ∈ subalgebraTensorRel S,
      ∃ c : ℤ, t ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) c := by
    rintro _ ⟨e, p, q, s, f, g, -, hs, hf, hg, rfl⟩
    refine ⟨e + p + q, sub_mem ?_ ?_⟩
    · refine Submodule.subset_span ⟨e + p, s * f, g, mul_mem_polyPiece k n e p s f hs hf, ?_, rfl⟩
      rwa [show e + p + q - (e + p) = q by ring]
    · refine Submodule.subset_span ⟨p, f, s * g, hf, ?_, rfl⟩
      rw [show e + p + q - p = e + q by ring]
      exact mul_mem_polyPiece k n e q s g hs hg
  have h := Internal.isInternal_map_of_span _
    (Internal.isInternal_tensorPiece _ _ (isInternal_polyPiece k n) (isInternal_polyPiece k n))
    (subalgebraTensorQuot S) (TensorProduct.mapOfCompatibleSMul_surjective _ _ _ _ _)
    (subalgebraTensorRel S) (ker_subalgebraTensorQuot hS) hhom
  have heq : subalgebraTensorPiece S = fun a =>
      (Internal.tensorPiece (polyPiece k n) (polyPiece k n) a).map (subalgebraTensorQuot S) := by
    funext a
    rw [Internal.tensorPiece, Submodule.map_span, subalgebraTensorPiece]
    congr 1
    ext t
    constructor
    · rintro ⟨p, f, g, hf, hg, rfl⟩
      exact ⟨f ⊗ₜ[k] g, ⟨p, f, g, hf, hg, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, f, g, hf, hg, rfl⟩, rfl⟩
      exact ⟨p, f, g, hf, hg, rfl⟩
  rw [heq]
  exact h

/-- The graded bimodule `R ⊗_S R`, with `1 ⊗ 1` in internal degree zero, in homological degree
zero with zero differential. -/
def subalgebraTensor (S : Subalgebra k (MvPolynomial (Fin n) k)) (hS : IsGradedSubalgebra S) :
    BimoduleComplex k n where
  carrier := MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k
  xl j := LinearMap.mulLeft k (MvPolynomial.X j ⊗ₜ[S] 1)
  xr j := LinearMap.mulLeft k (1 ⊗ₜ[S] MvPolynomial.X j)
  xl_comm j l := by ext t; simp [mul_left_comm]
  xr_comm j l := by ext t; simp [mul_left_comm]
  xl_xr_comm j l := by ext t; simp [mul_left_comm]
  piece a b := if b = 0 then subalgebraTensorPiece S a else ⊥
  isInternal := Internal.isInternal_slice (subalgebraTensorPiece S)
    (isInternal_subalgebraTensorPiece hS) 0
  xl_mem j a b t ht := by
    by_cases hb : b = 0
    · simp only [hb, if_true] at ht ⊢
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
        rw [LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        refine Submodule.subset_span ⟨p + 2, _, g, X_mul_mem_polyPiece k n j p f hf, ?_, rfl⟩
        rwa [show a + 2 - (p + 2) = a - p by ring]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    · simp only [hb, if_false, Submodule.mem_bot] at ht ⊢
      simp [ht]
  xr_mem j a b t ht := by
    by_cases hb : b = 0
    · simp only [hb, if_true] at ht ⊢
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
        rw [LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        refine Submodule.subset_span ⟨p, f, _, hf, ?_, rfl⟩
        rw [show a + 2 - p = a - p + 2 by ring]
        exact X_mul_mem_polyPiece k n j _ g hg
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    · simp only [hb, if_false, Submodule.mem_bot] at ht ⊢
      simp [ht]
  d := 0
  d_xl j := by simp
  d_xr j := by simp
  d_mem a b m hm := by simp
  d_comp_d := by simp

/-- The divided difference of two variables, linear over a subalgebra fixed by their
transposition. -/
def demazureOver (S : Subalgebra k (MvPolynomial (Fin n) k)) {i j : Fin n} (hij : i ≠ j)
    (hfix : ∀ s ∈ S, rename (Equiv.swap i j) s = s) :
    MvPolynomial (Fin n) k →ₗ[S] MvPolynomial (Fin n) k where
  toFun := demazure i j
  map_add' := map_add _
  map_smul' s f := demazure_invariant_mul hij (hfix s.1 s.2) f

/-- The divided difference on the left factor of `R ⊗_S R`. -/
def leftDemazure (hS : IsGradedSubalgebra S) {i j : Fin n} (hij : i ≠ j)
    (hfix : ∀ s ∈ S, rename (Equiv.swap i j) s = s) :
    (subalgebraTensor S hS).carrier →ₗ[k] (subalgebraTensor S hS).carrier :=
  (TensorProduct.map (demazureOver S hij hfix) LinearMap.id).restrictScalars k

/-- The divided difference of a variable. -/
theorem demazure_X {i j : Fin n} (hij : i ≠ j) (p : Fin n) :
    demazure i j (X p : MvPolynomial (Fin n) k) = C (BimoduleComplex.eps k i j p) := by
  by_cases hi : p = i
  · subst hi
    rw [demazure_X_left hij, BimoduleComplex.eps_left hij, map_one]
  · by_cases hj : p = j
    · subst hj
      rw [demazure_X_right hij, BimoduleComplex.eps_right hij, map_neg, map_one]
    · rw [demazure_X_of_ne hij hi hj, BimoduleComplex.eps_of_ne hi hj, map_zero]

/-- The divided difference on the left factor of `R ⊗_S R` is a descent. -/
theorem isDescent_leftDemazure (hS : IsGradedSubalgebra S) {i j : Fin n} (hij : i ≠ j)
    (hfix : ∀ s ∈ S, rename (Equiv.swap i j) s = s) :
    BimoduleComplex.IsDescent i j (subalgebraTensor S hS) (leftDemazure hS hij hfix) := by
  let T := TensorProduct.map (demazureOver S hij hfix)
    (LinearMap.id : MvPolynomial (Fin n) k →ₗ[S] MvPolynomial (Fin n) k)
  have hT : ∀ f g : MvPolynomial (Fin n) k, T (f ⊗ₜ[S] g) = demazure i j f ⊗ₜ[S] g :=
    fun f g => rfl
  have hxr : ∀ (p : Fin n) (t : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k),
      T ((1 ⊗ₜ[S] X p) * t) = (1 ⊗ₜ[S] X p) * T t := by
    intro p t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hT]
    | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
  have hmem : ∀ (a : ℤ) (t : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k),
      t ∈ subalgebraTensorPiece S a → T t ∈ subalgebraTensorPiece S (a + -2) := by
    intro a t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
      rw [hT]
      refine Submodule.subset_span ⟨p - 2, _, g,
        Crossing.demazure_mem_polyPiece k n hij hf, ?_, rfl⟩
      rwa [show a + -2 - (p - 2) = a - p by ring]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c hx
  have hleib : ∀ (p : Fin n) (t : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k),
      T ((X p ⊗ₜ[S] 1) * t) = (X (Equiv.swap i j p) ⊗ₜ[S] 1) * T t +
        BimoduleComplex.eps k i j p • t := by
    intro p t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hT, hT, demazure_mul hij, rename_X,
        demazure_X hij, C_mul', add_tmul, TensorProduct.smul_tmul',
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact add_comm _ _
    | add x y hx hy =>
      rw [mul_add, map_add, map_add, mul_add, smul_add, hx, hy]
      abel
  have hsq : ∀ t : MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k, T (T t) = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      rw [hT, hT, demazure_of_invariant hij (rename_swap_demazure hij f), TensorProduct.zero_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  refine ⟨⟨hxr, fun a b t ht => ?_⟩, hleib, fun _ => map_zero T, hsq⟩
  change MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k at t
  change t ∈ (if b = 0 then subalgebraTensorPiece S a else ⊥) at ht
  change T t ∈ (if b + 0 = 0 then subalgebraTensorPiece S (a + -2) else ⊥)
  by_cases hb : b = 0
  · rw [if_pos hb] at ht
    rw [add_zero, if_pos hb]
    exact hmem a t ht
  · rw [if_neg hb, Submodule.mem_bot] at ht
    rw [ht, map_zero]
    exact zero_mem _

end Subalgebra

namespace BimoduleComplex

namespace IsDescent

variable {i j : Fin n} {M : BimoduleComplex k n} {D : M.carrier →ₗ[k] M.carrier}

/-- A descent commutes with the sign operator. -/
theorem sign (h : IsDescent i j M D) (m : M.carrier) : D (M.sign m) = M.sign (D m) := by
  have key : D ∘ₗ M.sign = M.sign ∘ₗ D := by
    refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
    rintro ⟨a, b⟩ x hx
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [M.sign_of_mem hx, map_smul, M.sign_of_mem (h.isRHom.mem a b x hx), add_zero]
  exact LinearMap.congr_fun key m

/-- A descent of `M` gives one of `M ⊗ N`, acting on the first factor. -/
theorem tensor (h : IsDescent i j M D) (N : BimoduleComplex k n) :
    IsDescent i j (M.tensor N)
      (tensorMap D (LinearMap.id : N.carrier →ₗ[k] N.carrier) h.isRHom.xr fun _ _ => rfl) where
  isRHom :=
    { xr := fun p t => by
        induction t using tensor_induction with
        | tmul m x =>
          simp only [tensor_xr_tmul, tensorMap_tmul, LinearMap.id_coe, id_eq]
        | add x y hx hy => simp only [map_add, hx, hy]
      mem := fun a b t ht => by
        refine tensor_piece_induction M N (motive := fun t => tensorMap D
          (LinearMap.id : N.carrier →ₗ[k] N.carrier) h.isRHom.xr (fun _ _ => rfl) t ∈
            (M.tensor N).piece (a + -2) (b + 0)) ?_ ?_ ?_ ?_ t ht
        · intro p q m x hm hx
          rw [tensorMap_tmul]
          have := tmul_mem_piece M N (h.isRHom.mem p q m hm) hx
          rwa [show p + -2 + (a - p) = a + -2 by ring, show q + 0 + (b - q) = b + 0 by ring]
            at this
        · simp
        · intro x y hx hy
          rw [map_add]
          exact add_mem hx hy
        · intro c x hx
          rw [map_smul]
          exact Submodule.smul_mem _ c hx }
  leibniz p t := by
    induction t using tensor_induction with
    | tmul m x =>
      simp only [tensor_xl_tmul, tensorMap_tmul, LinearMap.id_coe, id_eq, h.leibniz, add_tmul,
        smul_tmul]
    | add x y hx hy =>
      simp only [map_add, hx, hy, smul_add]
      abel
  d t := by
    induction t using tensor_induction with
    | tmul m x =>
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq, h.d, h.sign]
    | add x y hx hy => simp only [map_add, hx, hy]
  sq t := by
    induction t using tensor_induction with
    | tmul m x => simp only [tensorMap_tmul, LinearMap.id_coe, id_eq, h.sq, zero_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]

end IsDescent

/-- A braid word each of whose letters has a descent on `X` acts on it as the shift of the
internal degree by its exponent sum. -/
theorem htpyEquiv_wordTensor_of_isDescent {X : BimoduleComplex k n}
    (w : List (Fin (n - 1) × Bool))
    (h : ∀ x ∈ w, ∃ D, IsDescent (lo n x.1) (hi n x.1) X D) :
    HtpyEquiv (wordTensor w X) (X.shift (wordExp w) 0) := by
  induction w with
  | nil => exact (HtpyEquiv.shift_zero X).symm
  | cons x w ih =>
    obtain ⟨D, hD⟩ := h x List.mem_cons_self
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    obtain ⟨i, b⟩ := x
    have h1 : HtpyEquiv (wordTensor ((i, b) :: w) X)
        (((letterEH k n (i, b)).tensor X).shift (wordExp w) 0) :=
      ((HtpyEquiv.refl _).tensor ih').trans (HtpyEquiv.tensorShift _ _ _ _)
    cases b
    · refine h1.trans ((hD.htpyEquiv_negativeEH_tensor.shift _ _).trans
        (HtpyEquiv.shift_shift X _ _ _ _ ?_ ?_))
      · rw [wordExp_cons]; simp
      · simp
    · refine h1.trans ((hD.htpyEquiv_positiveEH_tensor.shift _ _).trans
        (HtpyEquiv.shift_shift X _ _ _ _ ?_ ?_))
      · rw [wordExp_cons]; simp
      · simp

end BimoduleComplex

section Block

variable {ι : Type*}

variable (k) in
/-- The polynomials that are symmetric in the variables of each colour of `c`. -/
def blockInvariants (c : Fin n → ι) : Subalgebra k (MvPolynomial (Fin n) k) where
  carrier := {f | ∀ i j, c i = c j → rename (Equiv.swap i j) f = f}
  mul_mem' hf hg i j h := by rw [map_mul, hf i j h, hg i j h]
  add_mem' hf hg i j h := by rw [map_add, hf i j h, hg i j h]
  algebraMap_mem' r i j _ := AlgHom.commutes _ r

variable (k) in
/-- The polynomials that are symmetric in each block form a graded subalgebra. -/
theorem isGradedSubalgebra_blockInvariants (c : Fin n → ι) :
    IsGradedSubalgebra (blockInvariants k c) := fun a f hf i j h => by
  have := Internal.proj_comm (polyPiece k n) (isInternal_polyPiece k n)
    (rename (Equiv.swap i j)).toLinearMap
    (fun b g hg => rename_mem_polyPiece k n _ b g hg) a f
  simp only [AlgHom.toLinearMap_apply] at this
  rw [← this, hf i j h]

variable (k) in
/-- The bimodule `R ⊗_{R^P} R` for the parabolic subgroup whose blocks are the colours of `c`,
with `1 ⊗ 1` in internal degree zero. -/
def blockBimodule (c : Fin n → ι) : BimoduleComplex k n :=
  subalgebraTensor (blockInvariants k c) (isGradedSubalgebra_blockInvariants k c)

/-- Two variables of one colour have a descent on `R ⊗_{R^P} R`. -/
theorem exists_isDescent_blockBimodule {c : Fin n → ι} {i j : Fin n} (hij : i ≠ j)
    (h : c i = c j) : ∃ D, BimoduleComplex.IsDescent i j (blockBimodule k c) D :=
  ⟨_, isDescent_leftDemazure (isGradedSubalgebra_blockInvariants k c) hij
    fun _ hs => hs i j h⟩

open BimoduleComplex

/-- A braid word inside the blocks acts on `R ⊗_{R^P} R ⊗ M` as the shift of the internal degree
by its exponent sum. -/
theorem htpyEquiv_wordTensor_blockBimodule_tensor {c : Fin n → ι}
    (w : List (Fin (n - 1) × Bool)) (hw : ∀ x ∈ w, c (lo n x.1) = c (hi n x.1))
    (M : BimoduleComplex k n) :
    HtpyEquiv (wordTensor w ((blockBimodule k c).tensor M))
      (((blockBimodule k c).tensor M).shift (wordExp w) 0) :=
  htpyEquiv_wordTensor_of_isDescent w fun x hx =>
    (exists_isDescent_blockBimodule (lo_ne_hi n x.1) (hw x hx)).elim fun _ hD => ⟨_, hD.tensor M⟩

/-- The Rouquier complex of a braid word inside the blocks is absorbed by `R ⊗_{R^P} R`, up to a
shift of the internal degree by the exponent sum. -/
theorem htpyEquiv_rouquierEH_tensor_blockBimodule {c : Fin n → ι}
    (w : List (Fin (n - 1) × Bool)) (hw : ∀ x ∈ w, c (lo n x.1) = c (hi n x.1)) :
    HtpyEquiv ((rouquierEH k n w).tensor (blockBimodule k c))
      ((blockBimodule k c).shift (wordExp w) 0) :=
  (htpyEquiv_wordTensor _ w).symm.trans
    (htpyEquiv_wordTensor_of_isDescent w fun x hx =>
      exists_isDescent_blockBimodule (lo_ne_hi n x.1) (hw x hx))

end Block

end Soergel
