import Canon.Lemmas.MatrixFactorization.ScalarForms
import Canon.MatrixFactorization.Equivariant.Field
import Canon.MatrixFactorization.Equivariant.Group
import Canon.MatrixFactorization.Equivariant.Weight
import Canon.OblomkovRozansky.Space

/-!
# Examples of homogeneous fields

On the spaces of Oblomkov and Rozansky: the potential has parity and degree two, an odd generator
degree one from the trivial character to that of its root, and a function that is not regular, a
field of the wrong degree or one of the wrong parity is not homogeneous.  The Koszul differential
of `Tr (X Ad g Y)` for `GL 2` and the differential `[[0, W], [1, 0]]` of the potential `W` have
degree one and square to these functions.  Only the torus of `B` acts in the strong sense: a
function that its unipotent matrices change can be homogeneous.

A field without generators is homogeneous of degree `p` exactly when it gives the values of a map
of `ℂ[𝒵] ⊗ W` to `ℂ[𝒵] ⊗ W'` that is linear over the functions `ℂ[𝒵]`, has parity `p` and is
equivariant of degree `t ^ p`; every map that is linear over the functions has such values.

For involutive parities, a field is homogeneous of degree `p` exactly when it maps cochains to
cochains with parity `p` and weight `t ^ p`, and every such map that is linear over the scalar
forms is the action of a unique field.
-/

namespace MatrixFactorization.FieldSanity

noncomputable section

open OblomkovRozansky TensorProduct

variable {n ℓ : ℕ}

/-- The trivial representation on `ℂ`. -/
abbrev trivialRep (n ℓ : ℕ) : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) ℂ := 1

/-- The character of `G × B^ℓ × T_sc` given by a positive root: the quotient of the two diagonal
entries. -/
def rootChar (a : Root n ℓ) : EquivGroup (GL (Fin n) ℂ) n ℓ →* ℂ where
  toFun h := (h.2.1 a.copy : GL (Fin n) ℂ).val a.row a.row *
    ((h.2.1 a.copy)⁻¹ : borelSubgroup n).1.val a.col a.col
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, mul_inv_rev, borel_diag_mul]
    ring

/-- The representation on `ℂ` by the character of a root. -/
abbrev rootRep (a : Root n ℓ) : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp (rootChar a)

theorem rootChar_strongIncl (a : Root n ℓ) (s : StrongGroup (GL (Fin n) ℂ) n ℓ) :
    rootChar a (strongIncl (GL (Fin n) ℂ) n ℓ s) =
      (s.2.1 a.copy a.row : ℂ) * (s.2.1 a.copy a.col : ℂ)⁻¹ := by
  show (borelDiag (s.2.1 a.copy) : GL (Fin n) ℂ).val a.row a.row *
    ((borelDiag (s.2.1 a.copy))⁻¹ : borelSubgroup n).1.val a.col a.col = _
  rw [eq_inv_of_mul_eq_one_right (borel_diag_mul_inv (borelDiag (s.2.1 a.copy)) a.col)]
  simp

/-- An odd generator is a field of degree one from the trivial character to that of its root. -/
theorem generator_isHomogeneous (a : Root n ℓ) :
    (configurationSpace n ℓ).IsHomogeneous (trivialRep n ℓ) LinearMap.id (rootRep a) LinearMap.id
      1 (Forms.single {a} fun _ => LinearMap.id) where
  regular T w := by
    by_cases h : T = {a}
    · subst h
      simpa [Forms.single_apply_self] using const_mem_regularMaps w
    · simp only [Forms.single_apply_ne h]
      exact Submodule.zero_mem _
  parity T z w := by
    by_cases h : T = {a}
    · subst h
      simp [Forms.single_apply_self]
    · simp [Forms.single_apply_ne h]
  equivariant s T z w := by
    by_cases h : T = {a}
    · subst h
      simp [Forms.single_apply_self, rootChar_strongIncl, monomialWeight, rootWeight]
      field_simp
    · simp [Forms.single_apply_ne h]

/-- The weight of an odd generator: it is of degree one from the trivial character exactly to those
that are the root on the torus and trivial on `G × T_sc`. -/
theorem generator_isHomogeneous_iff (a : Root n ℓ) (χ : EquivGroup (GL (Fin n) ℂ) n ℓ →* ℂ) :
    (configurationSpace n ℓ).IsHomogeneous (trivialRep n ℓ) LinearMap.id
        ((Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp χ) LinearMap.id 1
        (Forms.single {a} fun _ => LinearMap.id) ↔
      ∀ s, χ (strongIncl (GL (Fin n) ℂ) n ℓ s) =
        (s.2.1 a.copy a.row : ℂ) / (s.2.1 a.copy a.col : ℂ) := by
  have hχ : ∀ s, χ (strongIncl (GL (Fin n) ℂ) n ℓ s) =
      (s.2.1 a.copy a.row : ℂ) / (s.2.1 a.copy a.col : ℂ) ↔
      (1 : ℂ) = ((monomialWeight (GL (Fin n) ℂ) {a} s : ℂ) * (s.2.2.2 : ℂ) ^ (1 : ℤ)) *
        χ (strongIncl (GL (Fin n) ℂ) n ℓ s) := fun s => by
    simp only [monomialWeight, Finset.prod_singleton, rootWeight, MonoidHom.coe_mk, OneHom.coe_mk,
      Units.val_mul, Units.val_inv_eq_inv_val, zpow_one]
    field_simp
    exact eq_comm
  refine ⟨fun h s => (hχ s).2 ?_, fun h => ⟨(generator_isHomogeneous a).regular,
    (generator_isHomogeneous a).parity, fun s T z w => ?_⟩⟩
  · let z : (configurationSpace n ℓ).Point := ⟨0, 1, 0, fun _ _ _ _ => rfl⟩
    have e := h.equivariant s {a} z 1
    simp only [Forms.single_apply_self, LinearMap.id_coe, id_eq, MonoidHom.one_apply,
      Module.End.one_apply] at e
    exact e.trans (congrArg _ (mul_one _))
  · by_cases hT : T = {a}
    · subst hT
      simp only [Forms.single_apply_self, LinearMap.id_coe, id_eq, MonoidHom.one_apply,
        Module.End.one_apply]
      show w = ((monomialWeight (GL (Fin n) ℂ) {a} s : ℂ) * (s.2.2.2 : ℂ) ^ (1 : ℤ)) *
        (χ (strongIncl (GL (Fin n) ℂ) n ℓ s) * w)
      rw [← mul_assoc, ← (hχ s).1 (h s), one_mul]
    · simp [Forms.single_apply_ne hT]

/-- The potential is a field of degree two. -/
theorem potential_isHomogeneous :
    (configurationSpace n 2).IsHomogeneous
      (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ) LinearMap.id
      (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ) LinearMap.id 2
      (Forms.single ∅ fun z => potential n z • LinearMap.id) where
  regular T w := by
    by_cases h : T = ∅
    · subst h
      simpa [Forms.single_apply_self] using smul_vec_mem_regularMaps (potential_mem n) w
    · simp only [Forms.single_apply_ne h]
      exact Submodule.zero_mem _
  parity T z w := by
    by_cases h : T = ∅
    · subst h
      simp [Forms.single_apply_self]
    · simp [Forms.single_apply_ne h]
  equivariant s T z w := by
    by_cases h : T = ∅
    · subst h
      simp [Forms.single_apply_self]
      rw [show potential n (strongIncl (GL (Fin n) ℂ) n 2 s • z) = _ from potential_smul _ z]
      simp [strongIncl]
      ring
    · simp [Forms.single_apply_ne h]

/-- At a point fixed by `s`, the value of a field of degree one on a generator has the weight of
the root: the quotient of the entries of `s` at the row and at the column. -/
theorem generator_value_weight {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ n ℓ} {ρ' : Representation ℂ (EquivGroup G n ℓ) ℂ}
    {f : S.Field ℂ ℂ}
    (hf : S.IsHomogeneous (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) LinearMap.id ρ'
      LinearMap.id 1 f) (s : StrongGroup G n ℓ) (a : Root n ℓ) (z : S.Point)
    (hz : strongIncl G n ℓ s • z = z) :
    ((s.2.1 a.copy a.col : ℂ) / (s.2.1 a.copy a.row : ℂ)) •
      ρ' (strongIncl G n ℓ s) (f {a} z 1) = f {a} z 1 := by
  have h := hf.equivariant s {a} z 1
  rw [hz, MonoidHom.one_apply, Module.End.one_apply] at h
  conv_rhs => rw [h]
  congr 1
  simp [monomialWeight, rootWeight]
  field_simp

/-- The point `μ = 2` of `G × T^ℓ × T_sc`. -/
def degreeTwo (n ℓ : ℕ) : StrongGroup (GL (Fin n) ℂ) n ℓ := (1, 1, 1, Units.mk0 2 two_ne_zero)

/-- The identity is of degree zero and of no other degree. -/
theorem id_degree (p : ℤ) (z : (configurationSpace n ℓ).Point) :
    (configurationSpace n ℓ).IsHomogeneous (trivialRep n ℓ) LinearMap.id (trivialRep n ℓ)
      LinearMap.id p ((configurationSpace n ℓ).idField ℂ) ↔ p = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ BorelSpace.isHomogeneous_idField⟩
  have := h.equivariant (degreeTwo n ℓ) ∅ z 1
  simp [BorelSpace.idField, Forms.single_apply_self, degreeTwo, strongIncl] at this
  have h2 : ((2 : ℝ) : ℂ) ^ p = ((1 : ℝ) : ℂ) := by simpa using this.symm
  rw [← Complex.ofReal_zpow, Complex.ofReal_inj] at h2
  exact zpow_right_injective₀ two_pos (by norm_num) (h2.trans (zpow_zero 2).symm)

/-- The identity from an even line to an odd one does not have even parity. -/
theorem id_parity (z : (configurationSpace n ℓ).Point) :
    ¬ (configurationSpace n ℓ).IsHomogeneous (trivialRep n ℓ) LinearMap.id (trivialRep n ℓ)
      (-LinearMap.id) 0 ((configurationSpace n ℓ).idField ℂ) := fun h => by
  have := h.parity ∅ z 1
  simp [BorelSpace.idField, Forms.single_apply_self] at this
  exact absurd this (by norm_num)

/-- The torus acts in the strong sense: the identity from the trivial line to the line of a root is
not homogeneous, although it commutes with `G × T_sc` and has even parity. -/
theorem id_root_not_isHomogeneous :
    ¬ (configurationSpace 2 1).IsHomogeneous (trivialRep 2 1) LinearMap.id
      (rootRep ⟨0, 0, 1, by decide⟩) LinearMap.id 0 ((configurationSpace 2 1).idField ℂ) := by
  intro h
  let z : (configurationSpace 2 1).Point := ⟨0, 1, 0, fun _ _ _ _ => rfl⟩
  let s : StrongGroup (GL (Fin 2) ℂ) 2 1 := (1, fun _ => ![Units.mk0 2 two_ne_zero, 1], 1)
  have e := h.equivariant s ∅ z 1
  simp [BorelSpace.idField, Forms.single_apply_self, rootChar_strongIncl, s] at e

/-- The determinant of the matrix in `G`, as a character of `G × B^ℓ × T_sc`. -/
def detChar (n ℓ : ℕ) : EquivGroup (GL (Fin n) ℂ) n ℓ →* ℂ where
  toFun h := (h.1 : Matrix (Fin n) (Fin n) ℂ).det
  map_one' := by simp
  map_mul' g h := by simp

/-- The group `G` acts in the strong sense: the identity from the trivial line to the line of the
determinant is not homogeneous, although it commutes with the tori and has even parity. -/
theorem id_det_not_isHomogeneous :
    ¬ (configurationSpace 1 0).IsHomogeneous (trivialRep 1 0) LinearMap.id
      ((Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp (detChar 1 0)) LinearMap.id 0
      ((configurationSpace 1 0).idField ℂ) := by
  intro h
  let z : (configurationSpace 1 0).Point := ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0⟩
  let s : StrongGroup (GL (Fin 1) ℂ) 1 0 :=
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![2] (by simp), 1, 1)
  have e := h.equivariant s ∅ z 1
  simp [BorelSpace.idField, Forms.single_apply_self, detChar, strongIncl, s] at e

/-- The indicator of the zero matrix in `𝔤𝔩₁`. -/
def zeroIndicator : ConfigPoint 1 0 → ℂ :=
  fun z => if z.X = 0 then 1 else 0

/-- The point of `𝔤𝔩₁` with coordinate `t`. -/
def line (t : ℂ) : ConfigPoint 1 0 :=
  ⟨Matrix.of fun _ _ => t, finZeroElim, finZeroElim, fun k => k.elim0⟩

/-- The indicator of zero is invariant, even and of degree zero, but as it is not regular it is
not homogeneous. -/
theorem indicator_not_isHomogeneous :
    (∀ (h : EquivGroup (GL (Fin 1) ℂ) 1 0) z, zeroIndicator (h • z) = zeroIndicator z) ∧
      ¬ (configurationSpace 1 0).IsHomogeneous (trivialRep 1 0) LinearMap.id (trivialRep 1 0)
        LinearMap.id 0 (Forms.single ∅ fun z => zeroIndicator z • LinearMap.id) := by
  refine ⟨fun h z => ?_, fun hf => ?_⟩
  · have e : (h • z).X = 0 ↔ z.X = 0 := by
      have key : ∀ (g : EquivGroup (GL (Fin 1) ℂ) 1 0) (w : ConfigPoint 1 0),
          w.X = 0 → (g • w).X = 0 := fun g w e => by simp [smul_X, e]
      exact ⟨fun e => inv_smul_smul h z ▸ key h⁻¹ _ e, key h z⟩
    simp only [zeroIndicator, e]
  · have hreg : zeroIndicator ∈ configRing 1 0 := by
      have h₁ := regularMaps_complex.1 (hf.regular ∅ (1 : ℂ))
      simp only [Forms.single_apply_self, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
        smul_eq_mul, mul_one] at h₁
      exact h₁
    have hc : ∀ a ∈ configRing 1 0, Continuous fun t => a (line t) := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ((⟨q, rfl⟩ | ⟨q, -⟩) | ⟨k, -⟩) | ⟨q, -⟩
        · exact continuous_id
        · exact q.1.elim0
        · exact k.elim0
        · exact q.1.elim0
      | algebraMap c => exact continuous_const
      | add x y _ _ hx hy => exact hx.add hy
      | mul x y _ _ hx hy => exact hx.mul hy
    have hval : ∀ t, zeroIndicator (line t) = if t = 0 then 1 else 0 := fun t => by
      refine if_congr ?_ rfl rfl
      exact ⟨fun e => congrFun (congrFun e 0) 0, fun e => by ext i j; simp [line, e]⟩
    have hlim := ((hc _ hreg).tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    rw [hval, if_pos rfl] at hlim
    exact one_ne_zero (tendsto_nhds_unique hlim (Filter.Tendsto.congr'
      (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => by simp [hval, ht])
      tendsto_const_nhds))

/-- The upper left entry of `Ad g⁻¹ X`, on `𝒳_1` for `GL 2`. -/
def diagonalEntry (z : ConfigPoint 2 1) : ℂ := (((z.g 0)⁻¹).val * z.X * (z.g 0).val) 0 0

/-- The line on which `(λ, μ)` acts by `λ⁻²`. -/
abbrev scaledLine (n ℓ : ℕ) : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) ℂ where
  toFun h := ((h.2.2.1 ^ 2)⁻¹ : ℂˣ) • LinearMap.id
  map_one' := LinearMap.ext fun w => by simp
  map_mul' g h := LinearMap.ext fun w => by simp [smul_smul, mul_pow, mul_comm]

theorem conj_entry (b : borelSubgroup 2) (g x : GL (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((x * g * (b : GL (Fin 2) ℂ)⁻¹)⁻¹).val * (x.val * X * (x⁻¹).val) *
      (x * g * (b : GL (Fin 2) ℂ)⁻¹).val =
      (b : GL (Fin 2) ℂ).val * ((g⁻¹).val * X * g.val) * ((b : GL (Fin 2) ℂ)⁻¹).val := by
  simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc,
    Units.inv_mul_cancel_left]

theorem diagonalEntry_smul (s : StrongGroup (GL (Fin 2) ℂ) 2 1) (z : ConfigPoint 2 1) :
    diagonalEntry (strongIncl (GL (Fin 2) ℂ) 2 1 s • z) =
      ((s.2.2.1 : ℂ) ^ 2)⁻¹ * diagonalEntry z := by
  obtain ⟨h, c, l, m⟩ := s
  have hinv : ((borelDiag (c 0) : GL (Fin 2) ℂ)⁻¹).val =
      Matrix.diagonal fun i => ((c 0 i)⁻¹ : ℂˣ).val := rfl
  show (((h * z.g 0 * (borelDiag (c 0) : GL (Fin 2) ℂ)⁻¹)⁻¹).val *
    (((l⁻¹ ^ 2 : ℂˣ) : ℂ) • (h.val * z.X * (h⁻¹).val)) *
      (h * z.g 0 * (borelDiag (c 0) : GL (Fin 2) ℂ)⁻¹).val) 0 0 = _
  rw [Matrix.mul_smul, Matrix.smul_mul, conj_entry, hinv, coe_borelDiag, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h0 : (c 0 0 : ℂ) ≠ 0 := Units.ne_zero _
  simp only [diagonalEntry, smul_eq_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    inv_pow]
  field_simp

/-- Only the torus of `B` acts in the strong sense: the upper left entry of `Ad g⁻¹ X` is
homogeneous of degree zero towards the line of weight `λ⁻²`, although the unipotent matrices of `B`
change it. -/
theorem diagonalEntry_isHomogeneous :
    (configurationSpace 2 1).IsHomogeneous
      (1 : Representation ℂ (EquivGroup (GL (Fin 2) ℂ) 2 1) ℂ) LinearMap.id (scaledLine 2 1)
      LinearMap.id 0 (Forms.single ∅ fun z => diagonalEntry z • LinearMap.id) ∧
    ∃ (b : Fin 1 → borelSubgroup 2) (z : ConfigPoint 2 1),
      diagonalEntry (((1, b, 1) : EquivGroup (GL (Fin 2) ℂ) 2 1) • z) ≠ diagonalEntry z := by
  refine ⟨⟨fun T w => ?_, fun T z w => ?_, fun s T z w => ?_⟩,
    fun _ => borelTransvection 0 1 (by decide) 1, ⟨!![0, 0; 1, 0], 1, 0, fun _ _ _ _ => rfl⟩, ?_⟩
  · by_cases h : T = ∅
    · subst h
      have hg : ∀ i j, (fun z : ConfigPoint 2 1 => ((z.g 0)⁻¹).val i j) ∈ configRing 2 1 :=
        fun i j => by
          simpa [Matrix.coe_units_inv] using
            matrixInv_mem (g_mem_configRing 0) (detInv_mem_configRing 0) i j
      have e : diagonalEntry ∈ configRing 2 1 :=
        matrixMul_mem (matrixMul_mem hg X_mem_configRing) (g_mem_configRing 0) 0 0
      simp only [Forms.single_apply_self]
      exact smul_vec_mem_regularMaps e w
    · simp only [Forms.single_apply_ne h]
      exact Submodule.zero_mem _
  · by_cases h : T = ∅
    · subst h
      simp [Forms.single_apply_self]
    · simp [Forms.single_apply_ne h]
  · by_cases h : T = ∅
    · subst h
      have hl : (strongIncl (GL (Fin 2) ℂ) 2 1 s).2.2 = s.2.2 := rfl
      simp only [Forms.single_apply_self]
      rw [show diagonalEntry (strongIncl (GL (Fin 2) ℂ) 2 1 s • z) = _ from diagonalEntry_smul s z]
      simp [hl, Units.smul_def, mul_assoc]
    · simp [Forms.single_apply_ne h]
  · have hinv : (((borelTransvection 0 1 (by decide) 1 : borelSubgroup 2) : GL (Fin 2) ℂ)⁻¹).val =
        Matrix.transvection 0 1 (-1) := rfl
    simp only [diagonalEntry, smul_X, smul_g]
    rw [Matrix.mul_smul, Matrix.smul_mul, conj_entry, hinv]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection]

/-! ### Homogeneous fields as maps of cochains -/

section Cochains

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {ρ' : Representation ℂ (EquivGroup G n ℓ) W'}
  {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}

/-- The sign of the total degree of a constant cochain is the parity of its value. -/
theorem totalSign_const (v : W) :
    Forms.totalSign σ (Forms.single (∅ : Finset (Root n ℓ)) fun _ : S.Point => v) =
      Forms.single ∅ fun _ => σ v := by
  funext T z
  by_cases h : T = ∅
  · simp [Forms.totalSign, h, Forms.single_apply_self]
  · simp [Forms.totalSign, Forms.single_apply_ne h]

/-- The strong group acts on a constant cochain through the representation. -/
theorem formRep_const (s : StrongGroup G n ℓ) (v : W) :
    S.formRep ρ s (Forms.single ∅ fun _ => v) =
      Forms.single ∅ fun _ => ρ (strongIncl G n ℓ s) v := by
  funext T z
  by_cases h : T = ∅
  · simp [BorelSpace.formRep, h, Forms.single_apply_self]
  · simp [BorelSpace.formRep, Forms.single_apply_ne h]

/-- A map of cochains of parity `p` and weight `t ^ p` takes on the constants the values of a
homogeneous field of degree `p`. -/
theorem isHomogeneous_of_map (Φ : (Finset (Root n ℓ) → S.Point → W) →
      Finset (Root n ℓ) → S.Point → W') (f : S.Field W W')
    (hf : ∀ v T z, f T z v = Φ (Forms.single ∅ fun _ => v) T z)
    (hmem : ∀ m ∈ S.cochains W, Φ m ∈ S.cochains W')
    (hpar : ∀ m ∈ S.cochains W,
      Forms.totalSign σ' (Φ m) = (-1 : ℂ) ^ p • Φ (Forms.totalSign σ m))
    (hwt : ∀ s, ∀ m ∈ S.cochains W,
      Φ (S.formRep ρ s m) = (s.2.2.2 : ℂ) ^ p • S.formRep ρ' s (Φ m)) :
    S.IsHomogeneous ρ σ ρ' σ' p f where
  regular T v := by
    simpa [hf] using hmem _ (BorelSpace.const_mem_cochains v) T
  parity T z v := by
    have e := congrFun (congrFun (hpar _ (BorelSpace.const_mem_cochains v)) T) z
    rw [totalSign_const] at e
    simp only [Forms.totalSign, Pi.smul_apply, ← hf] at e
    have h1 : ((-1 : ℂ) ^ T.card) * (-1) ^ T.card = 1 := by simp [← mul_pow]
    calc σ' (f T z v) = ((-1 : ℂ) ^ T.card * (-1) ^ T.card) • σ' (f T z v) := by
          rw [h1, one_smul]
      _ = (-1 : ℂ) ^ (p + T.card) • f T z (σ v) := by
          rw [mul_smul, e, smul_smul, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast,
            mul_comm]
  equivariant s T z v := by
    have e := congrFun (congrFun (hwt s _ (BorelSpace.const_mem_cochains v)) T)
      (strongIncl G n ℓ s • z)
    rw [formRep_const, ← hf] at e
    rw [e]
    simp only [BorelSpace.formRep, Pi.smul_apply, BorelSpace.mapRep_apply, inv_smul_smul]
    rw [← hf, smul_smul]
    rw [mul_comm]

/-- For parity involutions, homogeneous of degree `p` means: a map of cochains of parity `p` and
of weight `t ^ p`. -/
theorem isHomogeneous_iff_map_cochains (hσ : ∀ w, σ (σ w) = w) (f : S.Field W W') :
    S.IsHomogeneous ρ σ ρ' σ' p f ↔
      (∀ m ∈ S.cochains W, S.act σ σ' f m ∈ S.cochains W') ∧
      (∀ m ∈ S.cochains W, Forms.totalSign σ' (S.act σ σ' f m) =
        (-1 : ℂ) ^ p • S.act σ σ' f (Forms.totalSign σ m)) ∧
      ∀ s, ∀ m ∈ S.cochains W, S.act σ σ' f (S.formRep ρ s m) =
        (s.2.2.2 : ℂ) ^ p • S.formRep ρ' s (S.act σ σ' f m) :=
  ⟨fun h => ⟨fun _ hm => BorelSpace.act_mem_cochains h.regular hm,
      fun m _ => BorelSpace.totalSign_act hσ h.parity m,
      fun s m _ => BorelSpace.act_formRep s hσ h m⟩,
    fun h => isHomogeneous_of_map _ f
      (fun v T z => (BorelSpace.act_single_const v T z).symm) h.1 h.2.1 h.2.2⟩

/-- Every map of cochains that is linear over the scalar forms, of parity `p` and of weight
`t ^ p` is the action of one homogeneous field of degree `p`. -/
theorem existsUnique_field_of_map (hσ : ∀ w, σ (σ w) = w)
    (Φ : (Finset (Root n ℓ) → S.Point → W) → Finset (Root n ℓ) → S.Point → W')
    (hmem : ∀ m ∈ S.cochains W, Φ m ∈ S.cochains W')
    (hadd : ∀ x ∈ S.cochains W, ∀ y ∈ S.cochains W, Φ (x + y) = Φ x + Φ y)
    (hlin : ∀ α ∈ S.cochains ℂ, ∀ m ∈ S.cochains W,
      Φ (Forms.scalarMul α m) = Forms.scalarMul (Forms.parityTwist p α) (Φ m))
    (hpar : ∀ m ∈ S.cochains W,
      Forms.totalSign σ' (Φ m) = (-1 : ℂ) ^ p • Φ (Forms.totalSign σ m))
    (hwt : ∀ s, ∀ m ∈ S.cochains W,
      Φ (S.formRep ρ s m) = (s.2.2.2 : ℂ) ^ p • S.formRep ρ' s (Φ m)) :
    ∃! f : S.Field W W', S.IsHomogeneous ρ σ ρ' σ' p f ∧
      ∀ m ∈ S.cochains W, S.act σ σ' f m = Φ m := by
  have hc := BorelSpace.const_mem_cochains (S := S) (W := W)
  have hsmul : ∀ (c : ℂ) (v : W), Φ (Forms.single ∅ fun _ => c • v) =
      c • Φ (Forms.single ∅ fun _ => v) := fun c v => by
    have e := hlin _ (BorelSpace.const_mem_cochains c) _ (hc v)
    rw [Forms.scalarMul_const] at e
    rw [e]
    have t : Forms.parityTwist p (Forms.single (∅ : Finset (Root n ℓ)) fun _ : S.Point => c) =
        Forms.single ∅ fun _ => c := by
      funext U z
      by_cases h : U = ∅
      · simp [Forms.parityTwist, h, Forms.single_apply_self]
      · simp [Forms.parityTwist, Forms.single_apply_ne h]
    rw [t, Forms.single_empty_scalarMul]
    rfl
  have hsum : ∀ v w : W, Φ (Forms.single ∅ fun _ => v + w) =
      Φ (Forms.single ∅ fun _ => v) + Φ (Forms.single ∅ fun _ => w) := fun v w => by
    rw [← hadd _ (hc v) _ (hc w)]
    congr 1
    funext U z
    by_cases h : U = ∅
    · simp [h, Forms.single_apply_self]
    · simp [Forms.single_apply_ne h]
  let f : S.Field W W' := fun T z =>
    { toFun := fun v => Φ (Forms.single ∅ fun _ => v) T z
      map_add' := fun v w => by simp [hsum]
      map_smul' := fun c v => by simp [hsmul] }
  have hf : S.IsHomogeneous ρ σ ρ' σ' p f :=
    isHomogeneous_of_map Φ f (fun _ _ _ => rfl) hmem hpar hwt
  refine ⟨f, ⟨hf, fun m hm => ?_⟩, fun g hg => BorelSpace.field_ext_of_const (σ := σ) (σ' := σ')
    fun v => funext fun T => funext fun z => ?_⟩
  · refine BorelSpace.cochains_induction (P := fun m => S.act σ σ' f m = Φ m) hm ?_
      (fun x y hx hy ex ey => by rw [BorelSpace.act_add, hadd x hx y hy, ex, ey])
      fun α hα v => ?_
    · have h0 := hadd 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _)
      rw [add_zero] at h0
      rw [BorelSpace.act_zero, left_eq_add.1 h0]
    · rw [BorelSpace.act_scalarMul hσ hf.parity, hlin α hα _ (hc v)]
      congr 1
      funext T z
      exact BorelSpace.act_single_const v T z
  · rw [hg.2 _ (hc v), BorelSpace.act_single_const]
    rfl

/-- For parity involutions, a value at `T` of a field of parity `p` takes the even and the odd
part to those of parity raised by `p + |T|`. -/
theorem parity_iff_parts (hσ : ∀ w, σ (σ w) = w) (f : S.Field W W') :
    (∀ T z w, σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (σ w)) ↔
      ∀ T z, (∀ w, σ w = w → σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z w) ∧
        ∀ w, σ w = -w → σ' (f T z w) = -((-1 : ℂ) ^ (p + T.card) • f T z w) := by
  refine ⟨fun h T z => ⟨fun w e => by rw [h, e], fun w e => by rw [h, e, map_neg, smul_neg]⟩,
    fun h T z w => ?_⟩
  have e₁ := (h T z).1 (w + σ w) (by rw [map_add, hσ, add_comm])
  have e₂ := (h T z).2 (w - σ w) (by rw [map_sub, hσ, neg_sub])
  simp only [map_add, map_sub, smul_add, smul_sub] at e₁ e₂
  have key : (2 : ℂ) • σ' (f T z w) = (2 : ℂ) • ((-1 : ℂ) ^ (p + T.card) • f T z (σ w)) := by
    rw [two_smul, two_smul]
    linear_combination (norm := abel) e₁ + e₂
  exact smul_right_injective W' two_ne_zero key

/-- A field that is not zero is homogeneous of at most one degree. -/
theorem degree_unique {q : ℤ} {f : S.Field W W'} (hp : S.IsHomogeneous ρ σ ρ' σ' p f)
    (hq : S.IsHomogeneous ρ σ ρ' σ' q f) (hf : f ≠ 0) : p = q := by
  by_contra hne
  refine hf (funext fun T => funext fun z => LinearMap.ext fun w => ?_)
  let s : StrongGroup G n ℓ := (1, 1, 1, Units.mk0 2 two_ne_zero)
  have e := (hp.equivariant s T z w).symm.trans (hq.equivariant s T z w)
  have h2 : (2 : ℂ) ^ p ≠ 2 ^ q := fun h => hne <| by
    have h' : ((2 : ℝ) : ℂ) ^ p = ((2 : ℝ) : ℂ) ^ q := by simpa using h
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, Complex.ofReal_inj] at h'
    exact zpow_right_injective₀ two_pos (by norm_num) h'
  have h3 : ρ' (strongIncl G n ℓ s) (f T z w) = 0 := by
    have : ((monomialWeight G T s : ℂ) * ((2 : ℂ) ^ p - 2 ^ q)) •
        ρ' (strongIncl G n ℓ s) (f T z w) = 0 := by
      rw [mul_sub, sub_smul]
      exact sub_eq_zero.2 e
    exact (smul_eq_zero.1 this).resolve_left
      (mul_ne_zero (Units.ne_zero _) (sub_ne_zero.2 h2))
  have h4 := congrArg (ρ' (strongIncl G n ℓ s)⁻¹) h3
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at h4

/-- A homotopy `h` between differentials of degree one has degree `-1`: in no other degree is
`D' h + h D` invariant under `T_sc`, unless it vanishes. -/
theorem homotopy_degree {D : S.Field W W} {D' : S.Field W' W'} {h : S.Field W W'}
    (hσ : ∀ w, σ (σ w) = w) (hσ' : ∀ w, σ' (σ' w) = w)
    (hD : S.IsHomogeneous ρ σ ρ σ 1 D) (hD' : S.IsHomogeneous ρ' σ' ρ' σ' 1 D')
    (hh : S.IsHomogeneous ρ σ ρ' σ' p h)
    (h0 : S.compField σ' σ' D' h + S.compField σ σ' h D ≠ 0) :
    S.IsHomogeneous ρ σ ρ' σ' 0 (S.compField σ' σ' D' h + S.compField σ σ' h D) ↔ p = -1 := by
  have key : S.IsHomogeneous ρ σ ρ' σ' (1 + p)
      (S.compField σ' σ' D' h + S.compField σ σ' h D) :=
    (hD'.comp hh hσ').add (add_comm p 1 ▸ hh.comp hD hσ)
  refine ⟨fun h => ?_, fun h => by simpa [h] using key⟩
  have := degree_unique key h h0
  omega

/-- The shift `q ^ k t ^ m`: the same space, on which `(λ, μ)` acts by `λ ^ k μ ^ m` times its
former action. -/
abbrev shiftRep (ρ : Representation ℂ (EquivGroup G n ℓ) W) (k m : ℤ) :
    Representation ℂ (EquivGroup G n ℓ) W where
  toFun h := ((h.2.2.1 : ℂ) ^ k * (h.2.2.2 : ℂ) ^ m) • ρ h
  map_one' := by simp
  map_mul' g h := by
    ext w
    simp only [Prod.snd_mul, Prod.fst_mul, Units.val_mul, mul_zpow, map_mul, LinearMap.smul_apply,
      Module.End.mul_apply, map_smul, smul_smul]
    congr 1
    ring

/-- The shift `q ^ k t ^ m` keeps the differentials and all other homogeneous fields. -/
theorem shift_isHomogeneous_iff {f : S.Field W W'} (k m : ℤ) :
    S.IsHomogeneous (shiftRep ρ k m) σ (shiftRep ρ' k m) σ' p f ↔
      S.IsHomogeneous ρ σ ρ' σ' p f := by
  have key : ∀ s : StrongGroup G n ℓ, (s.2.2.1 : ℂ) ^ k * (s.2.2.2 : ℂ) ^ m ≠ 0 := fun s =>
    mul_ne_zero (zpow_ne_zero _ (Units.ne_zero _)) (zpow_ne_zero _ (Units.ne_zero _))
  have e : ∀ (s : StrongGroup G n ℓ) T z w,
      (f T (strongIncl G n ℓ s • z) (shiftRep ρ k m (strongIncl G n ℓ s) w) =
        ((monomialWeight G T s : ℂ) * (s.2.2.2 : ℂ) ^ p) •
          shiftRep ρ' k m (strongIncl G n ℓ s) (f T z w)) ↔
      (f T (strongIncl G n ℓ s • z) (ρ (strongIncl G n ℓ s) w) =
        ((monomialWeight G T s : ℂ) * (s.2.2.2 : ℂ) ^ p) •
          ρ' (strongIncl G n ℓ s) (f T z w)) := fun s T z w => by
    show f T (strongIncl G n ℓ s • z)
        (((s.2.2.1 : ℂ) ^ k * (s.2.2.2 : ℂ) ^ m) • ρ (strongIncl G n ℓ s) w) =
      _ • (((s.2.2.1 : ℂ) ^ k * (s.2.2.2 : ℂ) ^ m) • ρ' (strongIncl G n ℓ s) (f T z w)) ↔ _
    rw [map_smul, smul_comm]
    exact smul_right_injective _ (key s) |>.eq_iff
  exact ⟨fun h => ⟨h.regular, h.parity, fun s T z w => (e s T z w).1 (h.equivariant s T z w)⟩,
    fun h => ⟨h.regular, h.parity, fun s T z w => (e s T z w).2 (h.equivariant s T z w)⟩⟩

/-- The shifts `q ^ k t ^ m` and `q ^ k t ^ m'` of source and target, where those of `t` also move
the parities, take a field of degree `p` to one of degree `p + m - m'`. -/
theorem shift_isHomogeneous {f : S.Field W W'} (hf : S.IsHomogeneous ρ σ ρ' σ' p f)
    (k m m' : ℤ) :
    S.IsHomogeneous (shiftRep ρ k m) ((-1 : ℂ) ^ m • σ) (shiftRep ρ' k m') ((-1 : ℂ) ^ m' • σ')
      (p + m - m') f where
  regular := hf.regular
  parity T z w := by
    have h1 : (-1 : ℂ) ≠ 0 := by norm_num
    simp only [LinearMap.smul_apply, map_smul, hf.parity, smul_smul]
    congr 1
    rw [← zpow_add₀ h1, ← zpow_add₀ h1]
    rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite]
    congr 1
    simp only [Int.even_add, Int.even_sub, eq_iff_iff]
    tauto
  equivariant s T z w := by
    have h2 : ((s.2.2.2 : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    show f T _ (((s.2.2.1 : ℂ) ^ k * (s.2.2.2 : ℂ) ^ m) • ρ (strongIncl G n ℓ s) w) =
      _ • (((s.2.2.1 : ℂ) ^ k * (s.2.2.2 : ℂ) ^ m') • ρ' (strongIncl G n ℓ s) (f T z w))
    rw [map_smul, hf.equivariant, smul_smul, smul_smul]
    congr 1
    rw [zpow_sub₀ h2, zpow_add₀ h2]
    field_simp

/-- The group acts on an odd generator by its weight in `𝔫*` times `μ⁻¹`, so that multiplication
by the generator has, as a map, the weight of `t` times the root. -/
theorem ext_weight (s : StrongGroup G n ℓ) (a : Root n ℓ)
    (m : Finset (Root n ℓ) → S.Point → W) :
    Forms.ext a (S.formRep ρ s m) =
      ((s.2.2.2 : ℂ) * ((s.2.1 a.copy a.row : ℂ) / (s.2.1 a.copy a.col : ℂ))) •
        S.formRep ρ s (Forms.ext a m) := by
  rw [BorelSpace.formRep_ext, smul_smul]
  have e : (s.2.2.2 : ℂ) * ((s.2.1 a.copy a.row : ℂ) / (s.2.1 a.copy a.col : ℂ)) *
      (rootWeight G a s : ℂ) = 1 := by
    simp only [rootWeight, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
      Units.val_inv_eq_inv_val]
    field_simp
  rw [e, one_smul]

/-- The total operator, like a field of degree one, has the weight of `t`. -/
theorem totalOp_weight (hρ : IsRationalRep R₀ ρ) (hσ : ∀ w, σ (σ w) = w) {d : S.Field W W}
    (hd : S.IsHomogeneous ρ σ ρ σ 1 d) (s : StrongGroup G n ℓ)
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    S.totalOp ρ σ d (S.formRep ρ s m) =
      (s.2.2.2 : ℂ) • S.formRep ρ s (S.totalOp ρ σ d m) := by
  simp only [BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_formRep s hρ _ hm,
    BorelSpace.act_formRep s hσ hd, BorelSpace.formRep_add, smul_add, zpow_one]

/-! ### Maps of `ℂ[𝒵] ⊗ W` that are linear over the functions -/

/-- The group acts on the regular functions by `a ↦ a (h⁻¹ z)`. -/
def translate (S : BorelSpace G R₀ n ℓ) (h : EquivGroup G n ℓ) : S.ring →ₗ[ℂ] S.ring where
  toFun a := ⟨fun z => a.1 (h⁻¹ • z), section_mem_of_mem_prodRing (S.regular_smul a.1 a.2) h⁻¹⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The action of the group on the module `ℂ[𝒵] ⊗ W`. -/
def moduleRep (S : BorelSpace G R₀ n ℓ) (ρ : Representation ℂ (EquivGroup G n ℓ) W)
    (h : EquivGroup G n ℓ) : S.ring ⊗[ℂ] W →ₗ[ℂ] S.ring ⊗[ℂ] W :=
  TensorProduct.map (translate S h) (ρ h)

theorem tensorToMaps_smul (a : S.ring) (x : S.ring ⊗[ℂ] W) (z : S.Point) :
    tensorToMaps S.ring W (a • x) z = a.1 z • tensorToMaps S.ring W x z := by
  induction x with
  | zero => simp
  | tmul b w => simp [TensorProduct.smul_tmul', mul_smul]
  | add x y hx hy => simp [smul_add, hx, hy]

theorem tensorToMaps_moduleRep (h : EquivGroup G n ℓ) (x : S.ring ⊗[ℂ] W) (z : S.Point) :
    tensorToMaps S.ring W (moduleRep S ρ h x) z = ρ h (tensorToMaps S.ring W x (h⁻¹ • z)) := by
  induction x with
  | zero => simp
  | tmul b w => simp [moduleRep, translate]
  | add x y hx hy => simp [hx, hy]

theorem tensorToMaps_lTensor (τ : W →ₗ[ℂ] W') (x : S.ring ⊗[ℂ] W) (z : S.Point) :
    tensorToMaps S.ring W' (τ.lTensor S.ring x) z = τ (tensorToMaps S.ring W x z) := by
  induction x with
  | zero => simp
  | tmul b w => simp
  | add x y hx hy => simp [hx, hy]

/-- Every map of `ℂ[𝒵] ⊗ W` to `ℂ[𝒵] ⊗ W'` that is linear over the functions is given by its
values, one field of linear maps of `W` to `W'`, whose columns are regular. -/
theorem existsUnique_values (D : S.ring ⊗[ℂ] W →ₗ[S.ring] S.ring ⊗[ℂ] W') :
    ∃! L : S.Point → W →ₗ[ℂ] W', (∀ w, (fun z => L z w) ∈ regularMaps S.ring W') ∧
      ∀ x z, tensorToMaps S.ring W' (D x) z = L z (tensorToMaps S.ring W x z) := by
  let L : S.Point → W →ₗ[ℂ] W' := fun z =>
    { toFun := fun w => tensorToMaps S.ring W' (D (1 ⊗ₜ w)) z
      map_add' := fun v w => by simp [TensorProduct.tmul_add]
      map_smul' := fun c w => by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul S.ring c, map_smul, tensorToMaps_smul]
        rfl }
  refine ⟨L, ⟨fun w => ?_, fun x z => ?_⟩, fun L' h => funext fun z => LinearMap.ext fun w => ?_⟩
  · rw [← range_tensorToMaps]
    exact ⟨D (1 ⊗ₜ w), rfl⟩
  · induction x with
    | zero => simp
    | tmul a w =>
      have e : a ⊗ₜ[ℂ] w = a • ((1 : S.ring) ⊗ₜ[ℂ] w) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e, map_smul, tensorToMaps_smul, tensorToMaps_smul, map_smul]
      congr 1
      simp [L]
    | add x y hx hy => simp [hx, hy]
  · have e := h.2 (1 ⊗ₜ w) z
    rw [tensorToMaps_tmul] at e
    exact (congrArg (L' z) (one_smul ℂ w)).symm.trans e.symm

/-- A field without generators is homogeneous of degree `p` exactly when it gives the values of a
map of `ℂ[𝒵] ⊗ W` to `ℂ[𝒵] ⊗ W'` that is linear over the functions, has parity `p` and has degree
`t ^ p` for `G × T^ℓ × T_sc`; this map is unique.  For `W' = W` and `p = 1` it is odd, equivariant
and of degree `t`, as the differential of a matrix factorization is. -/
theorem isHomogeneous_iff_moduleMap {f : S.Field W W'} (hT : ∀ T, T ≠ ∅ → f T = 0) :
    S.IsHomogeneous ρ σ ρ' σ' p f ↔
      ∃! D : S.ring ⊗[ℂ] W →ₗ[S.ring] S.ring ⊗[ℂ] W',
        (∀ x z, tensorToMaps S.ring W' (D x) z = f ∅ z (tensorToMaps S.ring W x z)) ∧
        (∀ x, σ'.lTensor S.ring (D x) = (-1 : ℂ) ^ p • D (σ.lTensor S.ring x)) ∧
        ∀ s x, D (moduleRep S ρ (strongIncl G n ℓ s) x) =
          (s.2.2.2 : ℂ) ^ p • moduleRep S ρ' (strongIncl G n ℓ s) (D x) := by
  have hinj := tensorToMaps_injective (R := S.ring) (V := W')
  constructor
  · intro h
    let r : W →ₗ[ℂ] regularMaps S.ring W' :=
      { toFun := fun w => ⟨fun z => f ∅ z w, h.regular ∅ w⟩
        map_add' := fun v w => Subtype.ext (funext fun z => map_add (f ∅ z) v w)
        map_smul' := fun k w => Subtype.ext (funext fun z => map_smul (f ∅ z) k w) }
    let c : W →ₗ[ℂ] S.ring ⊗[ℂ] W' := (regularMapsEquiv S.ring W').symm.toLinearMap.comp r
    have hc : ∀ w z, tensorToMaps S.ring W' (c w) z = f ∅ z w := fun w z => by
      rw [← coe_regularMapsEquiv]
      simp [c, r]
    have hD : ∀ x z, tensorToMaps S.ring W' (LinearMap.liftBaseChange S.ring c x) z =
        f ∅ z (tensorToMaps S.ring W x z) := fun x z => by
      induction x with
      | zero => simp
      | tmul a w => simp [tensorToMaps_smul, hc]
      | add x y hx hy => simp [hx, hy]
    refine ⟨LinearMap.liftBaseChange S.ring c, ⟨hD, fun x => ?_, fun s x => ?_⟩,
      fun D' h' => LinearMap.ext fun x => hinj (funext fun z => (h'.1 x z).trans (hD x z).symm)⟩
    · refine hinj (funext fun z => ?_)
      rw [tensorToMaps_lTensor, hD, map_smul, Pi.smul_apply, hD, tensorToMaps_lTensor, h.parity]
      simp
    · refine hinj (funext fun z => ?_)
      rw [hD, tensorToMaps_moduleRep, map_smul, Pi.smul_apply, tensorToMaps_moduleRep, hD]
      have e := h.equivariant s ∅ ((strongIncl G n ℓ s)⁻¹ • z)
        (tensorToMaps S.ring W x ((strongIncl G n ℓ s)⁻¹ • z))
      rw [smul_inv_smul] at e
      simpa using e
  · rintro ⟨D, ⟨hv, hpar, hwt⟩, -⟩
    refine ⟨fun T w => ?_, fun T z w => ?_, fun s T z w => ?_⟩
    · by_cases h : T = ∅
      · subst h
        rw [← range_tensorToMaps]
        exact ⟨D (1 ⊗ₜ w), funext fun z => by simp [hv]⟩
      · simp only [hT T h]
        exact Submodule.zero_mem _
    · by_cases h : T = ∅
      · subst h
        have e := congrFun (congrArg (tensorToMaps S.ring W') (hpar (1 ⊗ₜ w))) z
        rw [tensorToMaps_lTensor, hv, map_smul, Pi.smul_apply, hv, tensorToMaps_lTensor] at e
        simpa using e
      · simp [hT T h]
    · by_cases h : T = ∅
      · subst h
        have e := congrFun (congrArg (tensorToMaps S.ring W') (hwt s (1 ⊗ₜ w)))
          (strongIncl G n ℓ s • z)
        rw [hv, tensorToMaps_moduleRep, map_smul, Pi.smul_apply, tensorToMaps_moduleRep, hv,
          inv_smul_smul] at e
        simpa using e
      · simp [hT T h]

end Cochains

/-- Between even lines the value of a field of degree `p` vanishes where `p` and the number of
generators have sum odd. -/
theorem even_lines_parity {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ n ℓ} {ρ ρ' : Representation ℂ (EquivGroup G n ℓ) ℂ} {p : ℤ}
    {f : S.Field ℂ ℂ} (hf : S.IsHomogeneous ρ LinearMap.id ρ' LinearMap.id p f)
    (T : Finset (Root n ℓ)) (z : S.Point) (h : Odd (p + T.card)) : f T z 1 = 0 := by
  have e := hf.parity T z 1
  simp only [LinearMap.id_coe, id_eq, h.neg_one_zpow, neg_one_smul] at e
  linear_combination (1 / 2 : ℂ) * e

/-! ### The differential of a factorization of the potential -/

/-- The even line of trivial weight and the odd one of weight `μ⁻¹`. -/
def pairRep (n : ℕ) : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) (ℂ × ℂ) where
  toFun h := LinearMap.prodMap LinearMap.id ((h.2.2.2⁻¹ : ℂˣ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
  map_one' := LinearMap.ext fun w => by simp
  map_mul' g h := LinearMap.ext fun w => by simp [smul_smul, mul_comm]

/-- The parity of the even and the odd line. -/
def pairSign : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- The field `[[0, W], [1, 0]]` of the potential `W`. -/
def pairDiff (n : ℕ) : (configurationSpace n 2).Field (ℂ × ℂ) (ℂ × ℂ) :=
  Forms.single ∅ fun z =>
    (potential n z • LinearMap.snd ℂ ℂ ℂ).prod (LinearMap.fst ℂ ℂ ℂ)

/-- The field `[[0, W], [1, 0]]` is of degree one, and squares to the potential. -/
theorem pairDiff_isHomogeneous :
    (configurationSpace n 2).IsHomogeneous (pairRep n) pairSign (pairRep n) pairSign 1
      (pairDiff n) ∧
      (configurationSpace n 2).compField pairSign pairSign (pairDiff n) (pairDiff n) =
        Forms.single ∅ fun z => potential n z • LinearMap.id := by
  refine ⟨⟨fun T w => ?_, fun T z w => ?_, fun s T z w => ?_⟩, ?_⟩
  · by_cases h : T = ∅
    · subst h
      have e : (fun z => pairDiff n ∅ z w) = (fun z => potential n z • ((w.2, 0) : ℂ × ℂ)) +
          fun _ => ((0, w.1) : ℂ × ℂ) := by
        funext z
        simp [pairDiff, Forms.single_apply_self]
      rw [e]
      exact add_mem (smul_vec_mem_regularMaps (potential_mem n) _) (const_mem_regularMaps _)
    · simp only [pairDiff, Forms.single_apply_ne h]
      exact Submodule.zero_mem _
  · by_cases h : T = ∅
    · subst h
      ext <;> simp [pairDiff, pairSign, Forms.single_apply_self]
    · simp [pairDiff, Forms.single_apply_ne h]
  · by_cases h : T = ∅
    · subst h
      simp only [pairDiff, Forms.single_apply_self]
      rw [show potential n (strongIncl (GL (Fin n) ℂ) n 2 s • z) = _ from potential_smul _ z]
      ext <;> simp [pairRep, strongIncl, Units.smul_def]
      field_simp
    · simp [pairDiff, Forms.single_apply_ne h]
  · rw [BorelSpace.compField, pairDiff, Forms.mul_single_empty]
    funext T z
    by_cases h : T = ∅
    · subst h
      ext <;> simp [Forms.single_apply_self]
    · simp [Forms.single_apply_ne h]

/-- The positive root of `GL 2`. -/
abbrev root₂ : Root 2 1 := ⟨0, 0, 1, by decide⟩

/-- The entry of `Ad g⁻¹ X` below the diagonal, on `𝒳_1` for `GL 2`. -/
def lowerEntry (z : ConfigPoint 2 1) : ℂ := (((z.g 0)⁻¹).val * z.X * (z.g 0).val) 1 0

/-- The even line of trivial weight and the odd one on which `(λ, μ)` and the diagonal matrix `c`
act by `λ² μ c₀ / c₁`. -/
def koszulRep : Representation ℂ (EquivGroup (GL (Fin 2) ℂ) 2 1) (ℂ × ℂ) where
  toFun h := LinearMap.prodMap LinearMap.id
    (((h.2.2.1 : ℂ) ^ 2 * (h.2.2.2 : ℂ) * rootChar root₂ h) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
  map_one' := LinearMap.ext fun w => by simp
  map_mul' g h := LinearMap.ext fun w => by
    simp only [map_mul, Prod.snd_mul, Prod.fst_mul, Units.val_mul]
    ext <;> simp
    ring

/-- The Koszul differential of the two functions whose product is `Tr (X Ad g Y)`. -/
def koszulDiff : (configurationSpace 2 1).Field (ℂ × ℂ) (ℂ × ℂ) :=
  Forms.single ∅ fun z =>
    (lowerEntry z • LinearMap.snd ℂ ℂ ℂ).prod (z.Y 0 0 1 • LinearMap.fst ℂ ℂ ℂ)

theorem lowerEntry_mem : lowerEntry ∈ (configurationSpace 2 1).ring := by
  have hg : ∀ i j, (fun z : ConfigPoint 2 1 => ((z.g 0)⁻¹).val i j) ∈ configRing 2 1 :=
    fun i j => by
      simpa [Matrix.coe_units_inv] using
        matrixInv_mem (g_mem_configRing 0) (detInv_mem_configRing 0) i j
  exact matrixMul_mem (matrixMul_mem hg X_mem_configRing) (g_mem_configRing 0) 1 0

theorem lowerEntry_smul (s : StrongGroup (GL (Fin 2) ℂ) 2 1) (z : ConfigPoint 2 1) :
    lowerEntry (strongIncl (GL (Fin 2) ℂ) 2 1 s • z) =
      ((s.2.2.1 : ℂ) ^ 2)⁻¹ * ((s.2.1 0 1 : ℂ) / (s.2.1 0 0 : ℂ)) * lowerEntry z := by
  obtain ⟨h, c, l, m⟩ := s
  show (((h * z.g 0 * (borelDiag (c 0) : GL (Fin 2) ℂ)⁻¹)⁻¹).val *
    (((l⁻¹ ^ 2 : ℂˣ) : ℂ) • (h.val * z.X * (h⁻¹).val)) *
      (h * z.g 0 * (borelDiag (c 0) : GL (Fin 2) ℂ)⁻¹).val) 1 0 = _
  have hinv : ((borelDiag (c 0) : GL (Fin 2) ℂ)⁻¹).val =
      Matrix.diagonal fun i => ((c 0 i)⁻¹ : ℂˣ).val := rfl
  rw [Matrix.mul_smul, Matrix.smul_mul, conj_entry, hinv, coe_borelDiag, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [lowerEntry, smul_eq_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow]
  ring

theorem upperEntry_smul (s : StrongGroup (GL (Fin 2) ℂ) 2 1) (z : ConfigPoint 2 1) :
    (strongIncl (GL (Fin 2) ℂ) 2 1 s • z).Y 0 0 1 =
      (s.2.2.1 : ℂ) ^ 2 * (s.2.2.2 : ℂ) ^ 2 * ((s.2.1 0 0 : ℂ) / (s.2.1 0 1 : ℂ)) * z.Y 0 0 1 := by
  obtain ⟨h, c, l, m⟩ := s
  have hinv : ((borelDiag (c 0) : GL (Fin 2) ℂ)⁻¹).val =
      Matrix.diagonal fun i => ((c 0 i)⁻¹ : ℂˣ).val := rfl
  show (((l ^ 2 * m ^ 2 : ℂˣ) : ℂ) • ((borelDiag (c 0) : GL (Fin 2) ℂ).val * z.Y 0 *
    ((borelDiag (c 0) : GL (Fin 2) ℂ)⁻¹).val)) 0 1 = _
  rw [hinv, coe_borelDiag, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [smul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  ring

theorem lowerEntry_mul_upperEntry (z : ConfigPoint 2 1) : lowerEntry z * z.Y 0 0 1 =
    (z.X * ((z.g 0).val * z.Y 0 * ((z.g 0)⁻¹).val)).trace := by
  have e : (z.X * ((z.g 0).val * z.Y 0 * ((z.g 0)⁻¹).val)).trace =
      ((((z.g 0)⁻¹).val * z.X * (z.g 0).val) * z.Y 0).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  rw [e, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, z.Y_strict 0 0 0 le_rfl, z.Y_strict 0 1 0 (by decide),
    z.Y_strict 0 1 1 le_rfl, lowerEntry]
  ring

/-- The Koszul differential is a field of degree one and squares to the potential
`Tr (X Ad g Y)`. -/
theorem koszulDiff_isHomogeneous :
    (configurationSpace 2 1).IsHomogeneous koszulRep pairSign koszulRep pairSign 1 koszulDiff ∧
      (configurationSpace 2 1).compField pairSign pairSign koszulDiff koszulDiff =
        Forms.single ∅ fun z =>
          (z.X * ((z.g 0).val * z.Y 0 * ((z.g 0)⁻¹).val)).trace • LinearMap.id := by
  refine ⟨⟨fun T w => ?_, fun T z w => ?_, fun s T z w => ?_⟩, ?_⟩
  · by_cases h : T = ∅
    · subst h
      have e : (fun z => koszulDiff ∅ z w) = fun z : (configurationSpace 2 1).Point =>
          lowerEntry z • ((w.2, 0) : ℂ × ℂ) + z.Y 0 0 1 • ((0, w.1) : ℂ × ℂ) := by
        funext z
        ext <;> simp [koszulDiff, Forms.single_apply_self]
      rw [e]
      exact add_mem (smul_vec_mem_regularMaps lowerEntry_mem _)
        (smul_vec_mem_regularMaps (Y_mem_configRing 0 0 1) _)
    · simp only [koszulDiff, Forms.single_apply_ne h]
      exact Submodule.zero_mem _
  · by_cases h : T = ∅
    · subst h
      ext <;> simp [koszulDiff, pairSign, Forms.single_apply_self]
    · simp [koszulDiff, Forms.single_apply_ne h]
  · by_cases h : T = ∅
    · subst h
      have h0 : (s.2.2.1 : ℂ) ≠ 0 := Units.ne_zero _
      have h1 : (s.2.2.2 : ℂ) ≠ 0 := Units.ne_zero _
      have h2 : (s.2.1 0 0 : ℂ) ≠ 0 := Units.ne_zero _
      have h3 : (s.2.1 0 1 : ℂ) ≠ 0 := Units.ne_zero _
      simp only [koszulDiff, Forms.single_apply_self]
      rw [show lowerEntry (strongIncl (GL (Fin 2) ℂ) 2 1 s • z) = _ from lowerEntry_smul s z,
        show (strongIncl (GL (Fin 2) ℂ) 2 1 s • z).Y 0 0 1 = _ from upperEntry_smul s z]
      have hr := rootChar_strongIncl root₂ s
      have hl : (strongIncl (GL (Fin 2) ℂ) 2 1 s).2.2 = s.2.2 := rfl
      ext
      · simp [koszulRep, hr, hl]
        field_simp
      · simp [koszulRep, hr, hl]
        field_simp
    · simp [koszulDiff, Forms.single_apply_ne h]
  · rw [BorelSpace.compField, koszulDiff, Forms.mul_single_empty]
    funext T z
    by_cases h : T = ∅
    · subst h
      have e := lowerEntry_mul_upperEntry z
      simp only [Forms.single_apply_self]
      ext <;> simp [-Matrix.coe_units_inv, ← e, mul_comm]
    · simp [Forms.single_apply_ne h]

end

end MatrixFactorization.FieldSanity
