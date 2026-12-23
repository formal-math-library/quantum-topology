/-
The correction term of a stabilised Heegaard splitting.
-/
import Canon.Lemmas.SU2Rep.WordFamily
import Canon.Lemmas.Walker.Assembly.CorrectionTransport
import Canon.Lemmas.Walker.Frames.Basis
import Canon.Lemmas.Walker.Frames.Normal
import Canon.Lemmas.Walker.Frames.Symmetry
import Canon.Lemmas.Walker.Turning.Frame

/-!
# Stabilisation of a Heegaard splitting

A Heegaard splitting is stabilised by a handle of the surface whose two generators bound discs, the
first one in the second handlebody and the second one in the first handlebody.  The manifold remains
the same.  Let `F` and `F'` be the groups of the surface minus a disc before and after.  The normal
spaces of `F'` are those of `F` plus a plane, the contribution of the new handle.  The Lagrangian
lines of the two handlebodies in it are constant, the graphs of `-1` and `1` in a unitary frame, and
so the correction terms agree.

## Main results

* `ComparisonTheorems.Walker.IsCorrectionTerm.stabilise`: the correction term does not change when the
  splitting is stabilised.
-/

open Matrix Set unitInterval
open SU2Rep (su2Curve)
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

namespace Handle

variable {g : ℕ} {F F' : Type*} [Group F] [Group F'] (B : FreeGroupBasis (Fin g ⊕ Fin g) F)
  (B' : FreeGroupBasis (Fin (g + 1) ⊕ Fin (g + 1)) F') {χ : F →* Circle} {z w : F' → ℂ}

/-- The inclusion of the surface into the one with a new handle. -/
def incl : F →* F' := B.lift fun i => B' (i.map Fin.castSucc Fin.castSucc)

/-- The map that collapses the new handle. -/
def collapse : F' →* F :=
  B'.lift (Sum.elim (Fin.snoc (fun i => B (Sum.inl i)) 1) (Fin.snoc (fun i => B (Sum.inr i)) 1))

/-- The values of the inclusion on the basis. -/
theorem incl_basis (i : Fin g ⊕ Fin g) :
    incl B B' (B i) = B' (i.map Fin.castSucc Fin.castSucc) := by
  simp [incl]

/-- The collapse keeps the generators of the old surface. -/
theorem collapse_old (i : Fin g ⊕ Fin g) :
    collapse B B' (B' (i.map Fin.castSucc Fin.castSucc)) = B i := by
  rcases i with i | i <;> simp [collapse]

/-- The collapse kills the first new generator. -/
theorem collapse_inl_last : collapse B B' (B' (Sum.inl (Fin.last g))) = 1 := by
  simp [collapse]

/-- The collapse kills the second new generator. -/
theorem collapse_inr_last : collapse B B' (B' (Sum.inr (Fin.last g))) = 1 := by
  simp [collapse]

/-- The collapse is a left inverse of the inclusion. -/
theorem collapse_incl (γ : F) : collapse B B' (incl B B' γ) = γ :=
  DFunLike.congr_fun (B.ext_hom ((collapse B B').comp (incl B B')) (MonoidHom.id F) fun i => by
    rw [MonoidHom.comp_apply, incl_basis, collapse_old, MonoidHom.id_apply]) γ

/-- A property of all generators, the old and the two new ones. -/
theorem forall_index {p : Fin (g + 1) ⊕ Fin (g + 1) → Prop}
    (h : ∀ i : Fin g ⊕ Fin g, p (i.map Fin.castSucc Fin.castSucc)) (hl : p (Sum.inl (Fin.last g)))
    (hr : p (Sum.inr (Fin.last g))) (i : Fin (g + 1) ⊕ Fin (g + 1)) : p i := by
  rcases i with i | i
  · exact i.lastCases hl fun i => h (Sum.inl i)
  · exact i.lastCases hr fun i => h (Sum.inr i)

/-- A crossed homomorphism on the surface with a new handle is determined by its values on the old
surface and on the two new generators. -/
theorem crossed_ext (hz : IsCrossed (χ.comp (collapse B B')) z)
    (hw : IsCrossed (χ.comp (collapse B B')) w) (h : z ∘ incl B B' = w ∘ incl B B')
    (hl : z (B' (Sum.inl (Fin.last g))) = w (B' (Sum.inl (Fin.last g))))
    (hr : z (B' (Sum.inr (Fin.last g))) = w (B' (Sum.inr (Fin.last g)))) : z = w :=
  isCrossed_ext B' hz hw (forall_index (fun i => by
    rw [← incl_basis B B']
    exact congrFun h _) hl hr)

/-- The products of the commutators of the old handles. -/
theorem commutatorProd_eq (k : ℕ) (hk : k ≤ g) :
    SU2Rep.commutatorProd (fun i => B' (Sum.inl i)) (fun i => B' (Sum.inr i)) k =
      incl B B' (SU2Rep.commutatorProd (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) k) := by
  induction k with
  | zero => simp [SU2Rep.commutatorProd]
  | succ k ih =>
    have h := SU2Rep.commutatorProd_succ (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) ⟨k, hk⟩
    have h' := SU2Rep.commutatorProd_succ (fun i => B' (Sum.inl i)) (fun i => B' (Sum.inr i))
      (⟨k, hk⟩ : Fin g).castSucc
    simp only [Fin.val_castSucc] at h h'
    rw [h', h, ih (by omega)]
    simp only [map_mul, map_inv, incl_basis, Sum.map_inl, Sum.map_inr]

/-- The hermitian form on the surface with a new handle. -/
theorem hermitianForm_eq (hz : IsCrossed (χ.comp (collapse B B')) z)
    (hw : IsCrossed (χ.comp (collapse B B')) w) :
    hermitianForm (fun i => B' (Sum.inl i)) (fun i => B' (Sum.inr i)) (χ.comp (collapse B B')) z w =
      hermitianForm (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) χ (z ∘ incl B B')
          (w ∘ incl B B') +
        Complex.I * (z (B' (Sum.inl (Fin.last g))) * conj (w (B' (Sum.inr (Fin.last g)))) -
          z (B' (Sum.inr (Fin.last g))) * conj (w (B' (Sum.inl (Fin.last g))))) := by
  have hj : ∀ {z : F' → ℂ}, IsCrossed (χ.comp (collapse B B')) z → IsCrossed χ (z ∘ incl B B') :=
    fun hz x y => by simpa [collapse_incl] using hz (incl B B' x) (incl B B' y)
  have hs : ∀ i, squareCharacter (χ.comp (collapse B B')) (B' (i.map Fin.castSucc Fin.castSucc)) =
      squareCharacter χ (B i) := fun i => by simp [squareCharacter_apply, collapse_old]
  have ha := fun i => hs (Sum.inl i)
  have hb := fun i => hs (Sum.inr i)
  have hv : ∀ (z : F' → ℂ) i, handleValue (fun i => B' (Sum.inl i)) (fun i => B' (Sum.inr i))
      (χ.comp (collapse B B')) z i.castSucc = handleValue (fun i => B (Sum.inl i))
        (fun i => B (Sum.inr i)) χ (z ∘ incl B B') i := fun z i => by
    have h1 := incl_basis B B' (Sum.inl i)
    have h2 := incl_basis B B' (Sum.inr i)
    simp only [Sum.map_inl, Sum.map_inr] at h1 h2 ha hb
    simp only [handleValue, Fin.val_castSucc, commutatorProd_eq B B' i i.2.le, ha, hb, h1, h2,
      Function.comp_apply]
  simp only [Sum.map_inl, Sum.map_inr] at ha hb
  rw [hermitianForm_eq_sum hz hw, hermitianForm_eq_sum (hj hz) (hj hw), Fin.sum_univ_castSucc]
  simp only [hv, ha, hb]
  simp only [handleValue, squareCharacter_apply, MonoidHom.comp_apply, collapse_inl_last,
    collapse_inr_last, handleForm, handleCup, map_one, Circle.coe_one]
  simp only [map_sub, map_mul, map_add, map_div₀, map_one, Complex.conj_conj, Fin.val_last, one_pow,
    sub_self, mul_zero, sub_zero, one_mul, zero_mul, zero_add, add_zero]
  ring

/-- The vectors normal to the representations that lie in `Q` on the old surface and are trivial on
a new generator. -/
theorem normalVectors_eq (Q : Set (F →* specialUnitaryGroup (Fin 2) ℂ))
    {k : Fin (g + 1) ⊕ Fin (g + 1)} (hk : collapse B B' (B' k) = 1) :
    normalVectors {ρ | ρ.comp (incl B B') ∈ Q ∧ ρ (B' k) = 1} (χ.comp (collapse B B')) =
      {z | IsCrossed (χ.comp (collapse B B')) z ∧ z ∘ incl B B' ∈ normalVectors Q χ ∧
        z (B' k) = 0} := by
  have hχ : (χ.comp (collapse B B')).comp (incl B B') = χ :=
    MonoidHom.ext fun γ => congrArg χ (collapse_incl B B' γ)
  ext z
  constructor
  · intro hz
    refine ⟨isCrossed_of_mem_normalVectors hz, ?_, ?_⟩
    · have := comp_mem_normalVectors (Q := Q) (incl B B') (fun ρ hρ => hρ.1) hz
      rwa [hχ] at this
    · obtain ⟨ρ, X, hρ, h0, hX, hz⟩ := hz
      rw [hz]
      have h1 := hX (B' k) 0 1
      simp only [(hρ _).2] at h1
      exact h1.unique (hasDerivAt_const _ _)
  · rintro ⟨hz, ⟨ρ, X, hρ, h0, hX, hzX⟩, hk0⟩
    obtain ⟨y, hy⟩ : ∃ y : Fin (g + 1) ⊕ Fin (g + 1) → ℂ, ∀ i,
      y i = z (B' i) - z (incl B B' (collapse B B' (B' i))) := ⟨_, fun _ => rfl⟩
    obtain ⟨C, hC0, hC, hCd⟩ : ∃ C : Fin (g + 1) ⊕ Fin (g + 1) → ℝ → specialUnitaryGroup (Fin 2) ℂ,
        (∀ i, C i 0 = 1) ∧ (∀ i t, y i = 0 → C i t = 1) ∧ ∀ i p q,
          HasDerivAt (fun t => (C i t).1 p q) (SU2Rep.su2Mat 0 (y i).re (y i).im p q) 0 := by
      refine ⟨fun i => su2Curve ![0, (y i).re, (y i).im], fun i => SU2Rep.su2Curve_zero _,
        fun i t hi => ?_, fun i p q => SU2Rep.hasDerivAt_su2Curve _ p q⟩
      beta_reduce
      rw [hi, Complex.zero_re, Complex.zero_im, show (![0, 0, 0] : Fin 3 → ℝ) = 0 by simp,
        SU2Rep.su2Curve_zero_left]
    let τ : ℝ → F' →* specialUnitaryGroup (Fin 2) ℂ := fun t =>
      B'.lift fun i => C i t * ρ t (collapse B B' (B' i))
    have hτ : ∀ t i, τ t (B' i) = C i t * ρ t (collapse B B' (B' i)) := fun t i => by simp [τ]
    have hτ0 : τ 0 = abelianRep (χ.comp (collapse B B')) := B'.ext_hom _ _ fun i => by
      rw [hτ, hC0, one_mul, h0]
      rfl
    have hd := fun i => SU2Rep.hasDerivAt_mul_apply (hCd i)
      (HasVelocity.hasDerivAt hX (collapse B B' (B' i)))
    simp only [← hτ] at hd
    obtain ⟨Y, hY⟩ := exists_hasVelocity_of_basis B' hd
    refine ⟨τ, Y, fun t => ⟨?_, ?_⟩, hτ0, hY, congrFun (isCrossed_ext B' hz (hY.isCrossed hτ0) ?_)⟩
    · rw [show (τ t).comp (incl B B') = ρ t from B.ext_hom _ _ fun i => ?_]
      · exact hρ t
      · rw [MonoidHom.comp_apply, incl_basis, hτ, collapse_old, hC, one_mul]
        rw [hy, collapse_old, incl_basis, sub_self]
    · rw [hτ, hk, map_one, mul_one, hC]
      rw [hy, hk, map_one, hk0, hz.apply_one, sub_self]
    · intro i
      have h1 := SU2Rep.hasDerivAt_mul_apply (hCd i)
        (h := fun t => ρ t (collapse B B' (B' i)) * (ρ 0 (collapse B B' (B' i)))⁻¹) (hX _) 0 1
      have h2 : ∀ t, C i t * (ρ t (collapse B B' (B' i)) * (ρ 0 (collapse B B' (B' i)))⁻¹) =
          τ t (B' i) * (τ 0 (B' i))⁻¹ := fun t => by rw [hτ, hτ, hC0, one_mul, mul_assoc]
      simp only [h2] at h1
      rw [(hY (B' i) 0 1).unique h1, mul_inv_cancel, hC0, OneMemClass.coe_one, mul_one, one_mul,
        Matrix.add_apply, ← hzX, show SU2Rep.su2Mat 0 (y i).re (y i).im 0 1 = y i from
          Complex.re_add_im _, hy, Function.comp_apply, sub_add_cancel]

/-- The crossed homomorphism that vanishes on the old surface and has the values `x` and `y` at the
new generators. -/
def vector (χ : F →* Circle) (x y : ℂ) : F' → ℂ :=
  crossedHom B' (χ.comp (collapse B B'))
    (Sum.elim (Pi.single (Fin.last g) x) (Pi.single (Fin.last g) y))

/-- `vector` is a crossed homomorphism. -/
theorem isCrossed_vector (x y : ℂ) : IsCrossed (χ.comp (collapse B B')) (vector B B' χ x y) :=
  isCrossed_crossedHom _ _ _

/-- The value at the first new generator. -/
theorem vector_inl_last (x y : ℂ) : vector B B' χ x y (B' (Sum.inl (Fin.last g))) = x := by
  simp [vector, crossedHom_basis]

/-- The value at the second new generator. -/
theorem vector_inr_last (x y : ℂ) : vector B B' χ x y (B' (Sum.inr (Fin.last g))) = y := by
  simp [vector, crossedHom_basis]

/-- `vector` vanishes on the old surface. -/
theorem vector_comp_incl (x y : ℂ) : vector B B' χ x y ∘ incl B B' = 0 := by
  refine isCrossed_ext (χ := χ) B (fun γ δ => ?_) (fun γ δ => by simp) fun i => ?_
  · simpa [collapse_incl] using isCrossed_vector B B' (χ := χ) x y (incl B B' γ) (incl B B' δ)
  · rw [Function.comp_apply, incl_basis, vector, crossedHom_basis]
    rcases i with i | i <;> simp

/-- The vectors `e k` of the old surface and two vectors of the new handle. -/
def frame (χ : F →* Circle) (e : Fin g ⊕ Fin g → F → ℂ) : Fin (g + 1) ⊕ Fin (g + 1) → F' → ℂ :=
  Sum.elim
    (Fin.snoc (fun k => e (Sum.inl k) ∘ collapse B B') (vector B B' χ 1 (Complex.I / 2)))
    (Fin.snoc (fun k => e (Sum.inr k) ∘ collapse B B') (vector B B' χ (-1) (Complex.I / 2)))

/-- The vectors of the old surface in the frame. -/
theorem frame_old (e : Fin g ⊕ Fin g → F → ℂ) (k : Fin g ⊕ Fin g) :
    frame B B' χ e (k.map Fin.castSucc Fin.castSucc) = e k ∘ collapse B B' := by
  rcases k with k | k <;> simp [frame]

/-- The positive vector of the new handle. -/
theorem frame_inl_last (e : Fin g ⊕ Fin g → F → ℂ) :
    frame B B' χ e (Sum.inl (Fin.last g)) = vector B B' χ 1 (Complex.I / 2) := by
  simp [frame]

/-- The negative vector of the new handle. -/
theorem frame_inr_last (e : Fin g ⊕ Fin g → F → ℂ) :
    frame B B' χ e (Sum.inr (Fin.last g)) = vector B B' χ (-1) (Complex.I / 2) := by
  simp [frame]

/-- The frame is unitary if the `e k` are a unitary frame. -/
theorem isUnitaryFrame {e : Fin g ⊕ Fin g → F → ℂ}
    (he : IsUnitaryFrame (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) χ e) :
    IsUnitaryFrame (fun i => B' (Sum.inl i)) (fun i => B' (Sum.inr i)) (χ.comp (collapse B B'))
      (frame B B' χ e) := by
  have h1 : ∀ k, IsCrossed (χ.comp (collapse B B')) (frame B B' χ e k) := forall_index
    (fun k => by
      rw [frame_old]
      exact fun γ δ => by simp [he.1 k _ _])
    (by rw [frame_inl_last]; exact isCrossed_vector _ _ _ _)
    (by rw [frame_inr_last]; exact isCrossed_vector _ _ _ _)
  refine ⟨h1, ?_⟩
  have h2 : ∀ k, (e k ∘ collapse B B') ∘ incl B B' = e k := fun k =>
    funext fun γ => congrArg (e k) (collapse_incl B B' γ)
  have h3 : ∀ k, e k 1 = 0 := fun k => (he.1 k).apply_one
  have h4 : ∀ k l, hermitianForm (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) χ (e k) (e l) =
      fromBlocks 1 0 0 (-1) k l := fun k l => congrFun (congrFun he.2 k) l
  have h5 : ∀ w, hermitianForm (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) χ 0 w = 0 ∧
      hermitianForm (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) χ w 0 = 0 := fun w => by
    simp [hermitianForm, cupForm, cup]
  ext k l
  rw [of_apply, hermitianForm_eq B B' (h1 k) (h1 l)]
  revert k l
  refine forall_index (fun k => forall_index (fun l => ?_) ?_ ?_) (forall_index (fun l => ?_) ?_ ?_)
    (forall_index (fun l => ?_) ?_ ?_)
  all_goals simp only [frame_old, frame_inl_last, frame_inr_last, vector_comp_incl, h2, h4, h5,
    vector_inl_last, vector_inr_last, Function.comp_apply, collapse_inl_last, collapse_inr_last, h3,
    map_div₀, Complex.conj_I, map_ofNat, map_one, map_neg]
  · rcases k with k | k <;> rcases l with l | l <;> simp [one_apply]
  · rcases k with k | k <;> simp [one_apply]
  · rcases k with k | k <;> simp [one_apply]
  · rcases l with l | l <;> simp [one_apply, (Fin.castSucc_lt_last l).ne']
  · rw [fromBlocks_apply₁₁, one_apply_eq]
    linear_combination -Complex.I_sq
  · rw [fromBlocks_apply₁₂, Matrix.zero_apply]
    ring
  · rcases l with l | l <;> simp [one_apply, (Fin.castSucc_lt_last l).ne']
  · rw [fromBlocks_apply₂₁, Matrix.zero_apply]
    ring
  · rw [fromBlocks_apply₂₂, Matrix.neg_apply, one_apply_eq]
    linear_combination Complex.I_sq

/-- The unitary matrix with the blocks `U` and `ε`. -/
def block (ε : ℤˣ) (U : unitaryGroup (Fin g) ℂ) : unitaryGroup (Fin (g + 1)) ℂ :=
  ⟨(fromBlocks U.1 0 0 (((ε : ℤ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).reindex finSumFinEquiv
    finSumFinEquiv, by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_reindex, reindex_apply,
        reindex_apply, submatrix_mul_equiv, fromBlocks_conjTranspose, fromBlocks_multiply]
      have := mem_unitaryGroup_iff.1 U.2
      rw [star_eq_conjTranspose] at this
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [this]⟩

/-- The block matrix of `1` and `1`. -/
theorem block_one : block 1 (1 : unitaryGroup (Fin g) ℂ) = 1 := by
  refine Subtype.ext ?_
  change reindex _ _ (fromBlocks (1 : Matrix (Fin g) (Fin g) ℂ) 0 0 _) = 1
  simp

/-- The block matrix of an involution is one. -/
theorem block_sq (ε : ℤˣ) {U : unitaryGroup (Fin g) ℂ} (hU : U ^ 2 = 1) : block ε U ^ 2 = 1 := by
  have h : U.1 * U.1 = 1 := by
    rw [← pow_two]
    exact congrArg Subtype.val hU
  refine Subtype.ext ?_
  change (reindex _ _ (fromBlocks U.1 0 0 _)) ^ 2 = 1
  rw [pow_two, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [h]

/-- The determinant of the block matrix. -/
theorem det_block (ε : ℤˣ) (U : unitaryGroup (Fin g) ℂ) :
    (block ε U).1.det = U.1.det * (ε : ℤ) := by
  change (reindex _ _ (fromBlocks U.1 0 0 _)).det = _
  rw [det_reindex_self, det_fromBlocks_zero₂₁]
  simp

/-- The block matrix depends continuously on `U`. -/
theorem continuous_block (ε : ℤˣ) : Continuous (block (g := g) ε) :=
  Continuous.subtype_mk ((Continuous.matrix_fromBlocks continuous_subtype_val continuous_const
    continuous_const continuous_const).matrix_submatrix _ _) _

/-- The first entries of the image of a vector under the block matrix. -/
theorem block_mulVec_castSucc (ε : ℤˣ) (U : unitaryGroup (Fin g) ℂ) (y : Fin (g + 1) → ℂ)
    (k : Fin g) : ((block ε U).1 *ᵥ y) k.castSucc = (U.1 *ᵥ fun i => y i.castSucc) k := by
  change ((fromBlocks U.1 0 0 _).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *ᵥ y) _ = _
  rw [submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_apply,
    show finSumFinEquiv.symm k.castSucc = Sum.inl k from finSumFinEquiv_symm_apply_castAdd k,
    Sum.elim_inl, zero_mulVec, add_zero]
  rfl

/-- The last entry of the image of a vector under the block matrix. -/
theorem block_mulVec_last (ε : ℤˣ) (U : unitaryGroup (Fin g) ℂ) (y : Fin (g + 1) → ℂ) :
    ((block ε U).1 *ᵥ y) (Fin.last g) = (ε : ℤ) * y (Fin.last g) := by
  change ((fromBlocks U.1 0 0 _).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *ᵥ y) _ = _
  rw [submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_apply,
    show finSumFinEquiv.symm (Fin.last g) = Sum.inr 0 from finSumFinEquiv_symm_apply_natAdd 0,
    Sum.elim_inr, zero_mulVec, zero_add, smul_mulVec, one_mulVec]
  rfl

/-- The vectors of the graph of the block matrix in the frame. -/
theorem sum_frame (ε : ℤˣ) (U : unitaryGroup (Fin g) ℂ) (e : Fin g ⊕ Fin g → F → ℂ)
    (y : Fin (g + 1) → ℂ) :
    ∑ k, (y k • frame B B' χ e (Sum.inl k) + ((block ε U).1 *ᵥ y) k • frame B B' χ e (Sum.inr k)) =
      (∑ k, (y k.castSucc • e (Sum.inl k) + (U.1 *ᵥ fun i => y i.castSucc) k • e (Sum.inr k))) ∘
          collapse B B' +
        (y (Fin.last g) • vector B B' χ 1 (Complex.I / 2) +
          ((ε : ℤ) * y (Fin.last g)) • vector B B' χ (-1) (Complex.I / 2)) := by
  rw [Fin.sum_univ_castSucc, frame_inl_last, frame_inr_last, block_mulVec_last]
  congr 1
  ext γ
  simp only [block_mulVec_castSucc, Finset.sum_apply, Function.comp_apply, Pi.add_apply,
    Pi.smul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show Sum.inl k.castSucc = Sum.map Fin.castSucc Fin.castSucc (Sum.inl k) from rfl,
    show Sum.inr k.castSucc = Sum.map Fin.castSucc Fin.castSucc (Sum.inr k) from rfl,
    frame_old, frame_old]
  rfl

/-- The graph of the block matrix in the frame. -/
theorem isGraph (ε : ℤˣ) {e : Fin g ⊕ Fin g → F → ℂ} (he : ∀ k, IsCrossed χ (e k))
    {U : unitaryGroup (Fin g) ℂ} {L : Set (F → ℂ)} (h : IsGraph e U L) :
    IsGraph (frame B B' χ e) (block ε U) {z | IsCrossed (χ.comp (collapse B B')) z ∧
      z ∘ incl B B' ∈ L ∧ ∃ t : ℂ, z (B' (Sum.inl (Fin.last g))) = (1 - (ε : ℤ)) * t ∧
        z (B' (Sum.inr (Fin.last g))) = (1 + (ε : ℤ)) * (Complex.I / 2) * t} := by
  have h0 : ∀ x y : Fin g → ℂ, IsCrossed χ (∑ k, (x k • e (Sum.inl k) + y k • e (Sum.inr k))) :=
    fun x y => by
      have := IsCrossed.sum he (Sum.elim x y)
      rwa [Fintype.sum_sum_type, ← Finset.sum_add_distrib] at this
  have h1 : ∀ {f : F → ℂ} (t : ℂ), IsCrossed χ f →
      let z := f ∘ collapse B B' + (t • vector B B' χ 1 (Complex.I / 2) +
        ((ε : ℤ) * t) • vector B B' χ (-1) (Complex.I / 2))
      IsCrossed (χ.comp (collapse B B')) z ∧ z ∘ incl B B' = f ∧
        z (B' (Sum.inl (Fin.last g))) = (1 - (ε : ℤ)) * t ∧
        z (B' (Sum.inr (Fin.last g))) = (1 + (ε : ℤ)) * (Complex.I / 2) * t := by
    intro f t hf z
    have hv := fun x y γ => congrFun (vector_comp_incl B B' (χ := χ) x y) γ
    simp only [Function.comp_apply] at hv
    refine ⟨fun γ δ => ?_, funext fun γ => ?_, ?_, ?_⟩
    · simp only [z, Pi.add_apply, Pi.smul_apply, Function.comp_apply, map_mul, hf _ _,
        isCrossed_vector B B' _ _ _ _, smul_eq_mul, MonoidHom.comp_apply]
      ring
    · simp [z, collapse_incl, hv]
    · simp only [z, Pi.add_apply, Pi.smul_apply, Function.comp_apply, collapse_inl_last,
        hf.apply_one, vector_inl_last, smul_eq_mul]
      ring
    · simp only [z, Pi.add_apply, Pi.smul_apply, Function.comp_apply, collapse_inr_last,
        hf.apply_one, vector_inr_last, smul_eq_mul]
      ring
  rw [IsGraph]
  simp only [sum_frame]
  ext z
  constructor
  · rintro ⟨hz, hL, t, hl, hr⟩
    rw [h] at hL
    obtain ⟨y, hy⟩ := hL
    obtain ⟨h2, h3, h4, h5⟩ := h1 t (h0 y (U.1 *ᵥ y))
    refine ⟨Fin.snoc y t, ?_⟩
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact crossed_ext B B' h2 hz (h3.trans hy) (h4.trans hl.symm) (h5.trans hr.symm)
  · rintro ⟨y, rfl⟩
    obtain ⟨h2, h3, h4, h5⟩ := h1 (y (Fin.last g))
      (h0 (fun k => y k.castSucc) (U.1 *ᵥ fun k => y k.castSucc))
    exact ⟨h2, h3 ▸ h ▸ ⟨_, rfl⟩, _, h4, h5⟩

/-- The normal vectors of the second handlebody, in which the first new generator bounds a disc. -/
theorem isGraph_second {Q : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {e : Fin g ⊕ Fin g → F → ℂ}
    (he : ∀ k, IsCrossed χ (e k)) {U : unitaryGroup (Fin g) ℂ}
    (h : IsGraph e U (normalVectors Q χ)) : IsGraph (frame B B' χ e) (block 1 U)
      (normalVectors {ρ | ρ.comp (incl B B') ∈ Q ∧ ρ (B' (Sum.inl (Fin.last g))) = 1}
        (χ.comp (collapse B B'))) := by
  convert isGraph B B' 1 he h using 1
  rw [normalVectors_eq B B' Q (collapse_inl_last B B')]
  ext z
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · exact ⟨-Complex.I * z (B' (Sum.inr (Fin.last g))), by simp [h], by
      simp only [Units.val_one, Int.cast_one]
      linear_combination z (B' (Sum.inr (Fin.last g))) * Complex.I_sq⟩
  · rintro ⟨t, h, -⟩
    simpa using h

/-- The normal vectors of the first handlebody, in which the second new generator bounds a disc. -/
theorem isGraph_first {Q : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {e : Fin g ⊕ Fin g → F → ℂ}
    (he : ∀ k, IsCrossed χ (e k)) {U : unitaryGroup (Fin g) ℂ}
    (h : IsGraph e U (normalVectors Q χ)) : IsGraph (frame B B' χ e) (block (-1) U)
      (normalVectors {ρ | ρ.comp (incl B B') ∈ Q ∧ ρ (B' (Sum.inr (Fin.last g))) = 1}
        (χ.comp (collapse B B'))) := by
  convert isGraph B B' (-1) he h using 1
  rw [normalVectors_eq B B' Q (collapse_inr_last B B')]
  ext z
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · exact ⟨z (B' (Sum.inl (Fin.last g))) / 2, by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      ring, by simp [h]⟩
  · rintro ⟨t, -, h⟩
    simpa using h

/-- The relative first Chern number of the stabilised splitting. -/
theorem isChernNumber {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {v₁ v₂ : Additive F →+ ℝ} {N : ℤ}
    (h : IsChernNumber (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) Q₁ Q₂ v₁ v₂ N) :
    IsChernNumber (fun i => B' (Sum.inl i)) (fun i => B' (Sum.inr i))
      (fun s => {ρ | ρ.comp (incl B B') ∈ Q₁ s ∧ ρ (B' (Sum.inr (Fin.last g))) = 1})
      {ρ | ρ.comp (incl B B') ∈ Q₂ ∧ ρ (B' (Sum.inl (Fin.last g))) = 1}
      (v₁.comp (MonoidHom.toAdditive (collapse B B')))
      (v₂.comp (MonoidHom.toAdditive (collapse B B'))) N := by
  obtain ⟨e, U₀, U₁, θ, he, hQ₂, hQ₁, ⟨i₁, i₂, i₃, i₄⟩, hθ, hN⟩ := h
  refine ⟨⟨fun p => frame B B' (character ((p.1 : ℝ) • v₁ - (p.2 : ℝ) • v₂)) (e p), ?_⟩,
    ⟨fun s => block (-1) (U₀ s), (continuous_block _).comp U₀.continuous⟩,
    ⟨fun s => block (-1) (U₁ s), (continuous_block _).comp U₁.continuous⟩, θ, fun s t => ?_,
    fun t => ?_, fun s => ?_, ⟨block_sq _ i₁, block_sq _ i₂, block_sq _ i₃, block_sq _ i₄⟩,
    fun s => ?_, hN⟩
  · refine continuous_pi (forall_index (fun k => ?_) ?_ ?_)
    · simp only [frame_old]
      exact continuous_pi fun γ =>
        (continuous_apply _).comp ((continuous_apply _).comp e.continuous)
    all_goals
      simp only [frame_inl_last, frame_inr_last]
      refine continuous_pi fun γ => continuous_of_isCrossed B' (fun i => ?_)
        (fun p => isCrossed_vector B B' _ _) (fun i => ?_) γ
      · exact Circle.exp.continuous.comp (continuous_const.mul
          (((continuous_subtype_val.comp continuous_fst).mul continuous_const).sub
            ((continuous_subtype_val.comp continuous_snd).mul continuous_const)))
      · simp only [vector, crossedHom_basis]
        exact continuous_const
  · exact isUnitaryFrame B B' (he s t)
  · have h₀ := isGraph_second B B' (he 0 t).1 (hQ₂ t).1
    have h₁ := isGraph_second B B' (he 1 t).1 (hQ₂ t).2
    rw [block_one] at h₀ h₁
    exact ⟨h₀, h₁⟩
  · exact ⟨isGraph_first B B' (he s 0).1 (hQ₁ s).1, isGraph_first B B' (he s 1).1 (hQ₁ s).2⟩
  · change (block (-1) (U₀ s)).1.det = _ * (block (-1) (U₁ s)).1.det
    rw [det_block, det_block, hθ, mul_assoc]

end Handle

open Casson.IsCassonOrientation Handle

/-- **The correction term does not change when the splitting is stabilised** by a new handle of the
surface, whose first generator bounds a disc in the second handlebody and whose second one bounds a
disc in the first handlebody. -/
theorem IsCorrectionTerm.stabilise {g : ℕ} {F F' : Type*} [Group F] [Group F']
    {c : FreeGroupBasis (Fin (2 * g)) F} {c' : FreeGroupBasis (Fin (2 * (g + 1))) F'}
    {j : F →* F'} (ha : ∀ i, j (evenTerms c i) = evenTerms c' i.castSucc)
    (hb : ∀ i, j (oddTerms c i) = oddTerms c' i.castSucc) {χ : F' →* Circle}
    (hχa : χ (evenTerms c' (Fin.last g)) = 1) (hχb : χ (oddTerms c' (Fin.last g)) = 1)
    {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {r : ℝ}
    (h : IsCorrectionTerm c Q₁ Q₂ (χ.comp j) r) :
    IsCorrectionTerm c' (fun s => {ρ | ρ.comp j ∈ Q₁ s ∧ ρ (oddTerms c' (Fin.last g)) = 1})
      {ρ | ρ.comp j ∈ Q₂ ∧ ρ (evenTerms c' (Fin.last g)) = 1} χ r := by
  obtain ⟨B, hBa, hBb⟩ := exists_basis_evenTerms_oddTerms c
  obtain ⟨B', hBa', hBb'⟩ := exists_basis_evenTerms_oddTerms c'
  obtain ⟨v₁, v₂, N, h₁, h₁χ, h₂, h₂χ, hN, hr⟩ := h
  rw [hBa, hBb] at hN hr
  simp only [hBa, hBa'] at ha
  simp only [hBb, hBb'] at hb
  rw [hBa'] at hχa
  rw [hBb'] at hχb
  have hj : j = incl B B' := B.ext_hom _ _ fun i => by
    rw [incl_basis]
    rcases i with i | i
    · exact ha i
    · exact hb i
  subst hj
  have hχ : (χ.comp (incl B B')).comp (collapse B B') = χ := B'.ext_hom _ _ (forall_index
    (fun i => by simp [collapse_old, incl_basis]) (by simp [collapse_inl_last, hχa])
    (by simp [collapse_inr_last, hχb]))
  have hv : ∀ (v : Additive F →+ ℝ) γ, abelianRep (character (v.comp (MonoidHom.toAdditive
      (collapse B B')))) γ = abelianRep (character v) (collapse B B' γ) := fun _ _ => rfl
  have hQ : ∀ v : Additive F →+ ℝ, (abelianRep (character (v.comp (MonoidHom.toAdditive
      (collapse B B'))))).comp (incl B B') = abelianRep (character v) := fun v =>
    MonoidHom.ext fun γ => by rw [MonoidHom.comp_apply, hv, collapse_incl]
  rw [IsCorrectionTerm, hBa', hBb']
  refine ⟨v₁.comp (MonoidHom.toAdditive (collapse B B')),
    v₂.comp (MonoidHom.toAdditive (collapse B B')), N, fun s => ⟨?_, ?_⟩, ?_, fun t => ⟨?_, ?_⟩, ?_,
    isChernNumber B B' hN, ?_⟩
  · exact (hQ (s • v₁)).symm ▸ h₁ s
  · exact (hv (s • v₁) _).trans (by rw [collapse_inr_last, map_one])
  · rw [← hχ, ← h₁χ]
    rfl
  · exact (hQ (t • v₂)).symm ▸ h₂ t
  · exact (hv (t • v₂) _).trans (by rw [collapse_inl_last, map_one])
  · rw [← hχ, ← h₂χ]
    rfl
  · rw [hr, intersectionForm, intersectionForm, Fin.sum_univ_castSucc]
    have h1 := fun i => collapse_old B B' (Sum.inl i)
    have h2 := fun i => collapse_old B B' (Sum.inr i)
    simp only [Sum.map_inl, Sum.map_inr] at h1 h2
    simp [h1, h2, collapse_inl_last, collapse_inr_last]

end ComparisonTheorems.Walker
