import Canon.Lemmas.VonNeumann.Modular.BlockSum
import Canon.Lemmas.VonNeumann.Modular.ConeUniqueness

/-!
# A normal isomorphism between algebras with cyclic separating vectors is spatial

Let `π` be a faithful normal representation of `M` on `H'`, let `Ω` be cyclic and separating for
`M` and `Ω'` for its image. The modular conjugation of the two by two matrices over `x ⊕ π x`
turns the matrix unit between the two rows into a partial isometry of the commutant between the
two columns, that is, into a unitary intertwiner, and it sends `Ω` into the natural cone of `Ω'`
(Connes's two by two trick).

## Main results

* `TomitaTakesaki.IsCyclicSeparating.exists_unitary`: the intertwining unitary.
-/

universe u

open Filter Topology Bicommutant
open scoped InnerProductSpace ComplexOrder

noncomputable section

attribute [local instance] InnerProductSpace.complexToReal

namespace TomitaTakesaki

open VonNeumannAlgebra

namespace StandardSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (K : StandardSubspace H)

/-- Conjugation by `J` is multiplicative. -/
theorem conjOp_mul (a b : H →L[ℂ] H) : K.conjOp (a * b) = K.conjOp a * K.conjOp b :=
  ContinuousLinearMap.ext fun v => by simp [conjOp_apply, K.J_J]

/-- Conjugation by `J` commutes with the adjoint. -/
theorem conjOp_star (a : H →L[ℂ] H) : K.conjOp (star a) = star (K.conjOp a) := by
  simp only [ContinuousLinearMap.star_eq_adjoint]
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u w => ?_
  rw [conjOp_apply, conjOp_apply]
  conv_lhs => rw [← K.J_J w, K.inner_J_J]
  conv_rhs => rw [← K.J_J u, K.inner_J_J]
  exact (ContinuousLinearMap.adjoint_inner_right a (K.J w) (K.J u))

/-- Conjugation by `J` is an involution. -/
theorem conjOp_conjOp (a : H →L[ℂ] H) : K.conjOp (K.conjOp a) = a :=
  ContinuousLinearMap.ext fun v => by simp [conjOp_apply, K.J_J]

/-- An operator followed by `J` is `J` followed by the conjugate operator. -/
theorem J_apply (a : H →L[ℂ] H) (v : H) : K.J (a v) = K.conjOp a (K.J v) := by
  rw [conjOp_apply, K.J_J]

end StandardSubspace

namespace IsCyclicSeparating

/-- When a self-adjoint element of the algebra and one of the commutant agree on the vector, the
conjugation exchanges them. -/
theorem conjOp_eq_of_apply_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {Ω : H} (hΩ : IsCyclicSeparating M Ω)
    {a b : H →L[ℂ] H} (ha : a ∈ M) (has : IsSelfAdjoint a) (hb : b ∈ M.commutant)
    (hbs : IsSelfAdjoint b) (h : a Ω = b Ω) : hΩ.subspace.conjOp a = b := by
  set K := hΩ.subspace
  have hP : K.P (a Ω) = a Ω := K.P_eq_self_iff.2 (hΩ.apply_mem_subspace ha has)
  have hQ : K.Q (a Ω) = 0 := by rw [h]; exact hΩ.Q_commutant_apply hb hbs
  have hR : K.R (a Ω) = a Ω := by rw [StandardSubspace.R_apply, hP, hQ, add_zero]
  have hT : K.T (a Ω) = a Ω := by
    rw [StandardSubspace.T, K.isGapOperator.fc_apply_of_fixed hR (by fun_prop)]
    norm_num
  refine hΩ.commutant.ext (hΩ.conjOp_mem_commutant ha) hb ?_
  rw [hΩ.conjOp_apply_self, ← h]
  refine (congrArg (fun w => K.J w) hT.symm).trans ?_
  rw [K.J_T, StandardSubspace.D_apply, hP, hQ, sub_zero]

end IsCyclicSeparating

namespace BlockSum

variable {H H' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] {M : VonNeumannAlgebra H}
  {Ω : H} {Ω' : H'} (π : M.toStarSubalgebra →⋆ₐ[ℂ] (H' →L[ℂ] H'))
  (hπ : IsNormalMap fun x => π x)

/-- The projection on the first summand. -/
def fstProj (H H' : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] : Column H H' →L[ℂ] Column H H' :=
  inl H H' ∘L fst H H'

/-- The projection on the second summand. -/
def sndProj (H H' : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] : Column H H' →L[ℂ] Column H H' :=
  inr H H' ∘L snd H H'

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The value of the projection on the first summand. -/
@[simp] theorem fstProj_apply (v : Column H H') : fstProj H H' v = inl H H' (fst H H' v) := rfl

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The value of the projection on the second summand. -/
@[simp] theorem sndProj_apply (v : Column H H') : sndProj H H' v = inr H H' (snd H H' v) := rfl

omit [CompleteSpace H] [CompleteSpace H'] in
/-- Equal diagonal copies come from equal operators. -/
theorem amp_injective {A B : Column H H' →L[ℂ] Column H H'}
    (h : Bicommutant.amp (Fin 2) A = Bicommutant.amp (Fin 2) B) : A = B :=
  ContinuousLinearMap.ext fun v => by
    simpa [Bicommutant.inj_apply] using
      congrArg (fun X : Space H H' →L[ℂ] Space H H' => X (Bicommutant.inj (Fin 2) 0 v) 0) h

/-- The diagonal copy of an adjoint. -/
theorem amp_star (A : Column H H' →L[ℂ] Column H H') :
    Bicommutant.amp (Fin 2) (star A) = star (Bicommutant.amp (Fin 2) A) :=
  map_star (Bicommutant.ampHom (H := Column H H') (Fin 2)) A

/-- The diagonal copy of a product. -/
theorem amp_mul (A B : Column H H' →L[ℂ] Column H H') :
    Bicommutant.amp (Fin 2) (A * B) =
      Bicommutant.amp (Fin 2) A * Bicommutant.amp (Fin 2) B :=
  map_mul (Bicommutant.ampHom (H := Column H H') (Fin 2)) A B

variable {π hπ} (hN : IsCyclicSeparating (matrixAlgebra π hπ) (vec Ω Ω'))
include hN

/-- The conjugation exchanges the first diagonal unit and the projection on the first summand. -/
theorem conjOp_unit_zero :
    hN.subspace.conjOp (unit 0 0) = Bicommutant.amp (Fin 2) (fstProj H H') := by
  refine hN.conjOp_eq_of_apply_eq (unit_mem π hπ 0 0) (star_unit 0 0) (amp_mem_commutant π hπ
    (mem_commutant_columnAlgebra π hπ fun x v => column_ext (by simp) (by simp))) ?_
    (PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · rw [IsSelfAdjoint, ← amp_star, fstProj, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, adjoint_fst, adjoint_inl]
  · rw [unit_apply, Bicommutant.inj_apply, if_pos rfl, Bicommutant.amp_apply, vec_zero]
    exact column_ext (by simp) (by simp)
  · rw [unit_apply, Bicommutant.inj_apply, if_neg (by decide), Bicommutant.amp_apply, vec_one]
    exact column_ext (by simp) (by simp)

/-- The conjugation exchanges the second diagonal unit and the projection on the second
summand. -/
theorem conjOp_unit_one :
    hN.subspace.conjOp (unit 1 1) = Bicommutant.amp (Fin 2) (sndProj H H') := by
  refine hN.conjOp_eq_of_apply_eq (unit_mem π hπ 1 1) (star_unit 1 1) (amp_mem_commutant π hπ
    (mem_commutant_columnAlgebra π hπ fun x v => column_ext (by simp) (by simp))) ?_
    (PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · rw [IsSelfAdjoint, ← amp_star, sndProj, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, adjoint_snd, adjoint_inr]
  · rw [unit_apply, Bicommutant.inj_apply, if_neg (by decide), Bicommutant.amp_apply, vec_zero]
    exact column_ext (by simp) (by simp)
  · rw [unit_apply, Bicommutant.inj_apply, if_pos rfl, Bicommutant.amp_apply, vec_one]
    exact column_ext (by simp) (by simp)

/-- The conjugate of the unit between the rows is a unitary intertwiner between the summands. -/
theorem exists_intertwiner : ∃ U : H ≃ₗᵢ[ℂ] H',
    (∀ (x : M.toStarSubalgebra) v, U ((x : H →L[ℂ] H) v) = π x (U v)) ∧
      Bicommutant.inj (Fin 2) 1 (inr H H' (U Ω)) ∈ hN.naturalCone := by
  obtain ⟨T, hT, hTV⟩ := exists_amp_eq π hπ (hN.conjOp_mem_commutant (unit_mem π hπ 1 0))
  have hTT : star T * T = fstProj H H' := amp_injective <| by
    rw [amp_mul, amp_star, hTV, ← StandardSubspace.conjOp_star, ← StandardSubspace.conjOp_mul,
      star_unit, unit_mul_unit, conjOp_unit_zero]
  have hTT' : T * star T = sndProj H H' := amp_injective <| by
    rw [amp_mul, amp_star, hTV, ← StandardSubspace.conjOp_star, ← StandardSubspace.conjOp_mul,
      star_unit, unit_mul_unit, conjOp_unit_one]
  have hTTa : ∀ v, star T (T v) = inl H H' (fst H H' v) := fun v =>
    congrArg (fun A : Column H H' →L[ℂ] Column H H' => A v) hTT
  have hTTa' : ∀ v, T (star T v) = inr H H' (snd H H' v) := fun v =>
    congrArg (fun A : Column H H' →L[ℂ] Column H H' => A v) hTT'
  let U : H →L[ℂ] H' := snd H H' ∘L T ∘L inl H H'
  let W : H' →L[ℂ] H := fst H H' ∘L star T ∘L inr H H'
  have hTinl : ∀ v, inr H H' (U v) = T (inl H H' v) := fun v => by
    show inr H H' (snd H H' (T (inl H H' v))) = _
    rw [← hTTa', hTTa, fst_inl]
  have hWinr : ∀ v, inl H H' (W v) = star T (inr H H' v) := fun v => by
    show inl H H' (fst H H' (star T (inr H H' v))) = _
    rw [← hTTa, hTTa', snd_inr]
  have hWU : ∀ v, W (U v) = v := fun v => by
    show fst H H' (star T (inr H H' (U v))) = v
    rw [hTinl, hTTa, fst_inl, fst_inl]
  have hUW : ∀ v, U (W v) = v := fun v => by
    show snd H H' (T (inl H H' (W v))) = v
    rw [hWinr, hTTa', snd_inr, snd_inr]
  have hadj : U.adjoint = W := by
    simp only [U, W, ContinuousLinearMap.adjoint_comp, adjoint_inl, adjoint_snd,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.comp_assoc]
  refine ⟨{ toFun := U, invFun := W, left_inv := hWU, right_inv := hUW, map_add' := map_add U,
            map_smul' := map_smul U, norm_map' := fun v => ?_ }, fun x v => ?_, ?_⟩
  · show ‖U v‖ = ‖v‖
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ H]
    congr 2
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, hWU]
  · show snd H H' (T (inl H H' ((x : H →L[ℂ] H) v))) = π x (U v)
    rw [← sigma_inl π x v, ← sigma_comm π hπ hT x (inl H H' v)]
    exact snd_sigma π x _
  · show Bicommutant.inj (Fin 2) 1 (inr H H' (U Ω)) ∈ hN.naturalCone
    refine hN.coneGenerators_subset ⟨unit 1 0, unit_mem π hπ 1 0, ?_⟩
    rw [← hN.conjOp_apply_self, ← hTV, unit_apply, Bicommutant.amp_apply, vec_zero, ← hTinl]

omit hN

/-- The block of the second row and the second summand. -/
noncomputable def block (H H' : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] : H' →L[ℂ] Space H H' :=
  Bicommutant.inj (Fin 2) 1 ∘L inr H H'

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The coordinate of a vector of the block. -/
@[simp] theorem block_apply_one (v : H') : block H H' v 1 = inr H H' v := by
  simp [block, Bicommutant.inj_apply]

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The block preserves inner products. -/
theorem inner_block (u w : H') : ⟪block H H' u, block H H' w⟫_ℂ = ⟪u, w⟫_ℂ := by
  rw [show block H H' w = Bicommutant.inj (Fin 2) 1 (inr H H' w) from rfl, inner_inj,
    block_apply_one, inner_inr, snd_inr]

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The block preserves norms. -/
theorem norm_block (u : H') : ‖block H H' u‖ = ‖u‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ H', inner_block]

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The block is injective. -/
theorem block_injective : Function.Injective (block H H') := fun a b h => by
  simpa using congrArg (fun w : Space H H' => snd H H' (w 1)) h

variable (π) in
/-- The operator of the algebra acting as `π x` on the second row. -/
noncomputable def lift (x : M.toStarSubalgebra) : Space H H' →L[ℂ] Space H H' :=
  unit 1 1 * Bicommutant.amp (Fin 2) (sigma π x)

/-- It is a matrix over the algebra. -/
theorem lift_mem (x : M.toStarSubalgebra) : lift π x ∈ matrixAlgebra π hπ :=
  mul_mem (unit_mem π hπ 1 1) (amp_sigma_mem π hπ x)

/-- It acts as `π x` on the block. -/
theorem lift_block (x : M.toStarSubalgebra) (v : H') :
    lift π x (block H H' v) = block H H' (π x v) := by
  rw [lift, mul_apply_eq_comp, unit_apply, Bicommutant.amp_apply, block_apply_one, sigma_inr]
  rfl

/-- Its value at the diagonal vector. -/
theorem lift_vec (x : M.toStarSubalgebra) : lift π x (vec Ω Ω') = block H H' (π x Ω') := by
  rw [lift, mul_apply_eq_comp, unit_apply, Bicommutant.amp_apply, vec_one, sigma_inr]
  rfl

/-- A homomorphism of star-algebras preserves self-adjoint elements. -/
private theorem star_map_eq {A B : Type*} [Semiring A] [Algebra ℂ A] [Star A] [Semiring B]
    [Algebra ℂ B] [Star B] (f : A →⋆ₐ[ℂ] B) {x : A} (hx : IsSelfAdjoint x) : star (f x) = f x := by
  rw [← map_star, hx.star_eq]

/-- A symmetric operator that acts on the second row is self-adjoint. -/
private theorem isSelfAdjoint_of_row {A : Column H H' →L[ℂ] Column H H'}
    (hA : ∀ v w, ⟪A v, w⟫_ℂ = ⟪v, A w⟫_ℂ) {X : Space H H' →L[ℂ] Space H H'}
    (hX : ∀ w, X w = Bicommutant.inj (Fin 2) 1 (A (w 1))) : IsSelfAdjoint X := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u w => ?_).symm
  rw [hX, hX, inner_inj, ← inner_conj_symm, inner_inj, inner_conj_symm, hA]

/-- It is self-adjoint when `x` is. -/
theorem isSelfAdjoint_lift {x : M.toStarSubalgebra} (hx : IsSelfAdjoint x) :
    IsSelfAdjoint (lift π x) :=
  isSelfAdjoint_of_row (A := sigma π x) (fun v w => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      star_map_eq (sigma π) hx]) fun _ => rfl

include hN

/-- The conjugation of the matrices preserves the block. -/
theorem J_block (v : H') :
    hN.subspace.J (block H H' v) = block H H' (snd H H' (hN.subspace.J (block H H' v) 1)) := by
  have hz : block H H' v = unit 1 1 (Bicommutant.amp (Fin 2) (sndProj H H') (block H H' v)) := by
    rw [unit_apply, Bicommutant.amp_apply, block_apply_one, sndProj_apply, snd_inr]
    rfl
  have hc : hN.subspace.conjOp (Bicommutant.amp (Fin 2) (sndProj H H')) = unit 1 1 := by
    rw [← conjOp_unit_one hN, StandardSubspace.conjOp_conjOp]
  conv_lhs => rw [hz, StandardSubspace.J_apply, StandardSubspace.J_apply, conjOp_unit_one hN, hc,
    unit_apply, Bicommutant.amp_inj]
  rfl

/-- The conjugation of the matrices restricts to one of the block. -/
private theorem exists_blockConj : ∃ C : H' ≃ₗᵢ⋆[ℂ] H',
    ∀ v, block H H' (C v) = hN.subspace.J (block H H' v) :=
  ⟨{  toFun v := snd H H' (hN.subspace.J (block H H' v) 1)
      invFun v := snd H H' (hN.subspace.J (block H H' v) 1)
      left_inv v := block_injective (by rw [← J_block hN, ← J_block hN, StandardSubspace.J_J])
      right_inv v := block_injective (by rw [← J_block hN, ← J_block hN, StandardSubspace.J_J])
      map_add' u w := block_injective (by
        rw [map_add (block H H') (snd H H' _), ← J_block hN, ← J_block hN, ← J_block hN, ← map_add,
          ← map_add])
      map_smul' c u := block_injective (by
        rw [map_smul (block H H') ((starRingEnd ℂ) c), ← J_block hN, ← J_block hN, map_smul,
          StandardSubspace.J_smul, Complex.star_def])
      norm_map' v := by
        show ‖snd H H' (hN.subspace.J (block H H' v) 1)‖ = ‖v‖
        rw [← norm_block (H := H), ← J_block hN, StandardSubspace.norm_J, norm_block] },
    fun v => (J_block hN v).symm⟩

/-- The conjugation of the block. -/
noncomputable def blockConj : H' ≃ₗᵢ⋆[ℂ] H' := (exists_blockConj hN).choose

/-- The conjugation of the block, inside the matrices. -/
theorem block_blockConj (v : H') :
    block H H' (blockConj hN v) = hN.subspace.J (block H H' v) :=
  (exists_blockConj hN).choose_spec v

/-- The conjugation of the block is an involution. -/
theorem blockConj_blockConj (v : H') : blockConj hN (blockConj hN v) = v :=
  block_injective (by rw [block_blockConj, block_blockConj, StandardSubspace.J_J])

/-- The conjugation of the block fixes its vector. -/
theorem blockConj_self : blockConj hN Ω' = Ω' := block_injective <| by
  have h : block H H' Ω' = unit 1 1 (vec Ω Ω') := by rw [unit_apply, vec_one]; rfl
  rw [block_blockConj, h, StandardSubspace.J_apply, hN.J_self, conjOp_unit_one hN]
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [Bicommutant.amp_apply, vec_zero, unit_apply, Bicommutant.inj_apply, if_neg (by decide)]
    exact column_ext (by simp) (by simp)
  · rw [Bicommutant.amp_apply, vec_one, unit_apply, Bicommutant.inj_apply, if_pos rfl, vec_one]
    exact column_ext (by simp) (by simp)

/-- The conjugation of the block sends the algebra into its commutant. -/
theorem antiConj_blockConj_mem_commutant (x : M.toStarSubalgebra) :
    antiConj (blockConj hN) (π x) ∈ (IsNormalMap.range π hπ).commutant := by
  obtain ⟨S, hS, hSV⟩ := exists_amp_eq π hπ (hN.conjOp_mem_commutant (lift_mem x))
  have hval : ∀ v, antiConj (blockConj hN) (π x) v = snd H H' (S (inr H H' v)) := fun v => by
    have h : block H H' (antiConj (blockConj hN) (π x) v) =
        Bicommutant.amp (Fin 2) S (block H H' v) := by
      rw [antiConj_apply, block_blockConj, ← lift_block, block_blockConj, hSV,
        StandardSubspace.conjOp_apply]
    have h' := congrArg (fun w : Space H H' => snd H H' (w 1)) h
    simpa using h'
  refine mem_commutant_iff.2 fun g hg => ContinuousLinearMap.ext fun v => ?_
  obtain ⟨z, rfl⟩ := IsNormalMap.mem_range.1 hg
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hval, hval, ← sigma_inr π z v,
    ← sigma_comm π hπ hS z (inr H H' v), snd_sigma]

/-- The conjugation of the block sends the commutant into the algebra. -/
theorem antiConj_blockConj_mem {b : H' →L[ℂ] H'} (hb : b ∈ (IsNormalMap.range π hπ).commutant) :
    antiConj (blockConj hN) b ∈ IsNormalMap.range π hπ := by
  have hmem : inr H H' ∘L b ∘L snd H H' ∈ (columnAlgebra π hπ).commutant :=
    mem_commutant_columnAlgebra π hπ fun x v => column_ext (by simp) (by
      simpa using congrArg (fun A : H' →L[ℂ] H' => A (snd H H' v))
        (mem_commutant_iff.1 hb (π x) (IsNormalMap.mem_range.2 ⟨x, rfl⟩)))
  obtain ⟨z, hz⟩ := exists_entry_eq π hπ (hN.conjOp_mem (amp_mem_commutant π hπ hmem)) 1 1
  refine IsNormalMap.mem_range.2 ⟨z, ContinuousLinearMap.ext fun v => ?_⟩
  have h1 : π z v = snd H H' (sigma π z (inr H H' v)) := by rw [sigma_inr, snd_inr]
  rw [h1, hz]
  show snd H H' (hN.subspace.conjOp (Bicommutant.amp (Fin 2) (inr H H' ∘L b ∘L snd H H'))
    (block H H' v) 1) = _
  have h2 : hN.subspace.conjOp (Bicommutant.amp (Fin 2) (inr H H' ∘L b ∘L snd H H'))
      (block H H' v) = block H H' (antiConj (blockConj hN) b v) := by
    rw [StandardSubspace.conjOp_apply, antiConj_apply, block_blockConj]
    rw [← block_blockConj hN v]
    refine congrArg _ ?_
    show Bicommutant.amp (Fin 2) _ (Bicommutant.inj (Fin 2) 1 (inr H H' _)) = _
    rw [Bicommutant.amp_inj]
    rfl
  rw [h2, block_apply_one, snd_inr]

/-- The natural cone of the block lies in that of the matrices. -/
theorem block_mem_naturalCone (hΩ' : IsCyclicSeparating (IsNormalMap.range π hπ) Ω')
    (hJ : ∀ v, blockConj hN v = hΩ'.subspace.J v) {c : H'} (hc : c ∈ hΩ'.naturalCone) :
    block H H' c ∈ hN.naturalCone := by
  have hsub : hΩ'.naturalCone ⊆ block H H' ⁻¹' hN.naturalCone := by
    refine (isClosed_closure.preimage (block H H').continuous).closure_subset_iff.2
      (convexHull_min ?_ ((convex_convexHull ℝ _).closure.linear_preimage
        ((block H H').toLinearMap.restrictScalars ℝ)))
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
    refine hN.coneGenerators_subset ⟨lift π x, lift_mem x, ?_⟩
    rw [← hJ (π x Ω'), lift_vec, ← lift_block x (blockConj hN (π x Ω')), block_blockConj]
  exact hsub hc

end BlockSum

namespace IsCyclicSeparating

variable {H H' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] {M : VonNeumannAlgebra H}
  {Ω : H}

open BlockSum in
/-- **Isomorphic algebras with cyclic separating vectors are spatially isomorphic**, by a unitary
that carries the one vector into the natural cone of the other. -/
theorem exists_unitary (hΩ : IsCyclicSeparating M Ω)
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (H' →L[ℂ] H')) (hπ : IsNormalMap fun x => π x)
    (hinj : Function.Injective π) {Ω' : H'}
    (hΩ' : IsCyclicSeparating (IsNormalMap.range π hπ) Ω') :
    ∃ U : H ≃ₗᵢ[ℂ] H', (∀ (x : M.toStarSubalgebra) v, U ((x : H →L[ℂ] H) v) = π x (U v)) ∧
      U Ω ∈ hΩ'.naturalCone := by
  have hN := BlockSum.isCyclicSeparating π hπ hinj hΩ hΩ'
  have hJ : ∀ v, blockConj hN v = hΩ'.subspace.J v := by
    refine hΩ'.J_eq_of_positive (blockConj hN) (blockConj_blockConj hN) (blockConj_self hN) ?_
      (fun b hb => antiConj_blockConj_mem hN hb) ?_
    · intro a ha
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
      exact antiConj_blockConj_mem_commutant hN x
    · intro a ha has
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
      have hx : IsSelfAdjoint x := hinj (by rw [map_star, has.star_eq])
      rw [← inner_block (H := H), block_blockConj, ← lift_vec (Ω := Ω)]
      exact hN.inner_J_self_nonneg (hN.apply_mem_subspace (lift_mem x) (isSelfAdjoint_lift hx))
  obtain ⟨U, hU, hη⟩ := exists_intertwiner hN
  refine ⟨U, hU, hΩ'.mem_naturalCone_of_inner_nonneg fun c hc => ?_⟩
  rw [← inner_block (H := H)]
  exact hN.inner_naturalCone_nonneg (block_mem_naturalCone hN hΩ' hJ hc) hη

end IsCyclicSeparating

end TomitaTakesaki
