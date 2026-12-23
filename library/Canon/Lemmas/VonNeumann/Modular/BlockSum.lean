import Canon.Lemmas.VonNeumann.NormalHom.Structure
import Canon.Lemmas.VonNeumann.Modular.Duality
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# A representation next to the defining one, and its two by two matrices

For a normal representation `π` of `M` on `H'` the operators `x ⊕ π x` form a von Neumann algebra
`R` on `H ⊕ H'`, and the two by two matrices over `R` form a von Neumann algebra on two copies of
`H ⊕ H'`, whose commutant consists of the diagonal copies of the commutant of `R`. When `Ω` and
`Ω'` are cyclic and separating for `M` and its image, the diagonal vector built from them is
cyclic and separating for the matrices.

## Main results

* `TomitaTakesaki.dense_intertwiner_apply`: the values at `Ω` of the intertwiners are dense.
* `TomitaTakesaki.BlockSum.isCyclicSeparating`: the diagonal vector is cyclic and separating.
-/

universe u

open Filter Topology Bicommutant
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace TomitaTakesaki

variable {H H' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {M : VonNeumannAlgebra H}

open VonNeumannAlgebra

/-- A subspace with zero orthogonal complement is dense. -/
theorem dense_of_forall_inner {S : Submodule ℂ H}
    (h : ∀ w, (∀ s ∈ S, ⟪w, s⟫_ℂ = 0) → w = 0) : Dense (S : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  exact fun w hw => h w ((Submodule.mem_orthogonal' S w).1 hw)

/-- The orbit of a vector under an algebra is dense when nothing is orthogonal to it. -/
theorem dense_apply_of_forall_inner (N : VonNeumannAlgebra H) {Ω : H}
    (h : ∀ w, (∀ a ∈ N, ⟪w, a Ω⟫_ℂ = 0) → w = 0) :
    Dense ((fun a : H →L[ℂ] H => a Ω) '' (N : Set (H →L[ℂ] H))) := by
  have hd := dense_of_forall_inner (S := N.toStarSubalgebra.toSubalgebra.toSubmodule.map
    (ContinuousLinearMap.apply ℂ H Ω).toLinearMap) fun w hw => h w fun a ha =>
      hw _ (Submodule.mem_map_of_mem ha)
  exact hd

/-- **The values at a separating vector of the intertwiners are dense.** -/
theorem dense_intertwiner_apply {Ω : H} (hΩ : IsCyclicSeparating M Ω)
    (f : M.toStarSubalgebra →⋆ₐ[ℂ] (H' →L[ℂ] H')) (hf : IsNormalMap fun x => f x) {η : H'}
    (hη : ∀ T : H →L[ℂ] H', (∀ x : M.toStarSubalgebra, T ∘L (x : H →L[ℂ] H) = f x ∘L T) →
      ⟪η, T Ω⟫_ℂ = 0) : η = 0 := by
  by_contra h0
  obtain ⟨T, v, hT, hv⟩ := IsNormalMap.exists_intertwiner_inner_ne_zero f hf h0
  refine hv (congrFun (Continuous.ext_on (f := fun w => ⟪η, T w⟫_ℂ) (g := fun _ => 0)
    hΩ.dense_commutant (continuous_const.inner T.continuous) continuous_const ?_) v)
  rintro _ ⟨b, hb, rfl⟩
  exact hη (T ∘L b) fun x => by
    rw [ContinuousLinearMap.comp_assoc,
      show b ∘L (x : H →L[ℂ] H) = (x : H →L[ℂ] H) ∘L b from (mem_commutant_iff.1 hb _ x.2).symm,
      ← ContinuousLinearMap.comp_assoc, hT, ContinuousLinearMap.comp_assoc]

namespace BlockSum

variable (H H')

/-- The sum of the two spaces. -/
abbrev Column : Type u := WithLp 2 (H × H')

/-- The first inclusion. -/
def inl : H →L[ℂ] Column H H' :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H').symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℂ H H'

/-- The second inclusion. -/
def inr : H' →L[ℂ] Column H H' :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H').symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℂ H H'

/-- The first projection. -/
def fst : Column H H' →L[ℂ] H := WithLp.fstL 2 ℂ H H'

/-- The second projection. -/
def snd : Column H H' →L[ℂ] H' := WithLp.sndL 2 ℂ H H'

variable {H H'}

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The first coordinate of the first inclusion. -/
@[simp] theorem fst_inl (v : H) : fst H H' (inl H H' v) = v := rfl

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The second coordinate of the second inclusion. -/
@[simp] theorem snd_inr (v : H') : snd H H' (inr H H' v) = v := rfl

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The second coordinate of the first inclusion. -/
@[simp] theorem snd_inl (v : H) : snd H H' (inl H H' v) = 0 := rfl

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The first coordinate of the second inclusion. -/
@[simp] theorem fst_inr (v : H') : fst H H' (inr H H' v) = 0 := rfl

omit [CompleteSpace H] [CompleteSpace H'] in
/-- A vector of the sum is determined by its coordinates. -/
theorem column_ext {v w : Column H H'} (h₁ : fst H H' v = fst H H' w)
    (h₂ : snd H H' v = snd H H' w) : v = w :=
  WithLp.ofLp_injective _ (Prod.ext h₁ h₂)

omit [CompleteSpace H] [CompleteSpace H'] in
/-- Inner products against the first inclusion. -/
theorem inner_inl (w : Column H H') (v : H) : ⟪w, inl H H' v⟫_ℂ = ⟪fst H H' w, v⟫_ℂ := by
  simp [inl, fst, WithLp.prod_inner_apply]

omit [CompleteSpace H] [CompleteSpace H'] in
/-- Inner products against the second inclusion. -/
theorem inner_inr (w : Column H H') (v : H') : ⟪w, inr H H' v⟫_ℂ = ⟪snd H H' w, v⟫_ℂ := by
  simp [inr, snd, WithLp.prod_inner_apply]

/-- The adjoint of the first projection is the first inclusion. -/
theorem adjoint_fst : (fst H H').adjoint = inl H H' :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => by
    rw [← inner_conj_symm, inner_inl, inner_conj_symm]).symm

/-- The adjoint of the second projection is the second inclusion. -/
theorem adjoint_snd : (snd H H').adjoint = inr H H' :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => by
    rw [← inner_conj_symm, inner_inr, inner_conj_symm]).symm

/-- The adjoint of the first inclusion is the first projection. -/
theorem adjoint_inl : (inl H H').adjoint = fst H H' := by
  rw [← adjoint_fst, ContinuousLinearMap.adjoint_adjoint]

/-- The adjoint of the second inclusion is the second projection. -/
theorem adjoint_inr : (inr H H').adjoint = snd H H' := by
  rw [← adjoint_snd, ContinuousLinearMap.adjoint_adjoint]

/-- The operator `a ⊕ b`. -/
def diag (a : H →L[ℂ] H) (b : H' →L[ℂ] H') : Column H H' →L[ℂ] Column H H' :=
  inl H H' ∘L a ∘L fst H H' + inr H H' ∘L b ∘L snd H H'

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The first coordinate of the image. -/
@[simp] theorem fst_diag (a : H →L[ℂ] H) (b : H' →L[ℂ] H') (v : Column H H') :
    fst H H' (diag a b v) = a (fst H H' v) := by simp [diag]

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The second coordinate of the image. -/
@[simp] theorem snd_diag (a : H →L[ℂ] H) (b : H' →L[ℂ] H') (v : Column H H') :
    snd H H' (diag a b v) = b (snd H H' v) := by simp [diag]

/-- The operator `a ⊕ b` as a homomorphism of the pair. -/
def diagHom : ((H →L[ℂ] H) × (H' →L[ℂ] H')) →⋆ₐ[ℂ] (Column H H' →L[ℂ] Column H H') where
  toFun p := diag p.1 p.2
  map_one' := ContinuousLinearMap.ext fun v => column_ext (by simp) (by simp)
  map_mul' p q := ContinuousLinearMap.ext fun v => column_ext (by simp) (by simp)
  map_zero' := ContinuousLinearMap.ext fun v => column_ext (by simp) (by simp)
  map_add' p q := ContinuousLinearMap.ext fun v => column_ext (by simp) (by simp)
  commutes' c := ContinuousLinearMap.ext fun v =>
    column_ext (by simp [Algebra.algebraMap_eq_smul_one]) (by simp [Algebra.algebraMap_eq_smul_one])
  map_star' p := by
    simp only [ContinuousLinearMap.star_eq_adjoint, diag, map_add,
      ContinuousLinearMap.adjoint_comp, adjoint_inl, adjoint_inr, adjoint_fst, adjoint_snd,
      Prod.fst_star, Prod.snd_star, ContinuousLinearMap.comp_assoc]

variable (π : M.toStarSubalgebra →⋆ₐ[ℂ] (H' →L[ℂ] H'))

/-- The representation `x ↦ x ⊕ π x`. -/
def sigma : M.toStarSubalgebra →⋆ₐ[ℂ] (Column H H' →L[ℂ] Column H H') :=
  diagHom.comp (M.toStarSubalgebra.subtype.prod π)

/-- The first coordinate of the image under `x ⊕ π x`. -/
@[simp] theorem fst_sigma (x : M.toStarSubalgebra) (v : Column H H') :
    fst H H' (sigma π x v) = (x : H →L[ℂ] H) (fst H H' v) := fst_diag _ _ v

/-- The second coordinate of the image under `x ⊕ π x`. -/
@[simp] theorem snd_sigma (x : M.toStarSubalgebra) (v : Column H H') :
    snd H H' (sigma π x v) = π x (snd H H' v) := snd_diag _ _ v

/-- The representation at the first inclusion. -/
theorem sigma_inl (x : M.toStarSubalgebra) (v : H) :
    sigma π x (inl H H' v) = inl H H' ((x : H →L[ℂ] H) v) := column_ext (by simp) (by simp)

/-- The representation at the second inclusion. -/
theorem sigma_inr (x : M.toStarSubalgebra) (v : H') :
    sigma π x (inr H H' v) = inr H H' (π x v) := column_ext (by simp) (by simp)

variable (hπ : IsNormalMap fun x => π x)
include hπ

/-- The representation `x ↦ x ⊕ π x` is normal. -/
theorem isNormalMap_sigma : IsNormalMap fun x => sigma π x := by
  refine ⟨fun x => norm_starAlgHom_le _ x, fun x hx => ?_⟩
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  intro v w
  have h₁ := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    ((isNormalMap_subtype M).2 x hx) (fst H H' v) (fst H H' w)
  have h₂ := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    (hπ.2 x hx) (snd H H' v) (snd H H' w)
  have e : ∀ y, ⟪w, sigma π y v⟫_ℂ = ⟪fst H H' w, (y : H →L[ℂ] H) (fst H H' v)⟫_ℂ +
      ⟪snd H H' w, π y (snd H H' v)⟫_ℂ := fun y => by
    rw [WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) (congrArg _ (fst_sigma π y v)) (congrArg _ (snd_sigma π y v))
  show Tendsto (fun y => ⟪w, sigma π y v⟫_ℂ) _ (𝓝 ⟪w, sigma π x v⟫_ℂ)
  simp only [e]
  exact h₁.add h₂

/-- The algebra of the operators `x ⊕ π x`. -/
def columnAlgebra : VonNeumannAlgebra (Column H H') :=
  IsNormalMap.range (sigma π) (isNormalMap_sigma π hπ)

/-- Values of the representation lie in the algebra. -/
theorem sigma_mem (x : M.toStarSubalgebra) : sigma π x ∈ columnAlgebra π hπ :=
  IsNormalMap.mem_range.2 ⟨x, rfl⟩

/-- An operator commuting with all `x ⊕ π x` lies in the commutant of their algebra. -/
theorem mem_commutant_columnAlgebra {T : Column H H' →L[ℂ] Column H H'}
    (h : ∀ x v, sigma π x (T v) = T (sigma π x v)) : T ∈ (columnAlgebra π hπ).commutant := by
  refine mem_commutant_iff.2 fun g hg => ?_
  obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
  exact ContinuousLinearMap.ext (h x)

/-- An element of the commutant commutes with all `x ⊕ π x`. -/
theorem sigma_comm {T : Column H H' →L[ℂ] Column H H'} (hT : T ∈ (columnAlgebra π hπ).commutant)
    (x : M.toStarSubalgebra) (v : Column H H') : sigma π x (T v) = T (sigma π x v) :=
  congrArg (fun A : Column H H' →L[ℂ] Column H H' => A v)
    (mem_commutant_iff.1 hT _ (sigma_mem π hπ x))

omit hπ

/-- Two copies of the sum. -/
abbrev Space (H H' : Type u) : Type u := PiLp 2 fun _ : Fin 2 => Column H H'

/-- The matrix unit. -/
def unit (i k : Fin 2) : Space H H' →L[ℂ] Space H H' :=
  Bicommutant.inj (Fin 2) i ∘L PiLp.proj 2 (fun _ : Fin 2 => Column H H') k

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The value of a matrix unit. -/
theorem unit_apply (i k : Fin 2) (w : Space H H') :
    unit i k w = Bicommutant.inj (Fin 2) i (w k) := rfl

omit [CompleteSpace H] [CompleteSpace H'] in
/-- Products of matrix units with the same middle index. -/
theorem unit_mul_unit (i k l : Fin 2) :
    (unit i k : Space H H' →L[ℂ] Space H H') * unit k l = unit i l :=
  ContinuousLinearMap.ext fun w => by
    rw [mul_apply_eq_comp, unit_apply, unit_apply, unit_apply, Bicommutant.inj_apply, if_pos rfl]

omit [CompleteSpace H] [CompleteSpace H'] in
/-- Inner products against a summand. -/
theorem inner_inj (w : Space H H') (i : Fin 2) (v : Column H H') :
    ⟪w, Bicommutant.inj (Fin 2) i v⟫_ℂ = ⟪w i, v⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i
    (fun b _ hb => by rw [Bicommutant.inj_apply, if_neg hb, inner_zero_right])
    (fun h => absurd (Finset.mem_univ i) h), Bicommutant.inj_apply, if_pos rfl]

/-- The adjoint of a matrix unit. -/
theorem star_unit (i k : Fin 2) :
    star (unit i k : Space H H' →L[ℂ] Space H H') = unit k i := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u w => ?_).symm
  rw [unit_apply, unit_apply, inner_inj, ← inner_conj_symm, inner_inj, inner_conj_symm]

include hπ

/-- The matrices over the algebra of the `x ⊕ π x`. -/
def matrixAlgebra : VonNeumannAlgebra (Space H H') :=
  ofCommutant (Bicommutant.amp (Fin 2) '' ((columnAlgebra π hπ).commutant : Set _))

/-- Membership in the algebra of matrices: commuting with the diagonal copies of the
commutant. -/
theorem mem_matrixAlgebra {X : Space H H' →L[ℂ] Space H H'} :
    X ∈ matrixAlgebra π hπ ↔ ∀ T ∈ (columnAlgebra π hπ).commutant, ∀ w,
      Bicommutant.amp (Fin 2) T (X w) = X (Bicommutant.amp (Fin 2) T w) := by
  rw [matrixAlgebra, mem_ofCommutant_of_star_mem]
  · refine ⟨fun h T hT w => ?_, ?_⟩
    · exact congrArg (fun A : Space H H' →L[ℂ] Space H H' => A w) (h _ ⟨T, hT, rfl⟩)
    · rintro h _ ⟨T, hT, rfl⟩
      exact ContinuousLinearMap.ext (h T hT)
  · rintro _ ⟨T, hT, rfl⟩
    exact ⟨star T, star_mem hT, map_star (Bicommutant.ampHom (H := Column H H') (Fin 2)) T⟩

/-- Matrix units are matrices over the algebra. -/
theorem unit_mem (i k : Fin 2) : unit i k ∈ matrixAlgebra π hπ :=
  (mem_matrixAlgebra π hπ).2 fun T _ w => by
    rw [unit_apply, unit_apply, Bicommutant.amp_inj, Bicommutant.amp_apply]

/-- Diagonal copies of the algebra are matrices over it. -/
theorem amp_sigma_mem (x : M.toStarSubalgebra) :
    Bicommutant.amp (Fin 2) (sigma π x) ∈ matrixAlgebra π hπ :=
  (mem_matrixAlgebra π hπ).2 fun T hT w => PiLp.ext fun i => by
    simp only [Bicommutant.amp_apply, sigma_comm π hπ hT x]

/-- Diagonal copies of the commutant commute with the matrices. -/
theorem amp_mem_commutant {T : Column H H' →L[ℂ] Column H H'}
    (hT : T ∈ (columnAlgebra π hπ).commutant) :
    Bicommutant.amp (Fin 2) T ∈ (matrixAlgebra π hπ).commutant :=
  mem_commutant_iff.2 fun _ hX =>
    ContinuousLinearMap.ext fun w => ((mem_matrixAlgebra π hπ).1 hX T hT w).symm

/-- The entries of a matrix are values of the representation. -/
theorem exists_entry_eq {X : Space H H' →L[ℂ] Space H H'} (hX : X ∈ matrixAlgebra π hπ)
    (i k : Fin 2) : ∃ x, sigma π x = Bicommutant.entry (Fin 2) X i k := by
  refine IsNormalMap.mem_range.1 (show Bicommutant.entry (Fin 2) X i k ∈ columnAlgebra π hπ from ?_)
  rw [← commutant_commutant (columnAlgebra π hπ), mem_commutant_iff]
  intro T hT
  refine ContinuousLinearMap.ext fun v => ?_
  have h := (mem_matrixAlgebra π hπ).1 hX T hT (Bicommutant.inj (Fin 2) k v)
  rw [Bicommutant.amp_inj] at h
  exact congrArg (fun w : Space H H' => w i) h

/-- The commutant of the matrices consists of the diagonal copies of the commutant. -/
theorem exists_amp_eq {Y : Space H H' →L[ℂ] Space H H'}
    (hY : Y ∈ (matrixAlgebra π hπ).commutant) :
    ∃ T ∈ (columnAlgebra π hπ).commutant, Bicommutant.amp (Fin 2) T = Y := by
  have hu : ∀ i k w, Y (unit i k w) = unit i k (Y w) := fun i k w =>
    (congrArg (fun A : Space H H' →L[ℂ] Space H H' => A w)
      (mem_commutant_iff.1 hY _ (unit_mem π hπ i k))).symm
  set T := Bicommutant.entry (Fin 2) Y 0 0
  have hval : ∀ v, T v = (Y (Bicommutant.inj (Fin 2) 0 v)) 0 := fun _ => rfl
  refine ⟨T, mem_commutant_columnAlgebra π hπ fun x v => ?_, ?_⟩
  · have h := congrArg (fun A : Space H H' →L[ℂ] Space H H' => A (Bicommutant.inj (Fin 2) 0 v) 0)
      (mem_commutant_iff.1 hY _ (amp_sigma_mem π hπ x))
    simp only [mul_apply_eq_comp, Bicommutant.amp_apply, Bicommutant.amp_inj] at h
    exact h
  · refine ContinuousLinearMap.ext fun w => ?_
    conv_rhs => rw [← Bicommutant.sum_inj (Fin 2) w]
    conv_lhs => rw [← Bicommutant.sum_inj (Fin 2) w]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hu i 0 (Bicommutant.inj (Fin 2) 0 (w i))
    rw [unit_apply, unit_apply, Bicommutant.inj_apply, if_pos rfl, ← hval] at h
    rw [Bicommutant.amp_inj, h]

omit hπ

/-- The diagonal vector. -/
def vec (Ω : H) (Ω' : H') : Space H H' :=
  Bicommutant.inj (Fin 2) 0 (inl H H' Ω) + Bicommutant.inj (Fin 2) 1 (inr H H' Ω')

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The first coordinate of the diagonal vector. -/
@[simp] theorem vec_zero (Ω : H) (Ω' : H') : vec Ω Ω' 0 = inl H H' Ω := by
  simp [vec, Bicommutant.inj_apply]

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The second coordinate of the diagonal vector. -/
@[simp] theorem vec_one (Ω : H) (Ω' : H') : vec Ω Ω' 1 = inr H H' Ω' := by
  simp [vec, Bicommutant.inj_apply]

include hπ

/-- **The diagonal vector is cyclic and separating for the matrices.** -/
theorem isCyclicSeparating (hinj : Function.Injective π) {Ω : H} {Ω' : H'}
    (hΩ : IsCyclicSeparating M Ω) (hΩ' : IsCyclicSeparating (IsNormalMap.range π hπ) Ω') :
    IsCyclicSeparating (matrixAlgebra π hπ) (vec Ω Ω') := by
  constructor
  · refine dense_apply_of_forall_inner _ fun w hw => PiLp.ext fun i => column_ext ?_ ?_
    · rw [PiLp.zero_apply, map_zero]
      refine hΩ.dense.eq_zero_of_inner_left (𝕜 := ℂ) ?_
      rintro _ ⟨a, ha, rfl⟩
      have h := hw _ (mul_mem (unit_mem π hπ i 0) (amp_sigma_mem π hπ ⟨a, ha⟩))
      rw [mul_apply_eq_comp, unit_apply, inner_inj, Bicommutant.amp_apply, vec_zero, sigma_inl,
        inner_inl] at h
      exact h
    · rw [PiLp.zero_apply, map_zero]
      refine hΩ'.dense.eq_zero_of_inner_left (𝕜 := ℂ) ?_
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hb
      have h := hw _ (mul_mem (unit_mem π hπ i 1) (amp_sigma_mem π hπ x))
      rw [mul_apply_eq_comp, unit_apply, inner_inj, Bicommutant.amp_apply, vec_one, sigma_inr,
        inner_inr] at h
      exact h
  obtain ⟨ρ, hρ₁, -⟩ := (IsNormalMap.toRange π hπ).exists_inverse
    ⟨fun x y h => hinj (congrArg Subtype.val h), IsNormalMap.toRange_surjective π hπ⟩
  have hρ : ∀ x, (ρ.rep (IsNormalMap.toRange π hπ x) : H →L[ℂ] H) = x := fun x =>
    congrArg (fun σ : NormalStarAlgHom M M => ((σ x : M.toStarSubalgebra) : H →L[ℂ] H)) hρ₁
  refine dense_apply_of_forall_inner _ fun w hw => ?_
  have key : ∀ T : Column H H' →L[ℂ] Column H H', (∀ x v, sigma π x (T v) = T (sigma π x v)) →
      ⟪w 0, T (inl H H' Ω)⟫_ℂ + ⟪w 1, T (inr H H' Ω')⟫_ℂ = 0 := fun T hT => by
    have h := hw _ (amp_mem_commutant π hπ (mem_commutant_columnAlgebra π hπ hT))
    rwa [PiLp.inner_apply, Fin.sum_univ_two, Bicommutant.amp_apply, Bicommutant.amp_apply,
      vec_zero, vec_one] at h
  have h00 : fst H H' (w 0) = 0 := by
    refine hΩ.dense_commutant.eq_zero_of_inner_left (𝕜 := ℂ) ?_
    rintro _ ⟨b, hb, rfl⟩
    have h := key (inl H H' ∘L b ∘L fst H H') fun x v => column_ext
      (by
        simpa using congrArg (fun A : H →L[ℂ] H => A (fst H H' v))
          (mem_commutant_iff.1 hb _ x.2)) (by simp)
    simpa [inner_inl, -WithLp.prod_inner_apply] using h
  have h11 : snd H H' (w 1) = 0 := by
    refine hΩ'.dense_commutant.eq_zero_of_inner_left (𝕜 := ℂ) ?_
    rintro _ ⟨b, hb, rfl⟩
    have h := key (inr H H' ∘L b ∘L snd H H') fun x v => column_ext (by simp)
      (by
        simpa using congrArg (fun A : H' →L[ℂ] H' => A (snd H H' v))
          (mem_commutant_iff.1 hb (π x) (IsNormalMap.mem_range.2 ⟨x, rfl⟩)))
    simpa [inner_inr, -WithLp.prod_inner_apply] using h
  have h01 : snd H H' (w 0) = 0 := dense_intertwiner_apply hΩ π hπ fun S hS => by
    have h := key (inr H H' ∘L S ∘L fst H H') fun x v => column_ext (by simp)
      (by simpa using congrArg (fun A : H →L[ℂ] H' => A (fst H H' v)) (hS x).symm)
    simpa [inner_inr, -WithLp.prod_inner_apply] using h
  have h10 : fst H H' (w 1) = 0 := dense_intertwiner_apply hΩ' ρ.rep ρ.isNormalMap_rep
    fun S hS => by
    have hS' : ∀ x : M.toStarSubalgebra, S ∘L π x = (x : H →L[ℂ] H) ∘L S := fun x => by
      have h := hS (IsNormalMap.toRange π hπ x)
      rw [hρ] at h
      exact h
    have h := key (inl H H' ∘L S ∘L snd H H') fun x v => column_ext
      (by simpa using congrArg (fun A : H' →L[ℂ] H => A (snd H H' v)) (hS' x).symm) (by simp)
    simpa [inner_inl, -WithLp.prod_inner_apply] using h
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact column_ext (by simpa using h00) (by simpa using h01)
  · exact column_ext (by simpa using h10) (by simpa using h11)

end BlockSum

end TomitaTakesaki
