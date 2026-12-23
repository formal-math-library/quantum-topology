/-
A module presented by a linear pencil of integer matrices whose order is monic of full breadth.
-/
import Canon.Lemmas.LaurentPolynomial.SummandBreadth
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.RingTheory.ModuleOrder
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Pencils with monic determinant

Let a module over `ℤ[t^{±1}]` be presented by the block matrix `(t X + Y | W)`, where `X`, `Y`,
`W` are integer matrices, `X` and `Y` have `b` columns and the columns of `W` are independent.  If
an order of the module is non-zero there are at most as many rows as columns, and a maximal minor
that uses all columns of `W` has breadth at most the number of the other columns that it uses.  So
breadth `b` forces a square matrix.  A unit top coefficient then says that `(X | W)` is invertible
over the integers, and a unit bottom coefficient says it of `(Y | W)`.

No bound on the rank of the cokernel of `W` is assumed: it is a consequence.

* `TwistedAlexanderB.Detection.exists_equiv_of_breadth_pencil`: the matrix is square.
* `TwistedAlexanderB.Detection.bijective_mulVec_of_isMonic_pencil`: the two conclusions.
-/

open scoped Polynomial LaurentPolynomial
open Matrix

namespace TwistedAlexanderB.Detection

variable {S B W' : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype W']
  [DecidableEq W']

/-- The pencil `(t X + Y | W)` with polynomial entries. -/
noncomputable def pencil (X Y : Matrix S B ℤ) (W : Matrix S W' ℤ) : Matrix S (B ⊕ W') ℤ[X] :=
  fromCols ((Polynomial.X : ℤ[X]) • X.map Polynomial.C + Y.map Polynomial.C)
    (W.map Polynomial.C)

variable (X Y : Matrix S B ℤ) (W : Matrix S W' ℤ)

omit [DecidableEq S] [DecidableEq B] [DecidableEq W'] [Fintype S] [Fintype B] [Fintype W'] in
private theorem pencil_inl (i : S) (j : B) :
    pencil X Y W i (Sum.inl j) = Polynomial.X * Polynomial.C (X i j) + Polynomial.C (Y i j) :=
  rfl

omit [DecidableEq S] [DecidableEq B] [DecidableEq W'] [Fintype S] [Fintype B] [Fintype W'] in
private theorem pencil_inr (i : S) (j : W') :
    pencil X Y W i (Sum.inr j) = Polynomial.C (W i j) :=
  rfl

omit [Fintype B] [DecidableEq B] [DecidableEq W'] in
/-- The determinant of a square pencil: degree, top coefficient and constant coefficient. -/
theorem det_pencil_submatrix {k : Type*} [Fintype k] [DecidableEq k] (c : k → B)
    (e : S ≃ k ⊕ W') :
    let q := ((pencil X Y W).submatrix id (Sum.map c id ∘ e)).det
    q.natDegree ≤ Fintype.card k ∧
      q.coeff (Fintype.card k) = ((fromCols X W).submatrix id (Sum.map c id ∘ e)).det ∧
      q.coeff 0 = ((fromCols Y W).submatrix id (Sum.map c id ∘ e)).det := by
  intro q
  let A : Matrix S S ℤ := (fromCols X W).submatrix id (Sum.map c id ∘ e)
  let A₀ : Matrix S S ℤ := (fromCols Y (0 : Matrix S W' ℤ)).submatrix id (Sum.map c id ∘ e)
  let D : Matrix S S ℤ[X] :=
    Matrix.diagonal fun i => Sum.elim (fun _ => (1 : ℤ[X])) (fun _ => Polynomial.X) (e i)
  have hmul : (pencil X Y W).submatrix id (Sum.map c id ∘ e) * D =
      (Polynomial.X : ℤ[X]) • A.map Polynomial.C + A₀.map Polynomial.C := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_diagonal]
    rcases h : e j with a | w <;>
      simp [A, A₀, h, pencil_inl, pencil_inr, mul_comm]
  have hD : D.det = Polynomial.X ^ Fintype.card W' := by
    rw [Matrix.det_diagonal, Equiv.prod_comp e fun x =>
      Sum.elim (fun _ => (1 : ℤ[X])) (fun _ => Polynomial.X) x, Fintype.prod_sum_type]
    simp
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hD] at hdet
  change q * Polynomial.X ^ Fintype.card W' = _ at hdet
  have hcard : Fintype.card S = Fintype.card k + Fintype.card W' := by
    rw [Fintype.card_congr e, Fintype.card_sum]
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_ne q 0 with h | h
    · simp [h]
    have h1 := Polynomial.natDegree_det_X_add_C_le A A₀
    rw [← hdet, Polynomial.natDegree_mul_X_pow _ h, hcard] at h1
    omega
  · rw [← Polynomial.coeff_mul_X_pow q (Fintype.card W'), hdet, ← hcard]
    exact Polynomial.coeff_det_X_add_C_card A A₀
  · rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    rcases h : e j with a | w <;> simp [h, pencil_inl, pencil_inr]

omit [DecidableEq S] in
/-- Integer columns that are independent stay so over every field of characteristic zero. -/
private theorem linearIndependent_map_col {K : Type*} [Field K] [CharZero K]
    (hW : Function.Injective W.mulVec) :
    LinearIndependent K (W.map (Int.castRingHom K)).col := by
  have hdet : (Wᵀ * W).det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [← Matrix.mulVec_mulVec] at hv0
    have h1 : W *ᵥ v ⬝ᵥ W *ᵥ v = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hv0, zero_dotProduct]
    rw [dotProduct_self_eq_zero] at h1
    exact hv (hW (by rw [h1, Matrix.mulVec_zero]))
  rw [← Matrix.mulVec_injective_iff]
  refine Function.Injective.of_comp (f := (Wᵀ.map (Int.castRingHom K)).mulVec) ?_
  have h : IsUnit (Wᵀ.map (Int.castRingHom K) * W.map (Int.castRingHom K)) := by
    rw [← Matrix.map_mul, Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, isUnit_iff_ne_zero]
    simpa using hdet
  exact fun v w hvw => (Matrix.mulVec_injective_iff_isUnit.2 h) (by
    simpa [Matrix.mulVec_mulVec] using hvw)

variable {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]

/-- **Breadth `b` forces a square pencil.**  With an order of breadth the number of columns of `X`,
the rows are in bijection with all columns, and the order is the determinant up to a unit. -/
theorem exists_equiv_of_breadth_pencil (hW : Function.Injective W.mulVec)
    (p : (S → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] M) (hp : Function.Surjective p)
    (hker : LinearMap.ker p =
      LinearMap.range ((pencil X Y W).map Polynomial.toLaurent).mulVecLin)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Module.IsOrderB ℤ[T;T⁻¹] M Δ)
    (hb : Δ.breadth = (Fintype.card B : WithBot ℕ)) :
    ∃ e : S ≃ B ⊕ W',
      Associated (Polynomial.toLaurent ((pencil X Y W).submatrix id e).det) Δ := by
  classical
  have hΔ0 : Δ ≠ 0 := by
    rintro rfl
    simp [LaurentPolynomial.breadth] at hb
  -- a presentation matrix with finite ordinals as indices
  let eS := Fintype.equivFin S
  let eC := Fintype.equivFin (B ⊕ W')
  let P : Matrix (Fin (Fintype.card S)) (Fin (Fintype.card (B ⊕ W'))) ℤ[T;T⁻¹] :=
    ((pencil X Y W).map Polynomial.toLaurent).submatrix eS.symm eC.symm
  have hP : Module.IsPresentationMatrix ℤ[T;T⁻¹] M P := by
    refine ⟨p.comp (LinearMap.funLeft ℤ[T;T⁻¹] ℤ[T;T⁻¹] eS), hp.comp
      (LinearMap.funLeft_surjective_of_injective _ _ _ eS.injective), ?_⟩
    ext v
    rw [LinearMap.ker_comp, hker, Submodule.mem_comap, LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w ∘ eC.symm, funext fun i => ?_⟩
      have h := congrFun hw (eS.symm i)
      rw [LinearMap.funLeft_apply, Equiv.apply_symm_apply] at h
      rw [← h, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.submatrix_mulVec_equiv]
      simp [Function.comp_assoc]
    · rintro ⟨w, rfl⟩
      refine ⟨w ∘ eC, funext fun i => ?_⟩
      rw [LinearMap.funLeft_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.submatrix_mulVec_equiv]
      simp
  have hminor : ∀ c : Fin (Fintype.card S) ↪ Fin (Fintype.card (B ⊕ W')),
      (P.submatrix id c).det =
        Polynomial.toLaurent ((pencil X Y W).submatrix id (eC.symm ∘ c ∘ eS)).det := by
    intro c
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.det_submatrix_equiv_self eS]
    exact congrArg Matrix.det (Matrix.ext fun i j => by simp [P])
  -- the columns over the fraction field
  let K := FractionRing ℤ[X]
  let col : B ⊕ W' → S → K := fun j i => algebraMap ℤ[X] K (pencil X Y W i j)
  have hcol : ∀ f : S → B ⊕ W', ((pencil X Y W).submatrix id f).det ≠ 0 →
      LinearIndependent K (col ∘ f) := fun f hf => by
    have h := Matrix.linearIndependent_cols_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 fun h0 => hf (IsFractionRing.injective ℤ[X] K
        (by rw [RingHom.map_det, map_zero]; exact h0))))
    exact h
  -- some minor is not zero
  obtain ⟨c, hc⟩ : ∃ c : Fin (Fintype.card S) ↪ Fin (Fintype.card (B ⊕ W')),
      (P.submatrix id c).det ≠ 0 := by
    by_contra! h
    refine hΔ0 (zero_dvd_iff.1 (hΔ.2 0 ?_))
    exact (Module.dvdMinors_iff_of_isPresentationMatrix P hP 0).2 fun c => by rw [h c]
  have hfull : Submodule.span K (col '' Set.univ) = ⊤ := by
    have hli := hcol _ (fun h0 => hc (by rw [hminor, h0, map_zero]))
    refine top_le_iff.1 ((hli.span_eq_top_of_card_eq_finrank' (by simp)).ge.trans ?_)
    exact Submodule.span_mono fun v ⟨i, hi⟩ => ⟨_, trivial, hi⟩
  -- a minor through all columns of `W`
  have hindep : LinearIndepOn K col (Set.range Sum.inr) := by
    rw [linearIndepOn_range_iff Sum.inr_injective]
    have h := linearIndependent_map_col W hW (K := K)
    have heq : (W.map (Int.castRingHom K)).col = col ∘ Sum.inr :=
      funext fun j => funext fun i => by simp [col, pencil_inr]
    exact heq ▸ h
  let T' : Set (B ⊕ W') := hindep.extend (Set.subset_univ _)
  have hTli : LinearIndepOn K col T' := hindep.linearIndepOn_extend _
  have hTspan : Submodule.span K (col '' T') = ⊤ :=
    (hindep.span_image_extend_eq_span_image _).trans hfull
  have hTcard : Fintype.card S = Fintype.card T' := by
    let bT := Module.Basis.mk hTli (by rw [← Set.image_eq_range]; exact hTspan.ge)
    rw [← Module.finrank_eq_card_basis bT, Module.finrank_fintype_fun_eq_card]
  let k : Set B := Sum.inl ⁻¹' T'
  let ι : k ⊕ W' → T' := Sum.elim (fun b => ⟨Sum.inl b.1, b.2⟩)
    fun w => ⟨Sum.inr w, hindep.subset_extend _ ⟨w, rfl⟩⟩
  have hι : Function.Bijective ι := by
    refine ⟨?_, fun ⟨x, hx⟩ => ?_⟩
    · rintro (⟨a, ha⟩ | w) (⟨a', ha'⟩ | w') h <;> simp [ι] at h <;> simp [h]
    · rcases x with b | w
      exacts [⟨Sum.inl ⟨b, hx⟩, rfl⟩, ⟨Sum.inr w, rfl⟩]
  let e : S ≃ k ⊕ W' := (Fintype.equivOfCardEq hTcard).trans (Equiv.ofBijective ι hι).symm
  let f : S → B ⊕ W' := Sum.map Subtype.val id ∘ e
  have hf : Function.Injective f :=
    (Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩).comp e.injective
  have hne : ((pencil X Y W).submatrix id f).det ≠ 0 := by
    intro h0
    have hli : LinearIndependent K (col ∘ f) := by
      have h1 := hTli.comp (fun i => ι (e i)) (hι.1.comp e.injective)
      have heq : ((fun x : T' => col x) ∘ fun i => ι (e i)) = col ∘ f := funext fun i => by
        rcases h : e i with b | w <;> simp [f, ι, h]
      exact heq ▸ h1
    have h2 : IsUnit (((pencil X Y W).submatrix id f).map (algebraMap ℤ[X] K)) :=
      Matrix.linearIndependent_cols_iff_isUnit.1 hli
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0,
      map_zero] at h2
    exact not_isUnit_zero h2
  -- it bounds the breadth, so it uses all columns
  let c₀ : Fin (Fintype.card S) ↪ Fin (Fintype.card (B ⊕ W')) :=
    ⟨fun i => eC (f (eS.symm i)), eC.injective.comp (hf.comp eS.symm.injective)⟩
  have hc₀ : eC.symm ∘ c₀ ∘ eS = f := funext fun i => by simp [c₀]
  have hdvd : Δ ∣ Polynomial.toLaurent ((pencil X Y W).submatrix id f).det := by
    rw [← hc₀, ← hminor]
    exact (Module.dvdMinors_iff_of_isPresentationMatrix P hP Δ).1 hΔ.1 c₀
  have hle : Fintype.card B ≤ Fintype.card k := by
    have h1 := (LaurentPolynomial.breadth_le_of_dvd (fun h0 => hne
      (Polynomial.toLaurent_injective (h0.trans (map_zero _).symm))) hdvd).trans
        (LaurentPolynomial.breadth_toLaurent_le_natDegree hne)
    rw [hb] at h1
    exact (WithBot.coe_le_coe.1 h1).trans (det_pencil_submatrix X Y W Subtype.val e).1
  have hbij : Function.Bijective (Subtype.val : k → B) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨Subtype.val_injective,
      le_antisymm (Fintype.card_le_of_injective _ Subtype.val_injective) hle⟩
  let e' : S ≃ B ⊕ W' := e.trans ((Equiv.ofBijective _ hbij).sumCongr (Equiv.refl W'))
  refine ⟨e', ?_⟩
  -- a square presentation
  have hcols : Fintype.card (B ⊕ W') = Fintype.card S := (Fintype.card_congr e').symm
  have hsq : Module.IsPresentationMatrix ℤ[T;T⁻¹] M (P.submatrix id (finCongr hcols).symm) := by
    refine hP.of_range_eq (le_antisymm ?_ ?_) <;> rintro _ ⟨w, rfl⟩
    · exact ⟨w ∘ (finCongr hcols), by simp [Matrix.submatrix_mulVec_equiv]⟩
    · refine ⟨w ∘ (finCongr hcols).symm, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.submatrix_mulVec_equiv]
      exact congrArg (P *ᵥ ·) (funext fun j => congrArg w (Fin.ext rfl))
  have h := (Module.isOrder_det_of_isPresentationMatrix _ hsq).associated hΔ
  refine Associated.trans ?_ h
  have hperm : ∀ c₁ c₂ : Fin (Fintype.card S) ↪ Fin (Fintype.card (B ⊕ W')),
      Associated (P.submatrix id c₁).det (P.submatrix id c₂).det := by
    intro c₁ c₂
    have hb₁ : Function.Bijective c₁ :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨c₁.injective, by simpa using hcols.symm⟩
    let π : Equiv.Perm (Fin (Fintype.card S)) :=
      Equiv.ofBijective (fun i => (Equiv.ofBijective c₁ hb₁).symm (c₂ i))
        (Finite.injective_iff_bijective.1 ((Equiv.symm _).injective.comp c₂.injective))
    have h1 : P.submatrix id c₂ = (P.submatrix id c₁).submatrix id π :=
      Matrix.ext fun i j => congrArg (P i) ((Equiv.ofBijective c₁ hb₁).apply_symm_apply _).symm
    rw [h1, Matrix.det_permute']
    exact associated_unit_mul_right _ _ ((Units.isUnit _).map (Int.castRingHom _))
  refine (Associated.of_eq ?_).trans (hperm c₀ (finCongr hcols).symm.toEmbedding)
  rw [hminor, hc₀]
  exact congrArg _ (congrArg Matrix.det (congrArg _ (funext fun i => by
    rcases h : e i with b | w <;> simp [f, e', h])))

/-- **Monic pencils.**  In a pencil with an order of full breadth, a unit top coefficient makes
`(X | W)` invertible over the integers and a unit bottom coefficient makes `(Y | W)` so. -/
theorem bijective_mulVec_of_isMonic_pencil (hW : Function.Injective W.mulVec)
    (p : (S → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] M) (hp : Function.Surjective p)
    (hker : LinearMap.ker p =
      LinearMap.range ((pencil X Y W).map Polynomial.toLaurent).mulVecLin)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Module.IsOrderB ℤ[T;T⁻¹] M Δ)
    (hb : Δ.breadth = (Fintype.card B : WithBot ℕ)) :
    (Δ.IsMonic → Function.Bijective (fromCols X W).mulVec) ∧
      ((LaurentPolynomial.invert Δ).IsMonic → Function.Bijective (fromCols Y W).mulVec) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_of_breadth_pencil X Y W hW p hp hker hΔ hb
  set q := ((pencil X Y W).submatrix id e).det with hqdef
  have hq : q.natDegree ≤ Fintype.card B ∧
      q.coeff (Fintype.card B) = ((fromCols X W).submatrix id e).det ∧
      q.coeff 0 = ((fromCols Y W).submatrix id e).det := by
    have h := det_pencil_submatrix X Y W id e
    simpa using h
  obtain ⟨u, hu⟩ := he
  obtain ⟨n, a, ha, hua⟩ := LaurentPolynomial.isUnit_iff_exists_C_mul_T.1 u.isUnit
  rw [hua] at hu
  have hcoeff : ∀ m : ℕ, Δ.coeff ((m : ℤ) + n) = q.coeff m * a := fun m => by
    rw [← hu, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (m : ℤ) fun z _ => add_left_inj n]
    rw [LaurentPolynomial.coeff_toLaurent,
      show ((m : ℕ) : ℤ) = Nat.castEmbedding m from rfl,
      Finsupp.mapDomain_apply Nat.castEmbedding.injective]
    rfl
  have hsupp : ∀ z, Δ.coeff z ≠ 0 → ∃ m : ℕ, z = (m : ℤ) + n ∧ m ≤ Fintype.card B := by
    intro z hz
    rw [← hu, ← LaurentPolynomial.single_eq_C_mul_T, show z = (z - n) + n by ring,
      AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (z - n) fun w _ => add_left_inj n] at hz
    have hz' := left_ne_zero_of_mul hz
    rw [LaurentPolynomial.coeff_toLaurent] at hz'
    obtain ⟨m, hm⟩ : z - n ∈ Set.range (Nat.cast : ℕ → ℤ) := by
      by_contra h
      exact hz' (Finsupp.mapDomain_of_notMem_range _ _ (by simpa using h))
    refine ⟨m, by omega, le_trans (Polynomial.le_natDegree_of_ne_zero ?_) hq.1⟩
    rwa [← hm, show ((m : ℕ) : ℤ) = Nat.castEmbedding m from rfl,
      Finsupp.mapDomain_apply Nat.castEmbedding.injective] at hz'
  have hΔ0 : Δ ≠ 0 := by
    rintro rfl
    simp [LaurentPolynomial.breadth] at hb
  obtain ⟨r, s, hrs, hr, hs, hrange, hbs⟩ := LaurentPolynomial.exists_extremes_breadth hΔ0
  obtain ⟨mr, hmr, hmr'⟩ := hsupp r hr
  obtain ⟨ms, hms, hms'⟩ := hsupp s hs
  have hgap : (s - r).toNat = Fintype.card B := WithBot.coe_injective (hbs.symm.trans hb)
  have hs' : s = (Fintype.card B : ℤ) + n := by omega
  have hr' : r = ((0 : ℕ) : ℤ) + n := by omega
  have conclude : ∀ Z : Matrix S B ℤ, IsUnit ((fromCols Z W).submatrix id e).det →
      Function.Bijective (fromCols Z W).mulVec := by
    intro Z hZ
    have hu' := (Matrix.isUnit_iff_isUnit_det _).2 hZ
    have h : Function.Bijective ((fromCols Z W).submatrix id e).mulVec :=
      ⟨Matrix.mulVec_injective_of_isUnit hu', Matrix.mulVec_surjective_iff_isUnit.2 hu'⟩
    have hfun : (fromCols Z W).mulVec =
        ((fromCols Z W).submatrix id e).mulVec ∘ fun w => w ∘ e := funext fun w => by
      rw [Function.comp_apply, Matrix.submatrix_mulVec_equiv]
      simp [Function.comp_assoc]
    rw [hfun]
    refine h.comp ⟨e.surjective.injective_comp_right, fun w => ⟨w ∘ e.symm, ?_⟩⟩
    simp [Function.comp_assoc]
  refine ⟨fun hm => conclude X ?_, fun hm => conclude Y ?_⟩
  · obtain ⟨N, hN, hunit⟩ := hm
    have hNs : N = s := by
      have h1 : Δ.coeff N ≠ 0 := hunit.ne_zero
      have h2 := Finset.le_max (Finsupp.mem_support_iff.2 hs)
      rw [show Δ.coeff.support.max = (N : WithBot ℤ) from hN] at h2
      exact le_antisymm (hrange N h1).2 (WithBot.coe_le_coe.1 h2)
    rw [hNs, hs', hcoeff, hq.2.1] at hunit
    exact isUnit_of_mul_isUnit_left hunit
  · obtain ⟨N, hN, hunit⟩ := hm
    have hNr : N = -r := by
      have h1 : (LaurentPolynomial.invert Δ).coeff N ≠ 0 := hunit.ne_zero
      rw [LaurentPolynomial.invert_apply] at h1
      have h2 := Finset.le_max (Finsupp.mem_support_iff.2
        (show (LaurentPolynomial.invert Δ).coeff (-r) ≠ 0 by
          rw [LaurentPolynomial.invert_apply, neg_neg]; exact hr))
      rw [show (LaurentPolynomial.invert Δ).coeff.support.max = (N : WithBot ℤ) from hN] at h2
      have := (hrange _ h1).1
      have := WithBot.coe_le_coe.1 h2
      omega
    rw [hNr, LaurentPolynomial.invert_apply, neg_neg, hr', hcoeff, hq.2.2] at hunit
    exact isUnit_of_mul_isUnit_left hunit

end TwistedAlexanderB.Detection
