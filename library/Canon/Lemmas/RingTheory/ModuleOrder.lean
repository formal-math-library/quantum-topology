import Canon.RingTheory.ModuleOrder
import Canon.Lemmas.RingTheory.FittingLemma
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.GroupWithZero.Associated

/-!
# First properties of the order of a module

Maximal minors of a presentation matrix annihilate the module; orders are unique up to
associates; the order of a cyclic module `R ⧸ (a)` is `a`; a faithful module has order `0`.

By Fitting's lemma two presentation matrices of a module have the same ideal of maximal minors,
so an order is a greatest common divisor of the maximal minors of any one presentation matrix
(`Module.dvdMinors_iff_of_isPresentationMatrix`, `Module.isOrder_iff_of_isPresentationMatrix`).
Over a ring with greatest common divisors every module has an order (`Module.exists_isOrder`).

Computations: a square presentation matrix has its determinant as an order; the product of the
cyclic modules `R ⧸ (a i)` has order `∏ i, a i`; the orders of `R ⧸ (a 0, …, a (r-1))` are the
greatest common divisors of the `a j`; fewer relations than generators give order `0`. Over a
domain a finitely presented module is torsion exactly when its orders are nonzero
(`Module.IsOrderB.ne_zero_iff_isTorsion`). A module has a presentation matrix exactly when it is
finitely presented in the sense of Mathlib (`Module.exists_isPresentationMatrix_iff`).
-/

namespace Module

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Every maximal minor of a presentation matrix of `M` annihilates `M`. -/
theorem IsPresentationMatrix.det_smul_eq_zero {s r : ℕ} {P : Matrix (Fin s) (Fin r) R}
    (hP : IsPresentationMatrix R M P) (c : Fin s ↪ Fin r) (m : M) :
    (P.submatrix id c).det • m = 0 := by
  obtain ⟨p, hp, hker⟩ := hP
  have hVker : ∀ w : Fin s → R, p ((P.submatrix id c).mulVec w) = 0 := by
    intro w
    have hmem : (P.submatrix id c).mulVec w ∈ LinearMap.ker p := by
      rw [hker]
      refine ⟨Function.extend c w 0, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      refine (Fintype.sum_of_injective c c.injective _ _ ?_ ?_).symm
      · intro j hj
        rw [Function.extend_apply' _ _ _ (by simpa using hj)]
        simp
      · intro k
        rw [c.injective.extend_apply]
    exact hmem
  obtain ⟨v, rfl⟩ := hp m
  rw [← map_smul]
  have hv : (P.submatrix id c).det • v =
      (P.submatrix id c).mulVec ((P.submatrix id c).adjugate.mulVec v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hv]
  exact hVker _

/-- A divisor of a common divisor of the maximal minors is one as well. -/
theorem DvdMinors.of_dvd {d e : R} (h : DvdMinors R M d) (hed : e ∣ d) : DvdMinors R M e :=
  fun s r P hP c => hed.trans (h s r P hP c)

/-- Two orders of a module divide each other. -/
theorem IsOrderB.dvd_dvd {d e : R} (hd : IsOrderB R M d) (he : IsOrderB R M e) : d ∣ e ∧ e ∣ d :=
  ⟨he.2 d hd.1, hd.2 e he.1⟩

/-- Over a domain, two orders of a module differ by a unit. -/
theorem IsOrderB.associated [IsDomain R] {d e : R} (hd : IsOrderB R M d) (he : IsOrderB R M e) :
    Associated d e :=
  associated_of_dvd_dvd (hd.dvd_dvd he).1 (hd.dvd_dvd he).2

/-- An associate of an order is an order. -/
theorem IsOrderB.of_associated {d e : R} (hd : IsOrderB R M d) (h : Associated d e) :
    IsOrderB R M e :=
  ⟨hd.1.of_dvd h.symm.dvd, fun x hx => (hd.2 x hx).trans h.dvd⟩

/-- A unit multiple of an order is an order. -/
theorem IsOrderB.unit_mul {d u : R} (hd : IsOrderB R M d) (hu : IsUnit u) : IsOrderB R M (u * d) :=
  hd.of_associated (associated_unit_mul_right d u hu)

/-- Over a domain, the orders of a module are exactly the associates of any one of them. -/
theorem IsOrderB.iff_associated [IsDomain R] {d e : R} (hd : IsOrderB R M d) :
    IsOrderB R M e ↔ Associated d e :=
  ⟨fun he => hd.associated he, fun h => hd.of_associated h⟩

/-- A faithful module has order `0`: all maximal minors annihilate the module, so they vanish. -/
theorem isOrder_zero_of_faithfulSMul [FaithfulSMul R M] : IsOrderB R M 0 := by
  refine ⟨fun s r P hP c => ?_, fun e _ => dvd_zero e⟩
  have h0 : (P.submatrix id c).det = 0 :=
    FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m => by
      rw [hP.det_smul_eq_zero c m, zero_smul]
  rw [h0]

/-- The `1 × 1` matrix `(a)` is a presentation matrix of `R ⧸ (a)`. -/
theorem isPresentationMatrix_quotient_span_singleton (a : R) :
    IsPresentationMatrix R (R ⧸ Ideal.span {a}) (Matrix.of fun _ _ : Fin 1 => a) := by
  refine ⟨(Submodule.mkQ (Ideal.span {a})).comp (LinearMap.proj 0), ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    exact ⟨fun _ => y, rfl⟩
  · ext v
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton', LinearMap.mem_range,
      Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨fun _ => b, ?_⟩
      ext i
      rw [Subsingleton.elim i 0, ← hb]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    · rintro ⟨w, rfl⟩
      exact ⟨w 0, by simp [Matrix.mulVec, dotProduct, mul_comm]⟩

/-- The cyclic module `R ⧸ (a)` has order `a`. -/
theorem isOrder_quotient_span_singleton (a : R) : IsOrderB R (R ⧸ Ideal.span {a}) a := by
  constructor
  · intro s r P hP c
    have h := hP.det_smul_eq_zero c (Ideal.Quotient.mk (Ideal.span {a}) 1)
    rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.mk_eq_zero] at h
    exact Ideal.mem_span_singleton.1 h
  · intro e he
    have h := he 1 1 _ (isPresentationMatrix_quotient_span_singleton a) (Function.Embedding.refl _)
    simpa [Matrix.det_unique] using h

/-- The ideal of maximal minors of a presentation matrix of `M` with generators `p` is the ideal
generated by the determinants of all square matrices whose rows are relations for `p`. -/
theorem span_minors_eq_of_ker_eq_range {s r : ℕ} (P : Matrix (Fin s) (Fin r) R)
    (p : (Fin s → R) →ₗ[R] M) (hker : LinearMap.ker p = LinearMap.range P.mulVecLin) :
    Ideal.span {d | ∃ c : Fin s ↪ Fin r, d = (P.submatrix id c).det} =
      Ideal.span {d | ∃ (B : Matrix (Fin s) (Fin s) R) (h : Fin s → Fin s),
        (∀ k, B k ∈ LinearMap.ker p) ∧ d = (B.submatrix id h).det} := by
  rw [← Matrix.span_det_transpose_submatrix_eq,
    Matrix.span_minors_eq_of_span_range_eq P.transpose (LinearMap.ker p)
      (by rw [hker, Matrix.range_mulVecLin]; rfl)]

/-- **Fitting's lemma for presentation matrices.** Two presentation matrices of the same module
have the same ideal of maximal minors. -/
theorem IsPresentationMatrix.span_minors_eq {s r s' r' : ℕ} {P : Matrix (Fin s) (Fin r) R}
    {P' : Matrix (Fin s') (Fin r') R} (hP : IsPresentationMatrix R M P)
    (hP' : IsPresentationMatrix R M P') :
    Ideal.span {d | ∃ c : Fin s ↪ Fin r, d = (P.submatrix id c).det} =
      Ideal.span {d | ∃ c : Fin s' ↪ Fin r', d = (P'.submatrix id c).det} := by
  obtain ⟨p, hp, hker⟩ := hP
  obtain ⟨p', hp', hker'⟩ := hP'
  rw [span_minors_eq_of_ker_eq_range P p hker, span_minors_eq_of_ker_eq_range P' p' hker']
  exact Matrix.span_minors_ker_eq_of_surjective p p' hp hp' 0 (by simp) (by simp)

/-- **One presentation suffices.** An element divides all maximal minors of all presentation
matrices of `M` as soon as it divides the maximal minors of one presentation matrix. -/
theorem dvdMinors_iff_of_isPresentationMatrix {s r : ℕ} (P : Matrix (Fin s) (Fin r) R)
    (hP : IsPresentationMatrix R M P) (d : R) :
    DvdMinors R M d ↔ ∀ c : Fin s ↪ Fin r, d ∣ (P.submatrix id c).det := by
  refine ⟨fun h c => h s r P hP c, fun h s' r' P' hP' c' => ?_⟩
  have hmem : (P'.submatrix id c').det ∈
      Ideal.span {d | ∃ c : Fin s ↪ Fin r, d = (P.submatrix id c).det} := by
    rw [hP.span_minors_eq hP']
    exact Ideal.subset_span ⟨c', rfl⟩
  have hle : Ideal.span {d | ∃ c : Fin s ↪ Fin r, d = (P.submatrix id c).det} ≤
      Ideal.span {d} := by
    refine Ideal.span_le.mpr ?_
    rintro x ⟨c, rfl⟩
    exact Ideal.mem_span_singleton.mpr (h c)
  exact Ideal.mem_span_singleton.mp (hle hmem)

/-- An order of `M` is a greatest common divisor of the maximal minors of any one presentation
matrix of `M`. -/
theorem isOrder_iff_of_isPresentationMatrix {s r : ℕ} (P : Matrix (Fin s) (Fin r) R)
    (hP : IsPresentationMatrix R M P) (d : R) :
    IsOrderB R M d ↔ (∀ c : Fin s ↪ Fin r, d ∣ (P.submatrix id c).det) ∧
      ∀ e : R, (∀ c : Fin s ↪ Fin r, e ∣ (P.submatrix id c).det) → e ∣ d := by
  unfold IsOrderB
  rw [dvdMinors_iff_of_isPresentationMatrix P hP d]
  refine and_congr_right fun _ => forall_congr' fun e => ?_
  rw [dvdMinors_iff_of_isPresentationMatrix P hP e]

/-- A square presentation matrix has its determinant as an order of the module. -/
theorem isOrder_det_of_isPresentationMatrix {s : ℕ} (P : Matrix (Fin s) (Fin s) R)
    (hP : IsPresentationMatrix R M P) : IsOrderB R M P.det := by
  have key : ∀ c : Fin s ↪ Fin s, Associated P.det (P.submatrix id c).det := by
    intro c
    have hc : Function.Bijective c := Finite.injective_iff_bijective.mp c.injective
    have h1 : P.submatrix id c = P.submatrix id (Equiv.ofBijective c hc) := rfl
    have hu : IsUnit ((Equiv.Perm.sign (Equiv.ofBijective c hc) : ℤˣ) : R) := by
      have := (Units.isUnit (Equiv.Perm.sign (Equiv.ofBijective c hc))).map (Int.castRingHom R)
      simpa using this
    rw [h1, Matrix.det_permute']
    exact associated_unit_mul_right _ _ hu
  rw [isOrder_iff_of_isPresentationMatrix P hP]
  exact ⟨fun c => (key c).dvd,
    fun e he => (he (Function.Embedding.refl _)).trans (key _).symm.dvd⟩

/-- A module without any presentation matrix has order `0`. -/
theorem isOrder_zero_of_forall_not_isPresentationMatrix
    (h : ∀ (s r : ℕ) (P : Matrix (Fin s) (Fin r) R), ¬ IsPresentationMatrix R M P) :
    IsOrderB R M 0 :=
  ⟨fun s r P hP => absurd hP (h s r P), fun e _ => dvd_zero e⟩

/-- A matrix with the same column space as a presentation matrix, and the same number of rows,
is a presentation matrix. -/
theorem IsPresentationMatrix.of_range_eq {s r r' : ℕ} {P : Matrix (Fin s) (Fin r) R}
    {P' : Matrix (Fin s) (Fin r') R} (hP : IsPresentationMatrix R M P)
    (h : LinearMap.range P'.mulVecLin = LinearMap.range P.mulVecLin) :
    IsPresentationMatrix R M P' := by
  obtain ⟨p, hp, hker⟩ := hP
  exact ⟨p, hp, hker.trans h.symm⟩

/-- Adding a zero column (a trivial relation) to a presentation matrix gives a presentation
matrix; so one may always assume that there are at least as many relations as generators. -/
theorem IsPresentationMatrix.snoc_zero {s r : ℕ} {P : Matrix (Fin s) (Fin r) R}
    (hP : IsPresentationMatrix R M P) :
    IsPresentationMatrix R M (Matrix.of fun i => (Fin.snoc (P i) 0 : Fin (r + 1) → R)) := by
  refine hP.of_range_eq (le_antisymm ?_ ?_)
  · rintro _ ⟨w, rfl⟩
    refine ⟨fun j => w j.castSucc, ?_⟩
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  · rintro _ ⟨w, rfl⟩
    refine ⟨Fin.snoc w 0, ?_⟩
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- A module presented with fewer relations than generators has order `0`: there is no maximal
minor. -/
theorem isOrder_zero_of_lt {s r : ℕ} {P : Matrix (Fin s) (Fin r) R}
    (hP : IsPresentationMatrix R M P) (h : r < s) : IsOrderB R M 0 := by
  rw [isOrder_iff_of_isPresentationMatrix P hP]
  refine ⟨fun c => ?_, fun e _ => dvd_zero e⟩
  have := Fintype.card_le_of_embedding c
  simp only [Fintype.card_fin] at this
  omega

/-- The diagonal matrix with entries `a i` is a presentation matrix of the product of the cyclic
modules `R ⧸ (a i)`. -/
theorem isPresentationMatrix_diagonal {s : ℕ} (a : Fin s → R) :
    IsPresentationMatrix R (∀ i, R ⧸ Ideal.span {a i}) (Matrix.diagonal a) := by
  refine ⟨LinearMap.pi fun i => (Submodule.mkQ (Ideal.span {a i})).comp (LinearMap.proj i),
    ?_, ?_⟩
  · intro x
    choose y hy using fun i => Submodule.mkQ_surjective _ (x i)
    exact ⟨y, funext hy⟩
  · ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range, funext_iff]
    constructor
    · intro h
      have h' : ∀ i, ∃ b, b * a i = v i := fun i =>
        Ideal.mem_span_singleton'.1 ((Submodule.Quotient.mk_eq_zero _).1 (h i))
      choose w hw using h'
      refine ⟨w, funext fun i => ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, ← hw i, mul_comm]
    · rintro ⟨w, rfl⟩ i
      refine (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton'.2 ⟨w i, ?_⟩)
      rw [LinearMap.proj_apply, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, mul_comm]

/-- **Direct sums of cyclic modules.** The product of the cyclic modules `R ⧸ (a i)` has order
`∏ i, a i`. -/
theorem isOrder_pi_quotient_span_singleton {s : ℕ} (a : Fin s → R) :
    IsOrderB R (∀ i, R ⧸ Ideal.span {a i}) (∏ i, a i) := by
  rw [← Matrix.det_diagonal]
  exact isOrder_det_of_isPresentationMatrix _ (isPresentationMatrix_diagonal a)

/-- The row matrix `(a 0, …, a (r-1))` is a presentation matrix of the cyclic module
`R ⧸ (a 0, …, a (r-1))`. -/
theorem isPresentationMatrix_quotient_span_range {r : ℕ} (a : Fin r → R) :
    IsPresentationMatrix R (R ⧸ Ideal.span (Set.range a)) (Matrix.of fun _ : Fin 1 => a) := by
  refine ⟨(Submodule.mkQ (Ideal.span (Set.range a))).comp (LinearMap.proj 0), ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    exact ⟨fun _ => y, rfl⟩
  · ext v
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine (Submodule.mem_span_range_iff_exists_fun R).trans ?_
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, funext fun i => ?_⟩
      rw [Subsingleton.elim i 0, ← hw]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    · rintro ⟨w, rfl⟩
      refine ⟨w, ?_⟩
      simp [Matrix.mulVec, dotProduct, mul_comm]

/-- **Cyclic modules.** An order of `R ⧸ (a 0, …, a (r-1))` is a greatest common divisor of
`a 0, …, a (r-1)`. -/
theorem isOrder_quotient_span_range_iff {r : ℕ} (a : Fin r → R) (d : R) :
    IsOrderB R (R ⧸ Ideal.span (Set.range a)) d ↔
      (∀ j, d ∣ a j) ∧ ∀ e : R, (∀ j, e ∣ a j) → e ∣ d := by
  have key : ∀ x : R, (∀ c : Fin 1 ↪ Fin r,
      x ∣ ((Matrix.of fun _ : Fin 1 => a).submatrix id c).det) ↔ ∀ j, x ∣ a j := by
    intro x
    constructor
    · intro h j
      simpa [Matrix.det_unique] using h ⟨fun _ => j, Function.injective_of_subsingleton _⟩
    · intro h c
      simpa [Matrix.det_unique] using h (c 0)
  rw [isOrder_iff_of_isPresentationMatrix _ (isPresentationMatrix_quotient_span_range a), key]
  exact and_congr_right fun _ => forall_congr' fun e => by rw [key]

/-- If a module has a nonzero order, a nonzero element of the ring annihilates it. -/
theorem IsOrderB.exists_ne_zero_forall_smul_eq_zero {d : R} (hd : IsOrderB R M d) (h0 : d ≠ 0) :
    ∃ a : R, a ≠ 0 ∧ ∀ m : M, a • m = 0 := by
  by_contra hcon
  push Not at hcon
  refine h0 (zero_dvd_iff.mp (hd.2 0 fun s r P hP c => ?_))
  have h1 : (P.submatrix id c).det = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := hcon _ hne
    exact hm (hP.det_smul_eq_zero c m)
  rw [h1]

/-- The product of annihilators of the generators of a presentation is a multiple of every
common divisor of the maximal minors. -/
theorem DvdMinors.dvd_prod_of_smul_eq_zero {d : R} (hd : DvdMinors R M d) {s r : ℕ}
    {P : Matrix (Fin s) (Fin r) R} (p : (Fin s → R) →ₗ[R] M)
    (hker : LinearMap.ker p = LinearMap.range P.mulVecLin) (hp : Function.Surjective p)
    (a : Fin s → R) (ha : ∀ i, a i • p (Pi.single i 1) = 0) : d ∣ ∏ i, a i := by
  have hmem : (∏ i, a i) ∈ Ideal.span {d | ∃ c : Fin s ↪ Fin r, d = (P.submatrix id c).det} := by
    rw [span_minors_eq_of_ker_eq_range P p hker]
    refine Ideal.subset_span ⟨Matrix.diagonal a, id, fun k => ?_, ?_⟩
    · rw [LinearMap.mem_ker]
      have h1 : Matrix.diagonal a k = a k • Pi.single k (1 : R) := by
        funext j
        simp [Matrix.diagonal_apply, Pi.single_apply, eq_comm]
      rw [h1, map_smul, ha]
    · rw [Matrix.submatrix_id_id, Matrix.det_diagonal]
  have hle : Ideal.span {d | ∃ c : Fin s ↪ Fin r, d = (P.submatrix id c).det} ≤
      Ideal.span {d} := by
    refine Ideal.span_le.mpr ?_
    rintro x ⟨c, rfl⟩
    exact Ideal.mem_span_singleton.mpr (hd s r P ⟨p, hp, hker⟩ c)
  exact Ideal.mem_span_singleton.mp (hle hmem)

/-- **Torsion.** Over a domain, a module with a finite presentation is a torsion module if and
only if its orders are nonzero. -/
theorem IsOrderB.ne_zero_iff_isTorsion [IsDomain R] {d : R} (hd : IsOrderB R M d) {s r : ℕ}
    {P : Matrix (Fin s) (Fin r) R} (hP : IsPresentationMatrix R M P) :
    d ≠ 0 ↔ Module.IsTorsion R M := by
  constructor
  · intro h0 x
    obtain ⟨a, ha, hax⟩ := hd.exists_ne_zero_forall_smul_eq_zero h0
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, hax x⟩
  · intro ht h0
    obtain ⟨p, hp, hker⟩ := hP
    choose a ha using fun i : Fin s => @ht (p (Pi.single i 1))
    have h1 := hd.1.dvd_prod_of_smul_eq_zero p hker hp (fun i => (a i : R)) ha
    rw [h0, zero_dvd_iff, Finset.prod_eq_zero_iff] at h1
    obtain ⟨i, -, hi⟩ := h1
    exact nonZeroDivisors.ne_zero (a i).2 hi

/-- A finite family in a ring with greatest common divisors has a greatest common divisor. -/
theorem exists_dvd_and_forall_dvd_of_isGCDMonoid [IsGCDMonoid R] {ι : Type*}
    (t : Finset ι) (f : ι → R) :
    ∃ d : R, (∀ i ∈ t, d ∣ f i) ∧ ∀ e : R, (∀ i ∈ t, e ∣ f i) → e ∣ d := by
  classical
  obtain ⟨_⟩ := ‹IsGCDMonoid R›
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun e _ => dvd_zero e⟩
  | insert a t _ ih =>
    obtain ⟨d, hd, hd'⟩ := ih
    refine ⟨gcd (f a) d, fun i hi => ?_, fun e he => ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact gcd_dvd_left _ _
      · exact (gcd_dvd_right _ _).trans (hd i hi)
    · exact dvd_gcd (he a (Finset.mem_insert_self a t))
        (hd' e fun i hi => he i (Finset.mem_insert_of_mem hi))

/-- Over a ring with greatest common divisors, for instance a unique factorisation domain, every
module has an order. -/
theorem exists_isOrder [IsGCDMonoid R] : ∃ d : R, IsOrderB R M d := by
  by_cases h : ∃ (s r : ℕ) (P : Matrix (Fin s) (Fin r) R), IsPresentationMatrix R M P
  · obtain ⟨s, r, P, hP⟩ := h
    obtain ⟨d, hd, hd'⟩ := exists_dvd_and_forall_dvd_of_isGCDMonoid
      (Finset.univ : Finset (Fin s ↪ Fin r)) fun c => (P.submatrix id c).det
    exact ⟨d, (isOrder_iff_of_isPresentationMatrix P hP d).mpr
      ⟨fun c => hd c (Finset.mem_univ c), fun e he => hd' e fun c _ => he c⟩⟩
  · exact ⟨0, fun s r P hP => absurd ⟨s, r, P, hP⟩ h, fun e _ => dvd_zero e⟩

/-- A module with a presentation matrix is finitely presented. -/
theorem IsPresentationMatrix.finitePresentation {s r : ℕ} {P : Matrix (Fin s) (Fin r) R}
    (hP : IsPresentationMatrix R M P) : Module.FinitePresentation R M := by
  obtain ⟨p, hp, hker⟩ := hP
  refine Module.finitePresentation_of_surjective p hp ?_
  rw [hker, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

/-- **Link with Mathlib.** A module has a presentation matrix if and only if it is finitely
presented. -/
theorem exists_isPresentationMatrix_iff :
    (∃ (s r : ℕ) (P : Matrix (Fin s) (Fin r) R), IsPresentationMatrix R M P) ↔
      Module.FinitePresentation R M := by
  constructor
  · rintro ⟨s, r, P, hP⟩
    exact hP.finitePresentation
  · intro h
    obtain ⟨n, m, f, g, hf, hfg⟩ := Module.FinitePresentation.exists_fin' R M
    refine ⟨n, m, LinearMap.toMatrix' g, f, hf, ?_⟩
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    exact LinearMap.exact_iff.mp hfg

/-- A module that is not finitely presented has order `0`. -/
theorem isOrder_zero_of_not_finitePresentation (h : ¬ Module.FinitePresentation R M) :
    IsOrderB R M 0 :=
  isOrder_zero_of_forall_not_isPresentationMatrix fun _ _ _ hP => h hP.finitePresentation

/-- **Torsion.** Over a domain, a finitely presented module is a torsion module if and only if
its orders are nonzero. -/
theorem IsOrderB.ne_zero_iff_isTorsion_of_finitePresentation [IsDomain R]
    [Module.FinitePresentation R M] {d : R} (hd : IsOrderB R M d) :
    d ≠ 0 ↔ Module.IsTorsion R M := by
  obtain ⟨s, r, P, hP⟩ := exists_isPresentationMatrix_iff.mpr ‹Module.FinitePresentation R M›
  exact hd.ne_zero_iff_isTorsion hP

end Module
