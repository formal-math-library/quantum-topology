import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Canon.Lemmas.SatakeTheory.Values.Proofs.RegularBaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Torsion in the homology of a complex from its fibres

Let `M` be a complex of free modules over a regular ring `R`, with differentials that raise the
degree, and let `U` be a multiplicative subset. If the fibre of `M` at each prime `P` that does not
meet `U` is exact below the degree `m - height P`, then each cycle of `M` below the degree `m` is
a boundary up to a factor in `U`. For a function `ψ` with regular zeros there is a version for the
homology killed by `ψ`, in which only the fibres over the zeros of `ψ` appear.

The modules may have infinite rank, and the fibres are taken with coefficients in any field over the
prime.

## Main results

* `SatakeTheory.MainEquivalence.exists_smul_eq_d`: torsion from all fibres.
* `SatakeTheory.MainEquivalence.exists_smul_eq_d_of_smul`: torsion in the kernel of a function.
-/

noncomputable section

universe u w

open LanglandsTheory TensorProduct

namespace SatakeTheory.MainEquivalence

section Fields

variable {R : Type u} [CommRing R] {ι : Type w} {c : ι → ι →₀ R} {deg : ι → ℤ} {m : ℤ}

/-- Exactness above a degree passes to submodules with a retraction. -/
theorem exactAbove_of_retraction {N N' : Type u} [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R N'] {i : N →ₗ[R] N'} {r : N' →ₗ[R] N} (hi : r ∘ₗ i = LinearMap.id)
    (h : ExactAbove c deg m N') : ExactAbove c deg m N := by
  intro n hn z hz hdz
  obtain ⟨w, hw, hdw⟩ := h n hn (Finsupp.mapRange.linearMap i z) (mapRange_mem hz)
    (by rw [coeffDiff_mapRange, hdz, map_zero])
  refine ⟨Finsupp.mapRange.linearMap r w, mapRange_mem hw, ?_⟩
  rw [coeffDiff_mapRange, hdw]
  ext j
  exact LinearMap.congr_fun hi (z j)

/-- Exactness above a degree is the same with coefficients in all fields over a prime. -/
theorem exactAbove_residueField (P : Ideal R) [P.IsPrime] (F : Type u) [Field F] [Algebra R F]
    (hF : RingHom.ker (algebraMap R F) = P) (h : ExactAbove c deg m F) :
    ExactAbove c deg m P.ResidueField := by
  let φ : P.ResidueField →ₐ[R] F := Ideal.ResidueField.liftₐ P (Algebra.ofId R F)
    hF.ge fun a ha => isUnit_iff_ne_zero.2 fun h0 => ha (hF.le h0)
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower R P.ResidueField F := .of_algebraMap_eq fun a => (φ.commutes a).symm
  obtain ⟨r, hr⟩ := (Algebra.linearMap P.ResidueField F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap P.ResidueField F).injective)
  exact exactAbove_of_retraction (i := (Algebra.linearMap P.ResidueField F).restrictScalars R)
    (r := r.restrictScalars R) (LinearMap.ext fun x => LinearMap.congr_fun hr x) h

variable [IsRegularRing R] (hd : ∀ i, coeffDiff c R (c i) = 0)
  (hdeg : ∀ i j, c i j ≠ 0 → deg j = deg i - 1)

include hd hdeg in
/-- **Torsion from fibres.** -/
theorem exists_smul_eq_coeffDiff_of_fields (U : Submonoid R)
    (h : ∀ (P : Ideal R) [P.IsPrime] (d : ℕ), P.height = d → Disjoint (U : Set R) P →
      ∃ (F : Type u) (_ : Field F) (_ : Algebra R F), RingHom.ker (algebraMap R F) = P ∧
        ExactAbove c deg (m + d) F)
    {n : ℤ} (hn : m < n) {y : ι →₀ R} (hy : y ∈ degPart (A := R) deg R n)
    (hdy : coeffDiff c R y = 0) :
    ∃ s ∈ U, ∃ w ∈ degPart (A := R) deg R (n + 1), coeffDiff c R w = s • y := by
  let A := Localization U
  have : IsRegularRing A := IsRegularRing.of_isLocalization U A
  refine exists_smul_eq_coeffDiff U (R := A) (exactAbove_mapRange_iff.1
    (exactAbove_of_residueField_height (A := A) (fun i => ?_)
      (fun i j hij => hdeg i j fun h0 => hij ?_) (fun Q => inferInstance) fun Q d hQ =>
        exactAbove_mapRange_iff.2 ?_)) hn hy hdy
  · rw [coeffDiff_mapRange_algebraMap]
    have := coeffDiff_mapRange (c := c) (Algebra.linearMap R A) (c i)
    rw [hd, map_zero] at this
    exact this
  · rw [Finsupp.mapRange_apply, h0, map_zero]
  · let P := Q.asIdeal.under R
    have hP : P.height = d := (IsLocalization.height_under U Q.asIdeal).trans hQ
    obtain ⟨F, _, _, hF, hE⟩ := h P d hP
      ((IsLocalization.isPrime_iff_isPrime_disjoint U A Q.asIdeal).1 Q.isPrime).2
    let φ := Ideal.ResidueField.mapₐ (R := R) P Q.asIdeal (Algebra.ofId R A) rfl
    have hφ := (RingHom.surjectiveOnStalks_of_isLocalization U A).residueFieldMap_bijective P
      Q.asIdeal rfl
    exact (exactAbove_residueField P F hF hE).of_linearEquiv
      (LinearEquiv.ofBijective φ.toLinearMap hφ)

omit [IsRegularRing R] in
include hd hdeg in
/-- **Torsion in the kernel of a function from the fibres over its zeros.** -/
theorem exists_smul_eq_coeffDiff_of_smul {ψ : R} [IsRegularRing (R ⧸ Ideal.span {ψ})]
    (hψ : ψ ∈ nonZeroDivisors R) (U : Submonoid R)
    (h : ∀ (Q : Ideal (R ⧸ Ideal.span {ψ})) [Q.IsPrime] (d : ℕ), Q.height = d →
      Disjoint (U : Set R) (Q.under R) → ∃ (F : Type u) (_ : Field F) (_ : Algebra R F),
        RingHom.ker (algebraMap R F) = Q.under R ∧ ExactAbove c deg (m + d) F)
    {n : ℤ} (hn : m < n + 1) {x y : ι →₀ R}
    (hy : y ∈ degPart (A := R) deg R (n + 1)) (hxy : coeffDiff c R y = ψ • x) :
    ∃ s ∈ U, ∃ w ∈ degPart (A := R) deg R (n + 1), coeffDiff c R w = s • x := by
  let A := R ⧸ Ideal.span {ψ}
  let π : R →ₗ[R] A := Algebra.linearMap R A
  let c' : ι → ι →₀ A := fun i => (c i).mapRange (algebraMap R A) (map_zero _)
  have hcc (z : ι →₀ A) : coeffDiff c' A z = coeffDiff c A z := coeffDiff_mapRange_algebraMap z
  have hd' (i : ι) : coeffDiff c' A (c' i) = 0 := by
    rw [hcc]
    have := coeffDiff_mapRange (c := c) π (c i)
    rw [hd, map_zero] at this
    exact this
  have hdeg' (i j : ι) (hij : c' i j ≠ 0) : deg j = deg i - 1 := hdeg i j fun h0 => hij (by
    rw [Finsupp.mapRange_apply, h0, map_zero])
  have hy' : coeffDiff c' A (Finsupp.mapRange.linearMap π y) = 0 := by
    rw [hcc, coeffDiff_mapRange, hxy]
    ext i
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ψ))
  have hy₁ : Finsupp.mapRange.linearMap π y ∈ degPart (A := A) deg A (n + 1) :=
    (Finsupp.mem_supported A _).2 ((Finsupp.mem_supported R _).1 (mapRange_mem hy))
  have hF (Q : Ideal A) [Q.IsPrime] (d : ℕ) (hQ : Q.height = d)
      (hU : Disjoint (U.map (algebraMap R A) : Set A) Q) :
      ∃ (F : Type u) (_ : Field F) (_ : Algebra A F), RingHom.ker (algebraMap A F) = Q ∧
        ExactAbove c' deg (m + d) F := by
    obtain ⟨F, _, _, hF, hE⟩ := h Q d hQ (Set.disjoint_left.2 fun s hs hsQ =>
      Set.disjoint_left.1 hU ⟨s, hs, rfl⟩ hsQ)
    let f : A →ₐ[R] F := Ideal.Quotient.liftₐ _ (Algebra.ofId R F) fun r hr => hF.ge
      (Ideal.mem_comap.2 ((Ideal.Quotient.eq_zero_iff_mem.2 hr).symm ▸ Q.zero_mem))
    let _ := f.toRingHom.toAlgebra
    have : IsScalarTower R A F := .of_algebraMap_eq fun a => (f.commutes a).symm
    refine ⟨F, _, _, Ideal.ext fun a => ?_, exactAbove_mapRange_iff.2 hE⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Iff.of_eq (congrArg (r ∈ ·) hF)
  obtain ⟨_, ⟨s, hs, rfl⟩, w', hw', hw⟩ := exists_smul_eq_coeffDiff_of_fields hd' hdeg'
    (U.map (algebraMap R A)) hF hn hy₁ hy'
  obtain ⟨w, hw₁, rfl⟩ := exists_mapRange_eq π (n := n + 1 + 1)
    ((Finsupp.mem_supported R _).2 ((Finsupp.mem_supported A _).1 hw'))
    fun i => Ideal.Quotient.mk_surjective _
  rw [hcc, coeffDiff_mapRange] at hw
  have hker (i : ι) : (s • y - coeffDiff c R w) i ∈ LinearMap.range (LinearMap.lsmul R R ψ) := by
    obtain ⟨a, ha⟩ :=
      Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun hw i).symm)
    exact ⟨a, (mul_comm ψ a).trans ha⟩
  obtain ⟨v, hv, hψv⟩ := exists_mapRange_eq (LinearMap.lsmul R R ψ) (n := n + 1)
    (sub_mem (smul_mem_degPart s hy) (by simpa using coeffDiff_mem hdeg hw₁)) hker
  refine ⟨s, hs, v, hv, Finsupp.ext fun i => ?_⟩
  have h := coeffDiff_mapRange (c := c) (LinearMap.lsmul R R ψ) v
  rw [hψv, map_sub, map_smul, coeffDiff_coeffDiff hd, sub_zero, hxy, smul_comm] at h
  exact ((mul_cancel_left_mem_nonZeroDivisors hψ).1 (DFunLike.congr_fun h i)).symm

end Fields

section Matrix

variable {R : Type u} [CommRing R] {I : ℤ → Type u} {M : ℤ → Type u} [∀ n, AddCommGroup (M n)]
  [∀ n, Module R (M n)] (b : ∀ n, Module.Basis (I n) R (M n)) (d : ∀ n, M n →ₗ[R] M (n + 1))

/-- The matrix of the differential of a complex of free modules. -/
def complexMatrix (p : Σ n, I n) : (Σ n, I n) →₀ R :=
  ((b (p.1 + 1)).repr (d p.1 (b p.1 p.2))).mapDomain (Sigma.mk (p.1 + 1))

variable {N : Type u} [AddCommGroup N] [Module R N] {n : ℤ}

open Classical in
variable (N n) in
/-- The elements of a complex with coefficients as combinations of the basis elements. -/
def complexChain : N ⊗[R] M n →ₗ[R] (Σ n, I n) →₀ N :=
  Finsupp.lmapDomain N R (Sigma.mk n) ∘ₗ (equivFinsuppOfBasisRight (b n)).toLinearMap

theorem complexChain_injective : Function.Injective (complexChain b N n) := by
  classical
  exact (Finsupp.mapDomain_injective sigma_mk_injective).comp
    (equivFinsuppOfBasisRight (b n)).injective

theorem complexChain_mem (x : N ⊗[R] M n) :
    complexChain b N n x ∈ degPart (A := R) (fun p : Σ n, I n => -p.1) N (-n) := by
  classical
  refine (Finsupp.mem_supported R _).2 fun p hp => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
  rfl

theorem exists_complexChain_eq {z : (Σ n, I n) →₀ N}
    (hz : z ∈ degPart (A := R) (fun p : Σ n, I n => -p.1) N (-n)) :
    ∃ x, complexChain b N n x = z := by
  classical
  refine ⟨(equivFinsuppOfBasisRight (b n)).symm
    (z.comapDomain (Sigma.mk n) sigma_mk_injective.injOn), ?_⟩
  refine (congrArg (Finsupp.mapDomain (Sigma.mk n))
    ((equivFinsuppOfBasisRight (b n)).apply_symm_apply _)).trans
      (Finsupp.mapDomain_comapDomain _ sigma_mk_injective z fun p hp => ?_)
  obtain rfl : p.1 = n := neg_injective ((Finsupp.mem_supported R _).1 hz hp)
  exact ⟨p.2, rfl⟩

theorem complexChain_tmul (a : N) (x : M n) : complexChain b N n (a ⊗ₜ x) =
    (((b n).repr x).mapRange (· • a) (zero_smul R a)).mapDomain (Sigma.mk n) := by
  classical
  exact congrArg (Finsupp.mapDomain (Sigma.mk n)) (equivFinsuppOfBasisRight_apply_tmul _ a x)

theorem coeffDiff_complexChain (x : N ⊗[R] M n) : coeffDiff (complexMatrix b d) N
    (complexChain b N n x) = complexChain b N (n + 1) ((d n).lTensor N x) := by
  suffices h : coeffDiff (complexMatrix b d) N ∘ₗ complexChain b N n =
      complexChain b N (n + 1) ∘ₗ (d n).lTensor N from LinearMap.congr_fun h x
  refine TensorProduct.ext (LinearMap.ext fun a => (b n).ext fun i => ?_)
  change coeffDiff _ N (complexChain b N n (a ⊗ₜ b n i)) = complexChain b N _ (a ⊗ₜ d n (b n i))
  rw [complexChain_tmul, complexChain_tmul, Module.Basis.repr_self, Finsupp.mapRange_single,
    one_smul, Finsupp.mapDomain_single, coeffDiff_single, complexMatrix,
    Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by rw [add_smul, Finsupp.single_add]]
  induction (b (n + 1)).repr (d n (b n i)) using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz =>
    rw [Finsupp.sum_add_index' (by simp) fun _ _ _ => by rw [add_smul, Finsupp.single_add], hy, hz,
      ← Finsupp.mapDomain_add, Finsupp.mapRange_add fun r s => add_smul r s a]
  | single j r => simp

theorem complexMatrix_eq (p : Σ n, I n) :
    complexMatrix b d p = complexChain b R (p.1 + 1) (1 ⊗ₜ d p.1 (b p.1 p.2)) := by
  rw [complexChain_tmul, complexMatrix]
  congr 1
  ext i
  simp

/-- The matrix lowers the degree by one. -/
theorem degree_eq_of_complexMatrix_ne_zero {p q : Σ n, I n} (h : complexMatrix b d p q ≠ 0) :
    -q.1 = -p.1 - 1 := by
  classical
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h))
  exact neg_add _ _

variable {b d} (hd : ∀ n x, d (n + 1) (d n x) = 0)

include hd in
theorem coeffDiff_complexMatrix (p : Σ n, I n) :
    coeffDiff (complexMatrix b d) R (complexMatrix b d p) = 0 := by
  rw [complexMatrix_eq, coeffDiff_complexChain, LinearMap.lTensor_tmul, hd, tmul_zero, map_zero]

theorem exactAbove_complexMatrix {m : ℤ}
    (h : ∀ n, n + 1 < -m → Function.Exact ((d n).lTensor N) ((d (n + 1)).lTensor N)) :
    ExactAbove (complexMatrix b d) (fun p => -p.1) m N := by
  intro j hj z hz hdz
  obtain ⟨n, rfl⟩ : ∃ n, j = -(n + 1) := ⟨-j - 1, by ring⟩
  obtain ⟨x, rfl⟩ := exists_complexChain_eq b hz
  rw [coeffDiff_complexChain] at hdz
  obtain ⟨y, hy⟩ := (h n (by omega) x).1 (complexChain_injective b (hdz.trans (map_zero _).symm))
  refine ⟨complexChain b N n y, ?_, by rw [coeffDiff_complexChain, hy]⟩
  have := complexChain_mem b y
  rwa [show -(n + 1) + 1 = -n by ring]

variable (b)

/-- A chain is a differential if its combination of basis elements is one. -/
theorem exists_d_eq {x : M (n + 1)} {w : (Σ n, I n) →₀ R}
    (hw : w ∈ degPart (A := R) (fun p : Σ n, I n => -p.1) R (-(n + 1) + 1))
    (h : coeffDiff (complexMatrix b d) R w = complexChain b R (n + 1) (1 ⊗ₜ x)) :
    ∃ y, d n y = x := by
  rw [show -(n + 1) + 1 = -n by ring] at hw
  obtain ⟨y, rfl⟩ := exists_complexChain_eq b hw
  rw [coeffDiff_complexChain] at h
  have key (y : R ⊗[R] M n) :
      d n (TensorProduct.lid R _ y) = TensorProduct.lid R _ ((d n).lTensor R y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul r y => simp
  refine ⟨TensorProduct.lid R _ y, ?_⟩
  rw [key, complexChain_injective b h, TensorProduct.lid_tmul, one_smul]

variable [IsRegularRing R]

include b hd in
/-- **Homology that vanishes in the fibres is torsion**: a cycle of a degree below `m` bounds up to
a factor in `U`, if at the primes `P` that do not meet `U` the fibres are exact below degree
`m - height P`. -/
theorem exists_smul_eq_d (U : Submonoid R) {m : ℤ}
    (h : ∀ (P : Ideal R) [P.IsPrime] (e : ℕ), P.height = e → Disjoint (U : Set R) P →
      ∃ (F : Type u) (_ : Field F) (_ : Algebra R F), RingHom.ker (algebraMap R F) = P ∧
        ∀ n, n + 1 < m - e → Function.Exact ((d n).lTensor F) ((d (n + 1)).lTensor F))
    {n : ℤ} (hn : n + 1 < m) {x : M (n + 1)} (hx : d (n + 1) x = 0) :
    ∃ s ∈ U, ∃ y, d n y = s • x := by
  obtain ⟨s, hs, w, hw, hsw⟩ := exists_smul_eq_coeffDiff_of_fields (c := complexMatrix b d)
    (deg := fun p => -p.1) (m := -m) (coeffDiff_complexMatrix hd)
    (fun _ _ => degree_eq_of_complexMatrix_ne_zero b d) U (fun P _ e he hU => by
      obtain ⟨F, _, _, hF, hE⟩ := h P e he hU
      exact ⟨F, _, _, hF, exactAbove_complexMatrix fun n hn => hE n (by omega)⟩)
    (n := -(n + 1)) (by omega) (complexChain_mem b (1 ⊗ₜ x))
    (by rw [coeffDiff_complexChain, LinearMap.lTensor_tmul, hx, tmul_zero, map_zero])
  exact ⟨s, hs, exists_d_eq b hw (by rw [hsw, ← map_smul, tmul_smul])⟩

omit [IsRegularRing R] in
include b hd in
/-- **Homology killed by a function is torsion** if it vanishes in the fibres over its zeros. -/
theorem exists_smul_eq_d_of_smul {ψ : R} [IsRegularRing (R ⧸ Ideal.span {ψ})]
    (hψ : ψ ∈ nonZeroDivisors R) (U : Submonoid R) {m : ℤ}
    (h : ∀ (Q : Ideal (R ⧸ Ideal.span {ψ})) [Q.IsPrime] (e : ℕ), Q.height = e →
      Disjoint (U : Set R) (Q.under R) → ∃ (F : Type u) (_ : Field F) (_ : Algebra R F),
        RingHom.ker (algebraMap R F) = Q.under R ∧
          ∀ n, n + 1 < m - e → Function.Exact ((d n).lTensor F) ((d (n + 1)).lTensor F))
    {n : ℤ} (hn : n < m) {x : M (n + 1)} {y : M n} (hxy : d n y = ψ • x) :
    ∃ s ∈ U, ∃ y, d n y = s • x := by
  obtain ⟨s, hs, w, hw, hsw⟩ := exists_smul_eq_coeffDiff_of_smul (c := complexMatrix b d)
    (deg := fun p => -p.1) (m := -m) (coeffDiff_complexMatrix hd)
    (fun _ _ => degree_eq_of_complexMatrix_ne_zero b d) hψ U (fun P _ e he hU => by
      obtain ⟨F, _, _, hF, hE⟩ := h P e he hU
      exact ⟨F, _, _, hF, exactAbove_complexMatrix fun n hn => hE n (by omega)⟩)
    (n := -(n + 1)) (x := complexChain b R (n + 1) (1 ⊗ₜ x)) (by omega)
    (show complexChain b R n (1 ⊗ₜ y) ∈ _ from by
      have := complexChain_mem b ((1 : R) ⊗ₜ[R] y)
      rwa [show -(n + 1) + 1 = -n by ring])
    (by rw [coeffDiff_complexChain, LinearMap.lTensor_tmul, hxy, tmul_smul, map_smul])
  exact ⟨s, hs, exists_d_eq b hw (by rw [hsw, ← map_smul, tmul_smul])⟩

end Matrix

end SatakeTheory.MainEquivalence
