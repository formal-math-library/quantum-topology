import Canon.Other.Proofs.Lemmas.Algebra.IsBaseChangeKer
import Canon.Other.Proofs.Lemmas.Algebra.Laurent.Charts
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# Two charts over the integers and base change

The covering of `Canon.Covers` at `0` is the surjectivity of the positive coefficients of the
transition map. Over the integers it follows from the covering modulo every prime, and then the
global sections of a free coefficient module commute with every base change.

## Main definitions

* `Canon.chartSections φ N`: the sections on the first chart that are regular on the second.
* `Canon.cech φ N`: the positive coefficients of the transition map, in coordinates.

## Main statements

* `Canon.covers_zero_of_forall_prime`: covering modulo every prime gives covering over `ℤ`.
* `Canon.Covers.baseChange`: covering is stable under base change.
* `Canon.surjective_baseChange_cech`: a covered base change gives the hypothesis of the criterion.
* `Canon.Covers.isBaseChange_chartSectionsMap`: sections commute with base change.
-/

noncomputable section

open LaurentPolynomial Submodule Function

namespace Canon

-- `AddCommGroup` on finitely supported functions into a submodule needs the default of Mathlib.
set_option maxSynthPendingDepth 3

section Basic

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {N : Submodule R K}
  {φ : K[T;T⁻¹] →ₗ[R] K[T;T⁻¹]}

lemma sum_C_mul_T (P : K[T;T⁻¹]) : (P.coeff.sum fun a n => C n * T a) = P := by
  simp only [← single_eq_C_mul_T]
  exact AddMonoidAlgebra.sum_coeff_single P

lemma coeff_C_mul_T (n : K) (a b : ℤ) : (C n * T a).coeff b = if a = b then n else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma mem_laurentAbove_iff {a₀ : ℤ} {P : K[T;T⁻¹]} :
    P ∈ laurentAbove N a₀ ↔ ∀ a, P.coeff a ∈ N ∧ (a < a₀ → P.coeff a = 0) := by
  constructor
  · intro h
    induction h using span_induction with
    | mem x hx =>
      obtain ⟨n, hn, a, ha, rfl⟩ := hx
      intro b
      rw [coeff_C_mul_T]
      split_ifs with hab
      · exact ⟨hn, fun hb => by omega⟩
      · exact ⟨zero_mem _, fun _ => rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      intro b
      exact ⟨by simpa using add_mem (hx b).1 (hy b).1,
        fun hb => by simp [(hx b).2 hb, (hy b).2 hb]⟩
    | smul r x _ hx =>
      intro b
      exact ⟨by simpa using smul_mem N r (hx b).1, fun hb => by simp [(hx b).2 hb]⟩
  · intro h
    rw [← sum_C_mul_T P]
    refine sum_mem fun a ha => C_mul_T_mem_laurentAbove (h a).1 ?_
    by_contra hlt
    exact Finsupp.mem_support_iff.1 ha ((h a).2 (not_le.1 hlt))

lemma mem_laurentBelow_iff {D : ℤ} {P : K[T;T⁻¹]} :
    P ∈ laurentBelow N D ↔ ∀ a, P.coeff a ∈ N ∧ (D < a → P.coeff a = 0) := by
  constructor
  · intro h
    induction h using span_induction with
    | mem x hx =>
      obtain ⟨n, hn, a, ha, rfl⟩ := hx
      intro b
      rw [coeff_C_mul_T]
      split_ifs with hab
      · exact ⟨hn, fun hb => by omega⟩
      · exact ⟨zero_mem _, fun _ => rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      intro b
      exact ⟨by simpa using add_mem (hx b).1 (hy b).1,
        fun hb => by simp [(hx b).2 hb, (hy b).2 hb]⟩
    | smul r x _ hx =>
      intro b
      exact ⟨by simpa using smul_mem N r (hx b).1, fun hb => by simp [(hx b).2 hb]⟩
  · intro h
    rw [← sum_C_mul_T P]
    refine sum_mem fun a ha => C_mul_T_mem_laurentBelow (h a).1 ?_
    by_contra hlt
    exact Finsupp.mem_support_iff.1 ha ((h a).2 (not_le.1 hlt))

lemma mem_laurentCoeffs_iff {P : K[T;T⁻¹]} : P ∈ laurentCoeffs N ↔ ∀ a, P.coeff a ∈ N := by
  constructor
  · intro h
    induction h using span_induction with
    | mem x hx =>
      obtain ⟨n, hn, a, rfl⟩ := hx
      intro b
      rw [coeff_C_mul_T]
      split_ifs
      exacts [hn, zero_mem _]
    | zero => simp
    | add x y _ _ hx hy => exact fun b => by simpa using add_mem (hx b) (hy b)
    | smul r x _ hx => exact fun b => by simpa using smul_mem N r (hx b)
  · intro h
    rw [← sum_C_mul_T P]
    exact sum_mem fun a _ => C_mul_T_mem_laurentCoeffs (h a) a

/-- The Laurent polynomial with coefficient `x k` at the exponent `a₀ + k`. -/
def laurentOfCoeffs (N : Submodule R K) (a₀ : ℤ) : (ℕ →₀ N) →ₗ[R] K[T;T⁻¹] :=
  Finsupp.lsum R fun k : ℕ => (AddMonoidAlgebra.lsingle (a₀ + k)).comp N.subtype

lemma laurentOfCoeffs_single (a₀ : ℤ) (k : ℕ) (n : N) :
    laurentOfCoeffs N a₀ (Finsupp.single k n) = C (n : K) * T (a₀ + k) := by
  simp [laurentOfCoeffs, ← single_eq_C_mul_T]

lemma coeff_laurentOfCoeffs_add (a₀ : ℤ) (x : ℕ →₀ N) (k : ℕ) :
    (laurentOfCoeffs N a₀ x).coeff (a₀ + k) = x k := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single l n =>
    rw [laurentOfCoeffs_single, coeff_C_mul_T, Finsupp.single_apply]
    split_ifs <;> simp_all

lemma laurentOfCoeffs_mem_laurentAbove (a₀ : ℤ) (x : ℕ →₀ N) :
    laurentOfCoeffs N a₀ x ∈ laurentAbove N a₀ := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simpa using add_mem hx hy
  | single l n =>
    rw [laurentOfCoeffs_single]
    exact C_mul_T_mem_laurentAbove n.2 (by omega)

/-- The coefficients of a Laurent polynomial over `N` from the exponent `a₀` on. -/
def laurentCoeffsFrom (N : Submodule R K) (a₀ : ℤ) : laurentCoeffs N →ₗ[R] ℕ →₀ N where
  toFun P := Finsupp.ofSupportFinite
    (fun k => ⟨(P : K[T;T⁻¹]).coeff (a₀ + k), mem_laurentCoeffs_iff.1 P.2 _⟩) <| by
      refine ((P : K[T;T⁻¹]).coeff.support.finite_toSet.preimage
        (f := fun k : ℕ => a₀ + (k : ℤ)) fun k _ l _ h => by simpa using h).subset fun k hk => ?_
      simpa [Subtype.ext_iff] using hk
  map_add' P Q := by
    ext k
    simp [Finsupp.ofSupportFinite_coe]
  map_smul' r P := by
    ext k
    simp [Finsupp.ofSupportFinite_coe]

@[simp] lemma coe_laurentCoeffsFrom (a₀ : ℤ) (P : laurentCoeffs N) (k : ℕ) :
    (laurentCoeffsFrom N a₀ P k : K) = (P : K[T;T⁻¹]).coeff (a₀ + k) := rfl

lemma exists_laurentOfCoeffs_eq {a₀ : ℤ} {P : K[T;T⁻¹]} (hP : P ∈ laurentAbove N a₀) :
    ∃ x, laurentOfCoeffs N a₀ x = P := by
  refine ⟨laurentCoeffsFrom N a₀ ⟨P, laurentAbove_le_laurentCoeffs _ _ hP⟩, ?_⟩
  refine LaurentPolynomial.ext fun a => ?_
  by_cases ha : a₀ ≤ a
  · obtain ⟨k, rfl⟩ := Int.le.dest ha
    rw [coeff_laurentOfCoeffs_add, coe_laurentCoeffsFrom]
  · rw [(mem_laurentAbove_iff.1 (laurentOfCoeffs_mem_laurentAbove _ _) a).2 (not_le.1 ha),
      (mem_laurentAbove_iff.1 hP a).2 (not_le.1 ha)]

/-- The positive coefficients of the image under `φ` of the Laurent polynomials over `N` with
exponents at least `a₀`, in coordinates. -/
def cech (φ : K[T;T⁻¹] →ₗ[R] K[T;T⁻¹]) (N : Submodule R K)
    (hφ : ∀ P ∈ laurentCoeffs N, φ P ∈ laurentCoeffs N) (a₀ : ℤ) : (ℕ →₀ N) →ₗ[R] ℕ →₀ N :=
  (laurentCoeffsFrom N 1).comp ((φ.comp (laurentOfCoeffs N a₀)).codRestrict _ fun x =>
    hφ _ (laurentAbove_le_laurentCoeffs _ _ (laurentOfCoeffs_mem_laurentAbove a₀ x)))

variable {hφ : ∀ P ∈ laurentCoeffs N, φ P ∈ laurentCoeffs N}

@[simp] lemma coe_cech (a₀ : ℤ) (x : ℕ →₀ N) (k : ℕ) :
    (cech φ N hφ a₀ x k : K) = (φ (laurentOfCoeffs N a₀ x)).coeff (1 + k) := rfl

lemma cech_eq_zero_iff (a₀ : ℤ) (x : ℕ →₀ N) :
    cech φ N hφ a₀ x = 0 ↔ φ (laurentOfCoeffs N a₀ x) ∈ laurentBelow N 0 := by
  rw [mem_laurentBelow_iff]
  constructor
  · intro h a
    refine ⟨mem_laurentCoeffs_iff.1
      (hφ _ (laurentAbove_le_laurentCoeffs _ _ (laurentOfCoeffs_mem_laurentAbove a₀ x))) a,
      fun ha => ?_⟩
    obtain ⟨k, rfl⟩ := Int.le.dest (show 1 ≤ a by omega)
    simpa using congrArg (fun y : ℕ →₀ N => (y k : K)) h
  · intro h
    ext k
    simpa using (h (1 + k)).2 (by omega)

lemma covers_zero_iff : Covers φ N 0 ↔ Surjective (cech φ N hφ 1) := by
  constructor
  · intro h y
    obtain ⟨_, ⟨p, hp, rfl⟩, q, hq, hpq⟩ :=
      mem_sup.1 (h (laurentAbove_le_laurentCoeffs _ _ (laurentOfCoeffs_mem_laurentAbove 1 y)))
    obtain ⟨x, rfl⟩ := exists_laurentOfCoeffs_eq hp
    refine ⟨x, Finsupp.ext fun k => Subtype.ext ?_⟩
    have hk := congrArg (fun P : K[T;T⁻¹] => P.coeff (1 + k)) hpq
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      (mem_laurentBelow_iff.1 hq (1 + k)).2 (by omega), add_zero, coeff_laurentOfCoeffs_add] at hk
    simpa using hk
  · intro h P hP
    obtain ⟨x, hx⟩ := h (laurentCoeffsFrom N 1 ⟨P, hP⟩)
    have hx1 := laurentAbove_le_laurentCoeffs _ _ (laurentOfCoeffs_mem_laurentAbove 1 x)
    refine mem_sup.2 ⟨_, mem_map_of_mem (laurentOfCoeffs_mem_laurentAbove 1 x),
      P - φ (laurentOfCoeffs N 1 x), mem_laurentBelow_iff.2 fun a =>
        ⟨mem_laurentCoeffs_iff.1 (sub_mem hP (hφ _ hx1)) a, fun ha => ?_⟩, by abel⟩
    obtain ⟨k, rfl⟩ := Int.le.dest (show 1 ≤ a by omega)
    have hk := congrArg (fun y : ℕ →₀ N => (y k : K)) hx
    simp only [coe_cech, coe_laurentCoeffsFrom] at hk
    simp [hk]

lemma Covers.surjective_cech_zero (h : Covers φ N 0) : Surjective (cech φ N hφ 0) := by
  intro y
  obtain ⟨x, hx⟩ := (covers_zero_iff (hφ := hφ)).1 h y
  subst hx
  obtain ⟨z, hz⟩ := exists_laurentOfCoeffs_eq (laurentAbove_mono le_rfl zero_le_one
    (laurentOfCoeffs_mem_laurentAbove (1 : ℤ) x))
  exact ⟨z, Finsupp.ext fun k => Subtype.ext (by simp [hz])⟩

/-- The sections on the first chart that are regular on the second. -/
def chartSections (φ : K[T;T⁻¹] →ₗ[R] K[T;T⁻¹]) (N : Submodule R K) : Submodule R K[T;T⁻¹] :=
  laurentAbove N 0 ⊓ (laurentBelow N 0).comap φ

lemma mem_chartSections {P : K[T;T⁻¹]} :
    P ∈ chartSections φ N ↔ P ∈ laurentAbove N 0 ∧ φ P ∈ laurentBelow N 0 := Iff.rfl

/-- The kernel of `cech` is the module of sections. -/
def kerCechEquiv : LinearMap.ker (cech φ N hφ 0) ≃ₗ[R] chartSections φ N :=
  LinearEquiv.ofBijective
    (((laurentOfCoeffs N 0).comp (LinearMap.ker (cech φ N hφ 0)).subtype).codRestrict _ fun x =>
      mem_chartSections.2 ⟨laurentOfCoeffs_mem_laurentAbove 0 x.1, (cech_eq_zero_iff 0 x.1).1 x.2⟩)
    ⟨fun x y h => Subtype.ext <| Finsupp.ext fun k => Subtype.ext <| by
      simpa [← coeff_laurentOfCoeffs_add (0 : ℤ)] using
        congrArg (fun P : chartSections φ N => (P : K[T;T⁻¹]).coeff (0 + k)) h,
    fun P => by
      obtain ⟨x, hx⟩ := exists_laurentOfCoeffs_eq P.2.1
      exact ⟨⟨x, (cech_eq_zero_iff 0 x).2 (hx ▸ P.2.2)⟩, Subtype.ext hx⟩⟩

include hφ in
/-- A covering at some bound spans everything over a finitely generated submodule. -/
theorem exists_fg_sup_range_cech [Module.Finite R N] {D : ℤ} (h : Covers φ N D) :
    ∃ T : Submodule R (ℕ →₀ N), T.FG ∧ LinearMap.range (cech φ N hφ 1) ⊔ T = ⊤ := by
  refine ⟨⨆ k : Fin D.toNat, LinearMap.range (Finsupp.lsingle (k : ℕ)),
    fg_iSup _ fun _ => by rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map _,
    eq_top_iff.2 fun y _ => ?_⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, r, hr, hpr⟩ :=
    mem_sup.1 (h (laurentAbove_le_laurentCoeffs _ _ (laurentOfCoeffs_mem_laurentAbove 1 y)))
  obtain ⟨x, rfl⟩ := exists_laurentOfCoeffs_eq hp
  refine mem_sup.2 ⟨_, LinearMap.mem_range_self _ x, laurentCoeffsFrom N 1
    ⟨r, laurentBelow_le_laurentCoeffs _ _ hr⟩, ?_, ?_⟩
  · rw [← Finsupp.sum_single (laurentCoeffsFrom N 1 ⟨r, laurentBelow_le_laurentCoeffs _ _ hr⟩)]
    refine sum_mem fun k hk => mem_iSup_of_mem ⟨k, ?_⟩ (LinearMap.mem_range_self _ _)
    by_contra hlt
    refine Finsupp.mem_support_iff.1 hk (Subtype.ext ?_)
    simpa using (mem_laurentBelow_iff.1 hr (1 + k)).2 (by omega)
  · ext k
    have hk := congrArg (fun P : K[T;T⁻¹] => P.coeff (1 + k)) hpr
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_laurentOfCoeffs_add] at hk
    simpa using hk

end Basic

section BaseChange

variable {R S K K' : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing K] [Algebra R K]
  [CommRing K'] [Algebra S K'] [Algebra R K'] [IsScalarTower R S K']
  {N : Submodule R K} {N' : Submodule S K'} {φ : K[T;T⁻¹] →ₗ[R] K[T;T⁻¹]}
  {φ' : K'[T;T⁻¹] →ₗ[S] K'[T;T⁻¹]} {ι : K →ₐ[R] K'}

/-- The map of coefficient modules induced by `ι`. -/
def chartCoeffMap (ι : K →ₐ[R] K') (hι : ∀ n ∈ N, ι n ∈ N') : N →ₗ[R] N' where
  toFun n := ⟨ι n, hι n n.2⟩
  map_add' m n := Subtype.ext (map_add ι (m : K) n)
  map_smul' r n := Subtype.ext (map_smul ι r (n : K))

@[simp] lemma coe_chartCoeffMap (hι : ∀ n ∈ N, ι n ∈ N') (n : N) :
    (chartCoeffMap ι hι n : K') = ι n :=
  rfl

lemma map_laurentOfCoeffs (hι : ∀ n ∈ N, ι n ∈ N') (a₀ : ℤ) (x : ℕ →₀ N) :
    laurentOfCoeffs N' a₀ (Finsupp.mapRange.linearMap (chartCoeffMap ι hι) x) =
      AddMonoidAlgebra.mapRingHom ℤ ι.toRingHom (laurentOfCoeffs N a₀ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single l n => simp [laurentOfCoeffs_single, ← single_eq_C_mul_T]

variable {hφ : ∀ P ∈ laurentCoeffs N, φ P ∈ laurentCoeffs N}
  {hφ' : ∀ P ∈ laurentCoeffs N', φ' P ∈ laurentCoeffs N'}

lemma cech_mapRange (hι : ∀ n ∈ N, ι n ∈ N')
    (hcomm : ∀ P ∈ laurentCoeffs N, AddMonoidAlgebra.mapRingHom ℤ ι.toRingHom (φ P) =
      φ' (AddMonoidAlgebra.mapRingHom ℤ ι.toRingHom P)) (a₀ : ℤ) (x : ℕ →₀ N) :
    cech φ' N' hφ' a₀ (Finsupp.mapRange.linearMap (chartCoeffMap ι hι) x) =
      Finsupp.mapRange.linearMap (chartCoeffMap ι hι) (cech φ N hφ a₀ x) := by
  ext k
  rw [coe_cech, map_laurentOfCoeffs,
    ← hcomm _ (laurentAbove_le_laurentCoeffs _ _ (laurentOfCoeffs_mem_laurentAbove a₀ x))]
  simp

variable (hι : ∀ n ∈ N, ι n ∈ N') (hN : IsBaseChange S (chartCoeffMap ι hι))
  (hcomm : ∀ P ∈ laurentCoeffs N, AddMonoidAlgebra.mapRingHom ℤ ι.toRingHom (φ P) =
    φ' (AddMonoidAlgebra.mapRingHom ℤ ι.toRingHom P))

include hN hcomm hφ in
/-- Covering at `0` is stable under base change. -/
theorem Covers.baseChange (h : Covers φ N 0)
    (hφ' : ∀ P ∈ laurentCoeffs N', φ' P ∈ laurentCoeffs N') : Covers φ' N' 0 :=
  (covers_zero_iff (hφ := hφ')).2 <| by
    have hj := IsBaseChange.finsuppPow (ι := ℕ) hN
    exact IsBaseChange.surjective_of_surjective hj (cech_mapRange hι hcomm 1)
      ((covers_zero_iff (hφ := hφ)).1 h)

include hN hcomm in
/-- A covering of a base change makes the base change of `cech` surjective. -/
theorem surjective_baseChange_cech (hφ : ∀ P ∈ laurentCoeffs N, φ P ∈ laurentCoeffs N)
    (hφ' : ∀ P ∈ laurentCoeffs N', φ' P ∈ laurentCoeffs N') (h : Covers φ' N' 0) :
    Surjective ((cech φ N hφ 1).baseChange S) := by
  let e := (IsBaseChange.finsuppPow (ι := ℕ) hN).equiv
  have key (z : TensorProduct R S (ℕ →₀ N)) :
      e ((cech φ N hφ 1).baseChange S z) = cech φ' N' hφ' 1 (e z) := by
    induction z with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul s x =>
      simp only [LinearMap.baseChange_tmul, e, IsBaseChange.equiv_tmul, map_smul]
      rw [cech_mapRange (hφ := hφ) (hφ' := hφ') hι hcomm]
  intro y
  obtain ⟨w, hw⟩ := (covers_zero_iff (hφ := hφ')).1 h (e y)
  exact ⟨e.symm w, e.injective (by rw [key, e.apply_symm_apply, hw])⟩

omit [Algebra R S] [IsScalarTower R S K'] in
lemma map_mem_chartSections {P : K[T;T⁻¹]} (hP : P ∈ chartSections φ N)
    (hι : ∀ n ∈ N, ι n ∈ N')
    (hcomm : ∀ P ∈ laurentCoeffs N, AddMonoidAlgebra.mapRingHom ℤ ι.toRingHom (φ P) =
      φ' (AddMonoidAlgebra.mapRingHom ℤ ι.toRingHom P)) :
    AddMonoidAlgebra.mapRingHom ℤ ι.toRingHom P ∈ chartSections φ' N' := by
  refine mem_chartSections.2 ⟨mem_laurentAbove_iff.2 fun a => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := mem_laurentAbove_iff.1 hP.1 a
    exact ⟨by simpa using hι _ h₁, fun ha => by simp [h₂ ha]⟩
  · rw [← hcomm _ (laurentAbove_le_laurentCoeffs _ _ hP.1), mem_laurentBelow_iff]
    intro a
    obtain ⟨h₁, h₂⟩ := mem_laurentBelow_iff.1 hP.2 a
    exact ⟨by simpa using hι _ h₁, fun ha => by simp [h₂ ha]⟩

/-- The map of sections induced by `ι`. -/
def chartSectionsMap : chartSections φ N →ₗ[R] chartSections φ' N' where
  toFun P := ⟨_, map_mem_chartSections P.2 hι hcomm⟩
  map_add' P Q := Subtype.ext (map_add _ (P : K[T;T⁻¹]) Q)
  map_smul' r P := Subtype.ext <| LaurentPolynomial.ext fun a => by simp

include hN hφ in
/-- When the charts cover, sections commute with base change. -/
theorem Covers.isBaseChange_chartSectionsMap [Module.Free R N] (h : Covers φ N 0)
    (hφ' : ∀ P ∈ laurentCoeffs N', φ' P ∈ laurentCoeffs N') :
    IsBaseChange S (chartSectionsMap (φ := φ) (φ' := φ') hι hcomm) :=
  (IsBaseChange.iff_of_equiv_comm (kerCechEquiv (hφ := hφ)) (kerCechEquiv (hφ := hφ'))
    (LinearMap.ext fun x => Subtype.ext (map_laurentOfCoeffs hι 0 x.1).symm)).1
    (IsBaseChange.ker_of_surjective (IsBaseChange.finsuppPow (ι := ℕ) hN)
      (IsBaseChange.finsuppPow (ι := ℕ) hN) (cech_mapRange hι hcomm 0) h.surjective_cech_zero)

end BaseChange

/-- Over the integers, charts that cover at some bound and, modulo every prime, at `0`, cover
at `0`. -/
theorem covers_zero_of_forall_prime {K : Type*} [CommRing K] {N : Submodule ℤ K}
    [Module.Finite ℤ N] {φ : K[T;T⁻¹] →ₗ[ℤ] K[T;T⁻¹]}
    (hφ : ∀ P ∈ laurentCoeffs N, φ P ∈ laurentCoeffs N) {D : ℤ} (hD : Covers φ N D)
    (h : ∀ (p : ℕ) [Fact p.Prime], Surjective ((cech φ N hφ 1).baseChange (ZMod p))) :
    Covers φ N 0 :=
  let ⟨_, hT, hfT⟩ := exists_fg_sup_range_cech (hφ := hφ) hD
  covers_zero_iff.2 (IsBaseChange.surjective_of_forall_prime _ hT hfT h)

end Canon

end
