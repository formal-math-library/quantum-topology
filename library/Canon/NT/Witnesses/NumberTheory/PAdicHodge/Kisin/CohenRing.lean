import Canon.NumberTheory.PAdicHodge.Kisin.CohenRing
import Canon.NumberTheory.PAdicHodge.Kisin.CohenRing.Sanity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Domain

noncomputable section

namespace NT.Witnesses.NumberTheory.PAdicHodge.Kisin.CohenRing

/-- `3` is prime. -/
instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The roots `π₀ = 3`, `πₙ₊₁ = ` a chosen cube root of `πₙ` in `AlgebraicClosure ℚ₃`. -/
def rootsThree : ℕ → AlgebraicClosure ℚ_[3]
  | 0 => algebraMap ℚ_[3] _ 3
  | n + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (rootsThree n) (by norm_num : 0 < 3))

/-- Instance: the compatible system `(3^{1/3ⁿ})ₙ` of `3`-power roots of `π = 3 ∈ ℚ₃` in `ℚ̄₃`,
giving `K_∞ = ℚ₃(3^{1/3^∞})`.
Catalogue: nt-def-k-and-gk-attached-to-a-compatible-system-of-p-power-roots-of. -/
def powRootsThree : CompatiblePowRoots 3 (3 : ℚ_[3]) (AlgebraicClosure ℚ_[3]) where
  root := rootsThree
  root_zero := rfl
  root_succ_pow n := Classical.choose_spec
    (IsAlgClosed.exists_pow_nat_eq (rootsThree n) (by norm_num : 0 < 3))

/-- The roots are nonzero (so the system is not the degenerate one of `π = 0`). -/
theorem powRootsThree_root_ne_zero (n : ℕ) : powRootsThree.root n ≠ 0 := by
  induction n with
  | zero =>
    change algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3]) 3 ≠ 0
    exact (map_ne_zero _).2 (by norm_num)
  | succ n ih =>
    intro h
    apply ih
    rw [← powRootsThree.root_succ_pow n, h, zero_pow (by norm_num)]

section ToWitt

variable {p : ℕ} [Fact p.Prime]

open PowerSeries

/-- Evaluating the truncation `f_{<n}` at a nilpotent `y` (`y ^ n = 0`) ignores terms of degree
`≥ n` of a polynomial. -/
theorem eval₂_trunc_coe {A S : Type*} [CommRing A] [CommRing S] (c : A →+* S) {y : S} {n : ℕ}
    (hy : y ^ n = 0) (P : Polynomial A) :
    (trunc n (P : PowerSeries A)).eval₂ c y = P.eval₂ c y := by
  obtain ⟨Q, hQ⟩ : Polynomial.X ^ n ∣ P - trunc n (P : PowerSeries A) :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => by
      rw [Polynomial.coeff_sub, coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  have h : (P - trunc n (P : PowerSeries A)).eval₂ c y = 0 := by
    rw [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, hy, zero_mul]
  rw [Polynomial.eval₂_sub, sub_eq_zero] at h
  exact h.symm

/-- `f ↦ f_{<n+1}(y)` for `y ^ (n+1) = 0`, a ring map. -/
def truncEval {A S : Type*} [CommRing A] [CommRing S] (c : A →+* S) (y : S) (n : ℕ)
    (hy : y ^ (n + 1) = 0) : PowerSeries A →+* S where
  toFun f := (trunc (n + 1) f).eval₂ c y
  map_one' := by rw [trunc_one, Polynomial.eval₂_one]
  map_mul' f g := by
    rw [← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, eval₂_trunc_coe c hy, Polynomial.eval₂_mul]
  map_zero' := by rw [map_zero, Polynomial.eval₂_zero]
  map_add' f g := by rw [map_add, Polynomial.eval₂_add]

theorem truncEval_coe {A S : Type*} [CommRing A] [CommRing S] (c : A →+* S) (y : S) (n : ℕ)
    (hy : y ^ (n + 1) = 0) (P : Polynomial A) : truncEval c y n hy P = P.eval₂ c y :=
  eval₂_trunc_coe c hy P

variable (p) (k : Type) [CommRing k]

/-- `k[[t]] / t^{N+1}`. -/
abbrev TruncPS (N : ℕ) : Type := PowerSeries k ⧸ Ideal.span {(X : PowerSeries k) ^ (N + 1)}

/-- The projection `k[[t]] → k[[t]] / t^{N+1}`. -/
abbrev truncProj (N : ℕ) : PowerSeries k →+* TruncPS k N := Ideal.Quotient.mk _

theorem teichmuller_truncProj_X_pow (N : ℕ) :
    WittVector.teichmuller p (truncProj k N X) ^ (N + 1) = 0 := by
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
    WittVector.teichmuller_zero]

/-- The truncated map `𝔖 → W(k[[t]] / t^{N+1})`, `Σ aₙ uⁿ ↦ Σ_{n ≤ N} W(ι)(aₙ) [t]ⁿ`. -/
def psiTrunc (N : ℕ) : BreuilKisinRing p k →+* WittVector p (TruncPS k N) :=
  truncEval (WittVector.map ((truncProj k N).comp C)) (WittVector.teichmuller p (truncProj k N X)) N
    (teichmuller_truncProj_X_pow p k N)

/-- `k[[t]] / t^{N+1} → k[[t]] / t^{M+1}` for `M ≤ N`. -/
def truncFactor {M N : ℕ} (h : M ≤ N) : TruncPS k N →+* TruncPS k M :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (by omega)))

theorem truncFactor_comp {M N : ℕ} (h : M ≤ N) :
    (truncFactor k h).comp (truncProj k N) = truncProj k M :=
  Ideal.Quotient.factor_comp_mk _

theorem map_wittVector_map {A B C' : Type*} [CommRing A] [CommRing B] [CommRing C']
    (f : A →+* B) (g : B →+* C') (x : WittVector p A) :
    WittVector.map g (WittVector.map f x) = WittVector.map (g.comp f) x := by
  ext n; simp [WittVector.map_coeff]

theorem psiTrunc_compat {M N : ℕ} (h : M ≤ N) (f : BreuilKisinRing p k) :
    WittVector.map (truncFactor k h) (psiTrunc p k N f) = psiTrunc p k M f := by
  simp only [psiTrunc, truncEval, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Polynomial.hom_eval₂, WittVector.map_teichmuller, ← RingHom.comp_apply (truncFactor k h),
    truncFactor_comp]
  have hc : (WittVector.map (p := p) (truncFactor k h)).comp
      (WittVector.map ((truncProj k N).comp (C (R := k)))) =
      WittVector.map ((truncProj k M).comp (C (R := k))) := by
    ext x : 1
    rw [RingHom.comp_apply, map_wittVector_map, ← RingHom.comp_assoc, truncFactor_comp]
  rw [hc, ← eval₂_trunc_coe _ (teichmuller_truncProj_X_pow p k M),
    trunc_trunc_of_le f (by omega : M + 1 ≤ N + 1)]

/-- The `d`-th coefficient of an element of `k[[t]] / t^{d+1}` (of any representative). -/
def truncCoeff (d : ℕ) (z : TruncPS k d) : k :=
  coeff d (Function.surjInv Ideal.Quotient.mk_surjective z)

theorem coeff_eq_of_truncProj_eq {N : ℕ} {a b : PowerSeries k}
    (h : truncProj k N a = truncProj k N b)
    {d : ℕ} (hd : d ≤ N) : coeff d a = coeff d b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  rw [← sub_eq_zero, ← map_sub]
  exact X_pow_dvd_iff.1 h d (by omega)

theorem truncProj_eq_of_coeff_eq {N : ℕ} {a b : PowerSeries k}
    (h : ∀ d ≤ N, coeff d a = coeff d b) : truncProj k N a = truncProj k N b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact X_pow_dvd_iff.2 fun d hd => by rw [map_sub, h d (by omega), sub_self]

theorem truncCoeff_truncProj (d : ℕ) (a : PowerSeries k) :
    truncCoeff k d (truncProj k d a) = coeff d a :=
  coeff_eq_of_truncProj_eq k (Function.surjInv_eq Ideal.Quotient.mk_surjective _) le_rfl

/-- `W(k[[t]]) → W(k[[t]] / t^{N+1})` for all `N` is jointly injective. -/
theorem wittVector_ext_truncProj {a b : WittVector p (PowerSeries k)}
    (h : ∀ N, WittVector.map (truncProj k N) a = WittVector.map (truncProj k N) b) : a = b := by
  ext i d
  have := congrArg (fun w => WittVector.coeff w i) (h d)
  simp only [WittVector.map_coeff] at this
  exact coeff_eq_of_truncProj_eq k this le_rfl

/-- The limit of the `psiTrunc`: coordinate `i` has `d`-th coefficient that of `psiTrunc d`. -/
def psiFun (f : BreuilKisinRing p k) : WittVector p (PowerSeries k) :=
  WittVector.mk p fun i => PowerSeries.mk fun d => truncCoeff k d ((psiTrunc p k d f).coeff i)

theorem map_truncProj_psiFun (N : ℕ) (f : BreuilKisinRing p k) :
    WittVector.map (truncProj k N) (psiFun p k f) = psiTrunc p k N f := by
  ext i
  rw [WittVector.map_coeff]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((psiTrunc p k N f).coeff i)
  rw [← hr]
  refine truncProj_eq_of_coeff_eq k fun d hd => ?_
  simp only [psiFun, WittVector.coeff_mk, coeff_mk]
  rw [← psiTrunc_compat p k hd f, WittVector.map_coeff, ← hr]
  change truncCoeff k d ((truncFactor k hd).comp (truncProj k N) r) = _
  rw [truncFactor_comp, truncCoeff_truncProj]

/-- The map `𝔖 = W(k)[[u]] → W(k[[t]])`, `Σ aₙ uⁿ ↦ Σ W(ι)(aₙ) [t]ⁿ`. -/
def psi : BreuilKisinRing p k →+* WittVector p (PowerSeries k) where
  toFun := psiFun p k
  map_one' := wittVector_ext_truncProj p k fun N => by rw [map_truncProj_psiFun, map_one, map_one]
  map_mul' f g := wittVector_ext_truncProj p k fun N => by
    rw [map_mul, map_truncProj_psiFun, map_truncProj_psiFun, map_truncProj_psiFun, map_mul]
  map_zero' := wittVector_ext_truncProj p k fun N => by
    rw [map_truncProj_psiFun, map_zero, map_zero]
  map_add' f g := wittVector_ext_truncProj p k fun N => by
    rw [map_add, map_truncProj_psiFun, map_truncProj_psiFun, map_truncProj_psiFun, map_add]

theorem map_truncProj_psi (N : ℕ) (f : BreuilKisinRing p k) :
    WittVector.map (truncProj k N) (psi p k f) = psiTrunc p k N f :=
  map_truncProj_psiFun p k N f

theorem psi_X : psi p k X = WittVector.teichmuller p (X : PowerSeries k) :=
  wittVector_ext_truncProj p k fun N => by
    rw [map_truncProj_psi, WittVector.map_teichmuller, psiTrunc,
      ← Polynomial.coe_X (R := WittVector p k), truncEval_coe, Polynomial.eval₂_X]

/-- The map `𝔖 → W(k[[t]])`, `u ↦ [t]`, as a `ToWittTilt` along `ι = C : k → k[[t]]`, `x = t`. -/
def toWittTiltPS : BreuilKisinRing.ToWittTilt p k (C (R := k)) (X : PowerSeries k) where
  toRingHom := psi p k
  map_C a := wittVector_ext_truncProj p k fun N => by
    rw [map_truncProj_psi, map_wittVector_map, psiTrunc, ← Polynomial.coe_C (R := WittVector p k),
      truncEval_coe, Polynomial.eval₂_C]
  map_X := psi_X p k
  sub_trunc_mem f N := by
    obtain ⟨g, hg⟩ : (X : BreuilKisinRing p k) ^ N ∣ f - trunc N f :=
      X_pow_dvd_iff.2 fun d hd => by
        rw [map_sub, Polynomial.coeff_coe, coeff_trunc, if_pos hd, sub_self]
    rw [← map_sub, hg, map_mul, map_pow, psi_X]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end ToWitt

/-- Instance: the map (11.1.1) `𝔖 = W(𝔽₃)[[u]] → W(𝔽₃[[t]])`, `Σ aₙ uⁿ ↦ Σ W(ι)(aₙ) [t]ⁿ`, along
`ι = C : 𝔽₃ → 𝔽₃[[t]]` with `x = t` (non-nilpotent), the reduction `𝔖 / 3 = 𝔽₃[[u]]` in the role of
`R`: the map `𝔖 → W(𝔖 / 3)` of the Frobenius lift `u ↦ u³`.
Catalogue: nt-con-the-map-s-w-r-sending-u-to-and-its-extension-to-s-1-u. -/
def toWittTiltPowerSeries :
    BreuilKisinRing.ToWittTilt 3 (ZMod 3) (PowerSeries.C (R := ZMod 3)) PowerSeries.X :=
  toWittTiltPS 3 (ZMod 3)

section Embedding

local notation "𝕎" => WittVector 3

/-- The separable closure `E^s = 𝔽̄₃` of `E = 𝔽₃`. -/
abbrev Es3 : Type := AlgebraicClosure (ZMod 3)

/-- The ambient field `L = Frac W(𝔽̄₃)`. -/
abbrev L3 : Type := FractionRing (𝕎 Es3)

/-- Transport of the Cohen ring property along a ring isomorphism `O ≃ O'`. -/
theorem isCohenRing_of_ringEquiv {O O' E : Type*} [CommRing O] [CommRing O'] [Field E]
    [Algebra O E] (e : O ≃+* O') (h : IsCohenRing 3 O E) :
    letI := ((algebraMap O E).comp e.symm.toRingHom).toAlgebra
    IsCohenRing 3 O' E := by
  let _ := ((algebraMap O E).comp e.symm.toRingHom).toAlgebra
  have hspan : (Ideal.span {((3 : ℕ) : O)}).map e = Ideal.span {((3 : ℕ) : O')} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  refine ⟨h.surjective_algebraMap.comp e.symm.surjective, ?_, ?_, ?_, h.charP⟩
  · change RingHom.ker ((algebraMap O E).comp e.symm.toRingHom) = _
    rw [← RingHom.comap_ker, h.ker_algebraMap]
    exact (Ideal.comap_symm e).trans hspan
  · rw [← hspan]
    exact (IsAdicComplete.congr_ringEquiv _ e).2 h.isAdicComplete
  · intro x y hxy
    have h1 : ((3 : ℕ) : O) • e.symm x = ((3 : ℕ) : O) • e.symm y := by
      have := congrArg e.symm hxy
      simpa only [smul_eq_mul, map_mul, map_natCast] using this
    simpa using congrArg e (h.isSMulRegular h1)

/-- For `K` perfect of characteristic `3`, `W(K)` with `x ↦ x_0` is a Cohen ring of `K`. -/
theorem wittVector_isCohenRing (K : Type*) [Field K] [CharP K 3] [PerfectRing K 3] :
    letI := (WittVector.constantCoeff : 𝕎 K →+* K).toAlgebra
    IsCohenRing 3 (𝕎 K) K := by
  let _ := (WittVector.constantCoeff : 𝕎 K →+* K).toAlgebra
  exact
    { surjective_algebraMap := WittVector.constantCoeff_surjective 3
      ker_algebraMap := WittVector.ker_constantCoeff
      isAdicComplete := inferInstance
      isSMulRegular := fun x y h => by
        have h' : (x - y) * (3 : 𝕎 K) = 0 := by
          rw [sub_mul, mul_comm x, mul_comm y]
          exact sub_eq_zero.mpr (by simpa [smul_eq_mul] using h)
        exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ h')
      charP := inferInstance }

/-- The reduction `O_E = W(𝔽₃) → 𝔽₃`, `x ↦ x_0`. -/
instance algebraWittZMod : Algebra (𝕎 (ZMod 3)) (ZMod 3) :=
  (WittVector.constantCoeff : 𝕎 (ZMod 3) →+* ZMod 3).toAlgebra

/-- `j : W(𝔽₃) → W(𝔽̄₃)`. -/
def jThree : 𝕎 (ZMod 3) →+* 𝕎 Es3 := WittVector.map (algebraMap (ZMod 3) Es3)

/-- `W(𝔽₃) → L`, through `j`. -/
instance algebraWittL3 : Algebra (𝕎 (ZMod 3)) L3 :=
  ((algebraMap (𝕎 Es3) L3).comp jThree).toAlgebra

/-- The embedding `W(F) → L` of an intermediate field `F` of `𝔽̄₃/𝔽₃`. -/
def wittIncl (F : IntermediateField (ZMod 3) Es3) : 𝕎 F →+* L3 :=
  (algebraMap (𝕎 Es3) L3).comp (WittVector.map (algebraMap F Es3))

theorem wittIncl_injective (F : IntermediateField (ZMod 3) Es3) :
    Function.Injective (wittIncl F) :=
  (IsFractionRing.injective (𝕎 Es3) L3).comp
    (WittVector.map_injective _ (algebraMap F Es3).injective)

/-- The ring `O_F ⊆ L`: the image of `W(F)`. -/
def cohenLift (F : IntermediateField (ZMod 3) Es3) : Subalgebra (𝕎 (ZMod 3)) L3 :=
  { (wittIncl F).range with
    algebraMap_mem' := fun x => ⟨WittVector.map (algebraMap (ZMod 3) F) x, by
      simp only [wittIncl, RingHom.comp_apply, map_wittVector_map]
      rfl⟩ }

theorem wittIncl_mem (F : IntermediateField (ZMod 3) Es3) (x : 𝕎 F) :
    wittIncl F x ∈ cohenLift F :=
  ⟨x, rfl⟩

/-- `W(F) ≃ O_F`. -/
def cohenLiftEquiv (F : IntermediateField (ZMod 3) Es3) : 𝕎 F ≃+* cohenLift F :=
  RingEquiv.ofBijective ((wittIncl F).codRestrict (cohenLift F) (wittIncl_mem F))
    ⟨fun _ _ h => wittIncl_injective F (congrArg Subtype.val h),
      fun ⟨_, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩⟩

theorem cohenLiftEquiv_apply (F : IntermediateField (ZMod 3) Es3) (x : 𝕎 F) :
    (cohenLiftEquiv F x : L3) = wittIncl F x := rfl

/-- The reduction `O_F → F`, `x ↦ x_0` on `W(F)`. -/
def cohenReduction (F : IntermediateField (ZMod 3) Es3) : cohenLift F →+* F :=
  (WittVector.constantCoeff : 𝕎 F →+* F).comp (cohenLiftEquiv F).symm.toRingHom

theorem cohenReduction_equiv (F : IntermediateField (ZMod 3) Es3) (x : 𝕎 F) :
    cohenReduction F (cohenLiftEquiv F x) = x.coeff 0 := by
  simp [cohenReduction, WittVector.constantCoeff]

theorem cohenLift_mono : Monotone cohenLift := by
  intro F F' h y hy
  obtain ⟨x, rfl⟩ := hy
  refine ⟨WittVector.map (IntermediateField.inclusion h).toRingHom x, ?_⟩
  simp only [wittIncl, RingHom.comp_apply, map_wittVector_map]
  rfl

/-- The unramified Cohen lifts `O_F = W(F) ⊆ Frac W(𝔽̄₃)` of the intermediate fields `F` of
`𝔽̄₃/𝔽₃`, over `O_E = W(𝔽₃) = ℤ₃`, with reductions `x ↦ x_0`. -/
def cohenLiftsThree : UnramifiedCohenLifts 3 (𝕎 (ZMod 3)) (ZMod 3) Es3 L3 where
  isCohenRing_base := wittVector_isCohenRing (ZMod 3)
  ring := cohenLift
  reduction := cohenReduction
  isCohenRing F _ _ := by
    have : Finite F := Module.finite_of_finite (ZMod 3)
    have : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
    let _ : Algebra (𝕎 F) F := (WittVector.constantCoeff : 𝕎 F →+* F).toAlgebra
    exact isCohenRing_of_ringEquiv (cohenLiftEquiv F) (wittVector_isCohenRing F)
  monotone := cohenLift_mono
  reduction_inclusion {F F'} h x := by
    obtain ⟨w, rfl⟩ := (cohenLiftEquiv F).surjective x
    have hx : (⟨(cohenLiftEquiv F w : L3), cohenLift_mono h (cohenLiftEquiv F w).2⟩ :
        cohenLift F') =
        cohenLiftEquiv F' (WittVector.map (IntermediateField.inclusion h).toRingHom w) := by
      apply Subtype.ext
      simp only [cohenLiftEquiv_apply, wittIncl, RingHom.comp_apply, map_wittVector_map]
      rfl
    rw [hx, cohenReduction_equiv, cohenReduction_equiv, WittVector.map_coeff]
    rfl
  reduction_algebraMap F x := by
    have hx : algebraMap (𝕎 (ZMod 3)) (cohenLift F) x =
        cohenLiftEquiv F (WittVector.map (algebraMap (ZMod 3) F) x) := by
      apply Subtype.ext
      simp only [cohenLiftEquiv_apply, wittIncl, RingHom.comp_apply, map_wittVector_map]
      rfl
    rw [hx, cohenReduction_equiv, WittVector.map_coeff]
    rfl

/-- `W(𝔽̄₃) ⊆ L` as a `W(𝔽₃)`-subalgebra. -/
def wittRange : Subalgebra (𝕎 (ZMod 3)) L3 :=
  { (algebraMap (𝕎 Es3) L3).range with
    algebraMap_mem' := fun x => ⟨jThree x, rfl⟩ }

/-- `W(𝔽̄₃) ≃ W(𝔽̄₃) ⊆ L`. -/
def wittRangeEquiv : 𝕎 Es3 ≃+* wittRange :=
  RingEquiv.ofBijective ((algebraMap (𝕎 Es3) L3).codRestrict wittRange fun x => ⟨x, rfl⟩)
    ⟨fun _ _ h => IsFractionRing.injective (𝕎 Es3) L3 (congrArg Subtype.val h),
      fun ⟨_, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩⟩

theorem intMaxUnramified_le_wittRange : cohenLiftsThree.intMaxUnramified ≤ wittRange :=
  iSup_le fun F => iSup_le fun _ => iSup_le fun _ => by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩

/-- The ring map `ℤ₃^un → W(𝔽̄₃)`, inverse to `W(𝔽̄₃) → L` on `ℤ₃^un`. -/
def embedThree : cohenLiftsThree.intMaxUnramified →+* 𝕎 Es3 :=
  wittRangeEquiv.symm.toRingHom.comp (Subalgebra.inclusion intMaxUnramified_le_wittRange).toRingHom

theorem algebraMap_embedThree (y : cohenLiftsThree.intMaxUnramified) :
    algebraMap (𝕎 Es3) L3 (embedThree y) = y := by
  have := congrArg Subtype.val (wittRangeEquiv.apply_symm_apply
    (Subalgebra.inclusion intMaxUnramified_le_wittRange y))
  exact this

/-- Instance: `ĵ : ℤ₃^un = ⋃_F W(F) ↪ W(𝔽̄₃)` (`F` finite over `𝔽₃`), over `j = W(𝔽₃ → 𝔽̄₃)` on
`O_E = W(𝔽₃) = ℤ₃`, reducing to `ιs = id : 𝔽̄₃ → 𝔽̄₃`: the lift of `E^sep ↪ F` for the perfect
`E = 𝔽₃`, with `F = 𝔽̄₃`.
Catalogue: nt-con-the-lift-oeun-w-frac-r-of-j. -/
def wittEmbeddingThree :
    cohenLiftsThree.WittEmbedding jThree (RingHom.id Es3) where
  toRingHom := embedThree
  algebraMap_toRingHom := algebraMap_embedThree
  toRingHom_algebraMap a := IsFractionRing.injective (𝕎 Es3) L3 (by
    rw [algebraMap_embedThree]
    rfl)
  constantCoeff_toRingHom F' y hy := by
    have ⟨w, hw⟩ := hy
    have h1 : embedThree y = WittVector.map (algebraMap F' Es3) w :=
      IsFractionRing.injective (𝕎 Es3) L3 (by rw [algebraMap_embedThree]; exact hw.symm)
    have h2 : (⟨y, hy⟩ : cohenLift F') = cohenLiftEquiv F' w := Subtype.ext hw.symm
    change WittVector.constantCoeff (embedThree y) =
      (cohenReduction F' ⟨y, _⟩ : Es3)
    rw [h1, h2, cohenReduction_equiv, WittVector.constantCoeff_apply, WittVector.map_coeff]
    rfl

end Embedding

section PhiModule

/-- `O_E = (W(𝔽₃)[[u]][1/u])^∧_{(3)}`. -/
abbrev OE3 : Type := BreuilKisinRing.CohenRing 3 (ZMod 3)

/-- `φ_{O_E}` on `O_E = (W(𝔽₃)[[u]][1/u])^∧_{(3)}`. -/
abbrev frobOE3 : OE3 →+* OE3 := BreuilKisinRing.CohenRing.frobenius 3 (ZMod 3)

/-- Instance: the unit φ-module `(O_E, φ_{O_E})` over `O_E = (W(𝔽₃)[[u]][1/u])^∧_{(3)}`: `O_E` as a
free module of rank one over itself with its Frobenius `φ_{O_E}` (`u ↦ u³`), a `φ_{O_E}`-semilinear
endomorphism; an object of `PhiModuleCat O_E φ_{O_E}`, the target category of `D*_{O_E}`.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
def phiOE : PhiModuleCat.{0, 0} OE3 frobOE3 where
  carrier := OE3
  phi := frobOE3.toSemilinearMap

/-- The Frobenius of `phiOE` sends `u` to `u³` (it is not the identity
endomorphism). -/
theorem phiOE_phi_u :
    phiOE.phi (AdicCompletion.of _ _
      (algebraMap _ _ (PowerSeries.X : BreuilKisinRing 3 (ZMod 3)))) =
      AdicCompletion.of _ _ (algebraMap _ _ (PowerSeries.X : BreuilKisinRing 3 (ZMod 3)) ^ 3) := by
  change BreuilKisinRing.CohenRing.frobenius 3 (ZMod 3) _ = _
  rw [BreuilKisinRing.CohenRing.frobenius_of, BreuilKisinRing.awayFrobenius_X]

end PhiModule

end NT.Witnesses.NumberTheory.PAdicHodge.Kisin.CohenRing
