import Canon.Lemmas.ComplementaryLemmas.DieudonneManin.BaseChange
import Canon.Lemmas.ComplementaryLemmas.Isocrystal.UnitTwist
import Canon.NumberTheory.PAdicHodge.Isocrystal
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Cardinality

set_option backward.isDefEq.respectTransparency.types false

open Module WittVector IsDedekindDomain
open scoped Isocrystal TensorProduct

noncomputable section

namespace IsocrystalSanity

variable (p : ℕ) [Fact p.Prime]

section Helpers

variable (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

lemma val_p : (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)
    (p : K(p, k)) = WithZero.exp (-1 : ℤ) := by
  rw [show (p : K(p, k)) = algebraMap (WittVector p k) K(p, k) (p : WittVector p k) from
    (map_natCast _ _).symm, HeightOneSpectrum.valuation_of_algebraMap]
  exact (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).intValuation_singleton
    (WittVector.irreducible p).ne_zero
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (WittVector.irreducible p))

lemma val_p_zpow (n : ℤ) : (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation
    K(p, k) ((p : K(p, k)) ^ n) = WithZero.exp (-n) := by
  rw [map_zpow₀, val_p, ← WithZero.exp_zsmul]
  congr 1
  simp

lemma p_ne_one : (p : K(p, k)) ≠ 1 := fun h => by
  have h1 := val_p p k
  rw [h, map_one] at h1
  exact absurd (WithZero.exp_eq_one.1 h1.symm) (by norm_num)

/-- The vector `1` of the standard one-dimensional isocrystal. -/
def oneVec (m : ℤ) : StandardOneDimIsocrystal p k m := (1 : K(p, k))

omit [CharP k p] [PerfectRing k p] in
lemma eq_smul_oneVec (m : ℤ) (x : StandardOneDimIsocrystal p k m) :
    x = (show K(p, k) from x) • oneVec p k m :=
  (mul_one (show K(p, k) from x)).symm

lemma phi_symm (y : K(p, k)) : φ(p, k) ((FractionRing.frobenius p k).symm y) = y :=
  (FractionRing.frobenius p k).apply_symm_apply y

lemma symm_phi (y : K(p, k)) : (FractionRing.frobenius p k).symm (φ(p, k) y) = y :=
  (FractionRing.frobenius p k).symm_apply_apply y

/-- `φ(x)_i = p^{w i} σ(x_i)` on `K₀^ι`. -/
def diagFrob (ι : Type) (w : ι → ℤ) : (ι → K(p, k)) ≃ᶠˡ[p, k] (ι → K(p, k)) where
  toFun x i := (p : K(p, k)) ^ w i * φ(p, k) (x i)
  invFun x i := (FractionRing.frobenius p k).symm ((p : K(p, k)) ^ (-w i) * x i)
  map_add' x y := by ext i; simp only [Pi.add_apply, map_add, mul_add]
  map_smul' c x := by ext i; simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
  left_inv x := by
    ext i
    simp only
    rw [← mul_assoc, ← zpow_add₀ (FractionRing.p_nonzero p k), neg_add_cancel, zpow_zero,
      one_mul, symm_phi]
  right_inv x := by
    ext i
    simp only
    rw [phi_symm, ← mul_assoc, ← zpow_add₀ (FractionRing.p_nonzero p k), add_neg_cancel,
      zpow_zero, one_mul]

/-- `K₀^ι` with the diagonal Frobenius of slopes `w`. -/
def Diag (ι : Type) (_w : ι → ℤ) : Type _ := ι → K(p, k)

instance (ι : Type) (w : ι → ℤ) : AddCommGroup (Diag p k ι w) :=
  inferInstanceAs (AddCommGroup (ι → K(p, k)))

instance (ι : Type) (w : ι → ℤ) : Isocrystal p k (Diag p k ι w) where
  toModule := inferInstanceAs (Module K(p, k) (ι → K(p, k)))
  frob := diagFrob p k ι w

instance (ι : Type) [Finite ι] (w : ι → ℤ) : FiniteDimensional K(p, k) (Diag p k ι w) :=
  inferInstanceAs (FiniteDimensional K(p, k) (ι → K(p, k)))

instance (m : ℤ) : FiniteDimensional K(p, k) (StandardOneDimIsocrystal p k m) :=
  Module.Finite.self K(p, k)

end Helpers

lemma frob_zmod (x : K(p, ZMod p)) : φ(p, ZMod p) x = x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p (ZMod p)) x
  have h : ∀ c : WittVector p (ZMod p),
      φ(p, ZMod p) (algebraMap (WittVector p (ZMod p)) K(p, ZMod p) c) =
        algebraMap (WittVector p (ZMod p)) K(p, ZMod p) c := fun c => by
    change FractionRing.frobenius p (ZMod p) _ = _
    rw [FractionRing.frobenius, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg _ (WittVector.frobenius_zmodp (p := p) c)
  rw [map_div₀, h, h]

lemma frob_std (m : ℤ) (x : StandardOneDimIsocrystal p (ZMod p) m) :
    Isocrystal.frobenius p (ZMod p) x = (p : K(p, ZMod p)) ^ m • x := by
  rw [StandardOneDimIsocrystal.frobenius_apply, frob_zmod]
  rfl

lemma iterate_std (m : ℤ) (n : ℕ) (x : StandardOneDimIsocrystal p (ZMod p) m) :
    (⇑(Isocrystal.frobenius p (ZMod p) (V := StandardOneDimIsocrystal p (ZMod p) m)))^[n] x =
      ((p : K(p, ZMod p)) ^ m) ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, frob_std, smul_smul, pow_succ']

/-- Over `𝔽_p`, `φ` is `K₀`-linear. -/
def frobLin (D : Type*) [AddCommGroup D] [Isocrystal p (ZMod p) D] :
    D →ₗ[K(p, ZMod p)] D where
  toFun := Isocrystal.frobenius p (ZMod p) (V := D)
  map_add' := map_add _
  map_smul' c x := by rw [map_smulₛₗ, frob_zmod]; rfl

lemma newtonNumber_eq_det (D : Type*) [AddCommGroup D] [Isocrystal p (ZMod p) D]
    [FiniteDimensional K(p, ZMod p) D] :
    Isocrystal.newtonNumber p (ZMod p) D =
      -WithZero.log ((IsDiscreteValuationRing.maximalIdeal (WittVector p (ZMod p))).valuation
        K(p, ZMod p) (LinearMap.det (frobLin p D))) := by
  have key : (Matrix.of fun i j ↦ (finBasis K(p, ZMod p) D).repr
      (Isocrystal.frobenius p (ZMod p) (V := D) (finBasis K(p, ZMod p) D j)) i) =
      LinearMap.toMatrix (finBasis K(p, ZMod p) D) (finBasis K(p, ZMod p) D) (frobLin p D) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rfl
  simp only [Isocrystal.newtonNumber, key, LinearMap.det_toMatrix]

/-- The filtration with a single jump at `h`: `Fil^i = V` for `i ≤ h`, `0` for `i > h`. -/
def jumpFil {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (h i : ℤ) : Submodule K V :=
  if i ≤ h then ⊤ else ⊥

lemma jumpFil_of_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {h i : ℤ}
    (hi : i ≤ h) : jumpFil (K := K) (V := V) h i = ⊤ := if_pos hi

lemma jumpFil_of_lt {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {h i : ℤ}
    (hi : h < i) : jumpFil (K := K) (V := V) h i = ⊥ := if_neg (not_le.2 hi)

/-- Hodge jumps `1, 2` on `ℚ²`: `Fil^i = ℚ²` (`i ≤ 1`), `ℚ (1, 0)` (`i = 2`), `0` (`i ≥ 3`). -/
def twoStepFil (i : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if i ≤ 1 then ⊤ else if i = 2 then ℚ ∙ ((1 : ℚ), (0 : ℚ)) else ⊥

lemma finrank_twoStepFil (i : ℤ) :
    finrank ℚ ↥(⊤ ⊓ twoStepFil i) = if i ≤ 1 then 2 else if i = 2 then 1 else 0 := by
  rw [top_inf_eq]
  by_cases h1 : i ≤ 1
  · rw [if_pos h1, show twoStepFil i = ⊤ from if_pos h1, finrank_top, Module.finrank_prod,
      Module.finrank_self]
  · by_cases h2 : i = 2
    · rw [if_neg h1, if_pos h2, show twoStepFil i = ℚ ∙ ((1 : ℚ), (0 : ℚ)) by
        simp [twoStepFil, h2]]
      exact finrank_span_singleton (by simp)
    · rw [if_neg h1, if_neg h2, show twoStepFil i = ⊥ by simp [twoStepFil, h1, h2], finrank_bot]

/-- In dimension `1` the monodromy of a `φ`-isocrystal vanishes: `N φ = p φ N` forces `N = 0` on
the standard isocrystal of slope `m` over `𝔽_p`. -/
theorem phiIsocrystal_monodromy_eq_zero_standard (m : ℤ)
    (P : PhiIsocrystal p (ZMod p) (StandardOneDimIsocrystal p (ZMod p) m)) : P.monodromy = 0 := by
  have key := P.monodromy_frobenius (oneVec p (ZMod p) m)
  rw [frob_std, frob_std, map_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at key
  have hc : P.monodromy (oneVec p (ZMod p) m) = 0 := by
    rcases smul_eq_zero.1 key with h | h
    · refine absurd ?_ (p_ne_one p (ZMod p))
      have h' : (p : K(p, ZMod p)) ^ m * (1 - p) = 0 := by rw [← h]; ring
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' (zpow_ne_zero _ (FractionRing.p_nonzero p (ZMod p)))
      · exact (sub_eq_zero.1 h'').symm
    · exact h
  refine LinearMap.ext fun x => ?_
  conv_lhs => rw [eq_smul_oneVec p (ZMod p) m x]
  rw [map_smul, hc, smul_zero, LinearMap.zero_apply]

/-- Non-instance: the infinite-dimensional isocrystal `K₀^ℕ` (slope `0` in each coordinate) carries
no `φ`-isocrystal structure. -/
theorem isEmpty_phiIsocrystal_infinite (k : Type*) [Field k] [CharP k p] [PerfectRing k p] :
    IsEmpty (PhiIsocrystal p k (Diag p k ℕ fun _ => 0)) := ⟨fun P => by
  have : FiniteDimensional K(p, k) (ℕ → K(p, k)) := P.finiteDimensional
  have : FiniteDimensional K(p, k) (ℕ →₀ K(p, k)) :=
    FiniteDimensional.of_injective (Finsupp.lcoeFun : (ℕ →₀ K(p, k)) →ₗ[K(p, k)] ℕ → K(p, k))
      DFunLike.coe_injective
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := K(p, k)) (ι := ℕ))
  exact not_finite ℕ⟩

section SlopePart

attribute [local instance] FractionRing.algebraAlgebraicClosure

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p] {D : Type*} [AddCommGroup D]
  [Isocrystal p k D]

lemma baseChangeFrobenius_iterate_tmul (n : ℕ) (c : K(p, AlgebraicClosure k)) (d : D) :
    (⇑(Isocrystal.baseChangeFrobenius p k D))^[n] (c ⊗ₜ[K(p, k)] d) =
      (⇑(φ(p, AlgebraicClosure k)))^[n] c ⊗ₜ[K(p, k)]
        (⇑(Isocrystal.frobenius p k (V := D)))^[n] d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    rfl

lemma zpow_smul_tmul (n : ℤ) (d : D) :
    (p : K(p, AlgebraicClosure k)) ^ n • (1 ⊗ₜ[K(p, k)] d) =
      (1 : K(p, AlgebraicClosure k)) ⊗ₜ[K(p, k)] ((p : K(p, k)) ^ n • d) := by
  rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, smul_eq_mul, Algebra.smul_def, map_zpow₀,
    map_natCast]

/-- A vector `d` with `φ^s d = p^r d` lies in the part of slope `r/s`, over every perfect field. -/
theorem mem_slopePart {α : ℚ} {d : D}
    (hd : (⇑(Isocrystal.frobenius p k (V := D)))^[α.den] d = (p : K(p, k)) ^ α.num • d) :
    d ∈ Isocrystal.slopePart p k D α := by
  refine Submodule.subset_span ?_
  change (⇑(Isocrystal.baseChangeFrobenius p k D))^[α.den] (1 ⊗ₜ[K(p, k)] d) =
    (p : K(p, AlgebraicClosure k)) ^ α.num • (1 ⊗ₜ[K(p, k)] d)
  rw [baseChangeFrobenius_iterate_tmul, hd, iterate_map_one, zpow_smul_tmul]

lemma tmul_one_injective :
    Function.Injective fun d : D => (1 : K(p, AlgebraicClosure k)) ⊗ₜ[K(p, k)] d :=
  Module.Flat.tensorProduct_mk_injective (R := K(p, k)) (S := K(p, AlgebraicClosure k)) (M := D)

/-- Over an algebraically closed field the part of slope `r/s` is generated by the vectors `d` with
`φ^s d = p^r d`. -/
theorem slopePart_eq_span [IsAlgClosed k] (α : ℚ) : Isocrystal.slopePart p k D α =
    Submodule.span K(p, k)
      {d | (⇑(Isocrystal.frobenius p k (V := D)))^[α.den] d = (p : K(p, k)) ^ α.num • d} := by
  have hι : Function.Surjective (algebraMap K(p, k) K(p, AlgebraicClosure k)) := by
    intro x
    obtain ⟨a, b, -, rfl⟩ :=
      IsFractionRing.div_surjective (A := WittVector p (AlgebraicClosure k)) x
    have hW := WittVector.map_surjective (p := p) (algebraMap k (AlgebraicClosure k))
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := hW a, hW b
    exact ⟨algebraMap _ _ a / algebraMap _ _ b, by
      rw [map_div₀, ComplementaryLemmas.algebraMap_algebraMap, ComplementaryLemmas.algebraMap_algebraMap]⟩
  have hg : ∀ x : K(p, AlgebraicClosure k) ⊗[K(p, k)] D, ∃ d : D, 1 ⊗ₜ[K(p, k)] d = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
    | tmul c d =>
      obtain ⟨a, rfl⟩ := hι c
      exact ⟨a • d, by rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]⟩
    | add x y hx hy =>
      obtain ⟨⟨d, rfl⟩, e, rfl⟩ := hx, hy
      exact ⟨d + e, TensorProduct.tmul_add _ _ _⟩
  refine le_antisymm (fun d hd => ?_) (Submodule.span_le.2 fun d hd => mem_slopePart p hd)
  suffices ∀ x ∈ Submodule.span K(p, AlgebraicClosure k)
      {x | (⇑(Isocrystal.baseChangeFrobenius p k D))^[α.den] x =
        (p : K(p, AlgebraicClosure k)) ^ α.num • x}, ∀ d : D, 1 ⊗ₜ[K(p, k)] d = x →
      d ∈ Submodule.span K(p, k)
        {d | (⇑(Isocrystal.frobenius p k (V := D)))^[α.den] d = (p : K(p, k)) ^ α.num • d} from
    this _ hd d rfl
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rintro d rfl
    refine Submodule.subset_span (tmul_one_injective (k := k) p ?_)
    change (⇑(Isocrystal.baseChangeFrobenius p k D))^[α.den] (1 ⊗ₜ[K(p, k)] d) =
      (p : K(p, AlgebraicClosure k)) ^ α.num • (1 ⊗ₜ[K(p, k)] d) at hx
    rwa [baseChangeFrobenius_iterate_tmul, iterate_map_one, zpow_smul_tmul] at hx
  | zero =>
    intro d hd
    rw [tmul_one_injective p (hd.trans (TensorProduct.tmul_zero D _).symm)]
    exact zero_mem _
  | add x y _ _ hx hy =>
    intro d hd
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hg x, hg y
    rw [tmul_one_injective p (hd.trans ((congrArg₂ _ ha.symm hb.symm).trans
      (TensorProduct.tmul_add _ _ _).symm))]
    exact add_mem (hx a ha) (hy b hb)
  | smul c x _ hx =>
    intro d hd
    obtain ⟨⟨a, ha⟩, b, rfl⟩ := hg x, hι c
    have hd' : 1 ⊗ₜ[K(p, k)] d = (1 : K(p, AlgebraicClosure k)) ⊗ₜ[K(p, k)] (b • a) := by
      rw [hd, ← ha, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
        Algebra.smul_def]
    rw [tmul_one_injective p hd']
    exact Submodule.smul_mem _ _ (hx a ha)

/-- Slope decomposition (Dieudonné–Manin): over every perfect field a finite-dimensional isocrystal
is the direct sum of its parts `D_α`. -/
theorem slopePart_isInternal [FiniteDimensional K(p, k) D] :
    DirectSum.IsInternal (Isocrystal.slopePart p k D) :=
  ComplementaryLemmas.isInternal_slope_baseChange D fun _ _ => Iff.rfl

/-- The standard isocrystal of slope `m` is its own slope-`m` part: `D_m = D` (`φ 1 = p^m · 1`). -/
theorem slopePart_standard_self (k : Type*) [Field k] [CharP k p] [PerfectRing k p] (m : ℤ) :
    Isocrystal.slopePart p k (StandardOneDimIsocrystal p k m) m = ⊤ := by
  have h1 : oneVec p k m ∈ Isocrystal.slopePart p k (StandardOneDimIsocrystal p k m) m := by
    refine mem_slopePart p ?_
    rw [Rat.den_intCast, Rat.num_intCast, Function.iterate_one,
      StandardOneDimIsocrystal.frobenius_apply, oneVec, map_one]
    rfl
  refine Submodule.eq_top_iff'.2 fun x => ?_
  rw [eq_smul_oneVec p k m x]
  exact Submodule.smul_mem _ _ h1

open ComplementaryLemmas.Isocrystal in
/-- `K₀` with `φ = (1 + p) σ` has slope `0` over every perfect field `k`. Over `𝔽_p` no nonzero
vector satisfies `φ d = d`, so the vectors of the formula for algebraically closed fields must be
looked for over `k̄`. -/
theorem slopePart_unitTwist (k : Type*) [Field k] [CharP k p] [PerfectRing k p] :
    Isocrystal.slopePart p k (UnitTwist p k) 0 = ⊤ := by
  obtain ⟨b, hb, hφ⟩ := exists_frobenius_unitTwist_eq p (AlgebraicClosure k)
  let e : UnitTwist p k := (1 : K(p, k))
  have he : Isocrystal.frobenius p k e = ((p + 1 : ℕ) : K(p, k)) • e := by
    change ((p + 1 : ℕ) : K(p, k)) * φ(p, k) (1 : K(p, k)) = ((p + 1 : ℕ) : K(p, k)) * 1
    rw [map_one]
  refine Submodule.eq_top_iff'.2 fun d => ?_
  have hd : d = (show K(p, k) from d) • e := (mul_one (show K(p, k) from d)).symm
  have hmem : b ⊗ₜ[K(p, k)] e ∈ Submodule.span K(p, AlgebraicClosure k)
      {x | (⇑(Isocrystal.baseChangeFrobenius p k (UnitTwist p k)))^[(0 : ℚ).den] x =
        (p : K(p, AlgebraicClosure k)) ^ (0 : ℚ).num • x} := by
    refine Submodule.subset_span ?_
    change φ(p, AlgebraicClosure k) b ⊗ₜ[K(p, k)] Isocrystal.frobenius p k e =
      (p : K(p, AlgebraicClosure k)) ^ (0 : ℤ) • b ⊗ₜ[K(p, k)] e
    rw [he, ← TensorProduct.smul_tmul, Algebra.smul_def, map_natCast, mul_comm, hφ, zpow_zero,
      one_smul]
  have h1 : (1 : K(p, AlgebraicClosure k)) ⊗ₜ[K(p, k)] d =
      (algebraMap K(p, k) _ (show K(p, k) from d) * b⁻¹) • b ⊗ₜ[K(p, k)] e := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, inv_mul_cancel_right₀ hb]
    conv_lhs => rw [hd]
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  exact (congrArg (· ∈ _) h1).mpr (Submodule.smul_mem _ _ hmem)

open ComplementaryLemmas.Isocrystal in
/-- The standard isocrystal of slope `m` has no other slope, over every perfect field: `D_α = 0` for
`α ≠ m`. -/
theorem slopePart_standard_of_ne (k : Type*) [Field k] [CharP k p] [PerfectRing k p] (m : ℤ)
    (α : ℚ) (hα : α ≠ m) : Isocrystal.slopePart p k (StandardOneDimIsocrystal p k m) α = ⊥ := by
  let e : StandardOneDimIsocrystal p k m := (1 : K(p, k))
  have he : ∀ n : ℕ, (⇑(Isocrystal.frobenius p k (V := StandardOneDimIsocrystal p k m)))^[n] e =
      (p : K(p, k)) ^ (m * n) • e := by
    intro n
    induction n with
    | zero => rw [Function.iterate_zero_apply, Nat.cast_zero, mul_zero, zpow_zero, one_smul]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smulₛₗ, map_zpow₀, map_natCast,
        StandardOneDimIsocrystal.frobenius_apply, Nat.cast_succ, mul_add, mul_one,
        zpow_add₀ (FractionRing.p_nonzero p k), mul_smul]
      exact congrArg _ (congrArg _ (map_one φ(p, k)))
  have hv : ∀ (n : ℕ) (c : K(p, AlgebraicClosure k)),
      (IsDiscreteValuationRing.maximalIdeal (WittVector p (AlgebraicClosure k))).valuation
        K(p, AlgebraicClosure k) ((⇑(φ(p, AlgebraicClosure k)))^[n] c) =
      (IsDiscreteValuationRing.maximalIdeal (WittVector p (AlgebraicClosure k))).valuation
        K(p, AlgebraicClosure k) c := by
    intro n c
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', valuation_frobenius, ih]
  have hS : ∀ x : K(p, AlgebraicClosure k) ⊗[K(p, k)] StandardOneDimIsocrystal p k m,
      (⇑(Isocrystal.baseChangeFrobenius p k (StandardOneDimIsocrystal p k m)))^[α.den] x =
        (p : K(p, AlgebraicClosure k)) ^ α.num • x → x = 0 := by
    intro x hx
    let r : K(p, AlgebraicClosure k) ⊗[K(p, k)] StandardOneDimIsocrystal p k m
        ≃ₗ[K(p, AlgebraicClosure k)] K(p, AlgebraicClosure k) :=
      TensorProduct.AlgebraTensorModule.rid K(p, k) _ _
    have hr : ∀ c, r (c ⊗ₜ[K(p, k)] e) = c := fun c => one_smul K(p, k) c
    obtain ⟨c, rfl⟩ : ∃ c, c ⊗ₜ[K(p, k)] e = x := ⟨r x, r.injective (hr _)⟩
    rw [baseChangeFrobenius_iterate_tmul, he, ← TensorProduct.smul_tmul,
      TensorProduct.smul_tmul'] at hx
    have h := congrArg r hx
    rw [hr, hr, Algebra.smul_def, map_zpow₀, map_natCast, smul_eq_mul] at h
    have h' := congrArg ((IsDiscreteValuationRing.maximalIdeal
      (WittVector p (AlgebraicClosure k))).valuation K(p, AlgebraicClosure k)) h
    rw [map_mul, map_mul, hv, valuation_p_zpow, valuation_p_zpow] at h'
    by_contra hne
    have hc : c ≠ 0 := fun hc => hne (by rw [hc, TensorProduct.zero_tmul])
    have h2 := WithZero.exp_injective (mul_right_cancel₀ ((Valuation.ne_zero_iff _).2 hc) h')
    refine hα ?_
    rw [← Rat.num_div_den α, div_eq_iff (Nat.cast_ne_zero.2 α.den_nz)]
    exact_mod_cast (neg_injective h2).symm
  refine (Submodule.eq_bot_iff _).2 fun d hd => tmul_one_injective (k := k) p ?_
  refine Eq.trans ?_ (TensorProduct.tmul_zero _ _).symm
  refine (Submodule.mem_bot K(p, AlgebraicClosure k)).1 ?_
  rw [← (Submodule.span_eq_bot (R := K(p, AlgebraicClosure k))).2 hS]
  exact hd

end SlopePart

/-- Test (dimension one): the standard isocrystal of slope `m` (`φ = p^m σ`) has
`t_N = v_p(p^m) = m`. -/
theorem newtonNumber_standard (m : ℤ) :
    Isocrystal.newtonNumber p (ZMod p) (StandardOneDimIsocrystal p (ZMod p) m) = m := by
  have hf : frobLin p (StandardOneDimIsocrystal p (ZMod p) m) =
      (p : K(p, ZMod p)) ^ m • LinearMap.id := LinearMap.ext fun x => frob_std p m x
  have hr : finrank K(p, ZMod p) (StandardOneDimIsocrystal p (ZMod p) m) = 1 :=
    Module.finrank_self _
  rw [newtonNumber_eq_det, hf, LinearMap.det_smul, LinearMap.det_id, mul_one, hr, pow_one,
    val_p_zpow, WithZero.log_exp, neg_neg]

/-- Dimension two: `K₀²` with slopes `1, 2` has `t_N = v_p(det φ) = v_p(p · p²) = 3` (the sum of the
slopes, not a single entry or the largest slope). -/
theorem newtonNumber_diag_one_two :
    Isocrystal.newtonNumber p (ZMod p) (Diag p (ZMod p) (Fin 2) ![1, 2]) = 3 := by
  let b : Basis (Fin 2) K(p, ZMod p) (Diag p (ZMod p) (Fin 2) ![1, 2]) :=
    Pi.basisFun K(p, ZMod p) (Fin 2)
  have hM : LinearMap.toMatrix b b (frobLin p (Diag p (ZMod p) (Fin 2) ![1, 2])) =
      Matrix.diagonal fun i => (p : K(p, ZMod p)) ^ (![1, 2] : Fin 2 → ℤ) i := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (p : K(p, ZMod p)) ^ (![1, 2] : Fin 2 → ℤ) i *
      φ(p, ZMod p) (Finsupp.single j (1 : K(p, ZMod p)) i) = _
    rw [frob_zmod]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Ne.symm hij, Matrix.diagonal_apply_ne _ hij]
  rw [newtonNumber_eq_det, ← LinearMap.det_toMatrix b, hM, Matrix.det_diagonal, Fin.prod_univ_two,
    ← zpow_add₀ (FractionRing.p_nonzero p (ZMod p)), val_p_zpow, WithZero.log_exp]
  simp

/-- Test (dimension one, and pure weight): a filtration with a single jump at `h` on an
`n`-dimensional space has `t_H = n h`; for `n = 1` this is `max {i | Fil^i = Δ} = h`. -/
theorem hodgeNumber_jumpFil {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (h : ℤ) :
    Submodule.hodgeNumber (jumpFil (K := K) (V := V) h) = finrank K V * h := by
  unfold Submodule.hodgeNumber FilteredPhiNModule.tH
  rw [finsum_eq_single _ h]
  · rw [jumpFil_of_le le_rfl, jumpFil_of_lt (lt_add_one h), top_inf_eq, top_inf_eq, finrank_top,
      finrank_bot]
    push_cast
    ring
  · intro i hi
    rcases lt_trichotomy i h with hlt | rfl | hgt
    · rw [jumpFil_of_le hlt.le, jumpFil_of_le (by omega : i + 1 ≤ h)]; simp
    · exact absurd rfl hi
    · rw [jumpFil_of_lt hgt, jumpFil_of_lt (by omega : h < i + 1)]; simp

/-- Hodge jumps `1, 2` on `ℚ²`: `t_H = 1 · 1 + 2 · 1 = 3` (jumps counted with their index and
multiplicity). -/
theorem hodgeNumber_twoStepFil : Submodule.hodgeNumber twoStepFil = 3 := by
  unfold Submodule.hodgeNumber FilteredPhiNModule.tH
  simp only [finrank_twoStepFil]
  rw [finsum_eq_sum_of_support_subset _ (s := {1, 2})]
  · rw [Finset.sum_pair (by norm_num)]
    norm_num
  · intro i hi
    rw [Function.mem_support] at hi
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra hne
    push Not at hne
    apply hi
    rcases le_or_gt i 0 with h0 | h0
    · rw [if_pos (by omega : i ≤ 1), if_pos (by omega : i + 1 ≤ 1)]; ring
    · rw [if_neg (by omega : ¬ i ≤ 1), if_neg (by omega : ¬ i = 2),
        if_neg (by omega : ¬ i + 1 ≤ 1), if_neg (by omega : ¬ i + 1 = 2)]; ring

section Filtered

variable {q : ℕ} {L₀ : Type*} [Field L₀] {σ : L₀ →+* L₀} {G : Type*}
  [Group G] [MulSemiringAction G L₀] {L : Type*} [Field L] [Algebra L₀ L] [MulSemiringAction G L]
  {hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a}
  {D : Type*} [AddCommGroup D] [Module L₀ D]

/-- A filtered `(φ, N)`-module of dimension `n` whose filtration on `D_K` has a single jump at `h`
(e.g. `n = 1`: a twist of the unit object) has `t_H(D) = n h`. -/
theorem FilteredPhiNModule.hodgeNumber_of_fil_eq_jumpFil (M : FilteredPhiNModule q σ G L hG D)
    (h : ℤ) (hM : M.fil = jumpFil h) : M.hodgeNumber = finrank L₀ D * h := by
  rw [FilteredPhiNModule.hodgeNumber, hM, hodgeNumber_jumpFil, Module.finrank_baseChange]

/-- Degenerate: the zero filtered `(φ, N)`-module (`dim D = 0`) has `t_H(D) = 0`. -/
theorem FilteredPhiNModule.hodgeNumber_of_finrank_eq_zero [FiniteDimensional L₀ D]
    (M : FilteredPhiNModule q σ G L hG D) (hD : finrank L₀ D = 0) : M.hodgeNumber = 0 := by
  have h0 : finrank L (L ⊗[L₀] D) = 0 := by rw [Module.finrank_baseChange, hD]
  have hz : ∀ W : Submodule L (L ⊗[L₀] D), finrank L W = 0 :=
    fun W => Nat.le_zero.1 (h0 ▸ Submodule.finrank_le W)
  simp only [FilteredPhiNModule.hodgeNumber, Submodule.hodgeNumber, FilteredPhiNModule.tH, hz,
    Nat.cast_zero, sub_zero, mul_zero, finsum_zero]

end Filtered

end IsocrystalSanity
