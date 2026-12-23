import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.EventualSpan
import Canon.Other.Proofs.Skein.LocalizedSkeinModule
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Spanning of the localised skein module and the coloured sequence

A linear map from the skein module of a knot complement to sequences over `ℂ[t^±1]` on which
adding a meridian multiplies by the eigenvalue reaches the localised module through the germs of
sequences at all but finitely many colours: a nonzero polynomial in `t` and `M` is invertible
there. So when `d` elements span the localised module, any peripheral pairing that factors through
the map has a nonzero annihilator of degree at most `d` in `L`.

## Main results

* `Canon.KnotPolynomial.eventual_span_of_span_eq_top`
* `Canon.KnotPolynomial.exists_annihilator_of_span_eq_top`
-/

noncomputable section

open Filter LaurentPolynomial Canon.Skein Canon.QuantumTorus
open scoped Manifold TensorProduct

-- Needed to find the ring structure of a localisation below a tensor product.
set_option maxSynthPendingDepth 3

namespace Canon.KnotPolynomial

/-- The unit `t` of `ℂ[t^±1]`, the bracket variable of the skein module of a complement. -/
abbrev tUnit : ℂ[T;T⁻¹]ˣ := (isUnit_T (R := ℂ) 1).unit

/-- The value of a polynomial in `t` and `M` at the colour `n`, where `M = t ^ (2 n)`. -/
def colourValue (n : ℤ) : (ℂ[T;T⁻¹])[T;T⁻¹] →+* ℂ[T;T⁻¹] :=
  eval₂ (RingHom.id _) ((tUnit ^ 2) ^ n)

/-- Different colours give different values of `M`. -/
lemma colour_injective :
    Function.Injective fun n : ℤ => (((tUnit ^ 2) ^ n : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) := by
  have hval : ∀ j : ℤ, ((tUnit ^ j : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = T j := by
    intro j
    induction j using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
    | pred i ih =>
      rw [zpow_sub_one, Units.val_mul, ih, Units.mul_inv_eq_iff_eq_mul, IsUnit.unit_spec, ← T_add,
        sub_add_cancel]
  intro m n h
  simp only [← zpow_natCast, ← zpow_mul, hval] at h
  have e := congrArg (fun p : ℂ[T;T⁻¹] => p.coeff (2 * m)) h
  simp only [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at e
  push_cast at e
  by_contra hne
  simp [Ne.symm hne] at e

/-- A nonzero polynomial in `t` and `M` vanishes at only finitely many colours. -/
lemma eventually_colourValue_ne_zero {g : (ℂ[T;T⁻¹])[T;T⁻¹]} (hg : g ≠ 0) :
    ∀ᶠ n in cofinite, colourValue n g ≠ 0 := by
  obtain ⟨k, p, hp⟩ := LaurentPolynomial.exists_T_pow g
  have hp0 : p ≠ 0 := fun h => hg ((isUnit_T (k : ℤ)).mul_left_eq_zero.1 (by rw [← hp, h,
      map_zero]))
  rw [eventually_cofinite]
  refine ((Polynomial.finite_setOfPred_isRoot hp0).preimage colour_injective.injOn).subset
    fun n hn => ?_
  simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hn
  have h := congrArg (colourValue n) hp
  rw [map_mul, hn, zero_mul, colourValue, LaurentPolynomial.eval₂_toLaurent] at h
  exact h

/-- The value of the meridian at the colour `n`. -/
lemma colourValue_meridian (n : ℤ) :
    colourValue n (-(T 1 + T (-1))) =
      -(((tUnit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) +
        ((tUnit ^ (-(2 * n)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) := by
  simp only [colourValue, map_neg, map_add, eval₂_T, ← zpow_natCast, ← zpow_mul]
  push_cast
  ring_nf

/-- Polynomials in `t` and `M` as germs of functions of the colour. -/
def toColourGerm :
    (ℂ[T;T⁻¹])[T;T⁻¹] →+* (cofinite : Filter ℤ).Germ (FractionRing ℂ[T;T⁻¹]) :=
  (Filter.Germ.coeRingHom (cofinite : Filter ℤ)).comp
    (RingHom.pi fun n => (algebraMap ℂ[T;T⁻¹] (FractionRing ℂ[T;T⁻¹])).comp (colourValue n))

lemma toColourGerm_apply (g : (ℂ[T;T⁻¹])[T;T⁻¹]) :
    toColourGerm g = Germ.coeRingHom (cofinite : Filter ℤ) fun n =>
      algebraMap ℂ[T;T⁻¹] (FractionRing ℂ[T;T⁻¹]) (colourValue n g) := rfl

lemma isUnit_toColourGerm (g : onePlusTIdeal.primeCompl) : IsUnit (toColourGerm g.1) := by
  have hg : g.1 ≠ 0 := fun h => g.2 (by rw [h]; exact onePlusTIdeal.zero_mem)
  refine IsUnit.of_mul_eq_one (Germ.coeRingHom (cofinite : Filter ℤ) fun n =>
    (algebraMap ℂ[T;T⁻¹] (FractionRing ℂ[T;T⁻¹]) (colourValue n g.1))⁻¹) ?_
  rw [toColourGerm_apply, ← map_mul, ← map_one (Germ.coeRingHom _)]
  refine Germ.coe_eq.2 ?_
  filter_upwards [eventually_colourValue_ne_zero hg] with n hn
  simp only [Pi.mul_apply, Pi.one_apply]
  exact mul_inv_cancel₀
    ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[T;T⁻¹] (FractionRing ℂ[T;T⁻¹]))).2 hn)

/-- The localised ring of `t` and `M` as germs of functions of the colour. -/
def localizedColourGerm :
    LocalizedMeridianRing →+* (cofinite : Filter ℤ).Germ (FractionRing ℂ[T;T⁻¹]) :=
  IsLocalization.lift (M := onePlusTIdeal.primeCompl) isUnit_toColourGerm

variable {K : Knot}
  (Ψ : SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] ℤ → ℂ[T;T⁻¹])

/-- The germ of a paired sequence. -/
def sequenceGerm (f : ℤ → ℂ[T;T⁻¹]) : (cofinite : Filter ℤ).Germ (FractionRing ℂ[T;T⁻¹]) :=
  Germ.coeRingHom (cofinite : Filter ℤ) fun n =>
    algebraMap ℂ[T;T⁻¹] (FractionRing ℂ[T;T⁻¹]) (f n)

/-- The pairing on the extension of scalars to the localised ring. -/
def germPairing : LocalizedMeridianRing ⊗[ℂ[T;T⁻¹]]
      SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit →+
    (cofinite : Filter ℤ).Germ (FractionRing ℂ[T;T⁻¹]) :=
  TensorProduct.liftAddHom
    { toFun := fun a => (AddMonoidHom.mulLeft (localizedColourGerm a)).comp
        (AddMonoidHom.mk' (fun s => sequenceGerm (Ψ s)) fun s s' => by
          rw [sequenceGerm, sequenceGerm, sequenceGerm, ← map_add]
          congr 1
          funext n
          simp)
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [add_mul] }
    fun r a s => by
      show localizedColourGerm (r • a) * sequenceGerm (Ψ s) =
        localizedColourGerm a * sequenceGerm (Ψ (r • s))
      rw [Algebra.smul_def, map_mul, map_smul,
        IsScalarTower.algebraMap_apply ℂ[T;T⁻¹] (ℂ[T;T⁻¹])[T;T⁻¹] LocalizedMeridianRing,
        mul_comm (localizedColourGerm _), mul_assoc]
      refine congrArg (localizedColourGerm a * ·) ?_
      rw [localizedColourGerm, IsLocalization.lift_eq, sequenceGerm, sequenceGerm,
          toColourGerm_apply,
        ← map_mul]
      refine congrArg _ (funext fun n => ?_)
      simp [colourValue, LaurentPolynomial.algebraMap_apply]

lemma germPairing_tmul (a : LocalizedMeridianRing)
    (s : SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit) :
    germPairing Ψ (a ⊗ₜ s) = localizedColourGerm a * sequenceGerm (Ψ s) := rfl

lemma germPairing_smul (a : LocalizedMeridianRing)
    (z : LocalizedMeridianRing ⊗[ℂ[T;T⁻¹]]
      SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit) :
    germPairing Ψ (a • z) = localizedColourGerm a * germPairing Ψ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b s => rw [TensorProduct.smul_tmul', germPairing_tmul, germPairing_tmul, smul_eq_mul,
      map_mul, mul_assoc]
  | add z z' hz hz' => rw [smul_add, map_add, map_add, hz, hz', mul_add]

/-- The meridian relations pair to zero. -/
lemma germPairing_eq_zero_of_mem
    (hmer : ∀ L U, K.IsMeridianExtension L U → ∀ n,
      Ψ (SkeinModule.mk _ _ _ U) n =
        -(((tUnit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) +
          ((tUnit ^ (-(2 * n)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) * Ψ (SkeinModule.mk _ _ _ L) n)
    {z : LocalizedMeridianRing ⊗[ℂ[T;T⁻¹]]
      SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit} (hz : z ∈ K.meridianRelations) :
    germPairing Ψ z = 0 := by
  induction hz using Submodule.span_induction with
  | zero => exact map_zero _
  | add z z' _ _ hz hz' => rw [map_add, hz, hz', add_zero]
  | smul a z _ hz => rw [germPairing_smul, hz, mul_zero]
  | mem z hz =>
    obtain ⟨L, U, hLU, rfl⟩ := hz
    rw [map_sub, germPairing_smul, germPairing_tmul, germPairing_tmul, map_one, one_mul, one_mul,
      sub_eq_zero, localizedColourGerm, Canon.meridianValue, IsLocalization.lift_eq, sequenceGerm,
      sequenceGerm, toColourGerm_apply, ← map_mul]
    refine congrArg _ (funext fun n => ?_)
    rw [hmer L U hLU n]
    simp only [Pi.mul_apply, ← map_mul,
      colourValue_meridian]

/-- Up to a nonzero polynomial in `t` and `M`, the germ paired with an element of the extension
of scalars is that of a sequence. -/
lemma exists_germPairing_eq_sequenceGerm (z : LocalizedMeridianRing ⊗[ℂ[T;T⁻¹]]
      SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit) :
    ∃ (c : onePlusTIdeal.primeCompl) (f : ℤ → ℂ[T;T⁻¹]),
      toColourGerm c.1 * germPairing Ψ z = sequenceGerm f := by
  induction z using TensorProduct.induction_on with
  | zero =>
    refine ⟨1, 0, ?_⟩
    rw [map_zero, mul_zero, sequenceGerm, ← map_zero (Germ.coeRingHom (cofinite : Filter ℤ))]
    exact congrArg _ (funext fun n => (map_zero _).symm)
  | tmul a s =>
    obtain ⟨b, c, rfl⟩ := IsLocalization.exists_mk'_eq onePlusTIdeal.primeCompl a
    refine ⟨c, fun n => colourValue n b * Ψ s n, ?_⟩
    have hbc : toColourGerm c.1 *
        localizedColourGerm (IsLocalization.mk' LocalizedMeridianRing b c) = toColourGerm b := by
      rw [localizedColourGerm,
        ← IsLocalization.lift_eq (S := LocalizedMeridianRing) isUnit_toColourGerm c.1, ← map_mul,
        IsLocalization.mk'_spec', IsLocalization.lift_eq]
    rw [germPairing_tmul, ← mul_assoc, hbc, sequenceGerm, sequenceGerm, toColourGerm_apply,
      ← map_mul]
    exact congrArg _ (funext fun n => by simp)
  | add z z' hz hz' =>
    obtain ⟨c, f, hf⟩ := hz
    obtain ⟨c', f', hf'⟩ := hz'
    refine ⟨c * c', fun n => colourValue n c'.1 * f n + colourValue n c.1 * f' n, ?_⟩
    have e : sequenceGerm (fun n => colourValue n c'.1 * f n + colourValue n c.1 * f' n) =
        toColourGerm c'.1 * sequenceGerm f + toColourGerm c.1 * sequenceGerm f' := by
      simp only [sequenceGerm, toColourGerm_apply, ← map_mul, ← map_add]
      exact congrArg _ (funext fun n => by simp)
    rw [e, ← hf, ← hf', Submonoid.coe_mul, map_mul, map_add]
    ring

/-- If elements span the localised skein module, there is a sequence for each of them such that a
nonzero polynomial in `t` and `M` carries each paired sequence, at all but finitely many colours,
into the span of these. -/
theorem eventual_span_of_span_eq_top
    (hmer : ∀ L U, K.IsMeridianExtension L U → ∀ n,
      Ψ (SkeinModule.mk _ _ _ U) n =
        -(((tUnit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) +
          ((tUnit ^ (-(2 * n)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) * Ψ (SkeinModule.mk _ _ _ L) n)
    {d : ℕ} (g : Fin d → K.LocalizedSkeinModule)
    (hg : Submodule.span LocalizedMeridianRing (Set.range g) = ⊤) :
    ∃ v : Fin d → ℤ → ℂ[T;T⁻¹], ∀ s : SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit,
      ∃ (c : (ℂ[T;T⁻¹])[T;T⁻¹]) (b : Fin d → (ℂ[T;T⁻¹])[T;T⁻¹]), c ≠ 0 ∧
        ∀ᶠ n in cofinite, colourValue n c * Ψ s n = ∑ i, colourValue n (b i) * v i n := by
  classical
  choose z hz using fun i => Submodule.Quotient.mk_surjective _ (g i)
  choose e v hev using fun i => exists_germPairing_eq_sequenceGerm Ψ (z i)
  refine ⟨v, fun s => ?_⟩
  let cls : K.LocalizedSkeinModule :=
    Submodule.Quotient.mk ((1 : LocalizedMeridianRing) ⊗ₜ[ℂ[T;T⁻¹]] s)
  have hs : cls ∈ Submodule.span LocalizedMeridianRing (Set.range g) := by rw [hg]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hs
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite onePlusTIdeal.primeCompl a
  choose b hb using hc
  refine ⟨c.1 * ∏ i, (e i).1, fun i => b i * ∏ j ∈ Finset.univ.erase i, (e j).1,
    fun h => (c * ∏ i, e i).2 (by
      rw [Submonoid.coe_mul, Submonoid.coe_finsetProd, h]
      exact onePlusTIdeal.zero_mem), ?_⟩
  have hrel : (1 : LocalizedMeridianRing) ⊗ₜ[ℂ[T;T⁻¹]] s - ∑ i, a i • z i ∈
      K.meridianRelations := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    refine ha.symm.trans ?_
    rw [← Submodule.mkQ_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (congrArg (a i • ·) (hz i).symm).trans rfl
  have h := congrArg (toColourGerm c.1 * (∏ i, toColourGerm (e i).1) * ·)
    (germPairing_eq_zero_of_mem Ψ hmer hrel)
  simp only [map_sub, map_sum, germPairing_smul, germPairing_tmul, map_one, one_mul, mul_zero,
    mul_sub, Finset.mul_sum, sub_eq_zero] at h
  have hterm : ∀ i, toColourGerm c.1 * (∏ j, toColourGerm (e j).1) *
      (localizedColourGerm (a i) * germPairing Ψ (z i)) =
        toColourGerm (b i * ∏ j ∈ Finset.univ.erase i, (e j).1) * sequenceGerm (v i) := fun i => by
    have hab : toColourGerm c.1 * localizedColourGerm (a i) = toColourGerm (b i) := by
      rw [← IsLocalization.lift_eq (S := LocalizedMeridianRing) isUnit_toColourGerm c.1,
        ← IsLocalization.lift_eq (S := LocalizedMeridianRing) isUnit_toColourGerm (b i),
        ← localizedColourGerm, ← map_mul]
      exact congrArg _ ((hb i).trans (Algebra.smul_def _ _)).symm
    rw [map_mul, map_prod, ← hev, ← hab, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i] at h
  simp only [sequenceGerm, ← map_prod, ← map_mul] at h
  simp only [toColourGerm_apply, ← map_mul, ← map_sum] at h
  filter_upwards [Germ.coe_eq.1 h] with n hn
  refine IsFractionRing.injective ℂ[T;T⁻¹] (FractionRing ℂ[T;T⁻¹]) ?_
  simpa [Finset.sum_apply] using hn

/-- If `d` elements span the localised skein module, a peripheral pairing that factors through the
map on the skein module has a nonzero annihilator in the `L`-degrees `0, …, d`. -/
theorem exists_annihilator_of_span_eq_top
    (hmer : ∀ L U, K.IsMeridianExtension L U → ∀ n,
      Ψ (SkeinModule.mk _ _ _ U) n =
        -(((tUnit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) +
          ((tUnit ^ (-(2 * n)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) * Ψ (SkeinModule.mk _ _ _ L) n)
    {d : ℕ} (g : Fin d → K.LocalizedSkeinModule)
    (hg : Submodule.span LocalizedMeridianRing (Set.range g) = ⊤)
    {Φ : SkeinAlgebra Torus.orientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] ℤ → ℂ[T;T⁻¹]}
    (hΦ : IsPeripheralPairing Φ) (hΦΨ : ∀ x, ∃ s, Ψ s = Φ x) :
    ∃ P : Canon.QuantumTorus ℂ[T;T⁻¹] (tUnit ^ 2),
      P ≠ 0 ∧ InWindow (tUnit ^ 2) (d + 1) P ∧ act (tUnit ^ 2) P (Φ 1) = 0 := by
  obtain ⟨v, hv⟩ := eventual_span_of_span_eq_top Ψ hmer g hg
  refine exists_annihilator_of_eventual_span hΦ ?_ v fun x => ?_
  · rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, sub_ne_zero, Ne, Units.val_inj,
      inv_pow, eq_inv_iff_mul_eq_one]
    intro h
    have h2 := congrArg (fun u : ℂ[T;T⁻¹]ˣ => (u : ℂ[T;T⁻¹])) h
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, ← T_add,
      Units.val_one, ← T_zero] at h2
    have e := congrArg (fun p : ℂ[T;T⁻¹] => p.coeff 0) h2
    simp only [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at e
    norm_num at e
  · obtain ⟨s, hs⟩ := hΦΨ x
    obtain ⟨c, b, hc, h⟩ := hv s
    exact ⟨c, b, hc, by simpa [hs, colourValue] using h⟩

end Canon.KnotPolynomial

end
