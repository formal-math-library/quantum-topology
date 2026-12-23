import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Algebra.Module.SpanRank

/-!
# Point derivations and the dimension of an affine domain

An affine domain has dimension at most its transcendence degree. The tangent vectors at a rational
point, read through their values at any family of elements, form a space of dimension at most the
number of generators of the maximal ideal of the local ring at that point.

## Main results

* `Canon.ringKrullDim_le_of_trdeg_le`: the dimension is at most the transcendence degree.
* `Canon.spanFinrank_maximalIdeal_le_of_isRegularLocalRing`: so is the embedding dimension at a
  regular point.
* `Canon.finrank_le_spanFinrank_maximalIdeal`: tangent vectors and the embedding dimension.
-/

namespace Canon

open IsLocalRing

universe u v

/-- An affine domain has dimension at most its transcendence degree. -/
theorem ringKrullDim_le_of_trdeg_le {k : Type v} {A : Type u} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] {n : ℕ} (h : Algebra.trdeg k A ≤ n) :
    ringKrullDim A ≤ n := by
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg k A
  algebraize [g.toRingHom]
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have hg' : Function.Injective (algebraMap (MvPolynomial (Fin s) k) A) := hg
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg'
  have hs := lift_trdeg_add_eq k (MvPolynomial (Fin s) k) (A := A)
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero] at hs
  simp only [Cardinal.lift_natCast, Cardinal.lift_zero, add_zero, Cardinal.mk_fin] at hs
  have hsn : s ≤ n := by
    have h' := Cardinal.lift_le.{v}.mpr h
    rw [← hs, Cardinal.lift_natCast] at h'
    exact_mod_cast h'
  refine le_trans (Order.krullDim_le_of_strictMono
    (fun q : PrimeSpectrum A => q.comap (algebraMap (MvPolynomial (Fin s) k) A))
    fun q q' h => Ideal.IsIntegral.comap_lt_comap h) ?_
  rw [← ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, Nat.card_fin, zero_add]
  exact_mod_cast hsn

/-- At a regular point of an affine domain the maximal ideal of the local ring needs no more
generators than the transcendence degree. -/
theorem spanFinrank_maximalIdeal_le_of_isRegularLocalRing {k : Type v} {A : Type u} [Field k]
    [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {n : ℕ} (h : Algebra.trdeg k A ≤ n)
    (p : Ideal A) [p.IsPrime] [hp : IsRegularLocalRing (Localization.AtPrime p)] :
    Submodule.spanFinrank (maximalIdeal (Localization.AtPrime p)) ≤ n := by
  have hdim : ringKrullDim (Localization.AtPrime p) ≤ n :=
    (IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)).le.trans
      ((Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top ‹_›)).trans
        (ringKrullDim_le_of_trdeg_le h))
  rw [← hp.spanFinrank_maximalIdeal] at hdim
  exact_mod_cast hdim

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]

/-- A space of values at a family of elements of tangent vectors at a rational point has dimension
at most the number of generators of the maximal ideal of the local ring there. -/
theorem finrank_le_spanFinrank_maximalIdeal (φ : B →ₐ[k] k) (m : Ideal B) [m.IsPrime]
    [IsNoetherianRing B] (hm : m = RingHom.ker φ) {ι : Type*} (x : ι → B)
    (V : Submodule k (ι → k))
    (hV : ∀ d ∈ V, ∃ D : B →ₗ[k] k,
      (∀ a b, D (a * b) = φ a * D b + φ b * D a) ∧ ∀ i, D (x i) = d i) :
    Module.Finite k V ∧
      Module.finrank k V ≤ Submodule.spanFinrank (maximalIdeal (Localization.AtPrime m)) := by
  classical
  set M := maximalIdeal (Localization.AtPrime m)
  have : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl _ inferInstance
  have hfg : M.FG := IsNoetherian.noetherian M
  let G : Set (Localization.AtPrime m) := Submodule.generators M
  have : Finite G := (Submodule.FG.finite_generators (p := M) hfg).to_subtype
  let e : Fin (Submodule.spanFinrank M) ≃ G := ((Finite.equivFin G).trans (finCongr
    ((Nat.card_coe_set_eq G).trans (Submodule.FG.generators_ncard (p := M) hfg)))).symm
  let z : Fin (Submodule.spanFinrank M) → Localization.AtPrime m := fun i => (e i).1
  choose y hy using fun i => IsLocalization.surj m.primeCompl (z i)
  have hspan : Ideal.span (Set.range z) = M := by
    rw [show Set.range z = G by
      rw [show z = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ, Set.image_univ,
        Subtype.range_coe]]
    exact Submodule.span_generators M
  have hM : M = (Ideal.span (Set.range fun i => (y i).1)).map
      (algebraMap B (Localization.AtPrime m)) := by
    refine hspan.symm.trans ?_
    rw [Ideal.map_span, ← Set.range_comp]
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      have hu := IsLocalization.map_units (Localization.AtPrime m) (y i).2
      rw [SetLike.mem_coe, ← (Ideal.span _).mul_unit_mem_iff_mem hu, hy i]
      exact Ideal.subset_span ⟨i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Function.comp_apply, ← hy i]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hex : ∀ i, ∃ w, w ∉ m ∧ ∃ a : Fin (Submodule.spanFinrank M) → B,
      w * (x i - algebraMap k B (φ (x i))) = ∑ j, a j * (y j).1 := by
    intro i
    have hmem : x i - algebraMap k B (φ (x i)) ∈ m := by simp [hm]
    have hM' : algebraMap B (Localization.AtPrime m) (x i - algebraMap k B (φ (x i))) ∈ M :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ m _).2 hmem
    rw [hM, IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl] at hM'
    obtain ⟨w, hw, hwx⟩ := hM'
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 hwx
    exact ⟨w, hw, a, ha.symm⟩
  choose w hw a ha using hex
  let L : (Fin (Submodule.spanFinrank M) → k) →ₗ[k] (ι → k) :=
    LinearMap.pi fun i => (φ (w i))⁻¹ • ∑ j, φ (a i j) • LinearMap.proj j
  have hle : V ≤ LinearMap.range L := fun d hd => by
    obtain ⟨D, hD, hd⟩ := hV d hd
    refine ⟨fun j => D (y j).1, funext fun i => ?_⟩
    have hy0 : ∀ j, φ (y j).1 = 0 := fun j => by
      have hzm : z j ∈ M := hspan ▸ Ideal.subset_span ⟨j, rfl⟩
      have := Ideal.mul_mem_right (algebraMap B (Localization.AtPrime m) (y j).2) M hzm
      rw [hy j] at this
      simpa [hm] using (IsLocalization.AtPrime.to_map_mem_maximal_iff _ m _).1 this
    have hw0 : φ (w i) ≠ 0 := fun h => hw i (by simpa [hm] using h)
    have hD1 : D 1 = 0 := by simpa using hD 1 1
    have h := congrArg D (ha i)
    rw [hD, Algebra.algebraMap_eq_smul_one] at h
    simp only [map_sub, map_smul, hD1, hd, map_one, smul_eq_mul, mul_one, mul_zero, sub_zero,
      sub_self, zero_mul, add_zero, map_sum, hD, hy0] at h
    show (φ (w i))⁻¹ • ((∑ j, φ (a i j) • LinearMap.proj j) _ : k) = d i
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
  have hfinV : Module.Finite k V := Submodule.finiteDimensional_of_le hle
  refine ⟨hfinV, (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le L).trans ?_)⟩
  rw [Module.finrank_fin_fun]

end Canon
