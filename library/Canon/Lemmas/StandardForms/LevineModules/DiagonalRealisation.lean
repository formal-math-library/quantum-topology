/-
Sums of cyclic modules with symmetric orders of value `1` at `1` are Alexander modules of knots.
-/
import Canon.Alexander.GroupRing
import Canon.Lemmas.Alexander.Blanchfield.KnotPairing
import Canon.Lemmas.Alexander.BlanchfieldRealisation
import Canon.Lemmas.Alexander.TameKnotModule
import Canon.Lemmas.StandardForms.LevineModules.HermitianDecomposition
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Realisation of a diagonal matrix

For symmetric integral Laurent polynomials `P i` with `P i (1) = 1` the product of the modules
`ℤ[T;T⁻¹] ⧸ (P i)` carries the nonsingular Hermitian pairing `∑ i, x i * conj (y i) / P i`, and
`1 - T` is bijective on it.  So it is the Alexander module of a tame knot.
-/

open scoped Manifold
open LaurentPolynomial Metric

namespace StandardForms.LevineModules

/-- `1 - T` acts bijectively on a product of cyclic modules by polynomials with value `1`
at `1`. -/
theorem bijective_one_sub_T_smul_pi_quotient {k : ℕ} (P : Fin k → ℤ[T;T⁻¹])
    (h1 : ∀ i, eval₂ (RingHom.id ℤ) 1 (P i) = 1) :
    Function.Bijective fun a : (i : Fin k) → ℤ[T;T⁻¹] ⧸ Ideal.span {P i} =>
      (1 - T 1 : ℤ[T;T⁻¹]) • a := by
  have h : ∀ i, ∃ c, P i ∣ (1 - T 1) * c - 1 := fun i => by
    obtain ⟨c, hc⟩ := Alexander.T_sub_one_dvd_sub_C_eval₂_one (P i)
    rw [h1, map_one] at hc
    exact ⟨c, -1, by linear_combination hc⟩
  choose c hc using h
  have hone : ∀ i (z : ℤ[T;T⁻¹] ⧸ Ideal.span {P i}), ((1 - T 1) * c i) • z = z := fun i z => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)
    exact (hc i).trans ⟨f, by show (1 - T 1) * c i * f - f = _; ring⟩
  refine ⟨fun a b h => funext fun i => ?_, fun a => ⟨fun i => c i • a i, funext fun i => ?_⟩⟩
  · rw [← hone i (a i), ← hone i (b i), mul_comm, mul_smul, mul_smul]
    exact congrArg _ (congrFun h i)
  · exact (smul_smul _ _ _).trans (hone i (a i))

/-- The pairing `∑ i, x i * conj (y i) / P i` of a product of cyclic modules by symmetric
polynomials is linear on the left, Hermitian and nonsingular. -/
theorem exists_pairing_pi_quotient {k : ℕ} (P : Fin k → ℤ[T;T⁻¹])
    (hs : ∀ i, invert (P i) = P i) (hP0 : ∀ i, P i ≠ 0)
    (bar : FractionRing ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹])
    (hbar : ∀ g, bar (algebraMap ℤ[T;T⁻¹] _ g) = algebraMap ℤ[T;T⁻¹] _ (invert g)) :
    ∃ β : ((i : Fin k) → ℤ[T;T⁻¹] ⧸ Ideal.span {P i}) →
        ((i : Fin k) → ℤ[T;T⁻¹] ⧸ Ideal.span {P i}) →
        FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])),
      (∀ a a' b, β (a + a') b = β a b + β a' b) ∧
      (∀ (r : ℤ[T;T⁻¹]) a b, β (r • a) b = r • β a b) ∧
      (∀ a b v, β a b = Submodule.Quotient.mk v → β b a = Submodule.Quotient.mk (bar v)) ∧
      ∀ f : ((i : Fin k) → ℤ[T;T⁻¹] ⧸ Ideal.span {P i}) →ₗ[ℤ[T;T⁻¹]]
          FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])),
        ∃! b, ∀ a, β a b = f a := by
  classical
  set I : Fin k → Ideal ℤ[T;T⁻¹] := fun i => Ideal.span {P i} with hI
  let σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
    (invert (R := ℤ)).toRingEquiv.toRingHom
  have hIσ : ∀ i, I i ≤ (I i).comap σ := fun i f hf => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hf
    refine Ideal.mem_span_singleton.2 ⟨invert c, ?_⟩
    show invert (P i * c) = _
    rw [map_mul, hs]
  -- conjugation of each factor, and its embedding into the fractions modulo the polynomials
  let cj : ∀ i, ℤ[T;T⁻¹] ⧸ I i →+* ℤ[T;T⁻¹] ⧸ I i := fun i => Ideal.quotientMap (I i) σ (hIσ i)
  have hcjmk : ∀ i f, cj i (Ideal.Quotient.mk (I i) f) = Ideal.Quotient.mk (I i) (invert f) :=
    fun i f => Ideal.quotientMap_mk
  have hcj : ∀ i z, cj i (cj i z) = z := fun i z => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hcjmk, hcjmk, LaurentPolynomial.involutive_invert f]
  let q : ∀ _ : Fin k, ℤ[T;T⁻¹] →ₗ[ℤ[T;T⁻¹]]
      FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) := fun i =>
    LinearMap.toSpanSingleton _ _
      (Submodule.Quotient.mk (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) 1 /
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (P i)))
  have hq : ∀ i f, q i f = Submodule.Quotient.mk
      (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) f / algebraMap _ _ (P i)) := fun i f => by
    show f • (Submodule.Quotient.mk (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) 1 /
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (P i)) :
        FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))) = _
    rw [smul_mk_div, mul_one]
  let e : ∀ i, ℤ[T;T⁻¹] ⧸ I i →ₗ[ℤ[T;T⁻¹]]
      FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) := fun i =>
    Submodule.liftQ (I i) (q i) fun f hf => by
      rw [LinearMap.mem_ker, hq, mk_div_eq_zero_iff (hP0 i)]
      exact Ideal.mem_span_singleton.1 hf
  have he : ∀ i f, e i (Ideal.Quotient.mk (I i) f) = q i f := fun i f => rfl
  have heinj : ∀ i, Function.Injective (e i) := fun i => by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [he, hq, mk_div_eq_zero_iff (hP0 i)] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hz)
  let β : ((i : Fin k) → ℤ[T;T⁻¹] ⧸ I i) → ((i : Fin k) → ℤ[T;T⁻¹] ⧸ I i) →
      FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) :=
    fun a b => ∑ i, e i (a i * cj i (b i))
  have hadd : ∀ a a' b, β (a + a') b = β a b + β a' b := fun a a' b => by
    simp only [β, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib]
  have hsmul : ∀ (r : ℤ[T;T⁻¹]) a b, β (r • a) b = r • β a b := fun r a b => by
    simp only [β, Pi.smul_apply, smul_mul_assoc, map_smul, Finset.smul_sum]
  -- exchanging the arguments conjugates the value
  have hherm : ∀ a b v, β a b = Submodule.Quotient.mk v →
      β b a = Submodule.Quotient.mk (bar v) := by
    intro a b v hv
    choose x hx using fun i => Ideal.Quotient.mk_surjective (a i)
    choose y hy using fun i => Ideal.Quotient.mk_surjective (b i)
    set w : FractionRing ℤ[T;T⁻¹] :=
      ∑ i, algebraMap ℤ[T;T⁻¹] _ (x i * invert (y i)) / algebraMap _ _ (P i)
    have hbarw : bar w = ∑ i, algebraMap ℤ[T;T⁻¹] _ (y i * invert (x i)) /
        algebraMap _ _ (P i) := by
      simp only [w, map_sum, map_div₀, hbar, hs, map_mul (invert (R := ℤ)),
        LaurentPolynomial.involutive_invert (y _), mul_comm (y _)]
    have hab : β a b = Submodule.mkQ _ w := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hx i, ← hy i, hcjmk, ← map_mul, he, hq, Submodule.mkQ_apply]
    have hba : β b a = Submodule.mkQ _ (bar w) := by
      rw [hbarw, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hx i, ← hy i, hcjmk, ← map_mul, he, hq, Submodule.mkQ_apply]
    rw [hba, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub]
    rw [hab, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_one] at hv
    obtain ⟨r, hr⟩ := hv
    exact Submodule.mem_one.2 ⟨invert r, by rw [← hr, hbar]⟩
  -- every linear functional is pairing with exactly one element
  have hsingle : ∀ i z b, β (Pi.single i z) b = e i (z * cj i (b i)) := fun i z b => by
    show ∑ j, _ = _
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_mul, map_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  have hns : ∀ f : ((i : Fin k) → ℤ[T;T⁻¹] ⧸ I i) →ₗ[ℤ[T;T⁻¹]]
      FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])),
      ∃! b, ∀ a, β a b = f a := by
    intro f
    have hval : ∀ i, ∃ g, e i (Ideal.Quotient.mk (I i) g) = f (Pi.single i 1) := fun i => by
      have h0 : P i • Pi.single (M := fun j => ℤ[T;T⁻¹] ⧸ I j) i 1 = 0 := by
        rw [← Pi.single_smul, show P i • (1 : ℤ[T;T⁻¹] ⧸ I i) = 0 by
          show Ideal.Quotient.mk (I i) (P i * 1) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, hI]
          exact Ideal.mem_span_singleton.2 (Dvd.intro 1 rfl), Pi.single_zero]
      obtain ⟨g, hg⟩ := exists_eq_mk_div (hP0 i)
        (show P i • f (Pi.single i 1) = 0 by rw [← map_smul, h0, map_zero])
      exact ⟨g, by rw [he, hq, hg]⟩
    choose g hg using hval
    refine ⟨fun i => cj i (Ideal.Quotient.mk (I i) (g i)), fun a => ?_, fun b hb => ?_⟩
    · choose x hx using fun i => Ideal.Quotient.mk_surjective (a i)
      have ha : a = ∑ i, x i • Pi.single (M := fun j => ℤ[T;T⁻¹] ⧸ I j) i 1 := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · rw [Pi.smul_apply, Pi.single_eq_same, ← hx j]
          exact congrArg (Ideal.Quotient.mk (I j)) (mul_one (x j)).symm
        · intro i _ hi
          rw [Pi.smul_apply, Pi.single_eq_of_ne hi.symm, smul_zero]
        · exact fun h => absurd (Finset.mem_univ j) h
      show ∑ i, e i (a i * cj i (cj i _)) = f a
      conv_rhs => rw [ha, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcj, map_smul, ← hg, ← map_smul, ← hx i]
      rfl
    · funext i
      have h := hb (Pi.single i 1)
      rw [hsingle, one_mul, ← hg] at h
      rw [← hcj i (b i), heinj i h]
  exact ⟨β, hadd, hsmul, hherm, hns⟩

/-- **Realisation of symmetric polynomials.**  The product of the modules `ℤ[T;T⁻¹] ⧸ (P i)`, for
symmetric `P i` with value `1` at `1`, is the Alexander module of a tame knot in the 3-sphere. -/
theorem exists_knot_linearEquiv_pi_quotient {k : ℕ} (P : Fin k → ℤ[T;T⁻¹])
    (hs : ∀ i, invert (P i) = P i) (h1 : ∀ i, eval₂ (RingHom.id ℤ) 1 (P i) = 1) :
    ∃ (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (_ : Knot.IsTameKnot K) (x : ↥Kᶜ)
      (φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ) (hφ : Alexander.IsAbelianizationMap φ),
      Nonempty (((i : Fin k) → ℤ[T;T⁻¹] ⧸ Ideal.span {P i}) ≃ₗ[ℤ[T;T⁻¹]]
        Alexander.Module φ hφ.1) := by
  obtain ⟨bar, hbar⟩ :=
    LaurentPolynomial.exists_fractionRing_invert (K := FractionRing ℤ[T;T⁻¹])
  obtain ⟨β, hadd, hsmul, hherm, hns⟩ :=
    exists_pairing_pi_quotient P hs (fun i h => by simpa [h] using h1 i) bar hbar
  have hbij := bijective_one_sub_T_smul_pi_quotient P h1
  obtain ⟨K, hK, hmod⟩ :=
    Alexander.exists_knot_linearEquiv_of_pairing hbij bar hbar β hadd hsmul hherm hns
  have := Knot.Link.pathConnectedSpace_complement_knot K.toSphere
  obtain ⟨x⟩ : Nonempty ↥K.toSphere.complement := inferInstance
  obtain ⟨φ, hφ, he'⟩ := hmod x
  exact ⟨K.toSphere.carrier, hK, x, φ,
    ⟨hφ, (Alexander.Module.exists_square_presentation_of_isTameKnot hK x φ hφ).1⟩, he'⟩

end StandardForms.LevineModules
