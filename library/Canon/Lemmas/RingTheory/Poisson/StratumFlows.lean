/-
Symplectic leaves are the orbits of the Hamiltonian flows of regular functions on the strata.
-/
import Canon.Lemmas.Poisson.PlaneBracket
import Canon.Lemmas.RingTheory.Poisson.LocalFlow
import Canon.Lemmas.RingTheory.Poisson.StrataLeaves

/-!
# Symplectic leaves are the orbits of Hamiltonian flows on the strata

The symplectic leaves of an affine Poisson variety are defined by the Hamiltonian flows of functions
on the whole variety.  They are the orbits, in the strata of repeated smooth loci, of the flows of
all regular functions on the strata.

A regular function `a / b` is constant along its flow, and where it has the value `z` its flow is
that of `a - z b` in a complex time that passes at the rate `1 / b`.

## Main result

* `PoissonAlgebra.mem_symplecticLeaf_iff_exists_stratum`: that statement.
-/

noncomputable section

open Set Filter Topology
open scoped Nat

namespace PoissonAlgebra

variable {A : Type*} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}

/-- **A flow of a regular function stays in a symplectic leaf.** -/
theorem FlowOn.mem_symplecticLeaf [Algebra.FiniteType ℂ A] {S : Set (A →ₐ[ℂ] ℂ)}
    {x y : A →ₐ[ℂ] ℂ} (h : P.FlowOn S x y) : y ∈ P.symplecticLeaf x := by
  obtain ⟨f, hf, γ, t, rfl, rfl, hγ⟩ := h
  refine isPreconnected_uIcc.induction₂ (fun r s => γ s ∈ P.symplecticLeaf (γ r))
    (fun c hc => ?_) (fun x y z _ _ _ => Relation.EqvGen.trans _ _ _)
    (fun x y _ _ => Relation.EqvGen.symm _ _) left_mem_uIcc right_mem_uIcc
  obtain ⟨hcS, -⟩ := hγ c hc
  obtain ⟨a, b, hb, hab⟩ := hf _ hcS
  have hderiv : ∀ s ∈ uIcc 0 t, γ s b ≠ 0 → ∀ g, HasDerivWithinAt (fun r => γ r g)
      ((γ s b * γ s (P.bracket a g) - γ s a * γ s (P.bracket b g)) / γ s b ^ 2) (uIcc 0 t) s :=
    fun s hs hsb => (hγ s hs).2 a b hsb hab
  -- an interval on which `b` does not vanish
  obtain ⟨ε, hε, hεb⟩ : ∃ ε > 0, ∀ s ∈ uIcc 0 t, |s - c| ≤ ε → γ s b ≠ 0 := by
    have h1 : ∀ᶠ s in 𝓝[uIcc 0 t] c, γ s b ≠ 0 :=
      (hderiv c hc hb b).continuousWithinAt.eventually_ne hb
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨ε / 2, half_pos hε, fun s hs hsc => h2 ⟨?_, hs⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  set l := max (min 0 t) (c - ε)
  set m := min (max 0 t) (c + ε)
  have hlm : Icc l m = uIcc 0 t ∩ Icc (c - ε) (c + ε) := by
    rw [uIcc, Icc_inter_Icc]
  have hnhds : 𝓝[Icc l m] c = 𝓝[uIcc 0 t] c := by
    rw [hlm]
    exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
      (Icc_mem_nhds (by linarith) (by linarith)))
  have hcI : c ∈ Icc l m := by
    rw [hlm]
    exact ⟨hc, by constructor <;> linarith⟩
  have hsub : Icc l m ⊆ uIcc 0 t := hlm ▸ inter_subset_left
  have hsb : ∀ s ∈ Icc l m, γ s b ≠ 0 := fun s hs => by
    have h1 := (hlm ▸ hs : s ∈ uIcc 0 t ∩ Icc (c - ε) (c + ε)).2
    exact hεb s (hsub hs) (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩)
  have hd : ∀ s ∈ Icc l m, ∀ g, HasDerivWithinAt (fun r => γ r g)
      ((γ s b * γ s (P.bracket a g) - γ s a * γ s (P.bracket b g)) / γ s b ^ 2) (Icc l m) s :=
    fun s hs g => (hderiv s (hsub hs) (hsb s hs) g).mono hsub
  -- the function is constant along its flow
  have hconst : ∀ s ∈ Icc l m, γ s a = γ c a / γ c b * γ s b := by
    intro s hs
    have h1 := (convex_Icc l m).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f := fun r => γ r a / γ r b) (f' := fun _ => 0) (fun r hr => by
        refine ((hd r hr a).div (hd r hr b) (hsb r hr)).congr_deriv ?_
        have hr0 := hsb r hr
        rw [P.bracket_self, P.bracket_self, PoissonPlane.bracket_swap P a b, map_zero, map_neg]
        field_simp
        ring) (by simp) hcI hs
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
    rw [← h1, div_mul_cancel₀ _ (hsb s hs)]
  set z := γ c a / γ c b
  have h := LocalFlow.eventually_exists_flow (δ := P.bracket (a - z • b)) (P.leibniz _)
    (u := fun s => (γ s b)⁻¹) hcI
    (fun s hs => ((hd s hs b).continuousWithinAt).inv₀ (hsb s hs)) (fun g s hs => by
      refine (hd s hs g).congr_deriv ?_
      have hs0 := hsb s hs
      rw [hconst s hs, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
        map_smul, smul_eq_mul]
      field_simp)
  rw [hnhds] at h
  filter_upwards [h] with s ⟨w, Γ, h0, h1, hΓ⟩
  refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨w • (a - z • b), Γ, 1, h0, h1,
    fun g r hr => ?_⟩)
  rw [uIcc_of_le zero_le_one] at hr
  refine (hΓ g r hr).hasDerivWithinAt.congr_deriv ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]

/-- An element that vanishes on a union of symplectic leaves has brackets that vanish there. -/
theorem apply_bracket_eq_zero [Algebra.FiniteType ℂ A] {S : Set (A →ₐ[ℂ] ℂ)}
    (hS : ∀ x ∈ S, P.symplecticLeaf x ⊆ S) {e : A} (he : ∀ ψ ∈ S, ψ e = 0) (g : A)
    {χ : A →ₐ[ℂ] ℂ} (hχ : χ ∈ S) : χ (P.bracket g e) = 0 := by
  obtain ⟨K, hK, hgrow⟩ := LocalFlow.exists_growth (δ := P.bracket g) (P.leibniz g) (B := {χ})
    fun a => ⟨‖χ a‖, by simp⟩
  obtain ⟨Γ, hΓ⟩ := LocalFlow.exists_flow (P.leibniz g) (χ := χ) hK fun a => by
    obtain ⟨M, hM⟩ := hgrow a
    exact ⟨M, hM χ rfl⟩
  have h0 : Γ 0 = χ := AlgHom.ext fun a => by
    refine (hΓ 0 (by simp) a).1.unique ?_
    convert hasSum_single (f := fun n => (0 : ℂ) ^ n / (n ! : ℂ) * χ ((P.bracket g)^[n] a)) 0
      fun n hn => by simp [zero_pow hn]
    simp
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, Γ r e = 0 := by
    have h1 : ∀ᶠ r : ℝ in 𝓝 0, |r| * K < 1 :=
      ((continuous_abs.mul continuous_const).continuousAt (x := (0 : ℝ))).eventually
        (gt_mem_nhds (by simp))
    filter_upwards [h1] with r hr
    refine he _ (hS χ hχ (Relation.EqvGen.rel _ _ ⟨g, fun s => Γ s, r, by simpa using h0, rfl,
      fun a s hs => ?_⟩))
    have hs' : ‖(s : ℂ)‖ * K < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have : |s| ≤ |r| := by simpa using abs_sub_left_of_mem_uIcc hs
      exact (mul_le_mul_of_nonneg_right this hK.le).trans_lt hr
    exact (hΓ s hs' a).2.comp_ofReal.hasDerivWithinAt
  have h2 : HasDerivAt (fun r : ℝ => Γ r e) (Γ 0 (P.bracket g e)) 0 := by
    have := (hΓ 0 (by simp) e).2
    exact HasDerivAt.comp_ofReal (by rwa [Complex.ofReal_zero])
  rw [h0] at h2
  exact h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hsmall)

/-- **A flow of an element of the algebra is a flow of a regular function** on each union of
symplectic leaves. -/
theorem flowOn_of_hasDerivWithinAt [Algebra.FiniteType ℂ A] {S : Set (A →ₐ[ℂ] ℂ)}
    (hS : ∀ x ∈ S, P.symplecticLeaf x ⊆ S) {h : A} {γ : ℝ → A →ₐ[ℂ] ℂ} {t : ℝ} (h0 : γ 0 ∈ S)
    (hγ : ∀ g : A, ∀ s ∈ uIcc 0 t,
      HasDerivWithinAt (fun r => γ r g) (γ s (P.bracket h g)) (uIcc 0 t) s) :
    P.FlowOn S (γ 0) (γ t) := by
  refine ⟨fun ψ => ψ h, fun χ _ => ⟨h, 1, by simp, fun ψ _ _ => by simp⟩, γ, t, rfl, rfl,
    fun s hs => ?_⟩
  have hsub : uIcc 0 s ⊆ uIcc 0 t := uIcc_subset_uIcc left_mem_uIcc hs
  have hsS : γ s ∈ S := hS _ h0 (Relation.EqvGen.rel _ _ ⟨h, γ, s, rfl, rfl,
    fun g r hr => (hγ g r (hsub hr)).mono hsub⟩)
  refine ⟨hsS, fun a b hb hab g => (hγ g s hs).congr_deriv ?_⟩
  -- `a - h b` vanishes on `S` where `b` does not
  have hab' : ∀ ψ ∈ S, ψ ((a - h * b) * b) = 0 := fun ψ hψ => by
    rw [map_mul, mul_eq_zero]
    refine (eq_or_ne (ψ b) 0).symm.imp_left fun hb0 => ?_
    rw [map_sub, map_mul, show ψ h = ψ a / ψ b from hab ψ hψ hb0, div_mul_cancel₀ _ hb0, sub_self]
  have h1 := apply_bracket_eq_zero hS hab' g hsS
  have h2 : γ s a = γ s h * γ s b := by
    have := hab' _ hsS
    rw [map_mul, mul_eq_zero, or_iff_left hb, map_sub, map_mul, sub_eq_zero] at this
    exact this
  rw [P.leibniz, map_sub, P.leibniz, map_add, map_mul, map_mul, map_sub, map_add, map_mul, map_mul,
    map_sub, map_mul, h2, PoissonPlane.bracket_swap P a g, PoissonPlane.bracket_swap P b g,
    PoissonPlane.bracket_swap P h g] at h1
  simp only [map_neg] at h1
  rw [h2]
  field_simp
  refine mul_right_cancel₀ hb ?_
  linear_combination h1

/-- **The symplectic leaves of an affine Poisson variety are the orbits of the Hamiltonian flows of
the regular functions on its strata**: two points lie in one leaf if and only if they lie in one
stratum, the smooth locus of what the strata before it leave, and finitely many flows of regular
functions on this stratum lead from one to the other. -/
theorem mem_symplecticLeaf_iff_exists_stratum {A : Type*} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (P : PoissonAlgebra ℂ A) (χ χ' : A →ₐ[ℂ] ℂ) :
    χ' ∈ P.symplecticLeaf χ ↔ ∃ i, χ ∈ stratum A i ∧ χ' ∈ stratum A i ∧
      Relation.ReflTransGen (P.FlowOn (stratum A i)) χ χ' := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_mem_stratum χ
    refine ⟨i, hi, (P.mem_stratum_iff h i).1 hi, ?_⟩
    have hS : ∀ x ∈ stratum A i, P.symplecticLeaf x ⊆ stratum A i :=
      fun x hx y hy => (P.mem_stratum_iff hy i).1 hx
    have key : ∀ x y, y ∈ P.symplecticLeaf x → x ∈ stratum A i →
        Relation.ReflTransGen (P.FlowOn (stratum A i)) x y ∧
          Relation.ReflTransGen (P.FlowOn (stratum A i)) y x := by
      intro x y hxy
      induction hxy with
      | rel x y hr =>
        intro hx
        have hy := hS x hx (Relation.EqvGen.rel _ _ hr)
        obtain ⟨g, γ, t, rfl, rfl, hγ⟩ := hr
        refine ⟨.single (flowOn_of_hasDerivWithinAt hS hx hγ), .single ?_⟩
        have := flowOn_of_hasDerivWithinAt hS (h := -g) (γ := fun r => γ (t - r)) (t := t)
          (by simpa using hy) (FurtherTheory.PoissonLeaf.flow_reverse P hγ)
        simpa using this
      | refl x => exact fun _ => ⟨.refl, .refl⟩
      | symm x y hxy ih => exact fun hy => (ih (hS y hy (.symm _ _ hxy))).symm
      | trans x y z hxy _ ih₁ ih₂ =>
        intro hx
        have h1 := ih₁ hx
        have h2 := ih₂ (hS x hx hxy)
        exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
    exact (key χ χ' h hi).1
  · rintro ⟨i, -, -, h⟩
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hr ih => exact Relation.EqvGen.trans _ _ _ ih hr.mem_symplecticLeaf

end PoissonAlgebra

end
