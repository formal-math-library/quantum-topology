/-
The mixed Hodge–Riemann property of a configuration from split bundles over it.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Lefschetz
import Canon.Lemmas.QuantumGroup.Positivity.Induction.Semidefinite
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Configurations with semidefinite split bundles

For a tuple `l` of combinations of the nef generators with positive natural coefficients a model
of the split bundle with the roots `l` is a functional on the polynomials in `ζ` over the
generators that vanishes on an ideal containing the radical and `∏ (ζ - l r)`, gives `ζ ^ j` a
positive multiple of the degree and vanishes below it, and is semidefinite on the middle classes
whose product with `ζ` lies in the ideal.  Such models give the mixed Hodge–Riemann property on
the ample cone.

* `HodgeRiemann.Configuration.natClass`: the combinations with natural coefficients.
* `HodgeRiemann.Configuration.IsValidWith.isMixedHR_of_bundle`: the mixed property.
-/

open Polynomial

namespace HodgeRiemann

/-- The Chern class below the top one of rescaled roots. -/
theorem coeff_one_prod_smul {A : Type*} [CommRing A] [Algebra ℝ A] {j : ℕ} {s : ℝ} (hs : s ≠ 0)
    (a : Fin (j + 1) → A) :
    (∏ r, (X - C (s • a r))).coeff 1 = s ^ j • (∏ r, (X - C (a r))).coeff 1 := by
  have h : (∏ r, (X - C (s • a r))).comp (C (algebraMap ℝ A s) * X) =
      C (algebraMap ℝ A s ^ (j + 1)) * ∏ r, (X - C (a r)) := by
    simp only [prod_comp, sub_comp, X_comp, C_comp, mul_comp, Algebra.smul_def, C_mul, ← mul_sub,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, C_pow]
  have h1 := congrArg (coeff · 1) h
  simp only [comp_C_mul_X_coeff, coeff_C_mul, pow_one, ← map_pow] at h1
  rw [mul_comm, ← Algebra.smul_def, ← Algebra.smul_def, pow_succ', ← smul_smul] at h1
  exact smul_right_injective A hs h1

namespace Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V) {k : ℕ}
  (arr : Fin k → c.Arrow)

/-- A combination of the nef generators with natural coefficients. -/
noncomputable def natClass (t : c.Gen → ℕ) : MvPolynomial c.Gen ℝ :=
  ∑ x, (t x : ℝ) • c.coneGen arr x

variable {c arr}

theorem natClass_smul (m : ℕ) (t : c.Gen → ℕ) :
    c.natClass arr (m • t) = (m : ℝ) • c.natClass arr t := by
  simp [natClass, Finset.smul_sum, smul_smul]

theorem mk_natClass_mem_ampleCone {t : c.Gen → ℕ} (ht : ∀ x, 0 < t x) :
    Ideal.Quotient.mk (c.radical arr) (c.natClass arr t) ∈ c.ampleCone arr :=
  ⟨fun x => t x, fun x => Nat.cast_pos.2 (ht x), by
    rw [natClass, ← Ideal.Quotient.mkₐ_eq_mk ℝ, map_sum]
    simp only [map_smul]⟩

/-- The ample classes are positive combinations of classes with positive natural coefficients
that span the degree `1`. -/
theorem IsValidWith.exists_natClass_combination (h : c.IsValidWith arr)
    {v : c.CohomologyRing arr} (hv : v ∈ c.ampleCone arr) :
    ∃ (n : ℕ) (q : Fin n → c.CohomologyRing arr) (δ : Fin n → ℝ),
      (∀ r, q r ∈ {l | ∃ t : c.Gen → ℕ, (∀ x, 0 < t x) ∧
        l = Ideal.Quotient.mk _ (c.natClass arr t)}) ∧
      (∀ r, 0 < δ r) ∧ v = ∑ r, δ r • q r ∧
      h.lefschetz.gr 1 ≤ Submodule.span ℝ (Set.range q) := by
  classical
  obtain ⟨u, hu, rfl⟩ := hv
  set e := (Fintype.equivFin c.Gen).symm with he
  set w : Fin (Fintype.card c.Gen) → c.CohomologyRing arr := fun r =>
    Ideal.Quotient.mk _ (c.coneGen arr (e r)) with hw
  obtain ⟨η, δ, hη, hδ, hsum, hspan⟩ := exists_rat_combination w fun r => hu (e r)
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = η.num := ⟨η.num.toNat, Int.toNat_of_nonneg (by
    exact (Rat.num_pos.2 hη).le)⟩
  have hden : (0 : ℝ) < η.den := Nat.cast_pos.2 η.den_pos
  have hηcast : (η : ℝ) = p / η.den := by
    rw [Rat.cast_def, ← hp, Int.cast_natCast]
  set T : Fin (Fintype.card c.Gen) → c.Gen → ℕ := fun r x =>
    (if x = e r then η.den else 0) + p with hT
  have hq : ∀ r, Ideal.Quotient.mk (c.radical arr) (c.natClass arr (T r)) =
      (η.den : ℝ) • (w r + (η : ℝ) • ∑ r', w r') := by
    intro r
    simp only [natClass, hT, Nat.cast_add, add_smul, Finset.sum_add_distrib, Nat.cast_ite,
      Nat.cast_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.smul_sum]
    rw [← Ideal.Quotient.mkₐ_eq_mk ℝ, map_add, map_smul, map_smul, map_sum, smul_add, smul_smul,
      hηcast, mul_div_cancel₀ _ hden.ne',
      ← e.sum_comp fun x => Ideal.Quotient.mkₐ ℝ (c.radical arr) (c.coneGen arr x)]
    rfl
  refine ⟨_, fun r => Ideal.Quotient.mk _ (c.natClass arr (T r)), fun r => δ r / η.den,
    fun r => ⟨T r, fun x => ?_, rfl⟩, fun r => div_pos (hδ r) hden, ?_, ?_⟩
  · have : 0 < η.num := Rat.num_pos.2 hη
    simp only [hT]
    omega
  · simp only [hq, smul_smul, div_mul_cancel₀ _ hden.ne']
    rw [← hsum, ← e.sum_comp]
  · refine (gradePiece_one_le.trans ?_).trans (hspan.trans (Submodule.span_le.2 ?_))
    · exact Submodule.span_mono (by
        rintro _ ⟨x, rfl⟩
        exact ⟨e.symm x, by simp [hw]⟩)
    · rintro _ ⟨r, rfl⟩
      have hr := Submodule.smul_mem (Submodule.span ℝ (Set.range fun r =>
        Ideal.Quotient.mk (c.radical arr) (c.natClass arr (T r)))) (η.den : ℝ)⁻¹
        (Submodule.subset_span ⟨r, rfl⟩)
      simpa [hq, smul_smul, inv_mul_cancel₀ hden.ne'] using hr

/-- The mixed Hodge–Riemann property from models of the split bundles of natural tuples. -/
theorem IsValidWith.isMixedHR_of_bundle (h : c.IsValidWith arr)
    (hmodel : ∀ i j : ℕ, 2 * i + j = h.lefschetz.dim →
      ∀ t : Fin (j + 1) → c.Gen → ℕ, (∀ r x, 0 < t r x) →
      ∃ (E : Ideal (MvPolynomial c.Gen ℝ)[X]) (φ : (MvPolynomial c.Gen ℝ)[X] →ₗ[ℝ] ℝ) (κ : ℝ),
        0 < κ ∧ (∀ f ∈ E, φ f = 0) ∧ (∀ f ∈ c.radical arr, C f ∈ E) ∧
        (∏ r, (Polynomial.X - C (c.natClass arr (t r)))) ∈ E ∧
        (∀ a, φ (C a * Polynomial.X ^ j) = κ * c.degree arr a) ∧
        (∀ m < j, ∀ a, φ (C a * Polynomial.X ^ m) = 0) ∧
        ∀ y : (MvPolynomial c.Gen ℝ)[X], y.natDegree ≤ j →
          (∀ m ≤ j, (y.coeff m).IsHomogeneous (i + j - m)) → Polynomial.X * y ∈ E →
          0 ≤ (-1) ^ (i + j) * φ (y * y)) :
    IsMixedHR h.lefschetz (c.ampleCone arr) 1 h.lefschetz.dim := by
  classical
  set R : Set (c.CohomologyRing arr) := {l | ∃ t : c.Gen → ℕ, (∀ x, 0 < t x) ∧
    l = Ideal.Quotient.mk _ (c.natClass arr t)} with hR
  have hRK : R ⊆ c.ampleCone arr := by
    rintro _ ⟨t, ht, rfl⟩
    exact mk_natClass_mem_ampleCone ht
  set l₁ := Ideal.Quotient.mk (c.radical arr) (c.natClass arr fun _ => 1)
  refine isMixedHR_of_semidefinite h.isOpenCone_ampleCone hRK
    (l₁ := l₁) ⟨fun _ => 1, fun _ => one_pos, rfl⟩ (fun v hv => h.exists_natClass_combination hv)
    fun i j hij l hl x hx h0 => ?_
  choose T hT hlT using hl
  refine semidefinite_of_splitBundle (l₀ := l₁) fun s hs ⟨q, hq⟩ => ?_
  -- the natural tuple `(l₁, (q + 1) l)` and its classes
  set t : Fin (j + 1) → c.Gen → ℕ := Fin.cons (fun _ => 1) fun r => (q + 1) • T r with ht
  set a : Fin (j + 1) → c.CohomologyRing arr := fun r =>
    Ideal.Quotient.mk _ (c.natClass arr (t r)) with ha
  have hsa : ∀ r, (Fin.cons (s • l₁) l : Fin (j + 1) → _) r = s • a r := by
    refine Fin.cases rfl fun r => ?_
    simp only [Fin.cons_succ, ha, ht, natClass_smul, ← Ideal.Quotient.mkₐ_eq_mk ℝ, map_smul,
      smul_smul]
    rw [hq, Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ (by positivity), one_smul, hlT r,
      Ideal.Quotient.mkₐ_eq_mk]
  have hprod : (∏ r, a r) * x = 0 := by
    have h1 : ∏ r, (Fin.cons (s • l₁) l : Fin (j + 1) → _) r = s ^ (j + 1) • ∏ r, a r := by
      simp only [hsa]
      simpa using Finset.prod_smul (s := Finset.univ) (fun _ => s) a
    rw [Fin.prod_univ_succ] at h1
    simp only [Fin.cons_zero, Fin.cons_succ, smul_mul_assoc] at h1
    have h2 : s ^ (j + 1) • ((∏ r, a r) * x) = 0 := by
      rw [← smul_mul_assoc, ← h1, smul_mul_assoc, mul_comm l₁, h0, smul_zero]
    exact (smul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hs.ne')
  simp only [hsa, coeff_one_prod_smul hs.ne', smul_mul_assoc, map_smul, smul_eq_mul,
    mul_left_comm _ (s ^ j)]
  refine mul_nonneg (pow_nonneg hs.le j) ?_
  obtain ⟨E, φ, κ, hκ, hφE, hrad, hP, htop, hlow, hnn⟩ := hmodel i j hij t fun r => by
    refine Fin.cases (fun _ => by simp [ht]) (fun r x => ?_) r
    simpa [ht] using hT r x
  -- the functional of the model descends to the polynomials over the ring
  set π : (MvPolynomial c.Gen ℝ)[X] →ₐ[ℝ] (c.CohomologyRing arr)[X] :=
    Polynomial.mapAlgHom (Ideal.Quotient.mkₐ ℝ (c.radical arr)) with hπ
  have hπsurj : Function.Surjective π :=
    Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : ∀ f, π f = 0 → f ∈ E := fun f hf => by
    rw [← f.sum_monomial_eq, Polynomial.sum_def]
    refine E.sum_mem fun m _ => ?_
    rw [← C_mul_X_pow_eq_monomial]
    refine E.mul_mem_right _ (hrad _ (Ideal.Quotient.eq_zero_iff_mem.1 ?_))
    simpa [hπ] using congrArg (coeff · m) hf
  obtain ⟨σ, hσ⟩ := π.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hπsurj)
  have hσ' : ∀ f, φ (σ (π f)) = φ f := fun f => by
    rw [← sub_eq_zero, ← map_sub]
    refine hφE _ (hker _ ?_)
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hσ (π f)
  have hπC : ∀ (f : MvPolynomial c.Gen ℝ) (m : ℕ),
      π (C f * Polynomial.X ^ m) = C (Ideal.Quotient.mk _ f) * Polynomial.X ^ m := fun f m => by
    simp [hπ]
  have hπP : π (∏ r, (Polynomial.X - C (c.natClass arr (t r)))) =
      ∏ r, (Polynomial.X - C (a r)) := by
    simp [hπ, ha]
  refine splitBundle_of_functional (fun r => ?_) hx hprod (κ⁻¹ • (φ ∘ₗ σ)) (fun f => ?_)
    (fun b => ?_) (fun m hm b => ?_) fun y hy hyc hdvd => ?_
  · refine h.isOpenCone_ampleCone.subset (mk_natClass_mem_ampleCone fun x => ?_)
    refine Fin.cases (by simp [ht]) (fun r => ?_) r
    simpa [ht] using hT r x
  · obtain ⟨g, rfl⟩ := hπsurj f
    rw [← hπP, ← map_mul, LinearMap.smul_apply, LinearMap.comp_apply, hσ',
      hφE _ (E.mul_mem_right g hP), smul_zero]
  · obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← hπC, LinearMap.smul_apply, LinearMap.comp_apply, hσ', htop, smul_eq_mul,
      inv_mul_cancel_left₀ hκ.ne']
    exact (h.isRingModel_lefschetz.deg_mk g).symm
  · obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← hπC, LinearMap.smul_apply, LinearMap.comp_apply, hσ', hlow m hm, smul_zero]
  · -- a homogeneous lift of the middle class
    choose! f hf hfy using fun m hm => exists_eq_mk_of_mem_gradePiece (hyc m hm)
    set g := ∑ m ∈ Finset.range (j + 1), C (f m) * Polynomial.X ^ m with hg
    have hgc : ∀ m, g.coeff m = if m ≤ j then f m else 0 := fun m => by
      simp [hg, finsetSum_coeff]
    have hπg : π g = y := by
      rw [y.as_sum_range' (j + 1) (by omega), hg, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hπC, hfy m (by simp only [Finset.mem_range] at hm; omega), C_mul_X_pow_eq_monomial]
    rw [← hπg, ← map_mul, LinearMap.smul_apply, LinearMap.comp_apply, hσ', smul_eq_mul,
      mul_left_comm]
    refine mul_nonneg (inv_nonneg.2 hκ.le) (hnn g ?_ (fun m hm => ?_) ?_)
    · exact natDegree_le_iff_coeff_eq_zero.2 fun m hm => by rw [hgc, if_neg (by omega)]
    · rw [hgc, if_pos hm]
      exact hf m hm
    · obtain ⟨b, hb⟩ := hdvd
      obtain ⟨b, rfl⟩ := hπsurj b
      have h' : Polynomial.X * g - (∏ r, (Polynomial.X - C (c.natClass arr (t r)))) * b ∈ E :=
        hker _ (by rw [map_sub, map_mul π Polynomial.X, map_mul π (∏ r, _), hπP, hπg, ← hb]
                   simp [hπ])
      simpa using E.add_mem h' (E.mul_mem_right b hP)

end Configuration

end HodgeRiemann
