import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterPoints
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Lifting nearby points through a branched cover of affine space

If a finitely generated domain over `ℂ` is integral over a polynomial ring inside it, every point
of affine space near the image of a point of the domain has a preimage near that point.

## Main results

* `Canon.eventually_exists_algHom_near`: the points near a given one cover a neighbourhood.
-/

noncomputable section

open Filter Polynomial Topology
open Canon.CharacterVariety (exists_algHom_le_ker)

namespace Canon

/-- A root of a monic polynomial over `ℂ` is at most one more than the sum of the coefficients. -/
private theorem norm_le_of_isRoot {p : ℂ[X]} (hp : p.Monic) {z : ℂ} (hz : p.IsRoot z) :
    ‖z‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  have hsum : 0 ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  rcases le_or_gt ‖z‖ 1 with h | h
  · linarith
  obtain ⟨d, hd⟩ : ∃ d, p.natDegree = d + 1 := ⟨p.natDegree - 1, by
    have : p.natDegree ≠ 0 := fun h0 => by
      rw [eq_one_of_monic_natDegree_zero hp h0] at hz
      simp at hz
    omega⟩
  have hz' : ‖z‖ ^ (d + 1) ≤ (∑ i ∈ Finset.range (d + 1), ‖p.coeff i‖) * ‖z‖ ^ d := by
    have he := hz.eq_zero
    rw [eval_eq_sum_range, hd, Finset.sum_range_succ, ← hd, hp.coeff_natDegree, one_mul, hd] at he
    rw [← norm_pow, show z ^ (d + 1) = -∑ i ∈ Finset.range (d + 1), p.coeff i * z ^ i by
      linear_combination he, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h.le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (norm_nonneg _)
  rw [hd]
  rw [pow_succ'] at hz'
  linarith [le_of_mul_le_mul_right hz' (pow_pos (zero_lt_one.trans h) d)]

/-- Some root of a monic polynomial is as near to a point as the value there allows. -/
private theorem exists_isRoot_norm_sub_pow_le {p : ℂ[X]} (hp : p.Monic) (hd : 0 < p.natDegree)
    (c : ℂ) : ∃ z, p.IsRoot z ∧ ‖c - z‖ ^ p.natDegree ≤ ‖p.eval c‖ := by
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hne : p.roots.toFinset.Nonempty := by
    obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (s := p.roots) fun h => by
      simp [h] at hcard; omega
    exact ⟨z, Multiset.mem_toFinset.2 hz⟩
  obtain ⟨z, hz, hmin⟩ := p.roots.toFinset.exists_min_image (fun z => ‖c - z‖) hne
  refine ⟨z, (mem_roots hp.ne_zero).1 (Multiset.mem_toFinset.1 hz), ?_⟩
  rw [hsplit.eval_eq_prod_roots_of_monic hp]
  change _ ≤ normHom (α := ℂ) _
  rw [map_multiset_prod, Multiset.map_map, ← hcard, ← Multiset.prod_replicate,
    ← Multiset.map_const']
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) fun y hy =>
    hmin y (Multiset.mem_toFinset.2 hy)

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] {n : ℕ}

/-- Near a point of a branched cover of affine space every point of the base has a preimage. -/
theorem eventually_exists_algHom_near (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] R)
    (hinj : Function.Injective g) (hint : g.IsIntegral) (φ₀ : R →ₐ[ℂ] ℂ) (F : Finset R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (fun i => φ₀ (g (MvPolynomial.X i))),
      ∃ φ : R →ₐ[ℂ] ℂ, (∀ i, φ (g (MvPolynomial.X i)) = y i) ∧
        ∀ f ∈ F, ‖φ f - φ₀ f‖ < ε := by
  classical
  let _ : Algebra (MvPolynomial (Fin n) ℂ) R := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin n) ℂ) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hintA : ∀ f : R, IsIntegral (MvPolynomial (Fin n) ℂ) f := hint
  let m := fun f : R => minpoly (MvPolynomial (Fin n) ℂ) f
  let ev := fun y : Fin n → ℂ => (MvPolynomial.eval y : MvPolynomial (Fin n) ℂ →+* ℂ)
  -- the values of a point over `y` are roots of the specialised minimal polynomials
  have hover : ∀ (φ : R →ₐ[ℂ] ℂ) (y : Fin n → ℂ), (∀ i, φ (g (MvPolynomial.X i)) = y i) →
      ∀ f, ((m f).map (ev y)).IsRoot (φ f) := fun φ y hy f => by
    have he : φ.toRingHom.comp (algebraMap (MvPolynomial (Fin n) ℂ) R) = ev y :=
      MvPolynomial.ringHom_ext (fun c => by simp [ev, RingHom.algebraMap_toAlgebra])
        (fun i => by simp [ev, RingHom.algebraMap_toAlgebra, hy i])
    rw [IsRoot, eval_map, ← he]
    change eval₂ (φ.toRingHom.comp _) (φ.toRingHom f) (m f) = 0
    rw [← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := ℂ) (A := R)
  have hext : ∀ {φ ψ : R →ₐ[ℂ] ℂ}, (∀ f ∈ t, φ f = ψ f) → φ = ψ := fun h =>
    AlgHom.ext_of_adjoin_eq_top ht h
  set y₀ := fun i => φ₀ (g (MvPolynomial.X i))
  set Fib := {φ : R →ₐ[ℂ] ℂ | ∀ i, φ (g (MvPolynomial.X i)) = y₀ i}
  have hfin : Fib.Finite := by
    refine Set.Finite.of_finite_image (f := fun φ (f : t) => φ (f : R)) ?_
      fun φ _ ψ _ h => hext fun f hf => congrFun h ⟨f, hf⟩
    refine (Set.Finite.pi' fun f : t => ((m (f : R)).map (ev
        y₀)).roots.toFinset.finite_toSet).subset
      (Set.image_subset_iff.2 fun φ hφ f => ?_)
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      mem_roots (((minpoly.monic (hintA _)).map _).ne_zero)]
    exact hover φ y₀ hφ f
  -- a function that tells the given point from the others over the same point
  obtain ⟨a, ha₀, ha⟩ : ∃ a : R, φ₀ a = 1 ∧ ∀ φ ∈ Fib, φ ≠ φ₀ → φ a = 0 := by
    have hsep : ∀ φ ∈ hfin.toFinset.erase φ₀, ∃ b : R, φ₀ b = 1 ∧ φ b = 0 := fun φ hφ => by
      obtain ⟨f, hf⟩ : ∃ f, φ f ≠ φ₀ f := by
        by_contra h
        push Not at h
        exact (Finset.mem_erase.1 hφ).1 (AlgHom.ext h)
      refine ⟨(φ₀ f - φ f)⁻¹ • (f - algebraMap ℂ R (φ f)), ?_, by simp⟩
      rw [map_smul, map_sub, AlgHom.commutes, smul_eq_mul]
      exact inv_mul_cancel₀ (sub_ne_zero.2 hf.symm)
    choose! b hb hb' using hsep
    refine ⟨∏ φ ∈ hfin.toFinset.erase φ₀, b φ, ?_, fun φ hφ hne => ?_⟩
    · rw [map_prod]; exact Finset.prod_eq_one hb
    · rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hfin.mem_toFinset.2 hφ⟩)
        (hb' φ (Finset.mem_erase.2 ⟨hne, hfin.mem_toFinset.2 hφ⟩))
  -- every root of the specialised minimal polynomial of `a` is the value at a point
  have hlift : ∀ (y : Fin n → ℂ) (r : ℂ), ((m a).map (ev y)).IsRoot r →
      ∃ φ : R →ₐ[ℂ] ℂ, (∀ i, φ (g (MvPolynomial.X i)) = y i) ∧ φ a = r := by
    intro y r hr
    let E : (MvPolynomial (Fin n) ℂ)[X] →+* ℂ := eval₂RingHom (ev y) r
    let α : (MvPolynomial (Fin n) ℂ)[X] →+* R := (aeval a).toRingHom
    let _ : Algebra (MvPolynomial (Fin n) ℂ)[X] R := α.toAlgebra
    have hαint : α.IsIntegral := RingHom.IsIntegral.tower_top C α (by
      rw [show α.comp C = algebraMap (MvPolynomial (Fin n) ℂ) R from
        RingHom.ext fun p => aeval_C a p]
      exact hint)
    have : Algebra.IsIntegral (MvPolynomial (Fin n) ℂ)[X] R := ⟨hαint⟩
    have : (RingHom.ker E).IsMaximal := RingHom.ker_isMaximal_of_surjective E fun c =>
      ⟨C (MvPolynomial.C c), by simp [E, ev]⟩
    have hle : RingHom.ker (algebraMap (MvPolynomial (Fin n) ℂ)[X] R) ≤ RingHom.ker E := by
      intro p hp
      rw [RingHom.mem_ker, RingHom.algebraMap_toAlgebra] at hp
      obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd (hintA a) hp
      simp [E, ← eval_map, hr.eq_zero, m] at *
    obtain ⟨Q, hQ, hQE⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (RingHom.ker E) hle
    obtain ⟨φ, hφ⟩ := exists_algHom_le_ker (k := ℂ) hQ.ne_top
    have key : ∀ p, φ (α p) = E p := fun p => by
      have h : p - C (MvPolynomial.C (E p)) ∈ RingHom.ker E := by simp [E, ev]
      rw [← hQE] at h
      have h' := hφ _ h
      rw [RingHom.algebraMap_toAlgebra, map_sub, map_sub, sub_eq_zero] at h'
      refine h'.trans ?_
      simp [α, RingHom.algebraMap_toAlgebra]
    refine ⟨φ, fun i => ?_, ?_⟩
    · simpa [α, E, ev, RingHom.algebraMap_toAlgebra] using key (C (MvPolynomial.X i))
    · simpa [α, E] using key X
  have hdeg : ∀ y, 0 < ((m a).map (ev y)).natDegree := fun y => by
    rw [(minpoly.monic (hintA a)).natDegree_map]; exact minpoly.natDegree_pos (hintA a)
  choose r hr hr1 using fun y =>
    exists_isRoot_norm_sub_pow_le ((minpoly.monic (hintA a)).map (ev y)) (hdeg y) 1
  choose φ hφy hφa using fun y => hlift y (r y) (hr y)
  by_contra hbad
  have hne : (𝓝 y₀ ⊓ 𝓟 {y | ¬ ∀ f ∈ F, ‖φ y f - φ₀ f‖ < ε}).NeBot := by
    refine inf_principal_neBot_iff.2 fun U hU => ?_
    by_contra hU'
    refine hbad (Filter.mem_of_superset hU fun y hy => ⟨φ y, hφy y, ?_⟩)
    by_contra h
    exact hU' ⟨y, hy, h⟩
  let u : Ultrafilter (Fin n → ℂ) := Ultrafilter.of
    (𝓝 y₀ ⊓ 𝓟 {y | ¬ ∀ f ∈ F, ‖φ y f - φ₀ f‖ < ε})
  have hu : (u : Filter (Fin n → ℂ)) ≤ 𝓝 y₀ := (Ultrafilter.of_le _).trans inf_le_left
  have hcont : ∀ p : MvPolynomial (Fin n) ℂ,
      Tendsto (fun y => ev y p) u (𝓝 (ev y₀ p)) := fun p =>
    (MvPolynomial.continuous_eval (p := p)).tendsto y₀ |>.mono_left hu
  -- the values of the chosen points converge along the ultrafilter
  have hlim : ∀ f : R, ∃ c, Tendsto (fun y => φ y f) u (𝓝 c) := fun f => by
    set b := 1 + ∑ i ∈ Finset.range (m f).natDegree, (‖ev y₀ ((m f).coeff i)‖ + 1)
    have hev : ∀ᶠ y in u, φ y f ∈ Metric.closedBall (0 : ℂ) b := by
      filter_upwards [(Finset.eventually_all (Finset.range (m f).natDegree)).2 fun i _ =>
        (hcont ((m f).coeff i)).norm.eventually_le_const (lt_add_one _)] with y hy
      rw [mem_closedBall_zero_iff]
      refine (norm_le_of_isRoot ((minpoly.monic (hintA f)).map _) (hover _ y (hφy y) f)).trans ?_
      rw [(minpoly.monic (hintA f)).natDegree_map]
      refine add_le_add_right (Finset.sum_le_sum fun i hi => ?_) 1
      rw [coeff_map]
      exact hy i hi
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) b).ultrafilter_le_nhds
      (u.map fun y => φ y f) (le_principal_iff.2 hev)
    exact ⟨c, hc⟩
  choose L hL using hlim
  let Λ : R →ₐ[ℂ] ℂ :=
    { toFun := L
      map_one' := tendsto_nhds_unique (hL 1) (by simp)
      map_mul' := fun f f' => tendsto_nhds_unique (hL _) (by simpa using (hL f).mul (hL f'))
      map_zero' := tendsto_nhds_unique (hL 0) (by simp)
      map_add' := fun f f' => tendsto_nhds_unique (hL _) (by simpa using (hL f).add (hL f'))
      commutes' := fun c => tendsto_nhds_unique (hL _) (by simp) }
  have hΛfib : Λ ∈ Fib := fun i => tendsto_nhds_unique (hL _) (by
    simpa [hφy, ev] using hcont (MvPolynomial.X i))
  have hΛa : Λ a = 1 := by
    have h0 : Tendsto (fun y => ‖1 - φ y a‖ ^ (m a).natDegree) u (𝓝 0) := by
      refine squeeze_zero (fun y => by positivity) (fun y => ?_)
        (g := fun y => ‖((m a).map (ev y)).eval 1‖) ?_
      · simpa [hφa, (minpoly.monic (hintA a)).natDegree_map] using hr1 y
      · have h1 : ((m a).map (ev y₀)).eval 1 = 0 := by
          simpa [ha₀, IsRoot] using hover φ₀ y₀ (fun _ => rfl) a
        have : ∀ y, ((m a).map (ev y)).eval 1 = ev y ((m a).eval 1) := fun y => by
          simp [eval_one_map]
        simp only [this] at h1 ⊢
        simpa [h1] using (hcont ((m a).eval 1)).norm
    have h2 : Tendsto (fun y => ‖1 - φ y a‖ ^ (m a).natDegree) u
        (𝓝 (‖1 - L a‖ ^ (m a).natDegree)) := ((tendsto_const_nhds.sub (hL a)).norm).pow _
    have := eq_zero_of_pow_eq_zero (tendsto_nhds_unique h2 h0)
    exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
  have hΛ : Λ = φ₀ := by_contra fun h => one_ne_zero (hΛa ▸ ha Λ hΛfib h)
  have hclose : ∀ᶠ y in (u : Filter (Fin n → ℂ)), ∀ f ∈ F, ‖φ y f - φ₀ f‖ < ε :=
    (Finset.eventually_all F).2 fun f _ => by
      have := hL f
      rw [show L f = φ₀ f from DFunLike.congr_fun hΛ f] at this
      simpa [dist_eq_norm] using (Metric.tendsto_nhds.1 this) ε hε
  have hbad' : ∀ᶠ y in (u : Filter (Fin n → ℂ)), ¬ ∀ f ∈ F, ‖φ y f - φ₀ f‖ < ε :=
    Filter.le_principal_iff.1 ((Ultrafilter.of_le _).trans inf_le_right)
  obtain ⟨y, hy, hy'⟩ := (hclose.and hbad').exists
  exact hy' hy

end Canon
