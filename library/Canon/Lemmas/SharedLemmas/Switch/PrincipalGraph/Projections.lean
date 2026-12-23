import Canon.Lemmas.SharedLemmas.Switch.PrincipalGraph.Level
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Equivalence of projections in a level of a subfactor planar algebra

Every projection of `P (+, n)` is a sum of orthogonal minimal ones.  Minimal projections with a
non-zero element between them are equivalent, so the dimension of the space between a minimal
projection and any projection counts the summands of the second that are equivalent to the first.

## Main definitions

* `Level.mult`: the dimension of the space between two elements.

## Main results

* `Level.exists_decomposition`: decomposition into minimal projections.
* `Level.mvNEquiv_of_mul_mul_ne_zero`: a criterion for equivalence.
* `Level.tr_eq_sum_mult`: the trace as a sum over classes of minimal projections.
-/

noncomputable section

namespace SharedLemmas.Subfactor

open ShadedPlanar Module

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ}

namespace Level

variable {h : IsSubfactor O δ} {n : ℕ} {p q r : Level h n}

/-- Equivalence of projections, written in the star algebra of the level. -/
theorem mvNEquiv_iff : O.MvNEquiv p q ↔ ∃ u : Level h n, star u * u = p ∧ u * star u = q :=
  Iff.rfl

/-- The projections of the planar algebra are those of the star algebra. -/
theorem isProjection_iff : O.IsProjection p ↔ IsStarProjection p :=
  ⟨fun H => ⟨H.2, H.1⟩, fun H => ⟨H.2, H.1⟩⟩

/-- Minimal projections, written in the star algebra of the level. -/
theorem isMinimalProjection_iff : O.IsMinimalProjection p ↔ IsStarProjection p ∧ p ≠ 0 ∧
    ∀ q : Level h n, IsStarProjection q → p * q = q → q = 0 ∨ q = p :=
  and_congr isProjection_iff (and_congr Iff.rfl (forall_congr' fun q => by
    exact imp_congr (isProjection_iff (p := q)) Iff.rfl))

/-- A projection is equivalent to itself. -/
theorem mvNEquiv_refl (hp : O.IsProjection p) : O.MvNEquiv p p := by
  obtain ⟨h1, h2⟩ := isProjection_iff.1 hp
  exact mvNEquiv_iff.2 ⟨p, by rw [h2.star_eq, h1.eq], by rw [h2.star_eq, h1.eq]⟩

/-- Equivalence of projections is symmetric. -/
theorem mvNEquiv_symm (H : O.MvNEquiv p q) : O.MvNEquiv q p := by
  obtain ⟨u, h₁, h₂⟩ := mvNEquiv_iff.1 H
  exact mvNEquiv_iff.2 ⟨star u, by rwa [star_star], by rwa [star_star]⟩

/-- Equivalence of projections is transitive. -/
theorem mvNEquiv_trans (hp : O.IsProjection p) (hr : O.IsProjection r) (H : O.MvNEquiv p q)
    (H' : O.MvNEquiv q r) : O.MvNEquiv p r := by
  obtain ⟨u, h₁, h₂⟩ := mvNEquiv_iff.1 H
  obtain ⟨w, h₃, h₄⟩ := mvNEquiv_iff.1 H'
  refine mvNEquiv_iff.2 ⟨w * u, ?_, ?_⟩
  · calc star (w * u) * (w * u) = star u * (star w * w) * u := by simp only [star_mul, mul_assoc]
      _ = star u * u * (star u * u) := by simp only [h₃, ← h₂, mul_assoc]
      _ = p := by rw [h₁, (isProjection_iff.1 hp).isIdempotentElem.eq]
  · calc w * u * star (w * u) = w * (u * star u) * star w := by simp only [star_mul, mul_assoc]
      _ = w * star w * (w * star w) := by simp only [h₂, ← h₃, mul_assoc]
      _ = r := by rw [h₄, (isProjection_iff.1 hr).isIdempotentElem.eq]

/-- Equivalent projections have the same trace. -/
theorem tr_eq_of_mvNEquiv (H : O.MvNEquiv p q) : tr h n p = tr h n q := by
  obtain ⟨u, rfl, rfl⟩ := mvNEquiv_iff.1 H
  exact tr_mul_comm _ _

/-- The trace is faithful. -/
theorem eq_zero_of_star_mul_self {x : Level h n} (hx : star x * x = 0) : x = 0 := by
  by_contra h0
  obtain ⟨r, hr, he⟩ := exists_tr_star_mul_self h0
  rw [hx, map_zero] at he
  exact hr.ne' (Complex.ofReal_eq_zero.1 he.symm)

/-- A self-adjoint element has a support projection that it generates as a right multiple. -/
theorem exists_support {c : Level h n} (hsa : star c = c) :
    ∃ b, IsStarProjection (c * b) ∧ c * b * c = c := by
  let S : Submodule ℂ (Level h n) := LinearMap.range (LinearMap.mulLeft ℂ c)
  let f : S →ₗ[ℂ] S := (LinearMap.mulLeft ℂ c ∘ₗ S.subtype).codRestrict S fun x => ⟨x, rfl⟩
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext ?_
    obtain ⟨y, hy⟩ := x.2
    have h0 : c * (x : Level h n) = 0 := congrArg Subtype.val hx
    rw [LinearMap.mulLeft_apply] at hy
    apply eq_zero_of_star_mul_self
    rw [← hy] at h0 ⊢
    rw [star_mul, hsa, mul_assoc, h0, mul_zero]
  obtain ⟨⟨_, b, rfl⟩, hu⟩ := LinearMap.surjective_of_injective hinj ⟨c, ⟨1, by simp⟩⟩
  have hcu : c * (c * b) = c := congrArg Subtype.val hu
  have hu' : star (c * b) * c = c := by
    have := congrArg star hcu
    rwa [star_mul, hsa] at this
  have hsu : star (c * b) * (c * b) = c * b := by rw [← mul_assoc, hu']
  have hself : star (c * b) = c * b := by
    have := congrArg star hsu
    rw [star_mul, star_star, hsu] at this
    exact this.symm
  rw [hself] at hsu
  exact ⟨b, ⟨hsu, hself⟩, by rw [← hself, hu']⟩

/-- The compression of the algebra by a minimal projection consists of its multiples. -/
theorem exists_eq_smul (hp : O.IsMinimalProjection p) (x : Level h n) :
    ∃ c : ℂ, p * x * p = c • p := by
  obtain ⟨⟨hpp, hps⟩, hp0, hmin⟩ := isMinimalProjection_iff.1 hp
  let S : Submodule ℂ (Level h n) := LinearMap.range (LinearMap.mulLeft ℂ p)
  let f : S →ₗ[ℂ] S := (LinearMap.mulLeft ℂ (p * x * p) ∘ₗ S.subtype).codRestrict S fun y =>
    ⟨x * p * y, by simp [mul_assoc]⟩
  have : Nontrivial S := ⟨⟨⟨p, p, hpp⟩, 0, fun e => hp0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨⟨y, z, hy⟩, hv⟩ := hμ.exists_hasEigenvector
  have hpy : p * y = y := by rw [← hy, LinearMap.mulLeft_apply, ← mul_assoc, hpp.eq]
  have hxy : p * x * p * y = μ • y := congrArg Subtype.val hv.apply_eq_smul
  have hy0 : y ≠ 0 := fun e => hv.2 (Subtype.ext e)
  refine ⟨μ, sub_eq_zero.1 (by_contra fun hb => hy0 ?_)⟩
  set b := p * x * p - μ • p with hbdef
  have hby : b * y = 0 := by rw [hbdef, sub_mul, hxy, smul_mul_assoc, hpy, sub_self]
  have hbp : b * p = b := by rw [hbdef, sub_mul, smul_mul_assoc, hpp.eq, mul_assoc, hpp.eq]
  have hsa : star (star b * b) = star b * b := by rw [star_mul, star_star]
  obtain ⟨d, hd, hdc⟩ := exists_support hsa
  have hpb : p * star b = star b := by
    have := congrArg star hbp
    rwa [star_mul, hps.star_eq] at this
  rcases hmin _ hd (by rw [← mul_assoc, ← mul_assoc, hpb]) with e | e
  · rw [e, zero_mul] at hdc
    exact absurd (eq_zero_of_star_mul_self hdc.symm) hb
  · have e' := congrArg star e
    rw [star_mul, hsa, hps.star_eq] at e'
    rw [← hpy, ← e', mul_assoc, mul_assoc, hby, mul_zero, mul_zero]

/-- Minimal projections with a non-zero element between them are equivalent. -/
theorem mvNEquiv_of_mul_mul_ne_zero (hp : O.IsMinimalProjection p) (hq : O.IsMinimalProjection q)
    {y : Level h n} (hy : q * y * p ≠ 0) : O.MvNEquiv p q := by
  obtain ⟨⟨hpp, hps⟩, hp0, -⟩ := isMinimalProjection_iff.1 hp
  obtain ⟨⟨hqp, hqs⟩, -, -⟩ := isMinimalProjection_iff.1 hq
  set z := q * y * p with hz
  have hqz : q * z = z := by rw [hz, ← mul_assoc, ← mul_assoc, hqp.eq]
  have hzp : z * p = z := by rw [hz, mul_assoc, hpp.eq]
  have hzq : star z * q = star z := by
    have := congrArg star hqz
    rwa [star_mul, hqs.star_eq] at this
  have hpz : p * star z = star z := by
    have := congrArg star hzp
    rwa [star_mul, hps.star_eq] at this
  obtain ⟨c, hc⟩ := exists_eq_smul hp (star z * z)
  obtain ⟨d, hd⟩ := exists_eq_smul hq (z * star z)
  rw [← mul_assoc, hpz, mul_assoc, hzp] at hc
  rw [← mul_assoc, hqz, mul_assoc, hzq] at hd
  have hcd : d = c := by
    have h1 : z * (star z * z) = c • z := by rw [hc, mul_smul_comm, hzp]
    have h2 : z * star z * z = d • z := by rw [hd, smul_mul_assoc, hqz]
    exact smul_left_injective ℂ hy (h2.symm.trans (by rw [mul_assoc, h1]))
  obtain ⟨r, hr, hrz⟩ := exists_tr_star_mul_self hy
  obtain ⟨t, ht, htp⟩ := exists_tr_star_mul_self hp0
  rw [hps.star_eq, hpp.eq] at htp
  rw [hc, map_smul, htp, smul_eq_mul] at hrz
  set s : ℝ := Real.sqrt (r / t) with hs
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (div_pos hr ht)).ne'
  have hsc : (s : ℂ) * s = c := by
    rw [← Complex.ofReal_mul, hs, Real.mul_self_sqrt (div_pos hr ht).le, Complex.ofReal_div, ← hrz,
      mul_div_cancel_right₀ _ (by exact_mod_cast ht.ne')]
  have key : (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * c = 1 := by rw [← hsc]; field_simp
  refine mvNEquiv_iff.2 ⟨(s : ℂ)⁻¹ • z, ?_, ?_⟩
  · rw [star_smul, smul_mul_smul_comm, hc, smul_smul]
    simp [key]
  · rw [star_smul, smul_mul_smul_comm, hd, hcd, smul_smul]
    simp [key]

/-- Equivalent projections are the two supports of some element. -/
theorem exists_isometry (hp : IsStarProjection p) (hq : IsStarProjection q)
    (H : O.MvNEquiv p q) :
    ∃ v : Level h n, q * v = v ∧ v * p = v ∧ star v * v = p ∧ v * star v = q := by
  obtain ⟨u, hu, hu'⟩ := mvNEquiv_iff.1 H
  have hpp := hp.isIdempotentElem.eq
  refine ⟨u * p, ?_, by rw [mul_assoc, hpp], ?_, ?_⟩
  · rw [← hu', mul_assoc, ← mul_assoc (star u), hu, hpp]
  · rw [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star u), hu, hpp, hpp]
  · rw [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc p, hpp, ← hu, mul_assoc, hu',
      ← mul_assoc, hu', hq.isIdempotentElem.eq]

section Orthogonal

variable {ι : Type*} [Fintype ι] {e : ι → Level h n}

/-- A member of a family of orthogonal projections absorbs their sum on the right. -/
theorem mul_sum_eq_self (he : ∀ i, IsStarProjection (e i)) (horth : ∀ i j, i ≠ j → e i * e j = 0)
    (i : ι) : e i * ∑ j, e j = e i := by
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => horth i j hj.symm) (by simp),
    (he i).isIdempotentElem.eq]

/-- A member of a family of orthogonal projections absorbs their sum on the left. -/
theorem sum_mul_eq_self (he : ∀ i, IsStarProjection (e i)) (horth : ∀ i j, i ≠ j → e i * e j = 0)
    (i : ι) : (∑ j, e j) * e i = e i := by
  rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => horth j i hj) (by simp),
    (he i).isIdempotentElem.eq]

end Orthogonal

/-- Every projection is a sum of orthogonal minimal projections. -/
theorem exists_decomposition (hp : IsStarProjection p) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → Level h n), (∀ i, O.IsMinimalProjection (e i)) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧ ∑ i, e i = p := by
  generalize hd : finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ p)) = d
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    subst hd
    rcases eq_or_ne p 0 with rfl | h0
    · exact ⟨Empty, inferInstance, nofun, nofun, nofun, by simp⟩
    by_cases hmin : O.IsMinimalProjection p
    · exact ⟨Unit, inferInstance, fun _ => p, fun _ => hmin, fun i j hij => (hij rfl).elim,
        by simp⟩
    obtain ⟨q, hq, hpq, hq0, hqp⟩ :
        ∃ q : Level h n, IsStarProjection q ∧ p * q = q ∧ q ≠ 0 ∧ q ≠ p := by
      by_contra! H
      exact hmin (isMinimalProjection_iff.2
        ⟨hp, h0, fun q hq e => or_iff_not_imp_left.2 (H q hq e)⟩)
    have swap : ∀ {a : Level h n}, IsStarProjection a → p * a = a → a * p = a := by
      intro a ha hpa
      have := congrArg star hpa
      rwa [star_mul, ha.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq] at this
    have lt : ∀ {a : Level h n}, IsStarProjection a → p * a = a → a ≠ p →
        finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ a)) <
          finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ p)) := by
      intro a ha hpa hne
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ fun heq => ?_)
      · rintro _ ⟨y, rfl⟩
        exact ⟨a * y, by simp [← mul_assoc, hpa]⟩
      · obtain ⟨y, hy⟩ : p ∈ LinearMap.range (LinearMap.mulLeft ℂ a) := heq ▸ ⟨1, by simp⟩
        rw [LinearMap.mulLeft_apply] at hy
        exact hne (by rw [← swap ha hpa, ← hy, ← mul_assoc, ha.isIdempotentElem.eq])
    have hr : IsStarProjection (p - q) := hq.sub_of_mul_eq_left hp (swap hq hpq)
    obtain ⟨ι₁, _, e₁, he₁, ho₁, rfl⟩ := ih _ (lt hq hpq hqp) hq rfl
    obtain ⟨ι₂, _, e₂, he₂, ho₂, hs₂⟩ := ih _ (lt hr
      (by rw [mul_sub, hp.isIdempotentElem.eq, hpq]) fun e => hq0 (sub_eq_self.1 e)) hr rfl
    have h₁ := mul_sum_eq_self (fun i => (isMinimalProjection_iff.1 (he₁ i)).1) ho₁
    have h₁' := sum_mul_eq_self (fun i => (isMinimalProjection_iff.1 (he₁ i)).1) ho₁
    have h₂ := mul_sum_eq_self (fun i => (isMinimalProjection_iff.1 (he₂ i)).1) ho₂
    have h₂' := sum_mul_eq_self (fun i => (isMinimalProjection_iff.1 (he₂ i)).1) ho₂
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim e₁ e₂, ?_, ?_, ?_⟩
    · rintro (i | i)
      exacts [he₁ i, he₂ i]
    · rintro (i | i) (j | j) hij
      · exact ho₁ i j fun e => hij (congrArg _ e)
      · rw [Sum.elim_inl, Sum.elim_inr, ← h₁ i, ← h₂' j, hs₂, mul_assoc, ← mul_assoc (∑ i, e₁ i),
          mul_sub, swap hq hpq, hq.isIdempotentElem.eq, sub_self, zero_mul, mul_zero]
      · rw [Sum.elim_inl, Sum.elim_inr, ← h₂ i, ← h₁' j, hs₂, mul_assoc, ← mul_assoc (p - _),
          sub_mul, hpq, hq.isIdempotentElem.eq, sub_self, zero_mul, mul_zero]
      · exact ho₂ i j fun e => hij (congrArg _ e)
    · rw [Fintype.sum_sum_type]
      simp [hs₂]

/-! ### Multiplicities -/

/-- The dimension of the space `q A p` between two elements of a level. -/
def mult (q p : Level h n) : ℕ :=
  finrank ℂ (Submodule.span ℂ {z | ∃ x, q * x * p = z})

/-- The dimension does not grow when a projection on the left is replaced by an equivalent one. -/
theorem mult_le_left (hp : IsStarProjection p) (H : O.MvNEquiv p q) (a : Level h n) :
    mult p a ≤ mult q a := by
  obtain ⟨u, hu, hu'⟩ := mvNEquiv_iff.1 H
  refine (Submodule.finrank_mono (Submodule.span_le.2 ?_)).trans
    (Submodule.finrank_map_le (LinearMap.mulLeft ℂ (star u)) _)
  rintro _ ⟨x, rfl⟩
  refine ⟨q * (u * x) * a, Submodule.subset_span ⟨u * x, rfl⟩, ?_⟩
  rw [LinearMap.mulLeft_apply]
  calc star u * (q * (u * x) * a) = star u * u * (star u * u) * x * a := by
        simp only [← hu', mul_assoc]
    _ = p * x * a := by rw [hu, hp.isIdempotentElem.eq]

/-- The dimension does not grow when a projection on the right is replaced by an equivalent one. -/
theorem mult_le_right (hp : IsStarProjection p) (H : O.MvNEquiv p q) (a : Level h n) :
    mult a p ≤ mult a q := by
  obtain ⟨u, hu, hu'⟩ := mvNEquiv_iff.1 H
  refine (Submodule.finrank_mono (Submodule.span_le.2 ?_)).trans
    (Submodule.finrank_map_le (LinearMap.mulRight ℂ u) _)
  rintro _ ⟨x, rfl⟩
  refine ⟨a * (x * star u) * q, Submodule.subset_span ⟨x * star u, rfl⟩, ?_⟩
  rw [LinearMap.mulRight_apply]
  calc a * (x * star u) * q * u = a * x * (star u * u * (star u * u)) := by
        simp only [← hu', mul_assoc]
    _ = a * x * p := by rw [hu, hp.isIdempotentElem.eq]

/-- The dimension only depends on the classes of the projections. -/
theorem mult_congr {p' q' : Level h n} (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hq : IsStarProjection q) (hq' : IsStarProjection q') (H : O.MvNEquiv p p')
    (H' : O.MvNEquiv q q') : mult p q = mult p' q' :=
  le_antisymm ((mult_le_left hp H q).trans (mult_le_right hq H' p'))
    ((mult_le_left hp' (mvNEquiv_symm H) q').trans (mult_le_right hq' (mvNEquiv_symm H') p))

open Classical in
/-- The dimension of the space between a minimal projection `q` and a sum of orthogonal minimal
projections is the number of summands that are equivalent to `q`. -/
theorem mult_sum {ι : Type*} [Fintype ι] {e : ι → Level h n} (hq : O.IsMinimalProjection q)
    (he : ∀ i, O.IsMinimalProjection (e i)) (ho : ∀ i j, i ≠ j → e i * e j = 0) :
    mult q (∑ i, e i) = Fintype.card {i // O.MvNEquiv q (e i)} := by
  have he' := fun i => (isMinimalProjection_iff.1 (he i)).1
  obtain ⟨hq', hq0, -⟩ := isMinimalProjection_iff.1 hq
  choose v hv hve hvs hvq using fun i : {i // O.MvNEquiv q (e i)} =>
    exists_isometry (he' i) hq' (mvNEquiv_symm i.2)
  have hqv : ∀ i, star (v i) * q = star (v i) := fun i => by
    have := congrArg star (hv i)
    rwa [star_mul, hq'.isSelfAdjoint.star_eq] at this
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hev : e i * star (v i) = star (v i) := by
      have := congrArg star (hve i)
      rwa [star_mul, (he' i).isSelfAdjoint.star_eq] at this
    have h2 := congrArg (· * star (v i)) hg
    simp only [Finset.sum_mul, smul_mul_assoc, zero_mul] at h2
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) fun hi' => absurd hi hi', hvq] at h2
    · exact (smul_eq_zero.1 h2).resolve_right hq0
    · rw [← hve j, ← hev, mul_assoc, ← mul_assoc (e j), ho _ _ fun e => hj (Subtype.ext e),
        zero_mul, mul_zero, smul_zero]
  have hspan : Submodule.span ℂ {z | ∃ x, q * x * ∑ i, e i = z} =
      Submodule.span ℂ (Set.range v) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, Finset.mul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : O.MvNEquiv q (e i)
      · obtain ⟨c, hc⟩ := exists_eq_smul hq (x * star (v ⟨i, hi⟩))
        rw [mul_assoc q, mul_assoc x, hqv] at hc
        rw [← hvs ⟨i, hi⟩, mul_assoc q, ← mul_assoc x, ← mul_assoc q, hc, smul_mul_assoc, hv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      · rw [show q * x * e i = 0 from by_contra fun hne =>
          hi (mvNEquiv_symm (mvNEquiv_of_mul_mul_ne_zero (he i) hq hne))]
        exact Submodule.zero_mem _
    · rintro _ ⟨i, rfl⟩
      exact ⟨v i, by rw [hv, ← hve i, mul_assoc, mul_sum_eq_self he' ho]⟩
  rw [mult, hspan, finrank_span_eq_card hli]

/-- The trace of a projection is the sum of the traces of inequivalent minimal projections, each
counted with its multiplicity, if these exhaust the classes below the projection. -/
theorem tr_eq_sum_mult {J : Type*} [Fintype J] {q : J → Level h n}
    (hq : ∀ j, O.IsMinimalProjection (q j)) (hinj : ∀ j k, O.MvNEquiv (q j) (q k) → j = k)
    (hp : IsStarProjection p)
    (hall : ∀ e : Level h n, O.IsMinimalProjection e → p * e = e → ∃ j, O.MvNEquiv (q j) e) :
    tr h n p = ∑ j, (mult (q j) p : ℂ) * tr h n (q j) := by
  classical
  obtain ⟨ι, _, e, he, ho, rfl⟩ := exists_decomposition hp
  have he' := fun i => (isMinimalProjection_iff.1 (he i)).1
  have hj : ∀ j, (mult (q j) (∑ i, e i) : ℂ) * tr h n (q j) =
      ∑ i, if O.MvNEquiv (q j) (e i) then tr h n (e i) else 0 := by
    intro j
    rw [mult_sum (hq j) he ho, Fintype.card_subtype, ← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by
      split_ifs with H
      exacts [tr_eq_of_mvNEquiv H, rfl]
  rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨j, hji⟩ := hall (e i) (he i) (sum_mul_eq_self he' ho i)
  rw [Finset.sum_eq_single j (fun k _ hk => if_neg fun H => hk (hinj k j (mvNEquiv_trans (hq k).1
    (hq j).1 H (mvNEquiv_symm hji)))) (by simp), if_pos hji]

end Level

end SharedLemmas.Subfactor

end
