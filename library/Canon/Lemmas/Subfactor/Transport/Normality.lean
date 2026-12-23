import Canon.Lemmas.Subfactor.Transport.Order
import Canon.Lemmas.VonNeumann.TraceStarEquiv
import Canon.Lemmas.VonNeumann.TypeIIOneTrace

/-!
# An isomorphic image of a factor of type II₁ is a factor of type II₁

A star-isomorphism of von Neumann algebras is an order isomorphism, so it carries the supremum of
an increasing family of projections to the supremum.  Hence a vector functional of the target,
pulled back to a factor `M` with trace `τ`, is on some corner `e M e` nonzero and dominated by a
multiple of `τ`; there it is `τ (h ·)`, and algebraic simplicity of `M` writes `τ` carried to the
target as a finite sum of matrix coefficients.

## Main statements

* `VonNeumannAlgebra.IsTrace.exists_isTrace_of_starAlgEquiv`: a trace is carried to a trace by an
  arbitrary star-isomorphism.
* `VonNeumannAlgebra.IsIIOneFactor.of_starAlgEquiv`: so an isomorphic copy of a factor of type II₁
  is one.
-/

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {Q : VonNeumannAlgebra K} {τ : (H →L[ℂ] H) → ℂ}

/-- A positive operator below one that is killed by a self-adjoint `p` is killed by `p`. -/
theorem mul_eq_zero_of_nonneg_of_le {a b p : H →L[ℂ] H} (ha : 0 ≤ a) (hab : a ≤ b)
    (hp : IsSelfAdjoint p) (hbp : b * p = 0) : a * p = 0 ∧ p * a = 0 := by
  have h1 : p * a * p = 0 := by
    refine le_antisymm ?_ (hp.conjugate_nonneg ha)
    have h := hp.conjugate_le_conjugate hab
    rwa [mul_assoc p b p, hbp, mul_zero] at h
  have hs : CFC.sqrt a * p = 0 := by
    refine (CStarRing.star_mul_self_eq_zero_iff _).1 ?_
    rw [star_mul, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, hp.star_eq, mul_assoc,
      ← mul_assoc (CFC.sqrt a), CFC.sqrt_mul_sqrt_self a ha, ← mul_assoc, h1]
  have h2 : a * p = 0 := by rw [← CFC.sqrt_mul_sqrt_self a ha, mul_assoc, hs, mul_zero]
  refine ⟨h2, ?_⟩
  have h := congrArg star h2
  rwa [star_mul, hp.star_eq, (IsSelfAdjoint.of_nonneg ha).star_eq, star_zero] at h

/-- The least upper bound of a directed family of projections is a projection. -/
theorem isStarProjection_of_isLUB {s : Set (H →L[ℂ] H)} (hs : ∀ p ∈ s, IsStarProjection p)
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) {P : H →L[ℂ] H} (hP : IsLUB s P) :
    IsStarProjection P := by
  obtain ⟨p₀, hp₀⟩ := hne
  have hsa : IsSelfAdjoint P := IsSelfAdjoint.of_nonneg ((hs p₀ hp₀).nonneg.trans (hP.1 hp₀))
  have : Nonempty s := ⟨⟨p₀, hp₀⟩⟩
  have : IsDirected s (· ≤ ·) := ⟨fun a b => by
    obtain ⟨c, hc, hac, hbc⟩ := hdir a a.2 b b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  refine ⟨ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_, hsa⟩
  have hlim := tendsto_apply_of_isLUB ⟨p₀, hp₀⟩ hdir hP
  have h1 : ⟪P y, P x⟫_ℂ = ⟪y, P x⟫_ℂ :=
    tendsto_nhds_unique ((hlim y).inner (hlim x))
      ((tendsto_const_nhds.inner (hlim x)).congr fun p => by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          (hs p p.2).isSelfAdjoint.star_eq]
        exact congrArg (fun T : H →L[ℂ] H => ⟪y, T x⟫_ℂ)
          (hs p p.2).isIdempotentElem.eq.symm)
  rw [← h1]
  change ⟪y, P (P x)⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]

/-- A nonempty set of projections of `M` that contains the suprema of its chains has a maximal
element. -/
theorem exists_maximal_isStarProjection (S : Set (H →L[ℂ] H))
    (hS : ∀ p ∈ S, p ∈ M ∧ IsStarProjection p) (hne : S.Nonempty)
    (hclosed : ∀ c ⊆ S, c.Nonempty → DirectedOn (· ≤ ·) c → ∀ P ∈ M, IsStarProjection P →
      IsLUB c P → P ∈ S) : ∃ P ∈ S, ∀ q ∈ S, P ≤ q → q = P := by
  obtain ⟨p₀, hp₀⟩ := hne
  have ih : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hchain y hy
    have hproj : ∀ p ∈ c, IsStarProjection p := fun p hp => (hS p (hcS hp)).2
    obtain ⟨P, hP, -⟩ := exists_isLUB_and_tendsto_apply ⟨y, hy⟩ hchain.directedOn
      ⟨1, fun p hp => (hproj p hp).le_one⟩
    exact ⟨P, hclosed c hcS ⟨y, hy⟩ hchain.directedOn P
      (mem_of_isLUB M (fun p hp => (hS p (hcS hp)).1) ⟨y, hy⟩ hchain.directedOn hP)
      (isStarProjection_of_isLUB hproj ⟨y, hy⟩ hchain.directedOn hP) hP, fun z hz => hP.1 hz⟩
  obtain ⟨P, -, hPS, hmax⟩ := zorn_le_nonempty₀ S ih p₀ hp₀
  exact ⟨P, hPS, fun q hq hPq => le_antisymm (hmax hq hPq) hPq⟩

/-- A trace is normal: a bound on the members of a directed family bounds the supremum. -/
theorem IsTrace.re_le_of_isLUB (hτ : M.IsTrace τ) {s : Set (H →L[ℂ] H)} (hs : s ⊆ M)
    (hs0 : ∀ p ∈ s, 0 ≤ p) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) {P : H →L[ℂ] H}
    (hP : IsLUB s P) {c : ℝ} (hc : ∀ p ∈ s, (τ p).re ≤ c) : (τ P).re ≤ c := by
  obtain ⟨⟨ξ, hξ, hval⟩, -⟩ := hτ
  have : Nonempty s := hne.to_subtype
  have : IsDirected s (· ≤ ·) := ⟨fun a b => by
    obtain ⟨d, hd, had, hbd⟩ := hdir a a.2 b b.2
    exact ⟨⟨d, hd⟩, had, hbd⟩⟩
  rw [hval P (mem_of_isLUB M hs hne hdir hP), Complex.re_tsum (summable_inner_self_apply hξ P)]
  have hnn : ∀ T : H →L[ℂ] H, 0 ≤ T → ∀ n, 0 ≤ (⟪ξ n, T (ξ n)⟫_ℂ).re := fun T hT n =>
    ((ContinuousLinearMap.nonneg_iff_isPositive T).1 hT).re_inner_nonneg_right (ξ n)
  obtain ⟨p₀, hp₀⟩ := hne
  have hP0 : 0 ≤ P := (hs0 p₀ hp₀).trans (hP.1 hp₀)
  refine Real.tsum_le_of_sum_range_le (hnn P hP0) fun m => ?_
  have hlim : Tendsto (fun p : s => ∑ n ∈ Finset.range m, (⟪ξ n, (p : H →L[ℂ] H) (ξ n)⟫_ℂ).re)
      atTop (𝓝 (∑ n ∈ Finset.range m, (⟪ξ n, P (ξ n)⟫_ℂ).re)) :=
    tendsto_finsetSum _ fun n _ => (Complex.continuous_re.tendsto _).comp
      (tendsto_const_nhds.inner (tendsto_apply_of_isLUB ⟨p₀, hp₀⟩ hdir hP (ξ n)))
  refine le_of_tendsto hlim (Eventually.of_forall fun p => le_trans ?_ (hc p p.2))
  rw [hval p (hs p.2), Complex.re_tsum (summable_inner_self_apply hξ _)]
  exact ((Complex.reCLM.summable (summable_inner_self_apply hξ (p : H →L[ℂ] H)))).sum_le_tsum _
    fun n _ => hnn _ (hs0 p p.2) n

/-- The pullback of a vector state under a star-isomorphism. -/
noncomputable def pullVectorState (φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) (η : K) :
    M.toStarSubalgebra →ₗ[ℂ] ℂ where
  toFun a := ⟪η, (φ a : K →L[ℂ] K) η⟫_ℂ
  map_add' a b := by
    rw [_root_.map_add]
    change ⟪η, ((φ a : K →L[ℂ] K) + (φ b : K →L[ℂ] K)) η⟫_ℂ = _
    rw [add_apply, inner_add_right]
  map_smul' c a := by
    rw [_root_.map_smul]
    change ⟪η, (c • (φ a : K →L[ℂ] K)) η⟫_ℂ = _
    rw [smul_apply, inner_smul_right]
    rfl

/-- The pullback of a vector state is positive. -/
theorem pullVectorState_re_mono (φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) (η : K)
    {a b : M.toStarSubalgebra} (h : (a : H →L[ℂ] H) ≤ b) :
    (pullVectorState φ η a).re ≤ (pullVectorState φ η b).re := by
  have h1 := ((ContinuousLinearMap.nonneg_iff_isPositive _).1
    (sub_nonneg.2 ((starAlgEquiv_le_iff φ a b).2 h))).re_inner_nonneg_right η
  simp only [sub_apply, inner_sub_right, _root_.map_sub, RCLike.re_to_complex] at h1
  change (⟪η, (φ a : K →L[ℂ] K) η⟫_ℂ).re ≤ (⟪η, (φ b : K →L[ℂ] K) η⟫_ℂ).re
  linarith

/-- The pullback of a vector state is normal on directed families of projections. -/
theorem pullVectorState_re_le_of_isLUB (φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) (η : K)
    {s : Set (H →L[ℂ] H)} (hs : s ⊆ M) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    {P : H →L[ℂ] H} (hPM : P ∈ M) (hP : IsLUB s P) {c : ℝ}
    (hc : ∀ p (hp : p ∈ s), (pullVectorState φ η ⟨p, hs hp⟩).re ≤ c) :
    (pullVectorState φ η ⟨P, hPM⟩).re ≤ c := by
  set t : Set M.toStarSubalgebra := {a | (a : H →L[ℂ] H) ∈ s}
  have ht : Subtype.val '' t = s :=
    Set.Subset.antisymm (by rintro _ ⟨a, ha, rfl⟩; exact ha) fun p hp => ⟨⟨p, hs hp⟩, hp, rfl⟩
  obtain ⟨p₀, hp₀⟩ := hne
  have hdirt : DirectedOn (fun a b : M.toStarSubalgebra => (a : H →L[ℂ] H) ≤ b) t := fun a ha b hb => by
    obtain ⟨d, hd, had, hbd⟩ := hdir a ha b hb
    exact ⟨⟨d, hs hd⟩, hd, had, hbd⟩
  have hL := isLUB_starAlgEquiv φ (s := t) ⟨⟨p₀, hs hp₀⟩, hp₀⟩ hdirt (P := ⟨P, hPM⟩) (ht ▸ hP)
  set u : Set (K →L[ℂ] K) := (fun a => (φ a : K →L[ℂ] K)) '' t
  have hu : u.Nonempty := ⟨_, ⟨⟨p₀, hs hp₀⟩, hp₀, rfl⟩⟩
  have hdiru : DirectedOn (· ≤ ·) u := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨d, hd, had, hbd⟩ := hdirt a ha b hb
    exact ⟨_, ⟨d, hd, rfl⟩, (starAlgEquiv_le_iff φ a d).2 had, (starAlgEquiv_le_iff φ b d).2 hbd⟩
  have : Nonempty u := hu.to_subtype
  have : IsDirected u (· ≤ ·) := ⟨fun a b => by
    obtain ⟨d, hd, had, hbd⟩ := hdiru a a.2 b b.2
    exact ⟨⟨d, hd⟩, had, hbd⟩⟩
  refine le_of_tendsto ((Complex.continuous_re.tendsto _).comp
    (tendsto_const_nhds.inner (tendsto_apply_of_isLUB hu hdiru hL η)))
    (Eventually.of_forall fun a => ?_)
  obtain ⟨x, ⟨y, hy, rfl⟩⟩ := a
  exact hc y hy

/-- A projection `e` with a nonzero value of the pulled back vector state, below which that state
is dominated on projections by a multiple of the trace. -/
theorem IsTrace.exists_corner_projection (hτ : M.IsTrace τ)
    (φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) {η : K} (hη : η ≠ 0) :
    ∃ (e : M.toStarSubalgebra) (C : ℝ), 0 < C ∧ IsStarProjection (e : H →L[ℂ] H) ∧
      0 < (pullVectorState φ η e).re ∧ ∀ q : M.toStarSubalgebra,
        IsStarProjection (q : H →L[ℂ] H) → (q : H →L[ℂ] H) * (1 - e) = 0 →
        (pullVectorState φ η q).re ≤ C * (τ q).re := by
  set χ := pullVectorState φ η with hχdef
  have hχ0 : ∀ a : M.toStarSubalgebra, 0 ≤ (a : H →L[ℂ] H) → 0 ≤ (χ a).re := fun a ha => by
    simpa [_root_.map_zero, hχdef] using pullVectorState_re_mono φ η (a := 0) (b := a) ha
  have hχ1 : 0 < (χ 1).re := by
    change 0 < (⟪η, (φ 1 : K →L[ℂ] K) η⟫_ℂ).re
    rw [_root_.map_one]
    change 0 < (⟪η, η⟫_ℂ).re
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
    exact pow_pos (norm_pos_iff.2 hη) 2
  -- the largest projection on which the state vanishes
  obtain ⟨Z, ⟨hZ0, hZM, hZ⟩, hZmax⟩ := exists_maximal_isStarProjection (M := M)
    {p | IsStarProjection p ∧ ∃ hp : p ∈ M, (χ ⟨p, hp⟩).re ≤ 0}
    (fun p hp => ⟨hp.2.fst, hp.1⟩)
    ⟨0, IsStarProjection.zero _, zero_mem M, le_of_eq (by
      rw [show (⟨0, zero_mem M⟩ : M.toStarSubalgebra) = 0 from rfl, _root_.map_zero, Complex.zero_re])⟩
    fun c hc hne hdir P hPM hP hL => ⟨hP, hPM, pullVectorState_re_le_of_isLUB φ η
      (fun p hp => (hc hp).2.fst) hne hdir hPM hL fun p hp => (hc hp).2.snd⟩
  set f : H →L[ℂ] H := 1 - Z with hf
  have hfM : f ∈ M := sub_mem (one_mem M) hZM
  have hfP : IsStarProjection f := hZ0.one_sub
  have hsplit : (χ ⟨f, hfM⟩).re = (χ 1).re - (χ ⟨Z, hZM⟩).re := by
    rw [show (⟨f, hfM⟩ : M.toStarSubalgebra) = 1 - ⟨Z, hZM⟩ from rfl, _root_.map_sub, Complex.sub_re]
  have hfpos : 0 < (χ ⟨f, hfM⟩).re := by
    rw [hsplit]
    linarith
  have hf0 : f ≠ 0 := fun h => by
    rw [show (⟨f, hfM⟩ : M.toStarSubalgebra) = 0 from Subtype.ext h, _root_.map_zero] at hfpos
    simp at hfpos
  have hτf := hτ.re_pos_of_isStarProjection hfM hfP hf0
  set C : ℝ := (χ ⟨f, hfM⟩).re / (τ f).re + 1 with hC
  have hC0 : 0 < C := by positivity
  -- the largest projection under `f` on which the state exceeds `C τ`
  obtain ⟨P, ⟨hP0, hPM, hPf, hP⟩, hPmax⟩ := exists_maximal_isStarProjection (M := M)
    {p | IsStarProjection p ∧ ∃ hp : p ∈ M, p ≤ f ∧ C * (τ p).re ≤ (χ ⟨p, hp⟩).re}
    (fun p hp => ⟨hp.2.fst, hp.1⟩)
    ⟨0, IsStarProjection.zero _, zero_mem M, hfP.nonneg, le_of_eq (by
      rw [hτ.map_zero, show (⟨0, zero_mem M⟩ : M.toStarSubalgebra) = 0 from rfl, _root_.map_zero,
        Complex.zero_re, mul_zero])⟩
    fun c hc hne hdir P hPM hP hL => ⟨hP, hPM, hL.2 fun p hp => (hc hp).2.snd.1, by
      have hb : (τ P).re ≤ (χ ⟨P, hPM⟩).re / C :=
        hτ.re_le_of_isLUB (fun p hp => (hc hp).2.fst) (fun p hp => (hc hp).1.nonneg) hne hdir hL
          fun p hp => by
            rw [le_div_iff₀' hC0]
            exact (hc hp).2.snd.2.trans (pullVectorState_re_mono φ η (hL.1 hp))
      rwa [le_div_iff₀' hC0] at hb⟩
  have hfP' : f * P = P ∧ P * f = P := by
    have h := mul_eq_zero_of_nonneg_of_le hP0.nonneg hPf hfP.one_sub.isSelfAdjoint
      hfP.isIdempotentElem.mul_one_sub_self
    constructor
    · have h2 := h.2
      rw [sub_mul, one_mul, sub_eq_zero] at h2
      exact h2.symm
    · have h1 := h.1
      rw [mul_sub, mul_one, sub_eq_zero] at h1
      exact h1.symm
  set e : H →L[ℂ] H := f - P with he
  have heM : e ∈ M := sub_mem hfM hPM
  have heP : IsStarProjection e := hP0.sub_of_mul_eq_left hfP hfP'.2
  have hef : e ≤ f := sub_le_self _ hP0.nonneg
  have hPe : P * (1 - e) = P := by
    rw [he, mul_sub, mul_one, mul_sub, hfP'.2, hP0.isIdempotentElem.eq, sub_self, sub_zero]
  refine ⟨⟨e, heM⟩, C, hC0, heP, ?_, fun q hq hqe => ?_⟩
  · by_contra hle
    rw [not_lt] at hle
    -- then `e` would be null, hence zero, and the state would exceed `C τ` on `f`
    have hZe : Z * e = 0 := by
      rw [he, mul_sub, hf, mul_sub, mul_one, hZ0.isIdempotentElem.eq, sub_self, zero_sub,
        neg_eq_zero]
      have h := congrArg (Z * ·) hfP'.1
      simpa only [← mul_assoc, hf, hZ0.isIdempotentElem.mul_one_sub_self, zero_mul] using h.symm
    have h2 : Z + e ≤ Z → e = 0 := fun h => le_antisymm (by simpa using h) heP.nonneg
    have h3 : Z + e = Z := hZmax _ ⟨hZ0.add heP hZe, add_mem hZM heM, by
      rw [show (⟨Z + e, add_mem hZM heM⟩ : M.toStarSubalgebra) = ⟨Z, hZM⟩ + ⟨e, heM⟩ from rfl,
        _root_.map_add, Complex.add_re]
      linarith⟩ (le_add_of_nonneg_right heP.nonneg)
    have he0 : e = 0 := h2 h3.le
    have hPf' : P = f := (sub_eq_zero.1 (he ▸ he0)).symm
    subst hPf'
    rw [hC, add_mul, div_mul_cancel₀ _ hτf.ne', one_mul] at hP
    linarith
  · by_contra hlt
    rw [not_le] at hlt
    have hPq : P * (q : H →L[ℂ] H) = 0 := by
      have hqe' : (1 - e) * (q : H →L[ℂ] H) = 0 := by
        have h := congrArg star hqe
        rwa [star_mul, star_zero, hq.isSelfAdjoint.star_eq,
          heP.one_sub.isSelfAdjoint.star_eq] at h
      rw [← hPe, mul_assoc, hqe', mul_zero]
    have hqef : (q : H →L[ℂ] H) ≤ e := by
      have h1 : (q : H →L[ℂ] H) * e = q := by
        rw [mul_sub, mul_one, sub_eq_zero] at hqe
        exact hqe.symm
      have h2 : e * q = (q : H →L[ℂ] H) := by
        have h := congrArg star h1
        rwa [star_mul, hq.isSelfAdjoint.star_eq, heP.isSelfAdjoint.star_eq] at h
      have h := heP.isSelfAdjoint.conjugate_le_conjugate hq.le_one
      rwa [h2, h1, mul_one, heP.isIdempotentElem.eq] at h
    have hsum : P + q = P := hPmax _ ⟨hP0.add hq hPq, add_mem hPM q.2,
      (add_le_add le_rfl hqef).trans (le_of_eq (by rw [he, add_sub_cancel])), by
        rw [hτ.map_add hPM q.2,
          show (⟨P + q, add_mem hPM q.2⟩ : M.toStarSubalgebra) = ⟨P, hPM⟩ + q from rfl,
          _root_.map_add, Complex.add_re, Complex.add_re, mul_add]
        linarith⟩ (le_add_of_nonneg_right hq.nonneg)
    have hq0 : q = 0 := Subtype.ext (by simpa using hsum)
    rw [hq0] at hlt
    simp [hτ.map_zero] at hlt

/-- The domination extends from projections to positive operators under the corner projection:
halving `n` times writes `a` as a dyadic combination of projections up to `2⁻ⁿ e`. -/
theorem pullVectorState_re_le_of_le (hτ : M.IsTrace τ)
    (φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) (η : K) {e : M.toStarSubalgebra} {C : ℝ}
    (hC : 0 ≤ C) (he : IsStarProjection (e : H →L[ℂ] H))
    (hdom : ∀ q : M.toStarSubalgebra, IsStarProjection (q : H →L[ℂ] H) →
      (q : H →L[ℂ] H) * (1 - e) = 0 → (pullVectorState φ η q).re ≤ C * (τ q).re)
    {a : M.toStarSubalgebra} (h0 : 0 ≤ (a : H →L[ℂ] H)) (h1 : (a : H →L[ℂ] H) ≤ e) :
    (pullVectorState φ η a).re ≤ C * (τ a).re := by
  set χ := pullVectorState φ η
  have hee : (e : H →L[ℂ] H) * (1 - e) = 0 := he.isIdempotentElem.mul_one_sub_self
  have key : ∀ n : ℕ, ∀ a : M.toStarSubalgebra, 0 ≤ (a : H →L[ℂ] H) →
      (a : H →L[ℂ] H) ≤ e → (χ a).re ≤ C * (τ a).re + (χ e).re / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      intro a h0 h1
      have h2 := pullVectorState_re_mono φ η h1
      have h3 := mul_nonneg hC (hτ.re_nonneg a.2 h0)
      rw [pow_zero, div_one]
      linarith
    | succ n ih =>
      intro a h0 h1
      obtain ⟨p, hpM, hpp, hb0, hb1⟩ := exists_isStarProjection_add_self_sub M a.2 h0
        (h1.trans he.le_one)
      set b : H →L[ℂ] H := (a : H →L[ℂ] H) + a - p with hb
      have hbM : b ∈ M := sub_mem (add_mem a.2 a.2) hpM
      have h2e : ((e : H →L[ℂ] H) + e) * (1 - e) = 0 := by rw [add_mul, hee, add_zero]
      have hpe := (mul_eq_zero_of_nonneg_of_le hpp.nonneg
        ((sub_nonneg.1 hb0).trans (add_le_add h1 h1)) he.one_sub.isSelfAdjoint h2e).1
      obtain ⟨hbe, heb⟩ := mul_eq_zero_of_nonneg_of_le hb0
        ((sub_le_self _ hpp.nonneg).trans (add_le_add h1 h1)) he.one_sub.isSelfAdjoint h2e
      have hble : b ≤ e := by
        rw [mul_sub, mul_one, sub_eq_zero] at hbe
        rw [sub_mul, one_mul, sub_eq_zero] at heb
        have h := he.isSelfAdjoint.conjugate_le_conjugate hb1
        rwa [← heb, ← hbe, mul_one, he.isIdempotentElem.eq] at h
      have hχp := hdom ⟨p, hpM⟩ hpp hpe
      have hχb := ih ⟨b, hbM⟩ hb0 hble
      have hsum : a + a = ⟨b, hbM⟩ + ⟨p, hpM⟩ := Subtype.ext (by simp [hb])
      have h4 := congrArg (fun z => (χ z).re) hsum
      simp only [_root_.map_add, Complex.add_re] at h4
      have h5 : (τ a).re + (τ a).re = (τ b).re + (τ p).re := by
        rw [← Complex.add_re, ← hτ.map_add a.2 a.2, ← Complex.add_re, ← hτ.map_add hbM hpM, hb,
          sub_add_cancel]
      have h6 : (χ e).re / 2 ^ n = (χ e).re / 2 ^ (n + 1) + (χ e).re / 2 ^ (n + 1) := by
        rw [pow_succ]
        ring
      nlinarith
  have hlim : Tendsto (fun n : ℕ => C * (τ a).re + (χ e).re / 2 ^ n) atTop
      (𝓝 (C * (τ a).re + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => key n a h0 h1)

/-- A nonzero element `h` and a vector `ζ` with `τ (h x) = ⟪ζ, φ x ζ⟫ / C`: the pulled back vector
state of `ζ` is dominated by the trace. -/
theorem IsTrace.exists_mul_eq_pullVectorState (hτ : M.IsTrace τ)
    (φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) {η : K} (hη : η ≠ 0) :
    ∃ (h : H →L[ℂ] H) (ζ : K) (C : ℝ), h ∈ M ∧ h ≠ 0 ∧ ∀ x : M.toStarSubalgebra,
      (((C⁻¹ : ℝ) : ℂ) • pullVectorState φ ζ) x = τ (h * x) := by
  obtain ⟨e, C, hC, heP, hepos, hdom⟩ := hτ.exists_corner_projection φ hη
  set ζ : K := (φ e : K →L[ℂ] K) η with hζ
  have hese : star e = e := Subtype.ext heP.isSelfAdjoint.star_eq
  have hsandwich : ∀ x, pullVectorState φ ζ x = pullVectorState φ η (e * x * e) := fun x => by
    change ⟪(φ e : K →L[ℂ] K) η, (φ x : K →L[ℂ] K) ((φ e : K →L[ℂ] K) η)⟫_ℂ =
      ⟪η, (φ (e * x * e) : K →L[ℂ] K) η⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      show star (φ e : K →L[ℂ] K) = (φ e : K →L[ℂ] K) from
        congrArg Subtype.val ((StarHomClass.map_star φ e).symm.trans (congrArg φ hese)), _root_.map_mul, _root_.map_mul]
    rfl
  -- the state cut to the corner is dominated by `C τ`
  have hle : ∀ x : M.toStarSubalgebra, (pullVectorState φ ζ (star x * x)).re ≤
      C * (τ (star (x : H →L[ℂ] H) * x)).re := by
    intro x
    set y : H →L[ℂ] H := star (x : H →L[ℂ] H) * x with hy
    set c : ℝ := ‖y‖ + 1
    have hc : 0 < c := by positivity
    have hyc : y ≤ (c : ℂ) • (1 : H →L[ℂ] H) := by
      refine (IsSelfAdjoint.star_mul_self (x : H →L[ℂ] H)).le_algebraMap_norm_self.trans ?_
      rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
      exact smul_le_smul_of_nonneg_right (Complex.real_le_real.2 (le_add_of_nonneg_right zero_le_one))
        zero_le_one
    set a : M.toStarSubalgebra := ((c⁻¹ : ℝ) : ℂ) • (e * (star x * x) * e) with ha
    have hc' : (0 : ℂ) ≤ ((c⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.2 (inv_nonneg.2 hc.le)
    have ha0 : 0 ≤ (a : H →L[ℂ] H) :=
      smul_nonneg hc' (heP.isSelfAdjoint.conjugate_nonneg (_root_.star_mul_self_nonneg _))
    have ha1 : (a : H →L[ℂ] H) ≤ e := by
      have h := heP.isSelfAdjoint.conjugate_le_conjugate hyc
      rw [mul_smul_comm, mul_one, smul_mul_assoc, heP.isIdempotentElem.eq] at h
      have h2 := smul_le_smul_of_nonneg_left h hc'
      rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one,
        one_smul] at h2
    have key := pullVectorState_re_le_of_le hτ φ η hC.le heP hdom ha0 ha1
    rw [ha, _root_.map_smul, smul_eq_mul, Complex.re_ofReal_mul, ← hsandwich,
      show (((c⁻¹ : ℝ) : ℂ) • (e * (star x * x) * e) : M.toStarSubalgebra).1 =
        ((c⁻¹ : ℝ) : ℂ) • ((e : H →L[ℂ] H) * y * e) from rfl,
      hτ.map_smul _ (mul_mem (mul_mem e.2 (mul_mem (star_mem x.2) x.2)) e.2),
      Complex.re_ofReal_mul, ← mul_assoc, _root_.mul_comm C, mul_assoc,
      mul_le_mul_iff_right₀ (inv_pos.2 hc)] at key
    refine key.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    -- `τ (e x* x e) = τ (x e x*) ≤ τ (x x*) = τ (x* x)`
    have hxe : (x : H →L[ℂ] H) * e ∈ M := mul_mem x.2 e.2
    have e1 : τ ((e : H →L[ℂ] H) * y * e) = τ ((x : H →L[ℂ] H) * e * star (x : H →L[ℂ] H)) := by
      rw [show (e : H →L[ℂ] H) * y * e =
          star ((x : H →L[ℂ] H) * e) * ((x : H →L[ℂ] H) * e) by
        rw [star_mul, heP.isSelfAdjoint.star_eq, hy]
        simp only [mul_assoc], hτ.mul_comm (star_mem hxe) hxe, star_mul,
        heP.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (x : H →L[ℂ] H) (e : H →L[ℂ] H) e,
        heP.isIdempotentElem.eq]
    have hrest : 0 ≤ (x : H →L[ℂ] H) * (1 - e) * star (x : H →L[ℂ] H) :=
      star_right_conjugate_nonneg heP.one_sub.nonneg _
    have hnn := hτ.re_nonneg (mul_mem (mul_mem x.2 (sub_mem (one_mem M) e.2)) (star_mem x.2)) hrest
    rw [mul_sub, mul_one, sub_mul, hτ.map_sub (mul_mem x.2 (star_mem x.2))
      (mul_mem hxe (star_mem x.2)), Complex.sub_re, ← e1,
      ← hτ.mul_comm (star_mem x.2) x.2] at hnn
    linarith
  have hpos : ∀ x : M.toStarSubalgebra,
      pullVectorState φ ζ (star x * x) = ((‖(φ x : K →L[ℂ] K) ζ‖ ^ 2 : ℝ) : ℂ) := fun x => by
    change ⟪ζ, (φ (star x * x) : K →L[ℂ] K) ζ⟫_ℂ = _
    rw [_root_.map_mul, StarHomClass.map_star]
    change ⟪ζ, star (φ x : K →L[ℂ] K) ((φ x : K →L[ℂ] K) ζ)⟫_ℂ = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  obtain ⟨h, hhM, hh⟩ := hτ.exists_mul_eq_of_le (((C⁻¹ : ℝ) : ℂ) • pullVectorState φ ζ)
    fun x => ⟨C⁻¹ * ‖(φ x : K →L[ℂ] K) ζ‖ ^ 2, by positivity, by
      rw [inv_mul_le_iff₀ hC]
      have := hle x
      rwa [hpos, Complex.ofReal_re] at this, by
      rw [LinearMap.smul_apply, hpos, smul_eq_mul, ← Complex.ofReal_mul]⟩
  have hh0 : h ≠ 0 := fun h0 => by
    have h1 := hh 1
    rw [h0, zero_mul, hτ.map_zero, LinearMap.smul_apply, hsandwich, mul_one] at h1
    rw [show e * e = e from Subtype.ext heP.isIdempotentElem.eq, smul_eq_mul] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.re_ofReal_mul, Complex.zero_re] at h2
    exact (mul_pos (inv_pos.2 hC) hepos).ne' h2
  exact ⟨h, ζ, C, hhM, hh0, hh⟩

/-- **Any star-isomorphism carries the trace of a factor to a trace**: normality of the carried
functional is proved, not assumed. -/
theorem IsTrace.exists_isTrace_of_starAlgEquiv (hM : M.IsFactorB) (hτ : M.IsTrace τ)
    (φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) : ∃ τ', Q.IsTrace τ' := by
  classical
  -- a nonzero vector
  obtain ⟨η, hη⟩ : ∃ η : K, η ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h10 : (1 : M.toStarSubalgebra) = 0 := φ.injective (Subtype.ext
      (ContinuousLinearMap.ext fun x => by rw [hcon x, _root_.map_zero, _root_.map_zero]))
    have h2 := hτ.map_one
    rw [show (1 : H →L[ℂ] H) = 0 from congrArg Subtype.val h10, hτ.map_zero] at h2
    exact zero_ne_one h2
  obtain ⟨h, ζ, C, hhM, hh0, hh⟩ := hτ.exists_mul_eq_pullVectorState φ hη
  -- algebraic simplicity
  obtain ⟨-, m, a, b, hab⟩ := hM.one_mem_of_isTrace hτ
    {x | x ∈ M ∧ ∃ (m : ℕ) (a b : ℕ → M.toStarSubalgebra),
      x = ∑ i ∈ Finset.range m, (a i : H →L[ℂ] H) * h * b i}
    (by
      rintro x ⟨hx, m, a, b, rfl⟩ y ⟨hy, m', a', b', rfl⟩
      refine ⟨add_mem hx hy, m + m', fun i => if i < m then a i else a' (i - m),
        fun i => if i < m then b i else b' (i - m), ?_⟩
      rw [Finset.sum_range_add]
      refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i _ => ?_)
      · simp only [if_pos (Finset.mem_range.1 hi)]
      · simp only [if_neg (show ¬ m + i < m by omega), Nat.add_sub_cancel_left])
    (by
      rintro n hn x ⟨hx, m, a, b, rfl⟩
      refine ⟨mul_mem hn hx, m, fun i => ⟨n, hn⟩ * a i, b, ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc])
    (by
      rintro n hn x ⟨hx, m, a, b, rfl⟩
      refine ⟨mul_mem hx hn, m, a, fun i => b i * ⟨n, hn⟩, ?_⟩
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc])
    ⟨h, ⟨hhM, 1, fun _ => 1, fun _ => 1, by simp⟩, hhM, hh0⟩
  have hcoef : ∀ x : M.toStarSubalgebra, τ x = ∑ i ∈ Finset.range m,
      ⟪(C⁻¹ : ℂ) • (star (φ (b i)) : Q.toStarSubalgebra).1 ζ,
        (φ x : K →L[ℂ] K) ((φ (a i) : K →L[ℂ] K) ζ)⟫_ℂ := by
    intro x
    conv_lhs => rw [← one_mul (x : H →L[ℂ] H), hab, Finset.sum_mul]
    rw [hτ.map_sum _ _ fun i _ => mul_mem (mul_mem (mul_mem (a i).2 hhM) (b i).2) x.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc (a i : H →L[ℂ] H), mul_assoc (a i : H →L[ℂ] H),
      hτ.mul_comm (a i).2 (mul_mem (mul_mem hhM (b i).2) x.2), mul_assoc, mul_assoc]
    refine (hh (b i * (x * a i))).symm.trans ?_
    change ((C⁻¹ : ℝ) : ℂ) * ⟪ζ, (φ (b i * (x * a i)) : K →L[ℂ] K) ζ⟫_ℂ = _
    rw [_root_.map_mul, _root_.map_mul, inner_smul_left, Complex.ofReal_inv, _root_.map_inv₀, Complex.conj_ofReal]
    congr 1
    change ⟪ζ, (φ (b i) : K →L[ℂ] K) ((φ x : K →L[ℂ] K) ((φ (a i) : K →L[ℂ] K) ζ))⟫_ℂ =
      ⟪star (φ (b i) : K →L[ℂ] K) ζ, _⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨Ξ, hΞ⟩ := exists_vecSum_eq_sum_inner Q m
    (fun i => (C⁻¹ : ℂ) • (star (φ (b i)) : Q.toStarSubalgebra).1 ζ)
    (fun i => (φ (a i) : K →L[ℂ] K) ζ) fun y hy => by
      obtain ⟨x, (hx : φ x = ⟨y, hy⟩)⟩ := φ.surjective ⟨y, hy⟩
      have h1 := hcoef (star x * x)
      rw [_root_.map_mul, StarHomClass.map_star, hx] at h1
      exact le_of_le_of_eq (hτ.star_mul_self_nonneg x.2) h1
  have hval : ∀ x : M.toStarSubalgebra, vecSum Ξ (φ x : K →L[ℂ] K) = τ x := fun x => by
    rw [hΞ _ (φ x).2, hcoef]
  refine ⟨vecSum Ξ, ⟨fun n => Ξ n, ?_, fun x _ => vecSum_eq_tsum Ξ x⟩, ?_, fun y hy z hz => ?_,
    fun y hy h0 => ?_⟩
  · simpa using (lp.memℓp Ξ).summable (by norm_num)
  · have h1 := hval 1
    rw [_root_.map_one] at h1
    exact h1.trans hτ.map_one
  · obtain ⟨x, (hx : φ x = ⟨y, hy⟩)⟩ := φ.surjective ⟨y, hy⟩
    obtain ⟨x', (hx' : φ x' = ⟨z, hz⟩)⟩ := φ.surjective ⟨z, hz⟩
    have h1 := hval (x * x')
    have h2 := hval (x' * x)
    rw [_root_.map_mul, hx, hx'] at h1 h2
    exact h1.trans ((hτ.mul_comm x.2 x'.2).trans h2.symm)
  · obtain ⟨x, (hx : φ x = ⟨y, hy⟩)⟩ := φ.surjective ⟨y, hy⟩
    have h1 := hval (star x * x)
    rw [_root_.map_mul, StarHomClass.map_star, hx] at h1
    have hx0 : x = 0 := Subtype.ext (hτ.eq_zero_of_star_mul_self x.2 (h1.symm.trans h0))
    rw [hx0, _root_.map_zero] at hx
    exact (congrArg Subtype.val hx).symm

/-- **An isomorphic copy of a factor of type II₁ is a factor of type II₁**, on whatever Hilbert
space it acts. -/
theorem IsIIOneFactor.of_starAlgEquiv (hM : M.IsIIOneFactor)
    (φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) : Q.IsIIOneFactor := by
  obtain ⟨hfac, hinf, τ, hτ⟩ := hM
  refine ⟨fun z hz hz' => ?_, fun hfin => hinf ?_, hτ.exists_isTrace_of_starAlgEquiv hfac φ⟩
  · obtain ⟨w, (hw : φ w = ⟨z, hz⟩)⟩ := φ.surjective ⟨z, hz⟩
    have hw' : (w : H →L[ℂ] H) ∈ M.commutant := by
      rw [mem_commutant_iff]
      intro n hn
      have h := mem_commutant_iff.1 hz' _ (φ ⟨n, hn⟩).2
      rw [show z = (φ w : K →L[ℂ] K) from (congrArg Subtype.val hw).symm] at h
      refine congrArg Subtype.val (φ.injective (?_ : φ (⟨n, hn⟩ * w) = φ (w * ⟨n, hn⟩)))
      rw [_root_.map_mul, _root_.map_mul]
      exact Subtype.ext h
    obtain ⟨c, hc⟩ := hfac w w.2 hw'
    refine ⟨c, ?_⟩
    rw [show z = (φ w : K →L[ℂ] K) from (congrArg Subtype.val hw).symm, show w = c • (1 : M.toStarSubalgebra) from Subtype.ext hc,
      _root_.map_smul, _root_.map_one]
    rfl
  · exact Module.Finite.of_injective φ.toAlgEquiv.toLinearMap φ.injective

end VonNeumannAlgebra
