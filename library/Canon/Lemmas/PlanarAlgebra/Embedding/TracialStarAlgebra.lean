/-
Minimal projections of finite-dimensional star algebras with a faithful positive trace.
-/
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Minimal projections in the presence of a faithful trace

Let `A` be a finite-dimensional complex star algebra with a linear functional `τ` that satisfies
`τ (x * y) = τ (y * x)` and is positive on `star x * x` for `x ≠ 0`.  This file proves the
elementary structure theory that the principal graph of a planar algebra needs: every projection
is an orthogonal sum of minimal ones, two minimal projections are equivalent exactly when the
space `p * A * q` between them is not zero, there are finitely many classes, and every space
`P * A * q` with `q` minimal has a basis of partial isometries with orthogonal ranges; these
bases, over all classes of `q`, add up to `P`.

## Main definitions

* `PlanarEmbedding.IsPosTrace`: a faithful positive trace.
* `PlanarEmbedding.IsMinimalProj`: a minimal projection.
* `PlanarEmbedding.ProjEquiv`: equivalence of projections after Murray and von Neumann.
* `PlanarEmbedding.corner`: the space `p * A * q`.
* `PlanarEmbedding.IsFrame`: orthogonal partial isometries from `q` into `P`.
-/

noncomputable section

open Module

namespace PlanarEmbedding

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- A faithful positive trace: a tracial functional whose value on `star x * x` is a positive
real number for every `x ≠ 0`. -/
structure IsPosTrace (τ : A →ₗ[ℂ] ℂ) : Prop where
  map_mul_comm : ∀ x y, τ (x * y) = τ (y * x)
  pos : ∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ τ (star x * x) = (r : ℂ)

/-- A projection that is not zero and whose compression of the algebra consists of scalars. -/
def IsMinimalProj (p : A) : Prop :=
  IsStarProjection p ∧ p ≠ 0 ∧ ∀ x, ∃ c : ℂ, p * x * p = c • p

/-- Equivalence of projections: `p = star u * u` and `q = u * star u` for some `u`. -/
def ProjEquiv (p q : A) : Prop :=
  ∃ u, star u * u = p ∧ u * star u = q

/-- The space `p * A * q`. -/
def corner (p q : A) : Submodule ℂ A :=
  LinearMap.range (LinearMap.mulLeft ℂ p ∘ₗ LinearMap.mulRight ℂ q)

omit [StarRing A] in
/-- Membership of the space `p * A * q`. -/
theorem mem_corner {p q x : A} : x ∈ corner p q ↔ ∃ y, p * y * q = x := by
  simp [corner, LinearMap.mem_range, mul_assoc]

omit [StarRing A] in
/-- For idempotents the space `p * A * q` consists of the elements fixed by both. -/
theorem mem_corner_iff {p q x : A} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    x ∈ corner p q ↔ p * x = x ∧ x * q = x := by
  rw [mem_corner]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨by rw [← mul_assoc, ← mul_assoc, hp.eq], by rw [mul_assoc, hq.eq]⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨x, by rw [h₁, h₂]⟩

omit [StarRing A] in
/-- A product `p * y * q` lies in `p * A * q`. -/
theorem mul_mul_mem_corner (p y q : A) : p * y * q ∈ corner p q :=
  mem_corner.2 ⟨y, rfl⟩

namespace IsMinimalProj

/-- A minimal projection is a projection. -/
theorem isStarProjection {p : A} (hp : IsMinimalProj p) : IsStarProjection p := hp.1

/-- A minimal projection is not zero. -/
theorem ne_zero {p : A} (hp : IsMinimalProj p) : p ≠ 0 := hp.2.1

/-- The space `p * A * p` of a minimal projection is spanned by `p`. -/
theorem exists_smul {p : A} (hp : IsMinimalProj p) {x : A} (h : p * x = x) (h' : x * p = x) :
    ∃ c : ℂ, x = c • p := by
  obtain ⟨c, hc⟩ := hp.2.2 x
  exact ⟨c, by rw [← hc, h, h']⟩

/-- A projection below a minimal one is zero or equal to it. -/
theorem eq_zero_or_eq {p u : A} (hp : IsMinimalProj p) (hu : IsIdempotentElem u)
    (hpu : p * u = u) (hup : u * p = u) : u = 0 ∨ u = p := by
  obtain ⟨c, rfl⟩ := hp.exists_smul hpu hup
  have h : (c * c) • p = c • p := by
    have := hu.eq
    rwa [smul_mul_smul_comm, hp.1.isIdempotentElem.eq] at this
  have hc : c * c = c := smul_left_injective ℂ hp.ne_zero h
  rcases eq_or_ne c 0 with h0 | h0
  · exact Or.inl (by rw [h0, zero_smul])
  · exact Or.inr (by rw [mul_left_eq_self₀.1 hc |>.resolve_right h0, one_smul])

end IsMinimalProj

namespace ProjEquiv

omit [Algebra ℂ A] in
/-- A projection is equivalent to itself. -/
theorem refl {p : A} (hp : IsStarProjection p) : ProjEquiv p p :=
  ⟨p, by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq],
    by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]⟩

omit [Algebra ℂ A] in
/-- Equivalence is symmetric. -/
theorem symm {p q : A} (h : ProjEquiv p q) : ProjEquiv q p := by
  obtain ⟨u, h₁, h₂⟩ := h
  exact ⟨star u, by rwa [star_star], by rwa [star_star]⟩

omit [Algebra ℂ A] in
/-- Equivalence of projections is transitive. -/
theorem trans {p q r : A} (hp : IsIdempotentElem p) (hr : IsIdempotentElem r)
    (h : ProjEquiv p q) (h' : ProjEquiv q r) : ProjEquiv p r := by
  obtain ⟨u, h₁, h₂⟩ := h
  obtain ⟨w, h₃, h₄⟩ := h'
  refine ⟨w * u, ?_, ?_⟩
  · calc star (w * u) * (w * u) = star u * (star w * w) * u := by
          simp only [star_mul, mul_assoc]
      _ = star u * u * (star u * u) := by simp only [h₃, ← h₂, mul_assoc]
      _ = p := by rw [h₁, hp.eq]
  · calc w * u * star (w * u) = w * (u * star u) * star w := by
          simp only [star_mul, mul_assoc]
      _ = w * star w * (w * star w) := by simp only [h₂, ← h₃, mul_assoc]
      _ = r := by rw [h₄, hr.eq]

end ProjEquiv

namespace IsPosTrace

variable {τ : A →ₗ[ℂ] ℂ} (hτ : IsPosTrace τ)
include hτ

/-- The trace is faithful. -/
theorem star_mul_self_eq_zero {x : A} : star x * x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
  by_contra hx
  obtain ⟨r, hr, he⟩ := hτ.pos x hx
  rw [h, map_zero] at he
  exact hr.ne' (Complex.ofReal_eq_zero.1 he.symm)

/-- Equivalent projections have the same trace. -/
theorem map_projEquiv {p q : A} (h : ProjEquiv p q) : τ p = τ q := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact hτ.map_mul_comm _ _

/-- A projection that is not zero has positive trace. -/
theorem exists_map_eq_pos {p : A} (hp : IsStarProjection p) (h0 : p ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ τ p = (r : ℂ) := by
  obtain ⟨r, hr, he⟩ := hτ.pos p h0
  exact ⟨r, hr, by rwa [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at he⟩

/-- The trace of a projection that is not zero does not vanish. -/
theorem map_ne_zero {p : A} (hp : IsStarProjection p) (h0 : p ≠ 0) : τ p ≠ 0 := by
  obtain ⟨r, hr, he⟩ := hτ.exists_map_eq_pos hp h0
  rw [he]
  exact_mod_cast hr.ne'

/-- The trace of a projection is a real number that is not negative. -/
theorem exists_map_eq_nonneg {p : A} (hp : IsStarProjection p) :
    ∃ r : ℝ, 0 ≤ r ∧ τ p = (r : ℂ) := by
  rcases eq_or_ne p 0 with rfl | h0
  · exact ⟨0, le_rfl, by simp⟩
  · obtain ⟨r, hr, he⟩ := hτ.exists_map_eq_pos hp h0
    exact ⟨r, hr.le, he⟩

/-- A partial isometry with initial projection `p` is unchanged by `p` on the right. -/
theorem mul_eq_self {u p : A} (hp : IsStarProjection p) (h : star u * u = p) : u * p = u := by
  have e1 : star u * (u * p) = p := by rw [← mul_assoc, h, hp.isIdempotentElem.eq]
  have e2 : p * star u * u = p := by rw [mul_assoc, h, hp.isIdempotentElem.eq]
  have e3 : p * star u * (u * p) = p := by rw [mul_assoc, e1, hp.isIdempotentElem.eq]
  have h0 : star (u - u * p) * (u - u * p) = 0 := by
    rw [star_sub, star_mul, hp.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub, h, e1, e2, e3]
    abel
  exact (sub_eq_zero.1 (hτ.star_mul_self_eq_zero.1 h0)).symm

/-- A partial isometry with final projection `q` is unchanged by `q` on the left. -/
theorem mul_eq_self_left {u q : A} (hq : IsStarProjection q) (h : u * star u = q) :
    q * u = u := by
  have h2 := congrArg star (hτ.mul_eq_self (u := star u) hq (by rwa [star_star]))
  rwa [star_mul, star_star, hq.isSelfAdjoint.star_eq] at h2

/-- If some `q * y * p` between two minimal projections is not zero, they are equivalent. -/
theorem projEquiv_of_mul_mul_ne_zero [StarModule ℂ A] {p q y : A} (hp : IsMinimalProj p)
    (hq : IsMinimalProj q) (hy : q * y * p ≠ 0) : ProjEquiv p q := by
  obtain ⟨hpp, -, hpmin⟩ := hp
  obtain ⟨hqq, -, hqmin⟩ := hq
  set z := q * y * p with hz
  obtain ⟨c, hc⟩ := hpmin (star y * q * y)
  obtain ⟨d, hd⟩ := hqmin (y * p * star y)
  have hzz : star z * z = c • p := by
    rw [← hc, hz, star_mul, star_mul, hpp.isSelfAdjoint.star_eq, hqq.isSelfAdjoint.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc q q, hqq.isIdempotentElem.eq]
  have hzz' : z * star z = d • q := by
    rw [← hd, hz, star_mul, star_mul, hpp.isSelfAdjoint.star_eq, hqq.isSelfAdjoint.star_eq]
    simp only [mul_assoc]
    rw [← mul_assoc p p, hpp.isIdempotentElem.eq]
  have hqz : q * z = z := by
    rw [hz, ← mul_assoc, ← mul_assoc, hqq.isIdempotentElem.eq]
  have hzp : z * p = z := by rw [hz, mul_assoc, hpp.isIdempotentElem.eq]
  have hcd : d = c := by
    have h1 : z * (star z * z) = c • z := by rw [hzz, mul_smul_comm, hzp]
    have h2 : z * star z * z = d • z := by rw [hzz', smul_mul_assoc, hqz]
    exact smul_left_injective ℂ hy (h2.symm.trans (by rw [mul_assoc, h1]))
  obtain ⟨r, hr, hrz⟩ := hτ.pos z hy
  have hp0 : p ≠ 0 := fun h => hy (by rw [hz, h, mul_zero])
  obtain ⟨t, ht, htp⟩ := hτ.exists_map_eq_pos hpp hp0
  rw [hzz, map_smul, htp, smul_eq_mul] at hrz
  have hc' : c = ((r / t : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff (by exact_mod_cast ht.ne'), hrz]
  have hs : (0 : ℝ) < r / t := div_pos hr ht
  set s : ℝ := Real.sqrt (r / t) with hsdef
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hs).ne'
  have hsq : (s : ℂ) * s = c := by
    rw [hc', ← Complex.ofReal_mul, hsdef, Real.mul_self_sqrt hs.le]
  have key : ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) * c = 1 := by rw [← hsq]; field_simp
  refine ⟨(s : ℂ)⁻¹ • z, ?_, ?_⟩
  · rw [star_smul, smul_mul_smul_comm, hzz, smul_smul]
    simp [key]
  · rw [star_smul, smul_mul_smul_comm, hzz', hcd, smul_smul]
    simp [key]

/-- Between minimal projections that are not equivalent there is only zero. -/
theorem mul_mul_eq_zero_of_not_projEquiv [StarModule ℂ A] {p q : A} (hp : IsMinimalProj p)
    (hq : IsMinimalProj q) (h : ¬ ProjEquiv p q) (y : A) : p * y * q = 0 := by
  by_contra hy
  exact h (hτ.projEquiv_of_mul_mul_ne_zero hq hp hy).symm

/-- A self-adjoint element has a support projection that it generates as a right multiple. -/
theorem exists_support [FiniteDimensional ℂ A] {c : A} (hsa : star c = c) :
    ∃ b, IsStarProjection (c * b) ∧ c * b * c = c := by
  let S : Submodule ℂ A := LinearMap.range (LinearMap.mulLeft ℂ c)
  let f : S →ₗ[ℂ] S := (LinearMap.mulLeft ℂ c ∘ₗ S.subtype).codRestrict S fun x => ⟨x, rfl⟩
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext ?_
    obtain ⟨y, hy⟩ := x.2
    have h : c * (x : A) = 0 := congrArg Subtype.val hx
    rw [LinearMap.mulLeft_apply] at hy
    apply hτ.star_mul_self_eq_zero.1
    rw [← hy] at h ⊢
    rw [star_mul, hsa, mul_assoc, h, mul_zero]
  obtain ⟨⟨_, b, rfl⟩, hu⟩ :=
    LinearMap.surjective_of_injective hinj ⟨c, ⟨1, by simp⟩⟩
  have hcu : c * (c * b) = c := congrArg Subtype.val hu
  have hu' : star (c * b) * c = c := by
    have := congrArg star hcu
    rwa [star_mul, hsa] at this
  have hsu : star (c * b) * (c * b) = c * b := by rw [← mul_assoc, hu']
  have hself : star (c * b) = c * b := by
    have := congrArg star hsu
    rw [star_mul, star_star, hsu] at this
    exact this.symm
  refine ⟨b, ⟨?_, hself⟩, by rw [← hself, hu']⟩
  rw [hself] at hsu
  exact hsu

/-- A projection that is neither zero nor minimal has a smaller projection below it that is not
zero. -/
theorem exists_lt [StarModule ℂ A] [FiniteDimensional ℂ A] {p : A} (hp : IsStarProjection p)
    {x : A} (hx : ∀ c : ℂ, p * x * p ≠ c • p) :
    ∃ u, IsStarProjection u ∧ u ≠ 0 ∧ u ≠ p ∧ p * u = u ∧ u * p = u := by
  have hpp := hp.isIdempotentElem.eq
  set a := p * x * p with ha
  have hap : p * a = a := by rw [ha, ← mul_assoc, ← mul_assoc, hpp]
  have hap' : a * p = a := by rw [ha, mul_assoc, hpp]
  let f : corner p p →ₗ[ℂ] corner p p :=
    (LinearMap.mulLeft ℂ a ∘ₗ (corner p p).subtype).codRestrict (corner p p) fun y => by
      rw [mem_corner_iff hp.isIdempotentElem hp.isIdempotentElem]
      obtain ⟨h₁, h₂⟩ := (mem_corner_iff hp.isIdempotentElem hp.isIdempotentElem).1 y.2
      exact ⟨by simp [← mul_assoc, hap], by simp [mul_assoc, h₂]⟩
  have hp0 : p ≠ 0 := fun h => hx 0 (by rw [ha, h]; simp)
  have : Nontrivial (corner p p) :=
    ⟨⟨⟨p, mem_corner.2 ⟨p, by rw [hpp, hpp]⟩⟩, 0, fun h => hp0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨y, hy⟩ := hμ.exists_hasEigenvector
  have hy0 : (y : A) ≠ 0 := fun h => hy.2 (Subtype.ext h)
  obtain ⟨hpy, -⟩ := (mem_corner_iff hp.isIdempotentElem hp.isIdempotentElem).1 y.2
  have hay : a * (y : A) = μ • (y : A) := congrArg Subtype.val hy.apply_eq_smul
  set b := a - μ • p with hb
  have hbp : b * p = b := by rw [hb, sub_mul, hap', smul_mul_assoc, hpp]
  have hby : b * (y : A) = 0 := by rw [hb, sub_mul, hay, smul_mul_assoc, hpy, sub_self]
  have hb0 : b ≠ 0 := fun h => hx μ (sub_eq_zero.1 h)
  set c := star b * b with hc
  have hc0 : c ≠ 0 := fun h => hb0 (hτ.star_mul_self_eq_zero.1 h)
  have hsa : star c = c := by rw [hc, star_mul, star_star]
  have hpc : p * c = c := by
    rw [hc, ← mul_assoc]
    have := congrArg star hbp
    rw [star_mul, hp.isSelfAdjoint.star_eq] at this
    rw [this]
  obtain ⟨d, hd, hd'⟩ := hτ.exists_support hsa
  have hpu : p * (c * d) = c * d := by rw [← mul_assoc, hpc]
  have hup : c * d * p = c * d := by
    have := congrArg star hpu
    rwa [star_mul, hd.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq] at this
  refine ⟨c * d, hd, ?_, ?_, hpu, hup⟩
  · intro h
    rw [h, zero_mul] at hd'
    exact hc0 hd'.symm
  · intro h
    have : c * d * (y : A) = 0 := by
      rw [← hd.isSelfAdjoint.star_eq, star_mul, hsa, mul_assoc, hc, mul_assoc, hby, mul_zero,
        mul_zero]
    rw [h, hpy] at this
    exact hy0 this

omit hτ in
omit [StarRing A] in
/-- An idempotent strictly below `p` has a smaller right ideal. -/
theorem finrank_range_mulLeft_lt [FiniteDimensional ℂ A] {p u : A}
    (hu : IsIdempotentElem u) (hpu : p * u = u) (hup : u * p = u) (hne : u ≠ p) :
    finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ u)) <
      finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ p)) := by
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ ?_)
  · rintro _ ⟨y, rfl⟩
    exact ⟨u * y, by simp [← mul_assoc, hpu]⟩
  · intro h
    obtain ⟨y, hy⟩ : p ∈ LinearMap.range (LinearMap.mulLeft ℂ u) := h ▸ ⟨1, by simp⟩
    rw [LinearMap.mulLeft_apply] at hy
    exact hne (by rw [← hup, ← hy, ← mul_assoc, hu.eq])

/-- Below every projection that is not zero there is a minimal one. -/
theorem exists_isMinimalProj_le [StarModule ℂ A] [FiniteDimensional ℂ A] {p : A}
    (hp : IsStarProjection p) (h0 : p ≠ 0) :
    ∃ e, IsMinimalProj e ∧ p * e = e ∧ e * p = e := by
  generalize hn : finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ p)) = n
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    subst hn
    by_cases h : ∀ x, ∃ c : ℂ, p * x * p = c • p
    · exact ⟨p, ⟨hp, h0, h⟩, hp.isIdempotentElem.eq, hp.isIdempotentElem.eq⟩
    · push Not at h
      obtain ⟨x, hx⟩ := h
      obtain ⟨u, hu, hu0, hne, hpu, hup⟩ := hτ.exists_lt hp hx
      obtain ⟨e, he, hue, heu⟩ :=
        ih _ (finrank_range_mulLeft_lt hu.isIdempotentElem hpu hup hne) hu hu0 rfl
      refine ⟨e, he, ?_, ?_⟩
      · rw [← hue, ← mul_assoc, hpu]
      · rw [← heu, mul_assoc, hup]

/-- Every projection is a sum of mutually orthogonal minimal projections below it. -/
theorem exists_decomposition [StarModule ℂ A] [FiniteDimensional ℂ A] {p : A}
    (hp : IsStarProjection p) :
    ∃ (n : ℕ) (e : Fin n → A), (∀ i, IsMinimalProj (e i) ∧ p * e i = e i ∧ e i * p = e i) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧ ∑ i, e i = p := by
  generalize hn : finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ p)) = n
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    subst hn
    rcases eq_or_ne p 0 with rfl | h0
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
    obtain ⟨f, hf, hpf, hfp⟩ := hτ.exists_isMinimalProj_le hp h0
    have hu : IsStarProjection (p - f) := hf.1.sub_of_mul_eq_left hp hfp
    have hff := hf.1.isIdempotentElem.eq
    have hpu : p * (p - f) = p - f := by rw [mul_sub, hp.isIdempotentElem.eq, hpf]
    have hup : (p - f) * p = p - f := by rw [sub_mul, hp.isIdempotentElem.eq, hfp]
    have hne : p - f ≠ p := fun h => hf.ne_zero (by simpa using h)
    obtain ⟨n, e, he, horth, hsum⟩ :=
      ih _ (finrank_range_mulLeft_lt hu.isIdempotentElem hpu hup hne) hu rfl
    have hfu : f * (p - f) = 0 := by rw [mul_sub, hfp, hff, sub_self]
    have huf : (p - f) * f = 0 := by rw [sub_mul, hpf, hff, sub_self]
    refine ⟨n + 1, Fin.cons f e, ?_, ?_, ?_⟩
    · refine Fin.cases ⟨hf, by simpa using hpf, by simpa using hfp⟩ fun i => ?_
      obtain ⟨h₁, h₂, h₃⟩ := he i
      simp only [Fin.cons_succ]
      exact ⟨h₁, by rw [← h₂, ← mul_assoc, hpu], by rw [← h₃, mul_assoc, hup]⟩
    · refine Fin.cases ?_ fun i => ?_
      · refine Fin.cases (fun h => absurd rfl h) fun j _ => ?_
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← (he j).2.1, ← mul_assoc, hfu, zero_mul]
      · refine Fin.cases (fun _ => ?_) fun j h => ?_
        · simp only [Fin.cons_zero, Fin.cons_succ]
          rw [← (he i).2.2, mul_assoc, huf, mul_zero]
        · simp only [Fin.cons_succ]
          exact horth i j fun h' => h (by rw [h'])
    · rw [Fin.sum_univ_succ]
      simp [hsum]

/-- There are finitely many classes of minimal projections: some finite family of pairwise
inequivalent minimal projections meets all classes. -/
theorem exists_reps [StarModule ℂ A] [FiniteDimensional ℂ A] :
    ∃ s : Finset A, (∀ q ∈ s, IsMinimalProj q) ∧
      (∀ q ∈ s, ∀ q' ∈ s, ProjEquiv q q' → q = q') ∧
      ∀ p, IsMinimalProj p → ∃ q ∈ s, ProjEquiv p q := by
  classical
  obtain ⟨n, e, he, -, hsum⟩ := hτ.exists_decomposition (p := (1 : A)) (IsStarProjection.one A)
  let rep : Fin n → Fin n := fun i =>
    (Finset.univ.filter fun j => ProjEquiv (e i) (e j)).min'
      ⟨i, by simp [ProjEquiv.refl (he i).1.1]⟩
  have hrep : ∀ i, ProjEquiv (e i) (e (rep i)) := fun i =>
    (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter fun j => ProjEquiv (e i) (e j))
      ⟨i, by simp [ProjEquiv.refl (he i).1.1]⟩)).2
  have hcongr : ∀ i j, ProjEquiv (e i) (e j) → rep i = rep j := fun i j h => by
    have : (Finset.univ.filter fun k => ProjEquiv (e i) (e k)) =
        Finset.univ.filter fun k => ProjEquiv (e j) (e k) := by
      refine Finset.filter_congr fun k _ => ?_
      exact ⟨fun h' => h.symm.trans (he j).1.1.isIdempotentElem (he k).1.1.isIdempotentElem h',
        fun h' => h.trans (he i).1.1.isIdempotentElem (he k).1.1.isIdempotentElem h'⟩
    simp only [rep, this]
  refine ⟨Finset.univ.image fun i => e (rep i), ?_, ?_, fun p hp => ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ i rfl
    exact (he _).1
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ i rfl _ j rfl h
    have h₁ := hcongr _ _ h
    rw [← hcongr i (rep i) (hrep i), ← hcongr j (rep j) (hrep j)] at h₁
    rw [h₁]
  · obtain ⟨i, hi⟩ : ∃ i, p * 1 * e i ≠ 0 := by
      by_contra! h
      refine hp.ne_zero ?_
      calc p = p * 1 * ∑ i, e i := by rw [hsum, mul_one, mul_one]
        _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ => h i
    exact ⟨_, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩,
      (hτ.projEquiv_of_mul_mul_ne_zero (he i).1 hp hi).symm.trans hp.1.isIdempotentElem
        (he _).1.1.isIdempotentElem (hrep i)⟩

end IsPosTrace

/-- Partial isometries `θ i` with common initial projection `q`, with ranges below `P` that are
orthogonal to one another. -/
def IsFrame {ι : Type*} [DecidableEq ι] (P q : A) (θ : ι → A) : Prop :=
  (∀ i, P * θ i = θ i ∧ θ i * q = θ i) ∧ ∀ i j, star (θ i) * θ j = if i = j then q else 0

namespace IsFrame

variable {ι : Type*} [DecidableEq ι] {P q : A} {θ : ι → A}

/-- The members of a frame lie in `P * A * q`. -/
theorem mem (h : IsFrame P q θ) (i : ι) : θ i ∈ corner P q :=
  mem_corner.2 ⟨θ i, by rw [(h.1 i).1, (h.1 i).2]⟩

/-- A frame is linearly independent. -/
theorem linearIndependent (h : IsFrame P q θ) (hq0 : q ≠ 0) : LinearIndependent ℂ θ := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h2 := congrArg (star (θ i) * ·) hg
  simp only [Finset.mul_sum, mul_smul_comm, mul_zero, h.2, smul_ite, smul_zero] at h2
  rw [Finset.sum_ite_eq s i fun j => g j • q, if_pos hi] at h2
  exact (smul_eq_zero.1 h2).resolve_right hq0

/-- A frame with as many members as the dimension of `P * A * q` spans it. -/
theorem span_eq [Fintype ι] [FiniteDimensional ℂ A] (h : IsFrame P q θ) (hq0 : q ≠ 0)
    (hcard : Fintype.card ι = finrank ℂ (corner P q)) :
    Submodule.span ℂ (Set.range θ) = corner P q := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h.mem i
  · rw [finrank_span_eq_card (h.linearIndependent hq0), hcard]

/-- Expansion in a full frame: `x = ∑ i, θ i * star (θ i) * x` for `x` in `P * A * q`. -/
theorem sum_mul_eq [Fintype ι] [FiniteDimensional ℂ A] (h : IsFrame P q θ) (hq0 : q ≠ 0)
    (hcard : Fintype.card ι = finrank ℂ (corner P q)) {x : A} (hx : x ∈ corner P q) :
    (∑ i, θ i * star (θ i)) * x = x := by
  rw [← h.span_eq hq0 hcard] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    simp [Finset.sum_mul, mul_assoc, h.2, (h.1 j).2]
  | zero => exact mul_zero _
  | add x y _ _ hx hy => rw [mul_add, hx, hy]
  | smul c x _ hx => rw [mul_smul_comm, hx]

end IsFrame

namespace IsPosTrace

variable {τ : A →ₗ[ℂ] ℂ} (hτ : IsPosTrace τ)
include hτ

/-- Every space `P * A * q` with `q` minimal has a full frame. -/
theorem exists_frame [StarModule ℂ A] [FiniteDimensional ℂ A] {P q : A}
    (hP : IsStarProjection P) (hq : IsMinimalProj q) :
    ∃ θ : Fin (finrank ℂ (corner P q)) → A, IsFrame P q θ := by
  classical
  obtain ⟨n, e, he, horth, hsum⟩ := hτ.exists_decomposition hP
  let ι := {i : Fin n // ProjEquiv q (e i)}
  choose u hu hu' using fun i : ι => i.2
  have hfr : IsFrame P q u := by
    refine ⟨fun i => ⟨?_, hτ.mul_eq_self hq.1 (hu i)⟩, fun i j => ?_⟩
    · rw [← hτ.mul_eq_self_left (he i).1.1 (hu' i), ← mul_assoc, (he i).2.1]
    · split_ifs with h
      · rw [h, hu]
      · rw [← hτ.mul_eq_self_left (he j).1.1 (hu' j),
          ← hτ.mul_eq_self_left (he i).1.1 (hu' i), star_mul, (he i).1.1.isSelfAdjoint.star_eq,
          mul_assoc, ← mul_assoc (e i.1), horth _ _ fun h' => h (Subtype.ext h'), zero_mul,
          mul_zero]
  have hspan : corner P q ≤ Submodule.span ℂ (Set.range u) := by
    intro x hx
    obtain ⟨hPx, hxq⟩ := (mem_corner_iff hP.isIdempotentElem hq.1.isIdempotentElem).1 hx
    rw [← hPx, ← hsum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : ProjEquiv q (e i)
    · have hmul := hτ.mul_eq_self hq.1 (hu ⟨i, hi⟩)
      have hl : q * (star (u ⟨i, hi⟩) * x) = star (u ⟨i, hi⟩) * x := by
        have := congrArg star hmul
        rw [star_mul, hq.1.isSelfAdjoint.star_eq] at this
        rw [← mul_assoc, this]
      obtain ⟨c, hc⟩ := hq.exists_smul hl (by rw [mul_assoc, hxq])
      rw [← hu' ⟨i, hi⟩, mul_assoc, hc, mul_smul_comm, hmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · have := hτ.mul_mul_eq_zero_of_not_projEquiv (he i).1 hq (fun h => hi h.symm) x
      rw [mul_assoc, hxq] at this
      rw [this]
      exact zero_mem _
  have hcard : Fintype.card ι = finrank ℂ (corner P q) := by
    refine le_antisymm ?_ ?_
    · rw [← finrank_span_eq_card (hfr.linearIndependent hq.ne_zero)]
      refine Submodule.finrank_mono ?_
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hfr.mem i
    · rw [← finrank_span_eq_card (hfr.linearIndependent hq.ne_zero)]
      exact Submodule.finrank_mono hspan
  let f := ((Fintype.equivFin ι).trans (finCongr hcard)).symm
  exact ⟨u ∘ f, fun i => hfr.1 _, fun i j => by simp [hfr.2]⟩

/-- Full frames over a set of representatives of all classes add up to the projection. -/
theorem sum_frame_eq [StarModule ℂ A] [FiniteDimensional ℂ A] {P : A} (hP : IsStarProjection P)
    {J : Type*} [Fintype J] {r : J → A} (hr : ∀ j, IsMinimalProj (r j))
    (hinj : ∀ j j', ProjEquiv (r j) (r j') → j = j')
    (hall : ∀ p, IsMinimalProj p → ∃ j, ProjEquiv p (r j))
    {κ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)] {θ : ∀ j, κ j → A}
    (hθ : ∀ j, IsFrame P (r j) (θ j))
    (hcard : ∀ j, Fintype.card (κ j) = finrank ℂ (corner P (r j))) :
    ∑ j, ∑ i, θ j i * star (θ j i) = P := by
  classical
  set S := ∑ j, ∑ i, θ j i * star (θ j i) with hS
  have hSP : S * P = S := by
    simp only [hS, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have := congrArg star ((hθ j).1 i).1
    rw [star_mul, hP.isSelfAdjoint.star_eq] at this
    rw [this]
  have hfix : ∀ j, ∀ x ∈ corner P (r j), S * x = x := by
    intro j x hx
    rw [hS, Finset.sum_mul, Finset.sum_eq_single j]
    · exact (hθ j).sum_mul_eq (hr j).ne_zero (hcard j) hx
    · intro j' _ hne
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨y, rfl⟩ := mem_corner.1 hx
      have h1 := hτ.mul_mul_eq_zero_of_not_projEquiv (hr j') (hr j) (fun h => hne (hinj _ _ h))
        (star (θ j' i) * P * y)
      have h2 := congrArg star ((hθ j').1 i).2
      rw [star_mul, (hr j').1.isSelfAdjoint.star_eq] at h2
      simp only [← mul_assoc, h2] at h1
      simp only [mul_assoc] at h1 ⊢
      rw [h1, mul_zero]
    · simp
  obtain ⟨n, e, he, -, hsum⟩ := hτ.exists_decomposition hP
  have hSe : ∀ k, S * e k = e k := by
    intro k
    obtain ⟨j, u, hu, hu'⟩ := hall _ (he k).1
    have hum : star u ∈ corner P (r j) := by
      rw [mem_corner_iff hP.isIdempotentElem (hr j).1.isIdempotentElem]
      have h1 := congrArg star (hτ.mul_eq_self (he k).1.1 hu)
      rw [star_mul, (he k).1.1.isSelfAdjoint.star_eq] at h1
      have h2 := congrArg star (hτ.mul_eq_self_left (hr j).1 hu')
      rw [star_mul, (hr j).1.isSelfAdjoint.star_eq] at h2
      exact ⟨by rw [← h1, ← mul_assoc, (he k).2.1], h2⟩
    rw [← hu, ← mul_assoc, hfix j _ hum]
  calc S = S * ∑ k, e k := by rw [hsum, hSP]
    _ = ∑ k, e k := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => hSe k
    _ = P := hsum

end IsPosTrace

end PlanarEmbedding

end
