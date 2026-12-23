import Canon.LambdaLattice.PrincipalGraph
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Minimal projections and simple submodules

Let a star-subalgebra `A` with a faithful positive trace be identified, by `Φ`, with the algebra
of endomorphisms of a semisimple module `X`. The ranges of the minimal projections of `A` are then
the simple submodules of `X` whose endomorphisms are the scalars, the maps between two ranges are
the corners, and equivalent projections have isomorphic ranges.

## Main results

* `SmallIndexSubfactors.projectionEquiv_of_mul_mul_ne_zero`
* `SmallIndexSubfactors.nonempty_homRange_equiv_corner`
* `SmallIndexSubfactors.isSimpleModule_range`
* `SmallIndexSubfactors.exists_range_eq`
* `SmallIndexSubfactors.nonempty_range_equiv`
-/

namespace SmallIndexSubfactors

open LambdaLattice (IsMinimalProjection ProjectionEquiv)

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {A : StarSubalgebra ℂ B} {tr : B →ₗ[ℂ] ℂ}
  (hpos : ∀ x ∈ A, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r)

include hpos

/-- An element with `star x * x = 0` vanishes when the trace is faithful. -/
theorem eq_zero_of_star_mul_self_eq_zero {x : B} (hx : x ∈ A) (h : star x * x = 0) : x = 0 := by
  by_contra hne
  obtain ⟨r, hr, hr'⟩ := hpos x hx hne
  rw [h, map_zero] at hr'
  exact hr.ne (by exact_mod_cast hr')

/-- If `star x * x = c • p` for a projection `p` and `x ≠ 0` then `c` is a positive real. -/
theorem exists_pos_of_star_mul_self_eq_smul {x p : B} {c : ℂ} (hx : x ∈ A) (hx0 : x ≠ 0)
    (hpA : p ∈ A) (hp : IsStarProjection p) (hp0 : p ≠ 0) (h : star x * x = c • p) :
    ∃ s : ℝ, 0 < s ∧ c = s := by
  obtain ⟨r, hr, hr'⟩ := hpos x hx hx0
  obtain ⟨t, ht, ht'⟩ := hpos p hpA hp0
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at ht'
  rw [h, map_smul, ht', smul_eq_mul] at hr'
  refine ⟨r / t, div_pos hr ht, ?_⟩
  rw [Complex.ofReal_div, ← hr', mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 ht.ne')]

/-- Two minimal projections with a nonzero element between them are equivalent. -/
theorem projectionEquiv_of_mul_mul_ne_zero {p q u : B} (hp : IsMinimalProjection A p)
    (hq : IsMinimalProjection A q) (hu : u ∈ A) (h0 : q * u * p ≠ 0) :
    ProjectionEquiv A p q := by
  obtain ⟨hpA, hps, hp0, hpmin⟩ := hp
  obtain ⟨hqA, hqs, hq0, hqmin⟩ := hq
  have hw : q * u * p ∈ A := mul_mem (mul_mem hqA hu) hpA
  have hsw : star (q * u * p) = p * (star u * q) := by
    rw [star_mul, star_mul, hps.isSelfAdjoint.star_eq, hqs.isSelfAdjoint.star_eq]
  have hwp : q * u * p * p = q * u * p := by rw [mul_assoc, hps.isIdempotentElem.eq]
  have hqw : q * (q * u * p) = q * u * p := by
    rw [← mul_assoc, ← mul_assoc, hqs.isIdempotentElem.eq]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, star (q * u * p) * (q * u * p) = c • p := by
    obtain ⟨c, hc⟩ := hpmin (star u * q * u) (mul_mem (mul_mem (star_mem hu) hqA) hu)
    refine ⟨c, ?_⟩
    rw [← hc, hsw]
    calc p * (star u * q) * (q * u * p) = p * (star u * (q * q) * u) * p := by
          simp only [mul_assoc]
      _ = p * (star u * q * u) * p := by rw [hqs.isIdempotentElem.eq]
  obtain ⟨c', hc'⟩ : ∃ c' : ℂ, q * u * p * star (q * u * p) = c' • q := by
    obtain ⟨c', hc'⟩ := hqmin (u * p * star u) (mul_mem (mul_mem hu hpA) (star_mem hu))
    refine ⟨c', ?_⟩
    rw [← hc', hsw]
    calc q * u * p * (p * (star u * q)) = q * (u * (p * p) * star u) * q := by
          simp only [mul_assoc]
      _ = q * (u * p * star u) * q := by rw [hps.isIdempotentElem.eq]
  have hcc : c = c' := by
    have h1 : c • (q * u * p) = c' • (q * u * p) := by
      calc c • (q * u * p) = q * u * p * (c • p) := by rw [mul_smul_comm, hwp]
        _ = c' • q * (q * u * p) := by rw [← hc, ← mul_assoc, hc']
        _ = c' • (q * u * p) := by rw [smul_mul_assoc, hqw]
    by_contra hne
    refine h0 ((smul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hne))
    rw [sub_smul, h1, sub_self]
  obtain ⟨s, hs, rfl⟩ := exists_pos_of_star_mul_self_eq_smul hpos hw h0 hpA hps hp0 hc
  subst hcc
  have key : starRingEnd ℂ ((√s)⁻¹ : ℝ) * ((√s)⁻¹ : ℝ) * (s : ℂ) = 1 := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hs.le, inv_mul_cancel₀ hs.ne', Complex.ofReal_one]
  refine ⟨(((√s)⁻¹ : ℝ) : ℂ) • (q * u * p), A.smul_mem hw _, ?_, ?_⟩
  · rw [star_smul, smul_mul_smul_comm, hc, smul_smul, Complex.star_def, key, one_smul]
  · rw [star_smul, smul_mul_smul_comm, hc', smul_smul, Complex.star_def,
      mul_comm ((((√s)⁻¹ : ℝ) : ℂ)), key, one_smul]

omit hpos

variable {R X : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup X] [Module R X] [Module ℂ X]
  [IsScalarTower ℂ R X] (Φ : A ≃ₐ[ℂ] Module.End R X)

/-- The image of an idempotent fixes its range. -/
theorem apply_apply_of_isIdempotentElem {p : A} (hp : IsIdempotentElem p) (x : X) :
    Φ p (Φ p x) = Φ p x := by
  rw [← Module.End.mul_apply, ← map_mul, hp.eq]

/-- **Maps between ranges are corners**: the maps from the range of the idempotent `p` to that
of `q` form the space `q * A * p`. -/
theorem nonempty_homRange_equiv_corner {p q : A} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    Nonempty ((LinearMap.range (Φ p) →ₗ[R] LinearMap.range (Φ q)) ≃ₗ[ℂ]
      A.toSubalgebra.toSubmodule.map
        ((LinearMap.mulLeft ℂ (q : B)).comp (LinearMap.mulRight ℂ (p : B)))) := by
  let ext : (LinearMap.range (Φ p) →ₗ[R] LinearMap.range (Φ q)) → Module.End R X := fun f =>
    (LinearMap.range (Φ q)).subtype.comp (f.comp (Φ p).rangeRestrict)
  have hext : ∀ f, Φ q * ext f * Φ p = ext f := fun f => LinearMap.ext fun x => by
    obtain ⟨y, hy⟩ := (f ((Φ p).rangeRestrict x)).2
    change Φ q (f ((Φ p).rangeRestrict (Φ p x))).1 = (f ((Φ p).rangeRestrict x)).1
    rw [show (Φ p).rangeRestrict (Φ p x) = (Φ p).rangeRestrict x from
      Subtype.ext (apply_apply_of_isIdempotentElem Φ hp x), ← hy,
      apply_apply_of_isIdempotentElem Φ hq]
  let toB : (LinearMap.range (Φ p) →ₗ[R] LinearMap.range (Φ q)) →ₗ[ℂ] B :=
    { toFun := fun f => (Φ.symm (ext f) : A)
      map_add' := fun f g => by
        rw [show ext (f + g) = ext f + ext g from LinearMap.ext fun x => rfl, map_add]
        rfl
      map_smul' := fun c f => by
        rw [show ext (c • f) = c • ext f from LinearMap.ext fun x => rfl, map_smul]
        rfl }
  refine ⟨(LinearEquiv.ofInjective toB fun f g h => ?_).trans (LinearEquiv.ofEq _ _ ?_)⟩
  · have h' : ext f = ext g := Φ.symm.injective (Subtype.ext h)
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, hx⟩ := y.2
    rw [show y = (Φ p).rangeRestrict x from Subtype.ext hx.symm]
    exact Subtype.ext (LinearMap.congr_fun h' x)
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      refine ⟨(Φ.symm (ext f) : A), (Φ.symm (ext f)).2, ?_⟩
      change (q : B) * ((Φ.symm (ext f) : A) * p) = (Φ.symm (ext f) : A)
      have h := congrArg Φ.symm (hext f)
      rw [map_mul, map_mul, Φ.symm_apply_apply, Φ.symm_apply_apply, mul_assoc] at h
      exact congrArg Subtype.val h
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨((Φ (q * ⟨a, ha⟩ * p)).comp (LinearMap.range (Φ p)).subtype).codRestrict _
        fun y => ⟨Φ ⟨a, ha⟩ (Φ p y), by rw [map_mul, map_mul]; rfl⟩, ?_⟩
      change ((Φ.symm (ext _) : A) : B) = (q : B) * (a * p)
      rw [show ext _ = Φ (q * ⟨a, ha⟩ * p) from LinearMap.ext fun x => by
        change Φ (q * ⟨a, ha⟩ * p) (Φ p x) = _
        rw [map_mul, Module.End.mul_apply, apply_apply_of_isIdempotentElem Φ hp]
        rfl, Φ.symm_apply_apply, ← mul_assoc]
      rfl

/-- The range of a minimal projection is a simple module. -/
theorem isSimpleModule_range [IsSemisimpleModule R X] {p : A}
    (hp : IsMinimalProjection A (p : B)) : IsSimpleModule R (LinearMap.range (Φ p)) := by
  obtain ⟨-, hps, hp0, hmin⟩ := hp
  have hpi : IsIdempotentElem p := Subtype.ext hps.isIdempotentElem.eq
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h => hp0 ?_, fun T hT => ?_⟩
  · exact congrArg Subtype.val ((map_eq_zero_iff Φ Φ.injective).1 (LinearMap.range_eq_bot.1 h))
  by_contra hne
  obtain ⟨T', hT'⟩ := exists_isCompl T
  obtain ⟨c, hc⟩ := hmin (Φ.symm (T.projection T' hT') : A) (Subtype.property _)
  have hc' : p * Φ.symm (T.projection T' hT') * p = c • p := Subtype.ext hc
  replace hc' := congrArg Φ hc'
  rw [map_mul, map_mul, Φ.apply_symm_apply, map_smul] at hc'
  have key : ∀ x, T.projection T' hT' (Φ p x) = c • Φ p x := fun x => by
    have h := LinearMap.congr_fun hc' x
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at h
    obtain ⟨z, hz⟩ := hT.le (Submodule.projection_apply_mem hT' (Φ p x))
    rwa [← hz, apply_apply_of_isIdempotentElem Φ hpi, hz] at h
  obtain ⟨t, htT, ht0⟩ := T.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨z, rfl⟩ := hT.le htT
  have hc1 : c = 1 := by
    by_contra hc1
    refine ht0 ((smul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hc1))
    rw [sub_smul, one_smul, ← key z, Submodule.projection_apply_left hT' ⟨_, htT⟩, sub_self]
  refine hT.not_ge ?_
  rintro _ ⟨x, rfl⟩
  rw [← one_smul ℂ (Φ p x), ← hc1, ← key x]
  exact Submodule.projection_apply_mem hT' _

include hpos in
/-- Every simple submodule with only scalar endomorphisms is the range of a minimal
projection. -/
theorem exists_range_eq [IsSemisimpleModule R X] (S : Submodule R X) (hS : IsSimpleModule R S)
    (hschur : ∀ f : S →ₗ[R] S, ∃ z : ℂ, f = z • LinearMap.id) :
    ∃ p : A, IsMinimalProjection A (p : B) ∧ LinearMap.range (Φ p) = S := by
  obtain ⟨S', hS'⟩ := exists_isCompl S
  set π : Module.End R X := S.projection S' hS' with hπ
  set f : A := Φ.symm π with hf
  have hf0 : (f : B) ≠ 0 := fun h => by
    have hπ0 : π = 0 := (map_eq_zero_iff Φ.symm Φ.symm.injective).1 (Subtype.ext h)
    have hSb := (isSimpleModule_iff_isAtom.1 hS).1
    obtain ⟨t, htS, ht0⟩ := S.exists_mem_ne_zero_of_ne_bot hSb
    exact ht0 ((Submodule.projection_apply_left hS' ⟨t, htS⟩).symm.trans
      (LinearMap.congr_fun hπ0 t))
  have hcorner : ∀ y ∈ A, ∃ z : ℂ, (f : B) * y * f = z • (f : B) := fun y hy => by
    obtain ⟨z, hz⟩ := hschur ((π.comp ((Φ ⟨y, hy⟩).comp S.subtype)).codRestrict S
      fun _ => Submodule.projection_apply_mem hS' _)
    refine ⟨z, congrArg Subtype.val (Φ.injective (?_ : Φ (f * ⟨y, hy⟩ * f) = Φ (z • f)))⟩
    rw [map_mul, map_mul, map_smul, hf, Φ.apply_symm_apply]
    exact LinearMap.ext fun x => congrArg Subtype.val
      (LinearMap.congr_fun hz ⟨π x, Submodule.projection_apply_mem hS' x⟩)
  obtain ⟨c, hc⟩ := hcorner (star (f : B)) (star_mem f.2)
  have hg : (f : B) * star (f : B) ≠ 0 := fun h => hf0 (star_eq_zero.1
    (eq_zero_of_star_mul_self_eq_zero hpos (star_mem f.2) (by rw [star_star]; exact h)))
  obtain ⟨r, hr, hr'⟩ := hpos _ (mul_mem f.2 (star_mem f.2)) hg
  obtain ⟨t, ht, ht'⟩ := hpos _ (star_mem f.2) (fun h => hf0 (star_eq_zero.1 h))
  rw [star_star] at ht'
  have hgg : (f : B) * star (f : B) * ((f : B) * star (f : B)) = c • ((f : B) * star (f : B)) := by
    rw [← mul_assoc, hc, smul_mul_assoc]
  rw [star_mul, star_star, hgg, map_smul, ht', smul_eq_mul] at hr'
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ c = s := ⟨r / t, div_pos hr ht, by
    rw [Complex.ofReal_div, ← hr', mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 ht.ne')]⟩
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hpA : (s : ℂ)⁻¹ • ((f : B) * star (f : B)) ∈ A :=
    A.smul_mem (mul_mem f.2 (star_mem f.2)) _
  refine ⟨⟨_, hpA⟩, ⟨hpA, ⟨?_, ?_⟩, smul_ne_zero (inv_ne_zero hs0) hg, fun y hy => ?_⟩, ?_⟩
  · change _ * _ = _
    rw [smul_mul_smul_comm, hgg, smul_smul, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  · change star _ = _
    rw [star_smul, star_mul, star_star, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  · obtain ⟨z, hz⟩ := hcorner (star (f : B) * y) (mul_mem (star_mem f.2) hy)
    refine ⟨(s : ℂ)⁻¹ * z, ?_⟩
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    calc ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) • ((f : B) * star (f : B) * y * ((f : B) * star (f : B))) =
          ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) •
            ((f : B) * (star (f : B) * y) * f * star (f : B)) := by simp only [mul_assoc]
      _ = _ := by rw [hz, smul_mul_assoc, smul_smul]; congr 1; ring
  · have h1 : (⟨_, hpA⟩ : A) = f * ((s : ℂ)⁻¹ • star f) :=
      Subtype.ext (mul_smul_comm _ _ _).symm
    have h2 : (⟨_, hpA⟩ : A) * f = f := Subtype.ext (by
      change (s : ℂ)⁻¹ • ((f : B) * star (f : B)) * f = f
      rw [smul_mul_assoc, hc, smul_smul, inv_mul_cancel₀ hs0, one_smul])
    refine le_antisymm ?_ fun x hx => ⟨x, ?_⟩
    · rintro _ ⟨x, rfl⟩
      rw [h1, map_mul, hf, Φ.apply_symm_apply]
      exact Submodule.projection_apply_mem hS' _
    · have hx' : π x = x := Submodule.projection_apply_left hS' ⟨x, hx⟩
      conv_lhs => rw [← hx']
      have h3 := congrArg Φ h2
      rw [map_mul, show Φ f = π from Φ.apply_symm_apply π] at h3
      exact (LinearMap.congr_fun h3 x).trans hx'

include hpos in
/-- Equivalent projections have isomorphic ranges. -/
theorem nonempty_range_equiv {p q : A} (hp : IsStarProjection (p : B))
    (hq : IsStarProjection (q : B)) (h : ProjectionEquiv A (p : B) q) :
    Nonempty (LinearMap.range (Φ p) ≃ₗ[R] LinearMap.range (Φ q)) := by
  obtain ⟨v, hv, h₁, h₂⟩ := h
  have hvp : v * (p : B) = v := by
    refine sub_eq_zero.1 (eq_zero_of_star_mul_self_eq_zero hpos
      (sub_mem (mul_mem hv p.2) hv) ?_)
    have e1 : star v * (v * p) = (p : B) := by rw [← mul_assoc, h₁, hp.isIdempotentElem.eq]
    have e2 : (p : B) * star v * v = p := by rw [mul_assoc, h₁, hp.isIdempotentElem.eq]
    have e3 : (p : B) * star v * (v * p) = p := by rw [mul_assoc, e1, hp.isIdempotentElem.eq]
    rw [star_sub, star_mul, hp.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub, h₁, e1, e2, e3]
    abel
  have hqv : (q : B) * v = v := by rw [← h₂, mul_assoc, h₁, hvp]
  have hpi : IsIdempotentElem p := Subtype.ext hp.isIdempotentElem.eq
  have hqi : IsIdempotentElem q := Subtype.ext hq.isIdempotentElem.eq
  have hsw : (p : B) * star v = star v := by
    rw [← hp.isSelfAdjoint.star_eq, ← star_mul, hvp]
  have hqV : Φ q * Φ ⟨v, hv⟩ = Φ ⟨v, hv⟩ := by
    rw [← map_mul]; exact congrArg Φ (Subtype.ext hqv)
  have hpV : Φ p * Φ (star ⟨v, hv⟩) = Φ (star ⟨v, hv⟩) := by
    rw [← map_mul]; exact congrArg Φ (Subtype.ext hsw)
  have hVV : Φ (star ⟨v, hv⟩) * Φ ⟨v, hv⟩ = Φ p := by
    rw [← map_mul]; exact congrArg Φ (Subtype.ext h₁)
  have hVV' : Φ ⟨v, hv⟩ * Φ (star ⟨v, hv⟩) = Φ q := by
    rw [← map_mul]; exact congrArg Φ (Subtype.ext h₂)
  refine ⟨LinearEquiv.ofLinearMap
    (((Φ ⟨v, hv⟩).comp (LinearMap.range (Φ p)).subtype).codRestrict _
      fun y => ⟨Φ ⟨v, hv⟩ y, LinearMap.congr_fun hqV y.1⟩)
    (((Φ (star ⟨v, hv⟩)).comp (LinearMap.range (Φ q)).subtype).codRestrict _
      fun y => ⟨Φ (star ⟨v, hv⟩) y, LinearMap.congr_fun hpV y.1⟩) ?_ ?_⟩
  · refine LinearMap.ext fun y => Subtype.ext ?_
    obtain ⟨x, hx⟩ := y.2
    refine (LinearMap.congr_fun hVV' y.1).trans ?_
    rw [← hx, apply_apply_of_isIdempotentElem Φ hqi]
    exact hx
  · refine LinearMap.ext fun y => Subtype.ext ?_
    obtain ⟨x, hx⟩ := y.2
    refine (LinearMap.congr_fun hVV y.1).trans ?_
    rw [← hx, apply_apply_of_isIdempotentElem Φ hpi]
    exact hx

end SmallIndexSubfactors
