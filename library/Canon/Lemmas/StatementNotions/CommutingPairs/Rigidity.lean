/-
Commuting semisimple points of an affine group over a local algebra are conjugate to constant ones.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.StatementNotions.CommutingPairs.TangentMatrix
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rigidity of commuting semisimple points

Let `G` be an affine group over `ℂ` and `R` a local algebra of finite dimension.  Two commuting
semisimple points of `G` over `R` are conjugate to points over `ℂ`.

The proof is an induction on the dimension of `R`.  For an ideal `R e = ℂ e` the points that are `1`
modulo `e` are the points `1 + e ξ` for `ξ` in the Lie algebra of `G`.

## Main definitions

* `StatementNotions.CommutingPairs.nearPoint`: the point `1 + e ξ`.

## Main results

* `StatementNotions.CommutingPairs.exists_conj_eq_const`.
-/

noncomputable section

universe u

open AffineGroup HopfAlgebra Module

namespace StatementNotions.CommutingPairs

section Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {f g : End K V}

/-- The kernel and the range of a semisimple map have no common vector. -/
theorem apply_eq_zero_of_isSemisimple (hf : f.IsSemisimple) {v : V} (h : f (f v) = 0) :
    f v = 0 := by
  obtain ⟨q, hq, hc⟩ := End.isSemisimple_iff.1 hf (LinearMap.ker f) fun x hx ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx]
    exact zero_mem _
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := v)))
  rw [map_add, LinearMap.mem_ker.1 ha, zero_add] at h ⊢
  exact (Submodule.mem_bot K).1 (hc.inf_eq_bot.le ⟨h, hq hb⟩)

/-- The kernel and the range of a semisimple map span. -/
theorem exists_add_apply_eq (hf : f.IsSemisimple) (v : V) : ∃ a w, f a = 0 ∧ a + f w = v := by
  obtain ⟨q, hq, hc⟩ := End.isSemisimple_iff.1 hf (LinearMap.range f) fun x _ ↦ ⟨x, rfl⟩
  obtain ⟨_, ⟨w, rfl⟩, b, hb, rfl⟩ :=
    Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := v)))
  exact ⟨b, w, (Submodule.mem_bot K).1 (hc.inf_eq_bot.le ⟨⟨b, rfl⟩, hq hb⟩), add_comm _ _⟩

/-- A cocycle of two commuting semisimple maps is a coboundary, up to fixed vectors. -/
theorem exists_apply_sub_eq_zero (hfg : Commute f g) (hf : f.IsSemisimple) (hg : g.IsSemisimple)
    {x y : V} (h : g x = f y) : ∃ z, f (x - f z) = 0 ∧ g (y - g z) = 0 := by
  have hc : ∀ v, f (g v) = g (f v) := LinearMap.congr_fun hfg
  obtain ⟨a, z₁, ha, rfl⟩ := exists_add_apply_eq hf x
  obtain ⟨b, w, hb, hw⟩ := exists_add_apply_eq hg (y - g z₁)
  obtain ⟨k, v, hk, rfl⟩ := exists_add_apply_eq hf w
  refine ⟨z₁ + k, by simp [ha, hk], ?_⟩
  have h1 : y - g (z₁ + k) = b + g (f v) := by
    rw [map_add, ← sub_sub, ← hw, map_add]
    abel
  rw [h1, map_add, hb, zero_add, ← hc, ← hc]
  refine apply_eq_zero_of_isSemisimple hf ?_
  have h2 : f (y - g z₁) = 0 := apply_eq_zero_of_isSemisimple hf (by
    rw [map_sub, ← h, map_add, hc, add_sub_cancel_right, hc, ha, map_zero])
  rw [← hw, map_add, map_add g, map_add, hc k, hk, map_zero, zero_add] at h2
  have h3 : g (f (g (f v))) = 0 := by
    rw [eq_neg_of_add_eq_zero_right h2, map_neg, ← hc, hb, map_zero, neg_zero]
  simpa only [hc] using h3

end Linear

variable {N : ℕ} {H R : Type*} [CommRing H] [HopfAlgebra ℂ H] [CommRing R] [Algebra ℂ R]
  {c : Fin N → Fin N → H} {e : R}

/-- The point `1 + e ξ`, for an element `e` of square zero and a tangent vector `ξ`. -/
def nearPoint (he : e * e = 0) (ξ : PointDerivation ℂ H) : Points ℂ H R :=
  Points.of (AlgHom.ofLinearMap
    (Algebra.linearMap ℂ R ∘ₗ Coalgebra.counit + (PointDerivation.toForm ℂ H ξ).smulRight e)
    (by simp [PointDerivation.toForm_one]) fun a b ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
        Algebra.linearMap_apply, Bialgebra.counit_mul, map_mul, PointDerivation.toForm_mul,
        Algebra.smul_def, map_add]
      linear_combination (-algebraMap ℂ R (PointDerivation.toForm ℂ H ξ a) *
        algebraMap ℂ R (PointDerivation.toForm ℂ H ξ b)) * he)

theorem pointMatrix_nearPoint (hc : FDComod.IsComatrix (k := ℂ) c) (he : e * e = 0)
    (ξ : PointDerivation ℂ H) : pointMatrix c (nearPoint he ξ) =
      1 + e • (derivationMatrix c ξ).map (algebraMap ℂ R) := by
  ext i j
  change algebraMap ℂ R (Coalgebra.counit (c i j)) + PointDerivation.toForm ℂ H ξ (c i j) • e = _
  rw [hc.2, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Algebra.smul_def, mul_comm]
  split_ifs <;> simp [derivationMatrix]

/-- Points that agree modulo `e` differ by a point `1 + e ξ`. -/
theorem exists_eq_mul_nearPoint (he : e * e = 0) (he0 : e ≠ 0)
    (hre : ∀ r : R, ∃ z : ℂ, r * e = z • e) {x y : Points ℂ H R}
    (h : Points.map (Ideal.Quotient.mkₐ ℂ (Ideal.span {e})) x =
      Points.map (Ideal.Quotient.mkₐ ℂ (Ideal.span {e})) y) : ∃ ξ, x = y * nearPoint he ξ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : R →ₗ[ℂ] ℂ, φ e = 1 := by
    obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℂ e).1 he0)
    exact ⟨(φ e)⁻¹ • φ, inv_mul_cancel₀ hφ⟩
  set w := y⁻¹ * x
  let D : H →ₗ[ℂ] ℂ := φ ∘ₗ (w.hom.toLinearMap - Algebra.linearMap ℂ R ∘ₗ Coalgebra.counit)
  have hD : ∀ a, w.hom a = algebraMap ℂ R (Coalgebra.counit a) + D a • e := fun a ↦ by
    have h1 : Points.map (Ideal.Quotient.mkₐ ℂ (Ideal.span {e})) w = 1 := by
      rw [map_mul, map_inv, h, inv_mul_cancel]
    have h2 : w.hom a - algebraMap ℂ R (Coalgebra.counit a) ∈ Ideal.span {e} :=
      Ideal.Quotient.eq.1 (congrArg (fun x ↦ x.hom a) h1)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h2
    obtain ⟨z, hz⟩ := hre r
    have h3 : D a = z := by
      change φ (w.hom a - algebraMap ℂ R (Coalgebra.counit a)) = z
      rw [← hr, hz, map_smul, hφ, smul_eq_mul, mul_one]
    rw [h3, ← hz, hr, add_sub_cancel]
  refine ⟨PointDerivation.mk D fun a b ↦ smul_left_injective ℂ he0 ?_,
    (mul_inv_cancel_left y x).symm.trans (congrArg (y * ·) (Points.ext hD))⟩
  have h1 := map_mul w.hom a b
  rw [hD, hD, hD, Bialgebra.counit_mul, map_mul] at h1
  simp only [Algebra.smul_def, map_add, map_mul] at h1 ⊢
  linear_combination h1 + algebraMap ℂ R (D a) * algebraMap ℂ R (D b) * he

section Points

variable (hc : FDComod.IsComatrix (k := ℂ) c)
  (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤) (he : e * e = 0)

include hc hgen

theorem nearPoint_add (ξ η : PointDerivation ℂ H) :
    nearPoint he (ξ + η) = nearPoint he ξ * nearPoint he η := by
  refine pointMatrix_injective hgen ?_
  rw [pointMatrix_mul hc, pointMatrix_nearPoint hc, pointMatrix_nearPoint hc,
    pointMatrix_nearPoint hc, map_add, Matrix.map_add _ (map_add _), smul_add, add_mul, one_mul,
    mul_add, mul_one, smul_mul_smul_comm, he, zero_smul, add_zero]
  abel

theorem nearPoint_injective (he0 : e ≠ 0) :
    Function.Injective (nearPoint he : PointDerivation ℂ H → Points ℂ H R) := fun ξ η h ↦ by
  refine derivationMatrix_injective hgen ?_
  have h1 := congrArg (pointMatrix c) h
  rw [pointMatrix_nearPoint hc, pointMatrix_nearPoint hc] at h1
  ext i j
  have h2 := congrFun (congrFun ((add_right_inj (1 : Matrix (Fin N) (Fin N) R)).1 h1) i) j
  refine smul_left_injective ℂ he0 ?_
  simpa only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Algebra.smul_def, mul_comm e]
    using h2

/-- The adjoint action by conjugation. -/
theorem map_mul_nearPoint_mul_inv (a : Points ℂ H ℂ) (ξ : PointDerivation ℂ H) :
    Points.map (Algebra.ofId ℂ R) a * nearPoint he ξ * (Points.map (Algebra.ofId ℂ R) a)⁻¹ =
      nearPoint he (PointDerivation.adjoint a.hom ξ) := by
  refine pointMatrix_injective hgen ?_
  rw [← map_inv, pointMatrix_mul hc, pointMatrix_mul hc, pointMatrix_nearPoint hc,
    pointMatrix_nearPoint hc, derivationMatrix_adjoint hc, pointMatrix_map, pointMatrix_map]
  change (pointMatrix c a).map (algebraMap ℂ R) * _ * (pointMatrix c a⁻¹).map (algebraMap ℂ R) = _
  rw [mul_add, mul_one, add_mul, ← Matrix.map_mul, ← pointMatrix_mul hc, mul_inv_cancel,
    pointMatrix_one hc, mul_smul_comm, smul_mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- Commuting semisimple points that agree modulo `e` are equal. -/
theorem eq_of_isSemisimpleMatrix [Module.Finite ℂ R] {x y : Points ℂ H R} (hxy : Commute x y)
    (hx : IsSemisimpleMatrix (pointMatrix c x)) (hy : IsSemisimpleMatrix (pointMatrix c y))
    {ξ : PointDerivation ℂ H} (h : x = y * nearPoint he ξ) : x = y := by
  refine pointMatrix_injective hgen (matrixEnd_injective (sub_eq_zero.1 ?_))
  have h1 : Commute (pointMatrix c x) (pointMatrix c y) := by
    rw [commute_iff_eq, ← pointMatrix_mul hc, ← pointMatrix_mul hc, hxy.eq]
  refine Module.End.eq_zero_of_isNilpotent_isSemisimple ⟨2, ?_⟩
    (Module.End.IsSemisimple.sub_of_commute (h1.map matrixEnd) hx hy)
  rw [← map_sub, ← map_pow, h, pointMatrix_mul hc, pointMatrix_nearPoint hc, mul_add, mul_one,
    add_sub_cancel_left, mul_smul_comm, smul_pow, sq e, he, zero_smul, map_zero]

/-- The points `1 + e ξ` and a constant point. -/
theorem nearPoint_mul_map (a : Points ℂ H ℂ) (ξ : PointDerivation ℂ H) :
    nearPoint he ξ * Points.map (Algebra.ofId ℂ R) a = Points.map (Algebra.ofId ℂ R) a *
      nearPoint he (PointDerivation.adjoint a⁻¹.hom ξ) := by
  rw [← map_mul_nearPoint_mul_inv hc hgen he a⁻¹ ξ, map_inv, inv_inv]
  group

/-- A conjugation that removes a coboundary from a semisimple point. -/
theorem conj_nearPoint_eq_map [Module.Finite ℂ R] {s : Points ℂ H R} {a : Points ℂ H ℂ}
    (hs : IsSemisimpleMatrix (pointMatrix c s)) (ha : IsSemisimpleMatrix (pointMatrix c a))
    {ξ ζ : PointDerivation ℂ H} (h : s = Points.map (Algebra.ofId ℂ R) a * nearPoint he ξ)
    (hζ : (PointDerivation.adjoint a⁻¹.hom - 1 : End ℂ (PointDerivation ℂ H))
      (ξ - (PointDerivation.adjoint a⁻¹.hom - 1 : End ℂ (PointDerivation ℂ H)) ζ) = 0) :
    (nearPoint he ζ)⁻¹ * s * ((nearPoint he ζ)⁻¹)⁻¹ = Points.map (Algebra.ofId ℂ R) a := by
  set ι := Points.map (H := H) (Algebra.ofId ℂ R)
  set σ : End ℂ (PointDerivation ℂ H) := PointDerivation.adjoint a⁻¹.hom
  have h1 : (nearPoint he ζ)⁻¹ * s * ((nearPoint he ζ)⁻¹)⁻¹ =
      ι a * nearPoint he (ξ - (σ - 1) ζ) := by
    rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, nearPoint_mul_map hc hgen he, h,
      mul_assoc, mul_assoc, ← nearPoint_add hc hgen, ← nearPoint_add hc hgen]
    congr 2
    rw [LinearMap.sub_apply, Module.End.one_apply]
    abel
  refine eq_of_isSemisimpleMatrix hc hgen he ?_ (isSemisimpleMatrix_conj hc hs _) ?_ h1
  · rw [h1, commute_iff_eq, mul_assoc, nearPoint_mul_map hc hgen he]
    congr 3
    exact sub_eq_zero.1 hζ
  · rw [pointMatrix_map]
    exact ha.map _

include he in
/-- Commuting semisimple points that are constant modulo `e` are conjugate to constant ones. -/
theorem exists_conj_eq_map_of_eq [Module.Finite ℂ R] (he0 : e ≠ 0)
    (hre : ∀ r : R, ∃ z : ℂ, r * e = z • e) {s t : Points ℂ H R} {a b : Points ℂ H ℂ}
    (hst : Commute s t) (hab : Commute a b) (hs : IsSemisimpleMatrix (pointMatrix c s))
    (ht : IsSemisimpleMatrix (pointMatrix c t)) (ha : IsSemisimpleMatrix (pointMatrix c a))
    (hb : IsSemisimpleMatrix (pointMatrix c b))
    (hse : Points.map (Ideal.Quotient.mkₐ ℂ (Ideal.span {e})) s =
      Points.map (Ideal.Quotient.mkₐ ℂ (Ideal.span {e})) (Points.map (Algebra.ofId ℂ R) a))
    (hte : Points.map (Ideal.Quotient.mkₐ ℂ (Ideal.span {e})) t =
      Points.map (Ideal.Quotient.mkₐ ℂ (Ideal.span {e})) (Points.map (Algebra.ofId ℂ R) b)) :
    ∃ g : Points ℂ H R, g * s * g⁻¹ = Points.map (Algebra.ofId ℂ R) a ∧
      g * t * g⁻¹ = Points.map (Algebra.ofId ℂ R) b := by
  have : Algebra.FiniteType ℂ H := ⟨⟨(Set.finite_range _).toFinset, by simpa using hgen⟩⟩
  set ι := Points.map (H := H) (Algebra.ofId ℂ R)
  obtain ⟨ξ, hξ⟩ := exists_eq_mul_nearPoint he he0 hre hse
  obtain ⟨η, hη⟩ := exists_eq_mul_nearPoint he he0 hre hte
  have hρ : ∀ x y : Points ℂ H ℂ, (PointDerivation.adjoint (x * y).hom : End ℂ _) =
      PointDerivation.adjoint x.hom * PointDerivation.adjoint y.hom :=
    map_mul (lieAdjointRepresentation ℂ H)
  have hρ1 : (PointDerivation.adjoint (1 : Points ℂ H ℂ).hom : End ℂ (PointDerivation ℂ H)) = 1 :=
    map_one (lieAdjointRepresentation ℂ H)
  let σ : End ℂ (PointDerivation ℂ H) := PointDerivation.adjoint a⁻¹.hom
  let τ : End ℂ (PointDerivation ℂ H) := PointDerivation.adjoint b⁻¹.hom
  have hss : ∀ {a : Points ℂ H ℂ}, IsSemisimpleMatrix (pointMatrix c a) →
      End.IsSemisimple (PointDerivation.adjoint a⁻¹.hom - 1 : End ℂ (PointDerivation ℂ H)) :=
    fun {a} ha ↦ by
      have h1 := isSemisimple_of_mul_eq_one (g := PointDerivation.adjoint a⁻¹.hom)
        (isSemisimple_adjoint hc hgen ha) (by rw [← hρ, mul_inv_cancel, hρ1])
      rwa [← End.isSemisimple_sub_algebraMap_iff (μ := 1), map_one] at h1
  have hc1 : Commute (σ - 1) (τ - 1) := by
    refine ((Commute.sub_left ?_ (Commute.one_left τ)).sub_right (Commute.one_right _))
    rw [commute_iff_eq, ← hρ, ← hρ, hab.inv_inv.eq]
  have h1 : (τ - 1) ξ = (σ - 1) η := by
    have h2 : nearPoint he (τ ξ + η) = nearPoint he (σ η + ξ) := by
      refine mul_left_cancel (a := ι (a * b)) ?_
      have h3 := hst.eq
      rw [hξ, hη, mul_assoc, ← mul_assoc (nearPoint he ξ), nearPoint_mul_map hc hgen he, mul_assoc,
        ← nearPoint_add hc hgen, ← mul_assoc, ← map_mul, mul_assoc, ← mul_assoc (nearPoint he η),
        nearPoint_mul_map hc hgen he, mul_assoc, ← nearPoint_add hc hgen, ← mul_assoc, ← map_mul,
        ← hab.eq] at h3
      exact h3
    have h3 := nearPoint_injective hc hgen he he0 h2
    rw [LinearMap.sub_apply, LinearMap.sub_apply, End.one_apply, End.one_apply,
      sub_eq_sub_iff_add_eq_add, h3]
  obtain ⟨ζ, hζ, hζ'⟩ := exists_apply_sub_eq_zero hc1 (hss ha) (hss hb) h1
  exact ⟨(nearPoint he ζ)⁻¹, conj_nearPoint_eq_map hc hgen he hs ha hξ hζ,
    conj_nearPoint_eq_map hc hgen he ht hb hη hζ'⟩

end Points

/-- A local algebra of finite dimension other than `ℂ` has an element which the maximal ideal
kills. -/
theorem exists_forall_mul_eq_smul [Module.Finite ℂ R] [IsLocalRing R] (π : R →ₐ[ℂ] ℂ)
    (h : RingHom.ker π ≠ ⊥) : ∃ e : R, e ≠ 0 ∧ π e = 0 ∧ ∀ r, r * e = π r • e := by
  have : IsArtinianRing R := IsArtinianRing.of_finite ℂ R
  have hm : RingHom.ker π = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective π fun z ↦ ⟨algebraMap ℂ R z, π.commutes z⟩)
  have hn : IsNilpotent (RingHom.ker π) := by
    have h1 := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, ← hm] at h1
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (pow_pred_nilpotencyClass hn)
  have h1 : ∀ r ∈ RingHom.ker π, r * e = 0 := fun r hr ↦ by
    have h2 := Ideal.mul_mem_mul hr he
    rwa [← pow_succ', Nat.sub_add_cancel (pos_nilpotencyClass_iff.2 hn),
      pow_nilpotencyClass hn] at h2
  refine ⟨e, he0, by_contra fun h2 ↦ h ?_, fun r ↦ ?_⟩
  · have h3 : IsUnit e := by
      by_contra h3
      exact h2 (hm.ge ((IsLocalRing.mem_maximalIdeal e).2 h3))
    exact (Submodule.eq_bot_iff _).2 fun r hr ↦ h3.mul_left_eq_zero.1 (h1 r hr)
  · have h2 := h1 (r - algebraMap ℂ R (π r)) (by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self])
    rwa [sub_mul, sub_eq_zero, ← Algebra.smul_def] at h2

/-- The rigidity for algebras of bounded dimension. -/
private theorem exists_conj_eq_map_aux (hc : FDComod.IsComatrix (k := ℂ) c)
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤) (n : ℕ) :
    ∀ (R : Type u) [CommRing R] [Algebra ℂ R] [Module.Finite ℂ R] [IsLocalRing R] (π : R →ₐ[ℂ] ℂ)
      (s t : Points ℂ H R), finrank ℂ R ≤ n → Commute s t → IsSemisimpleMatrix (pointMatrix c s) →
      IsSemisimpleMatrix (pointMatrix c t) → ∃ g : Points ℂ H R,
        g * s * g⁻¹ = Points.map (Algebra.ofId ℂ R) (Points.map π s) ∧
        g * t * g⁻¹ = Points.map (Algebra.ofId ℂ R) (Points.map π t) := by
  induction n with
  | zero => exact fun R _ _ _ _ _ _ _ h ↦ (finrank_pos.ne' (Nat.le_zero.1 h)).elim
  | succ n ih =>
    intro R _ _ _ _ π s t hn hst hs ht
    by_cases hπ : RingHom.ker π = ⊥
    · have h1 : (Algebra.ofId ℂ R).comp π = AlgHom.id ℂ R := AlgHom.ext fun r ↦
        (injective_iff_map_eq_zero π).2 (fun x hx ↦ (Submodule.mem_bot R).1 (hπ.le hx))
          (π.commutes (π r))
      refine ⟨1, ?_, ?_⟩ <;> rw [← Points.map_comp, h1, Points.map_id, one_mul, inv_one, mul_one]
    obtain ⟨e, he0, hπe, he⟩ := exists_forall_mul_eq_smul π hπ
    have : Algebra.FiniteType ℂ H := ⟨⟨(Set.finite_range _).toFinset, by simpa using hgen⟩⟩
    have : Algebra.Smooth ℂ H := HopfAlgebra.smooth_of_charZero
    have hee : e * e = 0 := by rw [he, hπe, zero_smul]
    set I : Ideal R := Ideal.span {e}
    set q := Ideal.Quotient.mkₐ ℂ I
    have hIπ : ∀ r ∈ I, π r = 0 := fun r hr ↦ by
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      rw [map_mul, hπe, mul_zero]
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 fun h ↦
      one_ne_zero ((map_one π).symm.trans (hIπ 1 (h ▸ Submodule.mem_top)))
    have : IsLocalRing (R ⧸ I) := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have : Module.Finite ℂ (R ⧸ I) :=
      .of_surjective q.toLinearMap Ideal.Quotient.mk_surjective
    have hdim : finrank ℂ (R ⧸ I) ≤ n := by
      have h1 := q.toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 Ideal.Quotient.mk_surjective, finrank_top] at h1
      have h2 : 0 < finrank ℂ (LinearMap.ker q.toLinearMap) :=
        finrank_pos_iff_exists_ne_zero.2 ⟨⟨e, Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.mem_span_singleton_self e)⟩, fun h ↦ he0 (congrArg Subtype.val h)⟩
      omega
    obtain ⟨g', hs', ht'⟩ := ih (R ⧸ I) (Ideal.Quotient.liftₐ I π hIπ) (Points.map q s)
      (Points.map q t) hdim (hst.map _) (hs.map q) (ht.map q)
    obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_lift I ⟨2, by
      rw [Ideal.span_singleton_pow, sq, hee, Ideal.span_singleton_eq_bot.2 rfl, Ideal.zero_eq_bot]⟩
      g'.hom
    let g : Points ℂ H R := Points.of f
    have hg : ∀ {x : Points ℂ H R}, g' * Points.map q x * g'⁻¹ = Points.map (Algebra.ofId ℂ _)
        (Points.map (Ideal.Quotient.liftₐ I π hIπ) (Points.map q x)) →
        Points.map q (g * x * g⁻¹) =
          Points.map q (Points.map (Algebra.ofId ℂ R) (Points.map π x)) := fun {x} hx ↦ by
      rw [map_mul, map_mul, map_inv, show Points.map q g = g' from congrArg Points.of hf, hx]
      rfl
    obtain ⟨g₁, h1, h2⟩ := exists_conj_eq_map_of_eq hc hgen hee he0 (fun r ↦ ⟨π r, he r⟩)
      ((Commute.conj_iff g).2 hst) (hst.map (Points.map π)) (isSemisimpleMatrix_conj hc hs g)
      (isSemisimpleMatrix_conj hc ht g) (hs.map π) (ht.map π) (hg hs') (hg ht')
    refine ⟨g₁ * g, ?_, ?_⟩
    · rw [← h1]; group
    · rw [← h2]; group

/-- **Rigidity of commuting semisimple points.** Over a local algebra of finite dimension they are
conjugate to points over `ℂ`. -/
theorem exists_conj_eq_const {N : ℕ} {H : Type} [CommRing H] [HopfAlgebra ℂ H]
    {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := ℂ) c)
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)
    {R : Type} [CommRing R] [Algebra ℂ R] [Module.Finite ℂ R] [IsLocalRing R] {s t : Points ℂ H R}
    (hst : Commute s t) (hs : IsSemisimpleMatrix (pointMatrix c s))
    (ht : IsSemisimpleMatrix (pointMatrix c t)) :
    ∃ (g : Points ℂ H R) (s₀ t₀ : Points ℂ H ℂ), Commute s₀ t₀ ∧
      IsSemisimpleMatrix (pointMatrix c s₀) ∧ IsSemisimpleMatrix (pointMatrix c t₀) ∧
      g * s * g⁻¹ = Points.map (Algebra.ofId ℂ R) s₀ ∧
      g * t * g⁻¹ = Points.map (Algebra.ofId ℂ R) t₀ := by
  let k := IsLocalRing.ResidueField R
  have : Module.Finite ℂ k := .of_surjective
    (Ideal.Quotient.mkₐ ℂ (IsLocalRing.maximalIdeal R)).toLinearMap Ideal.Quotient.mk_surjective
  let π : R →ₐ[ℂ] ℂ := (AlgEquiv.ofBijective (Algebra.ofId ℂ k)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (K := k))).symm.toAlgHom.comp
      (Ideal.Quotient.mkₐ ℂ (IsLocalRing.maximalIdeal R))
  obtain ⟨g, h1, h2⟩ := exists_conj_eq_map_aux hc hgen _ R π s t le_rfl hst hs ht
  exact ⟨g, Points.map π s, Points.map π t, hst.map _, hs.map π, ht.map π, h1, h2⟩

end StatementNotions.CommutingPairs

end
