import Canon.Lemmas.VonNeumann.NormalHom.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The kernel of a normal representation

The kernel of a normal representation of a von Neumann algebra is cut out by a central projection,
and the representation is isometric on the complementary corner.

The complementary projection is the one onto the span of the ranges of the kernel: it is the weak
limit of the kernel elements `a (δ + a)⁻¹`, for `a` a finite sum of `x x*` with `x` in the kernel.

## Main results

* `VonNeumannAlgebra.IsNormalMap.exists_central_projection_ker`: the kernel, and the norm.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H}

/-- Finitely many elements of the kernel of a representation are almost fixed by an element of the
unit ball of the kernel. -/
private theorem exists_norm_sub_mul_le (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (F : Finset M.toStarSubalgebra) (hF : ∀ x ∈ F, f x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : M.toStarSubalgebra, f u = 0 ∧ ‖(u : H →L[ℂ] H)‖ ≤ 1 ∧
      ∀ x ∈ F, ∀ η : H, ‖(x : H →L[ℂ] H) η - (u : H →L[ℂ] H) ((x : H →L[ℂ] H) η)‖ ≤
        √δ * ‖η‖ := by
  have hMc := M.isClosed_toStarSubalgebra
  let _ : CStarAlgebra M.toStarSubalgebra := StarSubalgebra.cstarAlgebra M.toStarSubalgebra
  let g : ℝ → ℝ := fun t => t / (δ + |t|)
  have hg : Continuous g := by fun_prop (disch := intro; positivity)
  have hg1 : ∀ t, ‖g t‖ ≤ 1 := fun t => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < δ + |t| by positivity),
      div_le_one (by positivity)]
    linarith
  set a : M.toStarSubalgebra := ∑ x ∈ F, x * star x
  have ha : IsSelfAdjoint a := by
    simp only [a, IsSelfAdjoint, star_sum, star_mul, star_star]
  set A : H →L[ℂ] H := (a : H →L[ℂ] H)
  have hA : A = ∑ x ∈ F, (x : H →L[ℂ] H) * star (x : H →L[ℂ] H) := by
    simp [A, a, AddSubmonoidClass.coe_finsetSum]
  have hApos : 0 ≤ A := hA ▸ Finset.sum_nonneg fun x _ => mul_star_self_nonneg _
  have hAs : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hApos
  have hu1 : ‖cfc g a‖ ≤ 1 := norm_cfc_le zero_le_one fun t _ => hg1 t
  refine ⟨cfc g a, ?_, hu1, fun x hx η => ?_⟩
  · have hfa : f a = 0 := by
      simp only [a, map_sum, map_mul]
      exact Finset.sum_eq_zero fun x hx => by rw [hF x hx, zero_mul]
    have hfc : Continuous f :=
      (AddMonoidHomClass.continuous_of_bound f 1 fun x => by
        simpa using norm_starAlgHom_le f x)
    rw [f.map_cfc (R := ℝ) (S := ℂ) g a hg.continuousOn hfc ha (ha.map f), hfa, cfc_apply_zero]
    simp [g]
  · have hu : ((cfc g a : M.toStarSubalgebra) : H →L[ℂ] H) = cfc g A :=
      M.toStarSubalgebra.subtype.map_cfc (R := ℝ) (S := ℂ) g a hg.continuousOn
        continuous_subtype_val ha hAs
    rw [hu]
    set U := cfc (fun t => 1 - g t) A
    have hU : U = 1 - cfc g A := by
      show cfc (fun t => (1 : ℝ) - g t) A = _
      rw [cfc_sub (fun _ => (1 : ℝ)) g A continuous_const.continuousOn hg.continuousOn,
        cfc_const_one ℝ A]
    have hUs : star U = U := cfc_predicate (fun t => 1 - g t) A
    have hUAU : ‖U * A * U‖ ≤ δ := by
      have h : U * A * U = cfc (fun t => (1 - g t) * t * (1 - g t)) A := by
        rw [cfc_mul (fun t => (1 - g t) * t) (fun t => 1 - g t) A
          ((continuous_const.sub hg).mul continuous_id).continuousOn
          (continuous_const.sub hg).continuousOn,
          cfc_mul (fun t => 1 - g t) (fun t => t) A (continuous_const.sub hg).continuousOn
          continuous_id.continuousOn, cfc_id' ℝ A]
      rw [h]
      refine norm_cfc_le hδ.le fun t ht => ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hApos ht
      have hp : 0 < δ + t := by positivity
      have heq : (1 - g t) * t * (1 - g t) = δ * (δ / (δ + t)) * (t / (δ + t)) := by
        simp only [g, abs_of_nonneg ht0]
        field_simp
        ring
      rw [heq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hp).2 (by linarith)) |>.trans
        (mul_le_of_le_one_right hδ.le ((div_le_one hp).2 (by linarith)))
    have key : ∀ v, ‖star (x : H →L[ℂ] H) (U v)‖ ≤ √δ * ‖v‖ := by
      intro v
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      have hsum : ∀ w, (⟪w, A w⟫_ℂ).re = ∑ y ∈ F, ‖star (y : H →L[ℂ] H) w‖ ^ 2 := fun w => by
        rw [hA, sum_apply, inner_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, inner_self_eq_norm_sq_to_K]
        norm_cast
      calc ‖star (x : H →L[ℂ] H) (U v)‖ ^ 2
          ≤ ∑ y ∈ F, ‖star (y : H →L[ℂ] H) (U v)‖ ^ 2 :=
            Finset.single_le_sum (f := fun y : M.toStarSubalgebra =>
              ‖star (y : H →L[ℂ] H) (U v)‖ ^ 2) (fun _ _ => sq_nonneg _) hx
        _ = (⟪v, (U * A * U) v⟫_ℂ).re := by
          rw [← hsum, mul_apply_eq_comp, mul_apply_eq_comp]
          conv_rhs => rw [← hUs, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
          rw [← ContinuousLinearMap.star_eq_adjoint, hUs]
        _ ≤ ‖v‖ * (δ * ‖v‖) := (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (((U * A * U).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right hUAU (norm_nonneg _))) (norm_nonneg _)))
        _ = (√δ * ‖v‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hδ.le]; ring
    have hop : ‖U * (x : H →L[ℂ] H)‖ ≤ √δ := by
      rw [← norm_star, star_mul, hUs]
      exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) key
    simpa [hU] using ((U * (x : H →L[ℂ] H)).le_opNorm η).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _))

/-- **The kernel of a normal representation is cut out by a central projection** `z`: the
representation is one on `z`, it vanishes exactly on the elements killed by `z`, and the norm of
the image of `x` is that of `x z`. -/
theorem IsNormalMap.exists_central_projection_ker (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : IsNormalMap fun x => f x) :
    ∃ z : M.toStarSubalgebra, IsStarProjection z ∧ (∀ x, Commute x z) ∧ f z = 1 ∧
      (∀ x, f x = 0 ↔ x * z = 0) ∧ ∀ x, ‖f x‖ = ‖((x * z : M.toStarSubalgebra) : H →L[ℂ] H)‖ := by
  classical
  -- the span of the ranges of the kernel
  let S : Set H := {v | ∃ x : M.toStarSubalgebra, f x = 0 ∧ ∃ η, v = (x : H →L[ℂ] H) η}
  set D := Submodule.span ℂ S
  set W := D.topologicalClosure with hW
  have : CompleteSpace W := D.isClosed_topologicalClosure.completeSpace_coe
  set e := W.starProjection with he
  have hmem : ∀ {x : M.toStarSubalgebra}, f x = 0 → ∀ η, (x : H →L[ℂ] H) η ∈ W := fun {x} hx η =>
    D.le_topologicalClosure (Submodule.subset_span ⟨x, hx, η, rfl⟩)
  have hcomm : ∀ y : H →L[ℂ] H, (∀ v ∈ S, y v ∈ S) → (∀ v ∈ S, star y v ∈ S) →
      Commute y e := by
    have hinv : ∀ y : H →L[ℂ] H, (∀ v ∈ S, y v ∈ S) → y * e = e * y * e := by
      intro y hy
      have h2 : Set.MapsTo y (D : Set H) (D : Set H) := fun v hv =>
        (Submodule.span_le.2 fun s hs => Submodule.subset_span (hy s hs) :
          D ≤ D.comap y.toLinearMap) hv
      refine ContinuousLinearMap.ext fun v => (Submodule.starProjection_eq_self_iff.2 ?_).symm
      exact h2.closure y.continuous (W.starProjection_apply_mem v)
    intro y hy hy'
    have hes : star e = e := isSelfAdjoint_starProjection W
    have h3 : e * y = e * y * e := by
      have := congrArg star (hinv (star y) hy')
      simpa [star_mul, hes, mul_assoc] using this
    exact (hinv y hy).trans h3.symm
  have heM' : ∀ y ∈ M.commutant, Commute y e := by
    have h : ∀ y ∈ M.commutant, ∀ v ∈ S, y v ∈ S := by
      rintro y hy _ ⟨x, hx, η, rfl⟩
      exact ⟨x, hx, y η, congrArg (fun T : H →L[ℂ] H => T η) (mem_commutant_iff.1 hy _ x.2).symm⟩
    exact fun y hy => hcomm y (h y hy) (h _ (star_mem hy))
  have heM : ∀ y : M.toStarSubalgebra, Commute (y : H →L[ℂ] H) e := by
    have h : ∀ y : M.toStarSubalgebra, ∀ v ∈ S, (y : H →L[ℂ] H) v ∈ S := by
      rintro y _ ⟨x, hx, η, rfl⟩
      exact ⟨y * x, by rw [map_mul, hx, mul_zero], η, rfl⟩
    exact fun y => hcomm y (h y) (h (star y))
  have hemem : e ∈ M := by
    rw [← M.commutant_commutant, mem_commutant_iff]
    exact fun y hy => (heM' y hy).eq
  let E : M.toStarSubalgebra := ⟨e, hemem⟩
  have hE : IsStarProjection E :=
    ⟨Subtype.ext W.isIdempotentElem_starProjection.eq,
      Subtype.ext (isSelfAdjoint_starProjection W)⟩
  have hEc : ∀ y, Commute y E := fun y => Subtype.ext (heM y).eq
  have hxE : ∀ {x}, f x = 0 → x * E = x := fun {x} hx => by
    rw [(hEc x).eq]
    exact Subtype.ext (ContinuousLinearMap.ext fun η =>
      Submodule.starProjection_eq_self_iff.2 (hmem hx η))
  -- the weak limit of kernel elements fixes the span
  have hfE : f E = 0 := by
    choose u hu0 hu1 hu using fun p : Finset {x : M.toStarSubalgebra // f x = 0} × ℕ =>
      exists_norm_sub_mul_le f (p.1.image Subtype.val)
        (fun x hx => by obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx; exact y.2)
        (show (0 : ℝ) < 1 / ((p.2 : ℝ) + 1) by positivity)
    let U : Ultrafilter (Finset {x : M.toStarSubalgebra // f x = 0} × ℕ) := Ultrafilter.of atTop
    obtain ⟨Z, -, hZ⟩ := exists_tendsto_ultrafilter U u (.of_forall hu1)
    have hfZ : f Z = 0 := ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w =>
      tendsto_nhds_unique (IsNormalMap.tendsto f hf (.of_forall hu1) hZ v w)
        (by simp only [hu0, zero_apply]; exact tendsto_const_nhds)
    have hfix : ∀ v ∈ S, (Z : H →L[ℂ] H) v = v := by
      rintro _ ⟨x, hx, η, rfl⟩
      refine ext_inner_left ℂ fun w => tendsto_nhds_unique
        (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hZ _ w) ?_
      refine Tendsto.inner tendsto_const_nhds (Tendsto.mono_left ?_ (Ultrafilter.of_le atTop))
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_gt ((‖η‖ / ε) ^ 2)
      refine ⟨({⟨x, hx⟩}, n), fun p hp => ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      refine (hu p x (Finset.mem_image.2 ⟨⟨x, hx⟩, hp.1 (Finset.mem_singleton_self _), rfl⟩)
        η).trans_lt ?_
      have hp2 : (n : ℝ) ≤ p.2 := Nat.cast_le.2 hp.2
      have hlt : √((‖η‖ / ε) ^ 2) < √((p.2 : ℝ) + 1) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      rw [Real.sqrt_sq (by positivity), div_lt_iff₀ hε] at hlt
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, div_mul_eq_mul_div, one_mul,
        div_lt_iff₀ (by positivity)]
      linarith
    have hfixW : ∀ v ∈ W, (Z : H →L[ℂ] H) v = v := fun v hv =>
      Set.EqOn.closure (f := (Z : H →L[ℂ] H)) (g := id)
        (fun d hd => LinearMap.eqOn_span (f := (Z : H →L[ℂ] H).toLinearMap) (g := LinearMap.id)
          hfix hd) (Z : H →L[ℂ] H).continuous continuous_id hv
    have hZE : Z * E = E :=
      Subtype.ext (ContinuousLinearMap.ext fun v => hfixW _ (W.starProjection_apply_mem v))
    rw [← hZE, map_mul, hfZ, zero_mul]
  have hz : ∀ x, f (x * (1 - E)) = f x := fun x => by
    rw [map_mul, map_sub, map_one, hfE, sub_zero, mul_one]
  have hker : ∀ x, f x = 0 ↔ x * (1 - E) = 0 := fun x =>
    ⟨fun hx => by rw [mul_sub, mul_one, hxE hx, sub_self],
      fun hx => by rw [← hz, hx, map_zero]⟩
  refine ⟨1 - E, hE.one_sub, fun x => (Commute.one_right x).sub_right (hEc x),
    by rw [map_sub, map_one, hfE, sub_zero], hker, fun x => ?_⟩
  -- the sum of `f` and of the reduction to `W` is injective
  have heC : e ∈ M.commutant := mem_commutant_iff.2 fun y hy => (heM ⟨y, hy⟩).eq
  let G := f.prod (reduceRep W heC)
  have hG : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).2 fun y hy => ?_
    have h1 : f y = 0 := congrArg Prod.fst hy
    have h2 : reduceRep W heC y = 0 := congrArg Prod.snd hy
    rw [← hxE h1]
    refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
    have h3 := congrArg (fun T : W →L[ℂ] W => (T ⟨e v, W.starProjection_apply_mem v⟩ : H)) h2
    simpa [coe_reduceRep_apply] using h3
  have hMc := M.isClosed_toStarSubalgebra
  let _ : CStarAlgebra M.toStarSubalgebra := StarSubalgebra.cstarAlgebra M.toStarSubalgebra
  have h2 : reduceRep W heC (x * (1 - E)) = 0 := by
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    rw [coe_reduceRep_apply]
    show (x : H →L[ℂ] H) ((v : H) - e (v : H)) = _
    rw [Submodule.starProjection_eq_self_iff.2 v.2, sub_self, map_zero]
    rfl
  have h := NonUnitalStarAlgHom.norm_map G hG (x * (1 - E))
  rw [show G (x * (1 - E)) = (f x, 0) from Prod.ext (hz x) h2, Prod.norm_def] at h
  refine (max_eq_left ?_).symm.trans h
  exact (norm_zero (E := W →L[ℂ] W)).trans_le (norm_nonneg _)

end VonNeumannAlgebra
