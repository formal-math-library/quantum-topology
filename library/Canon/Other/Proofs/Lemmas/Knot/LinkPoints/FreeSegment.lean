import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ReplaceComponent
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Free segments between two components

A straight segment between two components of a link is free when it meets the link only at its
ends, is normal to both components there, and their directions are independent. Any two
components of a framed link are joined by one after an isotopy: a small translation of the one
frees the segment between suitable points, and a shear along the segment makes it normal.

## Main definitions

* `Canon.Link.IsFreeSegment`: the conditions on a segment.

## Main results

* `Canon.SpatialFramedLink.exists_isIsotopicVia_isFreeSegment`
-/

noncomputable section

open Set Function
open scoped ContDiff RealInnerProductSpace

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The segment from `L.curve i s` to `L.curve j t` is normal to both components, their velocities
there are independent, and its interior misses the link. -/
structure Link.IsFreeSegment (L : Link) (i j : Fin L.numComponents) (s t : ℝ) : Prop where
  normal_left : ⟪deriv (L.curve i) s, L.curve j t - L.curve i s⟫ = 0
  normal_right : ⟪deriv (L.curve j) t, L.curve j t - L.curve i s⟫ = 0
  independent : LinearIndependent ℝ ![deriv (L.curve i) s, deriv (L.curve j) t]
  free : ∀ c ∈ Ioo (0 : ℝ) 1, ∀ k u,
    AffineMap.lineMap (L.curve i s) (L.curve j t) c ≠ L.curve k u

namespace Link

variable (L : Link)

/-- Any two components have independent velocities at some points. -/
theorem exists_linearIndependent_deriv (i j : Fin L.numComponents) :
    ∃ s t, LinearIndependent ℝ ![deriv (L.curve i) s, deriv (L.curve j) t] := by
  by_contra! h
  set v := deriv (L.curve i) 0
  have hv : v ≠ 0 := L.deriv_ne_zero i 0
  have hpar : ∀ t, ∃ a : ℝ, a • v = deriv (L.curve j) t := fun t => by
    simpa using (not_iff_not.2 (LinearIndependent.pair_iff' hv)).1 (h 0 t)
  have hd : ∀ t, HasDerivAt (fun u => ⟪v, L.curve j u⟫) ⟪v, deriv (L.curve j) t⟫ t := fun t => by
    simpa using (hasDerivAt_const t v).inner ℝ
      ((L.smooth j).differentiable (by simp) t).hasDerivAt
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_zero (a := (0 : ℝ)) (b := 1) one_pos
    (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt).continuousOn
    (by rw [show L.curve j 1 = L.curve j 0 by simpa using L.periodic j 0]) fun t _ => hd t
  obtain ⟨a, ha⟩ := hpar c
  rw [← ha, inner_smul_right, real_inner_self_eq_norm_sq] at hc
  refine L.deriv_ne_zero j c ?_
  rw [← ha, (mul_eq_zero.1 hc).resolve_right (by simpa using hv), zero_smul]

end Link

/-- Some vector as small as desired avoids the images of finitely many `C¹` maps of the plane. -/
theorem exists_small_notMem_range {ι : Type*} [Finite ι] (f : ι → ℝ × ℝ → E3)
    (hf : ∀ k, ContDiff ℝ 1 (f k)) {r : ℝ} (hr : 0 < r) :
    ∃ x : E3, ‖x‖ < r ∧ ∀ k p, f k p ≠ x := by
  have hd : dimH (⋃ k, range (f k)) < (Module.finrank ℝ E3 : ENNReal) := by
    rw [dimH_iUnion]
    refine (iSup_le fun k => (hf k).dimH_range_le).trans_lt ?_
    norm_num
  obtain ⟨x, hx, hxr⟩ := (dense_compl_of_dimH_lt_finrank hd).exists_mem_open Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hr⟩
  exact ⟨x, by simpa using hxr, fun k p e => hx (mem_iUnion.2 ⟨k, p, e⟩)⟩

namespace SpatialFramedLink

variable (L : SpatialFramedLink)

/-- A sufficiently small translate of a component misses the other components. -/
theorem exists_translate_radius (j : Fin L.numComponents) :
    ∃ r > 0, ∀ x : E3, ‖x‖ < r → ∀ k, k ≠ j → ∀ s t, L.curve j s + x ≠ L.curve k t := by
  have hK : IsCompact (range (L.curve j)) := L.toLink.isCompact_range_curve j
  have hc : IsClosed (⋃ k : {k // k ≠ j}, range (L.curve k)) :=
    (isCompact_iUnion fun k : {k // k ≠ j} => L.toLink.isCompact_range_curve k).isClosed
  obtain ⟨r, hr, hd⟩ := hK.exists_cthickening_subset_open hc.isOpen_compl (by
    rintro _ ⟨s, rfl⟩ hm
    obtain ⟨⟨k, hk⟩, t, ht⟩ := mem_iUnion.1 hm
    exact hk (L.eq_imp k j t s ht).1)
  refine ⟨r, hr, fun x hx k hk s t e => hd ?_ (mem_iUnion.2 ⟨⟨k, hk⟩, t, rfl⟩)⟩
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_range_self s)
    (by rw [← e, dist_eq_norm, add_sub_cancel_left]; exact hx.le)

/-- After a translation of one component, some segment between two components meets the link
only at its ends. -/
theorem exists_isIsotopicVia_free {i j : Fin L.numComponents} (hij : i ≠ j) :
    ∃ (A : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin A.numComponents) (s t : ℝ),
      L.IsIsotopicVia A e ∧
      LinearIndependent ℝ ![deriv (A.curve (e i)) s, deriv (A.curve (e j)) t,
        A.curve (e j) t - A.curve (e i) s] ∧
      ∀ c ∈ Ioo (0 : ℝ) 1, ∀ k u,
        AffineMap.lineMap (A.curve (e i) s) (A.curve (e j) t) c ≠ A.curve k u := by
  classical
  obtain ⟨s, t, hli⟩ := L.toLink.exists_linearIndependent_deriv i j
  obtain ⟨r, hr, hdisj⟩ := L.exists_translate_radius j
  set p := L.curve i s
  set d := L.curve j t - p with hd
  let f : Option (Fin L.numComponents) → ℝ × ℝ → E3 := fun o w => o.elim
    (w.1 • deriv (L.curve i) s + w.2 • deriv (L.curve j) t - d) fun k =>
      if k = j then (w.1 - 1) • d - w.1 • (L.curve j w.2 - p) else w.1 • (L.curve k w.2 - p) - d
  have hf : ∀ o, ContDiff ℝ 1 (f o) := by
    have hc : ∀ k, ContDiff ℝ 1 fun w : ℝ × ℝ => L.curve k w.2 := fun k =>
      ((L.smooth k).of_le (by simp)).comp contDiff_snd
    rintro (_ | k)
    · exact ((contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)).sub
        contDiff_const
    · simp only [f, Option.elim_some]
      split_ifs
      · exact ((contDiff_fst.sub contDiff_const).smul contDiff_const).sub
          (contDiff_fst.smul ((hc j).sub contDiff_const))
      · exact (contDiff_fst.smul ((hc k).sub contDiff_const)).sub contDiff_const
  obtain ⟨x, hx, hgood⟩ := exists_small_notMem_range f hf hr
  set σ := Real.smoothTransition
  let C : ℝ → ℝ → E3 := fun u w => L.curve j w + σ u • x
  have hfit : ∀ u, FitsAt L j (C u) (L.framing j) := fun u =>
    { smooth := (L.smooth j).add contDiff_const
      periodic := fun w => by simp [C, L.periodic j w]
      deriv_ne_zero := fun w => by simpa [C, deriv_add_const] using L.deriv_ne_zero j w
      eq_imp := fun a b e => (L.eq_imp j j a b (add_right_cancel e)).2
      ne_curve := fun k hk a b => hdisj _ (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg u)]
        exact (mul_le_of_le_one_left (norm_nonneg x) (Real.smoothTransition.le_one u)).trans_lt
          hx) k hk a b
      isFraming := ⟨(L.isFraming j).smooth, (L.isFraming j).periodic, fun w a e =>
        (L.isFraming j).ne_smul_deriv w a (by simpa [C, deriv_add_const] using e)⟩ }
  have hiso := L.isIsotopicVia_replace_family (C := C) (W := fun _ => L.framing j)
    (((L.smooth j).comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const))
    ((L.isFraming j).smooth.comp contDiff_snd) hfit (funext fun w => by simp [C, σ]) rfl
  set A := replace (hfit 1)
  have hi : A.curve i = L.curve i := replace_curve_of_ne _ hij
  have hj : A.curve j = fun w => L.curve j w + x := by
    rw [replace_curve_self]
    funext w
    simp [C, σ]
  refine ⟨A, Equiv.refl _, s, t, hiso, ?_, fun c hc k u e => ?_⟩
  · show LinearIndependent ℝ ![deriv (A.curve i) s, deriv (A.curve j) t, A.curve j t - A.curve i s]
    rw [hi, hj, deriv_add_const]
    refine linearIndependent_finSucc'.2 ⟨?_, ?_⟩
    · rw [show Fin.init ![deriv (L.curve i) s, deriv (L.curve j) t, L.curve j t + x - L.curve i s] =
        ![deriv (L.curve i) s, deriv (L.curve j) t] from funext fun k => by fin_cases k <;> rfl]
      exact hli
    · intro hm
      have hm' : L.curve j t + x - p ∈ Submodule.span ℝ
          {deriv (L.curve i) s, deriv (L.curve j) t} := by
        refine Submodule.span_mono ?_ hm
        rintro _ ⟨k, rfl⟩
        fin_cases k <;> simp [Fin.init]
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hm'
      refine hgood none (a, b) ?_
      simp only [f, Option.elim_none, hab, hd]
      abel
  · change Fin L.numComponents at k
    change AffineMap.lineMap (A.curve i s) (A.curve j t) c = A.curve k u at e
    simp only [hi, hj, AffineMap.lineMap_apply_module'] at e
    have h1 : (1 : ℝ) - c ≠ 0 := (sub_pos.2 hc.2).ne'
    rcases eq_or_ne k j with rfl | hk
    · rw [hj] at e
      refine hgood (some k) ((1 - c)⁻¹, u) ?_
      simp only [f, Option.elim_some, if_true]
      refine (smul_right_injective E3 h1 ?_).symm
      simp only [smul_sub, smul_smul, mul_sub, mul_inv_cancel₀ h1, one_smul]
      linear_combination (norm := module) -e
    · rw [replace_curve_of_ne _ hk] at e
      refine hgood (some k) (c⁻¹, u) ?_
      simp only [f, Option.elim_some, if_neg hk]
      refine (smul_right_injective E3 hc.1.ne' ?_).symm
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hc.1.ne', one_smul]
      linear_combination (norm := module) e

/-- A linear shear along `u`, as an ambient isotopy. -/
def shearIsotopy (φ : E3 →L[ℝ] ℝ) (u : E3) (hu : φ u = 0) : AmbientIsotopy where
  toFun a x := x + (a * φ x) • u
  invFun a x := x - (a * φ x) • u
  smooth := contDiff_snd.add
    ((contDiff_fst.mul (φ.contDiff.comp contDiff_snd)).smul contDiff_const)
  smooth_inv := contDiff_snd.sub
    ((contDiff_fst.mul (φ.contDiff.comp contDiff_snd)).smul contDiff_const)
  left_inv a x := by simp [hu]
  right_inv a x := by simp [hu]
  map_zero x := by simp

/-- Any two components of a framed link are, after an isotopy, joined by a free segment. -/
theorem exists_isIsotopicVia_isFreeSegment {i j : Fin L.numComponents} (hij : i ≠ j) :
    ∃ (A : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin A.numComponents) (s t : ℝ),
      L.IsIsotopicVia A e ∧ A.toLink.IsFreeSegment (e i) (e j) s t := by
  obtain ⟨B, e, s, t, hB, hli, hfree⟩ := L.exists_isIsotopicVia_free hij
  set T₁ := deriv (B.curve (e i)) s
  set T₂ := deriv (B.curve (e j)) t
  set u := B.curve (e j) t - B.curve (e i) s
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb : ∀ k, b k = ![T₁, T₂, u] k := fun k => by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hu : ‖u‖ ^ 2 ≠ 0 := by
    simpa using hli.ne_zero (2 : Fin 3)
  let φ : E3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord 2) -
    (‖u‖ ^ 2)⁻¹ • innerSL ℝ u
  have hφ : φ u = 0 := by
    simp only [φ, sub_apply, smul_apply,
      innerSL_apply_apply, LinearMap.coe_toContinuousLinearMap', real_inner_self_eq_norm_sq,
      smul_eq_mul, inv_mul_cancel₀ hu]
    rw [show u = b 2 by rw [hb]; rfl]
    simp
  have hφT : ∀ k : Fin 3, k ≠ 2 → φ (b k) = -((‖u‖ ^ 2)⁻¹ * ⟪u, b k⟫) := fun k hk => by
    simp [φ, Ne.symm hk]
  set ψ := shearIsotopy φ u hφ
  have hvia : B.IsIsotopicVia (B.stage ψ 1) (Equiv.refl _) :=
    ⟨ψ, fun _ => .id, fun _ _ => rfl, fun k => ((B.stage ψ 1).isFraming k).homotopic_refl⟩
  refine ⟨B.stage ψ 1, e, s, t, hB.trans hvia, ?_⟩
  have hmap : ∀ (k : Fin B.numComponents) w,
      (B.stage ψ 1).curve k w = B.curve k w + φ (B.curve k w) • u := fun k w => by
    simp [stage, ψ, shearIsotopy]
  have hder : ∀ (k : Fin B.numComponents) w, deriv ((B.stage ψ 1).curve k) w =
      deriv (B.curve k) w + φ (deriv (B.curve k) w) • u := fun k w => by
    have h := ((B.smooth k).differentiable (by simp) w).hasDerivAt
    rw [show (B.stage ψ 1).curve k = fun w => B.curve k w + φ (B.curve k w) • u from
      funext (hmap k)]
    exact (h.add ((φ.hasFDerivAt.comp_hasDerivAt w h).smul_const u)).deriv
  have hdiff : (B.stage ψ 1).curve (e j) t - (B.stage ψ 1).curve (e i) s = u := by
    rw [hmap, hmap]
    linear_combination (norm := module)
      (congrArg (· • u) (show φ (B.curve (e j) t) - φ (B.curve (e i) s) = 0 by
        rw [← map_sub]; exact hφ))
  have hn : ∀ k : Fin 3, k ≠ 2 → ⟪b k + φ (b k) • u, u⟫ = 0 := fun k hk => by
    rw [hφT k hk, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, neg_mul,
      mul_assoc, mul_comm (⟪u, b k⟫) _, ← mul_assoc, inv_mul_cancel₀ hu, one_mul, real_inner_comm]
    ring
  let Λ : E3 →ₗ[ℝ] E3 := LinearMap.id + φ.toLinearMap.smulRight u
  have hlin : ∀ x, x + φ x • u = Λ x := fun _ => rfl
  refine ⟨?_, ?_, ?_, fun c hc k w => ?_⟩
  · refine (congrArg₂ (fun x y : E3 => ⟪x, y⟫) (hder (e i) s) hdiff).trans ?_
    rw [show deriv (B.curve (e i)) s = b 0 from (hb 0).symm]
    exact hn 0 (by decide)
  · refine (congrArg₂ (fun x y : E3 => ⟪x, y⟫) (hder (e j) t) hdiff).trans ?_
    rw [show deriv (B.curve (e j)) t = b 1 from (hb 1).symm]
    exact hn 1 (by decide)
  · refine (congrArg₂ (fun x y : E3 => LinearIndependent ℝ ![x, y]) ((hder (e i) s).trans (hlin _))
      ((hder (e j) t).trans (hlin _))).mpr ?_
    have h2 : LinearIndependent ℝ ![T₁, T₂] := by
      convert hli.comp ![(0 : Fin 3), 1] (by decide) using 1
      funext k; fin_cases k <;> rfl
    have hker : LinearMap.ker Λ = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx => by
      have h0 : x + φ x • u = 0 := hx
      have := congrArg φ h0
      rw [map_add, map_smul, hφ, smul_zero, add_zero, map_zero] at this
      simpa [this] using h0
    rw [LinearIndependent.pair_iff] at h2 ⊢
    intro a a' h
    refine h2 a a' (LinearMap.ker_eq_bot.1 hker ?_)
    rwa [map_add, map_smul, map_smul, map_zero]
  · intro h
    refine hfree c hc k w (ψ.injective_at 1 ?_)
    have h' : ∀ x, ψ.toFun 1 x = Λ x := fun x => by
      simp [ψ, shearIsotopy, Λ]
    calc ψ.toFun 1 (AffineMap.lineMap (B.curve (e i) s) (B.curve (e j) t) c)
        = AffineMap.lineMap (ψ.toFun 1 (B.curve (e i) s)) (ψ.toFun 1 (B.curve (e j) t)) c := by
          rw [h', h', h']
          exact Λ.toAffineMap.apply_lineMap _ _ c
      _ = _ := h

end SpatialFramedLink

end Canon

end
