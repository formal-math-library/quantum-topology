import Canon.Other.Proofs.Knot.Concordance.Basic
import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.Knot.SphereThree

/-!
# Concordance is reflexive and symmetric, and isotopy implies it

An ambient isotopy sweeps out a concordance; the product annulus is the case of the constant
isotopy, and running a concordance backwards reverses it.
-/

noncomputable section

open scoped ContDiff

namespace Canon

namespace Concordance

variable {K K' : Knot}

/-- A concordance run backwards. -/
def symm (F : Concordance K K') : Concordance K' K where
  toFun p := ((F.toFun (p.1, 1 - p.2)).1, 1 - (F.toFun (p.1, 1 - p.2)).2)
  smooth := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => F.toFun (p.1, 1 - p.2) :=
      F.smooth.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))
    exact h.fst.prodMk (contDiff_const.sub h.snd)
  periodic s t := by simp [F.periodic]
  mem_cylinder s t ht := by
    have h := F.mem_cylinder s (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨h.1, by linarith [h.2.2], by linarith [h.2.1]⟩
  mem_interior s t ht := by
    have h := F.mem_interior s (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  map_zero i s := by simp [F.map_one i s]
  map_one i s := by simp [F.map_zero i s]
  eq_imp s s' t ht t' ht' h := by
    simp only [Prod.mk.injEq, sub_right_inj] at h
    obtain ⟨h1, h2⟩ := F.eq_imp s s' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      (1 - t') ⟨by linarith [ht'.2], by linarith [ht'.1]⟩ (Prod.ext h.1 h.2)
    exact ⟨by linarith, h2⟩
  immersion s t ht := by
    have hg : HasFDerivAt (fun p : ℝ × ℝ => (p.1, 1 - p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_snd (𝕜 := ℝ)).const_sub 1)
    have hF := (F.smooth.differentiable (by simp) (s, 1 - t)).hasFDerivAt
    have hc := hF.comp (s, t) hg
    have hd : HasFDerivAt (fun p : ℝ × ℝ =>
        ((F.toFun (p.1, 1 - p.2)).1, 1 - (F.toFun (p.1, 1 - p.2)).2))
        (((ContinuousLinearMap.fst ℝ _ _).prod (-ContinuousLinearMap.snd ℝ _ _)).comp
          ((fderiv ℝ F.toFun (s, 1 - t)).comp
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)))) (s, t) :=
      HasFDerivAt.comp (g := fun q : EuclideanSpace ℝ (Fin 4) × ℝ => (q.1, 1 - q.2)) (s, t)
        (hasFDerivAt_fst.prodMk ((hasFDerivAt_snd (𝕜 := ℝ)).const_sub (1 : ℝ))) hc
    rw [hd.fderiv]
    have hi := F.immersion s (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 : Function.Injective
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
      fun a b h => by simpa [Prod.ext_iff] using h
    have h2 : Function.Injective ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) ℝ).prod
        (-ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) ℝ)) :=
      fun a b h => by simpa [Prod.ext_iff] using h
    exact h2.comp (hi.comp h1)
  transverse_zero s := by
    have hd : DifferentiableAt ℝ (fun t => (F.toFun (s, t)).2) 1 :=
      ((F.smooth.comp (contDiff_const.prodMk contDiff_id)).snd.differentiable (by simp)) 1
    have hd' : HasDerivAt (fun t => (F.toFun (s, t)).2)
        (deriv (fun t => (F.toFun (s, t)).2) 1) (1 - id 0) := by simpa using hd.hasDerivAt
    have h := ((hd'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ))).const_sub (1 : ℝ))
    have := F.transverse_one s
    simp only [Function.comp_def] at h
    rw [h.deriv]
    linarith
  transverse_one s := by
    have hd : DifferentiableAt ℝ (fun t => (F.toFun (s, t)).2) 0 :=
      ((F.smooth.comp (contDiff_const.prodMk contDiff_id)).snd.differentiable (by simp)) 0
    have hd' : HasDerivAt (fun t => (F.toFun (s, t)).2)
        (deriv (fun t => (F.toFun (s, t)).2) 0) (1 - id 1) := by simpa using hd.hasDerivAt
    have h := ((hd'.comp (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ))).const_sub (1 : ℝ))
    have := F.transverse_zero s
    simp only [Function.comp_def] at h
    rw [h.deriv]
    linarith

/-- The concordance swept out by an ambient isotopy carrying one knot onto the other. -/
def ofIsotopy (ψ : AmbientIsotopy) (h : CircleReparam)
    (H : ∀ t, ψ.toFun 1 (K.curve t) = K'.curve (h.toFun t)) : Concordance K K' where
  toFun p := ((toSphereThree (ψ.toFun p.2
    (K.curve ((1 - p.2) * p.1 + p.2 * h.symm.toFun p.1)))).1, p.2)
  smooth := by
    have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.2) * p.1 + p.2 * h.symm.toFun p.1 :=
      ((contDiff_const.sub contDiff_snd).mul contDiff_fst).add
        (contDiff_snd.mul (h.symm.smooth.comp contDiff_fst))
    exact (contDiff_coe_toSphereThree.comp
      (ψ.smooth.comp (contDiff_snd.prodMk (K.contDiff_curve.comp hg)))).prodMk contDiff_snd
  periodic s t := by
    have e : (1 - t) * (s + 1) + t * h.symm.toFun (s + 1) =
        ((1 - t) * s + t * h.symm.toFun s) + 1 := by rw [h.symm.map_add_one]; ring
    simp only [e, K.periodic_curve _]
  mem_cylinder s t ht := ⟨mem_sphere_zero_iff_norm.1 (toSphereThree _).2, ht⟩
  mem_interior s t ht := ht
  map_zero i s := by simp [ψ.map_zero, K.curve_apply i]
  map_one i s := by
    simp only [sub_self, zero_mul, zero_add, one_mul, H, K'.curve_apply i]
    congr
    exact h.toFun_symm s
  eq_imp s s' t _ t' _ he := by
    simp only [Prod.mk.injEq] at he
    obtain ⟨he, rfl⟩ := he
    refine ⟨rfl, ?_⟩
    have e1 := toSphereThree_injective (Subtype.ext he)
    have e2 := congrArg (ψ.invFun t) e1
    rw [ψ.left_inv, ψ.left_inv] at e2
    obtain ⟨-, k, hk⟩ := K.1.eq_imp _ _ _ _ e2
    refine ⟨k, ?_⟩
    have hmono : StrictMonoOn (fun u => (1 - t) * u + t * h.symm.toFun u) Set.univ := by
      intro u _ v _ huv
      have := h.symm.strictMono huv
      rcases eq_or_lt_of_le ‹t ∈ Set.Icc (0 : ℝ) 1›.1 with rfl | hpos
      · simpa using huv
      · have h1 : t * h.symm.toFun u < t * h.symm.toFun v := by nlinarith
        have h2 : (1 - t) * u ≤ (1 - t) * v :=
          mul_le_mul_of_nonneg_left huv.le (by linarith [‹t ∈ Set.Icc (0 : ℝ) 1›.2])
        show (1 - t) * u + _ < (1 - t) * v + _
        linarith
    refine hmono.injOn (Set.mem_univ _) (Set.mem_univ _) ?_
    show (1 - t) * s' + t * h.symm.toFun s' = (1 - t) * (s + k) + t * h.symm.toFun (s + k)
    rw [h.symm.map_add_int, hk]; ring
  immersion s t ht := by
    let g : ℝ → ℝ := fun u => (1 - t) * u + t * h.symm.toFun u
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => ψ.toFun t (K.curve (g u))
    have hgd : ∀ u, HasDerivAt g ((1 - t) + t * deriv h.symm.toFun u) u := fun u => by
      simpa using! ((hasDerivAt_id u).const_mul (1 - t)).fun_add
        (((h.symm.differentiable u).hasDerivAt).const_mul t)
    have hgp : 0 < (1 - t) + t * deriv h.symm.toFun s := by
      have := h.symm.deriv_pos s
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · simp
      · nlinarith [ht.2]
    have hψ : ContDiff ℝ ∞ (ψ.toFun t) := ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
    have hψ' : ContDiff ℝ ∞ (ψ.invFun t) := ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
    have hKg : HasDerivAt (fun u => K.curve (g u))
        (((1 - t) + t * deriv h.symm.toFun s) • deriv K.curve (g s)) s :=
      ((K.contDiff_curve.differentiable (by simp) (g s)).hasDerivAt).scomp s (hgd s)
    have hγ : HasDerivAt γ (fderiv ℝ (ψ.toFun t) (K.curve (g s))
        (((1 - t) + t * deriv h.symm.toFun s) • deriv K.curve (g s))) s :=
      (hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hKg
    have hγ0 : deriv γ s ≠ 0 := by
      intro h0
      have hi := (hψ'.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s
        (hγ.differentiableAt.hasDerivAt)
      rw [h0, _root_.map_zero, show ψ.invFun t ∘ γ = fun u => K.curve (g u) from
        funext fun u => ψ.left_inv t _] at hi
      exact smul_ne_zero hgp.ne' (K.deriv_curve_ne_zero _) (hKg.unique hi)
    have hδ := deriv_coe_toSphereThree_comp_ne_zero hγ.differentiableAt hγ0
    let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ := fun p => ((toSphereThree (ψ.toFun p.2
      (K.curve ((1 - p.2) * p.1 + p.2 * h.symm.toFun p.1)))).1, p.2)
    have hFs : ContDiff ℝ ∞ F := by
      have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.2) * p.1 + p.2 * h.symm.toFun p.1 :=
        ((contDiff_const.sub contDiff_snd).mul contDiff_fst).add
          (contDiff_snd.mul (h.symm.smooth.comp contDiff_fst))
      exact (contDiff_coe_toSphereThree.comp
        (ψ.smooth.comp (contDiff_snd.prodMk (K.contDiff_curve.comp hg)))).prodMk contDiff_snd
    have hd := (hFs.differentiable (by simp) (s, t)).hasFDerivAt
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hsnd : (fderiv ℝ F (s, t) v).2 = v.2 := by
      have : HasFDerivAt (fun p => (F p).2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
        hasFDerivAt_snd
      exact congrArg (fun L => L v) (hd.snd.unique this)
    have hcol : (fderiv ℝ F (s, t) (1, 0)).1 =
        deriv (fun u => (toSphereThree (γ u)).1) s := by
      have hl : HasDerivAt (fun u : ℝ => (u, t)) ((1, 0) : ℝ × ℝ) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
      have := (hd.fst.comp_hasDerivAt s hl).deriv
      exact this.symm
    change fderiv ℝ F (s, t) v = 0 at hv
    have h2 : v.2 = 0 := by rw [← hsnd, hv]; rfl
    have hv' : v = v.1 • ((1, 0) : ℝ × ℝ) := by ext <;> simp [h2]
    rw [hv', map_smul] at hv
    have := congrArg Prod.fst hv
    rw [Prod.smul_fst, hcol, Prod.fst_zero, smul_eq_zero] at this
    exact Prod.ext (this.resolve_right hδ) h2
  transverse_zero s := by simp
  transverse_one s := by simp

/-- The product annulus. -/
protected def refl (K : Knot) : Concordance K K :=
  ofIsotopy .refl .id fun _ => rfl

end Concordance

namespace Knot

lemma isConcordant_refl (K : Knot) : K.IsConcordant K := ⟨Concordance.refl K⟩

lemma IsConcordant.symm {K K' : Knot} (h : K.IsConcordant K') : K'.IsConcordant K :=
  h.map Concordance.symm

lemma isConcordant_of_isIsotopic {K K' : Knot} (h : K.1.IsIsotopic K'.1) :
    K.IsConcordant K' := by
  obtain ⟨e, ψ, g, hg⟩ := h
  have i : Fin K.1.numComponents := ⟨0, by rw [K.2]; exact one_pos⟩
  refine ⟨Concordance.ofIsotopy ψ (g i) fun t => ?_⟩
  have := hg i t
  rwa [K.curve_apply, K'.curve_apply] at this

end Knot

end Canon
