import Canon.Other.Proofs.Knot.Framed.Basic
import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension

/-!
# Isotopy extension for framed links

The ends of a smooth family of framed links are isotopic framed links: near each member the
isotopy of a small vector field carries the curves exactly and the framing to a nearby one.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The velocity is jointly smooth in the time and the parameter. -/
private lemma contDiff_velocity {H : ℝ → ℝ → E} (hH : ContDiff ℝ ∞ (uncurry H)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (H p.1) p.2 := by
  have he : (fun p : ℝ × ℝ => deriv (H p.1) p.2) =
      fun p => fderiv ℝ (uncurry H) p (0, 1) := by
    funext p
    have h : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hH.differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.2 h).deriv
  rw [he]
  exact (hH.fderiv_right (by norm_num)).clm_apply contDiff_const

namespace SpatialFramedLink

/-- A smooth family of framed links joins framed links that are isotopic, component by component. -/
theorem isIsotopicVia_of_family {F G : SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents) {H W : Fin F.numComponents → ℝ → ℝ → E}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) (hW : ∀ i, ContDiff ℝ ∞ (uncurry (W i)))
    (hp : ∀ i u, Periodic (H i u) 1) (hd : ∀ i u t, deriv (H i u) t ≠ 0)
    (heq : ∀ u i j s t, H i u s = H j u t → i = j ∧ ∃ k : ℤ, t = s + k)
    (hfr : ∀ i u, IsFraming (H i u) (W i u))
    (h0 : ∀ i, H i 0 = F.curve i) (hW0 : ∀ i, W i 0 = F.framing i)
    (h1 : ∀ i, H i 1 = G.curve (e i)) (hW1 : ∀ i, W i 1 = G.framing (e i)) :
    F.IsIsotopicVia G e := by
  let M : ℝ → SpatialFramedLink := fun u =>
    { numComponents := F.numComponents
      curve := fun i => H i u
      smooth := fun i => (hH i).comp (contDiff_const.prodMk contDiff_id)
      periodic := fun i => hp i u
      deriv_ne_zero := fun i => hd i u
      eq_imp := heq u
      framing := fun i => W i u
      isFraming := fun i => hfr i u }
  have hloc : ∀ u₀, ∀ᶠ u in 𝓝 u₀, (M u₀).IsIsotopicVia (M u) (Equiv.refl _) := by
    intro u₀
    obtain ⟨X, hX, hX0, hev⟩ := (M u₀).toLink.exists_vectorField hH (u₀ := u₀) fun i => rfl
    let P : Fin F.numComponents → ℝ → ℝ → E := fun i u t =>
      W i u₀ t + fderiv ℝ X (u, H i u₀ t) (0, W i u₀ t)
    have hP : ∀ i, ContDiff ℝ ∞ (uncurry (P i)) := fun i => by
      have hc : ∀ f : ℝ → ℝ → E, ContDiff ℝ ∞ (uncurry f) →
          ContDiff ℝ ∞ fun p : ℝ × ℝ => f u₀ p.2 := fun f hf =>
        hf.comp (contDiff_const.prodMk contDiff_snd)
      exact (hc _ (hW i)).add (((hX.fderiv_right (by norm_num)).comp
        (contDiff_fst.prodMk (hc _ (hH i)))).clm_apply (contDiff_const.prodMk (hc _ (hW i))))
    have hP0 : ∀ i t, P i u₀ t = W i u₀ t := fun i t => by
      have hd0 : fderiv ℝ (fun y => X (u₀, y)) (H i u₀ t) = 0 := by
        rw [show (fun y => X (u₀, y)) = fun _ => (0 : E) from funext hX0]; simp
      have := ((hX.differentiable (by simp) (u₀, H i u₀ t)).hasFDerivAt.comp (H i u₀ t)
        (hasFDerivAt_prodMk_right u₀ (H i u₀ t))).fderiv
      rw [show (X ∘ fun y => (u₀, y)) = fun y => X (u₀, y) from rfl, hd0] at this
      simpa [P] using DFunLike.congr_fun this.symm (W i u₀ t)
    have hopen : ∀ i, ∀ᶠ u in 𝓝 u₀, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        LinearIndependent ℝ
          ![deriv (H i u) p.2, (1 - p.1) • P i u p.2 + p.1 • W i u p.2] := by
      intro i
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
        fun p _ => ?_
      have hc : Continuous fun q : ℝ × ℝ × ℝ =>
          ![deriv (H i q.1) q.2.2, (1 - q.2.1) • P i q.1 q.2.2 + q.2.1 • W i q.1 q.2.2] := by
        refine continuous_pi fun j => ?_
        fin_cases j
        · exact (contDiff_velocity (hH i)).continuous.comp
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
        · exact ((continuous_const.sub (continuous_fst.comp continuous_snd)).smul
            ((hP i).continuous.comp (continuous_fst.prodMk
              (continuous_snd.comp continuous_snd)))).add
            ((continuous_fst.comp continuous_snd).smul ((hW i).continuous.comp
              (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
      refine hc.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds ?_)
      show LinearIndependent ℝ ![_, _]
      rw [LinearIndependent.pair_iff' (hd i u₀ p.2), hP0]
      intro a h
      exact (hfr i u₀).ne_smul_deriv p.2 a (by rw [h, ← add_smul, sub_add_cancel, one_smul])
    filter_upwards [hev, eventually_all.2 hopen] with u hu hlin
    obtain ⟨ψ, hψX, hψ⟩ := hu fun i => hp i u
    have hψs : ∀ w, ContDiff ℝ ∞ (ψ.toFun w) ∧ ContDiff ℝ ∞ (ψ.invFun w) := fun w =>
      ⟨ψ.smooth.comp (contDiff_const.prodMk contDiff_id),
        ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)⟩
    refine ⟨ψ, fun _ => .id, fun i t => hψ i t, fun i => ?_⟩
    have hdψ : ∀ t, fderiv ℝ (ψ.toFun 1) (H i u₀ t) (W i u₀ t) = P i u t := fun t => by
      have h := (hasFDerivAt_id (H i u₀ t)).add
        ((hX.differentiable (by simp) (u, H i u₀ t)).hasFDerivAt.comp (H i u₀ t)
          (hasFDerivAt_prodMk_right u (H i u₀ t)))
      rw [show ψ.toFun 1 = fun x => x + X (u, x) from funext hψX]
      exact DFunLike.congr_fun h.fderiv (W i u₀ t)
    show AreFramingsHomotopic (H i u) (fun t => fderiv ℝ (ψ.toFun 1) (H i u₀ t) (W i u₀ t))
      (W i u)
    rw [show (fun t => fderiv ℝ (ψ.toFun 1) (H i u₀ t) (W i u₀ t)) = P i u from funext hdψ]
    have hPf : IsFraming (H i u) (P i u) := by
      have h : IsFraming (fun t => ψ.toFun 1 (H i u₀ t))
          (fun t => fderiv ℝ (ψ.toFun 1) (H i u₀ t) (W i u₀ t)) := (hfr i u₀).map (hψs 1).1 (hψs 1).2 (ψ.left_inv 1)
        ((hH i).comp (contDiff_const.prodMk contDiff_id)) (hp i u₀)
      rwa [show (fun t => ψ.toFun 1 (H i u₀ t)) = H i u from funext (hψ i),
        show (fun t => fderiv ℝ (ψ.toFun 1) (H i u₀ t) (W i u₀ t)) = P i u from funext hdψ] at h
    set σ := Real.smoothTransition
    refine ⟨fun s t => (1 - σ s) • P i u t + σ s • W i u t, ?_, fun s => ?_,
      by funext t; simp [σ], by funext t; simp [σ]⟩
    · have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      exact ((contDiff_const.sub hσ).smul (hPf.smooth.comp contDiff_snd)).add
        (hσ.smul ((hfr i u).smooth.comp contDiff_snd))
    · refine ⟨(hPf.smooth.const_smul _).add ((hfr i u).smooth.const_smul _),
        fun t => by simp [hPf.periodic t, (hfr i u).periodic t], fun t c h => ?_⟩
      have hv := hlin i (σ s, Int.fract t)
        ⟨⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩,
          Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      have hper : ∀ {f : ℝ → E}, Periodic f 1 → f (Int.fract t) = f t := fun {f} hf => by
        simpa [Int.self_sub_fract, ← Int.self_sub_floor] using hf.sub_int_mul_eq ⌊t⌋ (x := t)
      have hdp : Periodic (deriv (H i u)) 1 := fun x => by
        rw [← deriv_comp_add_const]
        exact congrArg (fun f => deriv f x) (funext (hp i u))
      rw [LinearIndependent.pair_iff' (hd i u _)] at hv
      refine hv c ?_
      rw [hper hdp, hper hPf.periodic, hper (hfr i u).periodic]
      exact h.symm
  have hconst : IsLocallyConstant fun u => (M 0).IsIsotopicVia (M u) (Equiv.refl _) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun u₀ => (hloc u₀).mono fun u hu =>
      propext ⟨fun h => h.trans hu.symm, fun h => h.trans hu⟩
  have h01 : (M 0).IsIsotopicVia (M 1) (Equiv.refl _) :=
    (hconst.apply_eq_of_preconnectedSpace 0 1).mp
      ⟨.refl, fun _ => .id, fun _ _ => rfl, fun i => by
        simpa [AmbientIsotopy.refl, CircleReparam.id] using ((M 0).isFraming i).homotopic_refl⟩
  have hF : F.IsIsotopicVia (M 0) (Equiv.refl _) := ⟨.refl, fun _ => .id,
    fun i t => (congrFun (h0 i) t).symm, fun i => by
      simpa [M, AmbientIsotopy.refl, CircleReparam.id, h0, hW0] using
        (F.isFraming i).homotopic_refl⟩
  have hG : (M 1).IsIsotopicVia G e := ⟨.refl, fun _ => .id,
    fun i t => congrFun (h1 i) t, fun i => by
      simpa [M, AmbientIsotopy.refl, CircleReparam.id, h1, hW1] using
        (G.isFraming (e i)).homotopic_refl⟩
  exact (hF.trans h01).trans hG

/-- A smooth family of framed links joins isotopic framed links. -/
theorem isIsotopic_of_family {F G : SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents) {H W : Fin F.numComponents → ℝ → ℝ → E}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) (hW : ∀ i, ContDiff ℝ ∞ (uncurry (W i)))
    (hp : ∀ i u, Periodic (H i u) 1) (hd : ∀ i u t, deriv (H i u) t ≠ 0)
    (heq : ∀ u i j s t, H i u s = H j u t → i = j ∧ ∃ k : ℤ, t = s + k)
    (hfr : ∀ i u, IsFraming (H i u) (W i u))
    (h0 : ∀ i, H i 0 = F.curve i) (hW0 : ∀ i, W i 0 = F.framing i)
    (h1 : ∀ i, H i 1 = G.curve (e i)) (hW1 : ∀ i, W i 1 = G.framing (e i)) :
    F.IsIsotopic G :=
  ⟨e, isIsotopicVia_of_family e hH hW hp hd heq hfr h0 hW0 h1 hW1⟩

end SpatialFramedLink

end Canon
