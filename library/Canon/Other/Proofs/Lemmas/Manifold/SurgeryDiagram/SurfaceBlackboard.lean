import Canon.Other.Proofs.Lemmas.Knot.Framing.BlackboardHomotopy
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurfaceLink

/-!
# Curves on a graph are framed by the blackboard

Where a surface is nowhere vertical along a curve of it, the direction along the surface across
the curve stays on one side of the vertical planes through its tangents, so it is deformed to the
blackboard field. So bands of such a surface pushed off it give the link of their cores with the
blackboard framing.

## Main results

* `Canon.IsShadowImmersed.areFramingsHomotopic_of_inner_ne_zero`;
* `Canon.SurgeryDiagram.isIsotopicVia_surfaceLink_blackboard`.
-/

noncomputable section

open Set Function
open scoped ContDiff RealInnerProductSpace

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {γ v : ℝ → E3}

/-- A framing nowhere at right angles to the blackboard field is deformed to it. -/
theorem IsShadowImmersed.areFramingsHomotopic_of_inner_ne_zero (hγ : IsShadowImmersed γ)
    (hv : IsFraming γ v) (hne : ∀ t, ⟪v t, blackboardField γ t⟫ ≠ 0) :
    AreFramingsHomotopic γ v (blackboardField γ) := by
  have hf : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      IsFraming γ (normalField γ (fun _ => a) fun _ => b) := fun a b hab =>
    hγ.isFraming_normalField contDiff_const contDiff_const (fun _ => rfl) (fun _ => rfl)
      fun _ => hab
  have e1 : normalField γ (fun _ => 1) (fun _ => 0) = blackboardField γ :=
    funext fun t => by simp [normalField]
  have hb := e1 ▸ hf 1 0 (.inl one_ne_zero)
  -- a segment to `σ` times the field avoids the tangents when that sign is the one of the product
  have key : ∀ σ : ℝ, σ ≠ 0 → (∀ t, 0 < σ * ⟪v t, blackboardField γ t⟫) →
      AreFramingsHomotopic γ v (normalField γ (fun _ => σ) fun _ => 0) := fun σ hσ hpos =>
    areFramingsHomotopic_of_segment hv (hf σ 0 (.inl hσ)) fun s hs t c he => by
      have h0 : ⟪deriv γ t, blackboardField γ t⟫ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [blackboardField]
        ring
      have hn : normalField γ (fun _ => σ) (fun _ => 0) t = σ • blackboardField γ t := by
        simp [normalField]
      have hi := congrArg (fun x => σ * ⟪x, blackboardField γ t⟫) he
      simp only [hn, inner_add_left, real_inner_smul_left, h0, mul_zero] at hi
      have hN : 0 < ⟪blackboardField γ t, blackboardField γ t⟫ := by
        refine real_inner_self_pos.2 fun h => hb.ne_smul_deriv t 0 ?_
        rw [h, zero_smul]
      have h2 : 0 < σ * σ := mul_self_pos.2 hσ
      rcases hs.1.eq_or_lt with rfl | hs'
      · simp [hσ, hne t] at hi
      · nlinarith [hpos t, mul_pos hs' (mul_pos h2 hN), hs.2]
  have hcont : Continuous fun t => ⟪v t, blackboardField γ t⟫ :=
    hv.smooth.continuous.inner hb.smooth.continuous
  rcases (hne 0).lt_or_gt with h | h
  · refine (key (-1) (by norm_num) fun t => ?_).trans (e1 ▸ ?_)
    · have : ⟪v t, blackboardField γ t⟫ < 0 := by
        by_contra! hle
        obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨0, h.le⟩ ⟨t, hle⟩
        exact hne x hx
      linarith
    -- the opposite field turns up and over to the field
    refine (areFramingsHomotopic_of_segment (hf (-1) 0 (.inl (by norm_num)))
      (hf 0 1 (.inr one_ne_zero)) fun s hs t c he => ?_).trans
      (areFramingsHomotopic_of_segment (hf 0 1 (.inr one_ne_zero)) (hf 1 0 (.inl one_ne_zero))
        fun s hs t c he => ?_)
    · refine (hf (-(1 - s)) s ?_).ne_smul_deriv t c ?_
      · exact (em (s = 0)).imp (fun h => by rw [h]; norm_num) id
      · rw [← he]; simp [normalField]; module
    · refine (hf s (1 - s) ?_).ne_smul_deriv t c ?_
      · exact (em (s = 0)).symm.imp id fun h => by rw [h]; norm_num
      · rw [← he]; simp [normalField]; module
  · exact e1 ▸ key 1 one_ne_zero fun t => by
      have : 0 < ⟪v t, blackboardField γ t⟫ := by
        by_contra! hle
        obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨t, hle⟩ ⟨0, h.le⟩
        exact hne x hx
      linarith

namespace SurgeryDiagram

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  (c : LayerCollar F) {m : ℕ} (b : Fin m → SignedBand F)
  (hb : Pairwise (Disjoint on fun i => range (b i).band))

/-- **Bands pushed off a surface that is nowhere vertical along their cores** give the link of
the cores with the blackboard framing. -/
theorem isIsotopicVia_surfaceLink_blackboard {K : Link}
    (hK : ∀ i t, deriv (K.shadow i) t ≠ 0) (e : Fin m ≃ Fin K.numComponents)
    (g : Fin m → CircleReparam)
    (hcore : ∀ i t, c.levelCore (b i) 0 t = K.curve (e i) ((g i).toFun t))
    (hvert : ∀ i t, ⟪c.across (b i) 0 t, blackboardField (c.levelCore (b i) 0) t⟫ ≠ 0) :
    (surfaceLink c b hb).IsIsotopicVia (K.blackboard hK) e := by
  let M : SpatialFramedLink :=
    { numComponents := m
      curve := fun i => c.levelCore (b i) 0
      smooth := fun i => (c.contDiff_levelCore (b i)).comp (contDiff_const.prodMk contDiff_id)
      periodic := fun i => c.periodic_levelCore (b i) 0
      deriv_ne_zero := fun i => c.deriv_thickBand_ne_zero (b i) 0
      eq_imp := fun i j s t h => by
        obtain rfl : i = j := by
          by_contra hne
          exact c.levelCore_ne (b i) 0 (Or.inr ((hb hne).mono (range_subset_iff.2 fun u =>
            mem_range_self (u, (0 : ℝ))) (range_subset_iff.2 fun u =>
              mem_range_self (u, (0 : ℝ))))) s t h
        exact ⟨rfl, c.exists_int_of_levelCore_eq (b i) 0 h⟩
      framing := fun i => c.across (b i) 0
      isFraming := fun i => isFraming_across c (b i) 0 }
  have hfam : (surfaceLink c b hb).IsIsotopicVia M (Equiv.refl (Fin m)) := by
    refine SpatialFramedLink.isIsotopicVia_of_family (F := surfaceLink c b hb) (G := M)
      (Equiv.refl (Fin m)) (H := fun i u => c.levelCore (b i) (1 - u))
      (W := fun i u => c.across (b i) (1 - u)) (fun i => ?_) (fun i => ?_)
      (fun i u => c.periodic_levelCore (b i) _) (fun i u => c.deriv_thickBand_ne_zero (b i) _)
      (fun u i j s t h => ?_) (fun i u => isFraming_across c (b i) _)
      (fun i => by simp [surfaceLink]) (fun i => by simp [surfaceLink]) (fun i => by simp [M]; rfl)
      fun i => by simp [M]; rfl
    · exact (c.contDiff_levelCore (b i)).comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (1 - p.1, p.2))
    · have e₁ : (uncurry fun u => c.across (b i) (1 - u)) = fun p : ℝ × ℝ =>
          fderiv ℝ (c.thickBand (b i) 0) ((p.2, 0), 1 - p.1) ((0, 1), 0) := by
        funext p
        simp only [uncurry, LayerCollar.across, c.fderiv_thickBand_apply]
        rw [add_zero, zero_add]
      rw [e₁]
      exact (((c.contDiff_thickBand (b i) 0).fderiv_right le_rfl).comp
        (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.2, (0 : ℝ)), 1 - p.1))).clm_apply
        contDiff_const
    · obtain rfl : i = j := by
        by_contra hne
        exact c.levelCore_ne (b i) _ (Or.inr ((hb hne).mono (range_subset_iff.2 fun x =>
          mem_range_self (x, (0 : ℝ))) (range_subset_iff.2 fun x => mem_range_self (x, (0 : ℝ)))))
          s t h
      exact ⟨rfl, c.exists_int_of_levelCore_eq (b i) _ h⟩
  suffices hMK : M.IsIsotopicVia (K.blackboard hK) e from hfam.trans hMK
  refine ⟨.refl, g, hcore, fun i => ?_⟩
  set γ := fun t => K.curve (e i) ((g i).toFun t) with hγdef
  have hd : ∀ t, deriv γ t = deriv (g i).toFun t • deriv (K.curve (e i)) ((g i).toFun t) :=
    fun t => (((K.smooth (e i)).differentiable (by simp) _).hasDerivAt.scomp t
      ((g i).differentiable t).hasDerivAt).deriv
  have hγ : IsShadowImmersed γ := by
    refine ⟨(K.smooth _).comp (g i).smooth,
      periodic_comp_circleReparam (K.periodic _) _, fun t => ?_⟩
    have h0 := (Link.isShadowImmersed hK (e i)).sq_pos ((g i).toFun t)
    rw [hd]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
    exact mul_pos (pow_pos ((g i).deriv_pos t) 2) h0
  have hM : c.levelCore (b i) 0 = γ := funext (hcore i)
  simp only [AmbientIsotopy.refl, fderiv_fun_id, ContinuousLinearMap.id_apply]
  show AreFramingsHomotopic γ (c.across (b i) 0)
    fun t => blackboardField (K.curve (e i)) ((g i).toFun t)
  refine (hγ.areFramingsHomotopic_of_inner_ne_zero (hM ▸ isFraming_across c (b i) 0)
    (hM ▸ hvert i)).trans (hγ.areFramingsHomotopic_of_inner_ne_zero
      (IsFraming.comp (h := (g i).toFun) (g i).smooth
        (fun t => ⟨1, by simp [(g i).map_add_one]⟩) (K.smooth _) ((K.blackboard hK).isFraming _))
      fun t => ?_).symm
  have hb' : blackboardField γ t =
      deriv (g i).toFun t • blackboardField (K.curve (e i)) ((g i).toFun t) := by
    ext j
    fin_cases j <;> simp [blackboardField, hd]
  rw [hb', real_inner_smul_right]
  refine mul_ne_zero ((g i).deriv_pos t).ne' (real_inner_self_pos.2 fun h => ?_).ne'
  exact ((K.blackboard hK).isFraming (e i)).ne_smul_deriv ((g i).toFun t) 0
    (by simpa [Link.blackboard] using h)

end SurgeryDiagram

end Canon
