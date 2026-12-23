import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleChart

/-!
# Oriented coordinates at a saddle of index two

At a critical point of index two a gradient-like field has linear coordinates in pairs of complex
numbers, in which the reflected axes of the first plane followed by those of the second form a
positive frame, for a given orientation.

## Main definitions

* `Canon.saddleEquiv J`: pairs of complex numbers as four-space, the first plane read through `J`.

## Main results

* `Canon.exists_saddleData`.
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

/-- Pairs of complex numbers as points of four-space, the first plane read through `J`. -/
def saddleEquiv (J : ℂ ≃ₗᵢ[ℝ] ℂ) : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[(J q.1).re, (J q.1).im, q.2.re, q.2.im]
      invFun := fun y => (J.symm ⟨y 0, y 1⟩, ⟨y 2, y 3⟩)
      map_add' := fun q q' => by ext l; fin_cases l <;> simp
      map_smul' := fun c q => by ext l; fin_cases l <;> simp [Complex.smul_re, Complex.smul_im,
        -Complex.real_smul]
      left_inv := fun q => by simp
      right_inv := fun y => by ext l; fin_cases l <;> simp }

theorem saddleEquiv_apply (J : ℂ ≃ₗᵢ[ℝ] ℂ) (q : ℂ × ℂ) :
    saddleEquiv J q = !₂[(J q.1).re, (J q.1).im, q.2.re, q.2.im] := rfl

theorem linFlow_saddleEquiv (J : ℂ ≃ₗᵢ[ℝ] ℂ) (t : ℝ) (q : ℂ × ℂ) :
    linFlow 2 t (saddleEquiv J q) = saddleEquiv J (saddleFlow t q) := by
  ext l
  fin_cases l <;> simp [linFlow_apply, morseSign, saddleEquiv_apply, saddleFlow, mul_comm,
    Complex.smul_re, Complex.smul_im, -Complex.real_smul]

theorem form_saddleEquiv (J : ℂ ≃ₗᵢ[ℝ] ℂ) (q : ℂ × ℂ) :
    ∑ l, morseSign 2 l * saddleEquiv J q l ^ 2 = -‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  rw [← J.norm_map q.1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, Fin.sum_univ_four]
  simp [morseSign, saddleEquiv_apply]
  ring

theorem saddleEquiv_mem_coordBox (J : ℂ ≃ₗᵢ[ℝ] ℂ) {r : ℝ} {q : ℂ × ℂ} (hq : ‖q‖ ≤ r) :
    saddleEquiv J q ∈ coordBox r := by
  have hu : ‖J q.1‖ ≤ r := (J.norm_map q.1).trans_le ((norm_fst_le q).trans hq)
  have hv : ‖q.2‖ ≤ r := (norm_snd_le q).trans hq
  intro l
  fin_cases l <;> simp [saddleEquiv_apply]
  · exact (Complex.abs_re_le_norm _).trans hu
  · exact (Complex.abs_im_le_norm _).trans hu
  · exact (Complex.abs_re_le_norm _).trans hv
  · exact (Complex.abs_im_le_norm _).trans hv

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {F : X → ℝ} {V : X → EuclideanSpace ℝ (Fin 4)}

/-- At a critical point of index two there are linear coordinates oriented as wanted. -/
theorem exists_saddleData (oX : ManifoldOrientation (𝓡 4) X) (h : IsGradientLike F V)
    (hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F) {p : X} (hp : IsCriticalPoint (𝓡 4) F p)
    (hidx : hessianIndex (𝓡 4) F p = 2) :
    ∃ S : SaddleData F V, S.point = p ∧ IsPositiveTangentFrame oX fun k =>
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) S.embed
        ⟨(0 : ℂ × ℂ), (![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)] k : ℂ × ℂ)⟩ := by
  obtain ⟨i, χ, hχ, hlin⟩ := h.2.2 p hp
  have hi : i = 2 := by
    have hm : ∀ l : Fin 4, (morseSign (min i 4) l : ℝ) = morseSign i l := fun l => by
      simp [morseSign, l.isLt]
    have hχ' : IsMorseChart F p (min i 4) χ := by
      obtain ⟨h1, h2, h3, h4⟩ := hχ
      exact ⟨h1, h2, h3, fun x hx => by simp only [hm]; exact h4 x hx⟩
    have h4 := hχ'.hessianIndex_eq (min_le_right i 4) ((hF p).of_le (WithTop.coe_le_coe.2 le_top))
    omega
  subst hi
  obtain ⟨hat, hsrc, hzero, hheight⟩ := hχ
  have hlc : IsLinearChart V p 2 χ := ⟨hat, hsrc, hzero, hlin⟩
  obtain ⟨r, hr, hsub⟩ := exists_coordBox_subset (χ.open_target.mem_nhds
    (hzero ▸ χ.map_source hsrc))
  let S : (ℂ ≃ₗᵢ[ℝ] ℂ) → SaddleData F V := fun J =>
    { point := p
      coords := χ
      equiv := saddleEquiv J
      radius := r
      radius_pos := hr
      isLinearChart := hlc
      isCriticalPoint := hp
      height_eq := hheight
      linFlow_equiv := linFlow_saddleEquiv J
      form_equiv := form_saddleEquiv J
      equiv_mem_coordBox := fun _ hq => saddleEquiv_mem_coordBox J hq
      coordBox_subset := hsub }
  let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    differential (𝓡 4) (𝓡 4) χ.symm 0
  have ht : (0 : EuclideanSpace ℝ (Fin 4)) ∈ χ.target := hzero ▸ χ.map_source hsrc
  have hmd : MDifferentiableAt (𝓡 4) (𝓡 4) χ.symm 0 :=
    (hlc.mdifferentiable).mdifferentiableAt_symm ht
  have hD : Bijective D := bijective_differential (I := 𝓡 4) (J := 𝓡 4) (n := ∞)
    ⟨⟨χ.symm.toPartialEquiv, χ.open_target, χ.open_source, contMDiffOn_symm_of_mem_maximalAtlas hat,
      contMDiffOn_of_mem_maximalAtlas hat⟩, ht, fun _ _ => rfl⟩ (by simp)
  set axes : Fin 4 → ℂ × ℂ := ![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)] with haxes
  have hval : ∀ J k, tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (S J).embed ⟨(0 : ℂ × ℂ), axes k⟩ =
      ⟨p, D (saddleEquiv J (axes k))⟩ := fun J k => by
    have he : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (fun q => χ.symm (saddleEquiv J q)) 0 =
        D.comp (saddleEquiv J : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4)) := by
      have h2 : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (saddleEquiv J) 0
          (saddleEquiv J : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
        ((saddleEquiv J : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4)).hasFDerivAt).hasMFDerivAt
      have h1 : HasMFDerivAt (𝓡 4) (𝓡 4) χ.symm (saddleEquiv J 0) D := by
        rw [map_zero]; exact hmd.hasMFDerivAt
      exact (h1.comp 0 h2).mfderiv
    refine TotalSpace.ext ((S J).embed_zero) (heq_of_eq ?_)
    exact DFunLike.congr_fun he (axes k)
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  induction ho : oX.orient p using Module.Ray.ind with | h g hg =>
  let vec : (ℂ ≃ₗᵢ[ℝ] ℂ) → Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) → EuclideanSpace ℝ (Fin 4) :=
    fun J i => D (saddleEquiv J (axes (Fin.cast h4 i)))
  have hgood : ∀ J, 0 < g (vec J) → ∃ S : SaddleData F V, S.point = p ∧
      IsPositiveTangentFrame oX fun k => tangentMap 𝓘(ℝ, ℂ × ℂ)
        (𝓡 4) S.embed ⟨(0 : ℂ × ℂ), axes k⟩ :=
    fun J hJ => by
    refine ⟨S J, rfl, p, h4, fun k => congrArg TotalSpace.proj (hval J k),
      g, hg, ho.symm, ?_⟩
    refine hJ.trans_le (le_of_eq (congrArg g (funext fun k => ?_)))
    exact (congrArg (fun e : TangentBundle (𝓡 4) X => (e.2 : EuclideanSpace ℝ (Fin 4)))
      (hval J (Fin.cast h4 k))).symm
  let J₁ : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.refl ℝ ℂ
  let J₂ : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE
  have hflip : vec J₂ = update (vec J₁) (Fin.cast h4.symm 0) (-vec J₁ (Fin.cast h4.symm 0)) := by
    funext i
    obtain ⟨k, rfl⟩ : ∃ k, Fin.cast h4.symm k = i := ⟨Fin.cast h4 i, by simp⟩
    by_cases hk : k = 0
    · subst hk
      rw [update_self]
      simp only [vec, Fin.cast_cast, Fin.cast_eq_self]
      rw [← map_neg]
      congr 1
      ext l
      fin_cases l <;> simp [axes, saddleEquiv_apply, J₁, J₂]
    · rw [update_of_ne (fun h => hk (Fin.ext (by simpa using congrArg Fin.val h)))]
      simp only [vec, Fin.cast_cast, Fin.cast_eq_self]
      congr 1
      fin_cases k <;> simp [axes, saddleEquiv_apply, J₁, J₂] at hk ⊢
  have hne : g (vec J₁) ≠ 0 := by
    let e : (ℂ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (saddleEquiv J₁).toLinearEquiv.trans (LinearEquiv.ofBijective D.toLinearMap hD)
    have hli : LinearIndependent ℝ axes := by
      refine Fintype.linearIndependent_iff.2 fun c hc => ?_
      simp [axes, Fin.sum_univ_four, Prod.ext_iff, Complex.ext_iff] at hc
      intro k
      fin_cases k <;> simp <;> tauto
    have hlv : LinearIndependent ℝ (vec J₁) := by
      show LinearIndependent ℝ ((e.toLinearMap ∘ axes) ∘ Fin.cast h4)
      exact (hli.map' _ e.ker).comp _ (Fin.cast_injective _)
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) := ⟨Fin.cast h4.symm 0⟩
    have := (g.map_basis_ne_zero_iff
      (basisOfLinearIndependentOfCardEqFinrank hlv (by simp))).2 hg
    rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at this
  rcases hne.lt_or_gt with hlt | hgt
  · refine hgood J₂ ?_
    rw [hflip, g.map_update_neg, update_eq_self]
    exact neg_pos.2 hlt
  · exact hgood J₁ hgt

end Canon

end
