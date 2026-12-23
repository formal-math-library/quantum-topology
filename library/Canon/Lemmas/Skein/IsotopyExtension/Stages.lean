/-
Bands carried along the stages of a diffeotopy, and the cores of a moving family of bands.
-/
import Canon.Lemmas.Skein.IsotopyExtension.TwistedThin
import Canon.Lemmas.Skein.Fibred.Basic

/-!
# Bands along a diffeotopy

An ambient isotopy in the sense of `Skein.AmbientIsotopic` is a diffeomorphism `Φ` of `ℝ × M`
which preserves the first coordinate, the time.  This file moves families of annuli and Möbius
bands along the stages `x ↦ (Φ (u, x)).2` of such a diffeomorphism: the converse of isotopy
extension.

## Main results

* `Skein.IsTwistedBandFamily.comp_diffeomorph`: the image of a family of annuli and Möbius bands
  under a diffeomorphism of the manifold is such a family.
* `Skein.IsTwistedBandFamily.stage`: the same for the stage at any time of a time-preserving
  diffeomorphism of `ℝ × M`; `Skein.contMDiff_stage_comp`: these images depend smoothly on the
  time and on the parameters of the bands.
* `Skein.isCoreFamily_of_isTwistedBandGerm`: the cores of a smooth family of germs of bands,
  reparametrised to period `1`, form a family of core systems (`Skein.Fibred.IsCoreFamily`).
* `Skein.IsTwistedBandFamily.isCoreFamily_stage`: the cores of a family of bands move along a
  diffeotopy through a family of core systems.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The stage at the time `u` of a diffeomorphism of `ℝ × M` which preserves the time is a
diffeomorphism of `M`. -/
theorem exists_diffeomorph_forall_apply_eq_snd
    (Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)) (h1 : ∀ p, (Φ p).1 = p.1)
    (u : ℝ) : ∃ ψ : M ≃ₘ⟮I, I⟯ M, ∀ x, ψ x = (Φ (u, x)).2 := by
  have key : ∀ x, Φ (u, x) = (u, (Φ (u, x)).2) := fun x => Prod.ext (h1 (u, x)) rfl
  have h1' : ∀ p, (Φ.symm p).1 = p.1 := by
    intro p
    have := h1 (Φ.symm p)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  have key' : ∀ x, Φ.symm (u, x) = (u, (Φ.symm (u, x)).2) := fun x =>
    Prod.ext (h1' (u, x)) rfl
  have hmk : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun x : M => (u, x) :=
    contMDiff_const.prodMk contMDiff_id
  exact ⟨
    { toFun := fun x => (Φ (u, x)).2
      invFun := fun x => (Φ.symm (u, x)).2
      left_inv := fun x => by
        change (Φ.symm (u, (Φ (u, x)).2)).2 = x
        rw [← key x, Φ.symm_apply_apply]
      right_inv := fun x => by
        change (Φ (u, (Φ.symm (u, x)).2)).2 = x
        rw [← key' x, Φ.apply_symm_apply]
      contMDiff_toFun := contMDiff_snd.comp (Φ.contMDiff.comp hmk)
      contMDiff_invFun := contMDiff_snd.comp (Φ.symm.contMDiff.comp hmk) }, fun _ => rfl⟩

/-- The stages of a diffeomorphism of `ℝ × M` applied to a smooth map of the plane depend
smoothly on the time and on the point of the plane. -/
theorem contMDiff_stage_comp {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => (Φ (p.1, b p.2)).2 := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞
      fun p : ℝ × ℝ × ℝ => (p.1, b p.2) :=
    contDiff_fst.contMDiff.prodMk (hb.comp contDiff_snd.contMDiff)
  exact contMDiff_snd.comp (Φ.contMDiff.comp h1)

variable [T2Space M] [IsManifold I ∞ M]

/-- The image of a family of pairwise disjoint embedded annuli and Möbius bands under a
diffeomorphism of the manifold is such a family. -/
theorem IsTwistedBandFamily.comp_diffeomorph {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b) (ψ : M ≃ₘ⟮I, I⟯ M) :
    IsTwistedBandFamily I fun i q => ψ (b i q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  refine ⟨fun i => ψ.contMDiff.comp (h1 i), fun i => ?_, fun i s t ht => ?_, ?_,
    fun i s t ht => ?_⟩
  · rcases h2 i with h | h
    · exact Or.inl fun s u => congrArg ψ (h s u)
    · exact Or.inr fun s u => congrArg ψ (h s u)
  · have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => ψ (b i q)) (s, t) =
        (mfderiv I I ψ (b i (s, t))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t)) :=
      mfderiv_comp (s, t) (ψ.contMDiff.mdifferentiableAt (by simp))
        ((h1 i).mdifferentiableAt (by simp))
    rw [hcomp]
    have hinj : Function.Injective (mfderiv I I ψ (b i (s, t))) := by
      rw [← ψ.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (ψ.mfderivToContinuousLinearEquiv (by simp) (b i (s, t))).injective
    exact hinj.comp (h3 i s t ht)
  · intro x hx y hy hxy
    exact h4 hx hy (ψ.injective hxy)
  · exact ((ψ.isLocalDiffeomorph (b i (s, t))).isInteriorPoint_iff (by simp)).1 (h5 i s t ht)

/-- The image of a family of pairwise disjoint embedded annuli and Möbius bands under the stage
at any time of a diffeomorphism of `ℝ × M` which preserves the time is such a family. -/
theorem IsTwistedBandFamily.stage {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b)
    (Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)) (h1 : ∀ p, (Φ p).1 = p.1)
    (u : ℝ) : IsTwistedBandFamily I fun i q => (Φ (u, b i q)).2 := by
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_forall_apply_eq_snd Φ h1 u
  have h := hb.comp_diffeomorph ψ
  simp only [hψ] at h
  exact h

omit [T2Space M] [IsManifold I ∞ M] in
/-- **Cores of a moving family of bands.**  The cores `s ↦ G u i (2π s, 0)` of a smooth family
of germs of annuli and Möbius bands, `u ∈ [0, 1]`, form a smooth family of core systems. -/
theorem isCoreFamily_of_isTwistedBandGerm {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandGerm I (G u)) :
    Fibred.IsCoreFamily I fun u i s => G u i (2 * Real.pi * s, 0) := by
  have hπ : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  refine ⟨fun i => ?_, fun u hu => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, 2 * Real.pi * q.2, (0 : ℝ)) :=
      contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).prodMk contDiff_const)
    exact (hG i).comp h1.contMDiff
  · obtain ⟨g1, g2, g3, -, g5⟩ := hgerm u hu
    refine ⟨fun i => ?_, fun i s => ?_, fun i s => ?_, fun i j s s' h => ?_,
      fun i s => g5 i _⟩
    · have h1 : ContDiff ℝ ∞ fun s : ℝ => (2 * Real.pi * s, (0 : ℝ)) :=
        (contDiff_const.mul contDiff_id).prodMk contDiff_const
      exact (g1 i).comp h1.contMDiff
    · have e : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
      show G u i (2 * Real.pi * (s + 1), 0) = G u i (2 * Real.pi * s, 0)
      rw [e]
      rcases g2 i with h | h
      · exact h _ _
      · rw [h, neg_zero]
    · have hL : HasFDerivAt (fun s : ℝ => (2 * Real.pi * s, (0 : ℝ)))
          (((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
        ((hasFDerivAt_id s).const_mul (2 * Real.pi)).prodMk (hasFDerivAt_const (0 : ℝ) s)
      have hcomp : mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => G u i (2 * Real.pi * s, 0)) s =
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (G u i) (2 * Real.pi * s, 0)).comp
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (2 * Real.pi * s, (0 : ℝ))) s) :=
        mfderiv_comp s ((g1 i).mdifferentiableAt (by simp))
          hL.differentiableAt.mdifferentiableAt
      have hLinj : Function.Injective
          (((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) := by
        intro v w hvw
        have h2 : 2 * Real.pi * v = 2 * Real.pi * w := congrArg Prod.fst hvw
        exact mul_left_cancel₀ hπ h2
      rw [hcomp, mfderiv_eq_fderiv, hL.fderiv]
      exact (g3 i _).comp hLinj
    · obtain ⟨hij, m, hm⟩ := (hgerm u hu).eq_of_core_eq h
      refine ⟨hij, -m, ?_⟩
      have h3 : 2 * Real.pi * s = 2 * Real.pi * (s' + m) := by
        rw [hm]
        ring
      have h4 := mul_left_cancel₀ hπ h3
      push_cast
      linarith

/-- The cores of a family of annuli and Möbius bands move along a diffeotopy through a smooth
family of core systems. -/
theorem IsTwistedBandFamily.isCoreFamily_stage {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandFamily I b)
    (Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)) (h1 : ∀ p, (Φ p).1 = p.1) :
    Fibred.IsCoreFamily I fun u i s => (Φ (u, b i (2 * Real.pi * s, 0))).2 :=
  isCoreFamily_of_isTwistedBandGerm (G := fun u i q => (Φ (u, b i q)).2)
    (fun i => contMDiff_stage_comp (hb.1 i) Φ)
    (fun u _ => (hb.stage Φ h1 u).isTwistedBandGerm)

end Skein
