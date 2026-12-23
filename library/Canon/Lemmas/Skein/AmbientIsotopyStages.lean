/-
The stages of an ambient isotopy with compact support.
-/
import Canon.Skein.AmbientIsotopyB
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The stages of an ambient isotopy with compact support

An ambient isotopy in the sense of `Skein.AmbientIsotopic` is a diffeomorphism of the product of
the line of times with the manifold.  This file unfolds it into the family of its stages.

## Main statements

* `Skein.AmbientIsotopic.exists_diffeomorph_family`: the stages form a family of diffeomorphisms
  of the manifold, smooth in time and point, starting at the identity, equal to the identity
  outside one compact set, whose member at time `1` carries the first subset onto the second.
* `Skein.AmbientIsotopic.exists_isCompact_diff_subset`: outside a compact set, the first of two
  ambient isotopic subsets lies in the second.
* `Skein.not_ambientIsotopic_range_horizontal_lines`: the lines `y = 0` and `y = 1` of the plane
  are not ambient isotopic.
* `Skein.ambientIsotopic_image_of_diffeomorph_family`: conversely, in a finite-dimensional normed
  space such a family of diffeomorphisms is an ambient isotopy.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The stages of an ambient isotopy: a family of diffeomorphisms `ψ t` of the manifold such that
`(t, x) ↦ ψ t x` is smooth, `ψ 0` is the identity, every `ψ t` fixes every point outside one
compact set, and `ψ 1` carries the first subset onto the second. -/
theorem AmbientIsotopic.exists_diffeomorph_family {S T : Set M} (h : AmbientIsotopic I S T) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl I M ∞ ∧ (∃ K : Set M, IsCompact K ∧ ∀ t, ∀ x ∉ K, ψ t x = x) ∧
      ψ 1 '' S = T := by
  obtain ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, rfl⟩ := h
  have key : ∀ t x, Φ (t, x) = (t, (Φ (t, x)).2) := fun t x => Prod.ext (h1 (t, x)) rfl
  have h1' : ∀ p, (Φ.symm p).1 = p.1 := by
    intro p
    have := h1 (Φ.symm p)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  have key' : ∀ t x, Φ.symm (t, x) = (t, (Φ.symm (t, x)).2) := fun t x =>
    Prod.ext (h1' (t, x)) rfl
  have hmk : ∀ t : ℝ, ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun x : M => (t, x) := fun t =>
    contMDiff_const.prodMk contMDiff_id
  refine ⟨fun t =>
    { toFun := fun x => (Φ (t, x)).2
      invFun := fun x => (Φ.symm (t, x)).2
      left_inv := fun x => by
        change (Φ.symm (t, (Φ (t, x)).2)).2 = x
        rw [← key t x, Φ.symm_apply_apply]
      right_inv := fun x => by
        change (Φ (t, (Φ.symm (t, x)).2)).2 = x
        rw [← key' t x, Φ.apply_symm_apply]
      contMDiff_toFun := contMDiff_snd.comp (Φ.contMDiff.comp (hmk t))
      contMDiff_invFun := contMDiff_snd.comp (Φ.symm.contMDiff.comp (hmk t)) },
    contMDiff_snd.comp Φ.contMDiff, ?_, ⟨K, hK, fun t x hx => ?_⟩, rfl⟩
  · ext x
    exact congrArg Prod.snd (h0 x)
  · exact congrArg Prod.snd (hKΦ t x hx)

/-- An ambient isotopy moves only a bounded part of a subset: outside a compact set, the first of
two ambient isotopic subsets lies in the second. -/
theorem AmbientIsotopic.exists_isCompact_diff_subset {S T : Set M} (h : AmbientIsotopic I S T) :
    ∃ K : Set M, IsCompact K ∧ S \ K ⊆ T := by
  obtain ⟨Φ, -, -, ⟨K, hK, hKΦ⟩, rfl⟩ := h
  exact ⟨K, hK, fun x hx => ⟨x, hx.1, congrArg Prod.snd (hKΦ 1 x hx.2)⟩⟩

/-- The lines `y = 0` and `y = 1` of the plane are not ambient isotopic: the points of the first
line far from the origin would have to lie on the second. -/
theorem not_ambientIsotopic_range_horizontal_lines :
    ¬ AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Set.range fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)))
      (Set.range fun x : ℝ => (!₂[x, 1] : EuclideanSpace ℝ (Fin 2))) := by
  intro h
  obtain ⟨K, hK, hsub⟩ := h.exists_isCompact_diff_subset
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  have hp : (!₂[r + 1, 0] : EuclideanSpace ℝ (Fin 2)) ∉ K := by
    intro hmem
    have h1 := hr hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := (PiLp.norm_apply_le (!₂[r + 1, 0] : EuclideanSpace ℝ (Fin 2)) 0).trans h1
    simp only [Real.norm_eq_abs] at h2
    have h3 : |r + 1| ≤ r := by simpa using h2
    linarith [le_abs_self (r + 1)]
  obtain ⟨x, hx⟩ := hsub ⟨⟨r + 1, rfl⟩, hp⟩
  have h4 := congrFun (congrArg WithLp.ofLp hx) 1
  simp at h4

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional normed space, a family of diffeomorphisms `ψ t`, smooth in `(t, x)`,
starting at the identity and with all members equal to the identity outside one compact set, is an
ambient isotopy: every subset is ambient isotopic to its image under `ψ 1`.  The inverses of the
members depend smoothly on the time by the inverse function theorem. -/
theorem ambientIsotopic_image_of_diffeomorph_family (ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × E => ψ p.1 p.2))
    (h0 : ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞) {K : Set E} (hK : IsCompact K)
    (hψK : ∀ t, ∀ x ∉ K, ψ t x = x) (S : Set E) :
    AmbientIsotopic 𝓘(ℝ, E) S (ψ 1 '' S) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hiff : ∀ f : ℝ × E → E,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ f ↔ ContDiff ℝ ∞ f := fun f => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff
  have hF : ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) := (hiff _).mp hψ
  have hFd : Differentiable ℝ (fun p : ℝ × E => ψ p.1 p.2) := hF.differentiable (by simp)
  have hfc : ContDiff ℝ ∞ (fun p : ℝ × E => (p.1, ψ p.1 p.2)) := contDiff_fst.prodMk hF
  have hleft : ∀ p : ℝ × E, (p.1, (ψ p.1).symm (ψ p.1 p.2)) = p := fun p => by
    rw [(ψ p.1).symm_apply_apply]
  have hright : ∀ p : ℝ × E, (p.1, ψ p.1 ((ψ p.1).symm p.2)) = p := fun p => by
    rw [(ψ p.1).apply_symm_apply]
  have hbij : Function.Bijective (fun p : ℝ × E => (p.1, ψ p.1 p.2)) :=
    ⟨fun p q h => by
      have h' : (p.1, ψ p.1 p.2) = (q.1, ψ q.1 q.2) := h
      have h1 : p.1 = q.1 := (Prod.mk.inj h').1
      have h2 : ψ p.1 p.2 = ψ q.1 q.2 := (Prod.mk.inj h').2
      rw [← h1] at h2
      exact Prod.ext h1 ((ψ p.1).injective h2),
     fun q => ⟨(q.1, (ψ q.1).symm q.2), hright q⟩⟩
  -- the differential of a member of the family is injective
  have hinj : ∀ (s : ℝ) (x v : E), fderiv ℝ (ψ s) x v = 0 → v = 0 := by
    intro s x v hv
    have hd1 : DifferentiableAt ℝ (ψ s) x :=
      ((contMDiff_iff_contDiff.mp (ψ s).contMDiff).differentiable (by simp)) x
    have hd2 : DifferentiableAt ℝ (ψ s).symm (ψ s x) :=
      ((contMDiff_iff_contDiff.mp (ψ s).symm.contMDiff).differentiable (by simp)) _
    have hcomp : fderiv ℝ ((ψ s).symm ∘ ψ s) x =
        (fderiv ℝ (ψ s).symm (ψ s x)).comp (fderiv ℝ (ψ s) x) := fderiv_comp x hd2 hd1
    have hid : (ψ s).symm ∘ ψ s = id := funext fun y => (ψ s).symm_apply_apply y
    rw [hid, fderiv_id] at hcomp
    have := congrArg (fun L : E →L[ℝ] E => L v) hcomp
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at this
    rw [this, hv, map_zero]
  -- the derivative in the space variable
  have hpart : ∀ (s : ℝ) (x : E), fderiv ℝ (fun y => ψ s y) x =
      (fderiv ℝ (fun p : ℝ × E => ψ p.1 p.2) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    intro s x
    have h1 : HasFDerivAt (fun y : E => (s, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
      hasFDerivAt_prodMk_right s x
    have h2 : HasFDerivAt (fun p : ℝ × E => ψ p.1 p.2)
        (fderiv ℝ (fun p : ℝ × E => ψ p.1 p.2) (s, x)) (s, x) := (hFd (s, x)).hasFDerivAt
    exact (h2.comp x h1).fderiv
  have hd : ∀ p : ℝ × E,
      Function.Bijective (fderiv ℝ (fun p : ℝ × E => (p.1, ψ p.1 p.2)) p) := by
    intro p
    have hfd : fderiv ℝ (fun p : ℝ × E => (p.1, ψ p.1 p.2)) p =
        (ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ (fun p : ℝ × E => ψ p.1 p.2) p) := by
      rw [DifferentiableAt.fderiv_prodMk differentiableAt_fst (hFd p), fderiv_fst]
    have hi : Function.Injective
        (fderiv ℝ (fun p : ℝ × E => (p.1, ψ p.1 p.2)) p : ℝ × E →ₗ[ℝ] ℝ × E) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨σ, v⟩ hσv
      change fderiv ℝ (fun p : ℝ × E => (p.1, ψ p.1 p.2)) p (σ, v) = 0 at hσv
      rw [hfd] at hσv
      have h1 : σ = 0 := congrArg Prod.fst hσv
      have h2 : fderiv ℝ (fun p : ℝ × E => ψ p.1 p.2) p (σ, v) = 0 := congrArg Prod.snd hσv
      subst h1
      have h4 : fderiv ℝ (ψ p.1) p.2 v = 0 := by
        have : fderiv ℝ (fun y => ψ p.1 y) p.2 v =
            fderiv ℝ (fun p : ℝ × E => ψ p.1 p.2) (p.1, p.2) ((0 : ℝ), v) := by
          rw [hpart]
          rfl
        exact this.trans h2
      rw [hinj p.1 p.2 v h4]
      rfl
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  obtain ⟨φ, hφ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp)
    (contMDiff_iff_contDiff.mpr hfc) hbij (fun p => by rw [mfderiv_eq_fderiv]; exact hd p)
  have hsymm : ContDiff ℝ ∞ (fun p : ℝ × E => (p.1, (ψ p.1).symm p.2)) := by
    have h1 : (fun p : ℝ × E => (p.1, (ψ p.1).symm p.2)) = φ.symm := by
      funext p
      apply φ.injective
      change φ (p.1, (ψ p.1).symm p.2) = φ (φ.symm p)
      rw [φ.apply_symm_apply, hφ]
      exact hright p
    rw [h1]
    exact contMDiff_iff_contDiff.mp φ.symm.contMDiff
  have hG : ContDiff ℝ ∞ (fun p : ℝ × E => (ψ p.1).symm p.2) := contDiff_snd.comp hsymm
  refine ⟨
    { toFun := fun p => (p.1, ψ p.1 p.2)
      invFun := fun p => (p.1, (ψ p.1).symm p.2)
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := contMDiff_fst.prodMk hψ
      contMDiff_invFun := contMDiff_fst.prodMk ((hiff _).mpr hG) },
    fun _ => rfl, fun x => ?_, ⟨K, hK, fun t x hx => ?_⟩, rfl⟩
  · change ((0 : ℝ), ψ 0 x) = (0, x)
    rw [h0]
    rfl
  · change (t, ψ t x) = (t, x)
    rw [hψK t x hx]

end NormedSpace

end Skein
