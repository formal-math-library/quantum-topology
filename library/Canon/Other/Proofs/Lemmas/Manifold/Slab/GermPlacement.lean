import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Manifold.Link.DiscTheorem
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Prescribed germs at finitely many points of the slab

The disc theorem, applied at one point after another, gives a diffeomorphism of space that keeps
the open slab and has prescribed positive germs at finitely many points of it.

## Main results

* `Canon.exists_isPositiveEmbedding_eventuallyEq`: a positive germ is the germ of a positive
  embedding;
* `Canon.exists_diffeomorph_slabGerms`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The open slab between the heights `0` and `1`. -/
private abbrev slab : Set V := {x | x 2 ∈ Ioo (0 : ℝ) 1}

/-- An injective smooth map of space with positive Jacobian determinant is a positive embedding. -/
theorem isPositiveEmbedding_of_det_fderiv_pos {g : V → V} (hg : ContDiff ℝ ∞ g) (hinj : Injective g)
    (hdet : ∀ x, 0 < LinearMap.det (fderiv ℝ g x).toLinearMap) :
    Skein.IsPositiveEmbedding (standardOrientation 3) g := by
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving hg.contMDiff hinj fun x => ?_
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [Skein.Closure.differential_eq_fderiv]
  exact hdet x

/-- A map of space with positive Jacobian determinant at the origin agrees near it with a positive
embedding. -/
theorem exists_isPositiveEmbedding_eventuallyEq {g : V → V} (hg : ContDiff ℝ ∞ g)
    (hdet : 0 < LinearMap.det (fderiv ℝ g 0).toLinearMap) :
    ∃ ψ : V → V, Skein.IsPositiveEmbedding (standardOrientation 3) ψ ∧ ψ =ᶠ[𝓝 0] g := by
  set L : V →L[ℝ] V := fderiv ℝ g 0
  have hbij : Bijective L := (LinearMap.equivOfDetNeZero L.toLinearMap hdet.ne').bijective
  obtain ⟨χ, h0, -, hχg, -, -⟩ := exists_smoothChart isOpen_univ hg.contDiffOn (mem_univ 0) hbij
  have hpos : IsOpen {x : V | 0 < LinearMap.det (fderiv ℝ g x).toLinearMap} :=
    isOpen_lt continuous_const
      (ContinuousLinearMap.continuous_det.comp (hg.continuous_fderiv (by simp)))
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 (χ.open_source.inter hpos) 0 ⟨h0, hdet⟩
  set δ := ρ / 9 with hδdef
  have hδ : 0 < δ := by positivity
  set B : V → V := fun v => Skein.boxMap δ δ (δ⁻¹ • v) with hB
  have hsmul : ContDiff ℝ ∞ fun v : V => δ⁻¹ • v := contDiff_id.const_smul δ⁻¹
  have hBs : ContDiff ℝ ∞ B := (Skein.contDiff_boxMap δ δ).comp hsmul
  have hBi : Injective B := (Skein.injective_boxMap hδ.ne' hδ.ne').comp
    (smul_right_injective V (inv_ne_zero hδ.ne'))
  have hBm : ∀ v, B v ∈ ball (0 : V) ρ := fun v => by
    obtain ⟨h₀, h₁, h₂⟩ := Skein.abs_boxMap_lt hδ.ne' hδ.ne' (δ⁻¹ • v)
    rw [abs_of_pos hδ] at h₀ h₁ h₂
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' hρ, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, B]
    calc _ < (3 * δ) ^ 2 + (3 * δ) ^ 2 + (3 * δ) ^ 2 := by gcongr
      _ ≤ ρ ^ 2 := by simp only [hδdef]; ring_nf; nlinarith [sq_nonneg ρ]
  have hBid : B =ᶠ[𝓝 0] id := by
    filter_upwards [ball_mem_nhds (0 : V) hδ] with v hv
    rw [mem_ball_zero_iff] at hv
    have hm : δ⁻¹ • v ∈ Skein.modelBox := fun i => by
      have := (PiLp.norm_apply_le v i).trans_lt hv
      rw [Real.norm_eq_abs] at this
      simp [abs_mul, abs_of_pos hδ, inv_mul_lt_iff₀ hδ, this]
    show Skein.boxMap δ δ (δ⁻¹ • v) = v
    rw [Skein.boxMap_of_mem hm]
    ext i
    fin_cases i <;> simp [hδ.ne']
  have hdetB : ∀ x, 0 < LinearMap.det (fderiv ℝ (g ∘ B) x).toLinearMap := by
    intro x
    rw [fderiv_comp x (hg.differentiable (by simp) _) (hBs.differentiable (by simp) _),
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_pos (hρsub (hBm x)).2 ?_
    rw [show B = Skein.boxMap δ δ ∘ fun v => δ⁻¹ • v from rfl,
      fderiv_comp x ((Skein.contDiff_boxMap δ δ).differentiable (by simp) _)
        (hsmul.differentiable (by simp) _), ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
    refine mul_pos ?_ ?_
    · have h := PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun y _ => ((Skein.contDiff_boxMap δ δ).contMDiff y).of_le (by simp))
        (fun y _ => by
          rw [Skein.Closure.differential_eq_fderiv]
          exact Skein.bijective_fderiv_boxMap hδ.ne' hδ.ne' y)
        (mem_univ 0) (Skein.preservesOrientationAt_boxMap hδ.ne' hδ) (mem_univ (δ⁻¹ • x))
      rw [← Skein.Closure.differential_eq_fderiv]
      exact (preservesOrientation_self_iff_det_pos _ _).1 h
    · rw [show (fun v : V => δ⁻¹ • v) = ⇑(δ⁻¹ • ContinuousLinearMap.id ℝ V) from rfl,
        ContinuousLinearMap.fderiv]
      simpa [LinearMap.det_smul] using pow_pos hδ 3
  refine ⟨g ∘ B, isPositiveEmbedding_of_det_fderiv_pos (hg.comp hBs) (fun v w h => hBi ?_) hdetB,
    ?_⟩
  · refine χ.injOn (hρsub (hBm v)).1 (hρsub (hBm w)).1 ?_
    rw [hχg (hρsub (hBm v)).1, hχg (hρsub (hBm w)).1]
    exact h
  · exact hBid.fun_comp g

/-- The open slab less finitely many of its points is connected. -/
private lemma isPreconnected_slab_diff {S : Set V} (hS : S.Finite) :
    IsPreconnected (slab \ S) := by
  set f : V → V := fun x => !₂[x 0, x 1, Real.sigmoid (x 2)] with hf
  have hfc : Continuous f := by fun_prop
  have hfi : Injective f := fun x y h => by
    ext i
    fin_cases i
    · simpa [hf] using congrArg (fun z : V => z 0) h
    · simpa [hf] using congrArg (fun z : V => z 1) h
    · exact Real.sigmoid_injective (by simpa [hf] using congrArg (fun z : V => z 2) h)
  have e : slab \ S = f '' (f ⁻¹' S)ᶜ := by
    ext y
    constructor
    · rintro ⟨hy, hyS⟩
      obtain ⟨z, hz⟩ : y 2 ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact hy
      have hfy : f !₂[y 0, y 1, z] = y := by ext i; fin_cases i <;> simp [hf, hz]
      exact ⟨_, fun h => hyS (hfy ▸ h), hfy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨by simpa [hf] using Real.sigmoid_pos (x 2),
        by simpa [hf] using Real.sigmoid_lt_one (x 2)⟩, hx⟩
  rw [e]
  exact ((hS.preimage hfi.injOn).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank]; simp)).isConnected.isPreconnected.image f hfc.continuousOn

/-- In the open slab positive germs at finitely many points are those of one diffeomorphism of
space that keeps the slab. -/
theorem exists_diffeomorph_slabGerms {ι : Type*} [Finite ι] {P : ι → V} {g : ι → V → V}
    (hP : ∀ i, P i 2 ∈ Ioo (0 : ℝ) 1) (hPi : Injective P)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hg0 : ∀ i, g i 0 2 ∈ Ioo (0 : ℝ) 1)
    (hgi : Injective fun i => g i 0)
    (hdet : ∀ i, 0 < LinearMap.det (fderiv ℝ (g i) 0).toLinearMap) :
    ∃ T : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, Skein.IsPositiveEmbedding (standardOrientation 3) T ∧
      (∀ x : V, x 2 ∈ Ioo (0 : ℝ) 1 → T x 2 ∈ Ioo (0 : ℝ) 1) ∧
      ∀ i, ∀ᶠ v in 𝓝 (0 : V), T (P i + v) = g i v := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ T : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V,
      Skein.IsPositiveEmbedding (standardOrientation 3) T ∧
      (∀ x ∈ slab, T x ∈ slab) ∧ ∀ i ∈ s, ∀ᶠ v in 𝓝 (0 : V), T (P i + v) = g i v by
    obtain ⟨T, h1, h2, h3⟩ := this Finset.univ
    exact ⟨T, h1, h2, fun i => h3 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨Diffeomorph.refl _ _ _,
      isPositiveEmbedding_of_det_fderiv_pos contDiff_id injective_id fun x => by simp,
      fun x hx => hx, by simp⟩
  | @insert j s hjs ih =>
    obtain ⟨T, hT, hTs, hTg⟩ := ih
    obtain ⟨ψ, hψ, hψg⟩ := exists_isPositiveEmbedding_eventuallyEq (hg j) (hdet j)
    have hadd : ContDiff ℝ ∞ fun v => P j + v := contDiff_const.add contDiff_id
    have hφ : Skein.IsPositiveEmbedding (standardOrientation 3) fun v => T (P j + v) :=
      Skein.isPositiveEmbedding_of_isOrientationPreserving (hT.2.1.comp hadd.contMDiff)
        (hT.1.injective.comp (add_right_injective (P j)))
        (hT.isOrientationPreserving.comp (g := T) (f := fun v => P j + v)
          (isPositiveEmbedding_of_det_fderiv_pos hadd (add_right_injective (P j)) fun x => by
            rw [fderiv_const_add, fderiv_fun_id]; simp).isOrientationPreserving
          (hT.2.1.mdifferentiable (by simp)) (hadd.contMDiff.mdifferentiable (by simp)))
    have hroot : ∀ i ∈ s, T (P i) = g i 0 := fun i hi => by
      simpa using (hTg i hi).self_of_nhds
    set S : Set V := (fun i => g i 0) '' ↑s
    have hSf : S.Finite := s.finite_toSet.image _
    obtain ⟨M, r, hr, ⟨K, hKs, hKc, hK⟩, hM⟩ := exists_motion_germ hφ hψ
      (Ω := slab \ S) ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2)).sdiff hSf.isClosed)
      (isPreconnected_slab_diff hSf) (fun x _ => BoundarylessManifold.isInteriorPoint)
      ⟨by simpa using hTs _ (hP j), by
        rintro ⟨i, hi, hh⟩
        simp only [add_zero] at hh
        rw [← hroot i hi] at hh
        exact hjs (hPi (T.injective hh) ▸ hi)⟩
      ⟨by rw [hψg.self_of_nhds]; exact hg0 j, by
        rintro ⟨i, hi, hh⟩
        rw [hψg.self_of_nhds] at hh
        exact hjs (hgi hh ▸ hi)⟩
    let D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V :=
      { toFun := M.toFun 1
        invFun := M.invFun 1
        left_inv := M.left_inv 1
        right_inv := M.right_inv 1
        contMDiff_toFun := M.contMDiff_toFun_apply 1
        contMDiff_invFun := M.contMDiff_invFun_apply 1 }
    refine ⟨T.trans D, hT.comp_motion M 1, fun x hx => ?_, fun i hi => ?_⟩
    · show M.toFun 1 (T x) ∈ slab
      by_contra hn
      have hfix := hK 1 (M.toFun 1 (T x)) fun h => hn (hKs h).1
      exact hn ((LeftInverse.injective (M.left_inv 1) hfix).symm ▸ hTs x hx)
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · filter_upwards [ball_mem_nhds (0 : V) hr, hψg] with v hv hgv
        exact (hM v hv).trans hgv
      · have hout : ∀ᶠ v in 𝓝 (0 : V), g i v ∉ K := by
          refine (hg i).continuous.continuousAt.eventually
            (hKc.isClosed.isOpen_compl.mem_nhds ?_)
          exact fun h => (hKs h).2 ⟨i, hi, rfl⟩
        filter_upwards [hTg i hi, hout] with v hv hvK
        show M.toFun 1 (T (P i + v)) = g i v
        rw [hv]
        exact hK 1 _ hvK

end Canon
