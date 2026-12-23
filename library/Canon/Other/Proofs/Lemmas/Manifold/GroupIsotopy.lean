import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse
import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Isotopies of compact Lie groups and a point

A smooth isotopy of a compact Lie group which returns a point to its place can be composed with
translations so that it fixes the point at all times.
-/

noncomputable section

open Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The inverses of a smooth family of diffeomorphisms of a compact manifold form a smooth
family. -/
theorem contMDiff_symm_family [CompactSpace M] [T2Space M] (Φ : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => (Φ p.1).symm p.2 := by
  have hc : Continuous fun p : ℝ × M => (Φ p.1).symm p.2 := by
    refine continuous_iff_isClosed.2 fun s hs => ?_
    have hS : IsClosed ((fun q : (ℝ × M) × M => q.1) ''
        {q | q.2 ∈ s ∧ Φ q.1.1 q.2 = q.1.2}) :=
      isClosedMap_fst_of_compactSpace _ <| (hs.preimage continuous_snd).inter <|
        isClosed_eq (hΦ.continuous.comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
          (continuous_snd.comp continuous_fst)
    convert hS using 1
    ext p
    constructor
    · exact fun h => ⟨(p, (Φ p.1).symm p.2), ⟨h, (Φ p.1).apply_symm_apply p.2⟩, rfl⟩
    · rintro ⟨⟨p', x⟩, ⟨hx, he⟩, rfl⟩
      show (Φ p'.1).symm p'.2 ∈ s
      rw [← he, (Φ p'.1).symm_apply_apply]
      exact hx
  let e : ℝ × M ≃ₜ ℝ × M :=
    { toFun := fun p => (p.1, Φ p.1 p.2)
      invFun := fun p => (p.1, (Φ p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := continuous_fst.prodMk hΦ.continuous
      continuous_invFun := continuous_fst.prodMk hc }
  refine contMDiff_snd.comp (contMDiff_symm_of_bijective_mfderiv
    (I := 𝓘(ℝ).prod I) (J := 𝓘(ℝ).prod I) e (contMDiff_fst.prodMk hΦ) fun p => ?_)
  have hd : MDifferentiableAt (𝓘(ℝ).prod I) I (fun q : ℝ × M => Φ q.1 q.2) p :=
    hΦ.mdifferentiableAt (by simp)
  obtain ⟨L, hL⟩ : ∃ L : ℝ × E →L[ℝ] ℝ × E,
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) e p = L := ⟨_, rfl⟩
  rw [hL]
  suffices hi : Injective L from
    ⟨hi, LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩
  refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
  have hprod : mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) e p =
      (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) Prod.fst p).prod
        (mfderiv (𝓘(ℝ).prod I) I (fun q : ℝ × M => Φ q.1 q.2) p) :=
    mfderiv_prodMk mdifferentiableAt_fst hd
  have hA : mfderiv (𝓘(ℝ).prod I) I (fun z : ℝ × M => Φ z.1 p.2) p =
      (mfderiv 𝓘(ℝ) I (fun t : ℝ => Φ t p.2) p.1).comp
        (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) Prod.fst p) :=
    mfderiv_comp (g := fun t : ℝ => Φ t p.2) p
      ((hΦ.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp))
      mdifferentiableAt_fst
  have hB : mfderiv (𝓘(ℝ).prod I) I (fun z : ℝ × M => Φ p.1 z.2) p =
      (mfderiv I I (Φ p.1) p.2).comp (mfderiv (𝓘(ℝ).prod I) I Prod.snd p) :=
    mfderiv_comp (g := Φ p.1) p ((Φ p.1).contMDiff.mdifferentiableAt (by simp))
      mdifferentiableAt_snd
  rw [mfderiv_prod_eq_add hd, hA, hB, mfderiv_fst, mfderiv_snd] at hprod
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1
    ((DFunLike.congr_fun (hL.symm.trans hprod) v).symm.trans hv)
  have h1' : v.1 = 0 := h1
  have h2' : mfderiv 𝓘(ℝ) I (fun t : ℝ => Φ t p.2) p.1 v.1 +
      mfderiv I I (Φ p.1) p.2 v.2 = 0 := h2
  rw [h1'] at h2'
  refine Prod.ext h1' (((Φ p.1).mfderivToContinuousLinearEquiv (by simp) p.2).injective ?_)
  refine Eq.trans ?_ (map_zero ((Φ p.1).mfderivToContinuousLinearEquiv (by simp) p.2)).symm
  exact (zero_add _).symm.trans ((congrArg (· + mfderiv I I (Φ p.1) p.2 v.2)
    (ContinuousLinearMap.map_zero _).symm).trans h2')

/-- In a compact Lie group a diffeomorphism isotopic to the identity which fixes a point is
isotopic to the identity relative to the point. -/
theorem isSmoothlyIsotopicToId_singleton {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [Group M] [LieGroup I ∞ M] [CompactSpace M] [T2Space M]
    (x₀ : M) (Φ : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hx : Φ 1 x₀ = x₀) : IsSmoothlyIsotopicToId I {x₀} (Φ 1) := by
  have hc : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 x₀ :=
    hΦ.comp (contMDiff_fst.prodMk contMDiff_const)
  refine ⟨fun p => x₀ * (Φ p.1 x₀)⁻¹ * Φ p.1 p.2,
    fun p => (Φ p.1).symm (Φ p.1 x₀ * x₀⁻¹ * p.2),
    (contMDiff_const.mul hc.inv).mul hΦ,
    (contMDiff_symm_family Φ hΦ).comp
      (contMDiff_fst.prodMk ((hc.mul contMDiff_const).mul contMDiff_snd)),
    fun t x => ?_, fun t x => ?_, fun t p hp => ?_, fun x => ?_, fun x => ?_⟩
  · simp [mul_assoc]
  · simp [mul_assoc]
  · rw [Set.mem_singleton_iff.1 hp]
    simp [mul_assoc]
  · simp [h0]
  · simp [hx]

end Canon

end
