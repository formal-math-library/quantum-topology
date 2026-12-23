/-
Skeins of the shell about the core of a tube.
-/
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Bridge.Proofs.Skein.LinkClassMap
import Canon.Lemmas.Links3.Proofs.Skein.TorusThreaded
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Skein.CollarAction
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.CoreExterior
import Canon.Published3.Skein.PeripheralMap

/-!
# Skeins of the shell about the core of a tube

Let `τ` be a positively oriented tube in a 3-manifold. The map `Canon.KnotPolynomial.coreSkein` puts
a skein of the thickened torus into the complement of the core of `τ`, in the shell about the core.
The shell is a collar of the end at the core, and along it the map is the official map of skein
modules from the boundary torus.

## Main results

* `Published3.Links.CoreSkein.isCollarOfEnd_shell`: the shell is a collar.
* `Published3.Links.CoreSkein.exists_equiv_coreSkein`: the two maps agree.
-/

open Set Function Skein Metric
open Skein.OtherBridge (toThickening fromThickening thickeningClass linkClass)
open Canon.SolidTorus (coreComplement coreShift isRadialProfile_id)
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.CoreSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {τ : Circle × ℂ → M}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : Canon.IsOrientationPreserving Canon.SolidTorus.orientation o.toOther τ)

omit [I.Boundaryless] [T2Space M] in
/-- The orientation of an open part is the same in both parts of the library. -/
theorem toOther_restrictOpens (o : Manifold.Orientation I M) (U : TopologicalSpace.Opens M) :
    (o.restrictOpens U).toOther = o.toOther.restrict U := by
  have h := ((Manifold.Orientation.ofOther (o.toOther.restrict U)).preserves_toOther_iff o _).1
    (o.toOther.isOrientationPreserving_restrict U)
  suffices h' : o.restrictOpens U = Manifold.Orientation.ofOther (o.toOther.restrict U) by
    rw [h', Manifold.Orientation.toOther_ofOther]
  refine Manifold.Orientation.ext fun x => ?_
  obtain ⟨A, hA, hAo⟩ := o.restrictOpens_preserves U x
  obtain ⟨A', hA', hAo'⟩ := h x
  obtain rfl : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
  exact (_root_.Orientation.congr A).injective (hAo.trans hAo'.symm)

/-- The shell about the core, with heights on the line that increase towards the core. -/
def shell (p : (Circle × Circle) × ℝ) : coreComplement τ :=
  coreShift hτ hi isRadialProfile_id (toThickening p)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The shell in the coordinates of the tube. -/
theorem coe_shell (p : (Circle × Circle) × ℝ) :
    (shell hτ hi p : M) = τ (Canon.SolidTorus.shell (toThickening p)) :=
  congrArg τ (Canon.SolidTorus.radialShift_eq_self rfl)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The shell is smooth. -/
theorem contMDiff_shell :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ (shell hτ hi) :=
  (Canon.SolidTorus.contMDiff_coreShift hτ hi isRadialProfile_id).comp
    OtherBridge.contMDiff_toThickening

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The shell is injective. -/
theorem shell_injective : Injective (shell hτ hi) :=
  (Canon.SolidTorus.coreShift_injective hτ hi isRadialProfile_id).comp
    OtherBridge.toThickening_injective

omit [I.Boundaryless] in
include ho in
/-- The shell preserves orientation. -/
theorem preserves_shell : (thickenedOrientation Surface.torusOrientation).Preserves
    (o.restrictOpens (coreComplement τ)) (shell hτ hi) := by
  have hs := Canon.SolidTorus.isOrientationPreserving_coreShift hτ hi ho isRadialProfile_id
  have e := toOther_restrictOpens o (coreComplement τ)
  rw [← TorusThreaded.toOther_torusOrientation] at hs
  refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
  rw [e]
  exact fun p => Canon.PreservesOrientationAt.comp (hs _)
    (OtherBridge.isOrientationPreserving_toThickening _ p)
    ((Canon.SolidTorus.contMDiff_coreShift hτ hi isRadialProfile_id).mdifferentiableAt (by simp))
    (OtherBridge.contMDiff_toThickening.mdifferentiableAt (by simp))

omit [I.Boundaryless] in
include ho in
/-- The shell is a collar of the end at the core. -/
theorem isCollarOfEnd_shell : IsCollarOfEnd Surface.torusOrientation
    (o.restrictOpens (coreComplement τ)) (shell hτ hi) := by
  refine ⟨(preserves_shell hτ hi ho).isLocalDiffeomorph (contMDiff_shell hτ hi),
    shell_injective hτ hi, preserves_shell hτ hi ho, ?_⟩
  have hr : ∀ p : (Circle × Circle) × ℝ,
      ‖(Canon.SolidTorus.shell (toThickening p)).2‖ ≤ 1 ↔ 0 ≤ p.2 := fun p => by
    have e : (1 - Real.sigmoid p.2) / Real.sigmoid p.2 = Real.exp (-p.2) := by
      rw [Real.sigmoid_def]
      field_simp
      ring
    rw [Canon.SolidTorus.norm_shell_snd]
    show √((1 - Real.sigmoid p.2) / Real.sigmoid p.2) ≤ 1 ↔ _
    rw [e, Real.sqrt_le_iff, one_pow, and_iff_right zero_le_one, Real.exp_le_one_iff, neg_nonpos]
  have hK : IsCompact (τ '' (univ ×ˢ closedBall (0 : ℂ) 1)) :=
    (isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.continuous
  convert hK.isClosed.preimage (continuous_subtype_val (p := (· ∈ coreComplement τ)))
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 ((hr p).2 hp)⟩, (coe_shell hτ hi p).symm⟩
  · rintro ⟨q, ⟨-, hq⟩, hqx⟩
    have hq0 : q.2 ≠ 0 := fun h => (Canon.SolidTorus.mem_coreComplement hτ.continuous).1 x.2
      ⟨q.1, by rw [← hqx, ← h]⟩
    obtain ⟨p, rfl⟩ : q ∈ range Canon.SolidTorus.shell := by
      rw [Canon.SolidTorus.range_shell]
      exact hq0
    rw [← OtherBridge.toThickening_fromThickening p] at hq hqx
    exact ⟨fromThickening p, (hr _).1 (mem_closedBall_zero_iff.1 hq),
      Subtype.ext ((coe_shell hτ hi _).trans hqx)⟩

/-- **Skeins of the shell**: thickening links is an isomorphism of the skein algebras of the torus
and of the skein modules of the complement of the core, and these isomorphisms carry `coreSkein` to
the official map of skein modules from the boundary torus, along the shell. -/
theorem exists_equiv_coreSkein [SecondCountableTopology M] (hE : Module.finrank ℝ E = 3)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ (Φ : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A ≃ₐ[R]
          SkeinAlgebra Surface.torusOrientation R A)
      (Ψ : Canon.SkeinModule (o.toOther.restrict (coreComplement τ)) R A ≃ₗ[R]
          SkeinModule (o.restrictOpens (coreComplement τ)) R A),
      (∀ K U, thickeningClass K = Quotient.mk _ U →
        Φ (Canon.SkeinAlgebra.mk _ R A K) = SkeinModule.mk _ R A U) ∧
      (∀ K U, linkClass K = Quotient.mk _ U →
        Ψ (Canon.SkeinModule.mk _ R A K) = SkeinModule.mk _ R A U) ∧
      ∀ y, Ψ (Canon.KnotPolynomial.coreSkein hτ hi ho y) =
        peripheralMap (isCollarOfEnd_shell hτ hi ho) R A (Φ y) := by
  obtain ⟨Φ, hΦ, -⟩ := TorusThreaded.exists_algEquiv_threaded R A
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Canon.SkeinModule (o.toOther.restrict (coreComplement τ)) R A ≃ₗ[R]
      SkeinModule (o.restrictOpens (coreComplement τ)) R A, ∀ K U, linkClass K = Quotient.mk _ U →
        Ψ (Canon.SkeinModule.mk _ R A K) = SkeinModule.mk _ R A U := by
    rw [← toOther_restrictOpens]
    exact ⟨OtherBridge.skeinModuleEquiv _ hE R A, OtherBridge.skeinModuleEquiv_mk _ hE R A⟩
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_⟩
  induction y using Canon.SkeinAlgebra.induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r K =>
    obtain ⟨U, hU⟩ := Quotient.mk_surjective (thickeningClass K)
    simp only [map_smul]
    congr 1
    have hs := isCollarOfEnd_shell hτ hi ho
    rw [hΦ K U hU.symm]
    refine Eq.trans ?_ ((hs.collarAction_mk_empty R A _).trans
      (SkeinModule.map_mk hs.1.contMDiff hs.2.1 hs.2.2.1 U)).symm
    show Ψ (Canon.SkeinModule.map R A _ _ _ (Canon.SkeinModule.mk _ R A K)) = _
    rw [Canon.SkeinModule.map_mk]
    have himm : ∀ p, Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I (shell hτ hi) p) :=
      fun p v w h => by
        obtain ⟨B, hB, -⟩ := preserves_shell hτ hi ho p
        exact B.injective ((hB v).trans (h.trans (hB w).symm))
    refine hΨ _ _ (Eq.trans ?_ (OtherBridge.linkClass_map (contMDiff_shell hτ hi)
      (shell_injective hτ hi) (preserves_shell hτ hi ho) himm
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hU.symm))
    refine OtherBridge.linkClass_eq_of_isIsotopic (Canon.FramedLink.isIsotopic_of_support_eq ?_)
    simp only [Canon.FramedLink.support_map, image_image]
    refine image_congr fun v _ => ?_
    have hcomp : coreShift hτ hi isRadialProfile_id = shell hτ hi ∘ fromThickening :=
      funext fun q => congrArg (coreShift hτ hi isRadialProfile_id)
        (OtherBridge.toThickening_fromThickening q).symm
    rw [hcomp]
    exact tangentMap_comp_at v ((contMDiff_shell hτ hi).mdifferentiableAt (by simp))
      (OtherBridge.contMDiff_fromThickening.mdifferentiableAt (by simp))

end Published3.Links.CoreSkein
