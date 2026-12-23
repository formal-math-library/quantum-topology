/-
A compact space that is embedded with the image of an embedded manifold is homeomorphic to it.
-/
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Compact manifolds with one image

Two compact manifolds, possibly with boundary and corners, that are embedded in a vector space with
the same image are homeomorphic.  Where both embeddings are immersions, the homeomorphism and its
inverse are smooth.

## Main results

* `Manifold.contMDiffAt_of_comp_eq_on`: an immersion of an open set detects smoothness.
* `Manifold.exists_homeomorph_of_range_eq`: the homeomorphism.
-/

open Set Function
open scoped ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A continuous map `Φ` into a manifold is smooth where its composite with an immersion `j'` of an
open set is. -/
theorem contMDiffAt_of_comp_eq_on {j' : M' → V} {g : M → V} {Φ : M → M'} {U : Set M} {U' : Set M'}
    (hU : IsOpen U) (hU' : IsOpen U') (hj' : ContMDiffOn I' 𝓘(ℝ, V) ∞ j' U')
    (hg : ContMDiffOn I 𝓘(ℝ, V) ∞ g U) (hΦc : Continuous Φ) (hΦU : MapsTo Φ U U')
    (hΦ : ∀ m ∈ U, j' (Φ m) = g m) {m : M} (hm : m ∈ U)
    (hd : Injective (mfderiv I' 𝓘(ℝ, V) j' (Φ m))) : ContMDiffAt I I' ∞ Φ m := by
  let O : TopologicalSpace.Opens M := ⟨U, hU⟩
  let O' : TopologicalSpace.Opens M' := ⟨U', hU'⟩
  let Ψ : O → O' := fun x => ⟨Φ x, hΦU x.2⟩
  have hj : ContMDiff I' 𝓘(ℝ, V) ∞ fun x : O' => j' x := fun x =>
    ((hj' x x.2).contMDiffAt (hU'.mem_nhds x.2)).comp x contMDiff_subtype_val.contMDiffAt
  have hg' : ContMDiff I 𝓘(ℝ, V) ∞ fun x : O => g x := fun x =>
    ((hg x x.2).contMDiffAt (hU.mem_nhds x.2)).comp x contMDiff_subtype_val.contMDiffAt
  have h : ContMDiffAt I I' ∞ Ψ ⟨m, hm⟩ := by
    refine contMDiffAt_of_comp_eq_of_injective_mfderiv hj hg'
      ((hΦc.comp continuous_subtype_val).subtype_mk _) (fun x => hΦ x x.2) ?_
    have h1 := mfderiv_comp (I := I') (I' := I') (I'' := 𝓘(ℝ, V)) (Ψ ⟨m, hm⟩) (g := j')
      (f := (Subtype.val : O' → M'))
      (((hj' _ (hΦU hm)).contMDiffAt (hU'.mem_nhds (hΦU hm))).mdifferentiableAt (by simp))
      (contMDiff_subtype_val (n := 1) |>.mdifferentiableAt one_ne_zero)
    rw [mfderiv_opens_subtype_val] at h1
    exact (congrArg (fun A : E' →L[ℝ] V => Injective A) h1).mpr hd
  have h2 : ContMDiffAt I I' ∞ (fun x : O => Φ x) ⟨m, hm⟩ :=
    contMDiff_subtype_val.contMDiffAt.comp _ h
  exact contMDiffAt_subtype_iff.1 h2

/-- **Two compact manifolds that are embedded with the same image are homeomorphic**, and
diffeomorphic where both are immersed. -/
theorem exists_homeomorph_of_range_eq [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M']
    {j' : M' → V} (hj' : ContMDiff I' 𝓘(ℝ, V) ∞ j') (hinj' : Injective j')
    (hd' : ∀ x, Injective (mfderiv I' 𝓘(ℝ, V) j' x)) [CompactSpace M'] {g : M → V}
    (hg : Continuous g) (hinj : Injective g) (hr : range g = range j') {U : Set M} (hU : IsOpen U)
    (hgU : ContMDiffOn I 𝓘(ℝ, V) ∞ g U) (hd : ∀ x ∈ U, Injective (mfderiv I 𝓘(ℝ, V) g x)) :
    ∃ e : M ≃ₜ M', (∀ x, j' (e x) = g x) ∧
      ∀ x ∈ U, ContMDiffAt I I' ∞ e x ∧ ContMDiffAt I' I ∞ e.symm (e x) := by
  choose Φ hΦ using fun x => hr.subset (mem_range_self x)
  have hΦc : Continuous Φ := (hj'.continuous.isClosedEmbedding hinj').isEmbedding.continuous_iff.2
    ((funext hΦ : j' ∘ Φ = g) ▸ hg)
  have hb : Bijective Φ := by
    refine ⟨fun x y h => hinj ((hΦ x).symm.trans ((congrArg j' h).trans (hΦ y))), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hr.ge (mem_range_self y)
    exact ⟨x, hinj' ((hΦ x).trans hx)⟩
  let e : M ≃ₜ M' := hΦc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hb)
  have he : ∀ x, j' (e x) = g x := hΦ
  refine ⟨e, he, fun x hx => ⟨?_, ?_⟩⟩
  · exact contMDiffAt_of_comp_eq_on hU isOpen_univ hj'.contMDiffOn hgU e.continuous
      (mapsTo_univ _ _) (fun m _ => he m) hx (hd' _)
  · refine contMDiffAt_of_comp_eq_on (e.isOpenMap U hU) hU hgU hj'.contMDiffOn e.symm.continuous
      ?_ ?_ ⟨x, hx, rfl⟩ ?_
    · rintro _ ⟨y, hy, rfl⟩
      rwa [e.symm_apply_apply]
    · rintro _ ⟨y, hy, rfl⟩
      rw [e.symm_apply_apply, he]
    · rw [e.symm_apply_apply]
      exact hd x hx

end Manifold
