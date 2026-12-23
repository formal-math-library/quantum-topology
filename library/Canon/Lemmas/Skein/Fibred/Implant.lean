/-
Implanting compactly supported isotopies of `ℝ³` into a manifold; injective coordinate balls.
-/
import Canon.Lemmas.Skein.Fibred.CompactIsotopy
import Canon.Lemmas.Manifold.ChartImplant
import Canon.Lemmas.Skein.WideStrip
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.PreservesLocalDiffeo

/-!
# Implanting isotopies of `ℝ³`

* `Skein.Fibred.exists_diffeomorph_family_of_isCompactIsotopy`: a compactly supported isotopy of
  `ℝ³` is carried by an injective local diffeomorphism `χ : ℝ³ → M` to a smooth family of
  diffeomorphisms of the Hausdorff manifold `M`, which starts at the identity and is the identity
  outside the image of the support.
* `Skein.IsOrientedBall.exists_injective`: an oriented coordinate ball agrees on the standard
  ball with an oriented coordinate ball which is injective on the whole of `ℝ³`.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- A map which is injective on an open set `V` and a local diffeomorphism at a point `x` of `V`
has a smooth inverse near `f x`: the inverse `Function.invFunOn f V` of `f` on `V` is smooth at
`f x`. -/
private theorem contMDiffAt_invFunOn {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [Nonempty N] {n : WithTop ℕ∞} {f : N → M} {V : Set N}
    (hV : IsOpen V) (hinj : InjOn f V) {x : N} (hx : x ∈ V)
    (hf : IsLocalDiffeomorphAt J I n f x) : ContMDiffAt I J n (Function.invFunOn f V) (f x) := by
  have hc : ContinuousAt hf.localInverse (f x) := hf.localInverse_contMDiffAt.continuousAt
  have hx' : hf.localInverse (f x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
  refine hf.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source,
    hc.preimage_mem_nhds (by rw [hx']; exact hV.mem_nhds hx)] with y hy1 hy2
  have h2 : f (hf.localInverse y) = y := hf.localInverse_right_inv hy1
  calc Function.invFunOn f V y = Function.invFunOn f V (f (hf.localInverse y)) := by rw [h2]
    _ = hf.localInverse y := hinj.leftInvOn_invFunOn hy2

omit [IsManifold I ∞ M] in
/-- (T1) **Implanting an isotopy.**  Let `χ` be an injective local diffeomorphism of `ℝ³` into
`M`.  A compactly supported isotopy of `ℝ³` is carried by `χ` to a smooth family of
diffeomorphisms of `M` starting at the identity, which are the identity outside the image of the
support. -/
theorem exists_diffeomorph_family_of_isCompactIsotopy [T2Space M] {χ : E3 → M}
    (hinj : Function.Injective χ) (hloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ)
    {D : ℝ → E3 → E3} {K : Set E3} (hD : IsCompactIsotopy D K) :
    ∃ Ξ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => Ξ z.1 z.2) ∧
      (∀ x, Ξ 0 x = x) ∧ (∀ s x, Ξ s (χ x) = χ (D s x)) ∧
      ∀ s x, x ∉ χ '' K → Ξ s x = x := by
  obtain ⟨hsm, h0, hbij, hder, hK, hsupp⟩ := hD
  have hg : ∀ q, Function.invFunOn χ univ (χ q) = q := fun q =>
    hinj.injOn.leftInvOn_invFunOn (mem_univ q)
  have hgs : ∀ x ∈ range χ, ContMDiffAt I 𝓘(ℝ, E3) ∞ (Function.invFunOn χ univ) x := by
    rintro _ ⟨q, rfl⟩
    exact contMDiffAt_invFunOn isOpen_univ hinj.injOn (mem_univ q) (hloc q)
  have hDs : ∀ s, ContDiff ℝ ∞ (D s) := contDiff_of_contDiff_uncurry hsm
  obtain ⟨Ξ, hΞ, hΞi⟩ := Manifold.exists_diffeomorph_implant (I := I) hloc.contMDiff
    hloc.isOpenMap.isOpen_range hg hgs hK (h := fun z : ℝ × E3 => D z.1 z.2) hsm
    (fun s q hq => hsupp s q hq)
    (fun s => ⟨(Equiv.ofBijective (D s) (hbij s)).symm,
      PlaneIsotopy.contDiff_symm_of_bijective (hDs s) (hbij s) (hder s),
      (Equiv.ofBijective (D s) (hbij s)).symm_apply_apply,
      (Equiv.ofBijective (D s) (hbij s)).apply_symm_apply⟩)
  refine ⟨Ξ, hΞ, fun x => ?_, fun s x => ?_, fun s x hx => ?_⟩
  · rw [hΞi]
    by_cases hx : x ∈ range χ
    · obtain ⟨q, rfl⟩ := hx
      rw [Manifold.implant_apply hg, h0]
    · exact Manifold.implant_of_notMem _ hx
  · rw [hΞi, Manifold.implant_apply hg]
  · rw [hΞi]
    exact Manifold.implant_of_notMem_image hg (fun q hq => hsupp s q hq) hx

end Skein.Fibred

namespace Skein

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The compression of `ℝ³` which squeezes each coordinate into a neighbourhood of `[-3, 3]` is
injective. -/
theorem injective_ballCompress {ε : ℝ} (hε : 0 < ε) : Function.Injective (ballCompress ε) := by
  have hmono : StrictMono (compressLine ε) :=
    strictMono_of_deriv_pos fun t => deriv_compressLine_pos hε t
  intro x y hxy
  ext k
  have hk : ballCompress ε x k = ballCompress ε y k := by rw [hxy]
  rw [ballCompress_apply, ballCompress_apply] at hk
  exact hmono.injective hk

/-- An oriented coordinate ball of a Hausdorff manifold agrees on the standard
ball with an oriented coordinate ball which is injective on the whole of `ℝ³`. -/
theorem IsOrientedBall.exists_injective [T2Space M] {o : Manifold.Orientation I M}
    {φ : E3 → M} (hφ : IsOrientedBall o φ) :
    ∃ φ' : E3 → M, IsOrientedBall o φ' ∧ Function.Injective φ' ∧
      ∀ x ∈ standardBall, φ' x = φ x := by
  obtain ⟨hφs, hφo, hφi⟩ := hφ
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ φ := isLocalDiffeomorph_of_preserves hφs hφo
  have hinjloc : ∀ x, ∃ u ∈ 𝓝 x, InjOn φ u := by
    intro x
    obtain ⟨Φ, hx, hΦ⟩ := hloc x
    exact ⟨Φ.source, Φ.open_source.mem_nhds hx, fun a ha b hb hab =>
      Φ.injOn ha hb (by rw [← hΦ ha, ← hΦ hb, hab])⟩
  have hcomp : IsCompact standardBall := isCompact_centredCube (r := 3) (by norm_num)
  obtain ⟨T, hT, hBT, hTinj⟩ := hφi.exists_isOpen_superset hcomp
    (fun x _ => hφs.continuous.continuousAt) (fun x _ => hinjloc x)
  obtain ⟨δ, hδ, hδT⟩ := exists_centredCube_subset hT hBT
  have hmem : ∀ x, ballCompress (δ / 2) x ∈ T := fun x =>
    hδT fun k => ((abs_ballCompress_lt (half_pos hδ) x k).trans (by linarith)).le
  have hcs : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (ballCompress (δ / 2)) :=
    (contDiff_ballCompress _).contMDiff
  refine ⟨fun x => φ (ballCompress (δ / 2) x), ⟨hφs.comp hcs, fun x => ?_, fun x hx y hy hxy => ?_⟩,
    fun x y hxy => injective_ballCompress (half_pos hδ) (hTinj (hmem x) (hmem y) hxy),
    fun x hx => congrArg φ (ballCompress_of_mem_standardBall (half_pos hδ) hx)⟩
  · exact Manifold.Orientation.PreservesAt.comp (f := ballCompress (δ / 2)) (g := φ)
      (hφo _) (preserves_ballCompress (half_pos hδ) x) (hφs.mdifferentiableAt (by simp))
      (hcs.mdifferentiableAt (by simp))
  · have hxy' : φ (ballCompress (δ / 2) x) = φ (ballCompress (δ / 2) y) := hxy
    rw [ballCompress_of_mem_standardBall (half_pos hδ) hx,
      ballCompress_of_mem_standardBall (half_pos hδ) hy] at hxy'
    exact hφi hx hy hxy'

end Skein
