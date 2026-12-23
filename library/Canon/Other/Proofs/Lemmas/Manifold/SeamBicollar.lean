import Canon.Other.Proofs.Lemmas.Manifold.Collar.Change
import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveInverse
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.TransversalField

/-!
# Bicollars of a seam with prescribed lines

Two half collars of one compact hypersurface of a manifold without boundary, meeting only in it,
are changed to the two sides of one smooth bicollar. The bicollar is the flow of the hypersurface
along a transversal field, so its lines through finitely many points follow given curves.

## Main results

* `Canon.exists_seamBicollar`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {T : Type*} [TopologicalSpace T] [ChartedSpace E₀ T] [IsManifold 𝓘(ℝ, E₀) ∞ T]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [FiniteDimensional ℝ E₀] [IsManifold 𝓘(ℝ, E₀) ∞ T] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The differential of a map of a product at a point of a slice restricts to that of the slice. -/
lemma mfderiv_slice_apply {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {K : ModelWithCorners ℝ E₁ H₁} {Z : Type*}
    [TopologicalSpace Z] [ChartedSpace H₁ Z] {f : T × Z → X} {y : T} {z : Z}
    (hf : MDifferentiableAt (𝓘(ℝ, E₀).prod K) 𝓘(ℝ, E) f (y, z)) (u : E₀) :
    (mfderiv (𝓘(ℝ, E₀).prod K) 𝓘(ℝ, E) f (y, z) (u, (0 : E₁)) : E) =
      mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) (fun x ↦ f (x, z)) y u :=
  (DFunLike.congr_fun (hf.hasMFDerivAt.comp y
    ((hasMFDerivAt_id y).prodMk (hasMFDerivAt_const z y))).mfderiv u).symm

omit [FiniteDimensional ℝ E] in
/-- A half collar is read in a local diffeomorphism of the product with the line, injective near
the zero level, by a smooth map that fixes the boundary. -/
lemma exists_seamCoordinates [Nonempty T] {σ : T × ℝ → X} {U : Set (T × ℝ)} (hU : IsOpen U)
    (hU₀ : ∀ y, (y, (0 : ℝ)) ∈ U) (hσ : ContMDiff (𝓘(ℝ, E₀).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ σ)
    (hinj : InjOn σ U)
    (hbij : ∀ q ∈ U, Bijective (mfderiv (𝓘(ℝ, E₀).prod 𝓘(ℝ)) 𝓘(ℝ, E) σ q))
    {k : T × EuclideanHalfSpace 1 → X}
    (hk : ContMDiff (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ k) (hk0 : ∀ y, k (y, 0) = σ (y, 0)) :
    ∃ (G : T × EuclideanHalfSpace 1 → T × ℝ) (O : Set (T × EuclideanHalfSpace 1)), IsOpen O ∧
      (∀ y, (y, 0) ∈ O) ∧ ContMDiffOn (𝓘(ℝ, E₀).prod (𝓡∂ 1)) (𝓘(ℝ, E₀).prod 𝓘(ℝ)) ∞ G O ∧
      (∀ y, G (y, 0) = (y, 0)) ∧ (∀ q ∈ O, G q ∈ U ∧ σ (G q) = k q) ∧
      ∀ y v, (mfderiv (𝓘(ℝ, E₀).prod 𝓘(ℝ)) 𝓘(ℝ, E) σ (y, 0)
          (mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) (𝓘(ℝ, E₀).prod 𝓘(ℝ)) G (y, 0) v) : E) =
        mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ, E) k (y, 0) v := by
  have hloc : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓘(ℝ, E₀).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ σ p := fun p hp ↦
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint (hU.mem_nhds hp) hσ.contMDiffOn (hbij p hp)
  have hsymm : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E₀).prod 𝓘(ℝ)) ∞ (invFunOn σ U) (σ '' U) := by
    rintro _ ⟨p, hp, rfl⟩
    exact (contMDiffAt_invFunOn_of_injOn hU hinj hp (hloc p hp)).1.contMDiffWithinAt
  have hopen : IsOpen (σ '' U) := isOpen_iff_mem_nhds.2 fun _ ⟨p, hp, hpx⟩ ↦
    hpx ▸ (contMDiffAt_invFunOn_of_injOn hU hinj hp (hloc p hp)).2
  set O := k ⁻¹' (σ '' U)
  have hO : IsOpen O := hopen.preimage hk.continuous
  have hO₀ : ∀ y, (y, (0 : EuclideanHalfSpace 1)) ∈ O := fun y ↦
    ⟨(y, 0), hU₀ y, (hk0 y).symm⟩
  set G := fun q ↦ invFunOn σ U (k q)
  have hG : ContMDiffOn (𝓘(ℝ, E₀).prod (𝓡∂ 1)) (𝓘(ℝ, E₀).prod 𝓘(ℝ)) ∞ G O :=
    hsymm.comp hk.contMDiffOn fun q hq ↦ hq
  have hspec : ∀ q ∈ O, G q ∈ U ∧ σ (G q) = k q := fun q hq ↦
    ⟨invFunOn_mem hq, invFunOn_eq hq⟩
  have hG0 : ∀ y, G (y, 0) = (y, 0) := fun y ↦ by
    show invFunOn σ U (k (y, 0)) = _
    rw [hk0]
    exact hinj.leftInvOn_invFunOn (hU₀ y)
  refine ⟨G, O, hO, hO₀, hG, hG0, hspec, fun y v ↦ ?_⟩
  have hev : σ ∘ G =ᶠ[𝓝 (y, 0)] k :=
    eventually_of_mem (hO.mem_nhds (hO₀ y)) fun q hq ↦ (hspec q hq).2
  have hσd : MDifferentiableAt (𝓘(ℝ, E₀).prod 𝓘(ℝ)) 𝓘(ℝ, E) σ (G (y, 0)) :=
    hσ.mdifferentiable (by simp) _
  have h := mfderiv_comp (y, (0 : EuclideanHalfSpace 1)) hσd
    ((hG.contMDiffAt (hO.mem_nhds (hO₀ y))).mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq, hG0] at h
  exact (DFunLike.congr_fun h v).symm

variable [CompactSpace T] [T2Space T]

omit [FiniteDimensional ℝ E] in
/-- A half collar on the positive side of a bicollar is a change of that side of the bicollar. -/
lemma exists_collarGerm [Nonempty T] {σ : T × ℝ → X} {U : Set (T × ℝ)} (hU : IsOpen U)
    (hU₀ : ∀ y, (y, (0 : ℝ)) ∈ U) (hσ : ContMDiff (𝓘(ℝ, E₀).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ σ)
    (hinj : InjOn σ U)
    (hbij : ∀ q ∈ U, Bijective (mfderiv (𝓘(ℝ, E₀).prod 𝓘(ℝ)) 𝓘(ℝ, E) σ q))
    {k : T × EuclideanHalfSpace 1 → X}
    (hk : ContMDiff (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ k)
    (hkd : ∀ y, Injective (mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ, E) k (y, 0)))
    (hk0 : ∀ y, k (y, 0) = σ (y, 0))
    (hpos : ∀ y, ∃ (u : E₀) (b : ℝ), 0 < b ∧
      (mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ, E) k (y, 0)
          ((0 : E₀), (show EuclideanSpace ℝ (Fin 1) from
            mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici (0 : ℝ)) 0 (1 : ℝ))) : E) =
        mfderiv (𝓘(ℝ, E₀).prod 𝓘(ℝ)) 𝓘(ℝ, E) σ (y, 0) (u, b)) :
    ∃ Φ : (T × EuclideanHalfSpace 1) ≃ₘ^∞⟮𝓘(ℝ, E₀).prod (𝓡∂ 1), 𝓘(ℝ, E₀).prod (𝓡∂ 1)⟯
        (T × EuclideanHalfSpace 1),
      (∀ y, Φ (y, 0) = (y, 0)) ∧ ∃ a > 0, ∀ q, halfLineCoord q.2 ≤ a →
        k (Φ q) = σ (q.1, halfLineCoord q.2) ∧ (q.1, halfLineCoord q.2) ∈ U := by
  obtain ⟨G, O, hO, hO₀, hG, hG0, hspec, hdG⟩ :=
    exists_seamCoordinates hU hU₀ hσ hinj hbij hk hk0
  have hψ : ContMDiffOn (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ (fun q ↦ (G q).2) O :=
    contMDiff_snd.comp_contMDiffOn hG
  have hmk : halfLineMk 0 = 0 := halfLineMk_of_nonpos le_rfl
  -- the height rises from the boundary, so it is a height
  have hψd : ∀ y, 0 < derivWithin (fun t ↦ (G (y, halfLineMk t)).2) (Ici 0) 0 := fun y ↦ by
    obtain ⟨u, b, hb, hv⟩ := hpos y
    set v : E₀ × EuclideanSpace ℝ (Fin 1) := ((0 : E₀), (show EuclideanSpace ℝ (Fin 1) from
      mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici (0 : ℝ)) 0 (1 : ℝ)))
    have hval : (mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) (𝓘(ℝ, E₀).prod 𝓘(ℝ)) G (y, 0) v : E₀ × ℝ) =
        (u, b) := (hbij _ (hU₀ y)).injective ((hdG y v).trans hv)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Ici (0 : ℝ)) 0 :=
      (uniqueDiffOn_Ici 0 0 self_mem_Ici).uniqueMDiffWithinAt
    have hline : HasMFDerivWithinAt 𝓘(ℝ) (𝓘(ℝ, E₀).prod (𝓡∂ 1)) (fun t ↦ (y, halfLineMk t))
        (Ici 0) 0 ((0 : ℝ →L[ℝ] E₀).prod (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) 0)) :=
      (hasMFDerivWithinAt_const y _ _).prodMk
        ((contMDiffOn_halfLineMk (n := ∞) 0 self_mem_Ici).mdifferentiableWithinAt
          (by simp)).hasMFDerivWithinAt
    have hGd : MDifferentiableAt (𝓘(ℝ, E₀).prod (𝓡∂ 1)) (𝓘(ℝ, E₀).prod 𝓘(ℝ)) G
        (y, halfLineMk 0) := by
      rw [hmk]
      exact (hG.contMDiffAt (hO.mem_nhds (hO₀ y))).mdifferentiableAt (by simp)
    have h := HasMFDerivAt.comp_hasMFDerivWithinAt (g := fun q ↦ (G q).2)
      (f := fun t ↦ (y, halfLineMk t)) (0 : ℝ)
      ((hasMFDerivAt_snd (G (y, halfLineMk 0))).comp (y, halfLineMk 0) hGd.hasMFDerivAt) hline
    have heq : derivWithin (fun t ↦ (G (y, halfLineMk t)).2) (Ici 0) 0 =
        (mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) (𝓘(ℝ, E₀).prod 𝓘(ℝ)) G (y, halfLineMk 0) v : E₀ × ℝ).2 := by
      rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin]
      exact DFunLike.congr_fun (h.mfderivWithin hu) (1 : ℝ)
    rw [heq, hmk, hval]
    exact hb
  obtain ⟨B, -, -, -, -, a₀, ha₀, hB⟩ := exists_heightChange hO hO₀ hψ
    (fun y ↦ congrArg Prod.snd (hG0 y)) hψd one_pos
  have hnn : ∀ q, halfLineCoord q.2 ≤ a₀ → 0 ≤ (G q).2 := fun q hq ↦
    (hB q hq).2 ▸ halfLineCoord_nonneg _
  set O' := O ∩ {q | halfLineCoord q.2 < a₀}
  have hO' : IsOpen O' :=
    hO.inter (isOpen_lt (continuous_halfLineCoord.comp continuous_snd) continuous_const)
  have hO'₀ : ∀ y, (y, (0 : EuclideanHalfSpace 1)) ∈ O' := fun y ↦
    ⟨hO₀ y, show halfLineCoord 0 < a₀ by rw [halfLineCoord_zero]; exact ha₀⟩
  let g : T × EuclideanHalfSpace 1 → T × EuclideanHalfSpace 1 := fun q ↦
    ((G q).1, halfLineMk (G q).2)
  have hg : ContMDiffOn (𝓘(ℝ, E₀).prod (𝓡∂ 1)) (𝓘(ℝ, E₀).prod (𝓡∂ 1)) ∞ g O' :=
    (contMDiff_fst.comp_contMDiffOn (hG.mono inter_subset_left)).prodMk
      (contMDiffOn_halfLineMk.comp (hψ.mono inter_subset_left) fun q hq ↦
        hnn q (le_of_lt hq.2))
  have hgσ : ∀ q ∈ O', σ ((g q).1, halfLineCoord (g q).2) = k q := fun q hq ↦ by
    show σ ((G q).1, halfLineCoord (halfLineMk (G q).2)) = _
    rw [halfLineCoord_mk, max_eq_left (hnn q (le_of_lt hq.2))]
    exact (hspec q hq.1).2
  have hgd : ∀ y, Injective
      (mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) (𝓘(ℝ, E₀).prod (𝓡∂ 1)) g (y, 0)) := fun y ↦ by
    let s : T × EuclideanHalfSpace 1 → X := fun q ↦ σ (q.1, halfLineCoord q.2)
    have hs : ContMDiff (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ s :=
      hσ.comp (contMDiff_fst.prodMk (contMDiff_halfLineCoord.comp contMDiff_snd))
    have hev : s ∘ g =ᶠ[𝓝 (y, 0)] k := eventually_of_mem (hO'.mem_nhds (hO'₀ y)) hgσ
    have h := mfderiv_comp (y, (0 : EuclideanHalfSpace 1)) (hs.mdifferentiable (by simp) _)
      ((hg.contMDiffAt (hO'.mem_nhds (hO'₀ y))).mdifferentiableAt (by simp))
    rw [hev.mfderiv_eq] at h
    have hi := hkd y
    rw [h] at hi
    exact Injective.of_comp hi
  obtain ⟨Φ, H, -, -, hH1, -, hHfix, -, -, ⟨a, ha, hΦg⟩, -⟩ := exists_collarChange hO' hO'₀ hg
    (fun y ↦ Prod.ext (show (G (y, 0)).1 = y by rw [hG0])
      (by show halfLineMk (G (y, 0)).2 = 0; rw [hG0]; exact hmk))
    hgd (finite_empty : (∅ : Set T).Finite) (fun p hp ↦ hp.elim) one_pos one_pos
  have hfix : ∀ y, Φ.symm (y, 0) = (y, 0) := fun y ↦ by
    conv_lhs => rw [← hHfix 1 y, hH1, Φ.symm_apply_apply]
  -- near the boundary the inverse change stays below the level
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y, halfLineCoord (Φ.symm (y, halfLineMk t)).2 < a := by
    refine (isCompact_univ (X := T)).eventually_forall_of_forall_eventually
      (P := fun t y ↦ halfLineCoord (Φ.symm (y, halfLineMk t)).2 < a) (fun y _ ↦ ?_) |>.mono
      fun t ht y ↦ ht y (mem_univ y)
    exact ((continuous_halfLineCoord.comp (continuous_snd.comp (Φ.symm.continuous.comp
      (continuous_snd.prodMk (continuous_halfLineMk.comp continuous_fst))))).tendsto _).eventually
      (Iio_mem_nhds (by
        show halfLineCoord (Φ.symm (y, halfLineMk 0)).2 < a
        rw [hmk, hfix, halfLineCoord_zero]; exact ha))
  obtain ⟨δ, hδ, hδa⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨Φ.symm, hfix, δ / 2, half_pos hδ, fun q hq ↦ ?_⟩
  have hlow : halfLineCoord (Φ.symm q).2 ≤ a := by
    have := hδa (y := halfLineCoord q.2) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (halfLineCoord_nonneg _)]; linarith) q.1
    rw [halfLineMk_coord] at this
    exact this.le
  obtain ⟨hmem, hval⟩ := hΦg _ hlow
  rw [Φ.apply_symm_apply] at hval
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [hval]
    exact (hgσ _ hmem).symm
  · rw [hval]
    show ((G (Φ.symm q)).1, halfLineCoord (halfLineMk (G (Φ.symm q)).2)) ∈ U
    rw [halfLineCoord_mk, max_eq_left (hnn _ (le_of_lt hmem.2))]
    exact (hspec _ hmem.1).1

variable [T2Space X]

/-- Two half collars of a hypersurface that meet only in it are changed to the sides of a bicollar
whose lines through given points follow given integral curves of fields pointing to the second
side. -/
theorem exists_seamBicollar (hdim : Module.finrank ℝ E = Module.finrank ℝ E₀ + 1)
    {k₁ k₂ : T × EuclideanHalfSpace 1 → X}
    (hk₁ : ContMDiff (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ k₁)
    (hk₁d : ∀ y, Injective (mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ, E) k₁ (y, 0)))
    (hk₂ : ContMDiff (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ k₂)
    (hk₂d : ∀ y, Injective (mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ, E) k₂ (y, 0)))
    (hface : ∀ y, k₁ (y, 0) = k₂ (y, 0)) (hmeet : ∀ q q', k₁ q = k₂ q' → q.2 = 0)
    (hinj : Injective fun y ↦ k₂ (y, 0))
    {ι : Type*} [Finite ι] {p : ι → T} (hp : Injective p) {W : ι → Set X}
    {Y : ι → (x : X) → TangentSpace 𝓘(ℝ, E) x} (hW : ∀ i, IsOpen (W i))
    (hpW : ∀ i, k₂ (p i, 0) ∈ W i)
    (hY : ∀ i, CMDiff[W i] ∞ (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) X)))
    (hpos : ∀ i, ∃ w : E₀ × EuclideanSpace ℝ (Fin 1), 0 < w.2 0 ∧
      (Y i (k₂ (p i, 0)) : E) = mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ, E) k₂ (p i, 0) w)
    {γ : ι → ℝ → X} (hγ : ∀ i, IsMIntegralCurveAt (γ i) (Y i) 0)
    (hγ0 : ∀ i, γ i 0 = k₂ (p i, 0)) :
    ∃ (σ : T × ℝ → X) (U : Set (T × ℝ))
      (Φ₁ Φ₂ : (T × EuclideanHalfSpace 1) ≃ₘ^∞⟮𝓘(ℝ, E₀).prod (𝓡∂ 1), 𝓘(ℝ, E₀).prod (𝓡∂ 1)⟯
        (T × EuclideanHalfSpace 1)),
      IsOpen U ∧ (∀ y, (y, (0 : ℝ)) ∈ U) ∧ ContMDiff (𝓘(ℝ, E₀).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ σ ∧
      InjOn σ U ∧ (∀ q ∈ U, Bijective (mfderiv (𝓘(ℝ, E₀).prod 𝓘(ℝ)) 𝓘(ℝ, E) σ q)) ∧
      (∀ y, Φ₁ (y, 0) = (y, 0)) ∧ (∀ y, Φ₂ (y, 0) = (y, 0)) ∧
      (∃ a > 0, ∀ q, halfLineCoord q.2 ≤ a →
        k₁ (Φ₁ q) = σ (q.1, -halfLineCoord q.2) ∧ k₂ (Φ₂ q) = σ (q.1, halfLineCoord q.2) ∧
        (q.1, -halfLineCoord q.2) ∈ U ∧ (q.1, halfLineCoord q.2) ∈ U) ∧
      ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), σ (p i, t) = γ i t := by
  rcases isEmpty_or_nonempty T with hT | hT
  · refine ⟨fun q ↦ isEmptyElim q.1, ∅, .refl _ _ _, .refl _ _ _, isOpen_empty, isEmptyElim,
      fun q ↦ isEmptyElim q.1, injOn_empty _, fun q ↦ isEmptyElim q.1, isEmptyElim, isEmptyElim,
      ⟨1, one_pos, fun q ↦ isEmptyElim q.1⟩, fun i ↦ isEmptyElim (p i)⟩
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  set e₁ : EuclideanSpace ℝ (Fin 1) :=
    mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici (0 : ℝ)) 0 (1 : ℝ)
  have he₁ : e₁ 0 = 1 := mfderivWithin_halfLineMk_zero
  have hvert : ∀ w : EuclideanSpace ℝ (Fin 1), w = w 0 • e₁ := fun w ↦ PiLp.ext fun j ↦ by
    rw [Subsingleton.elim j 0, PiLp.smul_apply, he₁, smul_eq_mul, mul_one]
  let e : T → X := fun y ↦ k₂ (y, 0)
  have he : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E) ∞ e :=
    hk₂.comp (contMDiff_id.prodMk contMDiff_const)
  let D₂ : T → E₀ × EuclideanSpace ℝ (Fin 1) →L[ℝ] E := fun y ↦
    mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ, E) k₂ (y, 0)
  let De : T → E₀ →L[ℝ] E := fun y ↦ mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) e y
  let n : T → E := fun y ↦ D₂ y (0, e₁)
  have hsplit : ∀ y (u : E₀) (w : EuclideanSpace ℝ (Fin 1)),
      D₂ y (u, w) = De y u + w 0 • n y := fun y u w ↦ by
    have hl : D₂ y (u, 0) = De y u := mfderiv_slice_apply (hk₂.mdifferentiable (by simp) _) u
    conv_lhs => rw [show ((u, w) : E₀ × EuclideanSpace ℝ (Fin 1)) = (u, 0) + w 0 • (0, e₁) from
      Prod.ext (by simp) (by simpa using hvert w)]
    rw [map_add, map_smul, hl]
  have hn : Continuous fun y ↦
      (⟨e y, (show TangentSpace 𝓘(ℝ, E) (e y) from n y)⟩ : TangentBundle 𝓘(ℝ, E) X) :=
    ((hk₂.contMDiff_tangentMap (m := ∞) le_rfl).continuous.comp
      ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, E₀)) (I' := 𝓡∂ 1) (M := T)
        (M' := EuclideanHalfSpace 1) (n := ∞)).continuous.comp
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E₀)) (IB := 𝓘(ℝ, E₀))
          (n := ∞)).continuous.prodMk (continuous_const
            (y := (⟨0, e₁⟩ : TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1)))))))
  have hbij : ∀ y, Bijective fun q : E₀ × ℝ ↦ De y q.1 + q.2 • n y := fun y ↦ by
    let L : E₀ × ℝ →ₗ[ℝ] E := (De y).toLinearMap.comp (LinearMap.fst ℝ E₀ ℝ) +
      (LinearMap.snd ℝ E₀ ℝ).smulRight (n y)
    have hL : Injective L := (injective_iff_map_eq_zero _).2 fun q hq ↦ by
      have h : D₂ y (q.1, q.2 • e₁) = D₂ y 0 := by
        rw [hsplit, map_zero, PiLp.smul_apply, he₁, smul_eq_mul, mul_one]
        exact hq
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hk₂d y h)
      refine Prod.ext h₁ ?_
      simpa [he₁] using congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h₂
    exact ⟨hL, (L.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])).1 hL⟩
  obtain ⟨V, hV, ⟨K, hK, hVK⟩, hVpos, hVY⟩ := exists_transversalField he hinj hn hbij hp hW hpW hY
    fun i ↦ by
      obtain ⟨⟨u, w⟩, hw, hYw⟩ := hpos i
      exact ⟨u, w 0, hw, hYw.trans (hsplit _ u w)⟩
  obtain ⟨Φ, hΦ0, -, hint, -⟩ := exists_flow_of_eq_zero hV hK hVK
  have hΦ := contMDiff_flow_of_eq_zero hV hΦ0 hint hK hVK
  let σ : T × ℝ → X := fun q ↦ Φ q.2 (e q.1)
  have hσ : ContMDiff (𝓘(ℝ, E₀).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ σ :=
    hΦ.comp (contMDiff_snd.prodMk (he.comp contMDiff_fst))
  have hσ0 : ∀ y, σ (y, 0) = e y := fun y ↦ hΦ0 _
  let Dσ : T × ℝ → E₀ × ℝ →L[ℝ] E := fun q ↦ mfderiv (𝓘(ℝ, E₀).prod 𝓘(ℝ)) 𝓘(ℝ, E) σ q
  have hσd : ∀ y (u : E₀) (b : ℝ), Dσ (y, 0) (u, b) = De y u + b • (show E from V (e y)) := by
    intro y u b
    have hd := hσ.mdifferentiable (by simp) (y, (0 : ℝ))
    have hu : Dσ (y, 0) (u, 0) = De y u := by
      refine (mfderiv_slice_apply hd u).trans ?_
      rw [show (fun x ↦ σ (x, (0 : ℝ))) = e from funext hσ0]
      rfl
    have hb : Dσ (y, 0) (0, 1) = (show E from V (e y)) := by
      have hl : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ, E₀).prod 𝓘(ℝ)) (fun t ↦ (y, t)) (0 : ℝ)
          ((0 : ℝ →L[ℝ] E₀).prod (ContinuousLinearMap.id ℝ ℝ)) :=
        (hasMFDerivAt_const y (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
      have h := DFunLike.congr_fun ((hd.hasMFDerivAt.comp (0 : ℝ) hl).mfderiv.symm.trans
        (hint (e y) 0).mfderiv) (1 : ℝ)
      refine h.trans ?_
      show (1 : ℝ) • (show E from V (Φ 0 (e y))) = _
      rw [hΦ0, one_smul]
    conv_lhs => rw [show ((u, b) : E₀ × ℝ) = (u, 0) + b • (0, 1) by simp]
    rw [map_add, map_smul, hu, hb]
  have hσbij : ∀ y, Bijective (Dσ (y, 0)) := fun y ↦ by
    have hL : Injective (Dσ (y, 0)) := (injective_iff_map_eq_zero _).2 fun ⟨u, b⟩ hub ↦ by
      obtain ⟨u₀, a, ha, hVy⟩ := hVpos y
      rw [hσd, hVy, smul_add, smul_smul, ← map_smul, ← add_assoc, ← map_add] at hub
      have h := (hbij y).injective (a₁ := (u + b • u₀, b * a)) (a₂ := 0)
        (by simpa using hub)
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      obtain rfl : b = 0 := (mul_eq_zero.1 h₂).resolve_right ha.ne'
      simpa using h₁
    exact ⟨hL, ((Dσ (y, 0)).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [hdim])).1 hL⟩
  have hloc : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, E₀).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ σ (y, 0) := fun y ↦
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem hσ.contMDiffOn (hσbij y)
  set Z : Set (T × ℝ) := univ ×ˢ {0}
  obtain ⟨U₁, hU₁, hinjU⟩ : ∃ t ∈ 𝓝ˢ Z, InjOn σ t := by
    refine InjOn.exists_mem_nhdsSet ?_ (isCompact_univ.prod isCompact_singleton)
      (fun x _ ↦ hσ.continuous.continuousAt) ?_
    · rintro ⟨x, s⟩ ⟨-, rfl : s = 0⟩ ⟨y, u⟩ ⟨-, rfl : u = 0⟩ h
      rw [hσ0, hσ0] at h
      exact Prod.ext (hinj h) rfl
    · rintro ⟨x, s⟩ ⟨-, rfl : s = 0⟩
      exact exists_injOn_nhds_of_injective_mfderiv ((hσ _).of_le (by simp)) (hσbij x).injective
  obtain ⟨U₂, hU₂, hZU₂, hU₂U⟩ := mem_nhdsSet_iff_exists.1 hU₁
  set U : Set (T × ℝ) := U₂ ∩ interior {q | Bijective (Dσ q)}
  have hU₀ : ∀ y, (y, (0 : ℝ)) ∈ U := fun y ↦ ⟨hZU₂ ⟨mem_univ y, rfl⟩,
    mem_interior_iff_mem_nhds.2 (by
      obtain ⟨Ψ, hΨ, hΨe⟩ := hloc y
      filter_upwards [Ψ.open_source.mem_nhds hΨ] with q hq
      exact bijective_differential ⟨Ψ, hq, hΨe⟩ (by simp))⟩
  have hU : IsOpen U := hU₂.inter isOpen_interior
  have hUinj : InjOn σ U := hinjU.mono fun q hq ↦ hU₂U hq.1
  have hUbij : ∀ q ∈ U, Bijective (Dσ q) := fun q hq ↦
    (interior_subset (s := {q | Bijective (Dσ q)}) hq.2 : q ∈ {q | Bijective (Dσ q)})
  -- the second side
  obtain ⟨Φ₂, hΦ₂0, a₂, ha₂, hΦ₂⟩ := exists_collarGerm hU hU₀ hσ hUinj hUbij hk₂ hk₂d
    (fun y ↦ (hσ0 y).symm) fun y ↦ by
      obtain ⟨u₀, a, ha, hVy⟩ := hVpos y
      refine ⟨-(a⁻¹ • u₀), a⁻¹, inv_pos.2 ha, Eq.trans ?_ (hσd y _ _).symm⟩
      show n y = _
      rw [hVy, smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, map_neg, map_smul,
        neg_add_cancel_left]
  -- the first side lies on the other side
  obtain ⟨G, O, hO, hO₀, hG, hG0, hspec, hdG⟩ :=
    exists_seamCoordinates hU hU₀ hσ hUinj hUbij hk₁ (fun y ↦ (hface y).trans (hσ0 y).symm)
  have hneg : ∀ y, ∃ (u : E₀) (b : ℝ), b < 0 ∧
      (show E from mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ, E) k₁ (y, 0) ((0 : E₀), e₁)) =
        Dσ (y, 0) (u, b) := by
    intro y
    set D₁ : E₀ × EuclideanSpace ℝ (Fin 1) →L[ℝ] E :=
      mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) 𝓘(ℝ, E) k₁ (y, 0)
    set w : E₀ × ℝ :=
      mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) (𝓘(ℝ, E₀).prod 𝓘(ℝ)) G (y, 0) ((0 : E₀), e₁) with hw
    have hwk : Dσ (y, 0) w = D₁ (0, e₁) := hdG y _
    refine ⟨w.1, w.2, ?_, hwk.symm⟩
    by_contra hge
    rcases (not_lt.1 hge).eq_or_lt with h0 | hgt
    · -- a tangential image of the vertical vector
      have h₁ : D₁ (w.1, 0) = De y w.1 := by
        refine (mfderiv_slice_apply (hk₁.mdifferentiable (by simp) _) w.1).trans ?_
        rw [show (fun x ↦ k₁ (x, (0 : EuclideanHalfSpace 1))) = e from funext hface]
        rfl
      have h₂ : Dσ (y, 0) w = De y w.1 := by
        rw [show w = (w.1, 0) from Prod.ext rfl h0.symm, hσd, zero_smul, add_zero]
      have h := congrArg Prod.snd (hk₁d y ((hwk.symm.trans h₂).trans h₁.symm))
      simpa [he₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    · -- otherwise the two halves would overlap
      have hmk : halfLineMk 0 = 0 := halfLineMk_of_nonpos le_rfl
      let f : ℝ → T × ℝ := fun t ↦ G (y, halfLineMk t)
      have hline : HasMFDerivWithinAt 𝓘(ℝ) (𝓘(ℝ, E₀).prod (𝓡∂ 1)) (fun t ↦ (y, halfLineMk t))
          (Ici 0) 0 ((0 : ℝ →L[ℝ] E₀).prod (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) 0)) :=
        (hasMFDerivWithinAt_const y _ _).prodMk
          ((contMDiffOn_halfLineMk (n := ∞) 0 self_mem_Ici).mdifferentiableWithinAt
            (by simp)).hasMFDerivWithinAt
      have hGd : HasMFDerivAt (𝓘(ℝ, E₀).prod (𝓡∂ 1)) (𝓘(ℝ, E₀).prod 𝓘(ℝ)) G (y, halfLineMk 0)
          (mfderiv (𝓘(ℝ, E₀).prod (𝓡∂ 1)) (𝓘(ℝ, E₀).prod 𝓘(ℝ)) G (y, 0)) :=
        hmk.symm ▸ ((hG.contMDiffAt (hO.mem_nhds (hO₀ y))).mdifferentiableAt
          (by simp)).hasMFDerivAt
      have hf : HasMFDerivWithinAt 𝓘(ℝ) (𝓘(ℝ, E₀).prod 𝓘(ℝ)) f (Ici 0) 0 _ :=
        HasMFDerivAt.comp_hasMFDerivWithinAt (0 : ℝ) hGd hline
      have hh : HasDerivWithinAt (fun t ↦ (f t).2) w.2 (Ici 0) 0 := by
        have h := (hasMFDerivAt_snd (f 0)).comp_hasMFDerivWithinAt (0 : ℝ) hf
        have hd : DifferentiableWithinAt ℝ (fun t ↦ (f t).2) (Ici 0) 0 :=
          h.mdifferentiableWithinAt.differentiableWithinAt
        have hd' := hd.hasDerivWithinAt
        rwa [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin,
          show (fun t ↦ (f t).2) = Prod.snd ∘ f from rfl,
          h.mfderivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici).uniqueMDiffWithinAt] at hd'
      have hpos' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (f t).2 := by
        have ht := hasDerivWithinAt_iff_tendsto_slope.1 hh
        rw [show Ici (0 : ℝ) \ {0} = Ioi 0 from Ici_sdiff_left] at ht
        filter_upwards [ht.eventually_const_lt hgt, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
        rw [slope_def_field, show (f 0).2 = 0 by simp [f, hmk, hG0], sub_zero, sub_zero] at ht
        exact (div_pos_iff_of_pos_right ht0).1 ht
      have hfc : ContinuousWithinAt f (Ici 0) 0 := hf.continuousWithinAt
      have hlow : ∀ᶠ t in 𝓝[>] (0 : ℝ), (f t).2 ≤ a₂ :=
        ((continuous_snd.continuousAt.comp_continuousWithinAt hfc).eventually
          (Iic_mem_nhds (show (f 0).2 < a₂ by simpa [f, hmk, hG0] using ha₂))).filter_mono
            (nhdsWithin_mono _ Ioi_subset_Ici_self)
      have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), (y, halfLineMk t) ∈ O :=
        Eventually.filter_mono nhdsWithin_le_nhds
          ((continuous_const.prodMk continuous_halfLineMk).continuousAt.preimage_mem_nhds
            (hO.mem_nhds (show (y, halfLineMk 0) ∈ O by rw [hmk]; exact hO₀ y)))
      obtain ⟨t, ⟨⟨htp, hta⟩, htO⟩, ht0 : 0 < t⟩ :=
        (((hpos'.and hlow).and hmem).and self_mem_nhdsWithin).exists
      have hq := (hΦ₂ ((f t).1, halfLineMk (f t).2) (by
        rw [halfLineCoord_mk, max_eq_left htp.le]; exact hta)).1
      rw [halfLineCoord_mk, max_eq_left htp.le] at hq
      have h := congrArg halfLineCoord
        (hmeet (y, halfLineMk t) _ (((hspec _ htO).2.symm).trans hq.symm))
      rw [halfLineCoord_mk, max_eq_left ht0.le, halfLineCoord_zero] at h
      exact ht0.ne' h
  let ν : T × ℝ → T × ℝ := fun q ↦ (q.1, -q.2)
  have hν : ContMDiff (𝓘(ℝ, E₀).prod 𝓘(ℝ)) (𝓘(ℝ, E₀).prod 𝓘(ℝ)) ∞ ν :=
    contMDiff_fst.prodMk (contDiff_neg.contMDiff.comp contMDiff_snd)
  have hνd : ∀ q, mfderiv (𝓘(ℝ, E₀).prod 𝓘(ℝ)) 𝓘(ℝ, E) (σ ∘ ν) q =
      (Dσ (ν q)).comp ((ContinuousLinearMap.fst ℝ E₀ ℝ).prod (-ContinuousLinearMap.snd ℝ E₀ ℝ)) :=
    fun q ↦ ((hσ.mdifferentiable (by simp) (ν q)).hasMFDerivAt.comp q
      ((hasMFDerivAt_fst q).prodMk ((hasMFDerivAt_snd q).neg))).mfderiv
  have hν2 : ∀ q, ν (ν q) = q := fun q ↦ by simp [ν]
  obtain ⟨Φ₁, hΦ₁0, a₁, ha₁, hΦ₁⟩ := exists_collarGerm (σ := σ ∘ ν) (U := ν ⁻¹' U)
    (hU.preimage hν.continuous) (fun y ↦ by simpa [ν] using hU₀ y) (hσ.comp hν)
    (fun q hq q' hq' h ↦ by
      have := congrArg ν (hUinj hq hq' h)
      rwa [hν2, hν2] at this)
    (fun q hq ↦ by
      rw [hνd]
      exact (hUbij _ hq).comp
        (Involutive.bijective fun v : E₀ × ℝ ↦ Prod.ext rfl (neg_neg v.2)))
    hk₁ hk₁d (fun y ↦ by simp [ν, hface y, hσ0, e]) fun y ↦ by
      obtain ⟨u, b, hb, h⟩ := hneg y
      refine ⟨u, -b, neg_pos.2 hb, h.trans ?_⟩
      rw [hνd]
      show Dσ (y, 0) (u, b) = Dσ (ν (y, 0)) (u, - -b)
      simp [ν]
  refine ⟨σ, U, Φ₁, Φ₂, hU, hU₀, hσ, hUinj, hUbij, hΦ₁0, hΦ₂0,
    ⟨min a₁ a₂, lt_min ha₁ ha₂, fun q hq ↦ ?_⟩, fun i ↦ ?_⟩
  · obtain ⟨h₁, h₁'⟩ := hΦ₁ q (hq.trans (min_le_left _ _))
    obtain ⟨h₂, h₂'⟩ := hΦ₂ q (hq.trans (min_le_right _ _))
    exact ⟨h₁, h₂, h₁', h₂'⟩
  · -- the line is an integral curve of the given field
    have hline : IsMIntegralCurveAt (fun t ↦ σ (p i, t)) (Y i) 0 := by
      have hc : Tendsto (fun t ↦ σ (p i, t)) (𝓝 (0 : ℝ)) (𝓝 (k₂ (p i, 0))) := by
        have hcont : Continuous fun t : ℝ ↦ (p i, t) := continuous_const.prodMk continuous_id
        have := (hσ.continuous.comp hcont).tendsto (0 : ℝ)
        rwa [Function.comp_apply, hσ0 (p i)] at this
      filter_upwards [hc.eventually (hVY i)] with t ht
      have := hint (e (p i)) t
      rwa [ht] at this
    exact isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (((hY i).contMDiffAt ((hW i).mem_nhds (by rw [hσ0]; exact hpW i))).of_le (by simp))
      hline (hγ i) ((hσ0 _).trans (hγ0 i).symm)

end Canon

end
