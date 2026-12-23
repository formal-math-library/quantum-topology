import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A framed copy of space about a point of a strand

About an inner point of a strand of a ribbon graph in an oriented 3-manifold there is a small
positive copy of space that meets the graph in the line `x₀ = 1, x₁ = 0` alone, run upwards by the
strand, on which the first coordinate points against the framing, with unit factor.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_strandBox`
* `Canon.EmbeddedRibbonGraph.band_velocity_eq_of_curve_eq`: what a strand carries depends only on
  the point.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The reflection of space in the plane of the first and the last coordinate. -/
private def flipMid : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => !₂[x 0, -x 1, x 2]
      invFun := fun x => !₂[x 0, -x 1, x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun a x => by ext i; fin_cases i <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }

private lemma flipMid_apply (x : E3) : flipMid x = !₂[x 0, -x 1, x 2] := rfl

private lemma det_flipMid : LinearMap.det (flipMid : E3 →L[ℝ] E3).toLinearMap = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe,
    flipMid_apply]
  simp

/-- A small bijection of the line onto an interval, with derivative one at `1`. -/
private def squeezeAt (k u : ℝ) : ℝ := k * Real.arctan ((u - 1) / k)

private lemma hasDerivAt_squeezeAt {k : ℝ} (hk : k ≠ 0) (u : ℝ) :
    HasDerivAt (squeezeAt k) (1 + ((u - 1) / k) ^ 2)⁻¹ u := by
  refine (((((hasDerivAt_id' u).sub_const 1).div_const k).arctan).const_mul k).congr_deriv ?_
  field_simp

private lemma abs_squeezeAt_lt {k : ℝ} (hk : 0 < k) (u : ℝ) : |squeezeAt k u| < 2 * k := by
  have h : |Real.arctan ((u - 1) / k)| < π / 2 :=
    abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  rw [squeezeAt, abs_mul, abs_of_pos hk, mul_comm (2 : ℝ)]
  exact mul_lt_mul_of_pos_left (h.trans_le (by linarith [Real.pi_le_four])) hk

private lemma strictMono_squeezeAt {k : ℝ} (hk : 0 < k) : StrictMono (squeezeAt k) :=
  fun a b h => mul_lt_mul_of_pos_left
    (Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) hk)) hk

/-- Space squeezed into a small cube about the origin. -/
private def squeezeBox (k : ℝ) (x : E3) : E3 :=
  !₂[squeezeAt k (x 0), squeezeAt k (x 1 + 1), squeezeAt k (x 2)]

private lemma contDiff_squeezeBox (k : ℝ) : ContDiff ℝ ∞ (squeezeBox k) := by
  have hs : ContDiff ℝ ∞ (squeezeAt k) :=
    contDiff_const.mul (Real.contDiff_arctan.comp ((contDiff_id.sub contDiff_const).div_const k))
  have hp : ∀ i, ContDiff ℝ ∞ fun x : E3 => x i := contDiff_euclidean.1 contDiff_id
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [squeezeBox]
  exacts [hs.comp (hp 0), hs.comp ((hp 1).add contDiff_const), hs.comp (hp 2)]

private lemma fderiv_squeezeBox {k : ℝ} (hk : k ≠ 0) (x v : E3) :
    fderiv ℝ (squeezeBox k) x v = !₂[(1 + ((x 0 - 1) / k) ^ 2)⁻¹ * v 0,
      (1 + (x 1 / k) ^ 2)⁻¹ * v 1, (1 + ((x 2 - 1) / k) ^ 2)⁻¹ * v 2] := by
  have h := ((contDiff_squeezeBox k).differentiable (by simp) x).hasFDerivAt
  have key : ∀ (i : Fin 3) (c : ℝ) (l : E3 →L[ℝ] ℝ),
      HasFDerivAt (fun y => squeezeBox k y i) (c • l) x →
        fderiv ℝ (squeezeBox k) x v i = c * l v := fun i c l h' => by
    have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h).unique h'
    simpa using DFunLike.congr_fun this v
  have hp : ∀ i, HasFDerivAt (fun y : E3 => y i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  ext i
  fin_cases i
  · refine (key 0 (1 + ((x 0 - 1) / k) ^ 2)⁻¹ _ (by
      simpa [squeezeBox, Function.comp_def] using
        (hasDerivAt_squeezeAt hk (x 0)).comp_hasFDerivAt (f := fun y : E3 => y 0) x
          (hp 0))).trans ?_
    simp
  · refine (key 1 (1 + (x 1 / k) ^ 2)⁻¹ _ (by
      simpa [squeezeBox, Function.comp_def] using
        (hasDerivAt_squeezeAt hk (x 1 + 1)).comp_hasFDerivAt
        (f := fun y : E3 => y 1 + 1) x ((hp 1).add_const 1))).trans ?_
    simp
  · refine (key 2 (1 + ((x 2 - 1) / k) ^ 2)⁻¹ _ (by
      simpa [squeezeBox, Function.comp_def] using
        (hasDerivAt_squeezeAt hk (x 2)).comp_hasFDerivAt (f := fun y : E3 => y 2) x
          (hp 2))).trans ?_
    simp

private lemma norm_squeezeBox_lt {k : ℝ} (hk : 0 < k) (x : E3) : ‖squeezeBox k x‖ < 4 * k := by
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h : ∀ u, squeezeAt k u ^ 2 < (2 * k) ^ 2 := fun u =>
    sq_lt_sq.2 (by rw [abs_of_pos (by linarith : 0 < 2 * k)]; exact abs_squeezeAt_lt hk u)
  simp [squeezeBox]
  nlinarith [h (x 0), h (x 1 + 1), h (x 2)]

namespace EmbeddedRibbonGraph

universe u v

section General

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T : EmbeddedRibbonGraph κ Coupon I M)

/-- The point of one strand lies on no other, and what a strand carries at a point depends only
on the point. -/
theorem band_velocity_eq_of_curve_eq {e e' : T.Strand} {t t' : ℝ} (ht : t ∈ T.domain e)
    (ht' : t' ∈ T.domain e') (h : T.curve e t = T.curve e' t') :
    e' = e ∧ T.band e' t' = T.band e t ∧ T.velocity e' t' = T.velocity e t := by
  rcases e with i | i <;> rcases e' with j | j
  · obtain ⟨rfl, k, hk⟩ := T.isFramedLinkBand.injective j i t' t h.symm
    have hp : (fun u => T.loop j (u + k)) = T.loop j := funext fun u => by
      simpa using (T.isFramedLinkBand.periodic j).int_mul k u
    refine ⟨rfl, ?_, ?_⟩
    · show T.loop j t' = T.loop j t
      rw [hk]
      exact (congrFun hp t').symm
    · show (mfderivWithin 𝓘(ℝ) I (T.curve (.inl j)) univ t' (1 : ℝ) : E) =
        mfderivWithin 𝓘(ℝ) I (T.curve (.inl j)) univ t (1 : ℝ)
      rw [mfderivWithin_univ, hk]
      have hc : T.curve (.inl j) ∘ (fun u => u + k) = T.curve (.inl j) :=
        funext fun u => congrArg Bundle.TotalSpace.proj (congrFun hp u)
      have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun u => u + (k : ℝ)) t'
          (ContinuousLinearMap.id ℝ ℝ) :=
        hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id t').add_const _)
      conv_lhs => rw [← hc]
      exact DFunLike.congr_fun
        (((((T.isFramedLinkBand.contMDiff_proj j).mdifferentiableAt
          (x := t' + k) (by simp)).hasMFDerivAt).comp t' hd).mfderiv) (1 : ℝ)
  · exact absurd h (T.loop_ne_edge i j t t' ht')
  · exact absurd h.symm (T.loop_ne_edge j i t' t ht)
  · have := T.injOn_edge (x₁ := (j, t')) (x₂ := (i, t)) ht' ht h.symm
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨rfl, rfl, rfl⟩

/-- A graph without a short open piece of a strand is closed. -/
theorem isClosed_image_diff [T2Space M] {e : T.Strand} {a b : ℝ}
    (hsub : ∀ t ∈ Ioo a b, t ∈ interior (T.domain e)) (hba : b ≤ a + 1) :
    IsClosed (T.image \ T.curve e '' Ioo a b) := by
  obtain ⟨J, hJc, hJsub, himg, hinj⟩ : ∃ J : Set ℝ, IsCompact J ∧ J ⊆ T.domain e ∧
      T.curve e '' T.domain e = T.curve e '' J ∧
      ∀ u ∈ J, ∀ t ∈ Ioo a b, T.curve e u = T.curve e t → u = t := by
    rcases e with i | i
    · refine ⟨Icc a (a + 1), isCompact_Icc, subset_univ _, ?_, fun u hu t ht h => ?_⟩
      · show T.curve (.inl i) '' univ = _
        rw [image_univ]
        exact (Periodic.image_Icc (f := T.curve (.inl i)) (fun t =>
          congrArg (fun q => q.proj) (T.isFramedLinkBand.periodic i t)) one_pos a).symm
      · obtain ⟨-, k, hk⟩ := T.isFramedLinkBand.injective i i t u h.symm
        have : |(k : ℝ)| < 1 :=
          abs_lt.2 ⟨by linarith [hu.1, ht.2], by linarith [hu.2, ht.1]⟩
        have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
        simpa [this] using hk
    · exact ⟨Icc 0 1, isCompact_Icc, Subset.rfl, rfl, fun u hu t ht h => congrArg Prod.snd
        (T.injOn_edge (x₁ := (i, u)) (x₂ := (i, t)) hu
          (interior_subset (hsub t ht) : t ∈ Icc (0 : ℝ) 1) h)⟩
  have hcc : ∀ e' : T.Strand, ∀ s ⊆ T.domain e', IsCompact s →
      IsCompact (T.curve e' '' s) := fun e' s hs hsc => by
    rcases e' with i | i
    · exact hsc.image (T.isFramedLinkBand.contMDiff_proj i).continuous
    · exact hsc.image_of_continuousOn (((Bundle.contMDiff_proj (IB := I)
        (TangentSpace I : M → Type _)).comp_contMDiffOn
          (T.smooth_edge i)).continuousOn.mono hs)
  have hwhole : ∀ e' : T.Strand, IsCompact (T.curve e' '' T.domain e') := fun e' => by
    rcases e' with i | i
    · show IsCompact ((fun t => (T.loop i t).proj) '' univ)
      rw [image_univ, ← Periodic.image_Icc (fun t => congrArg (fun q => q.proj)
        (T.isFramedLinkBand.periodic i t)) one_pos 0]
      exact isCompact_Icc.image (T.isFramedLinkBand.contMDiff_proj i).continuous
    · exact hcc _ _ Subset.rfl isCompact_Icc
  have heq : T.image \ T.curve e '' Ioo a b = (⋃ c, T.coupon c '' Icc (0 : ℝ × ℝ) 1) ∪
      (⋃ (e' : T.Strand) (_ : e' ≠ e), T.curve e' '' T.domain e') ∪
        T.curve e '' (J \ Ioo a b) := by
    ext x
    constructor
    · rintro ⟨hx | hx, hn⟩
      · obtain ⟨e', t, ht', rfl⟩ := mem_iUnion.1 hx
        by_cases he : e' = e
        · subst he
          obtain ⟨u, hu, hue⟩ := himg.subset ⟨t, ht', rfl⟩
          exact .inr ⟨u, ⟨hu, fun h => hn ⟨u, h, hue⟩⟩, hue⟩
        · exact .inl (.inr (mem_iUnion₂.2 ⟨e', he, t, ht', rfl⟩))
      · exact .inl (.inl hx)
    · rintro ((hx | hx) | ⟨u, ⟨hu, hun⟩, rfl⟩)
      · refine ⟨.inr hx, ?_⟩
        rintro ⟨t, ht, rfl⟩
        obtain ⟨c, hc⟩ := mem_iUnion.1 hx
        rcases e with i | i
        · exact T.loop_notMem_coupon i t c hc
        · have hi : t ∈ Ioo (0 : ℝ) 1 := by
            simpa [EmbeddedRibbonGraph.domain] using hsub t ht
          exact T.edge_notMem_coupon i t hi c hc
      · obtain ⟨e', hne, t', ht', rfl⟩ := mem_iUnion₂.1 hx
        refine ⟨.inl (mem_iUnion.2 ⟨e', t', ht', rfl⟩), ?_⟩
        rintro ⟨t, ht, h⟩
        exact hne (T.band_velocity_eq_of_curve_eq (interior_subset (hsub t ht)) ht' h).1
      · refine ⟨.inl (mem_iUnion.2 ⟨e, u, hJsub hu, rfl⟩), ?_⟩
        rintro ⟨t, ht, h⟩
        exact hun (hinj u hu t ht h.symm ▸ ht)
  rw [heq]
  exact (((isCompact_iUnion fun c => isCompact_Icc.image (T.smooth_coupon c).continuous).union
    (isCompact_iUnion fun e' => isCompact_iUnion fun _ => hwhole e')).union
    (hcc e _ (sdiff_subset.trans hJsub) (hJc.diff isOpen_Ioo))).isClosed

end General

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M)

private lemma contMDiffAt_band {e : T.Strand} {t : ℝ} (ht : t ∈ interior (T.domain e)) :
    ContMDiffAt 𝓘(ℝ) (𝓡 3).tangent ∞ (T.band e) t := by
  rcases e with i | i
  · exact (T.isFramedLinkBand.smooth i) t
  · exact (T.smooth_edge i).contMDiffAt
      (mem_interior_iff_mem_nhds.1 (show t ∈ interior (Icc (0 : ℝ) 1) from ht))

private lemma linearIndependent_band {e : T.Strand} {t : ℝ} (ht : t ∈ T.domain e) :
    LinearIndependent ℝ ![T.velocity e t, ((T.band e t).2 : E3)] := by
  rcases e with i | i
  · show LinearIndependent ℝ (M := E3)
      ![mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (T.loop i u).proj) univ t (1 : ℝ), _]
    rw [mfderivWithin_univ]
    exact T.isFramedLinkBand.independent i t
  · exact T.independent_edge i t ht

/-- About an inner point of a strand a positive copy of space, inside any neighbourhood, meets the
graph in the line `x₀ = 1, x₁ = 0` alone. The strand runs up this line, and there the first
coordinate vector goes to minus the framing vector. -/
theorem exists_strandBox [T2Space M] (o : ManifoldOrientation (𝓡 3) M) {e : T.Strand} {t₀ : ℝ}
    (ht : t₀ ∈ interior (T.domain e)) {U : Set M} (hU : U ∈ 𝓝 (T.curve e t₀)) :
    ∃ (φ : E3 → M) (s : ℝ → ℝ), (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧ Injective φ ∧
      IsOrientationPreserving (standardOrientation 3) o φ ∧ range φ ⊆ U ∧
      (∀ x, φ x ∈ T.image ↔ x 0 = 1 ∧ x 1 = 0) ∧ StrictMono s ∧ Continuous s ∧ s 1 = t₀ ∧
      ∀ z, s z ∈ interior (T.domain e) ∧ φ !₂[1, 0, z] = T.curve e (s z) ∧
        differential (𝓡 3) (𝓡 3) φ !₂[1, 0, z] !₂[-1, 0, 0] = (T.band e (s z)).2 ∧
        ∃ a : ℝ, 0 < a ∧ T.velocity e (s z) =
          a • differential (𝓡 3) (𝓡 3) φ !₂[1, 0, z] !₂[0, 0, 1] := by
  set p₀ := T.curve e t₀
  set χ := extChartAt (𝓡 3) p₀ with hχ
  -- the band in the chart
  set B : ℝ → TangentBundle (𝓡 3) E3 := fun u => tangentMap (𝓡 3) (𝓡 3) χ (T.band e (t₀ + u))
  set c : ℝ → E3 := fun u => χ (T.curve e (t₀ + u))
  set v : ℝ → E3 := fun u => (B u).2
  obtain ⟨S, hS, hS0, hSdom, hcS, hc, hv⟩ : ∃ S : Set ℝ, IsOpen S ∧ (0 : ℝ) ∈ S ∧
      (∀ u ∈ S, t₀ + u ∈ interior (T.domain e)) ∧
      (∀ u ∈ S, T.curve e (t₀ + u) ∈ χ.source) ∧ ContDiffOn ℝ ∞ c S ∧ ContDiffOn ℝ ∞ v S := by
    have hsrc : IsOpen χ.source := isOpen_extChartAt_source p₀
    set D := {u : ℝ | t₀ + u ∈ interior (T.domain e)}
    have hD : IsOpen D := isOpen_interior.preimage (by fun_prop)
    have hadd : ∀ u, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun u : ℝ => t₀ + u) u := fun u =>
      (contDiff_const.add contDiff_id).contMDiff u
    have hb : ContMDiffOn 𝓘(ℝ) (𝓡 3).tangent ∞ (fun u => T.band e (t₀ + u)) D := fun u hu =>
      ((T.contMDiffAt_band hu).comp u (hadd u)).contMDiffWithinAt
    have hproj : ContinuousOn (fun u => T.curve e (t₀ + u)) D :=
      ((Bundle.contMDiff_proj (IB := 𝓡 3) (TangentSpace (𝓡 3) : M → Type _)).comp_contMDiffOn
        hb).continuousOn
    have hχs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ χ χ.source := by
      rw [hχ, extChartAt_source]
      exact contMDiffOn_extChartAt
    have hT : ContMDiffOn (𝓡 3).tangent (𝓡 3).tangent ∞ (tangentMap (𝓡 3) (𝓡 3) χ)
        (Bundle.TotalSpace.proj ⁻¹' χ.source) := by
      refine (hχs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hsrc.uniqueMDiffOn).congr ?_
      intro q hq
      rw [tangentMapWithin_eq_tangentMap (hsrc.uniqueMDiffOn q.proj hq)
        ((hχs.contMDiffAt (hsrc.mem_nhds hq)).mdifferentiableAt (by simp))]
    have hfl : ContMDiff (𝓡 3).tangent 𝓘(ℝ, E3 × E3) ∞
        (fun q : TangentBundle (𝓡 3) E3 => (q.proj, (q.2 : E3))) :=
      (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓡 3) (n := ∞))
    have h := hfl.comp_contMDiffOn (hT.comp (hb.mono inter_subset_left)
      (show D ∩ (fun u => T.curve e (t₀ + u)) ⁻¹' χ.source ⊆ _ from fun u hu => hu.2))
    refine ⟨_, hproj.isOpen_inter_preimage hD hsrc,
      ⟨show t₀ + 0 ∈ interior (T.domain e) by rwa [add_zero], ?_⟩, fun u hu => hu.1,
      fun u hu => hu.2, h.contDiffOn.fst, h.contDiffOn.snd⟩
    show T.curve e (t₀ + 0) ∈ χ.source
    rw [add_zero]
    exact mem_extChartAt_source _
  -- velocities in the chart
  have hbij : ∀ u ∈ S, Bijective (mfderiv (𝓡 3) (𝓡 3) χ (T.curve e (t₀ + u))) := fun u hu =>
    (isInvertible_mfderiv_extChartAt (hcS u hu)).bijective
  have hcd : ∀ u ∈ S, deriv c u =
      mfderiv (𝓡 3) (𝓡 3) χ (T.curve e (t₀ + u)) (T.velocity e (t₀ + u)) := by
    intro u hu
    have hg : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (T.curve e) (t₀ + u) :=
      (((Bundle.contMDiff_proj (IB := 𝓡 3) (TangentSpace (𝓡 3) : M → Type _)).contMDiffAt.comp
        (t₀ + u) (T.contMDiffAt_band (hSdom u hu)))).mdifferentiableAt (by simp)
    have hx : MDifferentiableAt (𝓡 3) (𝓡 3) χ (T.curve e (t₀ + u)) :=
      mdifferentiableAt_extChartAt (by simpa [hχ, extChartAt_source] using hcS u hu)
    have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ => t₀ + u) u (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id (𝕜 := ℝ) u).const_add t₀).hasMFDerivAt
    have h := ((hx.hasMFDerivAt.comp (t₀ + u) hg.hasMFDerivAt).comp u hd)
    refine ((fderiv_apply_one_eq_deriv (f := c) (x := u)).symm.trans
      (DFunLike.congr_fun (mfderiv_eq_fderiv (f := c) (x := u)).symm (1 : ℝ))).trans ?_
    refine (DFunLike.congr_fun h.mfderiv (1 : ℝ)).trans ?_
    show mfderiv (𝓡 3) (𝓡 3) χ _ (mfderiv 𝓘(ℝ) (𝓡 3) (T.curve e) (t₀ + u) (1 : ℝ)) = _
    rw [show T.velocity e (t₀ + u) = mfderivWithin 𝓘(ℝ) (𝓡 3) (T.curve e) (T.domain e)
      (t₀ + u) (1 : ℝ) from rfl,
      mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hSdom u hu))]
  -- a third vector
  obtain ⟨w, hw⟩ : ∃ w : E3, w ∉ Submodule.span ℝ (range ![deriv c 0, v 0]) := by
    by_contra! hall
    have h := Submodule.eq_top_iff'.2 hall
    have hfr := finrank_range_le_card (R := ℝ) ![deriv c 0, v 0]
    rw [Set.finrank, h, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at hfr
    omega
  set G : E3 → E3 := fun x => c (x 2) - x 0 • v (x 2) + x 1 • w
  set V : Set E3 := {x | x 2 ∈ S}
  have hVo : IsOpen V := hS.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hp : ∀ i, ContDiff ℝ ∞ fun x : E3 => x i := contDiff_euclidean.1 contDiff_id
  have hG : ContDiffOn ℝ ∞ G V :=
    ((hc.comp (hp 2).contDiffOn fun x hx => hx).sub
      ((hp 0).contDiffOn.smul (hv.comp (hp 2).contDiffOn fun x hx => hx))).add
      ((hp 1).contDiffOn.smul contDiffOn_const)
  have hGd : ∀ u ∈ S, ∀ a : E3, fderiv ℝ G !₂[0, 0, u] a =
      a 2 • deriv c u - a 0 • v u + a 1 • w := by
    intro u hu a
    have hu2 : (!₂[0, 0, u] : E3) 2 = u := by simp
    have h : ∀ i, HasFDerivAt (fun y : E3 => y i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)
        !₂[0, 0, u] := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hat : ∀ g : ℝ → E3, ContDiffOn ℝ ∞ g S → HasFDerivAt (fun y : E3 => g (y 2))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g u)).comp (EuclideanSpace.proj 2))
        !₂[0, 0, u] := fun g hg => by
      have hd : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ (deriv g u))
          ((!₂[0, 0, u] : E3) 2) := by
        rw [hu2]
        exact ((hg.contDiffAt (hS.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt.hasFDerivAt
      exact hd.comp !₂[0, 0, u] (h 2)
    have hc' := hat c hc
    have hv' := hat v hv
    rw [((hc'.fun_sub ((h 0).fun_smul hv')).fun_add ((h 1).smul_const w)).fderiv]
    simp
  -- the map near the origin
  set Φ : E3 → M := χ.symm ∘ G
  have hG0 : ∀ u, G !₂[0, 0, u] = c u := fun u => by simp [G]
  have hlin : LinearIndependent ℝ ![deriv c 0, v 0] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h0 := T.linearIndependent_band (e := e) (t := t₀ + 0) (interior_subset (hSdom 0 hS0))
    refine LinearIndependent.pair_iff.1 h0 a b ((hbij 0 hS0).injective ?_)
    rw [hcd 0 hS0] at hab
    have hv0 : v 0 = mfderiv (𝓡 3) (𝓡 3) χ (T.curve e (t₀ + 0)) (T.band e (t₀ + 0)).2 := rfl
    rw [hv0] at hab
    refine (map_add _ _ _).trans ?_
    refine (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _)).trans ?_
    refine Eq.trans ?_ (map_zero _).symm
    exact hab
  have hbij0 : Bijective (mfderiv (𝓡 3) (𝓡 3) G (0 : E3)) := by
    have h00 : (!₂[0, 0, 0] : E3) = 0 := by ext i; fin_cases i <;> simp
    rw [mfderiv_eq_fderiv]
    have hinj : Injective (fderiv ℝ G (0 : E3)) := (injective_iff_map_eq_zero _).2 fun a ha => by
      rw [show fderiv ℝ G (0 : E3) a = fderiv ℝ G !₂[0, 0, 0] a by rw [h00], hGd 0 hS0] at ha
      have h1 : a 1 = 0 := by
        by_contra hne
        refine hw ?_
        have : w = (a 1)⁻¹ • (a 0 • v 0 - a 2 • deriv c 0) := by
          rw [eq_inv_smul_iff₀ hne, eq_sub_iff_add_eq, ← sub_eq_zero, ← ha]
          abel
        rw [this]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_)
          (Submodule.smul_mem _ _ ?_)) <;> refine Submodule.subset_span ?_
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
      rw [h1, zero_smul, add_zero] at ha
      obtain ⟨h2, h3⟩ := LinearIndependent.pair_iff.1 hlin (a 2) (-a 0)
        (by rw [neg_smul, ← sub_eq_add_neg]; exact ha)
      ext i; fin_cases i <;> simp [h1, h2, neg_eq_zero.1 h3]
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ G (0 : E3)).toLinearMap)).1 hinj⟩
  have h0V : (0 : E3) ∈ V := by simpa [V] using hS0
  obtain ⟨Ψ, hΨ0, hΨeq⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv hVo
    hG.contMDiffOn h0V hbij0
  have hpd : χ p₀ ∈ χ.target := χ.map_source (mem_extChartAt_source _)
  have hG00 : G 0 = χ p₀ := by
    have h00 : (!₂[0, 0, 0] : E3) = 0 := by ext i; fin_cases i <;> simp
    rw [← h00, hG0]
    simp [c, p₀]
  have hcontG : ContinuousAt G 0 := hG.continuousOn.continuousAt (hVo.mem_nhds h0V)
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (inter_mem (Ψ.open_source.mem_nhds hΨ0) (hVo.mem_nhds h0V)) (hcontG.preimage_mem_nhds
      (((isOpen_extChartAt_target p₀).mem_nhds (hG00.symm ▸ hpd)))))
  set r := min r₀ (1 / 2)
  have hr : 0 < r := lt_min hr₀ one_half_pos
  have hball := (Metric.ball_subset_ball (min_le_left r₀ (1 / 2))).trans hball₀
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  set C' := T.image \ T.curve e '' Ioo (t₀ - r) (t₀ + r)
  have hsub : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), t ∈ interior (T.domain e) := fun t htI => by
    have hy : (!₂[0, 0, t - t₀] : E3) ∈ Metric.ball (0 : E3) r := by
      have : ‖(!₂[0, 0, t - t₀] : E3)‖ = |t - t₀| := by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
      rw [mem_ball_zero_iff, this, abs_lt]
      constructor <;> linarith [htI.1, htI.2]
    simpa using hSdom (t - t₀) (by simpa [V] using (hball hy).1.2)
  have hC' : IsClosed C' := T.isClosed_image_diff hsub (by linarith)
  have hC'0 : T.curve e t₀ ∉ C' := fun h => h.2 ⟨t₀, ⟨by linarith, by linarith⟩, rfl⟩
  have himage : T.image ⊆ C' ∪ T.curve e '' Ioo (t₀ - r) (t₀ + r) := fun x hx =>
    (em (x ∈ T.curve e '' Ioo (t₀ - r) (t₀ + r))).elim .inr fun h => .inl ⟨hx, h⟩
  have hΦc : ContinuousAt Φ 0 :=
    ContinuousAt.comp_of_eq (continuousAt_extChartAt_symm p₀) hcontG hG00
  have hΦ0 : Φ 0 = p₀ := by
    show χ.symm (G 0) = p₀
    rw [hG00]
    exact χ.left_inv (mem_extChartAt_source _)
  obtain ⟨r', hr', hsmall⟩ := Metric.mem_nhds_iff.1 (inter_mem (Metric.ball_mem_nhds (0 : E3) hr)
    (hΦc.preimage_mem_nhds (hΦ0.symm ▸ inter_mem hU (hC'.isOpen_compl.mem_nhds hC'0))))
  set k := r' / 4
  have hk : 0 < k := by positivity
  set q := squeezeBox k
  have hq : ∀ x, q x ∈ Metric.ball (0 : E3) r ∧ Φ (q x) ∈ U ∧ Φ (q x) ∉ C' := fun x => by
    have h := hsmall (mem_ball_zero_iff.2 (show ‖q x‖ < r' by
      have := norm_squeezeBox_lt hk x; simp only [k] at this ⊢; linarith))
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hqb : ∀ x, q x ∈ Ψ.source ∧ q x ∈ V ∧ G (q x) ∈ χ.target := fun x =>
    ⟨(hball (hq x).1).1.1, (hball (hq x).1).1.2, (hball (hq x).1).2⟩
  have hΦball : ∀ a ∈ Metric.ball (0 : E3) r, ∀ b ∈ Metric.ball (0 : E3) r, Φ a = Φ b → a = b := by
    intro a ha b hb hab
    have h := congrArg χ hab
    simp only [Φ, comp_apply, χ.right_inv (hball ha).2, χ.right_inv (hball hb).2] at h
    rw [hΨeq (hball ha).1.1, hΨeq (hball hb).1.1] at h
    exact Ψ.toPartialEquiv.injOn (hball ha).1.1 (hball hb).1.1 h
  set φ₀ : E3 → M := Φ ∘ q
  have hφinj : Injective φ₀ := fun x y h => by
    have := hΦball _ (hq x).1 _ (hq y).1 h
    ext i
    fin_cases i
    · exact (strictMono_squeezeAt hk).injective
        (by simpa [q, squeezeBox] using congrArg (fun z : E3 => z 0) this)
    · simpa using (strictMono_squeezeAt hk).injective (a₁ := x 1 + 1) (a₂ := y 1 + 1)
        (by simpa [q, squeezeBox] using congrArg (fun z : E3 => z 1) this)
    · exact (strictMono_squeezeAt hk).injective
        (by simpa [q, squeezeBox] using congrArg (fun z : E3 => z 2) this)
  have hsymmd : ∀ y ∈ χ.target, MDifferentiableAt (𝓡 3) (𝓡 3) χ.symm y := fun y hy =>
    ((contMDiffOn_extChartAt_symm (n := ∞) p₀).contMDiffAt
      ((isOpen_extChartAt_target p₀).mem_nhds hy)).mdifferentiableAt (by simp)
  have hφd : ∀ x a, differential (𝓡 3) (𝓡 3) φ₀ x a =
      mfderiv (𝓡 3) (𝓡 3) χ.symm (G (q x)) (fderiv ℝ G (q x) (fderiv ℝ q x a)) := fun x a => by
    have hq' : MDifferentiableAt (𝓡 3) (𝓡 3) q x :=
      ((contDiff_squeezeBox k).differentiable (by simp) x).mdifferentiableAt
    have hG' : MDifferentiableAt (𝓡 3) (𝓡 3) G (q x) :=
      ((hG.contDiffAt (hVo.mem_nhds (hqb x).2.1)).differentiableAt (by simp)).mdifferentiableAt
    show mfderiv (𝓡 3) (𝓡 3) ((χ.symm ∘ G) ∘ q) x a = _
    rw [mfderiv_comp x ((hsymmd _ (hqb x).2.2).comp _ hG') hq',
      mfderiv_comp (q x) (hsymmd _ (hqb x).2.2) hG', mfderiv_eq_fderiv, mfderiv_eq_fderiv]
    rfl
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ φ₀ := fun x =>
    (((contMDiffOn_extChartAt_symm (n := ∞) p₀).contMDiffAt
      ((isOpen_extChartAt_target p₀).mem_nhds (hqb x).2.2)).comp (q x)
      ((hG.contDiffAt (hVo.mem_nhds (hqb x).2.1)).contMDiffAt)).comp x
      (contDiff_squeezeBox k).contMDiff.contMDiffAt
  have hloc : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ₀ x := fun x => by
    have hsy : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ.symm (G (q x)) := by
      refine isLocalDiffeomorphAt_of_injOn (isOpen_extChartAt_target p₀)
        (contMDiffOn_extChartAt_symm p₀) χ.symm.injOn (fun y hy => ?_) (hqb x).2.2
      have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) hy
      rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
      exact h.bijective
    have hGl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G (q x) := ⟨Ψ, (hqb x).1, hΨeq⟩
    have hql : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q x := by
      refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
        (contDiff_squeezeBox k).contMDiff.contMDiffOn (mem_univ x) ?_
      rw [mfderiv_eq_fderiv]
      have hinj : Injective (fderiv ℝ q x) := (injective_iff_map_eq_zero _).2 fun a ha => by
        have hne : ∀ u : ℝ, (1 + u ^ 2)⁻¹ ≠ 0 := fun u => by positivity
        rw [fderiv_squeezeBox hk.ne'] at ha
        ext i
        have := congrArg (fun z : E3 => z i) ha
        fin_cases i <;> simpa [hne] using this
      exact ⟨hinj, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ q x).toLinearMap)).1 hinj⟩
    exact hql.comp (K := 𝓡 3) (P := M) (hGl.comp (K := 𝓡 3) (P := M) hsy)
  have haxis : ∀ z, q !₂[1, 0, z] = !₂[0, 0, squeezeAt k z] ∧
      squeezeAt k z ∈ S ∧ φ₀ !₂[1, 0, z] = T.curve e (t₀ + squeezeAt k z) := by
    intro z
    have e1 : q !₂[1, 0, z] = !₂[0, 0, squeezeAt k z] := by
      ext i; fin_cases i <;> simp [q, squeezeBox, squeezeAt]
    have hzS : squeezeAt k z ∈ S := by
      have := (hqb !₂[1, 0, z]).2.1
      rw [e1] at this
      simpa [V] using this
    refine ⟨e1, hzS, ?_⟩
    show χ.symm (G (q !₂[1, 0, z])) = _
    rw [e1, hG0]
    exact χ.left_inv (hcS _ hzS)
  have himg : ∀ x, φ₀ x ∈ T.image ↔ x 0 = 1 ∧ x 1 = 0 := by
    intro x
    constructor
    · intro hx
      rcases himage hx with h | ⟨t, ht', h⟩
      · exact absurd h (hq x).2.2
      set y : E3 := !₂[0, 0, t - t₀]
      have hy : y ∈ Metric.ball (0 : E3) r := by
        have : ‖y‖ = |t - t₀| := by
          simp [y, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
        rw [mem_ball_zero_iff, this, abs_lt]
        constructor <;> linarith [ht'.1, ht'.2]
      have hyS : t - t₀ ∈ S := by simpa [y, V] using (hball hy).1.2
      have hΦy : Φ y = T.curve e t := by
        show χ.symm (G y) = _
        rw [hG0]
        have := χ.left_inv (hcS _ hyS)
        simp only [c, add_sub_cancel] at this ⊢
        exact this
      have h' := hΦball _ (hq x).1 _ hy (h.symm.trans hΦy.symm)
      have h0 := congrArg (fun z : E3 => z 0) h'
      have h1 := congrArg (fun z : E3 => z 1) h'
      simp [q, squeezeBox, squeezeAt, y, hk.ne'] at h0 h1
      exact ⟨by linarith, h1⟩
    · rintro ⟨h0, h1⟩
      have : x = !₂[1, 0, x 2] := by ext i; fin_cases i <;> simp [h0, h1]
      rw [this, (haxis (x 2)).2.2]
      exact .inl (mem_iUnion.2 ⟨e, _, interior_subset (hSdom _ (haxis (x 2)).2.1), rfl⟩)
  have hdata : ∀ z, differential (𝓡 3) (𝓡 3) φ₀ !₂[1, 0, z] !₂[-1, 0, 0] =
      (T.band e (t₀ + squeezeAt k z)).2 ∧ ∃ a : ℝ, 0 < a ∧
        T.velocity e (t₀ + squeezeAt k z) =
          a • differential (𝓡 3) (𝓡 3) φ₀ !₂[1, 0, z] !₂[0, 0, 1] := by
    intro z
    obtain ⟨e1, hzS, -⟩ := haxis z
    set u := squeezeAt k z
    have hback : ∀ a, mfderiv (𝓡 3) (𝓡 3) χ.symm (c u)
        (mfderiv (𝓡 3) (𝓡 3) χ (T.curve e (t₀ + u)) a) = a := fun a => by
      have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 3) (hcS u hzS)
      rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
      exact DFunLike.congr_fun h a
    have hqz : fderiv ℝ q !₂[1, 0, z] !₂[-1, 0, 0] = !₂[-1, 0, 0] ∧
        fderiv ℝ q !₂[1, 0, z] !₂[0, 0, 1] = !₂[0, 0, (1 + ((z - 1) / k) ^ 2)⁻¹] := by
      constructor <;> rw [fderiv_squeezeBox hk.ne'] <;> ext i <;> fin_cases i <;> simp
    refine ⟨?_, 1 + ((z - 1) / k) ^ 2, by positivity, ?_⟩
    · rw [hφd, e1, hG0, hqz.1, hGd u hzS]
      simp only [Matrix.cons_val, zero_smul, neg_smul, one_smul, zero_sub,
        neg_neg, add_zero]
      exact hback _
    · rw [hφd, e1, hG0, hqz.2, hGd u hzS, hcd u hzS]
      simp only [Matrix.cons_val, zero_smul, sub_zero, add_zero]
      refine ((congrArg ((1 + ((z - 1) / k) ^ 2) • ·) ((map_smul _ _ _).trans
        (congrArg ((1 + ((z - 1) / k) ^ 2)⁻¹ • ·) (hback _)))).trans ?_).symm
      exact smul_inv_smul₀ (by positivity) _
  -- the orientation
  obtain ⟨R, hR, hRor⟩ : ∃ R : E3 ≃L[ℝ] E3, (R = ContinuousLinearEquiv.refl ℝ E3 ∨ R = flipMid) ∧
      IsOrientationPreserving (standardOrientation 3) o (φ₀ ∘ R) := by
    have hsm' : ∀ y, ContMDiffAt (𝓡 3) (𝓡 3) 1 φ₀ y := fun y => (hsm y).of_le (by simp)
    have hb' : ∀ y, Bijective (differential (𝓡 3) (𝓡 3) φ₀ y) := fun y =>
      bijective_differential (hloc y) (by simp)
    rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o) (hb' 0) with h | h
    · exact ⟨_, .inl rfl, fun y => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun y _ => hsm' y) (fun y _ => hb' y) (mem_univ 0) h (mem_univ y)⟩
    · refine ⟨flipMid, .inr rfl, fun y => ?_⟩
      have hy := PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun y _ => hsm' y) (fun y _ => hb' y) (mem_univ 0) h (mem_univ (flipMid y))
      refine PreservesOrientationAt.comp
        (preservesOrientationAt_neg_left_iff.2 hy) ?_
        ((hsm _).mdifferentiableAt (by simp)) flipMid.differentiableAt.mdifferentiableAt
      unfold PreservesOrientationAt
      rw [differential, mfderiv_eq_fderiv, flipMid.fderiv]
      refine (preservesOrientation_or_neg flipMid.bijective _ _).resolve_left fun h' => ?_
      have := (preservesOrientation_self_iff_det_pos _ _).1 h'
      erw [det_flipMid] at this
      linarith
  have hRfix : ∀ z : ℝ, R !₂[1, 0, z] = !₂[1, 0, z] ∧ R !₂[-1, 0, 0] = !₂[-1, 0, 0] ∧
      R !₂[0, 0, 1] = !₂[0, 0, 1] := fun z => by
    rcases hR with rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · refine ⟨?_, ?_, ?_⟩ <;> rw [flipMid_apply] <;> ext i <;> fin_cases i <;> simp
  have hRd : ∀ z a, differential (𝓡 3) (𝓡 3) (φ₀ ∘ R) !₂[1, 0, z] a =
      differential (𝓡 3) (𝓡 3) φ₀ !₂[1, 0, z] (R a) := fun z a => by
    rw [differential_comp ((hsm _).mdifferentiableAt (by simp))
      R.differentiableAt.mdifferentiableAt, (hRfix z).1]
    show differential (𝓡 3) (𝓡 3) φ₀ !₂[1, 0, z] (mfderiv (𝓡 3) (𝓡 3) R !₂[1, 0, z] a) = _
    rw [mfderiv_eq_fderiv, R.fderiv]
    rfl
  refine ⟨φ₀ ∘ R, fun z => t₀ + squeezeAt k z, fun x => ?_, hφinj.comp R.injective, hRor, ?_,
    fun x => ?_, fun a b h => by linarith [strictMono_squeezeAt hk h], ?_, ?_, fun z => ?_⟩
  · exact (R.toDiffeomorph.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := M) (hloc _)
  · rintro _ ⟨x, rfl⟩
    exact (hq _).2.1
  · show φ₀ (R x) ∈ T.image ↔ _
    rw [himg]
    rcases hR with rfl | rfl
    · rfl
    · simp [flipMid_apply]
  · exact continuous_const.add (continuous_const.mul
      (Real.continuous_arctan.comp ((continuous_id.sub continuous_const).div_const k)))
  · simp [squeezeAt]
  · obtain ⟨-, hzS, hzv⟩ := haxis z
    refine ⟨hSdom _ hzS, (congrArg φ₀ (hRfix z).1).trans hzv, ?_, ?_⟩
    · rw [hRd, (hRfix z).2.1]
      exact (hdata z).1
    · rw [hRd, (hRfix z).2.2]
      exact (hdata z).2

end EmbeddedRibbonGraph

end Canon

end
