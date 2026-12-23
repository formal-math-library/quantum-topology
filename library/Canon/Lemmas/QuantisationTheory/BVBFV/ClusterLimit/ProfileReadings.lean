/-
Pull-backs by the profiles of two heights, read in the coordinates at a seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairSmooth
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.BaseReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatPartsSum
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ProfiledLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.Change

/-!
# Pairs at profiled heights

A form on pairs and two values pulls back by the pair and the profiles of its two heights to a
form on pairs and widths.  Read in the coordinates at a seam it is the form at profiled linear
heights, where points on the seam are, and at absolute heights elsewhere; so where it is
continuous at the two absolute heights it has base parts.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.profilePair`: the map.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.exists_heightModel`: one height.
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasFlatParts_profileReading`

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Metric Function BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Products

variable {X E F G : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pairs of continuous families of linear maps are continuous. -/
theorem continuousOn_clmProd {f : X → E →L[ℝ] F} {g : X → E →L[ℝ] G} {U : Set X}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    ContinuousOn (fun x => (f x).prod (g x)) U :=
  (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn (hf.prodMk hg)

end Products

variable {n k m N q : ℕ} {P : PolarisedManifold (n + 1)} {seam Wn : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  {K : SeamCentring P seam Wn t c e s} {z : ConfigurationVector (n + 1) k m}

/-- A pair with the profiles of its two heights. -/
def profilePair (t : P.M → ℝ) (x : (P.M × P.M) × ℝ) : (P.M × P.M) × (ℝ × ℝ) :=
  (x.1, profile x.2 (t x.1.1), profile x.2 (t x.1.2))

variable (hW : IsSeamHeight P seam Wn t) (hz : z ∈ K.coords '' s)

include hW hz

/-- **One height in the coordinates.**  Near the configuration and at small widths its profile is
a continuous expression in the configuration and the profile of a linear height which vanishes on
the stratum, with the same velocities. -/
theorem SeamCentring.exists_heightModel (p : Fin k ⊕ Fin m)
    (hp : t ((extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm
      ((K.patch p).symm (patchPosition p z))) = 0 → K.base p ∈ seam) :
    ∃ (δ : ℝ) (ℓ : ConfigurationVector (n + 1) k m →L[ℝ] ℝ)
      (V : Set (ConfigurationVector (n + 1) k m))
      (T : ConfigurationVector (n + 1) k m × ℝ → ℝ)
      (T' : ConfigurationVector (n + 1) k m → ConfigurationVector (n + 1) k m × ℝ →L[ℝ] ℝ),
      0 < δ ∧ V ∈ 𝓝 z ∧
      (∀ x, stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
        (fun v => K.base (Sum.inl v)) z x = 0 → ℓ x = 0) ∧
      ContinuousOn T (K.coordsDomain ×ˢ univ) ∧ ContinuousOn T' K.coordsDomain ∧
      T (z, 0) = |t ((extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm
        ((K.patch p).symm (patchPosition p z)))| ∧
      ∀ w ∈ V ∩ K.coordsDomain, ∀ h ∈ Ioc 0 δ,
        profile h (t ((extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm
          ((K.patch p).symm (patchPosition p w)))) = T (w, profile h (ℓ w)) ∧
        ∃ L : Coord (n + 2) × ℝ →L[ℝ] ℝ,
          HasFDerivWithinAt
            (fun x : Coord (n + 2) × ℝ =>
              profile x.2 (t ((extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm x.1)))
            L (range (𝓡∂ (n + 2)) ×ˢ univ) ((K.patch p).symm (patchPosition p w), h) ∧
          ∀ u : ConfigurationVector (n + 1) k m × ℝ,
            L (fderiv ℝ (K.patch p).symm (patchPosition p w) (patchPosition p u.1), u.2) =
              T' w (u.1, profileVelocity h (ℓ w) u.2 (ℓ u.1)) := by
  classical
  set θ := extChartAt (𝓡∂ (n + 2)) (K.centre p)
  set ψ : ConfigurationVector (n + 1) k m → Coord (n + 2) :=
    fun w => (K.patch p).symm (patchPosition p w)
  set f : Coord (n + 2) → ℝ := t ∘ θ.symm
  set f' : Coord (n + 2) → Coord (n + 2) →L[ℝ] ℝ := fderivWithin ℝ f (range (𝓡∂ (n + 2)))
  set Dψ : ConfigurationVector (n + 1) k m → ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2) :=
    fun w => (fderiv ℝ (K.patch p).symm (patchPosition p w)).comp (patchPosition p)
  have hfs : ContDiffOn ℝ ∞ f θ.target :=
    (hW.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm _)).contDiffOn
  have hψc : ContinuousOn ψ K.coordsDomain := K.continuousOn_symm_patchPosition p
  have hψm : MapsTo ψ K.coordsDomain θ.target := fun w hw => (hw p).2
  have hgc : ContinuousOn (fun w => f (ψ w)) K.coordsDomain := hfs.continuousOn.comp hψc hψm
  have hfd : ∀ x ∈ θ.target, HasFDerivWithinAt f (f' x) (range (𝓡∂ (n + 2))) x := fun x hx =>
    (((hfs x hx).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin_of_mem hx)).hasFDerivWithinAt
  have hf'c : ContinuousOn f' θ.target :=
    (hfs.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target _) (by simp)).congr fun x hx =>
      fderivWithin_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem hx)
        ((𝓡∂ (n + 2)).uniqueDiffOn x (extChartAt_target_subset_range _ hx))
        ((hfs x hx).differentiableWithinAt (by simp))
  have hDψ : ContinuousOn Dψ K.coordsDomain := K.continuousOn_patchVelocity p
  have hzd := K.image_subset_coordsDomain hz
  rcases eq_or_ne (f (ψ z)) 0 with h0 | h0
  · have hb : K.base p ∈ seam := hp h0
    have hlin : ∀ y ∈ (K.patch p).target, f ((K.patch p).symm y) = coordsHeight n y := fun y hy =>
        by
      obtain ⟨-, -, h2⟩ := K.seam_patch p hb _ ((K.patch p).map_target hy)
      rw [(K.patch p).right_inv hy] at h2
      exact h2.symm
    refine ⟨1, (coordsHeight n).comp (patchPosition p), univ, Prod.snd,
      fun _ => ContinuousLinearMap.snd ℝ _ ℝ, one_pos, univ_mem, fun x hx => ?_,
      continuousOn_snd, continuousOn_const, ?_, fun w hw h hh => ⟨?_, ?_⟩⟩
    · rcases p with v | b
      · refine ((stratumRel_eq_zero_iff (coordsHeight_single n) x).1 hx).1 v (mem_seamSet.2 ?_)
        exact (hlin _ (hzd _).1).symm.trans h0
      · exact absurd hb (K.boundary_notMem b)
    · show (0 : ℝ) = |f (ψ z)|
      rw [h0, abs_zero]
    · show profile h (f (ψ w)) = profile h _
      rw [hlin _ (hw.2 p).1]
      rfl
    have hint : ψ w ∈ interior θ.target :=
      (K.seam_patch p hb _ ((K.patch p).map_target (hw.2 p).1)).1
    have hf : HasFDerivWithinAt f (f' (ψ w)) (range (𝓡∂ (n + 2))) (ψ w) := hfd _ (hψm hw.2)
    have hfx : HasFDerivWithinAt (fun x : Coord (n + 2) × ℝ => f x.1)
        ((f' (ψ w)).comp (ContinuousLinearMap.fst ℝ _ ℝ))
        (range (𝓡∂ (n + 2)) ×ˢ univ) (ψ w, h) :=
      hf.comp (ψ w, h) (f := Prod.fst) hasFDerivWithinAt_fst fun x hx => hx.1
    refine ⟨_, (hasFDerivAt_profile hh.1 (f (ψ w))).comp_hasFDerivWithinAt (ψ w, h)
      (f := fun x : Coord (n + 2) × ℝ => (x.2, f x.1))
      (hasFDerivWithinAt_snd.prodMk hfx),
      fun u => ?_⟩
    have hrange : range (𝓡∂ (n + 2)) ∈ 𝓝 (ψ w) :=
      mem_of_superset (mem_interior_iff_mem_nhds.1 hint) (extChartAt_target_subset_range _)
    have hder : HasFDerivAt (fun y => f ((K.patch p).symm y))
        ((f' (ψ w)).comp (fderiv ℝ (K.patch p).symm (patchPosition p w))) (patchPosition p w) :=
      (hf.hasFDerivAt hrange).comp (f := (K.patch p).symm) (patchPosition p w)
          (((K.isPatch p).contDiffOn_symm.contDiffAt
        ((K.patch p).open_target.mem_nhds (hw.2 p).1)).differentiableAt (by simp)).hasFDerivAt
    have heq := (hder.congr_of_eventuallyEq
      (eventually_of_mem ((K.patch p).open_target.mem_nhds (hw.2 p).1) fun y hy =>
        (hlin y hy).symm)).unique (coordsHeight n).hasFDerivAt
    have hfu : f' (ψ w) (fderiv ℝ (K.patch p).symm (patchPosition p w) (patchPosition p u.1)) =
        coordsHeight n (patchPosition p u.1) := DFunLike.congr_fun heq _
    simp [profileVelocity, hfu, hlin _ (hw.2 p).1, ψ]
  · set sgn : ℝ := if 0 < f (ψ z) then 1 else -1 with hsgn
    have hz0 : sgn * f (ψ z) = |f (ψ z)| := by
      rw [hsgn]
      split_ifs with hpos
      · rw [one_mul, abs_of_pos hpos]
      · rw [neg_one_mul, abs_of_nonpos (not_lt.1 hpos)]
    have hev : ∀ᶠ w in 𝓝[K.coordsDomain] z, |f (ψ z)| / 2 < sgn * f (ψ w) :=
      ((continuousWithinAt_const (b := sgn)).mul (hgc z hzd)).eventually_const_lt
        (show |f (ψ z)| / 2 < sgn * f (ψ z) by rw [hz0]; linarith [abs_pos.2 h0])
    obtain ⟨V, hV, hVd⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
    refine ⟨|f (ψ z)| / 2, 0, V, fun x => sgn * f (ψ x.1),
      fun w => (sgn • (f' (ψ w)).comp (Dψ w)).comp (ContinuousLinearMap.fst ℝ _ ℝ),
      half_pos (abs_pos.2 h0), hV, fun x _ => rfl,
      continuousOn_const.mul (hgc.comp (f := Prod.fst) continuousOn_fst fun x hx => hx.1),
      (((hf'c.comp hψc hψm).clm_comp hDψ).const_smul sgn).clm_comp continuousOn_const, hz0,
      fun w hw h hh => ?_⟩
    have hbig : h < sgn * f (ψ w) := hh.2.trans_lt (hVd hw)
    have hfix : ∀ a b : ℝ, 0 < a → a < sgn * b → profile a b = sgn * b := fun a b ha hab => by
      have h1 : |sgn| = 1 := by rw [hsgn]; split_ifs <;> simp
      have h2 : sgn * b = |b| := by
        rw [← abs_of_pos (ha.trans hab), abs_mul, h1, one_mul]
      rw [profile_of_le_abs ha (h2 ▸ hab.le), h2]
    refine ⟨hfix h _ hh.1 hbig, sgn • (f' (ψ w)).comp (ContinuousLinearMap.fst ℝ _ ℝ), ?_,
      fun u => rfl⟩
    have hlin : HasFDerivWithinAt (fun x : Coord (n + 2) × ℝ => sgn * f x.1)
        (sgn • (f' (ψ w)).comp (ContinuousLinearMap.fst ℝ _ ℝ))
        (range (𝓡∂ (n + 2)) ×ˢ univ) (ψ w, h) :=
      ((hfd _ (hψm hw.2)).comp (ψ w, h) (f := Prod.fst) hasFDerivWithinAt_fst
        fun x hx => hx.1).const_mul sgn
    refine hlin.congr_of_eventuallyEq ?_ (hfix h _ hh.1 hbig)
    have hc : ContinuousWithinAt (fun x : Coord (n + 2) × ℝ => sgn * f x.1 - x.2)
        (range (𝓡∂ (n + 2)) ×ˢ univ) (ψ w, h) :=
      hlin.continuousWithinAt.sub continuous_snd.continuousWithinAt
    filter_upwards [hc.eventually_const_lt (sub_pos.2 hbig),
      mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        (lt_mem_nhds hh.1))] with x hx hx2
    exact hfix _ _ hx2 (sub_pos.1 hx)

omit hW hz

/-- The profiles of two heights with the pair, in charts. -/
theorem formInChartB_pullback_profilePair (ht : ContMDiff (𝓡∂ (n + 2)) 𝓘(ℝ) ∞ t)
    (α : (x : (P.M × P.M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin q]→L[ℝ] ℝ)
    {x y : P.M} {a b : Coord (n + 2)} {h : ℝ} (hh : 0 < h)
    (ha : a ∈ (extChartAt (𝓡∂ (n + 2)) x).target) (hb : b ∈ (extChartAt (𝓡∂ (n + 2)) y).target)
    {La Lb : Coord (n + 2) × ℝ →L[ℝ] ℝ}
    (hLa : HasFDerivWithinAt
      (fun v : Coord (n + 2) × ℝ => profile v.2 (t ((extChartAt (𝓡∂ (n + 2)) x).symm v.1))) La
      (range (𝓡∂ (n + 2)) ×ˢ univ) (a, h))
    (hLb : HasFDerivWithinAt
      (fun v : Coord (n + 2) × ℝ => profile v.2 (t ((extChartAt (𝓡∂ (n + 2)) y).symm v.1))) Lb
      (range (𝓡∂ (n + 2)) ×ˢ univ) (b, h))
    (u : Fin q → (Coord (n + 2) × Coord (n + 2)) × ℝ) :
    Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ((x, y), (0 : ℝ))
        (Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
          (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) (profilePair t) α) ((a, b), h) u =
      Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
        ((x, y), ((0, 0) : ℝ × ℝ)) α
        ((a, b), profile h (t ((extChartAt (𝓡∂ (n + 2)) x).symm a)),
          profile h (t ((extChartAt (𝓡∂ (n + 2)) y).symm b)))
        fun i => ((u i).1, La ((u i).1.1, (u i).2), Lb ((u i).1.2, (u i).2)) := by
  set F := extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) ((x, y), ((0, 0) : ℝ × ℝ))
      ∘ profilePair t ∘
    (extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ((x, y), (0 : ℝ))).symm
  let g : (Coord (n + 2) × Coord (n + 2)) × ℝ → (Coord (n + 2) × Coord (n + 2)) × (ℝ × ℝ) :=
    fun v => (v.1, profile v.2 (t ((extChartAt (𝓡∂ (n + 2)) x).symm v.1.1)),
      profile v.2 (t ((extChartAt (𝓡∂ (n + 2)) y).symm v.1.2)))
  have htar : ((a, b), h) ∈ (extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((x, y), (0 : ℝ))).target := by
    simp only [extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
      PartialEquiv.refl_target, mem_prod, mem_univ, and_true]
    exact ⟨ha, hb⟩
  have hFg : EqOn F g (extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((x, y), (0 : ℝ))).target := fun v hv => by
    simp only [extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
      PartialEquiv.refl_target, mem_prod, mem_univ, and_true] at hv
    simp only [F, g, profilePair, comp_apply, extChartAt_prod, PartialEquiv.prod_coe,
      PartialEquiv.prod_coe_symm, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id_eq]
    rw [(extChartAt (𝓡∂ (n + 2)) x).right_inv hv.1, (extChartAt (𝓡∂ (n + 2)) y).right_inv hv.2]
  have hfz : profilePair t ((extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((x, y), (0 : ℝ))).symm ((a, b), h)) ∈
      (extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
          ((x, y), ((0, 0) : ℝ × ℝ))).source := by
    simp only [profilePair, extChartAt_prod, PartialEquiv.prod_source,
      PartialEquiv.prod_coe_symm, mem_prod]
    exact ⟨⟨(extChartAt (𝓡∂ (n + 2)) x).map_target ha, (extChartAt (𝓡∂ (n + 2)) y).map_target hb⟩,
      by simp [chartAt_self_eq]⟩
  have hmd : MDifferentiableAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) (profilePair t)
      ((extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ((x, y), (0 : ℝ))).symm
        ((a, b), h)) := by
    set p := (extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ((x, y), (0 : ℝ))).symm
        ((a, b), h)
    have hp : 0 < p.2 := by
      show 0 < h
      exact hh
    have hpr : ∀ (π : (P.M × P.M) × ℝ → P.M),
        MDifferentiableAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) (𝓡∂ (n + 2)) π p →
            MDifferentiableAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) 𝓘(ℝ)
            (fun v => profile v.2 (t (π v))) p :=
      fun π hπ => (hasFDerivAt_profile hp (t (π p))).differentiableAt.comp_mdifferentiableAt
        (f := fun v : (P.M × P.M) × ℝ => (v.2, t (π v)))
        (mdifferentiableAt_snd.prodMk_space ((ht.mdifferentiableAt (by simp)).comp p hπ))
    exact mdifferentiableAt_fst.prodMk
      ((hpr _ (mdifferentiableAt_fst.comp p mdifferentiableAt_fst)).prodMk_space
        (hpr _ (mdifferentiableAt_snd.comp p mdifferentiableAt_fst)))
  have hrange : range (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) =
      (range (𝓡∂ (n + 2)) ×ˢ range (𝓡∂ (n + 2))) ×ˢ (univ : Set ℝ) := by
    simp only [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id]
  set fl : (Coord (n + 2) × Coord (n + 2)) × ℝ →L[ℝ] Coord (n + 2) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  set sl : (Coord (n + 2) × Coord (n + 2)) × ℝ →L[ℝ] Coord (n + 2) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  have hg : HasFDerivWithinAt g
      ((ContinuousLinearMap.fst ℝ _ ℝ).prod
        ((La.comp (fl.prod (ContinuousLinearMap.snd ℝ _ ℝ))).prod
          (Lb.comp (sl.prod (ContinuousLinearMap.snd ℝ _ ℝ)))))
              (range (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))) ((a, b), h) := by
    rw [hrange]
    exact hasFDerivWithinAt_fst.prodMk
      ((hLa.comp ((a, b), h) (f := fl.prod (ContinuousLinearMap.snd ℝ _ ℝ))
        (fl.prod (ContinuousLinearMap.snd ℝ _ ℝ)).hasFDerivWithinAt
        fun v hv => ⟨hv.1.1, hv.2⟩).prodMk
      (hLb.comp ((a, b), h) (f := sl.prod (ContinuousLinearMap.snd ℝ _ ℝ))
        (sl.prod (ContinuousLinearMap.snd ℝ _ ℝ)).hasFDerivWithinAt
        fun v hv => ⟨hv.1.2, hv.2⟩))
  have hev : F =ᶠ[𝓝[range (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))] ((a, b), h)] g :=
    eventually_of_mem (extChartAt_target_mem_nhdsWithin_of_mem htar) hFg
  have huniq : UniqueDiffWithinAt ℝ (range (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))) ((a, b), h)
      :=
    (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)).uniqueDiffOn _
        (extChartAt_target_subset_range _ htar)
  rw [formInChartB_pullback_apply_eq htar hfz hmd α, hev.fderivWithin_eq (hFg htar),
    hg.fderivWithin huniq, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  show Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) _ α (F ((a, b), h))
      _ = _
  rw [hFg htar]
  rfl

variable {A : ConfigurationVector (n + 1) k m → Fin k → Coord (n + 2) →L[ℝ] Coord N}
  {M : ConfigurationVector (n + 1) k m → Fin k →
    ConfigurationVector (n + 1) k m →L[ℝ] NormalMotions n N}
  {Sh : ConfigurationVector (n + 1) k m → Fin k →
    Coord (n + 2) →L[ℝ] ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2)}
  {ends : Fin k × Fin k}

include hW hz in
/-- **A pull-back by profiled heights has flat parts** at a configuration where the form is
continuous at the two absolute heights; a point whose height vanishes is at a place on the
seam. -/
theorem SeamCentring.hasFlatParts_profileReading (hs : IsCompact s)
    {α : (x : (P.M × P.M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (p p' : Fin k ⊕ Fin m)
    (hp : t ((extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm
      ((K.patch p).symm (patchPosition p z))) = 0 → K.base p ∈ seam)
    (hp' : t ((extChartAt (𝓡∂ (n + 2)) (K.centre p')).symm
      ((K.patch p').symm (patchPosition p' z))) = 0 → K.base p' ∈ seam)
    {O : Set ((Coord (n + 2) × Coord (n + 2)) × (ℝ × ℝ))}
    (hO : O ∈ 𝓝 (((K.patch p).symm (patchPosition p z), (K.patch p').symm (patchPosition p' z)),
      |t ((extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm ((K.patch p).symm (patchPosition p z)))|,
      |t ((extChartAt (𝓡∂ (n + 2)) (K.centre p')).symm
        ((K.patch p').symm (patchPosition p' z)))|))
    (hα : ContinuousOn (Manifold.formInChartB
        (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
        ((K.centre p, K.centre p'), ((0, 0) : ℝ × ℝ)) α)
      (O ∩ ((extChartAt (𝓡∂ (n + 2)) (K.centre p)).target ×ˢ
        (extChartAt (𝓡∂ (n + 2)) (K.centre p')).target) ×ˢ univ)) :
    ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      A M Sh ends (K.pairReading (Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) (profilePair t) α) p p') := by
  classical
  obtain ⟨δ₁, ℓ₁, V₁, T₁, T₁', hδ₁, hV₁, hv₁, hT₁, hT₁', hz₁, hm₁⟩ :=
    K.exists_heightModel hW hz p hp
  obtain ⟨δ₂, ℓ₂, V₂, T₂, T₂', hδ₂, hV₂, hv₂, hT₂, hT₂', hz₂, hm₂⟩ :=
    K.exists_heightModel hW hz p' hp'
  set ψ : Fin k ⊕ Fin m → ConfigurationVector (n + 1) k m → Coord (n + 2) :=
    fun p w => (K.patch p).symm (patchPosition p w)
  set Φ : ConfigurationVector (n + 1) k m × (Fin 2 → ℝ) →
      (Coord (n + 2) × Coord (n + 2)) × (ℝ × ℝ) :=
    fun x => ((ψ p x.1, ψ p' x.1), T₁ (x.1, x.2 0), T₂ (x.1, x.2 1))
  have hfst : MapsTo Prod.fst (K.coordsDomain ×ˢ (univ : Set (Fin 2 → ℝ))) K.coordsDomain :=
    fun x hx => hx.1
  have hΦ : ContinuousOn Φ (K.coordsDomain ×ˢ univ) :=
    (((K.continuousOn_symm_patchPosition p).comp continuousOn_fst hfst).prodMk
      ((K.continuousOn_symm_patchPosition p').comp continuousOn_fst hfst)).prodMk
      ((hT₁.comp (continuousOn_fst.prodMk ((continuous_apply 0).comp continuous_snd).continuousOn)
        fun x hx => ⟨hx.1, mem_univ _⟩).prodMk
      (hT₂.comp (continuousOn_fst.prodMk ((continuous_apply 1).comp continuous_snd).continuousOn)
        fun x hx => ⟨hx.1, mem_univ _⟩))
  have hΦz : Φ (z, 0) = ((ψ p z, ψ p' z),
      |t ((extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm (ψ p z))|,
      |t ((extChartAt (𝓡∂ (n + 2)) (K.centre p')).symm (ψ p' z))|) :=
    Prod.ext rfl (Prod.ext hz₁ hz₂)
  obtain ⟨G, hG, hGd⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((hΦ (z, 0) ⟨K.image_subset_coordsDomain hz, mem_univ _⟩).preimage_mem_nhdsWithin
      (hΦz ▸ hO))
  obtain ⟨V, hV, B, hB, hVB⟩ := mem_nhds_prod_iff.1 hG
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB
  obtain ⟨S, hS, hSc, C, ρ, hρ, -, hCsub, hmove⟩ :=
    K.exists_compact_moves hW hs hz (inter_mem hV (inter_mem hV₁ hV₂))
  set L : ConfigurationVector (n + 1) k m → ConfigurationVector (n + 1) k m × (Fin 2 → ℝ) →L[ℝ]
      (Coord (n + 2) × Coord (n + 2)) × (ℝ × ℝ) := fun w =>
    ((((fderiv ℝ (K.patch p).symm (patchPosition p w)).comp (patchPosition p)).prod
      ((fderiv ℝ (K.patch p').symm (patchPosition p' w)).comp (patchPosition p'))).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod
      (((T₁' w).comp ((ContinuousLinearMap.fst ℝ _ _).prod
          ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)))).prod
        ((T₂' w).comp ((ContinuousLinearMap.fst ℝ _ _).prod
          ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _)))))
  have hL : ContinuousOn L K.coordsDomain :=
    continuousOn_clmProd
      ((continuousOn_clmProd (K.continuousOn_patchVelocity p)
        (K.continuousOn_patchVelocity p')).clm_comp continuousOn_const)
      (continuousOn_clmProd (hT₁'.clm_comp continuousOn_const)
        (hT₂'.clm_comp continuousOn_const))
  set F : ConfigurationVector (n + 1) k m × (Fin 2 → ℝ) →
      (ConfigurationVector (n + 1) k m × (Fin 2 → ℝ)) [⋀^Fin q]→L[ℝ] ℝ := fun x =>
    (Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
      ((K.centre p, K.centre p'), ((0, 0) : ℝ × ℝ)) α (Φ x)).compContinuousLinearMap (L x.1)
  set U := (V ∩ K.coordsDomain) ×ˢ ball (0 : Fin 2 → ℝ) ε
  have hU : U ⊆ K.coordsDomain ×ˢ univ := fun x hx => ⟨hx.1.2, mem_univ _⟩
  have hF : ContinuousOn F U :=
    (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp_continuousOn
      (hL.comp continuousOn_fst fun x hx => hx.1.2)).clm_apply
      (hα.comp (hΦ.mono hU) fun x hx =>
        ⟨hGd ⟨hVB ⟨hx.1.1, hεB hx.2⟩, hU hx⟩, ⟨(hx.1.2 p).2, (hx.1.2 p').2⟩, mem_univ _⟩)
  have hparts : HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      A M Sh ends (profiledFamily ![ℓ₁, ℓ₂] F) :=
    hasFlatParts_profiledFamily (coordsHeight_single n) hSc
      (Fin.forall_fin_two.2 ⟨hv₁, hv₂⟩) hF (lt_min hρ (half_pos hε)) fun x hx _ y hy hyρ τ hτ =>
        ⟨⟨(hCsub (hmove x hx y hy (hyρ.trans (min_le_left _ _)))).1.1,
          (hCsub (hmove x hx y hy (hyρ.trans (min_le_left _ _)))).2⟩,
        mem_ball_zero_iff.2 ((hτ.trans (min_le_right _ _)).trans_lt (half_lt_self hε))⟩
  refine ⟨S, hS, hparts.congr (lt_min hρ (lt_min hδ₁ hδ₂)) fun w hw hw1 σ hσ r hr => ?_⟩
  set R := stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
    (fun v => K.base (Sum.inl v)) z
  have hmem : radiusScale R r w ∈ C := by
    rw [radiusScale_apply]
    refine hmove _ hw _ (by rw [map_smul, stratumRel_stratumRel (coordsHeight_single n)]) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le hw1).trans (hr.2.trans (min_le_left _ _))
  set w' := radiusScale R r w
  obtain ⟨⟨-, hw₁, hw₂⟩, hwd⟩ := hCsub hmem
  have hrσ : r * σ ≤ min δ₁ δ₂ :=
    ((mul_le_of_le_one_right hr.1.le hσ.2).trans hr.2).trans (min_le_right _ _)
  have hh : 0 < r * σ := mul_pos hr.1 hσ.1
  obtain ⟨ht₁, La, hLa, hLau⟩ :=
    hm₁ w' ⟨hw₁, hwd⟩ (r * σ) ⟨hh, hrσ.trans (min_le_left _ _)⟩
  obtain ⟨ht₂, Lb, hLb, hLbu⟩ :=
    hm₂ w' ⟨hw₂, hwd⟩ (r * σ) ⟨hh, hrσ.trans (min_le_right _ _)⟩
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [profiledFamily_apply, SeamCentring.pairReading,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine (formInChartB_pullback_profilePair hW.contMDiff α hh (hwd p).2 (hwd p').2 hLa hLb
    _).trans ?_
  simp only [F, Φ, ψ, ContinuousAlternatingMap.compContinuousLinearMap_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← ht₁, ← ht₂]
  refine congrArg _ (funext fun i => ?_)
  exact Prod.ext rfl (Prod.ext (hLau (u i)) (hLbu (u i)))

omit hW hz in
/-- Where the width is positive, pulling back by the family of image differences at the logarithm
of the width is pulling back by the pair of profiled heights. -/
theorem familyPullback_log_eq {es : P.M → Coord N} {ν : Coord N}
    (hes : ContMDiff (𝓡∂ (n + 2)) 𝓘(ℝ, Coord N) ∞ es) (ht : ContMDiff (𝓡∂ (n + 2)) 𝓘(ℝ) ∞ t)
    (β : (z : P.M × Coord N) →
      TangentSpace ((𝓡∂ (n + 2)).prod 𝓘(ℝ, Coord N)) z [⋀^Fin q]→L[ℝ] ℝ)
    {x : (P.M × P.M) × ℝ} (hx : 0 < x.2) :
    Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        (fun x : (P.M × P.M) × ℝ => (x.1, Real.log x.2)) (familyPullback es t ν β) x =
      Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) (profilePair t)
        (Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
          ((𝓡∂ (n + 2)).prod 𝓘(ℝ, Coord N))
          (fun y : (P.M × P.M) × (ℝ × ℝ) =>
            (y.1.2, es y.1.1 - es y.1.2 + (y.2.1 + y.2.2) • ν)) β) x := by
  have hex : ContDiff ℝ ∞ fun p : ℝ × ℝ => profile (Real.exp p.1) p.2 :=
    (Real.contDiff_exp.comp contDiff_fst).mul (contDiff_unitProfile.comp
      (contDiff_snd.div (Real.contDiff_exp.comp contDiff_fst) fun p => Real.exp_ne_zero _))
  set lg : (P.M × P.M) × ℝ → (P.M × P.M) × ℝ := fun x => (x.1, Real.log x.2)
  set Ψ : (P.M × P.M) × (ℝ × ℝ) → P.M × Coord N :=
    fun y => (y.1.2, es y.1.1 - es y.1.2 + (y.2.1 + y.2.2) • ν)
  have hπ : ∀ π : P.M × P.M → P.M, ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (𝓡∂ (n + 2)) ∞ π →
      ContMDiff (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) (𝓡∂ (n + 2)) ∞ fun v : (P.M × P.M) × ℝ
          => π v.1 := fun π h =>
    h.comp contMDiff_fst
  have hfam : ContMDiff (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((𝓡∂ (n + 2)).prod 𝓘(ℝ, Coord N)) ∞ (familyMap es t ν) := by
    have hp : ∀ (ν' : Coord N) {π : P.M × P.M → P.M},
        ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (𝓡∂ (n + 2)) ∞ π →
        ContMDiff (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) 𝓘(ℝ, Coord N) ∞
          fun v : (P.M × P.M) × ℝ => profileMap es t ν' (Real.exp v.2) (π v.1) := fun ν' π h =>
      (hes.comp (hπ π h)).add ((hex.contMDiff.comp
        (contMDiff_snd.prodMk_space (ht.comp (hπ π h)))).smul contMDiff_const)
    exact (hπ _ contMDiff_snd).prodMk ((hp ν contMDiff_fst).sub (hp (-ν) contMDiff_snd))
  have hΨ : ContMDiff (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
      ((𝓡∂ (n + 2)).prod 𝓘(ℝ, Coord N)) ∞ Ψ :=
    (contMDiff_snd.comp contMDiff_fst).prodMk
      (((hes.comp (contMDiff_fst.comp contMDiff_fst)).sub
        (hes.comp (contMDiff_snd.comp contMDiff_fst))).add
          (((contDiff_fst.add contDiff_snd).smul contDiff_const).contMDiff.comp contMDiff_snd))
  have hlg : MDifferentiableAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) lg x :=
    mdifferentiableAt_fst.prodMk
      ((Real.differentiableAt_log hx.ne').comp_mdifferentiableAt (f := Prod.snd)
        mdifferentiableAt_snd)
  have hpp : MDifferentiableAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) (profilePair t) x :=
    mdifferentiableAt_fst.prodMk
      ((((hasFDerivAt_profile hx (t x.1.1)).differentiableAt.comp_mdifferentiableAt
          (f := fun v : (P.M × P.M) × ℝ => (v.2, t v.1.1))
          (mdifferentiableAt_snd.prodMk_space
            ((ht.comp (hπ _ contMDiff_fst)).mdifferentiableAt (by simp)))).prodMk_space
        ((hasFDerivAt_profile hx (t x.1.2)).differentiableAt.comp_mdifferentiableAt
          (f := fun v : (P.M × P.M) × ℝ => (v.2, t v.1.2))
          (mdifferentiableAt_snd.prodMk_space
            ((ht.comp (hπ _ contMDiff_snd)).mdifferentiableAt (by simp))))))
  have hev : familyMap es t ν ∘ lg =ᶠ[𝓝 x] Ψ ∘ profilePair t := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (lt_mem_nhds hx)]
      with y (hy : 0 < y.2)
    simp only [comp_apply, lg, familyMap, FieldTheoryResults.BVBFV.mapDifference, profileMap, profilePair, Ψ,
      Real.exp_log hy]
    exact Prod.ext rfl (by module)
  have h1 := mfderiv_comp x ((hfam _).mdifferentiableAt (by simp)) hlg
  have h2 := mfderiv_comp x ((hΨ _).mdifferentiableAt (by simp)) hpp
  have h3 := hev.mfderiv_eq (I := (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)))
      (I' := ((𝓡∂ (n + 2)).prod 𝓘(ℝ, Coord N)))
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [familyPullback, Manifold.pullback_apply]
  refine (congrArg (β _) (funext fun i => (DFunLike.congr_fun h1 (v i)).symm)).trans
    (Eq.trans ?_ (congrArg (β _) (funext fun i => DFunLike.congr_fun h2 (v i))))
  rw [h3]
  exact congrArg (fun p => β p fun i => mfderiv (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((𝓡∂ (n + 2)).prod 𝓘(ℝ, Coord N)) (Ψ ∘ profilePair t) x (v i)) hev.eq_of_nhds

end QuantisationTheory.BVBFV.ClusterLimit

end
