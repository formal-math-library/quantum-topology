/-
Squashed leaves read in the coordinates at a seam.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Periods
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.BaseReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.PairFamilies
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StrataBase
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashLeaf

/-!
# Squashed leaves at a seam

A leaf near a seam is the pull-back, by its foot and height, of a form regular along the strata of
less than half the orders.  Squashed with a width it is read at a point of the seam as a squashed
reading, whose limit is a base part; at a point off the seam it does not see small widths.  So
squashed leaves have seam families.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.IsHalfRegularLeaf`: the hypothesis on the leaf.
* `QuantisationTheory.BVBFV.ClusterLimit.squashedWidthForm`: the squashed leaves with their width.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.pointReading_squashedWidthForm`
* `QuantisationTheory.BVBFV.ClusterLimit.hasSeamFamily_squashedLeaf`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Leaves

variable {n q : ℕ} {Sm : Type} [TopologicalSpace Sm]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Sm]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {sm : Sm → M} {V : Set M} {B : Sm × ℝ → M} {p : M → Sm} {t : M → ℝ} {δ : ℝ}

/-- Near each point of the seam the leaf is the pull-back by the foot and the height of a form
regular along the strata, of less than half the orders. -/
def IsHalfRegularLeaf (V : Set M) (p : M → Sm) (t : M → ℝ)
    (R : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ s₀ : Sm, ∃ (d : ℕ) (φ : Sm → EuclideanSpace ℝ (Fin d)) (O : Set Sm)
    (U : Set (EuclideanSpace ℝ (Fin d))) (δ' : ℝ)
    (F : EuclideanSpace ℝ (Fin d) × (Unit → ℝ) →
      (EuclideanSpace ℝ (Fin d) × (Unit → ℝ)) [⋀^Fin q]→L[ℝ] ℝ),
    IsOpen O ∧ s₀ ∈ O ∧ 0 < δ' ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ φ O ∧
      MapsTo φ O U ∧ IsStrataRegular (finBasis ℝ (EuclideanSpace ℝ (Fin d))) U F ∧
      (∀ (T : Finset Unit) (c : T → Bool)
        (w : Fin q → Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) ⊕ T), ∃ k : T → ℝ,
        (∀ j, k j < normalCount w j / 2) ∧ HasOrder U 0 k fun z => strataPart T c F z fun l =>
          heightVector (finBasis ℝ (EuclideanSpace ℝ (Fin d))) (w l)) ∧
      ∀ y ∈ V ∩ p ⁻¹' O, |t y| < δ' → R y = Manifold.pullback (𝓡∂ (n + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (Unit → ℝ)) (fun y => (φ (p y), fun _ : Unit => t y)) F y

variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [CompactSpace Sm] [T2Space M]
  (hC : IsSeamCollar (k := n) sm V B p t δ)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hC in
/-- Off the seam small squashings are the identity, locally uniformly. -/
theorem exists_seamSquash_eq_self {x : M} (hx : x ∉ range sm) :
    ∃ (O : Set M) (δ' : ℝ), IsOpen O ∧ x ∈ O ∧ O ⊆ (range sm)ᶜ ∧ 0 < δ' ∧
      ∀ y ∈ O, ∀ h ∈ Ioo 0 δ', seamSquash V B p t h y = y := by
  obtain ⟨hK, hKV, hsK, hfix⟩ := hC.middle_properties
  by_cases hV : x ∈ V
  · have ht : t x ≠ 0 := fun h0 => hx ⟨p x, by
      rw [← hC.param_zero, ← h0]
      exact (hC.param_inverse x hV).2⟩
    refine ⟨V ∩ {y | |t x| / 2 < |t y|}, |t x| / 2,
      hC.isOpen.inter (isOpen_lt continuous_const hC.contMDiff_height.continuous.abs),
      ⟨hV, half_lt_self (abs_pos.2 ht)⟩, ?_, half_pos (abs_pos.2 ht), fun y hy h hh => ?_⟩
    · rintro y ⟨-, hy⟩ ⟨s, rfl⟩
      have h0 : t (sm s) = 0 := by
        rw [← hC.param_zero]
        exact (hC.param_mem (s, 0) ⟨mem_univ _, neg_neg_of_pos hC.pos, hC.pos⟩).2.2
      rw [mem_ofPred_eq, h0, abs_zero] at hy
      linarith [abs_nonneg (t x)]
    · exact seamSquash_of_le_abs hC.param_inverse hh.1 (hh.2.le.trans (le_of_lt hy.2))
  · refine ⟨_, δ / 8, hK.isOpen_compl, fun h => hV (hKV h), compl_subset_compl.2 hsK,
      div_pos hC.pos (by norm_num), fun y hy h hh => hfix h hh y hy⟩

end Leaves

variable {n k m N q : ℕ} {P : PolarisedManifold (n + 1)} {Sm : Type} [TopologicalSpace Sm]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Sm]
  {sm : Sm → P.M} {V : Set P.M} {B : Sm × ℝ → P.M} {pr : P.M → Sm} {δ : ℝ}
  {seam Wn : Set P.M} {t : P.M → ℝ} {c : Fin k → P.M} {e : Fin m → P.N}
  {s : Set (ConfigurationVector (n + 1) k m)} {K : SeamCentring P seam Wn t c e s}
  {z : ConfigurationVector (n + 1) k m}

/-- The squashed leaves with the width as last variable. -/
def squashedWidthForm (V : Set P.M) (B : Sm × ℝ → P.M) (pr : P.M → Sm) (t : P.M → ℝ)
    (R : (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ) :
    (x : P.M × ℝ) → TangentSpace ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ :=
  Manifold.pullback ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (𝓡∂ (n + 2))
    (fun x : P.M × ℝ => seamSquash V B pr t x.2 x.1) R

variable [CompactSpace Sm] (hC : IsSeamCollar (k := n + 1) sm V B pr t δ)
  {R : (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ}

include hC

/-- The squashing is smooth in point and width. -/
theorem contMDiffAt_squash {x : P.M × ℝ} (hx : x.2 ∈ Ioo 0 (δ / 8)) :
    ContMDiffAt ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (𝓡∂ (n + 2)) ∞
      (fun x : P.M × ℝ => seamSquash V B pr t x.2 x.1) x :=
  ((contMDiffOn_seamSquash hC.param_inverse hC.isOpen hC.contMDiffOn_param hC.param_mem
    hC.contMDiffOn_retraction hC.contMDiff_height).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (x.2, x.1) ∈ Ioo 0 (δ / 8) ×ˢ univ from
        ⟨hx, trivial⟩))).comp (f := fun x : P.M × ℝ => (x.2, x.1)) x
    (contMDiffAt_snd.prodMk contMDiffAt_fst)

/-- The slices at small widths are the squashed leaves. -/
theorem eventually_pullback_squash_eq :
    ∀ᶠ h in 𝓝[>] 0, Manifold.pullback (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) (seamSquash V B pr t h) R =
      Manifold.pullback (𝓡∂ (n + 2)) ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (fun y : P.M => (y, h))
        (squashedWidthForm V B pr t R) := by
  filter_upwards [Ioo_mem_nhdsGT (div_pos hC.pos (by norm_num : (0 : ℝ) < 8))] with h hh
  funext y
  exact Manifold.BoundaryKernel.pullback_comp_apply
    (f := fun y : P.M => (y, h)) (g := fun x : P.M × ℝ => seamSquash V B pr t x.2 x.1)
    ((contMDiffAt_squash hC (x := (y, h)) hh).mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const) R

variable {A : ConfigurationVector (n + 1) k m → Fin k → Coord (n + 2) →L[ℝ] Coord N}
  {M : ConfigurationVector (n + 1) k m → Fin k →
    ConfigurationVector (n + 1) k m →L[ℝ] NormalMotions n N}
  {Sh : ConfigurationVector (n + 1) k m → Fin k →
    Coord (n + 2) →L[ℝ] ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2)}
  {ends : Fin k × Fin k}

/-- **At a point off the seam** the squashed leaf does not see small widths. -/
theorem hasFlatParts_squashedWidthForm_off (hW : IsSeamHeight P seam Wn t) (hs : IsCompact s)
    (hz : z ∈ K.coords '' s)
    (hR : Manifold.IsSmoothFormOn (𝓡∂ (n + 2)) (range sm)ᶜ R) (p : Fin k ⊕ Fin m)
    (hp : (extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm
      ((K.patch p).symm (patchPosition p z)) ∉ range sm) :
    ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      A M Sh ends (K.pointReading (squashedWidthForm V B pr t R) p) := by
  obtain ⟨O, δ', hO, hxO, hOc, hδ', hid⟩ := exists_seamSquash_eq_self hC hp
  set θ := extChartAt (𝓡∂ (n + 2)) (K.centre p)
  set ψ : ConfigurationVector (n + 1) k m → Coord (n + 2) :=
    fun w => (K.patch p).symm (patchPosition p w)
  have hzd := K.image_subset_coordsDomain hz
  obtain ⟨G, hG, hGO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((continuousOn_extChartAt_symm (K.centre p) _ (hzd p).2).preimage_mem_nhdsWithin
      (hO.mem_nhds hxO))
  have hψ : ψ ⁻¹' G ∈ 𝓝 z :=
    (((K.patch p).continuousAt_symm (hzd p).1).comp
      (patchPosition p).continuous.continuousAt).preimage_mem_nhds hG
  obtain ⟨S, hS, hSc, C, ρ, hρ, -, hCsub, hmove⟩ := K.exists_compact_moves hW hs hz hψ
  have hsymm : ∀ (x : Coord (n + 2)) (h : ℝ),
      (extChartAt ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (K.centre p, (0 : ℝ))).symm (x, h) =
        (θ.symm x, h) := fun x h => by
    rw [extChartAt_prod, PartialEquiv.prod_coe_symm]
    simp [chartAt_self_eq, θ]
  have hfix : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (O ×ˢ (univ : Set ℝ))
      (Manifold.pullback ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (𝓡∂ (n + 2)) Prod.fst R) :=
    hR.pullback (hO.prod isOpen_univ) (fun x _ => contMDiffAt_fst) fun x hx => hOc hx.1
  obtain ⟨S', hS', hparts⟩ := K.hasFlatParts_pointReading_of_continuousOn hW hs hz
    (σ := Manifold.pullback ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (𝓡∂ (n + 2)) Prod.fst R)
    (A := A) (M := M) (Sh := Sh) (ends := ends) p hG one_pos fun v hv => by
      have htar : v ∈ (extChartAt ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (K.centre p, (0 : ℝ))).target := by
        simp only [extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
          PartialEquiv.refl_target, mem_prod, mem_univ, and_true]
        exact hv.1.2
      refine ((Manifold.contDiffWithinAt_formInChart _ htar (hfix _ ?_)).continuousWithinAt).mono
        fun w hw => extChartAt_target_subset_range (K.centre p, (0 : ℝ)) ?_
      · rw [show v = (v.1, v.2) from rfl, hsymm]
        exact ⟨hGO hv.1, mem_univ _⟩
      · simp only [extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
          PartialEquiv.refl_target, mem_prod, mem_univ, and_true]
        exact hw.1.2
  refine ⟨S ∩ S', inter_mem hS hS', ((hparts.mono (inter_subset_inter_left _
    inter_subset_right)).congr (lt_min hρ (half_pos hδ')) fun w hw hw1 σ hσ r hr => ?_)⟩
  set Rz := stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
    (fun v => K.base (Sum.inl v)) z
  have hmem : radiusScale Rz r w ∈ C := by
    rw [radiusScale_apply]
    refine hmove _ ⟨hw.1.1, hw.2⟩ _
      (by rw [map_smul, stratumRel_stratumRel (coordsHeight_single n)]) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le hw1).trans (hr.2.trans (min_le_left _ _))
  obtain ⟨hwG, hwd⟩ := hCsub hmem
  have hh : r * σ ∈ Ioo 0 δ' := ⟨mul_pos hr.1 hσ.1,
    ((mul_le_of_le_one_right hr.1.le hσ.2).trans (hr.2.trans (min_le_right _ _))).trans_lt
      (half_lt_self hδ')⟩
  have hy : θ.symm (ψ (radiusScale Rz r w)) ∈ O := hGO ⟨hwG, (hwd p).2⟩
  have hev : (fun x : P.M × ℝ => seamSquash V B pr t x.2 x.1)
      =ᶠ[𝓝 (θ.symm (ψ (radiusScale Rz r w)), r * σ)] Prod.fst :=
    eventually_of_mem ((hO.prod isOpen_Ioo).mem_nhds (⟨hy, hh⟩ : (_, _) ∈ O ×ˢ Ioo 0 δ'))
      fun x hx => hid _ hx.1 _ hx.2
  refine congrArg (fun f : _ [⋀^Fin q]→L[ℝ] ℝ => f.compContinuousLinearMap _) ?_
  unfold Manifold.formInChartB
  rw [hsymm]
  refine congrArg (fun f => ContinuousAlternatingMap.compContinuousLinearMap f _) ?_
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [squashedWidthForm, Manifold.pullback_apply, Manifold.pullback_apply, hev.mfderiv_eq]
  exact congrArg (fun y => R y fun i => mfderiv ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (𝓡∂ (n + 2)) Prod.fst
    (θ.symm (ψ (radiusScale Rz r w)), r * σ) (u i)) hev.eq_of_nhds

/-- **At a point of the seam** the squashed leaf is the squashed reading in the coordinates. -/
theorem pointReading_squashedWidthForm {v : Fin k} (hb : K.base (Sum.inl v) ∈ seam) {d : ℕ}
    {φ : Sm → EuclideanSpace ℝ (Fin d)} {O : Set Sm} {δ' : ℝ}
    {F : EuclideanSpace ℝ (Fin d) × (Unit → ℝ) →
      (EuclideanSpace ℝ (Fin d) × (Unit → ℝ)) [⋀^Fin q]→L[ℝ] ℝ}
    (hO : IsOpen O) (hφ : ContMDiffOn (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ φ O)
    (hread : ∀ y ∈ V ∩ pr ⁻¹' O, |t y| < δ' → R y = Manifold.pullback (𝓡∂ (n + 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (Unit → ℝ)) (fun y => (φ (pr y), fun _ : Unit => t y)) F y)
    {w : ConfigurationVector (n + 1) k m} (hw : w.1 v ∈ (K.patch (Sum.inl v)).target)
    (hwV : (extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v))).symm
      ((K.patch (Sum.inl v)).symm (patchPosition (Sum.inl v) w)) ∈ V ∩ pr ⁻¹' O)
    (hwt : |t ((extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v))).symm
      ((K.patch (Sum.inl v)).symm (patchPosition (Sum.inl v) w)))| < δ')
    {h : ℝ} (hh : h ∈ Ioo 0 (min δ δ' / 8)) :
    K.pointReading (squashedWidthForm V B pr t R) (Sum.inl v) h w =
      squashedReading F
        (fun w => φ (pr ((extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v))).symm
          ((K.patch (Sum.inl v)).symm (patchPosition (Sum.inl v) w)))))
        (fderiv ℝ fun w => φ (pr ((extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v))).symm
          ((K.patch (Sum.inl v)).symm (patchPosition (Sum.inl v) w)))))
        (fun _ : Unit => seamHeights (Sum.inl v)) h w := by
  set θ := extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v)) with hθ
  set π : ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2) := patchPosition (Sum.inl v)
  set τ := (K.patch (Sum.inl v)).symm
  set x := θ.symm (τ (π w))
  have hπ : π w ∈ (K.patch (Sum.inl v)).target := hw
  have hsp := fun y (hy : y ∈ (K.patch (Sum.inl v)).target) =>
    K.seam_patch _ hb _ ((K.patch (Sum.inl v)).map_target hy)
  have hint : τ (π w) ∈ interior θ.target := (hsp _ hπ).1
  have htar : (τ (π w), h) ∈
      (extChartAt ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (K.centre (Sum.inl v), (0 : ℝ))).target := by
    simp only [extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
      PartialEquiv.refl_target, mem_prod, mem_univ, and_true]
    exact interior_subset hint
  have hsymm : ∀ (a : Coord (n + 2)) (b : ℝ),
      (extChartAt ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (K.centre (Sum.inl v), (0 : ℝ))).symm (a, b) =
        (θ.symm a, b) := fun a b => by
    rw [extChartAt_prod, PartialEquiv.prod_coe_symm]
    simp [chartAt_self_eq, θ]
  have hh8 : h ∈ Ioo 0 (δ / 8) :=
    ⟨hh.1, hh.2.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))⟩
  have h8' : 8 * h < δ' := by linarith [hh.2, min_le_right δ δ']
  set G : P.M × ℝ → EuclideanSpace ℝ (Fin d) × (Unit → ℝ) :=
    fun y => (φ (pr y.1), fun _ => signedSquash y.2 (t y.1))
  have hVO : IsOpen (V ∩ pr ⁻¹' O) :=
    hC.contMDiffOn_retraction.continuousOn.isOpen_inter_preimage hC.isOpen hO
  have hφp : ∀ y ∈ V ∩ pr ⁻¹' O,
      ContMDiffAt (𝓡∂ (n + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (fun y => φ (pr y)) y :=
    fun y hy => (hφ.contMDiffAt (hO.mem_nhds hy.2)).comp y
      (hC.contMDiffOn_retraction.contMDiffAt (hC.isOpen.mem_nhds hy.1))
  have hsq : ContMDiffAt ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun y : P.M × ℝ => signedSquash y.2 (t y.1)) (x, h) :=
    ((contDiffOn_signedSquash.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (h, t x) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hh.1, trivial⟩))).contMDiffAt).comp
        (f := fun y : P.M × ℝ => (y.2, t y.1)) (x, h)
      (contMDiffAt_snd.prodMk_space ((hC.contMDiff_height _).comp (x, h) contMDiffAt_fst))
  have hGd : ContMDiffAt ((𝓡∂ (n + 2)).prod 𝓘(ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (Unit → ℝ)) ∞ G (x, h) :=
    ((hφp x hwV).comp (f := Prod.fst) (x, h) contMDiffAt_fst).prodMk_space
      (contMDiffAt_pi_space.2 fun _ => hsq)
  obtain ⟨hxV, hxp, hxt⟩ := hC.seamSquash_coordinates hh8 hwV.1
  have hval : squashedWidthForm V B pr t R (x, h) =
      Manifold.pullback ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (Unit → ℝ))
        G F (x, h) := by
    have hmem : seamSquash V B pr t h x ∈ V ∩ pr ⁻¹' O :=
      ⟨hxV, (congrArg (· ∈ O) hxp).mpr hwV.2⟩
    have hR : R (seamSquash V B pr t h x) = Manifold.pullback (𝓡∂ (n + 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (Unit → ℝ)) (fun y => (φ (pr y), fun _ : Unit => t y)) F
          (seamSquash V B pr t h x) :=
      hread _ hmem (by rw [hxt]; exact abs_signedSquash_lt hh.1 h8' hwt)
    have hgd : MDifferentiableAt (𝓡∂ (n + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (Unit → ℝ))
        (fun y => (φ (pr y), fun _ : Unit => t y)) (seamSquash V B pr t h x) :=
      ((hφp _ hmem).prodMk_space (contMDiffAt_pi_space.2 fun _ =>
        hC.contMDiff_height _)).mdifferentiableAt (by simp)
    have hev : ((fun y => (φ (pr y), fun _ : Unit => t y)) ∘
        fun y : P.M × ℝ => seamSquash V B pr t y.2 y.1) =ᶠ[𝓝 (x, h)] G :=
      eventually_of_mem ((hC.isOpen.prod isOpen_Ioo).mem_nhds
        (⟨hwV.1, hh8⟩ : (x, h) ∈ V ×ˢ Ioo 0 (δ / 8))) fun y hy => by
        obtain ⟨-, hp', ht'⟩ := hC.seamSquash_coordinates hy.2 hy.1
        simp only [comp_apply, G, hp', ht']
    refine (Manifold.BoundaryKernel.pullback_congr_apply
      (f := fun y : P.M × ℝ => seamSquash V B pr t y.2 y.1) (x := (x, h)) hR).trans ?_
    rw [← Manifold.BoundaryKernel.pullback_comp_apply
      (f := fun y : P.M × ℝ => seamSquash V B pr t y.2 y.1) hgd
      ((contMDiffAt_squash hC (x := (x, h)) hh8).mdifferentiableAt (by simp)) F]
    refine ContinuousAlternatingMap.ext fun u => ?_
    show F _ (fun i => mfderiv ((𝓡∂ (n + 2)).prod 𝓘(ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (Unit → ℝ))
      ((fun y => (φ (pr y), fun _ : Unit => t y)) ∘
        fun y : P.M × ℝ => seamSquash V B pr t y.2 y.1) (x, h) (u i)) = _
    rw [hev.mfderiv_eq]
    exact congrArg (fun y => F y fun i => mfderiv ((𝓡∂ (n + 2)).prod 𝓘(ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (Unit → ℝ)) G (x, h) (u i)) hev.eq_of_nhds
  set Gc : Coord (n + 2) × ℝ → EuclideanSpace ℝ (Fin d) × (Unit → ℝ) :=
    fun y => G (θ.symm y.1, y.2)
  have hchart : Manifold.formInChartB ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (K.centre (Sum.inl v), (0 : ℝ))
      (squashedWidthForm V B pr t R) (τ (π w), h) =
        (F (Gc (τ (π w), h))).compContinuousLinearMap (fderiv ℝ Gc (τ (π w), h)) := by
    have hrange : range ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) ∈ 𝓝 (τ (π w), h) := by
      refine mem_of_superset ((isOpen_interior.prod isOpen_univ).mem_nhds
        (⟨hint, mem_univ h⟩ : (τ (π w), h) ∈ interior θ.target ×ˢ (univ : Set ℝ))) ?_
      simp only [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id]
      exact prod_mono (interior_subset.trans (extChartAt_target_subset_range _)) subset_rfl
    have hpt : Manifold.formInChartB ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (K.centre (Sum.inl v), (0 : ℝ))
        (squashedWidthForm V B pr t R) (τ (π w), h) =
        Manifold.formInChartB ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (K.centre (Sum.inl v), (0 : ℝ))
          (Manifold.pullback ((𝓡∂ (n + 2)).prod 𝓘(ℝ))
            𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (Unit → ℝ)) G F) (τ (π w), h) := by
      unfold Manifold.formInChartB
      rw [hsymm, hval]
    have hGeq : (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (Unit → ℝ)) (Gc (τ (π w), h))) ∘ G ∘
        (extChartAt ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (K.centre (Sum.inl v), (0 : ℝ))).symm = Gc :=
      funext fun ⟨a, b⟩ => by
        simp only [comp_apply, Gc, hsymm, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          id_eq]
    rw [hpt, formInChartB_pullback_apply_eq (y₀ := Gc (τ (π w), h)) htar
      (by rw [extChartAt_model_space_eq_id]; exact mem_univ _)
      (by rw [hsymm]; exact hGd.mdifferentiableAt (by simp)) F, hGeq,
      fderivWithin_of_mem_nhds hrange]
    refine congrArg (fun f => ContinuousAlternatingMap.compContinuousLinearMap f _) ?_
    exact (congrFun (Manifold.formInChart_modelSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (Unit → ℝ)) (V := ℝ) _ F) _).trans rfl
  have hθat : ContMDiffAt 𝓘(ℝ, Coord (n + 2)) (𝓡∂ (n + 2)) ∞ θ.symm (τ (π w)) :=
    (contMDiffOn_extChartAt_symm _).contMDiffAt (mem_interior_iff_mem_nhds.1 hint)
  have hGcd : HasFDerivAt Gc (fderiv ℝ Gc (τ (π w), h)) (τ (π w), h) := by
    have h2 : ContMDiffAt 𝓘(ℝ, Coord (n + 2) × ℝ) ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) ∞
        (fun y : Coord (n + 2) × ℝ => (θ.symm y.1, y.2)) (τ (π w), h) :=
      (hθat.comp (f := Prod.fst) (τ (π w), h) contDiff_fst.contMDiff.contMDiffAt).prodMk
        contDiff_snd.contMDiff.contMDiffAt
    exact ((hGd.comp (f := fun y : Coord (n + 2) × ℝ => (θ.symm y.1, y.2)) (τ (π w), h)
      h2).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hτd : HasFDerivAt τ (fderiv ℝ τ (π w)) (π w) :=
    (((K.isPatch _).contDiffOn_symm.contDiffAt ((K.patch (Sum.inl v)).open_target.mem_nhds hπ)
      ).differentiableAt (by simp)).hasFDerivAt
  have hΛ₁ : HasFDerivAt (fun y : ConfigurationVector (n + 1) k m × ℝ => τ (π y.1))
      (((fderiv ℝ τ (π w)).comp π).comp (ContinuousLinearMap.fst ℝ _ ℝ)) (w, h) :=
    (hτd.comp w π.hasFDerivAt).comp (f := Prod.fst) (w, h) hasFDerivAt_fst
  have hΛ : HasFDerivAt (fun y : ConfigurationVector (n + 1) k m × ℝ => (τ (π y.1), y.2))
      ((((fderiv ℝ τ (π w)).comp π).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
        (ContinuousLinearMap.snd ℝ _ ℝ)) (w, h) :=
    hΛ₁.prodMk hasFDerivAt_snd
  have hφx : DifferentiableAt ℝ (fun a => φ (pr (θ.symm a))) (τ (π w)) :=
    (ContMDiffAt.comp (g := fun y => φ (pr y)) (f := fun a => θ.symm a) (τ (π w))
      (hφp x hwV) hθat).contDiffAt.differentiableAt (by simp)
  have hφw : DifferentiableAt ℝ (fun w => φ (pr (θ.symm (τ (π w))))) w :=
    hφx.comp (f := fun w => τ (π w)) w (hτd.differentiableAt.comp w π.differentiableAt)
  set ℓ : ConfigurationVector (n + 1) k m →L[ℝ] ℝ := seamHeights (Sum.inl v)
  have hℓd : DifferentiableAt ℝ
      (fun y : ConfigurationVector (n + 1) k m × ℝ => signedSquash y.2 (ℓ y.1)) (w, h) :=
    ((contDiffOn_signedSquash.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (h, ℓ w) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hh.1, trivial⟩))).differentiableAt
        (by simp)).comp (f := fun y : ConfigurationVector (n + 1) k m × ℝ => (y.2, ℓ y.1)) (w, h)
      (differentiableAt_snd.prodMk (ℓ.differentiableAt.comp (w, h) differentiableAt_fst))
  have hlin : ∀ y ∈ (K.patch (Sum.inl v)).target, t (θ.symm (τ y)) = coordsHeight n y :=
    fun y hy => by
      obtain ⟨-, -, h2⟩ := hsp y hy
      rw [(K.patch _).right_inv hy] at h2
      exact h2.symm
  have hev2 : (fun y : ConfigurationVector (n + 1) k m × ℝ => Gc (τ (π y.1), y.2)) =ᶠ[𝓝 (w, h)]
      fun y => (φ (pr (θ.symm (τ (π y.1)))), fun _ : Unit => signedSquash y.2 (ℓ y.1)) := by
    filter_upwards [(π.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
      ((K.patch (Sum.inl v)).open_target.mem_nhds hπ)] with y hy
    simp only [Gc, G, hlin (π y.1) hy]
    rfl
  have hrhs : HasFDerivAt
      (fun y : ConfigurationVector (n + 1) k m × ℝ =>
        (φ (pr (θ.symm (τ (π y.1)))), fun _ : Unit => signedSquash y.2 (ℓ y.1)))
      (((fderiv ℝ (fun w => φ (pr (θ.symm (τ (π w))))) w).comp
        (ContinuousLinearMap.fst ℝ _ ℝ)).prod (ContinuousLinearMap.pi fun _ : Unit =>
          fderiv ℝ (fun y : ConfigurationVector (n + 1) k m × ℝ => signedSquash y.2 (ℓ y.1))
            (w, h))) (w, h) :=
    (hφw.hasFDerivAt.comp (f := Prod.fst) (w, h) hasFDerivAt_fst).prodMk
      (hasFDerivAt_pi.2 fun _ => hℓd.hasFDerivAt)
  have hcomp := ((hGcd.comp (w, h) hΛ).congr_of_eventuallyEq hev2.symm).unique hrhs
  have heq : Gc (τ (π w), h) = (φ (pr (θ.symm (τ (π w)))), fun _ : Unit => signedSquash h (ℓ w)) :=
    hev2.eq_of_nhds
  refine ContinuousAlternatingMap.ext fun u => ?_
  show Manifold.formInChartB ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (K.centre (Sum.inl v), (0 : ℝ))
      (squashedWidthForm V B pr t R) (τ (π w), h) _ = _
  rw [hchart, squashedReading]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, heq]
  exact congrArg _ (funext fun i => DFunLike.congr_fun hcomp (u i))

/-- **At a point of the seam** the squashed leaf has a base part as its limit. -/
theorem hasFlatParts_squashedWidthForm_seam (hW : IsSeamHeight P seam Wn t) (hs : IsCompact s)
    (hz : z ∈ K.coords '' s) (hseam : range sm = seam) (hR : IsHalfRegularLeaf V pr t R)
    {v : Fin k} (hv : v ∈ seamSet (coordsHeight n) z) :
    ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      A M Sh ends (K.pointReading (squashedWidthForm V B pr t R) (Sum.inl v)) := by
  classical
  obtain ⟨hb, hzt⟩ := K.base_mem_of_mem_seamSet hW hz hv
  set θ := extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v))
  set π : ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2) := patchPosition (Sum.inl v)
  set T := π ⁻¹' (K.patch (Sum.inl v)).target
  set χ : ConfigurationVector (n + 1) k m → P.M := fun w =>
    θ.symm ((K.patch (Sum.inl v)).symm (π w))
  have hT : IsOpen T := (K.patch _).open_target.preimage π.continuous
  have hsp := fun w (hw : w ∈ T) => K.seam_patch _ hb _ ((K.patch (Sum.inl v)).map_target hw)
  have hlin : ∀ w ∈ T, t (χ w) = seamHeights (Sum.inl v) w := fun w hw => by
    obtain ⟨-, -, h2⟩ := hsp w hw
    rw [(K.patch _).right_inv hw] at h2
    exact h2.symm
  have hx0 : t (χ z) = 0 := (hlin z hzt).trans (mem_seamSet.1 hv)
  obtain ⟨s₀, hs₀⟩ := (Set.ext_iff.1 hseam _).2 ((hW.eq_zero_iff _ (hsp z hzt).2.1).1 hx0)
  obtain ⟨d, φ, O, U, δ', F, hO, hsO, hδ', hφ, hmap, hF, hord, hread⟩ := hR s₀
  have hfoot : pr (χ z) = s₀ := by
    change pr (θ.symm _) = s₀
    rw [← hs₀, ← hC.param_zero]
    exact (hC.param_mem (s₀, 0) ⟨mem_univ _, neg_neg_of_pos hC.pos, hC.pos⟩).2.1
  have hχ : ContMDiffOn 𝓘(ℝ, ConfigurationVector (n + 1) k m) (𝓡∂ (n + 2)) ∞ χ T :=
    (contMDiffOn_extChartAt_symm _).comp
      (((K.isPatch _).contDiffOn_symm.comp π.contDiff.contDiffOn fun w hw => hw).contMDiffOn)
      fun w hw => interior_subset (s := θ.target) (hsp w hw).1
  set Ω := V ∩ pr ⁻¹' O ∩ {y | |t y| < δ'}
  have hΩ : IsOpen Ω :=
    (hC.contMDiffOn_retraction.continuousOn.isOpen_inter_preimage hC.isOpen hO).inter
      (isOpen_lt hC.contMDiff_height.continuous.abs continuous_const)
  set Ow := T ∩ χ ⁻¹' Ω
  have hOw : IsOpen Ow := hχ.continuousOn.isOpen_inter_preimage hT hΩ
  have hzw : z ∈ Ow := by
    refine ⟨hzt, ⟨?_, (congrArg (· ∈ O) hfoot).mpr hsO⟩, ?_⟩
    · change θ.symm _ ∈ V
      rw [← hs₀]
      exact hC.range_subset (mem_range_self s₀)
    · show |t (χ z)| < δ'
      rwa [hx0, abs_zero]
  set φw : ConfigurationVector (n + 1) k m → EuclideanSpace ℝ (Fin d) := fun w => φ (pr (χ w))
  have hφw : ContDiffOn ℝ ∞ φw Ow :=
    (hφ.comp (hC.contMDiffOn_retraction.comp (hχ.mono inter_subset_left)
      fun w hw => hw.2.1.1) fun w hw => hw.2.1.2).contDiffOn
  obtain ⟨S, hS, hSc, C, ρ, hρ, -, hCsub, hmove⟩ :=
    K.exists_compact_moves hW hs hz (hOw.mem_nhds hzw)
  set Rz := stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
    (fun v => K.base (Sum.inl v)) z
  have hRz : ∀ w, Rz (Rz w) = Rz w := stratumRel_stratumRel (coordsHeight_single n)
  obtain ⟨a₀, hm, ⟨Mb, hMb⟩, hlim⟩ := exists_isFlatLimit_squashedReading
    (H := seamHeights) (D := pointSeparations) hRz hSc hF hord hφw.continuousOn
    (hφw.continuousOn_fderiv_of_isOpen hOw (by simp)) (fun w hw => hmap hw.2.1.2) hρ
    (fun x hx y hy hyρ => (hCsub (hmove x hx y hy hyρ)).1)
    (fun _ : Unit => seamHeights (Sum.inl v)) ∅
    (fun i _ => ⟨fun x hx => ((stratumRel_eq_zero_iff (coordsHeight_single n) x).1 hx).1 v hv,
      Sum.inl v, rfl⟩)
    fun i hi => absurd hi (Finset.notMem_empty i)
  have hbase : HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      A M Sh ends (squashedReading F φw (fderiv ℝ φw) fun _ : Unit => seamHeights (Sum.inl v)) :=
    hasFlatParts_of_base (isFlatFamily_baseFamily hRz hm hMb) hlim
      fun x _ hx => isBasePart_baseFamily hRz a₀ hx
  have hr₁ : 0 < min ρ (min δ δ' / 16) :=
    lt_min hρ (div_pos (lt_min hC.pos hδ') (by norm_num))
  refine ⟨S, hS, hbase.congr hr₁ fun w hw hw1 σ hσ r hr => ?_⟩
  have hmem : radiusScale Rz r w ∈ C := by
    rw [radiusScale_apply]
    refine hmove _ hw _ (by rw [map_smul, hRz]) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le hw1).trans (hr.2.trans (min_le_left _ _))
  obtain ⟨⟨hwT, hwΩ⟩, -⟩ := hCsub hmem
  exact pointReading_squashedWidthForm hC hb hO hφ hread (w := radiusScale Rz r w) hwT hwΩ.1
    hwΩ.2
    ⟨mul_pos hr.1 hσ.1,
      ((mul_le_of_le_one_right hr.1.le hσ.2).trans (hr.2.trans (min_le_right _ _))).trans_lt
        (by linarith [lt_min hC.pos hδ'])⟩

/-- **Squashed leaves have seam families.** -/
theorem hasSeamFamily_squashedLeaf {es : P.M → Coord N} {ν : Coord N}
    (hW : IsSeamHeight P seam Wn t) (hs : IsCompact s) (hseam : range sm = seam)
    (hR : IsHalfRegularLeaf V pr t R)
    (hRs : Manifold.IsSmoothFormOn (𝓡∂ (n + 2)) (range sm)ᶜ R) (p : Fin k ⊕ Fin m)
    (ends : Fin k × Fin k) :
    K.HasSeamFamily es ν (SeamFactor.point p q fun h =>
      Manifold.pullback (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) (seamSquash V B pr t h) R) ends := by
  refine K.hasSeamFamily_pointSlice (squashedWidthForm V B pr t R) p
    (eventually_pullback_squash_eq hC) fun z hz _ => ?_
  by_cases hx : (extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm
      ((K.patch p).symm (patchPosition p z)) ∈ range sm
  · obtain ⟨u, hu, rfl⟩ := hz
    rw [SeamCentring.patchPosition_coords hu, (K.patch p).left_inv (K.mem_patch u hu p),
      (extChartAt (𝓡∂ (n + 2)) _).left_inv (K.source_mem u hu p), hseam] at hx
    rcases p with v | b
    · exact hasFlatParts_squashedWidthForm_seam hC hW hs (mem_image_of_mem _ hu) hseam hR
        (mem_seamSet.2 ((K.coords_zero_iff hW hu v).2 hx))
    · exfalso
      have h1 : P.incl (boundaryPoints P e u b) ∈ range P.incl := ⟨_, rfl⟩
      rw [P.isBoundary.2.2.1] at h1
      exact (((𝓡∂ (n + 2)).isBoundaryPoint_iff_not_isInteriorPoint _).1 h1)
        (hW.isInteriorPoint _ (hW.subset hx))
  · exact hasFlatParts_squashedWidthForm_off hC hW hs hz hRs p hx

end QuantisationTheory.BVBFV.ClusterLimit

end
