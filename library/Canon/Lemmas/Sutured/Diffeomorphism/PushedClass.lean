/-
The Spin^c class of a field carried by an isotopy of the sutured manifold.
-/
import Canon.Lemmas.Sutured.Diffeomorphism.BoundaryVectors
import Canon.Lemmas.Sutured.Spinc.PunctureMove
import Canon.Lemmas.Sutured.Spinc.RelBoundary
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Classes of fields carried by isotopies

An isotopy of `(M, γ)` from the identity, keeping `R₊`, `R₋` and the sutures as sets, need not keep
the vertical direction of the annuli.  Still, every compatible field is homologous to one that
equals its image under the end of the isotopy outside any given neighbourhood of the boundary:
tilt the field out of `M` above a thin band about the sutures and into `M` below it; then no image
is opposite to the field on the boundary, so the images can be bent to it near the boundary.

## Main results

* `Sutured.SuturedManifold.areHomologousFields_of_homotopy`: global homotopies of compatible
  fields.
* `Sutured.BalancedDiagram.exists_tilt`: the tilted field.
* `Sutured.BalancedDiagram.exists_areHomologousFields_image`: the field near the image.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Sutured

/-- The model space of the tangent spaces of the manifold. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}


/-- A homotopy through compatible fields joins homologous fields. -/
theorem SuturedManifold.areHomologousFields_of_homotopy
    (F : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y)
    (hF : Continuous fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, F t y ≠ 0 ∧ γ.IsBoundaryVector y (F t y)) :
    γ.AreHomologousFields (F 0) (F 1) := fun _ _ =>
  ⟨F, hF.continuousOn, fun t ht y _ => hne t ht y, fun _ _ => ⟨rfl, rfl⟩⟩

namespace BalancedDiagram

omit [CompactSpace M] [T2Space M] in
/-- The velocity in the product of a line and `M` along `M`. -/
theorem continuous_tangent_zero_prod {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : Continuous fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) :
    Continuous fun a : ℝ × M =>
      (⟨a, ((0 : ℝ), (show E3 from w a.2))⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (ℝ × M)) := by
  have h0 : Continuous fun a : ℝ × M => (⟨a.1, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    Manifold.continuous_tangent_zero continuous_fst
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 3) (M := ℝ) (M' := M)
    (n := (0 : WithTop ℕ∞))).continuous.comp (h0.prodMk (hw.comp continuous_snd))

/-- The images of a continuous field under the maps of a smooth family are continuous. -/
theorem continuous_tangent_family (H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => H a.1 a.2))
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : Continuous fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) :
    Continuous fun a : ℝ × M =>
      (⟨H a.1 a.2, mfderiv (𝓡∂ 3) (𝓡∂ 3) (H a.1) a.2 (w a.2)⟩ : TangentBundle (𝓡∂ 3) M) := by
  refine ((hH.continuous_tangentMap (by simp)).comp (continuous_tangent_zero_prod hw)).congr
    fun a => ?_
  refine congrArg (Bundle.TotalSpace.mk (H a.1 a.2)) ?_
  have hd := mfderiv_comp_apply (f := fun q : M => ((a.1, q) : ℝ × M))
    (g := fun b : ℝ × M => H b.1 b.2) a.2 ((hH (a.1, a.2)).mdifferentiableAt (by simp))
    ((mdifferentiableAt_const (c := a.1)).prodMk mdifferentiableAt_id) (w a.2)
  rw [mfderiv_prod_right] at hd
  exact hd.symm

variable (D : BalancedDiagram γ)

/-- **A thin band about the sutures.**  Its image under the isotopy stays where the height
increases along the image of the field. -/
theorem exists_band (H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => H a.1 a.2))
    (hm : ∀ τ, H τ '' γ.rMinus = γ.rMinus)
    (hs : ∀ τ i, H τ '' range (γ.suture i) = range (γ.suture i)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ (𝓡∂ 3).boundary M, |D.height p| ≤ δ →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (H σ p)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) (H σ) p (D.field p))) := by
  set g : ℝ × M → ℝ := fun a => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (H a.1 a.2)
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (H a.1) a.2 (D.field a.2))
  have hg : Continuous g :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
      ((D.isGradientLike.2.1.continuous_tangentMap (by simp)).comp
        (continuous_tangent_family H hH D.isGradientLike.1.continuous)))
  set K : Set (ℝ × M) := (Icc (0 : ℝ) 1 ×ˢ (𝓡∂ 3).boundary M) ∩ {a | g a ≤ 0}
  have hK : IsCompact K :=
    (isCompact_Icc.prod (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞)
      (by simp)).isCompact).inter_right (isClosed_le hg continuous_const)
  have hKne : ∀ a ∈ K, D.height a.2 ≠ 0 := fun a ha h0 => by
    have h := mfderiv_height_map_field_pos_of_mem_boundary (D := D) (D' := D) (H a.1) (hm a.1)
      (hs a.1) ha.1.2 h0
    exact (lt_of_lt_of_eq h (mfderiv_comp_apply a.2
      ((D.isGradientLike.2.1 _).mdifferentiableAt (by simp))
      (((H a.1).contMDiff _).mdifferentiableAt (by simp)) _)).not_ge ha.2
  have hcont : Continuous fun a : ℝ × M => |D.height a.2| :=
    (D.isGradientLike.2.1.continuous.comp continuous_snd).abs
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1 / 2, by norm_num, by norm_num, fun σ hσ p hp _ => ?_⟩
    by_contra hle
    exact eq_empty_iff_forall_notMem.1 he (σ, p) ⟨⟨hσ, hp⟩, not_lt.1 hle⟩
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  refine ⟨min (|D.height a.2| / 2) (1 / 2), lt_min (half_pos (abs_pos.2 (hKne a ha))) one_half_pos,
    (min_le_right _ _).trans_lt (by norm_num), fun σ hσ p hp hle => ?_⟩
  by_contra hcon
  have h1 : |D.height a.2| ≤ |D.height p| :=
    hmin (show (σ, p) ∈ K from ⟨⟨hσ, hp⟩, not_lt.1 hcon⟩)
  have h2 := hle.trans (min_le_left _ _)
  linarith [abs_pos.2 (hKne a ha)]

/-- **The tilted field.**  It equals the compatible field `v` outside the given neighbourhood of
the boundary and is joined to it by the straight segment; on the boundary it is tilted out of `M`
above the band of width `δ` and into `M` below it, and is `v` in the band. -/
theorem exists_tilt {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} (hv : γ.IsBoundaryCompatible v)
    {δ : ℝ} (hδ : 0 < δ) {U : Set M} (hU : IsOpen U) (hUb : (𝓡∂ 3).boundary M ⊆ U) :
    ∃ E : ∀ q : M, TangentSpace (𝓡∂ 3) q,
      Continuous (fun q => (⟨q, E q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ q, v q + s • E q ≠ 0) ∧
      (∀ q ∉ U, E q = 0) ∧
      ∀ q ∈ (𝓡∂ 3).boundary M,
        (δ < D.height q → (show E3 from E q) 0 < 0) ∧
        (D.height q < -δ → 0 < (show E3 from E q) 0) ∧
        (|D.height q| ≤ δ → E q = 0) := by
  obtain ⟨ν, hν, hνn⟩ := exists_outward_field (M := M)
  have hb : IsClosed ((𝓡∂ 3).boundary M) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hb
    (disjoint_left.2 fun q hq hqb => hq (hUb hqb))
  set κ : M → ℝ := fun q => max (D.height q - δ) 0 + min (D.height q + δ) 0
  have hκ : Continuous κ :=
    ((D.isGradientLike.2.1.continuous.sub continuous_const).max continuous_const).add
      ((D.isGradientLike.2.1.continuous.add continuous_const).min continuous_const)
  have hκp : ∀ q, δ < D.height q → 0 < κ q := fun q h => by
    simp only [κ, max_eq_left (sub_nonneg.2 h.le), min_eq_right (by linarith : 0 ≤ D.height q + δ)]
    linarith
  have hκn : ∀ q, D.height q < -δ → κ q < 0 := fun q h => by
    simp only [κ, max_eq_right (by linarith : D.height q - δ ≤ 0),
      min_eq_left (by linarith : D.height q + δ ≤ 0)]
    linarith
  have hκ0 : ∀ q, |D.height q| ≤ δ → κ q = 0 := fun q h => by
    rw [abs_le] at h
    simp only [κ, max_eq_right (by linarith [h.2] : D.height q - δ ≤ 0),
      min_eq_right (by linarith [h.1] : 0 ≤ D.height q + δ), add_zero]
  -- on the boundary the tilts do not reach zero
  have hbd : ∀ s : ℝ, 0 ≤ s → ∀ q ∈ (𝓡∂ 3).boundary M, v q + (s * κ q) • ν q ≠ 0 := by
    intro s hs q hq h0
    rcases eq_or_ne (s * κ q) 0 with he | he
    · exact hv.2.1 q (by simpa [he] using h0)
    have h := congrArg (fun u : E3 => u 0) (show (show E3 from v q) +
      (s * κ q) • (show E3 from ν q) = 0 from h0)
    change (show E3 from v q) 0 + (s * κ q) * (show E3 from ν q) 0 = 0 at h
    have hsgn := D.normal_nonpos_of_height_nonneg hq (hv.2.2.1 q)
    have hν0 := hνn q hq
    rcases lt_or_ge δ (D.height q) with hp | hp
    · nlinarith [hsgn.1 (by linarith), mul_pos (hs.lt_of_ne' (left_ne_zero_of_mul he)) (hκp q hp)]
    rcases lt_or_ge (D.height q) (-δ) with hn | hn
    · nlinarith [hsgn.2 (by linarith), mul_neg_of_pos_of_neg
        (hs.lt_of_ne' (left_ne_zero_of_mul he)) (hκn q hn)]
    exact he (by rw [hκ0 q (abs_le.2 ⟨hn, hp⟩), mul_zero])
  obtain ⟨ρ, hρ, hρI, hρ1, hρ0⟩ := exists_cutoff_tangent_ne_zero (p := id) hb
    (Q := fun r s q => (1 : ℝ) • v q + (r * χ q * s * κ q) • ν q)
    (continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × M => z.2.2)
      (hv.1.comp (by fun_prop)) (hν.comp (by fun_prop)) continuous_const (by fun_prop))
    (fun s _ q => by simpa using hv.2.1 q)
    (fun r hr s hs q hq => by
      rw [one_smul]
      exact hbd _ (mul_nonneg (mul_nonneg hr.1 (hχI q).1) hs.1) q hq)
  refine ⟨fun q => (ρ q * χ q * κ q) • ν q, ?_, fun s hs q => ?_, fun q hq => ?_,
    fun q hq => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · have h := continuous_tangent_smul_add_smul (p := id) (a := fun _ : M => (0 : ℝ))
      (b := fun q => ρ q * χ q * κ q) hν hν continuous_const (by fun_prop)
    refine h.congr fun q => congrArg (Bundle.TotalSpace.mk q) ?_
    simp
  · have h := hρ0 s hs q
    rw [one_smul] at h
    rwa [smul_smul, show s * (ρ q * χ q * κ q) = ρ q * χ q * s * κ q by ring]
  · show (ρ q * χ q * κ q) • ν q = 0
    rw [show χ q = 0 from hχ0 hq, mul_zero, zero_mul, zero_smul]
  all_goals simp only [hρ1 q hq, show χ q = 1 from hχ1 hq, one_mul]
  · show (κ q • (show E3 from ν q)) 0 < 0
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (hκp q h) (hνn q hq)
  · show 0 < (κ q • (show E3 from ν q)) 0
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_pos_of_neg_of_neg (hκn q h) (hνn q hq)
  · rw [hκ0 q h, zero_smul]

include D in
/-- **The class of a field carried by an isotopy.**  A compatible field `v` is homologous to a
compatible field that, outside any neighbourhood `U` of the boundary, is the image of `v` under
the end of an isotopy from the identity which keeps `R₊`, `R₋` and the sutures. -/
theorem exists_areHomologousFields_image (H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => H a.1 a.2))
    (hH0 : ∀ q, H 0 q = q)
    (hR : ∀ τ, H τ '' γ.rPlus = γ.rPlus ∧ H τ '' γ.rMinus = γ.rMinus ∧
      ∀ i, H τ '' range (γ.suture i) = range (γ.suture i))
    {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} (hv : γ.IsBoundaryCompatible v)
    {U : Set M} (hU : IsOpen U) (hUb : (𝓡∂ 3).boundary M ⊆ U) :
    ∃ v' : ∀ q : M, TangentSpace (𝓡∂ 3) q, γ.IsBoundaryCompatible v' ∧
      γ.AreHomologousFields v v' ∧
      ∀ p ∉ U, H 1 p ∉ U → v' (H 1 p) = mfderiv (𝓡∂ 3) (𝓡∂ 3) (H 1) p (v p) := by
  classical
  obtain ⟨δ, hδ, hδ1, hband⟩ := D.exists_band H hH (fun τ => (hR τ).2.1) fun τ => (hR τ).2.2
  obtain ⟨E, hE, hEne, hEU, hEb⟩ := D.exists_tilt hv hδ hU hUb
  have hb : IsClosed ((𝓡∂ 3).boundary M) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hb
    (disjoint_left.2 fun q hq hqb => hq (hUb hqb))
  have hbij : ∀ τ p, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (H τ) p) := fun τ p =>
    (((H τ).isLocalDiffeomorph p).mfderivToContinuousLinearEquiv
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).bijective
  -- the inverses form a continuous family
  let cl : ℝ → ℝ := fun σ => (projIcc (0 : ℝ) 1 zero_le_one σ : ℝ)
  have hcl : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hcl' : ∀ σ ∈ Icc (0 : ℝ) 1, cl σ = σ := fun σ hσ => by simp [cl, projIcc_of_mem _ hσ]
  let Ψ : Icc (0 : ℝ) 1 × M ≃ Icc (0 : ℝ) 1 × M :=
    { toFun := fun a => (a.1, H a.1 a.2)
      invFun := fun a => (a.1, (H a.1).symm a.2)
      left_inv := fun a => Prod.ext rfl ((H a.1).symm_apply_apply a.2)
      right_inv := fun a => Prod.ext rfl ((H a.1).apply_symm_apply a.2) }
  have hΨ : Continuous Ψ.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := Ψ)
      (continuous_fst.prodMk (hH.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  have hinv : Continuous fun a : ℝ × M => (H (cl a.1)).symm a.2 :=
    continuous_snd.comp (hΨ.comp
      ((Continuous.comp (g := projIcc (0 : ℝ) 1 zero_le_one) continuous_projIcc
        continuous_fst).prodMk continuous_snd))
  -- the images of the tilted field
  let w : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => v q + (1 : ℝ) • E q
  have hw : Continuous fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M) :=
    (continuous_tangent_smul_add_smul (p := id) (a := fun _ : M => (1 : ℝ))
      (b := fun _ => (1 : ℝ)) hv.1 hE continuous_const continuous_const).congr fun q =>
        congrArg (Bundle.TotalSpace.mk q) (by simp [w])
  let F : ℝ → ∀ q : M, TangentSpace (𝓡∂ 3) q := fun σ q => (show E3 from
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (H (cl σ)) ((H (cl σ)).symm q) (w ((H (cl σ)).symm q)))
  have hF : Continuous fun a : ℝ × M => (⟨a.2, F a.1 a.2⟩ : TangentBundle (𝓡∂ 3) M) :=
    ((continuous_tangent_family H hH hw).comp
      ((hcl.comp continuous_fst).prodMk hinv)).congr fun a =>
        Bundle.TotalSpace.ext ((H (cl a.1)).apply_symm_apply a.2) HEq.rfl
  have hFne : ∀ σ q, F σ q ≠ 0 := fun σ q h =>
    hEne 1 ⟨zero_le_one, le_rfl⟩ _ ((hbij _ _).1 (h.trans (map_zero _).symm))
  -- on the boundary no image is opposite to the field
  have hopp : ∀ r ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ q ∈ (𝓡∂ 3).boundary M,
      (1 - r) • F σ q + r • v q ≠ 0 := by
    intro r hr σ hσ q hq h0
    rcases eq_or_ne r 0 with rfl | hr0
    · exact hFne σ q (by simpa using h0)
    rcases eq_or_ne r 1 with rfl | hr1
    · exact hv.2.1 q (by simpa using h0)
    have hr' : 0 < r ∧ 0 < 1 - r := ⟨hr.1.lt_of_ne' hr0, sub_pos.2 (hr.2.lt_of_ne hr1)⟩
    set p := (H σ).symm q with hp
    have hHp : H σ p = q := (H σ).apply_symm_apply q
    have hpb : p ∈ (𝓡∂ 3).boundary M := by
      rw [← ModelWithCorners.compl_interior] at hq ⊢
      exact fun h => hq (((((H σ).symm).isLocalDiffeomorph q).isInteriorPoint_iff (by simp)).2 h)
    set A : E3 →L[ℝ] E3 := mfderiv (𝓡∂ 3) (𝓡∂ 3) (H σ) p
    have hFq : (show E3 from F σ q) = A (show E3 from w p) := by
      show (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (H (cl σ)) ((H (cl σ)).symm q)
        (w ((H (cl σ)).symm q))) = _
      rw [hcl' σ hσ]
      rfl
    have h0' : (1 - r) • A (show E3 from w p) + r • (show E3 from v q) = 0 := hFq ▸ h0
    have hn := congrArg (fun u : E3 => u 0) h0'
    change (1 - r) * (A (show E3 from w p)) 0 + r * (show E3 from v q) 0 = 0 at hn
    have hwp : (show E3 from w p) = (show E3 from v p) + (show E3 from E p) := by
      show (show E3 from v p + (1 : ℝ) • E p) = _
      rw [one_smul]
      rfl
    have hwn : (show E3 from w p) 0 = (show E3 from v p) 0 + (show E3 from E p) 0 := by
      rw [hwp, PiLp.add_apply]
    obtain ⟨hsp, hsn⟩ := D.height_sign_isotopy H hH.continuous hH0 (fun τ => (hR τ).2.2) hpb σ
    rw [hHp] at hsp hsn
    have hvp := D.normal_nonpos_of_height_nonneg hpb (hv.2.2.1 p)
    have hvq := D.normal_nonpos_of_height_nonneg hq (hv.2.2.1 q)
    obtain ⟨hAn, hAp, hA0⟩ := normal_mfderiv_diffeomorph (H σ) hpb (show E3 from w p)
    replace hAn : (show E3 from w p) 0 < 0 → (A (show E3 from w p)) 0 < 0 := hAn
    replace hAp : 0 < (show E3 from w p) 0 → 0 < (A (show E3 from w p)) 0 := hAp
    rcases lt_or_ge δ (D.height p) with hp' | hp'
    · have h1 := hAn (by linarith [(hEb p hpb).1 hp', hvp.1 (by linarith)])
      linarith [mul_neg_of_pos_of_neg hr'.2 h1,
        mul_nonpos_of_nonneg_of_nonpos hr'.1.le (hvq.1 (hsp.2 (by linarith)))]
    rcases lt_or_ge (D.height p) (-δ) with hn' | hn'
    · have h1 := hAp (by linarith [(hEb p hpb).2.1 hn', hvp.2 (by linarith)])
      linarith [mul_pos hr'.2 h1,
        mul_nonneg hr'.1.le (hvq.2 (hsn.2 (by linarith)))]
    -- in the band both increase the height
    have habs : |D.height p| ≤ δ := abs_le.2 ⟨hn', hp'⟩
    have hE0 : E p = 0 := (hEb p hpb).2.2 habs
    obtain ⟨-, hm, hpl, -⟩ := D.isGradientLike.2.2.2.2.2.2.1
    have hpP : p ∉ γ.rPlus := fun h => by rw [hpl p h, abs_one] at habs; linarith
    have hpM : p ∉ γ.rMinus := fun h => by rw [hm p h, abs_neg, abs_one] at habs; linarith
    have hqP : q ∉ γ.rPlus := fun h => hpP (by
      obtain ⟨x, hx, hxq⟩ := (hR σ).1.ge h
      exact (H σ).injective (hxq.trans hHp.symm) ▸ hx)
    have hqM : q ∉ γ.rMinus := fun h => hpM (by
      obtain ⟨x, hx, hxq⟩ := (hR σ).2.1.ge h
      exact (H σ).injective (hxq.trans hHp.symm) ▸ hx)
    obtain ⟨i, z, t, ht, hit⟩ := D.exists_mem_openAnnulus hpb hpP hpM
    obtain ⟨j, z', t', ht', hjt⟩ := D.exists_mem_openAnnulus hq hqP hqM
    obtain ⟨c, hc, hcp⟩ := D.exists_pos_smul_field hv ht hit
    obtain ⟨c', hc', hcq⟩ := D.exists_pos_smul_field hv ht' hjt
    set L : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q
    have hL : 0 < L (A (show E3 from D.field p)) := by
      show 0 < (show E3 →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q) (A _)
      rw [← hHp]
      exact hband σ hσ p hpb habs
    have hLq : 0 < L (show E3 from D.field q) :=
      D.mfderiv_height_field_pos_of_openAnnulus ht' hjt
    have hwp' : (show E3 from w p) = c • (show E3 from D.field p) := by
      rw [hwp, show (show E3 from E p) = 0 from hE0, add_zero, hcp]
    have h := congrArg L h0'
    rw [map_add, map_smul, map_smul, map_zero, hwp', map_smul, map_smul, hcq, map_smul] at h
    simp only [smul_eq_mul] at h
    nlinarith [mul_pos hr'.2 (mul_pos hc hL), mul_pos hr'.1 (mul_pos hc' hLq)]
  obtain ⟨ρ, hρ, hρI, hρ1, hρ0⟩ := exists_cutoff_tangent_ne_zero (p := id) hb
    (Q := fun r σ q => (1 - r * χ q) • F σ q + (r * χ q) • v q)
    (continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × M => z.2.2)
      (hF.comp (f := fun z : ℝ × ℝ × M => (z.2.1, z.2.2)) (by fun_prop))
      (hv.1.comp (by fun_prop)) (by fun_prop) (by fun_prop))
    (fun σ _ q => by simpa using hFne σ q)
    (fun r hr σ hσ q hq => by
      rw [show χ q = 1 from hχ1 hq, mul_one]
      exact hopp r hr σ hσ q hq)
  set a : M → ℝ := fun q => ρ q * χ q
  let G : ℝ → ∀ q : M, TangentSpace (𝓡∂ 3) q := fun σ q => (1 - a q) • F σ q + a q • v q
  have hGc : Continuous fun z : ℝ × M => (⟨z.2, G z.1 z.2⟩ : TangentBundle (𝓡∂ 3) M) :=
    continuous_tangent_smul_add_smul (p := fun z : ℝ × M => z.2) hF (hv.1.comp continuous_snd)
      (by fun_prop) (by fun_prop)
  have hGb : ∀ σ, ∀ q ∈ (𝓡∂ 3).boundary M, G σ q = v q := fun σ q hq => by
    simp [G, a, hρ1 q hq, show χ q = 1 from hχ1 hq]
  have hvec : ∀ (u : ∀ q : M, TangentSpace (𝓡∂ 3) q),
      (∀ q ∈ (𝓡∂ 3).boundary M, u q = v q) → ∀ q, γ.IsBoundaryVector q (u q) := fun u hu q => by
    by_cases hq : q ∈ (𝓡∂ 3).boundary M
    · exact hu q hq ▸ hv.2.2.1 q
    · rw [← mem_compl_iff, ModelWithCorners.compl_boundary] at hq
      exact SuturedManifold.isBoundaryVector_of_isInteriorPoint hq _
  have hv' : γ.IsBoundaryCompatible (G 1) :=
    ⟨hGc.comp (continuous_const.prodMk continuous_id), fun q => hρ0 1 ⟨zero_le_one, le_rfl⟩ q,
      hvec _ (hGb 1), hv.2.2.2⟩
  refine ⟨G 1, hv', ?_, fun p hp hp' => ?_⟩
  · have hcl0 : cl 0 = 0 := hcl' 0 ⟨le_rfl, zero_le_one⟩
    have hid : (H 0 : M → M) = id := funext hH0
    have hG0 : ∀ q, G 0 q = v q + (1 - a q) • E q := fun q => by
      have hs : (H (cl 0)).symm q = q := by
        rw [hcl0]
        exact (H 0).injective (((H 0).apply_symm_apply q).trans (hH0 q).symm)
      have hF0 : F 0 q = v q + E q := by
        show (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (H (cl 0)) ((H (cl 0)).symm q)
          (w ((H (cl 0)).symm q))) = _
        rw [hs, hcl0, hid, mfderiv_id]
        show (show E3 from v q + (1 : ℝ) • E q) = _
        rw [one_smul]
      show (1 - a q) • F 0 q + a q • v q = _
      rw [hF0]
      module
    have ha : ∀ q, 1 - a q ∈ Icc (0 : ℝ) 1 := fun q =>
      ⟨sub_nonneg.2 (mul_le_one₀ (hρI q).2 (hχI q).1 (hχI q).2),
        sub_le_self _ (mul_nonneg (hρI q).1 (hχI q).1)⟩
    have h1 : γ.AreHomologousFields v (G 0) := by
      have h := SuturedManifold.areHomologousFields_of_homotopy (γ := γ)
        (fun s q => v q + (s * (1 - a q)) • E q)
        ((continuous_tangent_smul_add_smul (p := fun z : ℝ × M => z.2)
          (a := fun _ => (1 : ℝ)) (b := fun z : ℝ × M => z.1 * (1 - a z.2))
          (hv.1.comp continuous_snd) (hE.comp continuous_snd) continuous_const
          (by fun_prop)).congr fun z => congrArg (Bundle.TotalSpace.mk z.2) (by simp))
        fun s hs q => ⟨hEne _ ⟨mul_nonneg hs.1 (ha q).1, mul_le_one₀ hs.2 (ha q).1 (ha q).2⟩ q,
          hvec (fun q => v q + (s * (1 - a q)) • E q)
            (fun q hq => by simp [a, hρ1 q hq, show χ q = 1 from hχ1 hq]) q⟩
      simp only [zero_mul, zero_smul, add_zero, one_mul, ← hG0] at h
      exact h
    exact h1.trans (SuturedManifold.areHomologousFields_of_homotopy G hGc fun t ht q =>
      ⟨hρ0 t ht q, hvec _ (hGb t) q⟩)
  · have ha0 : a (H 1 p) = 0 := by
      show ρ (H 1 p) * χ (H 1 p) = 0
      rw [show χ (H 1 p) = 0 from hχ0 hp', mul_zero]
    have hwp : w p = v p := by simp [w, hEU p hp]
    show (1 - a (H 1 p)) • F 1 (H 1 p) + a (H 1 p) • v (H 1 p) = _
    rw [ha0, sub_zero, one_smul, zero_smul, add_zero]
    show (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) (H (cl 1)) ((H (cl 1)).symm (H 1 p))
      (w ((H (cl 1)).symm (H 1 p)))) = _
    rw [hcl' 1 ⟨zero_le_one, le_rfl⟩, (H 1).symm_apply_apply, hwp]

end BalancedDiagram

end Sutured
