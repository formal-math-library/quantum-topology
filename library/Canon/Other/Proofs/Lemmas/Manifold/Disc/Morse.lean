import Canon.Other.Proofs.Lemmas.Manifold.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Height functions on the closed disc

The inclusion of the disc into the plane has bijective differentials up to the boundary, and
`(1 ± ‖z‖²) / 2` are adapted Morse functions with the centre as only critical point.
-/

open scoped Manifold Topology ContDiff RealInnerProductSpace
open Function Set Module Filter

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} {g : F → ℝ} {x : M}

/-- Critical points are preserved by maps with surjective differential. -/
theorem isCriticalPoint_comp_iff (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (hs : Surjective (differential I 𝓘(ℝ, F) f x)) (hg : DifferentiableAt ℝ g (f x)) :
    IsCriticalPoint I (g ∘ f) x ↔ fderiv ℝ g (f x) = 0 := by
  have h : differential I 𝓘(ℝ) (g ∘ f) x =
      (fderiv ℝ g (f x)).comp (differential I 𝓘(ℝ, F) f x) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x hg.mdifferentiableAt hf
  constructor
  · rintro ⟨-, h'⟩
    ext v
    obtain ⟨u, rfl⟩ := hs v
    exact (DFunLike.congr_fun h u).symm.trans (DFunLike.congr_fun h' u)
  · intro h'
    refine ⟨hg.mdifferentiableAt.comp x hf, ?_⟩
    rw [h', ContinuousLinearMap.zero_comp] at h
    exact h

/-- Near an interior point, a non-degenerate critical point of `g` pulls back along a map with
bijective differential to one of the composite. -/
theorem isNondegenerateCriticalPoint_comp (hx : I.IsInteriorPoint x)
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (hb : Bijective (differential I 𝓘(ℝ, F) f x))
    (hg : ContDiffAt ℝ 2 g (f x)) (h₁ : fderiv ℝ g (f x) = 0)
    (h₂ : ∀ u, (∀ v, fderiv ℝ (fderiv ℝ g) (f x) u v = 0) → u = 0) :
    IsNondegenerateCriticalPoint I (g ∘ f) x := by
  have hfd : MDifferentiableAt I 𝓘(ℝ, F) f x := hf.mdifferentiableAt (by simp)
  refine ⟨hx, hg.contMDiffAt.comp x hf,
    (isCriticalPoint_comp_iff hfd hb.2 (hg.differentiableAt (by simp))).2 h₁, fun u hu ↦ ?_⟩
  set φ := f ∘ (extChartAt I x).symm with hφ
  have hφd : ContDiffAt ℝ 2 φ (extChartAt I x x) := by
    have h := (contMDiffAt_iff.1 hf).2
    simp only [extChartAt_self_eq] at h
    exact h.contDiffAt (range_mem_nhds_isInteriorPoint hx)
  have hφx : φ (extChartAt I x x) = f x := by
    simp [hφ]
  have hφ' : fderiv ℝ φ (extChartAt I x x) = differential I 𝓘(ℝ, F) f x := by
    rw [differential, hfd.mfderiv]
    simp only [writtenInExtChartAt, extChartAt_self_eq]
    exact (fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hx)).symm
  have key : ∀ v, fderiv ℝ (fderiv ℝ g) (f x) (differential I 𝓘(ℝ, F) f x u)
      (differential I 𝓘(ℝ, F) f x v) = 0 := fun v ↦ by
    rw [← hu v, chartHessian, Function.comp_assoc, ← hφ,
      fderiv_fderiv_comp_apply (hφx ▸ hg) hφd (hφx ▸ h₁), hφx, hφ']
  refine hb.1 ((h₂ _ fun w ↦ ?_).trans (map_zero _).symm)
  obtain ⟨v, rfl⟩ := hb.2 w
  exact key v

namespace Manifold.CollaredDisc

/-- The inclusion of the disc into the plane has bijective differentials, also on the boundary. -/
theorem bijective_differential_val (z : CollaredDisc) :
    Bijective (differential ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) val z) := by
  by_cases hz : ‖val z‖ < 1
  · exact bijective_differential (isLocalDiffeomorphAt_val hz) (by simp)
  obtain ⟨p, rfl⟩ := exists_collar_eq (z := z) (by linarith)
  have hcoord : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2 :=
    (contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero
  have hd : Bijective (differential (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2) := by
    have h : halfLineCoord = (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ) ∘ (𝓡∂ 1) := rfl
    have h' : differential (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2 = EuclideanSpace.proj (0 : Fin 1) := by
      rw [h]
      refine (((EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp p.2
        (𝓡∂ 1).hasMFDerivAt).mfderiv.trans ?_
      exact ContinuousLinearMap.comp_id _
    rw [h']
    exact ⟨fun a b hab ↦ PiLp.ext fun i ↦ by rwa [Subsingleton.elim i 0],
      fun a ↦ ⟨WithLp.toLp 2 fun _ ↦ a, rfl⟩⟩
  have hid : MDifferentiableAt (𝓡 1) (𝓡 1) id p.1 := mdifferentiableAt_id
  have hprod : differential ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ)) (Prod.map id halfLineCoord) p =
      (ContinuousLinearMap.id ℝ _).prodMap (differential (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2) :=
    (((hasMFDerivAt_id (I := 𝓡 1) p.1)).prodMap hcoord.hasMFDerivAt).mfderiv.trans
      (by rw [mfderiv_id]; rfl)
  have hcomp : differential ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) (val ∘ collar) p =
      (differential ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) planeCollar (p.1, halfLineCoord p.2)).comp
        (differential ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ)) (Prod.map id halfLineCoord) p) :=
    differential_comp (f := Prod.map id halfLineCoord)
      ((isLocalDiffeomorph_planeCollar _).mdifferentiableAt (by simp))
      (hid.prodMap hcoord)
  have hbij : Bijective (differential ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) (val ∘ collar) p) := by
    rw [hcomp, hprod]
    exact (bijective_differential (isLocalDiffeomorph_planeCollar _) (by simp)).comp
      (bijective_id.prodMap hd)
  rw [differential_comp ((contMDiff_val _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_collar p).mdifferentiableAt (by simp))] at hbij
  exact ((bijective_differential (isLocalDiffeomorph_collar p) (by simp)).of_comp_iff _).1 hbij

/-- The height `(1 + c ‖z‖²) / 2`. -/
def height (c : ℝ) (z : CollaredDisc) : ℝ :=
  (1 + c * ‖val z‖ ^ 2) / 2

theorem hasFDerivAt_height (c : ℝ) (w : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ (1 + c * ‖w‖ ^ 2) / 2) (c • innerSL ℝ w) w := by
  have h := (((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul c).const_add 1).const_mul
    (2 : ℝ)⁻¹
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun u ↦ by simp; ring)
  ext v
  simp
  ring

theorem isCriticalPoint_height_iff {c : ℝ} (hc : c ≠ 0) {z : CollaredDisc} :
    IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) (height c) z ↔ val z = 0 := by
  rw [show height c = (fun w : ℂ ↦ (1 + c * ‖w‖ ^ 2) / 2) ∘ val from rfl,
    isCriticalPoint_comp_iff ((contMDiff_val z).mdifferentiableAt (by simp))
      (bijective_differential_val z).2 (hasFDerivAt_height c _).differentiableAt,
    (hasFDerivAt_height c _).fderiv, smul_eq_zero_iff_right hc]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  exact inner_self_eq_zero.1 (DFunLike.congr_fun h (val z))

theorem isNondegenerateCriticalPoint_height {c : ℝ} (hc : c ≠ 0) {z : CollaredDisc}
    (hz : val z = 0) : IsNondegenerateCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) (height c) z := by
  have hg : ContDiff ℝ 2 fun w : ℂ ↦ (1 + c * ‖w‖ ^ 2) / 2 :=
    (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).div_const 2
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := c • innerSL ℝ
  have hL : fderiv ℝ (fun w : ℂ ↦ (1 + c * ‖w‖ ^ 2) / 2) = L :=
    funext fun w ↦ (hasFDerivAt_height c w).fderiv
  refine isNondegenerateCriticalPoint_comp (isInteriorPoint_of_norm_lt (by simp [hz]))
    ((contMDiff_val z).of_le (WithTop.coe_le_coe.2 le_top)) (bijective_differential_val z)
    hg.contDiffAt (by rw [hL, hz, map_zero]) fun u hu ↦ ?_
  rw [hL, L.fderiv] at hu
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 (hu u : c * ⟪u, u⟫ = 0)).resolve_left hc)

theorem contMDiff_height (c : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (height c) :=
  ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).div_const 2).contMDiff.comp
    contMDiff_val

theorem isMorseFunction_height {c : ℝ} (hc : c ≠ 0) :
    IsMorseFunction ((𝓡 1).prod (𝓡∂ 1)) (height c) :=
  ⟨contMDiff_height c, fun _ hz ↦
    isNondegenerateCriticalPoint_height hc ((isCriticalPoint_height_iff hc).1 hz)⟩

/-- The disc has exactly one critical point of a height: its centre. -/
theorem existsUnique_isCriticalPoint_height {c : ℝ} (hc : c ≠ 0) :
    ∃! z, IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) (height c) z := by
  refine ⟨⟨0, by simp⟩, (isCriticalPoint_height_iff hc).2 rfl, fun z hz ↦ ?_⟩
  exact val_injective ((isCriticalPoint_height_iff hc).1 hz)

theorem height_center {c : ℝ} (hc : c ≠ 0) {z : CollaredDisc}
    (hz : IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) (height c) z) : height c z = 1 / 2 := by
  simp [height, (isCriticalPoint_height_iff hc).1 hz]

theorem norm_val_sq_eq_one_iff {z : CollaredDisc} :
    ‖val z‖ ^ 2 = 1 ↔ z ∈ collar '' {p | p.2 = 0} := by
  rw [← setOf_norm_val_eq_one]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)

/-- `(1 + ‖z‖²) / 2` is adapted to the disc as a cobordism from nothing to the circle. -/
theorem isAdaptedMorseFunction_height_one :
    IsAdaptedMorseFunction ((𝓡 1).prod (𝓡∂ 1)) (height 1) ∅ (collar '' {p | p.2 = 0}) where
  isMorse := isMorseFunction_height one_ne_zero
  mem_Icc z := by
    have := sq_nonneg ‖val z‖
    have : ‖val z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_val_le z)
    constructor <;> simp only [height] <;> linarith
  preimage_zero := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, height, mem_empty_iff_false, iff_false]
    have := sq_nonneg ‖val z‖
    intro h
    linarith
  preimage_one := by
    ext z
    rw [← norm_val_sq_eq_one_iff, mem_preimage, mem_singleton_iff, height]
    constructor <;> intro h <;> linarith
  boundary_eq := by rw [boundary_eq, empty_union]
  finite_criticalPoints := Set.Subsingleton.finite fun _ hz _ hw ↦
    (existsUnique_isCriticalPoint_height one_ne_zero).unique hz hw
  injOn_criticalPoints _ hz _ hw _ :=
    (existsUnique_isCriticalPoint_height one_ne_zero).unique hz hw
  criticalValue_mem_Ioo hz := by rw [height_center one_ne_zero hz]; norm_num

/-- `(1 - ‖z‖²) / 2` is adapted to the disc as a cobordism from the circle to nothing. -/
theorem isAdaptedMorseFunction_height_neg_one :
    IsAdaptedMorseFunction ((𝓡 1).prod (𝓡∂ 1)) (height (-1)) (collar '' {p | p.2 = 0}) ∅ where
  isMorse := isMorseFunction_height (neg_ne_zero.2 one_ne_zero)
  mem_Icc z := by
    have := sq_nonneg ‖val z‖
    have : ‖val z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_val_le z)
    constructor <;> simp only [height] <;> linarith
  preimage_zero := by
    ext z
    rw [← norm_val_sq_eq_one_iff, mem_preimage, mem_singleton_iff, height]
    constructor <;> intro h <;> linarith
  preimage_one := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, height, mem_empty_iff_false, iff_false]
    have := sq_nonneg ‖val z‖
    intro h
    linarith
  boundary_eq := by rw [boundary_eq, union_empty]
  finite_criticalPoints := Set.Subsingleton.finite fun _ hz _ hw ↦
    (existsUnique_isCriticalPoint_height (neg_ne_zero.2 one_ne_zero)).unique hz hw
  injOn_criticalPoints _ hz _ hw _ :=
    (existsUnique_isCriticalPoint_height (neg_ne_zero.2 one_ne_zero)).unique hz hw
  criticalValue_mem_Ioo hz := by rw [height_center (neg_ne_zero.2 one_ne_zero) hz]; norm_num

/-- The orientation of the disc for which its inclusion into the plane preserves orientation. -/
def orientation : ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) CollaredDisc :=
  (ManifoldOrientation.ofVectorSpace
    ((Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)).comap
    val (contMDiff_val.of_le (WithTop.coe_le_coe.2 le_top)) bijective_differential_val

end Manifold.CollaredDisc

end Canon
