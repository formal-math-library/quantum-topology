/-
Fields with conjugate directions are homologous.
-/
import Canon.Lemmas.EulerStructure.FrameField
import Canon.Lemmas.FloerAnalysis.SpinClass.HomotopyOffFinite
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.SpinorConjugation

/-!
# Conjugate directions give homologous fields

On a closed three-manifold with a frame, two fields without zeros whose directions are conjugate
by a map to the unit quaternions are homologous: such a map is homotopic to the constant `1`
through quaternions which vanish at finitely many points only, and off these points the conjugated
direction joins the two fields.  This is the converse of
`SeibergWitten.exists_conjugating_of_homologous`.

## Main results

* `SeibergWitten.isRelativeVectorField_of_contMDiff`: smooth fields without zeros are relative
  vector fields.
* `SeibergWitten.homologous_of_conjugation`: the converse.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Quaternion Manifold Matrix

noncomputable section

namespace SeibergWitten

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {u v : (x : M) → TangentSpace (𝓡 3) x}

/-- A smooth field without zeros on a manifold without boundary is a relative vector field. -/
theorem isRelativeVectorField_of_contMDiff
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) (hu0 : ∀ x, u x ≠ 0) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u := by
  refine ⟨hu.continuous, hu0, fun x hx => ?_⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact absurd hx (notMem_empty x)

/-- The conjugated vector depends continuously on both arguments. -/
theorem continuous_conjVec {X : Type*} [TopologicalSpace X] {G : X → ℍ[ℝ]} {w : X → Fin 3 → ℝ}
    (hG : Continuous G) (hw : Continuous w) : Continuous fun x => conjVec (G x) (w x) := by
  have hq : Continuous fun x => imQ (w x) := by
    have h : ∀ c : Fin 3 → ℝ, imQ c = c 0 • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) +
        c 1 • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) + c 2 • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := fun c => by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    simp only [h]
    exact (((continuous_apply 0).comp hw).smul continuous_const).add
      (((continuous_apply 1).comp hw).smul continuous_const) |>.add
      (((continuous_apply 2).comp hw).smul continuous_const)
  exact imVecCLM.continuous.comp ((hG.star.mul hq).mul hG)

variable [T2Space M] [CompactSpace M]

/-- **Fields with conjugate directions are homologous.** -/
theorem homologous_of_conjugation
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) (hv0 : ∀ x, v x ≠ 0)
    {g : M → ℍ[ℝ]} (hg : Continuous g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x) :
    SmoothEulerStructure.Homologous (𝓡 3) v u := by
  set G : M → ℝ × EuclideanSpace ℝ (Fin 3) := fun x =>
    ((g x).re, WithLp.toLp 2 ![(g x).imI, (g x).imJ, (g x).imK]) with hGdef
  have hG : Continuous G := by
    refine (Quaternion.continuous_re.comp hg).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact Quaternion.continuous_imI.comp hg
    · exact Quaternion.continuous_imJ.comp hg
    · exact Quaternion.continuous_imK.comp hg
  have hG0 : ∀ x, G x ≠ 0 := fun x h0 => by
    have h1 := congrArg Prod.fst h0
    have h2 : ∀ i, (G x).2 i = 0 := fun i => by rw [h0]; rfl
    have ha := h2 0
    have hb := h2 1
    have hc := h2 2
    simp only [hGdef, Prod.fst_zero] at h1 ha hb hc
    have := hg1 x
    simp [Quaternion.normSq_def', h1] at this ha hb hc
    simp [ha, hb, hc] at this
  obtain ⟨S, H, hS, hH, hH01, hH0⟩ :=
    FloerAnalysis.SpinClass.exists_homotopy_one_off_finite hG hG0
  set q : ℝ → M → ℍ[ℝ] := fun t x =>
    ⟨(H t x).1, (H t x).2 0, (H t x).2 1, (H t x).2 2⟩ with hqdef
  have hq : Continuous fun p : ℝ × M => q p.1 p.2 := by
    have hc : ∀ i, Continuous fun p : ℝ × M => (H p.1 p.2).2 i := fun i =>
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hH.snd
    have he4 : (fun p : ℝ × M => q p.1 p.2) = fun p : ℝ × M =>
        (H p.1 p.2).1 • (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) + (H p.1 p.2).2 0 • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) +
          (H p.1 p.2).2 1 • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) +
            (H p.1 p.2).2 2 • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
      funext p
      ext <;> simp [hqdef]
    rw [he4]
    exact (((hH.fst.smul continuous_const).add ((hc 0).smul continuous_const)).add
      ((hc 1).smul continuous_const)).add ((hc 2).smul continuous_const)
  have hq0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ S, q t x ≠ 0 := fun t ht x hx h0 => by
    refine hH0 t ht x hx (Prod.ext ?_ (PiLp.ext fun i => ?_))
    · exact congrArg QuaternionAlgebra.re h0
    · fin_cases i
      · exact congrArg QuaternionAlgebra.imI h0
      · exact congrArg QuaternionAlgebra.imJ h0
      · exact congrArg QuaternionAlgebra.imK h0
  have hq01 : ∀ x, q 0 x = g x ∧ q 1 x = 1 := fun x => by
    constructor <;> ext <;> simp [hqdef, (hH01 x).1, (hH01 x).2, hGdef]
  -- the lengths in the frame
  set N : ((x : M) → TangentSpace (𝓡 3) x) → M → ℝ :=
    fun w x => Real.sqrt (∑ j, he.coeff j x (w x) ^ 2) with hNdef
  have hN : ∀ {w : (x : M) → TangentSpace (𝓡 3) x},
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M)) →
        Continuous (N w) := fun {w} hw =>
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp
        ((Manifold.continuous_frame_coeff_totalSpace he).comp hw.continuous)).pow 2)
  have hNpos : ∀ {w : (x : M) → TangentSpace (𝓡 3) x}, (∀ x, w x ≠ 0) → ∀ x, 0 < N w x :=
    fun {w} hw x => Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _)
      (sum_sq_coeff_ne_zero he (hw x)).symm)
  have hNdir : ∀ {w : (x : M) → TangentSpace (𝓡 3) x}, (∀ x, w x ≠ 0) → ∀ x,
      w x = ∑ j, (N w x * direction he w x j) • e j x := fun {w} hw x => by
    conv_lhs => rw [he.coeff_sum_eq w (mem_univ x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := (hNpos hw x).ne'
    simp only [hNdef] at h1 ⊢
    rw [direction, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
  set c : ℝ × M → Fin 3 → ℝ := fun p => ((1 - p.1) * N v p.2 + p.1 * N u p.2) •
    conjVec (q p.1 p.2) (direction he u p.2) with hcdef
  have hc : Continuous c :=
    (((continuous_const.sub continuous_fst).mul ((hN hv).comp continuous_snd)).add
      (continuous_fst.mul ((hN hu).comp continuous_snd))).smul
      (continuous_conjVec hq ((contMDiff_direction he u hu hu0).continuous.comp continuous_snd))
  have hec : ∀ j, Continuous fun p : ℝ × M => (⟨p.2, e j p.2⟩ : TangentBundle (𝓡 3) M) :=
    fun j => (SmoothEulerStructure.isRelativeVectorField_frame he j).1.comp continuous_snd
  refine FloerAnalysis.SpinClass.homologous_of_homotopy_off_finite
    (isRelativeVectorField_of_contMDiff hv hv0) (isRelativeVectorField_of_contMDiff hu hu0) hS
    (H := fun t x => ∑ j, c (t, x) j • e j x) ?_ (fun t ht x hx h0 => ?_) fun x _ => ?_
  · refine Continuous.continuousOn ?_
    simp only [Fin.sum_univ_three]
    have h01 := Manifold.continuous_tangent_smul_add_smul (p := fun p : ℝ × M => p.2)
      (hec 0) (hec 1) ((continuous_apply 0).comp hc) ((continuous_apply 1).comp hc)
    simpa using Manifold.continuous_tangent_smul_add_smul (p := fun p : ℝ × M => p.2)
      h01 (hec 2) (continuous_const (y := (1 : ℝ))) ((continuous_apply 2).comp hc)
  · have hz : c (t, x) = 0 := funext fun j =>
      Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ x)) _ h0 j
    have hs : 0 < (1 - t) * N v x + t * N u x := by
      rcases ht.1.eq_or_lt with rfl | h1
      · simpa using hNpos hv0 x
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) (hNpos hv0 x).le)
          (mul_pos h1 (hNpos hu0 x))
    have hcv := congrArg (fun w => w ⬝ᵥ w) ((smul_eq_zero.1 hz).resolve_left hs.ne')
    simp only [conjVec_dotProduct_conjVec, dotProduct_direction_self he u (hu0 x),
      zero_dotProduct, mul_one, pow_eq_zero_iff two_ne_zero, normSq_eq_zero] at hcv
    exact hq0 t ht x hx hcv
  · constructor
    · rw [hNdir hv0 x]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hcdef, (hq01 x).1, ← direction_eq_conjVec h x]
    · rw [hNdir hu0 x]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : conjVec 1 (direction he u x) = direction he u x := by
        simp [conjVec, imVec_imQ]
      simp [hcdef, (hq01 x).2, h1]

end SeibergWitten

end
