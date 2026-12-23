/-
The linearised Seiberg-Witten equations near a line of zeros of the perturbation, in terms of pairs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatEquations
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowFrame
import Canon.Lemmas.SeibergWitten.ZeroLine.RegionIntegral
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticSymbol

/-!
# The linearised equations near a line of zeros in terms of pairs

In the coordinates of a flat region near a line of zeros of the perturbation a variation of a
solution is a pair of functions: its slow and its fast part. If the solution is near the solutions
on the planes across the line, then the linearised equations are nearly those of `baseHessian`. The
same is true for the formal adjoint, with the opposite direction of the time.

## Main results

* `SeibergWitten.VortexSurface.IsFlatRegion.exists_pull`: test fields in the coordinates.
* `SeibergWitten.ZeroLine.IsNearSlices.exists_pathHessian_eq`: the linearised equations at a point.
* `SeibergWitten.ZeroLine.IsNearSlices.exists_pair_eq`: a variation with compact support and its
  linearised equations as pairs.
* `SeibergWitten.ZeroLine.IsNearSlices.exists_pair_hessian`: the norms of their slow and fast parts.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.HeegaardPlug (exists_isSmoothChart)
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.ZeroLine

section Frame

variable {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} (h : IsFlatFrame v n 1 (imQ m) w) (hvm : v ⬝ᵥ m = 0)
  {s : ℝ} (hs : s = 1 ∨ s = -1)
  (a : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)))
include hs

include hvm in
/-- The slow part of a pair. -/
theorem slowHalf_halfIsometry :
    slowHalf s v (-v) n (h.halfIsometry s a) = h.halfIsometry s (WithLp.toLp 2 (a.fst, 0)) := by
  have hm : imQ m * imQ (-v) = imQ v * imQ m := by
    rw [dotProduct, Fin.sum_univ_three] at hvm
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> linarith
  exact h.slowHalf_halfIsometry hm hs a

/-- The symbol of the linearised equations in terms of pairs. -/
private theorem pathSymbol_halfIsometry :
    s • pathSymbol s 1 (h.halfIsometry s a) = h.halfIsometry (-s) a ∧
      pathSymbol s (imQ v * 1) (h.halfIsometry s a) = h.halfIsometry (-s) (staticSymbol 0 a) ∧
      pathSymbol s (imQ m) (h.halfIsometry s a) = h.halfIsometry (-s) (staticSymbol 1 a) ∧
      pathSymbol s (imQ v * imQ m) (h.halfIsometry s a) =
        h.halfIsometry (-s) (staticSymbol 2 a) := by
  rcases hs with rfl | rfl
  · simp only [(h.halfIsometry_apply _).1, (h.halfIsometry_apply _).2, one_smul]
    exact ⟨h.pathSymbol_base _ _, h.pathSymbol_base_I _ _, h.pathSymbol_normal _ _,
      h.pathSymbol_normal_I _ _⟩
  · simp only [(h.halfIsometry_apply _).1, (h.halfIsometry_apply _).2, neg_neg]
    refine ⟨?_, h.adjointSymbol_base_I _ _, h.adjointSymbol_normal _ _,
      h.adjointSymbol_normal_I _ _⟩
    rw [neg_one_smul, h.adjointSymbol_base, flatPair_neg, neg_neg]

/-- The terms of order zero of the linearised equations at the solutions on the planes. -/
private theorem fieldTerm_halfIsometry (κ : ℝ) (μ : ℂ) (g : ℂ → ℝ) (z : ℂ) {Z : SpinorPair}
    (hZ : Z = flatPair v n 1 (imQ m) w !₂[realConnection g z, √(2 * κ) * profileSection g z]
      !₂[0, √(2 * κ) * betaSection μ g z]) :
    fieldTerm s n (-(2 * star Z.fst)) Z.snd (h.halfIsometry s a) =
      h.halfIsometry (-s) (staticMass κ μ g z a) := by
  have h1 (a) : fieldTerm 1 n (-(2 * star Z.fst)) Z.snd (h.halfIsometry 1 a) =
      h.halfIsometry (-1) (staticMass κ μ g z a) := by
    rw [(h.halfIsometry_apply _).1, (h.halfIsometry_apply _).2, hZ, h.fieldTerm_eq]
    congr 1 <;> ext i <;> fin_cases i <;> simp [staticMass, hessian, hessianFirst, hessianSecond,
      adjointLinearised, linearised, bracketFirst, dbar, del, wirtinger, wirtingerBar] <;> ring
  rcases hs with rfl | rfl
  · exact h1 a
  · refine ext_inner_right ℝ fun b => ?_
    obtain ⟨b, rfl⟩ := (h.halfIsometry 1).surjective b
    rw [inner_fieldTerm, neg_neg, h1, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.inner_map_map, inner_staticMass]

end Frame

/-- The linearised equations in dimension four in terms of their symbol. -/
theorem baseHessian_eq (κ : ℝ) (μ : ℂ) (g : ℂ → ℂ → ℝ)
    {X : ℂ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))} {b z : ℂ}
    (hX : DifferentiableAt ℝ X (b, z)) :
    baseHessian κ μ g (fun b z => (X (b, z)).fst) (fun b z => (X (b, z)).snd) b z =
      fderiv ℝ X (b, z) (1, 0) + staticSymbol 0 (fderiv ℝ X (b, z) (I, 0)) +
        staticSymbol 1 (fderiv ℝ X (b, z) (0, 1)) + staticSymbol 2 (fderiv ℝ X (b, z) (0, I)) +
          staticMass κ μ (g b) z (X (b, z)) := by
  have h1 : HasFDerivAt (fun b => X (b, z)) _ b :=
    HasFDerivAt.comp (f := fun b => (b, z)) b hX.hasFDerivAt (hasFDerivAt_prodMk_left b z)
  have h2 : HasFDerivAt (fun z => X (b, z)) _ z :=
    HasFDerivAt.comp (f := fun z => (b, z)) z hX.hasFDerivAt (hasFDerivAt_prodMk_right b z)
  have h3 (L : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ]
      EuclideanSpace ℂ (Fin 2)) (v : ℂ) :
      fderiv ℝ (fun b => L (X (b, z))) b v = L (fderiv ℝ X (b, z) (v, 0)) :=
    congrArg (· v) (L.hasFDerivAt.comp b h1).fderiv
  have h4 (L : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ] ℂ) (v : ℂ) :
      fderiv ℝ (fun z => L (X (b, z))) z v = L (fderiv ℝ X (b, z) (0, v)) :=
    congrArg (· v) (L.hasFDerivAt.comp z h2).fderiv
  have hb (v : ℂ) : fderiv ℝ (fun b => (X (b, z)).fst) b v = (fderiv ℝ X (b, z) (v, 0)).fst ∧
      fderiv ℝ (fun b => (X (b, z)).snd) b v = (fderiv ℝ X (b, z) (v, 0)).snd :=
    ⟨h3 (WithLp.fstL 2 ℝ _ _) v, h3 (WithLp.sndL 2 ℝ _ _) v⟩
  have hf (i : Fin 2) (v : ℂ) :
      fderiv ℝ (fun z => (X (b, z)).fst i) z v = (fderiv ℝ X (b, z) (0, v)).fst i :=
    h4 (((EuclideanSpace.proj i).restrictScalars ℝ).comp (WithLp.fstL 2 ℝ _ _)) v
  have hs (i : Fin 2) (v : ℂ) :
      fderiv ℝ (fun z => (X (b, z)).snd i) z v = (fderiv ℝ X (b, z) (0, v)).snd i :=
    h4 (((EuclideanSpace.proj i).restrictScalars ℝ).comp (WithLp.sndL 2 ℝ _ _)) v
  refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;>
    simp [baseHessian, staticMass, staticSymbol, hessian, hessianFirst, hessianSecond,
      adjointLinearised, linearised, bracketFirst, dbar, del, wirtinger, wirtingerBar, hb, hf,
      hs] <;> ring

/-- The terms of order zero at two pairs. -/
private theorem fieldTerm_sub_fieldTerm (s : ℝ) (n : Fin 3 → ℝ) (a a' φ φ' : ℍ[ℝ])
    (V : SpinorPair) :
    fieldTerm s n a φ V - fieldTerm s n a' φ' V = fieldTerm s n (a - a') (φ - φ') V := by
  rw [fieldTerm, fieldTerm, fieldTerm, massTerm_apply, massTerm_apply, massTerm_apply]
  refine pair_ext ?_ ?_
  · simp [mul_sub, sub_mul]
  · simp [mul_sub, sub_mul]
    module

section Pull

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v m : Fin 3 → ℝ}
  {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y}

/-- Test fields over a flat region in the coordinates, at the times `s t`. -/
theorem _root_.SeibergWitten.VortexSurface.IsFlatRegion.exists_pull {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (hf : IsFlatRegion e v m D f)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hi : InjOn f D) {s : ℝ} (hs : s * s = 1) {V : ℝ → Y → W}
    (hV : IsTestField {q : ℝ × Y | q.2 ∈ f '' D} V) :
    ∃ G : ℂ × ℂ → W, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      (∀ b z : ℂ, (b.im, z) ∈ D → G (b, z) = V (s * b.re) (f (b.im, z))) ∧
        ∀ b z : ℂ, (b.im, z) ∉ D → G =ᶠ[𝓝 (b, z)] 0 := by
  classical
  obtain ⟨F, hF, hFs, hFf⟩ := exists_isSmoothChart (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓡 3) hf.isOpen hi
    fun p hp => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
        (eventually_of_mem (hf.isOpen.mem_nhds hp) fun q hq => hf.contMDiffAt hq)
          (hf.isInvertible_mfderiv (he := he) hp).bijective
  set K := tsupport fun q : ℝ × Y => V q.1 q.2
  let r (q : ℝ × Y) : ℂ × ℂ := (⟨s * q.1, (F.symm q.2).1⟩, (F.symm q.2).2)
  have hKF (q : ℝ × Y) (hq : q ∈ K) : q.2 ∈ F.target := by
    rw [← F.image_source_eq_target, hFs, hFf]
    exact hV.2.2 hq
  have hr : ContinuousOn r K := by
    have h1 : ContinuousOn (fun q : ℝ × Y => F.symm q.2) K :=
      F.continuousOn_symm.comp continuousOn_snd hKF
    exact (equivRealProdCLM.symm.continuous.comp_continuousOn
      ((continuousOn_const.mul continuousOn_fst).prodMk h1.fst)).prodMk h1.snd
  have hK : IsCompact (r '' K) := hV.2.1.isCompact.image_of_continuousOn hr
  let G (p : ℂ × ℂ) : W := if (p.1.im, p.2) ∈ D then V (s * p.1.re) (f (p.1.im, p.2)) else 0
  have h0 (p : ℂ × ℂ) (hp : p ∉ r '' K) : G p = 0 := by
    by_cases h1 : (p.1.im, p.2) ∈ D
    · rw [show G p = _ from if_pos h1]
      by_contra h2
      refine hp ⟨(s * p.1.re, f (p.1.im, p.2)), subset_tsupport _ h2, ?_⟩
      have h3 : F.symm (f (p.1.im, p.2)) = (p.1.im, p.2) := by
        rw [← hFf]
        exact F.left_inv (hFs ▸ h1)
      simp only [r, h3, ← mul_assoc, hs, one_mul]
    · exact if_neg h1
  have h1 (b z : ℂ) (h : (b.im, z) ∉ D) : G =ᶠ[𝓝 (b, z)] 0 := by
    refine eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds ?_) h0
    rintro ⟨q, hq, h2⟩
    have h3 := F.map_target (hKF q hq)
    rw [hFs] at h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact h h3
  refine ⟨G, contDiff_iff_contDiffAt.2 fun p => ?_, .intro hK h0, fun b z h => if_pos h, h1⟩
  by_cases h : (p.1.im, p.2) ∈ D
  · have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => (p.1.im, p.2) :=
      (imCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => s * p.1.re :=
      contDiff_const.mul (reCLM.contDiff.comp contDiff_fst)
    have h4 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun p : ℂ × ℂ => (s * p.1.re, f (p.1.im, p.2))) p :=
      h3.contMDiff.contMDiffAt.prodMk ((hf.contMDiffAt h).comp p h2.contMDiff.contMDiffAt)
    refine (hV.1.contMDiffAt.comp p h4).contDiffAt.congr_of_eventuallyEq ?_
    exact eventually_of_mem ((hf.isOpen.preimage h2.continuous).mem_nhds h) fun q hq => if_pos hq
  · exact contDiffAt_const.congr_of_eventuallyEq (h1 p.1 p.2 h)

end Pull

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
  {f : ℝ × ℂ → Y} {κ ε : ℝ} {μ : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
  (h : IsNearSlices he u v m n w D f κ ε μ c g A φ)
  (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {s : ℝ} (hs : s = 1 ∨ s = -1)
  {V : ℝ → Y → SpinorPair}
include hu hs

/-- **The linearised equations in terms of pairs**, at a point. -/
theorem IsNearSlices.exists_pathHessian_eq
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun q : ℝ × Y => V q.1 q.2)
    {X : ℂ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
    (hX : ∀ b z : ℂ, (b.im, z) ∈ D →
      V (s * b.re) (f (b.im, z)) = h.isFlatFrame.halfIsometry s (X (b, z)))
    {b z : ℂ} (hb : (b.im, z) ∈ D) :
    ∃ S, pathHessian he u s A φ V (s * b.re) (f (b.im, z)) = h.isFlatFrame.halfIsometry (-s) S ∧
      ‖S - baseHessian κ μ (fun b => g b.im) (fun b z => (X (b, z)).fst)
        (fun b z => (X (b, z)).snd) b z‖ ≤ 6 * ε * ‖betaSection μ (g b.im) z‖ * ‖X (b, z)‖ := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hf := h.isFlatRegion
  set i := h.isFlatFrame.halfIsometry s
  set j := h.isFlatFrame.halfIsometry (-s)
  -- the variation in the coordinates
  set G : ℂ × ℂ → SpinorPair := fun p => V (s * p.1.re) (f (p.1.im, p.2)) with hG
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => (p.1.im, p.2) :=
    (imCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have h2 : G =ᶠ[𝓝 (b, z)] fun p => i (X p) :=
    eventually_of_mem ((hf.isOpen.preimage h1.continuous).mem_nhds hb) fun p hp => hX p.1 p.2 hp
  have hGd : DifferentiableAt ℝ G (b, z) := by
    have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => s * p.1.re :=
      contDiff_const.mul (reCLM.contDiff.comp contDiff_fst)
    have h4 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun p : ℂ × ℂ => (s * p.1.re, f (p.1.im, p.2))) (b, z) :=
      h3.contMDiff.contMDiffAt.prodMk (ContMDiffAt.comp (g := f) (f := fun p => (p.1.im, p.2))
        (b, z) (hf.contMDiffAt hb) h1.contMDiff.contMDiffAt)
    exact (hV.contMDiffAt.comp _ h4).contDiffAt.differentiableAt (by simp)
  have hXd : DifferentiableAt ℝ X (b, z) := by
    refine (i.symm.differentiableAt.comp (b, z) hGd).congr_of_eventuallyEq ?_
    filter_upwards [h2] with p hp
    rw [Function.comp_apply, hp, i.symm_apply_apply]
  set L := fderiv ℝ X (b, z) with hL
  have hGL : HasFDerivAt G ((i.toContinuousLinearEquiv : _ →L[ℝ] SpinorPair).comp L) (b, z) :=
    (i.toContinuousLinearEquiv.hasFDerivAt.comp (b, z) hXd.hasFDerivAt).congr_of_eventuallyEq h2
  -- its derivatives
  let σ : ℂ →L[ℝ] ℂ := (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp ((s • reCLM).prod imCLM)
  have hσ (a : ℂ) : σ a = ⟨s * a.re, a.im⟩ := rfl
  have h3 (v : ℂ) : fderiv ℝ (fun a : ℂ => V a.re (f (a.im, z))) ⟨s * b.re, b.im⟩ v =
      i (L (σ v, 0)) := by
    have h4 : (fun a : ℂ => V a.re (f (a.im, z))) = fun a => G (σ a, z) := funext fun a => by
      simp only [hG, hσ, ← mul_assoc, hss, one_mul]
    have h5 : σ ⟨s * b.re, b.im⟩ = b := by simp [hσ, ← mul_assoc, hss]
    have h6 : HasFDerivAt (fun a => G (σ a, z)) _ ⟨s * b.re, b.im⟩ :=
      HasFDerivAt.comp (g := G) (f := fun a => (σ a, z)) _ (h5.symm ▸ hGL)
        (σ.hasFDerivAt.prodMk (hasFDerivAt_const z _))
    rw [h4, h6.fderiv]
    rfl
  have h4 (v : ℂ) : fderiv ℝ (fun z : ℂ => V (s * b.re) (f (b.im, z))) z v = i (L (0, v)) := by
    have h5 : HasFDerivAt (fun z => G (b, z)) _ z :=
      HasFDerivAt.comp (g := G) (f := fun z => (b, z)) z hGL (hasFDerivAt_prodMk_right b z)
    exact congrArg (· v) h5.fderiv
  have h5 := hf.pathHessian_eq hu h.direction_eq (s := s) (A := A) (φ := φ) (V := V)
    (b := ⟨s * b.re, b.im⟩) (z := z) hb (hV.mdifferentiableAt (by simp))
  have h6 : L (σ 1, 0) = s • L (1, 0) := by
    rw [← map_smul]
    exact congrArg L (Prod.ext (by simp [hσ, Complex.ext_iff]) (smul_zero s).symm)
  have h7 : σ I = I := by simp [hσ, Complex.ext_iff]
  obtain ⟨h8, -⟩ := pathSymbol_halfIsometry h.isFlatFrame hs (L (1, 0))
  obtain ⟨-, h9, -⟩ := pathSymbol_halfIsometry h.isFlatFrame hs (L (I, 0))
  obtain ⟨-, -, h10, -⟩ := pathSymbol_halfIsometry h.isFlatFrame hs (L (0, 1))
  obtain ⟨-, -, -, h11⟩ := pathSymbol_halfIsometry h.isFlatFrame hs (L (0, I))
  have h12 : pathSymbol s 1 (i (s • L (1, 0))) = j (L (1, 0)) := by
    rw [← h8, map_smul, ← symbolBilin_apply, ← symbolBilin_apply, map_smul]
  set a := A (s * b.re) (f (b.im, z))
  set q := φ (s * b.re) (f (b.im, z))
  have h13 : pathHessian he u s A φ V (s * b.re) (f (b.im, z)) = j (L (1, 0)) +
      j (staticSymbol 0 (L (I, 0))) + j (staticSymbol 1 (L (0, 1))) +
        j (staticSymbol 2 (L (0, I))) + fieldTerm s n a q (i (X (b, z))) := by
    refine h5.trans ?_
    rw [flatHessian, h3, h3, h4, h4, h6, h7, h12, h9, h10, h11, hX b z hb]
  -- the distance from the solutions on the planes
  obtain ⟨x, y, hZ, hx, hy⟩ := h.exists_pair (s * b.re) (b.im, z) hb
  refine ⟨L (1, 0) + staticSymbol 0 (L (I, 0)) + staticSymbol 1 (L (0, 1)) +
    staticSymbol 2 (L (0, I)) + j.symm (fieldTerm s n a q (i (X (b, z)))), ?_, ?_⟩
  · rw [h13]
    simp only [map_add, j.apply_symm_apply]
  · set Z₀ := flatPair v n 1 (imQ m) w
      !₂[realConnection (g b.im) z, √(2 * κ) * profileSection (g b.im) z]
        !₂[0, √(2 * κ) * betaSection μ (g b.im) z] with hZ₀
    have h14 := fieldTerm_halfIsometry h.isFlatFrame hs (X (b, z)) κ μ (g b.im) z hZ₀
    set r := ε * ‖betaSection μ (g b.im) z‖
    have hr : 0 ≤ r := (norm_nonneg _).trans hx
    have h15 : ‖flatPair v n 1 (imQ m) w x y - Z₀‖ ≤ 2 * r := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [hZ₀, sub_eq_add_neg, ← flatPair_neg, ← flatPair_add, h.isFlatFrame.norm_flatPair_sq,
        ← sub_eq_add_neg, ← sub_eq_add_neg]
      have h16 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      have h17 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      nlinarith
    rw [← hZ] at h15
    have h16 : ‖q - Z₀.snd‖ ≤ 2 * r := (WithLp.norm_snd_le _ _).trans h15
    have h17 : ‖a - -(2 * star Z₀.fst)‖ ≤ 2 * (2 * r) := by
      have h18 : a - -(2 * star Z₀.fst) = -((2 : ℝ) • star (-(1 / 2 : ℝ) • star a - Z₀.fst)) := by
        simp [smul_sub, two_mul]
        module
      rw [h18, norm_neg, norm_smul, norm_star, Real.norm_two]
      gcongr
      exact (WithLp.norm_fst_le _ _).trans h15
    rw [baseHessian_eq κ μ _ hXd, add_sub_add_left_eq_sub, ← j.norm_map, map_sub,
      j.apply_symm_apply, ← h14, fieldTerm_sub_fieldTerm]
    refine (norm_fieldTerm_le hs h.isFlatFrame.spinorDirection _ _ _).trans ?_
    rw [i.norm_map, mul_assoc 6 ε]
    gcongr
    linarith

variable (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => A q.1 q.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => φ q.1 q.2)
  (hV : IsTestField {q : ℝ × Y | q.2 ∈ f '' D} V)
include hA hφ hV

/-- **The linearised equations in terms of pairs**, for a variation with compact support. -/
theorem IsNearSlices.exists_pair_eq :
    ∃ X S : ℂ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
      ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧ Continuous S ∧
      (∀ b z : ℂ, ‖S (b, z) - baseHessian κ μ (fun b => g b.im) (fun b z => (X (b, z)).fst)
        (fun b z => (X (b, z)).snd) b z‖ ≤ 6 * ε * ‖betaSection μ (g b.im) z‖ * ‖X (b, z)‖) ∧
      (∀ b z : ℂ, (b.im, z) ∉ D → X (b, z) = 0 ∧ S (b, z) = 0) ∧
      ∀ b z : ℂ, (b.im, z) ∈ D →
        V (s * b.re) (f (b.im, z)) = h.isFlatFrame.halfIsometry s (X (b, z)) ∧
          pathHessian he u s A φ V (s * b.re) (f (b.im, z)) =
            h.isFlatFrame.halfIsometry (-s) (S (b, z)) := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hf := h.isFlatRegion
  set i := h.isFlatFrame.halfIsometry s
  set j := h.isFlatFrame.halfIsometry (-s)
  obtain ⟨G, hG, hGc, hG1, hG0⟩ := hf.exists_pull he h.injOn hss hV
  obtain ⟨P, hP, -, hP1, hP0⟩ := hf.exists_pull he h.injOn hss
    (hf.isTestField_pathHessian hu h.direction_eq hA hφ s hV)
  have hX : ContDiff ℝ ∞ fun p => i.symm (G p) := i.symm.contDiff.comp hG
  have hi (b z : ℂ) (hb : (b.im, z) ∈ D) : V (s * b.re) (f (b.im, z)) = i (i.symm (G (b, z))) := by
    rw [i.apply_symm_apply, hG1 b z hb]
  refine ⟨fun p => i.symm (G p), fun p => j.symm (P p), hX, hGc.comp_left (map_zero i.symm),
    j.symm.continuous.comp hP.continuous, fun b z => ?_, fun b z hb => ?_, fun b z hb =>
      ⟨hi b z hb, by rw [j.apply_symm_apply, hP1 b z hb]⟩⟩
  · by_cases hb : (b.im, z) ∈ D
    · obtain ⟨S, h1, h2⟩ := h.exists_pathHessian_eq hu hs hV.1 (X := fun p => i.symm (G p)) hi hb
      obtain rfl : j.symm (P (b, z)) = S := by rw [hP1 b z hb, h1, j.symm_apply_apply]
      exact h2
    · have h1 : (fun p => i.symm (G p)) =ᶠ[𝓝 (b, z)] fun _ => 0 := by
        filter_upwards [hG0 b z hb] with p hp
        rw [hp, Pi.zero_apply, map_zero]
      rw [baseHessian_eq κ μ _ (hX.differentiable (by simp) _), h1.fderiv_eq]
      simp [(hG0 b z hb).self_of_nhds, (hP0 b z hb).self_of_nhds]
  · simp [(hG0 b z hb).self_of_nhds, (hP0 b z hb).self_of_nhds]

include h in
/-- **The linearised equations in terms of slow and fast parts**, for a variation with compact
support. -/
theorem IsNearSlices.exists_pair_hessian : ∃ (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2))
    (S : ℂ → ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))),
    ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) ∧ ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) ∧
    HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) ∧
    HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) ∧ Continuous (fun p : ℂ × ℂ => S p.1 p.2) ∧
    (∀ b z, ‖S b z - baseHessian κ μ (fun b => g b.im) x y b z‖ ≤
      6 * ε * ‖betaSection μ (g b.im) z‖ * (‖x b z‖ + ‖y b z‖)) ∧
    (∀ b z : ℂ, (b.im, z) ∉ D → x b z = 0 ∧ y b z = 0 ∧ S b z = 0) ∧
    ∀ b z : ℂ, (b.im, z) ∈ D →
      ‖slowHalf s v (-v) n (V (s * b.re) (f (b.im, z)))‖ = ‖x b z‖ ∧
      ‖V (s * b.re) (f (b.im, z)) - slowHalf s v (-v) n (V (s * b.re) (f (b.im, z)))‖ = ‖y b z‖ ∧
      ‖pathHessian he u s A φ V (s * b.re) (f (b.im, z))‖ = ‖S b z‖ := by
  obtain ⟨X, S, hX, hXc, hS, h1, h2, h3⟩ := h.exists_pair_eq hu hs hA hφ hV
  let p := WithLp.fstL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
  let q := WithLp.sndL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
  refine ⟨fun b z => (X (b, z)).fst, fun b z => (X (b, z)).snd, fun b z => S (b, z),
    p.contDiff.comp hX, q.contDiff.comp hX, hXc.comp_left (map_zero p), hXc.comp_left (map_zero q),
    hS, fun b z => (h1 b z).trans ?_, fun b z hb => ?_, fun b z hb => ?_⟩
  · by_cases hb : (b.im, z) ∈ D
    · obtain ⟨x, -, -, hx, -⟩ := h.exists_pair 0 (b.im, z) hb
      have h4 : 0 ≤ 6 * ε * ‖betaSection μ (g b.im) z‖ := by
        have := (norm_nonneg _).trans hx
        nlinarith
      refine mul_le_mul_of_nonneg_left ?_ h4
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [WithLp.prod_norm_sq_eq_of_L2]
      nlinarith [norm_nonneg (X (b, z)).fst, norm_nonneg (X (b, z)).snd]
    · simp [h2 b z hb]
  · simp [h2 b z hb]
  · rw [(h3 b z hb).1, (h3 b z hb).2, LinearIsometryEquiv.norm_map,
      slowHalf_halfIsometry _ h.isFlatRegion.dotProduct_eq_zero hs, ← map_sub,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    have h4 : X (b, z) - WithLp.toLp 2 ((X (b, z)).fst, 0) = WithLp.toLp 2 (0, (X (b, z)).snd) :=
      WithLp.ofLp_injective 2 (Prod.ext (sub_self _) (sub_zero _))
    exact ⟨WithLp.norm_toLp_fst .., h4 ▸ WithLp.norm_toLp_snd .., rfl⟩

end SeibergWitten.ZeroLine
