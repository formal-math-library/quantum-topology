/-
Frames for functions on the strips of a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestPotential
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripAxis
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSheets

/-!
# The page frame of a generator

A generator consists of `g` points, and its surface of `g` strips. The frames that define the signs
of the generator give frames for functions with values in `ℂ^g` on these strips. Near the left edge
the components belong to the curves `b`, near the right edge to the curves `a`.

## Main results

* `SeibergWitten.HeegaardPlug.IsCornerFrame.exists_isPageFrame`: the page frame of a label.
* `SeibergWitten.HeegaardPlug.StripSigns.exists_isPageFrame`: **the page frame of a constant disc**
  over the wide strip.
-/

open Complex FloerAnalysis FloerAnalysis.BP FloerAnalysis.GenericCurves FloerAnalysis.Orientation
open FloerAnalysis.TR HeegaardFloer HeegaardFloer.ClassMaslov Metric FurtherProofs.InstantonKnot
open Set SymmetricProductSpace
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Frames

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {a b : Fin g → Circle → S}
  {F : FramedTori (d := g) (torus (range ∘ a)) (torus (range ∘ b))}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {w δ ℓ : ℝ}
  {Γ : SymmetricProductSpace S g → ℤ → ℝ → ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
  {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {τ : Fin g ≃ Fin g} {u : Fin g → ℂ}

/-- The frames of the two collars at a generator. -/
private theorem tupleFrame_inl
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j))
    (hδ : 0 < δ) (hu : ∀ i, IsCorner P ν x i (τ i) (u i)) (v : Fin g → ℂ) :
    tupleFrame (fun i => P (.inl i)) (fun i z => (√(ν (.inl i) (z, 0)).im)⁻¹)
        (fun i => x (.inl i)) v =
      tupleFrame (fun i => P (.inr i)) (fun i z => (√(ν (.inr i) (z, 0)).im)⁻¹)
        (fun i => x (.inr i)) fun i => (u (τ.symm i))⁻¹ * v (τ.symm i) := by
  have h0 (j : Fin g ⊕ Fin g) : |((x j : ℝ) : ℂ).im| < δ := by rwa [ofReal_im, abs_zero]
  have h1 : (fun i => P (.inl i) (x (.inl i))) = (fun i => P (.inr i) (x (.inr i))) ∘ τ :=
    funext fun i => (hu i).eq
  have hd (j : Fin g ⊕ Fin g) : discDeriv (P j) (x j) =
      fderiv ℝ (fun z => chartAt ℂ (P j (x j)) (P j z)) (x j) := by
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) (x j) :=
      ((hP j).1.contMDiffOn.contMDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (h0 j))).mdifferentiableAt (by simp)
    exact h2.mfderiv.trans (by simp [writtenInExtChartAt]; rfl)
  have h2 (i : Fin g) : ((√(ν (.inl i) (x (.inl i), 0)).im)⁻¹ : ℝ) *
      discDeriv (P (.inl i)) (x (.inl i)) 1 * u i =
        ((√(ν (.inr (τ i)) (x (.inr (τ i)), 0)).im)⁻¹ : ℝ) *
          discDeriv (P (.inr (τ i))) (x (.inr (τ i))) 1 := by
    have h3 : discDeriv (P (.inl i)) (x (.inl i)) (collarFrame (ν (.inl i)) (x (.inl i)) (u i)) =
        discDeriv (P (.inr (τ i))) (x (.inr (τ i)))
          (collarFrame (ν (.inr (τ i))) (x (.inr (τ i))) 1) := by
      rw [hd, hd, ← (hu i).eq, ← (hu i).frame 1, mul_one]
    exact ((hP (.inl i)).2.discDeriv_apply (h0 _) _ _).symm.trans (h3.trans
      (((hP (.inr (τ i))).2.discDeriv_apply (h0 _) _ 1).trans (mul_one _)))
  have h3 (P' : Fin g → ℂ → S) (c' : Fin g → ℂ → ℝ) (z v : Fin g → ℂ) : tupleFrame P' c' z v =
      quotientDeriv SymmetricProductSpace.mk (fun i => P' i (z i))
        fun i => c' i (z i) * discDeriv (P' i) (z i) 1 * v i := rfl
  rw [h3, h3, h1]
  refine Eq.trans ?_ (quotientDeriv_comp_perm
    (SymmetricProductSpace.contMDiff_mk.mdifferentiable one_ne_zero)
    SymmetricProductSpace.mk_eq_mk_iff (fun i => P (.inr i) (x (.inr i))) τ _)
  refine congrArg _ (funext fun i => ?_)
  have h4 : u i ≠ 0 := fun h => (hu i).im_ne_zero (by rw [h, zero_im])
  simp only [Function.comp_apply, τ.symm_apply_apply, ← h2]
  field_simp

/-- **The page frame of a label** `(y, k)`. It gives the motions of the points of `y` in the frame
of the label, by vectors of the collars `.inr (τ i)`. Its derivative is the potential of the
label. -/
theorem IsCornerFrame.exists_isPageFrame (hΓ : IsCornerFrame F P ν δ ℓ Γ) (hℓ : ℓ ∈ Ioc 0 (1 / 2))
    (hδ : 0 < δ)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j))
    (hPd : ∀ i j, i ≠ j → zeroSign i = zeroSign j →
      Disjoint (P i '' {z | |z.im| < δ}) (P j '' {z | |z.im| < δ}))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (hx : ∀ j, P j (x j) ∈ points y)
    (hu : ∀ i, IsCorner P ν x i (τ i) (u i)) (k : ℤ) :
    let e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ
    ∃ (K : ℝ) (G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)), 1 ≤ K ∧
      VortexSurface.IsPageFrame τ (fun i => conj (u i) / u i) ℓ K
        (fun i r => if r then (u i)⁻¹ else 1) G ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℂ (Fin g),
        F.frameβ y (endRotation (shiftEnd k (F.angle y)) s (Γ y k 1 s v)) =
          tupleFrame (fun i => P (.inr i)) (fun i z => (√(ν (.inr i) (z, 0)).im)⁻¹)
            (fun i => x (.inr i)) (fun i => G s v (τ.symm i)) ∧
        G s (e.symm (frameEnd (Γ y k 1) (shiftEnd k (F.angle y)) s v)) = deriv G s v := by
  intro e
  have hW := hΓ.isFramePath hy k
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h0 (j : Fin g ⊕ Fin g) : |((x j : ℝ) : ℂ).im| < δ := by rwa [ofReal_im, abs_zero]
  have hl : ContDiffOn ℝ ∞ (Γ y k 1) (Icc 0 1) := (hW.left 1 h1m).contDiffOn_limit
  have hlu (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : IsUnit (Γ y k 1 r) := (hW.isUnit_end 1 h1m r hr).1
  -- the frame of the label
  have hF : IsUnit ((F.frameβ y).restrictScalars ℝ) :=
    ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β y hy.2)
  let Q (r : ℝ) := (F.frameβ y).restrictScalars ℝ * endRotation (shiftEnd k (F.angle y)) r *
    Γ y k 1 r
  have hQu (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : IsUnit (Q r) :=
    (hF.mul (isUnit_endRotation _ _)).mul (hlu r hr)
  have hQd : ContDiffOn ℝ ∞ Q (Icc 0 1) :=
    (contDiffOn_const.mul (contDiff_endRotation _).contDiffOn).mul hl
  have hQI (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (v : Fin g → ℂ) : Q r (I • v) = I • Q r v := by
    have h1 : Γ y k 1 r (I • v) = I • Γ y k 1 r v :=
      DFunLike.congr_fun (hW.commute 1 h1m (r, 0) ⟨hr, mem_univ _⟩).eq v
    change F.frameβ y (endRotation _ r (Γ y k 1 r (I • v))) = _
    rw [h1, endRotation_smul_I, map_smul]
    rfl
  -- near the edges it is the frame of the collars
  have hQ0 (r : ℝ) (hr : r ∈ Icc 0 ℓ) (v : Fin g → ℂ) : Q r v = tupleFrame (fun i => P (.inr i))
      (fun i z => (√(ν (.inr i) (z, 0)).im)⁻¹) (fun i => x (.inr i)) v := by
    have h1 : y = SymmetricProductSpace.mk fun i => P (.inr i) (x (.inr i)) :=
      eq_mk_of_mem_collars hPd Sum.inr_injective (ς := -1) (fun _ => rfl) (z := fun j => (x j : ℂ))
        fun i => ⟨h0 _, hx _⟩
    have h2 := hΓ.edge_zero (z := fun i => x (.inr i)) (fun i => h0 _) (h1 ▸ hy) k hr
    rw [← h1] at h2
    exact congrFun h2 v
  have hQ1 (r : ℝ) (hr : r ∈ Icc (1 - ℓ) 1) (v : Fin g → ℂ) : Q r v =
      tupleFrame (fun i => P (.inl i)) (fun i z => (√(ν (.inl i) (z, 0)).im)⁻¹)
        (fun i => x (.inl i)) v := by
    have h1 : y = SymmetricProductSpace.mk fun i => P (.inl i) (x (.inl i)) :=
      eq_mk_of_mem_collars hPd Sum.inl_injective (ς := 1) (fun _ => rfl) (z := fun j => (x j : ℂ))
        fun i => ⟨h0 _, hx _⟩
    have h2 := hΓ.edge_one (z := fun i => x (.inl i)) (fun i => h0 _) (h1 ▸ hy) k hr
    rw [← h1] at h2
    exact congrFun h2 v
  -- the frame on the whole line
  let f (r : ℝ) := max 0 (min r 1)
  have hf (r : ℝ) : f r ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hfl {r : ℝ} (hr : r ≤ ℓ) : f r ∈ Icc 0 ℓ :=
    ⟨le_max_left _ _, max_le hℓ.1.le ((min_le_left _ _).trans hr)⟩
  have hfr {r : ℝ} (hr : 1 - ℓ ≤ r) : f r ∈ Icc (1 - ℓ) 1 :=
    ⟨(le_min hr (by linarith [hℓ.1])).trans (le_max_right _ _), (hf r).2⟩
  have hfe {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : f r = r := by
    simp only [f]
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have hQt : ContDiff ℝ ∞ fun r => Q (f r) := contDiff_iff_contDiffAt.2 fun r => by
    obtain hr | hr := lt_or_ge r ℓ
    · refine contDiffAt_const (c := Q 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hr] with r' hr'
      exact ContinuousLinearMap.ext fun v =>
        (hQ0 _ (hfl hr'.le) v).trans (hQ0 0 ⟨le_rfl, hℓ.1.le⟩ v).symm
    obtain hr' | hr' := lt_or_ge (1 - ℓ) r
    · refine contDiffAt_const (c := Q 1) |>.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr'] with r'' hr''
      exact ContinuousLinearMap.ext fun v =>
        (hQ1 _ (hfr hr''.le) v).trans (hQ1 1 ⟨by linarith [hℓ.1], le_rfl⟩ v).symm
    · have h1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hℓ.1.trans_le hr, hr'.trans_lt (by linarith [hℓ.1])⟩
      refine (hQd.contDiffAt (Icc_mem_nhds h1.1 h1.2)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds h1.1 h1.2] with r'' hr''
      rw [hfe hr'']
  -- its coordinates in the frame of the left edge
  let A (σ : Fin g → Fin g) : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)
  let A₁ : (Fin g → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin g) :=
    e.symm.toContinuousLinearMap ∘L A τ ∘L Ring.inverse (Q 0)
  let G (r : ℝ) : EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g) :=
    A₁ ∘L Q (f r) ∘L e.toContinuousLinearMap
  have hG (r : ℝ) (b : EuclideanSpace ℂ (Fin g)) (i : Fin g) :
      G r b i = Ring.inverse (Q 0) (Q (f r) (e b)) (τ i) := rfl
  have hQi (v : Fin g → ℂ) : Ring.inverse (Q 0) (Q 0 v) = v :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hQu 0 h0m)) v
  have hiQ (v : Fin g → ℂ) : Q 0 (Ring.inverse (Q 0) v) = v :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hQu 0 h0m)) v
  have hiI (v : Fin g → ℂ) : Ring.inverse (Q 0) (I • v) = I • Ring.inverse (Q 0) v := by
    rw [← hQi (I • Ring.inverse (Q 0) v), hQI 0 h0m, hiQ]
  -- its inverse and the bounds
  let B (r : ℝ) : EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g) :=
    (e.symm.toContinuousLinearMap ∘L Ring.inverse (Q r)) ∘L Q 0 ∘L A τ.symm ∘L
      e.toContinuousLinearMap
  have hGA (r : ℝ) (b : EuclideanSpace ℂ (Fin g)) :
      A τ.symm (e (G r b)) = Ring.inverse (Q 0) (Q (f r) (e b)) :=
    funext fun i => congrArg _ (τ.apply_symm_apply i)
  have hBG (r : ℝ) (b : EuclideanSpace ℂ (Fin g)) : B (f r) (G r b) = b := by
    have h2 : Ring.inverse (Q (f r)) (Q (f r) (e b)) = e b :=
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hQu _ (hf r))) _
    change e.symm (Ring.inverse (Q (f r)) (Q 0 (A τ.symm (e (G r b))))) = b
    rw [hGA, hiQ, h2, e.symm_apply_apply]
  have hGi (r : ℝ) : Function.Injective (G r) := Function.LeftInverse.injective (hBG r)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := fun r => A₁ ∘L Q r ∘L e.toContinuousLinearMap)
      (continuousOn_const.clm_comp (hQd.continuousOn.clm_comp continuousOn_const))
  obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) (f := B)
    ((continuousOn_const.clm_comp (contDiffOn_inverse hQd hQu).continuousOn).clm_comp
      continuousOn_const)
  refine ⟨max 1 (max C C'), G, le_max_left _ _, {
    contDiff := contDiff_const.clm_comp (hQt.clm_comp contDiff_const)
    smul_I := fun r b => ?_
    bijective := fun r => ⟨hGi r, (LinearMap.injective_iff_surjective
      (f := (G r).toLinearMap)).1 (hGi r)⟩
    norm_le := fun r b => ⟨?_, ?_⟩
    left := fun r hr b i => ?_
    right := fun r hr b i => ?_
    conj_left := fun _ => map_one _
    conj_right := fun i => ?_ }, fun r hr v => ⟨?_, ?_⟩⟩
  · ext i
    have h1 : e (I • b) = I • e b := rfl
    rw [hG, h1, hQI _ (hf r), hiI]
    rfl
  · have h1 := (B (f r)).le_of_opNorm_le ((hC' _ (hf r)).trans
      ((le_max_right C C').trans (le_max_right 1 _))) (G r b)
    rwa [hBG] at h1
  · exact (G r).le_of_opNorm_le ((hC _ (hf r)).trans
      ((le_max_left C C').trans (le_max_right 1 _))) b
  · rw [hG, hQ0 _ (hfl hr), ← hQ0 0 ⟨le_rfl, hℓ.1.le⟩, hQi]
    exact (one_mul _).symm
  · rw [hG, hQ1 _ (hfr hr), tupleFrame_inl hP hδ hu, ← hQ0 0 ⟨le_rfl, hℓ.1.le⟩, hQi,
      τ.symm_apply_apply]
    rfl
  · have h1 : u i ≠ 0 := fun h => (hu i).im_ne_zero (by rw [h, zero_im])
    have h2 : conj (u i) ≠ 0 := (map_ne_zero _).2 h1
    change conj (u i) / u i * conj (u i)⁻¹ = (u i)⁻¹
    rw [map_inv₀]
    field_simp
  · rw [← hQ0 0 ⟨le_rfl, hℓ.1.le⟩]
    refine (Eq.trans ?_ (congrArg (Q 0) (hGA r v)).symm :)
    rw [hiQ, hfe hr]
    rfl
  · -- the derivative of the frame
    have h1 : deriv (fun r => Q (f r)) r = derivWithin Q (Icc 0 1) r := by
      rw [← (hQt.differentiable (by simp) r).derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]
      exact derivWithin_congr (fun r' hr' => congrArg Q (hfe hr')) (congrArg Q (hfe hr))
    have h2 : HasDerivAt G (A₁ ∘L derivWithin Q (Icc 0 1) r ∘L e.toContinuousLinearMap) r := by
      have h3 := (hasDerivAt_const r A₁).clm_comp
        ((hQt.differentiable (by simp) r).hasDerivAt.clm_comp
          (hasDerivAt_const r e.toContinuousLinearMap))
      rw [h1] at h3
      simpa using h3
    have h3 : Q (f r) (frameEnd (Γ y k 1) (shiftEnd k (F.angle y)) r v) =
        derivWithin Q (Icc 0 1) r (e v) := by
      rw [← inverse_mul_derivWithin_frame hF _ hl hr (hlu r hr), hfe hr]
      exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hQu r hr)) _
    rw [h2.deriv]
    exact congrArg A₁ h3

end Frames

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : AnalyticDiagram o} {or : E.Orientations}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {w δ : ℝ}

/-- **The page frame of a constant disc** over the wide strip, with its potential. It gives the
motions of the points of `x` in the frame of the label `(x, 0)`. -/
theorem StripSigns.exists_isPageFrame (Ω : StripSigns E or P ν δ) {ℓ : ℝ}
    (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) (hw : 0 < w) (hδ : 0 < δ)
    (hP : ∀ j, IsCollar (range (Sum.elim E.upper E.lower j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j))
    {x : E.Generator} {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hx' : ∀ j, P j (x' j) ∈ points x.1)
    {τ : Fin (E.genus + 1 - 1) ≃ Fin (E.genus + 1 - 1)} {u : Fin (E.genus + 1 - 1) → ℂ}
    (hu : ∀ i, IsCorner P ν x' i (τ i) (u i)) :
    ∃ K₀ μ₀ : ℝ, 1 ≤ K₀ ∧ 0 < μ₀ ∧ ∀ μ ∈ Ioc 0 μ₀, ∀ ε ∈ Ioc (0 : ℝ) (1 / 4),
      ∃ (G : ℝ → EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ]
          EuclideanSpace ℂ (Fin (E.genus + 1 - 1)))
        (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ]
          EuclideanSpace ℂ (Fin (E.genus + 1 - 1))),
        VortexSurface.IsPageFrame τ (fun i => conj (u i) / u i) (ℓ / 6) K₀
          (fun i s => if s then (u i)⁻¹ else 1) G ∧
        ‖S‖ ≤ K₀ ∧ (∀ q ∈ strip, S q = Ω.restPotential ℓ ε μ x q.1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t b, G s (S (s, t) b) = -(I • deriv G s b)) ∧
        (∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions (E.genus + 1 - 1) 0 1) →L[ℝ] Fin k → ℝ,
          ‖w‖ ≤ K₀ ∧
          let T := clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) w
          T.IsInvertible ∧ ∀ x, ‖x‖ ≤ K₀ * ‖T x‖) ∧
        ∀ i, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω E.Surface, ∀ (c : ℂ) (r : ℝ),
          closedBall c r ⊆ φ.target → x.1 ∈ onePoint φ c r (E.genus + 1 - 1) →
          P (.inl i) (x' (.inl i)) ∈ φ.source → ‖φ (P (.inl i) (x' (.inl i))) - c‖ < r →
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ b : EuclideanSpace ℂ (Fin (E.genus + 1 - 1)),
          let k := Sum.inr (α := Fin (E.genus + 1 - 1)) (τ i)
          fderiv ℝ (fun v => coordinate φ c r
              ((extChartAt 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) x.1).symm v))
            (extChartAt 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) x.1 x.1)
              (Ω.restFrame ℓ x (discPlace ε μ s).re b) =
          fderiv ℝ (fun y => φ (P k y)) (x' k) (collarFrame (ν k) (x' k) (G s b i)) := by
  obtain ⟨δ', hδ', hPd⟩ := exists_disjoint_collars hw hδ fun j => (hP j).1
  have hP' (j) := And.intro ((hP j).1.mono hδ'.2) ((hP j).2.mono hδ'.2)
  obtain ⟨K, G, hK, hG, hG'⟩ := ((Ω.isCornerFrame hℓ).mono hδ'.2).exists_isPageFrame
    ⟨by linarith [hℓ.1], by linarith [hℓ.2]⟩ hδ'.1 hP' hPd ⟨x.2.2, x.2.1⟩ hx' hu 0
  obtain ⟨A, μ₀, hμ₀, hS⟩ := Ω.exists_restPotential hℓ x
  refine ⟨max K A, min μ₀ (ℓ / 60), le_max_of_le_left hK, lt_min hμ₀ (by linarith [hℓ.1]),
    fun μ hμ ε hε => ?_⟩
  obtain ⟨S, hSA, hS, k, hk, w', hw', hT, hT'⟩ := hS μ ⟨hμ.1, hμ.2.trans (min_le_left _ _)⟩ ε hε
  have hμℓ : μ ≤ ℓ / 60 := hμ.2.trans (min_le_right _ _)
  have hc : 1 / 2 ≤ 1 - 2 * ε := by linarith [hε.2]
  set c := 1 - 2 * ε
  have hcμ : 0 < c + 2 * μ := by linarith [hμ.1]
  let f (s : ℝ) := (discPlace ε μ s).re
  have hf (s : ℝ) : f s = (c * s + μ) / (c + 2 * μ) :=
    (re_discPlace ε μ s).trans (by rw [ofReal_re])
  have hfd (s : ℝ) : HasDerivAt f (c / (c + 2 * μ)) s := by
    rw [funext hf]
    simpa using (((hasDerivAt_id s).const_mul c).add_const μ).div_const (c + 2 * μ)
  have hfs : ContDiff ℝ ∞ f := by
    rw [funext hf]
    fun_prop
  refine ⟨fun s => G (f s), S, {
    contDiff := hG.contDiff.comp hfs
    smul_I := fun s => hG.smul_I _
    bijective := fun s => hG.bijective _
    norm_le := fun s b => ⟨(hG.norm_le _ b).1.trans (mul_le_mul_of_nonneg_right (le_max_left K A)
      (norm_nonneg _)), (hG.norm_le _ b).2.trans (mul_le_mul_of_nonneg_right (le_max_left K A)
        (norm_nonneg _))⟩
    left := fun s hs => hG.left _ ?_
    right := fun s hs => hG.right _ ?_
    conj_left := hG.conj_left
    conj_right := hG.conj_right }, hSA.trans (le_max_right _ _), hS, fun s hs t b => ?_,
      ⟨k, hk, w', hw'.trans (le_max_right _ _), hT, fun x => (hT' x).trans
        (mul_le_mul_of_nonneg_right (le_max_right K A) (norm_nonneg _))⟩,
          fun i φ hφ c' r hc' hxs hi hir s hs b => ?_⟩
  · rw [hf, div_le_iff₀ hcμ]
    nlinarith [hℓ.1, hμ.1, mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ c)]
  · rw [hf, le_div_iff₀ hcμ]
    nlinarith [hℓ.1, hℓ.2, hμ.1, mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ c)]
  · -- the potential
    have h1 := ((hG.contDiff.differentiable (by simp) (f s)).hasDerivAt.scomp s (hfd s)).deriv
    have h2 := (hG' (f s) (re_discPlace_mem hμ.1 hε.2 hs) b).2
    have h3 : S (s, t) b = (-(c / (c + 2 * μ))) • I • (PiLp.continuousLinearEquiv 2 ℝ
        fun _ : Fin (E.genus + 1 - 1) => ℂ).symm
          (frameEnd (Ω.corner ℓ x.1 0 1) (shiftEnd 0 (Ω.tori.angle x.1)) (f s) b) := by
      have h4 : -(I / ((c + 2 * μ) / c : ℝ)) = ((-(c / (c + 2 * μ)) : ℝ) : ℂ) * I := by
        push_cast
        field_simp
      rw [hS (s, t) ⟨hs, mem_univ t⟩, ← coe_smul, smul_smul, ← h4]
      rfl
    have h4 : deriv (fun s => G (f s)) s b = (c / (c + 2 * μ)) • deriv G (f s) b :=
      DFunLike.congr_fun h1 b
    rw [h3, map_smul, hG.smul_I, h2, h4, smul_comm I, neg_smul]
  · -- the motions of the points
    have h0 (j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) : |((x' j : ℝ) : ℂ).im| < δ' := by
      rw [ofReal_im, abs_zero]
      exact hδ'.1
    have h1 := mfderiv_coordinate_tupleFrame (fun i => (hP' (.inr i)).1) (fun i => (hP' (.inr i)).2)
      hφ hc' hxs (z := fun i => x' (.inr i)) (i := τ i) (fun i => h0 _)
        (eq_mk_of_mem_collars hPd Sum.inr_injective (ς := -1) (fun _ => rfl)
          (z := fun j => (x' j : ℂ)) fun i => ⟨h0 _, hx' _⟩) ((hu i).eq ▸ hi) ((hu i).eq ▸ hir)
            fun j => G (f s) b (τ.symm j)
    rw [← (hG' (f s) (re_discPlace_mem hμ.1 hε.2 hs) b).1, τ.symm_apply_apply] at h1
    refine Eq.trans ?_ h1
    rw [(mdifferentiableAt_coordinate hφ hc' hxs).mfderiv, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ]
    rfl

end SeibergWitten.HeegaardPlug
