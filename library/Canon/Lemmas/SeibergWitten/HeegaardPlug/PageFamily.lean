/-
The product of the line and the pages of a field of a plug as coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxStructures
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageChart

/-!
# Pages in the product with the line

On the product of the line and a three-manifold with a plug the complex time is holomorphic, with
values in a cylinder. Near closed pages that do not meet the handles it is a coordinate: its level
sets are complex curves, which are graphs over the pages.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.pageFamily`: these coordinates.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.isBox_pageFamily`: they are coordinates.
* `SeibergWitten.HeegaardPlug.PlugField.boxStructure_pageFamily`: the level sets of the complex time
  are complex curves.
-/

open Complex EmbeddedContact Filter Manifold Metric Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  (F : PlugField o ι a b c thin T L)

/-- The differential of the exponential of the complex time, on the product with the line. -/
def timeDeriv (x : M) (y : ℝ × EuclideanSpace ℝ (Fin 3)) : ℂ :=
  2 * π / T * y.1 * F.winding x + (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding x y.2)

/-- **The complex time** is holomorphic. -/
theorem timeDeriv_leftMul {x : M} (hx : x ∉ F.handles) (y : ℝ × EuclideanSpace ℝ (Fin 3)) :
    F.timeDeriv x (leftMul F.isFrame F.field x y) = I * F.timeDeriv x y := by
  let W : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding x
  let V (v : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) := F.vector v x
  set v := F.coord x y.2
  have h1 : V v = y.2 := F.vector_coord x y.2
  have h2 : W (V (F.field x ⨯₃ v)) =
      I * W (V v) + 2 * π / T * (F.field x ⬝ᵥ v) * F.winding x := F.mfderiv_winding x hx v
  have h3 : W (V (F.field x)) = 2 * π / T * I * F.winding x := F.mfderiv_winding_vector hx
  have h4 : V (y.1 • F.field x + F.field x ⨯₃ v) = y.1 • V (F.field x) + V (F.field x ⨯₃ v) := by
    simp only [V, ← F.coord_symm_apply, map_add, map_smul]
    rfl
  rw [F.leftMul_eq]
  change 2 * π / T * ((-(F.field x ⬝ᵥ v) : ℝ) : ℂ) * F.winding x +
    W (V (y.1 • F.field x + F.field x ⨯₃ v)) = I * (2 * π / T * y.1 * F.winding x + W y.2)
  rw [h4, map_add, map_smul, h2, h3, h1, real_smul]
  push_cast
  ring

variable (f : OpenPartialHomeomorph (ℂ × ℝ) M) (c₀ : ℝ)

/-- The pages in the chart `f` on the product with the line. -/
def pageFamily (p : ℂ × ℂ) : ℝ × M := (p.1.im - F.backHeight p.2, f (p.2, c₀ - p.1.re))

theorem contDiff_backHeight (hT : 6 < T) : ContDiff ℝ ∞ F.backHeight := by
  refine contDiff_iff_contDiffAt.2 fun w => (F.isProductAt_back (w, 3) ?_).contMDiffAt.contDiffAt
  rw [F.back_source]
  exact ⟨⟨by norm_num, by linarith⟩, fun h => absurd h (by norm_num)⟩

variable {F f c₀} {A : Set M} {s t : ℝ} (hf : F.IsPageChart A s t f) (hT : 6 < T) {p : ℂ × ℂ}
  (hp : c₀ - p.1.re ∈ Ioo s t)
include hf hT hp

theorem boxDeriv_pageFamily : boxDeriv (F.pageFamily f c₀) p =
    (imCLM.comp (.fst ℝ ℂ ℂ) - (fderiv ℝ F.backHeight p.2).comp (.snd ℝ ℂ ℂ)).prod
      ((show ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (p.2, c₀ - p.1.re)).comp
          ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (-reCLM.comp (.fst ℝ ℂ ℂ)))) := by
  have hps : (p.2, c₀ - p.1.re) ∈ f.source := hf.source_eq ▸ ⟨mem_univ _, hp⟩
  refine boxDeriv_eq (HasMFDerivAt.prodMk ?_ ?_)
  · exact ((imCLM.comp (.fst ℝ ℂ ℂ)).hasFDerivAt.sub (((F.contDiff_backHeight hT).differentiable
      (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd)).hasMFDerivAt
  · have h1 := ((hf.isSmoothChart.contMDiffOn.contMDiffAt (f.open_source.mem_nhds
      hps)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasFDerivAt (fun p : ℂ × ℂ => (p.2, c₀ - p.1.re))
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (-reCLM.comp (.fst ℝ ℂ ℂ))) p :=
      hasFDerivAt_snd.prodMk ((reCLM.comp (.fst ℝ ℂ ℂ)).hasFDerivAt.const_sub c₀)
    exact h1.comp p h2.hasMFDerivAt

/-- The complex time is the first coordinate. -/
theorem timeDeriv_boxDeriv (x : ℂ × ℂ) :
    F.timeDeriv (f (p.2, c₀ - p.1.re)) (boxDeriv (F.pageFamily f c₀) p x) =
      -(2 * π / T * I * x.1 * F.winding (f (p.2, c₀ - p.1.re))) := by
  have hps : (p.2, c₀ - p.1.re) ∈ f.source := hf.source_eq ▸ ⟨mem_univ _, hp⟩
  set q : ℂ × ℝ := (p.2, c₀ - p.1.re)
  let W : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding (f q)
  let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f q
  let h' : ℂ →L[ℝ] ℝ := fderiv ℝ F.backHeight q.1
  have h1 : HasFDerivAt (F.winding ∘ f) (W.comp D) q := hasMFDerivAt_iff_hasFDerivAt.1
    ((F.contMDiff_winding.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      ((hf.isSmoothChart.contMDiffOn.contMDiffAt (f.open_source.mem_nhds
        hps)).mdifferentiableAt (by simp)).hasMFDerivAt)
  have h2 : HasFDerivAt (fun q : ℂ × ℝ => exp (2 * π / T * (F.backHeight q.1 + (q.2 + 3 : ℝ) * I)))
      (exp (2 * π / T * (F.backHeight q.1 + (q.2 + 3 : ℝ) * I)) • ((2 * π / T : ℂ) •
        ((ofRealCLM.comp (h'.comp (.fst ℝ ℂ ℝ))) +
          (I • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ))))) q := by
    refine HasFDerivAt.cexp (HasFDerivAt.const_mul (HasFDerivAt.add ?_
      (HasFDerivAt.mul_const ?_ I)) _)
    · exact ofRealCLM.hasFDerivAt.comp q
        (((F.contDiff_backHeight hT).differentiable (by simp) q.1).hasFDerivAt.comp q
          hasFDerivAt_fst)
    · exact ofRealCLM.hasFDerivAt.comp q (hasFDerivAt_snd.add_const 3)
  have h3 := h1.unique (h2.congr_of_eventuallyEq
    (eventually_of_mem (f.open_source.mem_nhds hps) hf.winding_apply))
  have h4 : W (D (x.2, -x.1.re)) =
      F.winding (f q) * (2 * π / T * (h' x.2 + I * (-x.1.re : ℝ))) := by
    rw [hf.winding_apply q hps]
    exact DFunLike.congr_fun h3 (x.2, -x.1.re)
  rw [boxDeriv_pageFamily hf hT hp]
  change 2 * π / T * ((x.1.im - h' x.2 : ℝ) : ℂ) * F.winding (f q) + W (D (x.2, -x.1.re)) = _
  rw [h4]
  have h5 : x.1 = x.1.re + x.1.im * I := (re_add_im x.1).symm
  rw [h5]
  push_cast
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, add_im, mul_im]
  push_cast
  linear_combination (2 * π / T * x.1.im * F.winding (f q)) * I_mul_I

theorem injective_boxDeriv_pageFamily : Function.Injective (boxDeriv (F.pageFamily f c₀) p) := by
  have hps : (p.2, c₀ - p.1.re) ∈ f.source := hf.source_eq ▸ ⟨mem_univ _, hp⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  rw [boxDeriv_pageFamily hf hT hp] at hx
  have h1 : ((x.2, -x.1.re) : ℂ × ℝ) = 0 := by
    have h2 := ((hf.isSmoothChart.isLocalDiffeomorphAt hps).bijective_mfderiv (by simp)).1
    exact h2 ((congrArg Prod.snd hx).trans (map_zero _).symm)
  have h2 : x.2 = 0 := congrArg Prod.fst h1
  have h3 : x.1.im - fderiv ℝ F.backHeight p.2 x.2 = 0 := congrArg Prod.fst hx
  rw [h2, map_zero, sub_zero] at h3
  exact Prod.ext (Complex.ext (neg_eq_zero.1 (congrArg Prod.snd h1)) h3) h2

omit hp in
/-- **The pages** give coordinates for all almost complex structures. -/
theorem isBox_pageFamily {X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    (hX : IsInvariantStructure X) : IsBox X {p : ℂ × ℂ | c₀ - p.1.re ∈ Ioo s t}
      (F.pageFamily f c₀) (boxStructure X (F.pageFamily f c₀)) := by
  have hV : IsOpen {p : ℂ × ℂ | c₀ - p.1.re ∈ Ioo s t} :=
    isOpen_Ioo.preimage (continuous_const.sub (continuous_re.comp continuous_fst))
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => (p.2, c₀ - p.1.re) :=
    contDiff_snd.prodMk (contDiff_const.sub (reCLM.contDiff.comp contDiff_fst))
  have h2 (p : ℂ × ℂ) (hp : c₀ - p.1.re ∈ Ioo s t) : (p.2, c₀ - p.1.re) ∈ f.source :=
    hf.source_eq ▸ ⟨mem_univ _, hp⟩
  refine IsBox.isBox_boxStructure (X := 0) (J := 0) ⟨?_, fun p hp q hq h => ?_,
    fun p hp => injective_boxDeriv_pageFamily hf hT hp, contDiffOn_const, fun p hp x => ?_⟩ hV hX
  · exact ((imCLM.contDiff.comp contDiff_fst).sub ((F.contDiff_backHeight hT).comp
      contDiff_snd)).contMDiff.contMDiffOn.prodMk
        (hf.isSmoothChart.contMDiffOn.comp h1.contMDiff.contMDiffOn h2)
  · have h3 := f.injOn (h2 p hp) (h2 q hq) (congrArg Prod.snd h)
    have h4 : p.2 = q.2 := congrArg Prod.fst h3
    have h5 : p.1.im - F.backHeight p.2 = q.1.im - F.backHeight q.2 := congrArg Prod.fst h
    rw [h4, sub_left_inj] at h5
    exact Prod.ext (Complex.ext (sub_right_injective (congrArg Prod.snd h3)) h5) h4
  · exact map_zero _

/-- **The pages** are complex curves. -/
theorem boxStructure_pageFamily {v : M → Fin 3 → ℝ}
    (hA : F.handles ⊆ A) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hvF : v (f (p.2, c₀ - p.1.re)) = F.field (f (p.2, c₀ - p.1.re))) (w : ℂ) :
    (boxStructure (leftMul F.isFrame v) (F.pageFamily f c₀) p (0, w)).1 = 0 := by
  have hps : (p.2, c₀ - p.1.re) ∈ f.source := hf.source_eq ▸ ⟨mem_univ _, hp⟩
  obtain ⟨e, he⟩ : ∃ e : (ℂ × ℂ) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)),
      (e : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)) = boxDeriv (F.pageFamily f c₀) p := by
    have hi := injective_boxDeriv_pageFamily hf hT hp
    have hd : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) := by
      simp [Module.finrank_prod, Complex.finrank_real_complex]
    exact ⟨(LinearEquiv.ofBijective (boxDeriv (F.pageFamily f c₀) p).toLinearMap
      ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1
        hi⟩).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  have h1 : boxDeriv (F.pageFamily f c₀) p
      (boxStructure (leftMul F.isFrame v) (F.pageFamily f c₀) p (0, w)) =
        leftMul F.isFrame v (f (p.2, c₀ - p.1.re)) (boxDeriv (F.pageFamily f c₀) p (0, w)) := by
    rw [boxStructure, ← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply (leftMul F.isFrame v (f (p.2, c₀ - p.1.re)) (e (0, w)))
  have h2 : leftMul F.isFrame v (f (p.2, c₀ - p.1.re)) =
      leftMul F.isFrame F.field (f (p.2, c₀ - p.1.re)) := by
    rw [leftMul, leftMul, hvF]
  have h3 := timeDeriv_boxDeriv hf hT hp
    (boxStructure (leftMul F.isFrame v) (F.pageFamily f c₀) p (0, w))
  rw [h1] at h3
  change F.timeDeriv (f (p.2, c₀ - p.1.re)) (leftMul F.isFrame v (f (p.2, c₀ - p.1.re)) _) = _ at h3
  rw [h2, F.timeDeriv_leftMul fun h => hf.notMem _ hps (hA h), timeDeriv_boxDeriv hf hT hp,
    mul_zero, zero_mul, neg_zero, mul_zero, eq_comm, neg_eq_zero, hf.winding_apply _ hps] at h3
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simpa [hT', hπ, exp_ne_zero] using h3

end SeibergWitten.HeegaardPlug.PlugField
