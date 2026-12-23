/-
Operators made from cut-off coordinates, frames and coordinate derivatives of a patch.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.Algebra
import Canon.Lemmas.Manifold.DifferentialOperator.Trivial
import Canon.Lemmas.Manifold.EllipticPatch.Basic

/-!
# Generating operators

Cut off inside the domain of a trivialisation, a linear form of the fibre turns sections into
functions and a vector of the fibre turns functions into sections, both of order zero.  Cut off
inside a patch, a constant vector of the coordinate space is a derivation of functions.  The
composites are operators of the order given by the number of derivations.

## Main definitions

* `Manifold.cutoffCoord θ e hθ l`, `Manifold.cutoffFrame θ e hθ w`: the operators of order zero.
* `Manifold.patchDeriv θ P hθ v`, `Manifold.patchDerivList θ P hθ L`: the derivations and their
  composites.

## Main results

* `Manifold.patchDeriv_smulFun`: the rule of Leibniz.
* `Manifold.isDifferentialOperator_patchDerivList`: the order of the composites.
-/

open Bundle Set EllipticPatch
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

section OrderZero

variable [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (e : Trivialization F (π F V)) [MemTrivializationAtlas e]

/-- A linear form of the fibre in a trivialisation, cut off: `s ↦ θ • l (s in e)`. -/
def cutoffCoord (hθ : tsupport θ ⊆ e.baseSet) (l : F →L[𝕜] 𝕜) :
    contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) where
  toFun s := ⟨fun x => (θ x : 𝕜) * l (e ⟨x, s.1 x⟩).2, mem_contMDiffSections_trivial_iff.2 fun x => by
    by_cases hx : x ∈ e.baseSet
    · have hm : ContDiff ℝ ∞ fun p : 𝕜 × 𝕜 => p.1 * p.2 := contDiff_fst.mul contDiff_snd
      exact hm.contMDiff.contMDiffAt.comp x
        (((RCLike.ofRealCLM (K := 𝕜)).contDiff.comp_contMDiff θ.contMDiff x).prodMk_space
          ((l.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp x
            ((e.contMDiffAt_section_iff hx).1 (s.2 x))))
    · refine (contMDiffAt_const (c := (0 : 𝕜))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds fun h => hx (hθ h)] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]⟩
  map_add' s t := Subtype.ext (funext fun x => by
    show (θ x : 𝕜) * l (e ⟨x, s.1 x + t.1 x⟩).2 =
      (θ x : 𝕜) * l (e ⟨x, s.1 x⟩).2 + (θ x : 𝕜) * l (e ⟨x, t.1 x⟩).2
    by_cases hx : x ∈ tsupport θ
    · rw [(e.linear 𝕜 (hθ hx)).map_add, map_add, mul_add]
    · simp [image_eq_zero_of_notMem_tsupport hx])
  map_smul' c s := Subtype.ext (funext fun x => by
    show (θ x : 𝕜) * l (e ⟨x, c • s.1 x⟩).2 = c * ((θ x : 𝕜) * l (e ⟨x, s.1 x⟩).2)
    by_cases hx : x ∈ tsupport θ
    · rw [(e.linear 𝕜 (hθ hx)).map_smul, map_smul, smul_eq_mul]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hx])

/-- The value of a cut-off coordinate. -/
@[simp]
theorem cutoffCoord_apply (hθ : tsupport θ ⊆ e.baseSet) (l : F →L[𝕜] 𝕜)
    (s : contMDiffSections (𝓡 n) 𝕜 F V) (x : M) :
    (cutoffCoord θ e hθ l s).1 x = (θ x : 𝕜) * l (e ⟨x, s.1 x⟩).2 := rfl

/-- A cut-off coordinate has order zero. -/
theorem isDifferentialOperator_cutoffCoord (hθ : tsupport θ ⊆ e.baseSet) (l : F →L[𝕜] 𝕜) :
    IsDifferentialOperator 0 (cutoffCoord θ e hθ l) :=
  isDifferentialOperator_zero_iff.2 fun f s x => by
    show (θ x : 𝕜) * l (e ⟨x, (f x : 𝕜) • s.1 x⟩).2 = (f x : 𝕜) * ((θ x : 𝕜) * l (e ⟨x, s.1 x⟩).2)
    by_cases hx : x ∈ tsupport θ
    · rw [(e.linear 𝕜 (hθ hx)).map_smul, map_smul, smul_eq_mul]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-- A cut-off vector of the fibre: `u ↦ θ u • (w in e)`. -/
def cutoffFrame (hθ : tsupport θ ⊆ e.baseSet) (w : F) :
    contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V where
  toFun u := ⟨fun x => ((θ x : 𝕜) * u.1 x) • e.symm x w, fun x => by
    by_cases hx : x ∈ e.baseSet
    · refine (e.contMDiffAt_section_iff hx).2 ?_
      have hsm : ContDiff ℝ ∞ fun p : 𝕜 × 𝕜 => (p.1 * p.2) • w :=
        (contDiff_fst.mul contDiff_snd).smul contDiff_const
      refine (hsm.contMDiff.contMDiffAt.comp x
        (((RCLike.ofRealCLM (K := 𝕜)).contDiff.comp_contMDiff θ.contMDiff x).prodMk_space
          (mem_contMDiffSections_trivial_iff.1 u.2 x))).congr_of_eventuallyEq ?_
      filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
      show (e ⟨y, ((θ y : 𝕜) * u.1 y) • e.symm y w⟩).2 = ((θ y : 𝕜) * u.1 y) • w
      rw [(e.linear 𝕜 hy).map_smul, e.apply_mk_symm hy]
    · set b := trivializationAt F V x
      refine (b.contMDiffAt_section_iff (mem_baseSet_trivializationAt F V x)).2 ?_
      refine (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds fun h => hx (hθ h),
        b.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x)] with y hy hyb
      show (b ⟨y, ((θ y : 𝕜) * u.1 y) • e.symm y w⟩).2 = 0
      rw [(b.linear 𝕜 hyb).map_smul, image_eq_zero_of_notMem_tsupport hy, RCLike.ofReal_zero,
        zero_mul, zero_smul]⟩
  map_add' u u' := Subtype.ext (funext fun x => by
    show ((θ x : 𝕜) * (u.1 x + u'.1 x)) • e.symm x w =
      ((θ x : 𝕜) * u.1 x) • e.symm x w + ((θ x : 𝕜) * u'.1 x) • e.symm x w
    rw [mul_add, add_smul])
  map_smul' c u := Subtype.ext (funext fun x => by
    show ((θ x : 𝕜) * (c * u.1 x)) • e.symm x w = c • (((θ x : 𝕜) * u.1 x) • e.symm x w)
    rw [smul_smul, mul_left_comm])

/-- The value of a cut-off vector. -/
@[simp]
theorem cutoffFrame_apply (hθ : tsupport θ ⊆ e.baseSet) (w : F)
    (u : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) (x : M) :
    (cutoffFrame θ e hθ w u).1 x = ((θ x : 𝕜) * u.1 x) • e.symm x w := rfl

/-- A cut-off vector has order zero. -/
theorem isDifferentialOperator_cutoffFrame (hθ : tsupport θ ⊆ e.baseSet) (w : F) :
    IsDifferentialOperator 0 (cutoffFrame (𝕜 := 𝕜) θ e hθ w) :=
  isDifferentialOperator_zero_iff.2 fun f u x => by
    show ((θ x : 𝕜) * ((f x : 𝕜) * u.1 x)) • e.symm x w =
      (f x : 𝕜) • (((θ x : 𝕜) * u.1 x) • e.symm x w)
    rw [smul_smul, mul_left_comm]

end OrderZero

variable (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (P : Patch n M) (hθ : tsupport θ ⊆ P.chart.source)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A smooth function read in a patch is smooth on the image. -/
theorem contDiffOn_comp_symm {u : M → G} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ u) :
    ContDiffOn ℝ ∞ (u ∘ P.chart.symm) P.chart.target :=
  contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn P.contMDiffOn_symm)

/-- The derivative of a function along a cut-off coordinate vector of a patch. -/
def patchDerivFun (v : Fin n → ℝ) (u : M → G) (x : M) : G :=
  θ x • fderiv ℝ (u ∘ P.chart.symm) (P.chart x) v

include hθ in
/-- The derivative along a cut-off vector of a smooth function is smooth. -/
theorem contMDiff_patchDerivFun (v : Fin n → ℝ) {u : M → G}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ u) : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ (patchDerivFun θ P v u) := by
  intro x
  by_cases hx : x ∈ P.chart.source
  · have h : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (u ∘ P.chart.symm) y v) P.chart.target :=
      (((contDiffOn_comp_symm P hu).fderiv_of_isOpen P.chart.open_target (by simp))).clm_apply
        contDiffOn_const
    have h' := (contMDiffOn_iff_contDiffOn.2 h).comp P.contMDiffOn_chart
      fun z hz => P.chart.map_source hz
    exact (θ.contMDiff x).smul (h'.contMDiffAt (P.chart.open_source.mem_nhds hx))
  · refine (contMDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds fun h => hx (hθ h)] with y hy
    simp [patchDerivFun, image_eq_zero_of_notMem_tsupport hy]

include hθ in
/-- The rule of Leibniz against a real function. -/
theorem patchDerivFun_smul (v : Fin n → ℝ) {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {u : M → G} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ u) (x : M) :
    patchDerivFun θ P v (fun y => f y • u y) x =
      f x • patchDerivFun θ P v u x + patchDerivFun θ P v f x • u x := by
  by_cases hx : x ∈ P.chart.source
  · have hy := P.chart.map_source hx
    have hd : ∀ {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] {w : M → G},
        ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ w → DifferentiableAt ℝ (w ∘ P.chart.symm) (P.chart x) :=
      fun hw => ((contDiffOn_comp_symm P hw).contDiffAt
        (P.chart.open_target.mem_nhds hy)).differentiableAt (by simp)
    have hdf : DifferentiableAt ℝ (f ∘ P.chart.symm) (P.chart x) :=
      ((contDiffOn_comp_symm P hf).contDiffAt
        (P.chart.open_target.mem_nhds hy)).differentiableAt (by simp)
    have e : ((fun y => f y • u y) ∘ P.chart.symm) =
        fun y => (f ∘ P.chart.symm) y • (u ∘ P.chart.symm) y := rfl
    rw [patchDerivFun, e, fderiv_fun_smul hdf (hd hu)]
    simp only [patchDerivFun, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, Function.comp_apply, P.chart.left_inv hx, smul_add,
      smul_smul, smul_eq_mul]
    rw [mul_comm (θ x) (f x)]
  · simp [patchDerivFun, image_eq_zero_of_notMem_tsupport fun h => hx (hθ h)]

/-- A cut-off coordinate vector of a patch as a derivation of smooth functions. -/
def patchDeriv (v : Fin n → ℝ) :
    contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
      contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) where
  toFun u := ⟨patchDerivFun θ P v u.1, mem_contMDiffSections_trivial_iff.2
    (contMDiff_patchDerivFun θ P hθ v (mem_contMDiffSections_trivial_iff.1 u.2))⟩
  map_add' u u' := Subtype.ext (funext fun x => by
    show patchDerivFun θ P v (u.1 + u'.1) x =
      patchDerivFun θ P v u.1 x + patchDerivFun θ P v u'.1 x
    by_cases hx : x ∈ P.chart.source
    · have hd : ∀ w : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜),
          DifferentiableAt ℝ (w.1 ∘ P.chart.symm) (P.chart x) := fun w =>
        ((contDiffOn_comp_symm P (mem_contMDiffSections_trivial_iff.1 w.2)).contDiffAt
          (P.chart.open_target.mem_nhds (P.chart.map_source hx))).differentiableAt (by simp)
      show θ x • fderiv ℝ (fun y => (u.1 ∘ P.chart.symm) y + (u'.1 ∘ P.chart.symm) y)
        (P.chart x) v = _
      rw [fderiv_fun_add (hd u) (hd u')]
      exact smul_add _ _ _
    · simp [patchDerivFun, image_eq_zero_of_notMem_tsupport fun h => hx (hθ h)])
  map_smul' c u := Subtype.ext (funext fun x => by
    show patchDerivFun θ P v (c • u.1) x = c * patchDerivFun θ P v u.1 x
    by_cases hx : x ∈ P.chart.source
    · have hd : DifferentiableAt ℝ (u.1 ∘ P.chart.symm) (P.chart x) :=
        ((contDiffOn_comp_symm P (mem_contMDiffSections_trivial_iff.1 u.2)).contDiffAt
          (P.chart.open_target.mem_nhds (P.chart.map_source hx))).differentiableAt (by simp)
      show θ x • fderiv ℝ (fun y => c • (u.1 ∘ P.chart.symm) y) (P.chart x) v = _
      rw [fderiv_fun_const_smul hd]
      exact smul_comm (θ x) c _
    · simp [patchDerivFun, image_eq_zero_of_notMem_tsupport fun h => hx (hθ h)])

/-- The value of a cut-off derivation. -/
@[simp]
theorem patchDeriv_apply (v : Fin n → ℝ) (u : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜))
    (x : M) : (patchDeriv θ P hθ v u).1 x = patchDerivFun θ P v u.1 x := rfl

/-- The derivative of a real function times a function. -/
theorem patchDeriv_smulFun (v : Fin n → ℝ) (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (u : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) (x : M) :
    (patchDeriv θ P hθ v (contMDiffSections.smulFun f u)).1 x =
      (f x : 𝕜) * (patchDeriv θ P hθ v u).1 x +
        ((patchDerivFun (G := ℝ) θ P v f x : ℝ) : 𝕜) * u.1 x := by
  have e : (contMDiffSections.smulFun f u).1 = fun y => f y • u.1 y :=
    funext fun y => (RCLike.real_smul_eq_coe_mul (f y) (u.1 y)).symm
  rw [patchDeriv_apply, patchDeriv_apply, e,
    patchDerivFun_smul θ P hθ v f.contMDiff (mem_contMDiffSections_trivial_iff.1 u.2),
    RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul]

/-- A cut-off derivation has order one. -/
theorem isDifferentialOperator_patchDeriv (v : Fin n → ℝ) :
    IsDifferentialOperator 1 (patchDeriv (𝕜 := 𝕜) θ P hθ v) :=
  isDifferentialOperator_one_of_leibniz (fun f => patchDerivFun (G := ℝ) θ P v f)
    fun f u x => patchDeriv_smulFun θ P hθ v f u x

/-- The composite of the derivations along the coordinates of a list, the head applied last. -/
def patchDerivList : List (Fin n) → (contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
      contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜))
  | [] => LinearMap.id
  | i :: L => patchDeriv θ P hθ (Pi.single i 1) ∘ₗ patchDerivList L

/-- The composite has the order of the length of its list. -/
theorem isDifferentialOperator_patchDerivList :
    ∀ L : List (Fin n), IsDifferentialOperator L.length (patchDerivList (𝕜 := 𝕜) θ P hθ L)
  | [] => isDifferentialOperator_id
  | i :: L => IsDifferentialOperator.mono (le_of_eq (by rw [List.length_cons, add_comm]))
      ((isDifferentialOperator_patchDeriv θ P hθ _).comp (isDifferentialOperator_patchDerivList L))

end Manifold
