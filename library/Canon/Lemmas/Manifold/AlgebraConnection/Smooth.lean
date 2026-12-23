/-
Continuous differentiability of functions with values in a topological vector space, and the
smoothness of forms with values in a topological algebra.
-/
import Canon.Manifold.AlgebraConnection
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# Smooth one-forms with values in a topological vector space

Lemmas on `Manifold.ContDiffOnTVS`, the continuous differentiability by iterated Fréchet
derivatives of functions with values in a topological vector space: sums, images under
continuous linear maps, functions that agree on the set, the comparison with Mathlib's
`ContDiffOn` for normed spaces, and functions with values in a product of normed spaces.  Then the
same for one-forms on a manifold read in a chart (`Manifold.oneFormInChart`), which is the
smoothness asked of a connection with values in a topological algebra.
-/

open scoped Manifold ContDiff

namespace Manifold

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

section ContDiffOnTVS

variable {F : Type (max u v)} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
  {G : Type (max u w)} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]

/-- A continuous linear map between topological vector spaces, after a differentiable function,
is differentiable. -/
theorem hasFDerivWithinAt_continuousLinearMap_comp {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V →L[ℝ] W)
    {f : E → V} {f' : E →L[ℝ] V} {s : Set E} {z : E} (hf : HasFDerivWithinAt f f' s z) :
    HasFDerivWithinAt (fun y => L (f y)) (L.comp f') s z := by
  rw [hasFDerivWithinAt_iff_isLittleOTVS] at hf ⊢
  refine ((L.isBigOTVS_comp (f := fun y => f y - f z - f' (y - z))
    (l := nhdsWithin z s)).trans_isLittleOTVS hf).congr_left fun y => ?_
  simp

/-- The sum of two differentiable functions with values in a topological vector space is
differentiable. -/
theorem hasFDerivWithinAt_add_of_tvs {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {f g : E → V}
    {f' g' : E →L[ℝ] V} {s : Set E} {z : E} (hf : HasFDerivWithinAt f f' s z)
    (hg : HasFDerivWithinAt g g' s z) :
    HasFDerivWithinAt (fun y => f y + g y) (f' + g') s z := by
  rw [hasFDerivWithinAt_iff_isLittleOTVS] at hf hg ⊢
  refine (hf.add hg).congr_left fun y => ?_
  simp only [Pi.add_apply, add_apply]
  abel

/-- A continuous linear map after an `n` times continuously differentiable function is `n` times
continuously differentiable. -/
theorem ContDiffOnTVS.continuousLinearMap_comp {n : ℕ} {f : E → F} {s : Set E}
    (hf : ContDiffOnTVS.{u, v} n f s) (Φ : F →L[ℝ] G) :
    ContDiffOnTVS.{u, w} n (fun x => Φ (f x)) s := by
  induction n generalizing F G with
  | zero => exact Φ.continuous.comp_continuousOn hf
  | succ n ih =>
    obtain ⟨f', hf', hn⟩ := hf
    exact ⟨fun x => Φ.comp (f' x), fun x hx => hasFDerivWithinAt_continuousLinearMap_comp Φ
      (hf' x hx), ih hn (ContinuousLinearMap.postcomp E Φ)⟩

/-- The sum of two `n` times continuously differentiable functions is `n` times continuously
differentiable. -/
theorem ContDiffOnTVS.add {n : ℕ} {f g : E → F} {s : Set E} (hf : ContDiffOnTVS.{u, v} n f s)
    (hg : ContDiffOnTVS.{u, v} n g s) : ContDiffOnTVS.{u, v} n (fun x => f x + g x) s := by
  induction n generalizing F with
  | zero => exact ContinuousOn.add hf hg
  | succ n ih =>
    obtain ⟨f', hf', hfn⟩ := hf
    obtain ⟨g', hg', hgn⟩ := hg
    exact ⟨fun x => f' x + g' x, fun x hx => hasFDerivWithinAt_add_of_tvs (hf' x hx) (hg' x hx),
      ih hfn hgn⟩

/-- A function that agrees on the set with an `n` times continuously differentiable function is
`n` times continuously differentiable. -/
theorem ContDiffOnTVS.congr {n : ℕ} {f g : E → F} {s : Set E} (hf : ContDiffOnTVS.{u, v} n f s)
    (h : ∀ x ∈ s, g x = f x) : ContDiffOnTVS.{u, v} n g s := by
  cases n with
  | zero => exact ContinuousOn.congr hf h
  | succ n =>
    obtain ⟨f', hf', hfn⟩ := hf
    exact ⟨f', fun x hx => (hf' x hx).congr h (h x hx), hfn⟩

/-- For a normed space of values and a set with unique derivatives, continuous differentiability
by iterated Fréchet derivatives is Mathlib's `ContDiffOn`. -/
theorem contDiffOnTVS_iff_contDiffOn {V : Type (max u v)} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {n : ℕ} {f : E → V} {s : Set E} (hs : UniqueDiffOn ℝ s) :
    ContDiffOnTVS.{u, v} n f s ↔ ContDiffOn ℝ n f s := by
  induction n generalizing V with
  | zero => exact contDiffOn_zero.symm
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from by push_cast; rfl,
      contDiffOn_succ_iff_fderivWithin hs]
    constructor
    · rintro ⟨f', hf', hn⟩
      refine ⟨fun x hx => (hf' x hx).differentiableWithinAt, by simp, ?_⟩
      exact (ih.1 hn).congr fun x hx => (hf' x hx).fderivWithin (hs x hx)
    · rintro ⟨hd, -, hn⟩
      exact ⟨fderivWithin ℝ f s, fun x hx => (hd x hx).hasFDerivWithinAt, ih.2 hn⟩

/-- A function with values in a product of normed spaces is `n` times continuously differentiable
as soon as its components are. -/
theorem contDiffOnTVS_pi {ι : Type w} {B : ι → Type (max u v)} [∀ i, NormedAddCommGroup (B i)]
    [∀ i, NormedSpace ℝ (B i)] {n : ℕ} {f : E → ∀ i, B i} {s : Set E}
    (h : ∀ i, ContDiffOnTVS.{u, v} n (fun x => f x i) s) :
    ContDiffOnTVS.{u, max v w} n f s := by
  induction n generalizing B with
  | zero => exact continuousOn_pi.2 h
  | succ n ih =>
    choose f' hf' hn using h
    refine ⟨fun x => ContinuousLinearMap.pi fun i => f' i x, fun x hx =>
      hasFDerivWithinAt_pi'.2 fun i => by simpa using hf' i x hx, ?_⟩
    exact (ih (B := fun i => E →L[ℝ] B i) (f := fun x i => f' i x) hn).continuousLinearMap_comp
      (ContinuousLinearMap.piEquivL ℝ E B : (∀ i, E →L[ℝ] B i) →L[ℝ] E →L[ℝ] ∀ i, B i)

/-- A family of linear forms with values in the factors of a product of normed spaces depends
continuously on the family, as a linear form with values in the product. -/
theorem continuous_continuousAlternatingMap_pi {ι : Type*} {B : ι → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)] :
    Continuous fun b : ∀ i, E [⋀^Fin 1]→L[ℝ] B i => ContinuousAlternatingMap.pi b := by
  let φ : (∀ i, E [⋀^Fin 1]→L[ℝ] B i) →+ (E [⋀^Fin 1]→L[ℝ] ∀ i, B i) :=
    { toFun := ContinuousAlternatingMap.pi
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine continuous_of_continuousAt_zero φ ?_
  rw [ContinuousAt, map_zero, ContinuousAlternatingMap.hasBasis_nhds_zero.tendsto_right_iff]
  rintro ⟨S, V⟩ ⟨hS, hV⟩
  rw [Pi.zero_def, nhds_pi, Filter.mem_pi] at hV
  obtain ⟨J, hJ, t, ht, hsub⟩ := hV
  have h : ∀ i ∈ J, ∀ᶠ b in nhds (0 : ∀ i, E [⋀^Fin 1]→L[ℝ] B i), Set.MapsTo (b i) S (t i) := by
    intro i _
    have hi : {a : E [⋀^Fin 1]→L[ℝ] B i | Set.MapsTo a S (t i)} ∈
        nhds (0 : E [⋀^Fin 1]→L[ℝ] B i) :=
      ContinuousAlternatingMap.hasBasis_nhds_zero.mem_of_mem (i := (S, t i)) ⟨hS, ht i⟩
    exact ((continuous_apply (A := fun i => E [⋀^Fin 1]→L[ℝ] B i) i).continuousAt
      (x := (0 : ∀ i, E [⋀^Fin 1]→L[ℝ] B i))).preimage_mem_nhds hi
  filter_upwards [(Filter.eventually_all_finite hJ).2 h] with b hb m hm
  exact hsub fun i hi => hb i hi hm

/-- A function with values in the linear forms with values in a topological vector space `A`
that is a product of normed spaces is `n` times continuously differentiable as soon as its
components are. -/
theorem contDiffOnTVS_of_equiv_pi {A : Type v} [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] {ι : Type w}
    {B : ι → Type w} [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    (e : A ≃L[ℝ] ∀ i, B i) {n : ℕ} {g : E → E [⋀^Fin 1]→L[ℝ] A} {s : Set E}
    (h : ∀ i, ContDiffOnTVS.{u, w} n (fun z =>
      ((ContinuousLinearMap.proj i).comp (e : A →L[ℝ] ∀ i, B i)).compContinuousAlternatingMap
        (g z)) s) :
    ContDiffOnTVS.{u, v} n g s := by
  let P : (∀ i, E [⋀^Fin 1]→L[ℝ] B i) →L[ℝ] E [⋀^Fin 1]→L[ℝ] ∀ i, B i :=
    { toFun := ContinuousAlternatingMap.pi
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_continuousAlternatingMap_pi }
  refine ((contDiffOnTVS_pi h).continuousLinearMap_comp
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E (∀ i, B i) A (Fin 1)
      (e.symm : (∀ i, B i) →L[ℝ] A)).comp P)).congr fun z _ => ?_
  refine ContinuousAlternatingMap.ext fun m => ?_
  exact (e.symm_apply_apply (g z m)).symm

end ContDiffOnTVS

section OneForm

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {A : Type v} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [ContinuousSMul ℝ A]
  {B : Type w} [AddCommGroup B] [Module ℝ B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [ContinuousSMul ℝ B]

omit [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] in
/-- The value of a one-form read in a chart. -/
theorem oneFormInChart_apply (η : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] A) (x₀ : X)
    (z w : E) :
    oneFormInChart I η x₀ z ![w] =
      η ((extChartAt I x₀).symm z) ![(tangentCoordChange I x₀ ((extChartAt I x₀).symm z)
        ((extChartAt I x₀).symm z) w : TangentSpace I ((extChartAt I x₀).symm z))] := by
  have hw : (fun i : Fin 1 => tangentCoordChange I x₀ ((extChartAt I x₀).symm z)
      ((extChartAt I x₀).symm z) ((![w] : Fin 1 → E) i)) =
      ![tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z) w] := by
    funext j
    fin_cases j
    rfl
  exact congrArg (fun m => η ((extChartAt I x₀).symm z) m) hw

/-- The zero form is smooth. -/
theorem contDiffOnTVS_oneFormInChart_zero (x₀ : X) (n : ℕ) :
    ContDiffOnTVS.{u, v} n
      (oneFormInChart I (0 : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] A) x₀)
      (extChartAt I x₀).target := by
  have h : oneFormInChart I (0 : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] A) x₀ =
      fun _ => 0 := by
    funext z
    ext v
    rfl
  rw [h]
  exact contDiffOnTVS_const n 0 _

/-- The sum of two smooth forms is smooth. -/
theorem contDiffOnTVS_oneFormInChart_add {η η' : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] A}
    (hη : ∀ (x₀ : X) (n : ℕ),
      ContDiffOnTVS.{u, v} n (oneFormInChart I η x₀) (extChartAt I x₀).target)
    (hη' : ∀ (x₀ : X) (n : ℕ),
      ContDiffOnTVS.{u, v} n (oneFormInChart I η' x₀) (extChartAt I x₀).target)
    (x₀ : X) (n : ℕ) :
    ContDiffOnTVS.{u, v} n (oneFormInChart I (fun x => η x + η' x) x₀)
      (extChartAt I x₀).target :=
  (hη x₀ n).add (hη' x₀ n)

/-- The image of a smooth form under a continuous linear map is smooth. -/
theorem contDiffOnTVS_oneFormInChart_comp {η : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] A}
    (hη : ∀ (x₀ : X) (n : ℕ),
      ContDiffOnTVS.{u, v} n (oneFormInChart I η x₀) (extChartAt I x₀).target)
    (L : A →L[ℝ] B) (x₀ : X) (n : ℕ) :
    ContDiffOnTVS.{u, w} n
      (oneFormInChart I (fun x => L.compContinuousAlternatingMap (η x)) x₀)
      (extChartAt I x₀).target :=
  (hη x₀ n).continuousLinearMap_comp
    (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E A B (Fin 1) L)

/-- A real multiple of a smooth form is smooth. -/
theorem contDiffOnTVS_oneFormInChart_smul {η : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] A}
    (hη : ∀ (x₀ : X) (n : ℕ),
      ContDiffOnTVS.{u, v} n (oneFormInChart I η x₀) (extChartAt I x₀).target)
    (c : ℝ) (x₀ : X) (n : ℕ) :
    ContDiffOnTVS.{u, v} n (oneFormInChart I (fun x => c • η x) x₀) (extChartAt I x₀).target :=
  contDiffOnTVS_oneFormInChart_comp hη (c • ContinuousLinearMap.id ℝ A) x₀ n

end OneForm

section Normed

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For forms with values in a normed space, smoothness by iterated Fréchet derivatives in charts
is the smoothness of `Manifold.IsSmoothForm`. -/
theorem contDiffOnTVS_oneFormInChart_iff_isSmoothForm
    (η : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V) :
    (∀ (x₀ : X) (n : ℕ),
        ContDiffOnTVS.{u, v} n (oneFormInChart I η x₀) (extChartAt I x₀).target) ↔
      IsSmoothForm I η := by
  have h : ∀ (x₀ : X) (n : ℕ),
      ContDiffOnTVS.{u, v} n (oneFormInChart I η x₀) (extChartAt I x₀).target ↔
        ContDiffOn ℝ n (formInChartB I x₀ η) (extChartAt I x₀).target := fun x₀ n =>
    contDiffOnTVS_iff_contDiffOn (uniqueDiffOn_extChartAt_target x₀)
  simp only [h, IsSmoothForm, contDiffOn_infty]

end Normed

end Manifold
