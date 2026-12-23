/-
The second order term of the published formula as the trace of a covariant derivative.
-/
import Canon.Lemmas.Disproofs.HitchinConnection.CriticalPoint
import Canon.Lemmas.StatementNotions.HamiltonianFields

/-!
# The published formula with covariant derivatives and traces

The second order term `Δ_G s` of the published formula for Hitchin's connection is the composite

`s ↦ ∇s ↦ G∇s ↦ ∇(G∇s) ↦ Tr ∇(G∇s)`,

for the connection of the Kähler metric on the tangent bundle (Andersen, Asymptotic faithfulness,
p. 7).  In `StatementNotions.IsPublishedFormula` it is written with Hamiltonian vector fields.  Here
the two are shown to be the same.

## Main definitions and results

* `StatementNotions.PrequantumCircleBundle.IsCovariantTrace`: the trace of `∇V` for a vector field `V`
  with values in `L ^ k`.
* `StatementNotions.PrequantumCircleBundle.IsCovariantTrace.unique`: it is well defined.
* `StatementNotions.PrequantumCircleBundle.IsHamiltonianDecomposition.isCovariantTrace`: the second
  order term is such a trace.
* `StatementNotions.isPublishedFormula_iff`: the published formula in the words of the source.
-/

open Bundle FurtherTheory.Faithful Manifold FurtherNotions.HitchinFormula QuantumRep.SUn Disproofs
open scoped ContDiff Topology

noncomputable section

namespace StatementNotions

namespace PrequantumCircleBundle

variable {m : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) P]
  [IsManifold (𝓡 (m + 1)) ∞ P]
  {L : PrequantumCircleBundle (𝓡 m) M (𝓡 (m + 1)) P} {k : ℕ+} {s : P → ℂ}

/-- Sections in terms of the angles of the rotations. -/
theorem IsSmoothSection.apply_exp (hs : L.IsSmoothSection k s) : letI := L.action
    ∀ t p, s (Circle.exp t • p) * Complex.exp ((k : ℕ) * t * Complex.I) = s p := by
  let := L.action
  intro t p
  rw [← hs.2 (Circle.exp t) p, Circle.coe_exp, ← Complex.exp_nat_mul, mul_assoc]

/-- The covariant derivative of a section is a section of the cotangent bundle. -/
theorem IsSmoothSection.exists_cov_eq (hs : L.IsSmoothSection k s) :
    ∃ A : P → EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ, ∀ p w, L.cov k s p w = A p (L.dproj p w) := by
  let := L.action
  choose A hA using fun p => exists_covector L.isCircleConnection rfl hs.1 hs.apply_exp p
  exact ⟨A, hA⟩

/-- A smooth function times a section is a section. -/
theorem IsSmoothSection.mul (hs : L.IsSmoothSection k s) {f : M → ℂ}
    (hf : ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ f) : L.IsSmoothSection k fun p => f (L.proj p) * s p := by
  let := L.action
  refine ⟨contMDiff_complex_mul (hf.comp L.contMDiff_proj) hs.1, fun c p => ?_⟩
  dsimp only
  rw [← (L.proj_eq_iff p (c • p)).2 ⟨c, rfl⟩, mul_assoc, hs.2]

/-- A sum of sections is a section. -/
theorem IsSmoothSection.sum {ι : Type*} [Fintype ι] {s : ι → P → ℂ}
    (hs : ∀ i, L.IsSmoothSection k (s i)) : L.IsSmoothSection k fun p => ∑ i, s i p := by
  let := L.action
  refine ⟨contMDiff_finsetSum fun i _ => (hs i).1, fun c p => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (hs i).2 c p

/-- The derivative of a section along a horizontal lift is a section. -/
theorem IsSmoothSection.fieldDeriv (hs : L.IsSmoothSection k s) {X : M → EuclideanSpace ℝ (Fin m)}
    {W : Π p : P, TangentSpace (𝓡 (m + 1)) p}
    (hW : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)).tangent ∞
      fun p => (⟨p, W p⟩ : TangentBundle (𝓡 (m + 1)) P))
    (hWX : ∀ p, L.dproj p (W p) = X (L.proj p) ∧ L.θ p (W p) = 0) :
    L.IsSmoothSection k (FurtherTheory.Faithful.fieldDeriv W s) := by
  let := L.action
  refine ⟨contMDiff_fieldDeriv hs.1 hW, fun c p => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  have h0 : ((Circle.exp t : Circle) : ℂ) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
  rw [fieldDeriv_rotation L.isCircleConnection rfl hWX hs.1 (t := t)
    (a := (((Circle.exp t : Circle) : ℂ) ^ (k : ℕ))⁻¹) fun p => by
      rw [← hs.2 (Circle.exp t) p, mul_comm (s _), inv_mul_cancel_left₀ h0]]
  rw [mul_right_comm, inv_mul_cancel₀ h0, one_mul]

variable [IsManifold (𝓡 m) ∞ M] [T2Space M]
  {K : KahlerStructure (𝓡 m) L.form} {D : KahlerConnection K} {p : P}

/-- The number `z` is the value at `p` of the trace of the covariant derivative `∇V` of a vector
field `V` on `M` with values in `L ^ k`, given by its values on the complex covectors.  Near `p`
let `V = ∑ b_i ⊗ Y_i` for sections `b_i` of `L ^ k` and vector fields `Y_i`; then the trace of
`∇V = ∑ (∇b_i ⊗ Y_i + b_i ⊗ ∇Y_i)` is `∑ (∇_{Y_i} b_i + b_i tr(∇Y_i))`. -/
def IsCovariantTrace (D : KahlerConnection K) (k : ℕ+)
    (V : P → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ) → ℂ) (p : P) (z : ℂ) : Prop :=
  ∃ (N : ℕ) (b : Fin N → P → ℂ) (Y : Fin N → Π x : M, TangentSpace (𝓡 m) x)
    (w : Fin N → EuclideanSpace ℝ (Fin (m + 1))),
    (∀ i, L.IsSmoothSection k (b i)) ∧
    (∀ i, ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 m) M)) ∧
    (∀ᶠ q in 𝓝 p, ∀ α, V q α = ∑ i, b i q * α (Y i (L.proj q))) ∧
    (∀ i, L.dproj p (w i) = Y i (L.proj p)) ∧
    z = ∑ i, (L.cov k (b i) p (w i) + b i p *
      LinearMap.trace ℝ (TangentSpace (𝓡 m) (L.proj p)) (D.cov (Y i) (L.proj p)).toLinearMap)

/-- The trace of the covariant derivative of `b ⊗ Y` in a frame of Hamiltonian fields. -/
theorem exists_trace_eq_sum [T2Space P] (D : KahlerConnection K) (p : P) :
    ∃ (W : Fin m → Π p : P, TangentSpace (𝓡 (m + 1)) p)
      (Z : Fin m → Π x : M, TangentSpace (𝓡 m) x),
      (∀ l, ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Z l x⟩ : TangentBundle (𝓡 m) M)) ∧
      ∀ {k : ℕ+} {b : P → ℂ} {Y : Π x : M, TangentSpace (𝓡 m) x}
        {w : EuclideanSpace ℝ (Fin (m + 1))}, L.IsSmoothSection k b →
        ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) →
        L.dproj p w = Y (L.proj p) →
        L.cov k b p w + b p *
          LinearMap.trace ℝ (TangentSpace (𝓡 m) (L.proj p)) (D.cov Y (L.proj p)).toLinearMap =
        ∑ l, FurtherTheory.Faithful.fieldDeriv (W l)
          (fun q => (L.form (L.proj q) (Y (L.proj q)) (Z l (L.proj q)) : ℂ) * b q) p := by
  let := L.action
  obtain ⟨ξ, X, Z, hξ, hX, hZ, hXξ, hv⟩ := exists_hamiltonianFields K (L.proj p)
  choose W hW hWX using fun i => exists_horizontalLift L.isCircleConnection rfl (hX i)
  refine ⟨W, Z, hZ, fun {k b Y w} hb hY hw => ?_⟩
  have hy : ∀ l, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => L.form x (Y x) (Z l x) := fun l x =>
    (K.symplecticForm.contMDiffAt_apply (hY x) (hZ l x)).congr_of_eventuallyEq
      (.of_forall fun x => (K.symplecticForm_apply x _ _).symm)
  -- the divergence of the field
  have h1 : LinearMap.trace ℝ (TangentSpace (𝓡 m) (L.proj p)) (D.cov Y (L.proj p)).toLinearMap =
      ∑ l, mvfderiv (𝓡 m) (fun x => L.form x (Y x) (Z l x)) (L.proj p) (X l (L.proj p)) := by
    rw [trace_cov_sum_smul D (fun l => (hy l).mdifferentiableAt (by simp))
      (fun l => (hX l).mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
      (hv.mono fun x hx => (hx (Y x)).symm)]
    exact Finset.sum_congr rfl fun l _ => by
      rw [trace_cov_eq_zero D (hξ l) (hX l) (hXξ l), mul_zero, add_zero]
  -- the derivative of the section along the field
  obtain ⟨A, hA⟩ := hb.exists_cov_eq
  have h2 : ∀ l, L.cov k b p (W l p) = FurtherTheory.Faithful.fieldDeriv (W l) b p := fun l => by
    have h3 : L.cov k b p (W l p) = FurtherTheory.Faithful.fieldDeriv (W l) b p +
      ((k : ℕ) * L.θ p (W l p) : ℝ) * Complex.I * b p := rfl
    rw [h3, (hWX l p).2, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul, add_zero]
  have h3 : L.cov k b p w = ∑ l, (L.form (L.proj p) (Y (L.proj p)) (Z l (L.proj p)) : ℂ) *
      FurtherTheory.Faithful.fieldDeriv (W l) b p := by
    refine (hA p w).trans ((congrArg (A p) (hw.trans (hv.self_of_nhds (Y (L.proj p))).symm)).trans
      ((map_sum (A p) _ _).trans (Finset.sum_congr rfl fun l _ => ?_)))
    exact (map_smul (A p) _ _).trans (Complex.real_smul.trans (congrArg _
      ((congrArg (A p) (hWX l p).1.symm).trans ((hA p _).symm.trans (h2 l)))))
  have h4 : ∀ l, FurtherTheory.Faithful.fieldDeriv (W l)
      (fun q => (L.form (L.proj q) (Y (L.proj q)) (Z l (L.proj q)) : ℂ)) p =
      (mvfderiv (𝓡 m) (fun x => L.form x (Y x) (Z l x)) (L.proj p) (X l (L.proj p)) : ℝ) :=
    fun l => by
    refine (fieldDeriv_clm_comp Complex.ofRealCLM (W l)
      (((hy l).comp L.contMDiff_proj).mdifferentiableAt (by simp))).trans
        (congrArg (fun a : ℝ => (a : ℂ)) ?_)
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ => T (W l p))
      (mfderiv_comp p ((hy l).mdifferentiableAt (by simp))
        (L.contMDiff_proj.mdifferentiableAt (by simp)))).trans
      (congrArg (mvfderiv (𝓡 m) (fun x => L.form x (Y x) (Z l x)) (L.proj p)) (hWX l p).1)
  rw [h3, h1, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fieldDeriv_mul (W l)
    (f := fun q => (L.form (L.proj q) (Y (L.proj q)) (Z l (L.proj q)) : ℂ))
    ((Complex.ofRealCLM.contMDiff.comp ((hy l).comp L.contMDiff_proj)).mdifferentiableAt (by simp))
    (hb.1.mdifferentiableAt (by simp)), h4, mul_comm (b p)]

omit [T2Space M] in
/-- The form of a Kähler structure on two smooth fields is smooth. -/
theorem contMDiff_form (K : KahlerStructure (𝓡 m) L.form) {Y Z : Π x : M, TangentSpace (𝓡 m) x}
    (hY : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M))
    (hZ : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M)) :
    ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => L.form x (Y x) (Z x) := fun x =>
  (K.symplecticForm.contMDiffAt_apply (hY x) (hZ x)).congr_of_eventuallyEq
    (.of_forall fun x => (K.symplecticForm_apply x _ _).symm)

/-- **The trace of the covariant derivative is well defined.** -/
theorem IsCovariantTrace.unique [T2Space P] {V : P → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ) → ℂ}
    {z z' : ℂ} (h : L.IsCovariantTrace D k V p z) (h' : L.IsCovariantTrace D k V p z') :
    z = z' := by
  obtain ⟨W, Z, hZ, hWZ⟩ := exists_trace_eq_sum D p
  have key : ∀ {z}, L.IsCovariantTrace D k V p z → z = ∑ l, FurtherTheory.Faithful.fieldDeriv (W l)
      (fun q => V q (complexCovector (E := EuclideanSpace ℝ (Fin m)) (L.form (L.proj q))
        (Z l (L.proj q)))) p := by
    rintro z ⟨N, b, Y, w, hb, hY, hV, hw, rfl⟩
    rw [Finset.sum_congr rfl fun i _ => hWZ (hb i) (hY i) (hw i), Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← fieldDeriv_sum (W l) Finset.univ
      (f := fun i q => (L.form (L.proj q) (Y i (L.proj q)) (Z l (L.proj q)) : ℂ) * b i q)
      fun i => (contMDiff_complex_mul (Complex.ofRealCLM.contMDiff.comp
        ((contMDiff_form K (hY i) (hZ l)).comp L.contMDiff_proj)) (hb i).1).mdifferentiableAt
          (by simp)]
    refine congrArg (fun T : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℂ => T (W l p))
      (Filter.EventuallyEq.mfderiv_eq ?_)
    filter_upwards [hV] with q hq
    exact ((hq (complexCovector (E := EuclideanSpace ℝ (Fin m)) (L.form (L.proj q))
      (Z l (L.proj q)))).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)).symm
  exact (key h).trans (key h').symm

/-- **The second order term is a trace.**  For a decomposition `G = ∑ a_ij X_i ⊗ X_j` with
Hamiltonian fields, lifted to the circle bundle, `∑ ∇_{X_i} (a_ij ∇_{X_j} s)` is the trace of
`∇(G∇s)`. -/
theorem IsHamiltonianDecomposition.isCovariantTrace [T2Space P] (D : KahlerConnection K)
    {G : M → LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ)} {N : ℕ}
    {a : Fin N → Fin N → M → ℂ} {h : Fin N → M → ℝ} {W : Fin N → P → EuclideanSpace ℝ (Fin (m + 1))}
    (hd : L.IsHamiltonianDecomposition G p a h W) (hs : L.IsSmoothSection k s)
    {A : P → EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ} (hA : ∀ q w, L.cov k s q w = A q (L.dproj q w)) :
    L.IsCovariantTrace D k (fun q α => G (L.proj q) α (A q)) p
      (∑ i, ∑ j, L.cov k (fun q => a i j (L.proj q) * L.cov k s q (W j q)) p (W i p)) := by
  let := L.action
  have hnd := eq_zero_of_form_eq_zero K
  choose X hX hXh using fun i => exists_representingField (I := 𝓡 m) (B := L.form)
    (fun Z Z' hZ hZ' => contMDiff_form K hZ hZ') hnd
    (α := fun x => mfderiv (𝓡 m) 𝓘(ℝ) (h i) x) fun Z hZ => contMDiff_mfderiv_apply (hd.2.1 i) hZ
  choose V hV hVX using fun i => exists_horizontalLift L.isCircleConnection rfl (hX i)
  have hWX : ∀ᶠ q in 𝓝 p, ∀ i, L.dproj q (W i q) = X i (L.proj q) := by
    filter_upwards [hd.2.2.1] with q hq i
    refine sub_eq_zero.1 (hnd (L.proj q) _ fun w => ?_)
    have h1 := DFunLike.congr_fun (hq i) w
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => T w)
      (map_sub (L.form (L.proj q)) _ _)).trans (sub_eq_zero.2 (h1.trans (hXh i _ w).symm))
  have hcov : ∀ j q, L.dproj q (W j q) = X j (L.proj q) →
      L.cov k s q (W j q) = FurtherTheory.Faithful.fieldDeriv (V j) s q := fun j q hq => by
    have h1 : L.cov k s q (V j q) = FurtherTheory.Faithful.fieldDeriv (V j) s q +
      ((k : ℕ) * L.θ q (V j q) : ℝ) * Complex.I * s q := rfl
    rw [(hVX j q).2, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul, add_zero] at h1
    exact (hA q _).trans ((congrArg (A q) (hq.trans (hVX j q).1.symm)).trans
      ((hA q _).symm.trans h1))
  refine ⟨N, fun i q => ∑ j, a i j (L.proj q) * FurtherTheory.Faithful.fieldDeriv (V j) s q, X,
    fun i => W i p, fun i => .sum fun j => (hs.fieldDeriv (hV j) (hVX j)).mul (hd.1 i j), hX, ?_,
    hWX.self_of_nhds, ?_⟩
  · filter_upwards [hWX, hd.2.2.2] with q hq hq' α
    rw [← Disproofs.sum_eq_of_isBivectorDecomposition (E := EuclideanSpace ℝ (Fin m))
      (Ω := L.form (L.proj q)) (fun w hw => hnd _ w fun v =>
        (K.form_swap _ w v).trans (neg_eq_zero.2 (hw v))) hq' α (A q)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hcov j q (hq j), hA, mul_right_comm, hq i]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [trace_cov_eq_zero D (hd.2.1 i) (hX i) (hXh i), Complex.ofReal_zero, mul_zero, add_zero]
    have h1 : ∀ j, L.IsSmoothSection k fun q =>
        a i j (L.proj q) * FurtherTheory.Faithful.fieldDeriv (V j) s q := fun j =>
      (hs.fieldDeriv (hV j) (hVX j)).mul (hd.1 i j)
    have h2 : ∀ f : P → ℂ, L.cov k f p (W i p) =
      FurtherTheory.Faithful.fieldDeriv (fun _ => W i p) f p +
        ((k : ℕ) * L.θ p (W i p) : ℝ) * Complex.I * f p := fun _ => rfl
    have h3 : ∀ j, L.cov k (fun q => a i j (L.proj q) * L.cov k s q (W j q)) p (W i p) =
        L.cov k (fun q => a i j (L.proj q) * FurtherTheory.Faithful.fieldDeriv (V j) s q) p
          (W i p) := fun j => covDeriv_congr (by
      filter_upwards [hWX] with q hq
      rw [hcov j q (hq j)]) _
    refine (Finset.sum_congr rfl fun j _ => (h3 j).trans (h2 _)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (congrArg (· + _) (fieldDeriv_sum (fun _ => W i p) Finset.univ fun j =>
      (h1 j).1.mdifferentiableAt (by simp)).symm).trans (h2 _).symm

/-- **A smooth tensor has a decomposition near every point.** -/
theorem exists_isHamiltonianDecomposition_near [T2Space P]
    (L : PrequantumCircleBundle (𝓡 m) M (𝓡 (m + 1)) P) (K : KahlerStructure (𝓡 m) L.form)
    {J' : M → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)}
    (hJ' : ∀ X : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) →
        ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, J' x (X x)⟩ : TangentBundle (𝓡 m) M))
    {G : M → LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ)}
    (hG : ∀ x, IsContractedBivector (E := EuclideanSpace ℝ (Fin m)) (K.J x) (J' x)
      (complexCovector (E := EuclideanSpace ℝ (Fin m)) (ContinuousLinearMap.flip (L.form x)))
      (G x)) (p : P) :
    ∃ (N : ℕ) (a : Fin N → Fin N → M → ℂ) (h : Fin N → M → ℝ)
      (W : Fin N → P → EuclideanSpace ℝ (Fin (m + 1))), L.IsHamiltonianDecomposition G p a h W := by
  let := L.action
  obtain ⟨ξ, X, Z, hξ, hX, hZ, hXξ, hv⟩ := exists_hamiltonianFields K (L.proj p)
  choose W hW hWX using fun i => exists_horizontalLift L.isCircleConnection rfl (hX i)
  refine ⟨m, fun i j x => -((1 / 2 : ℂ) * ((L.form x (J' x (Z j x)) (Z i x) : ℂ) -
    Complex.I * (L.form x (K.J x (J' x (Z j x))) (Z i x) : ℂ))), ξ, W, fun i j => ?_, hξ,
      .of_forall fun q i => ?_, ?_⟩
  · have h1 := contMDiff_form K (hJ' _ (hZ j)) (hZ i)
    have h2 := contMDiff_form K (K.contMDiff_J _ (hJ' _ (hZ j))) (hZ i)
    have h3 : ContDiff ℝ ∞ fun y : ℝ × ℝ => -((1 / 2 : ℂ) * ((y.1 : ℂ) - Complex.I * (y.2 : ℂ))) :=
      (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).sub
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)))).neg
    exact h3.contMDiff.comp (h1.prodMk_space h2)
  · ext v
    exact (congrArg (fun w => L.form (L.proj q) w v) (hWX i q).1).trans (hXξ i (L.proj q) v)
  · filter_upwards [L.contMDiff_proj.continuous.continuousAt.eventually hv] with q hq
    let B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := L.form (L.proj q)
    let x : Fin m → EuclideanSpace ℝ (Fin m) := fun i => X i (L.proj q)
    let z : Fin m → EuclideanSpace ℝ (Fin m) := fun i => Z i (L.proj q)
    have h1 : ∀ v, ∑ i, B v (z i) • x i = v := hq
    have h2 : ∀ v, ∑ i, B (x i) v • z i = v := fun v => by
      refine sub_eq_zero.1 (eq_zero_of_form_eq_zero K (L.proj q) _ fun w => ?_)
      have h5 : B w (∑ i, B (x i) v • z i) = B w v := by
        conv_rhs => rw [← h1 w]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, mul_comm]
      refine (K.form_swap _ _ _).trans (neg_eq_zero.2 ?_)
      exact (map_sub (B w) _ _).trans (sub_eq_zero.2 h5)
    have h3 : (fun i => L.dproj q (W i q)) = x := funext fun i => (hWX i q).1
    have h4 := (isContractedBivector_flip_iff (B := B) (K.form_swap _)).1 (hG (L.proj q))
    rw [h3]
    exact isBivectorDecomposition_neg (isBivectorDecomposition_of_dual h1 h2 h4)

end PrequantumCircleBundle

/-- The part `∂F` of type `(1, 0)` of the differential `φ` of a real function `F`, for the complex
structure `J` of the tangent space. -/
def delCovector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (J : E →L[ℝ] E)
    (φ : E →L[ℝ] ℝ) : E →L[ℝ] ℂ :=
  (2⁻¹ : ℂ) • (Complex.ofRealCLM.comp φ - Complex.I • Complex.ofRealCLM.comp (φ.comp J))

/-- On the part `∂F` of `dF` a contracted bivector has the same value as on `dF`. -/
theorem apply_delCovector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E →L[ℝ] E}
    (hJ : ∀ v, J (J v) = -v) {J' : E → E} {η : E → E →L[ℝ] ℂ}
    {G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)} (hG : IsContractedBivector J J' η G) (α : E →L[ℝ] ℂ)
    (φ : E →L[ℝ] ℝ) : G α (delCovector J φ) = G α (Complex.ofRealCLM.comp φ) := by
  have h1 : Complex.ofRealCLM.comp φ - delCovector J φ =
      (2⁻¹ : ℂ) • (Complex.ofRealCLM.comp φ + Complex.I • Complex.ofRealCLM.comp (φ.comp J)) := by
    rw [delCovector]
    module
  rw [eq_comm, ← sub_eq_zero, ← map_sub, h1, hG.symm]
  refine hG.vanish _ _ fun v => ?_
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, hJ, map_neg, smul_eq_mul,
    Complex.ofRealCLM_apply]
  linear_combination (2⁻¹ * (φ (J v) : ℂ)) * Complex.I_sq

section Formula

variable {m : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) P] [IsManifold (𝓡 (m + 1)) ∞ P] [T2Space P]
  {L : PrequantumCircleBundle (𝓡 m) M (𝓡 (m + 1)) P} {𝒯 : Type*} {n : ℕ} {k : ℕ+}
  {J : 𝒯 → Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x} {F : 𝒯 → M → ℝ} {c : ℝ → 𝒯}
  {t : ℝ} {u : (P → ℂ) → P → ℂ}

/-- **The published formula in the words of the source.**  The second order term `Δ_G s` is the
trace of `∇(G∇s)`, for the connection of the Kähler metric on the tangent bundle, and the first
order term is `∇_{G∂F} s`, the value of `G` on `∇s` and `∂F`.  The values of `G` lie in the
holomorphic tangent bundle, so only the parts of type `(1, 0)` of the derivatives count. -/
theorem isPublishedFormula_iff {K : KahlerStructure (𝓡 m) L.form} (hK : K.J = J (c t))
    (D : KahlerConnection K) (hF : ArePublishedPotentials L.form n J F)
    {J' : M → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)}
    (hJ : ∀ x Y, HasDerivAt
      (fun τ => (J (c τ) x : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) Y) (J' x Y) t)
    (hJ' : ∀ X : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) →
        ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, J' x (X x)⟩ : TangentBundle (𝓡 m) M))
    {F' : M → ℝ} (hF' : ∀ x, HasDerivAt (fun τ => F (c τ) x) (F' x) t)
    {G : M → LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ)}
    (hG : ∀ x, @IsContractedBivector (EuclideanSpace ℝ (Fin m)) _ _ (J (c t) x) (J' x)
      (@complexCovector (EuclideanSpace ℝ (Fin m)) _ _ (ContinuousLinearMap.flip (L.form x)))
      (G x)) :
    IsPublishedFormula L n k J F c t u ↔ ∀ s, L.IsSmoothSection k s → ∀ p,
      ∃ (A : P → EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ) (Δ : ℂ),
        (∀ q w, L.cov k s q w = A q (L.dproj q w)) ∧
        L.IsCovariantTrace D k (fun q α => G (L.proj q) α (A q)) p Δ ∧
        u s p = 1 / (2 * ((k : ℂ) + n)) * (Δ - 2 * G (L.proj p) (A p)
          (delCovector (J (c t) (L.proj p)) (mvfderiv (𝓡 m) (F (c t)) (L.proj p))) +
            k * F' (L.proj p) * s p) := by
  have hnd := eq_zero_of_form_eq_zero K
  have hnd' : ∀ x (w : EuclideanSpace ℝ (Fin m)), (∀ v, L.form x v w = 0) → w = 0 := fun x w hw =>
    hnd x w fun v => (K.form_swap _ w v).trans (neg_eq_zero.2 (hw v))
  have key : ∀ {s p N} {a : Fin N → Fin N → M → ℂ} {h : Fin N → M → ℝ}
      {W : Fin N → P → EuclideanSpace ℝ (Fin (m + 1))}
      {A : P → EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ}, L.IsHamiltonianDecomposition G p a h W →
      (∀ q w, L.cov k s q w = A q (L.dproj q w)) →
      publishedFormulaValue (L.cov k) k n (fun i j q => a i j (L.proj q)) W
        (fun j => mvfderiv (𝓡 m) (F (c t)) (L.proj p) (L.dproj p (W j p))) (F' (L.proj p)) s p =
      1 / (2 * ((k : ℂ) + n)) *
        ((∑ i, ∑ j, L.cov k (fun q => a i j (L.proj q) * L.cov k s q (W j q)) p (W i p)) -
          2 * G (L.proj p) (A p)
            (delCovector (J (c t) (L.proj p)) (mvfderiv (𝓡 m) (F (c t)) (L.proj p))) +
          k * F' (L.proj p) * s p) := fun {s p N a h W A} hd hA => by
    have h1 : G (L.proj p) (A p)
        (delCovector (J (c t) (L.proj p)) (mvfderiv (𝓡 m) (F (c t)) (L.proj p))) =
        ∑ i, ∑ j, a i j (L.proj p) *
          (mvfderiv (𝓡 m) (F (c t)) (L.proj p) (L.dproj p (W j p)) : ℂ) * L.cov k s p (W i p) := by
      refine (apply_delCovector (fun v => by rw [← hK]; exact K.J_J _ v) (hG (L.proj p)) (A p)
        (mvfderiv (𝓡 m) (F (c t)) (L.proj p))).trans
          ((Disproofs.sum_eq_of_isBivectorDecomposition (hnd' _) hd.2.2.2.self_of_nhds
            (A p) _).symm.trans ?_)
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hA, mul_right_comm]
      rfl
    rw [h1]
    rfl
  constructor
  · rintro ⟨-, J₁, F₁, G₁, hJ₁, hF₁, hG₁, hu⟩ s hs p
    obtain rfl : J₁ = fun x Y => J' x Y :=
      funext₂ fun x Y => HasDerivAt.unique (F := EuclideanSpace ℝ (Fin m)) (hJ₁ x Y) (hJ x Y)
    obtain rfl : F₁ = F' := funext fun x => (hF₁ x).unique (hF' x)
    obtain ⟨A, hA⟩ := hs.exists_cov_eq
    obtain ⟨N, a, h, W, hd⟩ := L.exists_isHamiltonianDecomposition_near K hJ' (hK ▸ hG) p
    have hG' : G₁ = G := funext fun x => LinearMap.ext₂ fun α β => by
      obtain ⟨Y, Z, rfl⟩ := exists_eq_complexCovector (E := EuclideanSpace ℝ (Fin m))
        (Ω := ContinuousLinearMap.flip (L.form x)) (hnd x) β
      rw [map_add, map_add, map_smul, map_smul, (hG₁ x).contract, (hG₁ x).contract,
        (hG x).contract, (hG x).contract]
    refine ⟨A, _, hA, hd.isCovariantTrace D hs hA, ?_⟩
    rw [← key hd hA]
    exact hu s hs p N a h W (hG' ▸ hd)
  · refine fun H => ⟨hF, fun x => J' x, F', G, hJ, hF', hG, fun s hs p N a h W hd => ?_⟩
    obtain ⟨A, Δ, hA, hΔ, hu⟩ := H s hs p
    rw [hu, hΔ.unique (hd.isCovariantTrace D hs hA)]
    exact (key hd hA).symm

end Formula

end StatementNotions

end
