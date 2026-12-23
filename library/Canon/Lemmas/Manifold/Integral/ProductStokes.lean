/-
Stokes' theorem on the product of two manifolds with boundary.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.ProductForm.Slice
import Canon.Lemmas.Manifold.Integral.ProductStokes.Core

/-!
# Stokes' theorem on a product

`Manifold.integral_extDeriv_prod_eq`: if Stokes' theorem holds on the compact oriented manifolds
`M` and `N`, with boundary integrals over `P` and `Q`, then the integral of `dΘ` over `M × N` is
the integral over `P × N` plus `(-1) ^ dim M` times that over `M × Q` of the pull-backs of `Θ`.
The product need not be a manifold with boundary.
`Manifold.integral_extDeriv_prod_eq_of_slices`: the same if it holds for the slices of `Θ`.
`Manifold.integral_extDeriv_prod_eq_right`: the case of a closed first factor, of any dimension.
-/

open scoped Manifold ContDiff Topology
open Module Set Function ContinuousAlternatingMap

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- The determinant in a basis, as a continuous alternating map. -/
def basisDetForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (b : Basis (Fin n) ℝ E) : E [⋀^Fin n]→L[ℝ] ℝ where
  toMultilinearMap := b.det.toMultilinearMap
  cont := by
    have : FiniteDimensional ℝ E := Module.Finite.of_basis b
    change Continuous fun v => b.det v
    simp only [Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [Basis.toMatrix_apply]
    exact ((b.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)
  map_eq_zero_of_eq' := b.det.map_eq_zero_of_eq

/-- A form of top degree with a given value on a basis. -/
def topFormWith {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {n : ℕ} (b : Basis (Fin n) ℝ E) (c : V) : E [⋀^Fin n]→L[ℝ] V :=
  (ContinuousLinearMap.toSpanSingleton ℝ c).compContinuousAlternatingMap (basisDetForm b)

/-- The values of a form of top degree with a given value on a basis. -/
theorem topFormWith_apply {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} (b : Basis (Fin n) ℝ E) (c : V)
    (v : Fin n → E) : topFormWith b c v = b.det v • c :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [MeasurableSpace F'] [BorelSpace F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace G' Q] [IsManifold J' ∞ Q]
  [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  [T2Space P] [CompactSpace P] [T2Space Q] [CompactSpace Q]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k l m : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space M]
  [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The determinant of vectors of the factors in given places is the product of the determinants. -/
theorem det_reindex_elimVectors {a q : ℕ} (h : a + q = m) (b : Basis (Fin a) ℝ E)
    (b' : Basis (Fin q) ℝ F) (x : M) (y : N) (v : Fin a → TangentSpace I x)
    (w : Fin q → TangentSpace J y) :
    ((b.prod b').reindex (appendSlots h)).det
        (show Fin m → E × F from elimVectors h v w) =
      b.det (show Fin a → E from v) * b'.det (show Fin q → F from w) := by
  set B := (b.prod b').reindex (appendSlots h)
  set D : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] ℝ := fun _ => basisDetForm B
  have hB : (show Fin m → E × F from elimVectors (x := x) (y := y) h
      (show Fin a → TangentSpace I x from b) (show Fin q → TangentSpace J y from b')) = B := by
    funext i
    simp only [elimVectors, B, Basis.reindex_apply]
    rcases (appendSlots h).symm i with c | c <;> exact Prod.ext (by simp; rfl) (by simp; rfl)
  have h1 : sliceLeft D h y w x v =
      b'.det (show Fin q → F from w) • sliceLeft D h y (show Fin q → TangentSpace J y from b') x v :=
    congrFun (congrArg DFunLike.coe (congrFun (sliceLeft_eq_det_smul (Θ := D) h y b' w) x)) v
  have h2 : sliceRight D h x v y (show Fin q → TangentSpace J y from b') =
      b.det (show Fin a → E from v) • sliceRight D h x (show Fin a → TangentSpace I x from b) y
        (show Fin q → TangentSpace J y from b') :=
    congrFun (congrArg DFunLike.coe (congrFun (sliceRight_eq_det_smul (Θ := D) h x b v) y)) _
  rw [sliceLeft_apply, sliceLeft_apply] at h1
  rw [sliceRight_apply, sliceRight_apply] at h2
  refine h1.trans ?_
  rw [h2, smul_eq_mul, smul_eq_mul]
  have h3 : B.det (show Fin m → E × F from elimVectors (x := x) (y := y) h
      (show Fin a → TangentSpace I x from b) (show Fin q → TangentSpace J y from b')) = 1 := by
    rw [hB, B.det_self]
  show _ * (_ * B.det _) = _
  rw [h3]
  ring

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] [T2Space M]
  [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The derivative of a smooth form of codegree one on a product is the sum of two forms continuous
in charts, the derivatives of the slices in the two variables. -/
theorem exists_extDeriv_eq_add (hk : k + 1 = finrank ℝ E) (hl : l + 1 = finrank ℝ F)
    (hsum : k + 1 + (l + 1) = m + 1) (hkl : k + (l + 1) = m) (hlk : k + 1 + l = m)
    {Θ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] V}
    (hΘ : IsSmoothForm (I.prod J) Θ) :
    ∃ γ₁ γ₂ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin (m + 1)]→L[ℝ] V,
      ContinuousInCharts (I.prod J) γ₁ ∧ ContinuousInCharts (I.prod J) γ₂ ∧
      extDeriv (I.prod J) Θ = (fun p => γ₁ p + γ₂ p) ∧
      ∀ (x : M) (y : N) (v : Fin (k + 1) → TangentSpace I x)
        (w : Fin (l + 1) → TangentSpace J y),
        γ₁ (x, y) (elimVectors hsum v w) = extDeriv I (sliceLeft Θ hkl y w) x v ∧
        γ₂ (x, y) (elimVectors hsum v w) =
          (-1 : ℝ) ^ (k + 1) • extDeriv J (sliceRight Θ hlk x v) y w := by
  set bE : Basis (Fin (k + 1)) ℝ E := (finBasis ℝ E).reindex (finCongr hk.symm)
  set bF : Basis (Fin (l + 1)) ℝ F := (finBasis ℝ F).reindex (finCongr hl.symm)
  set B : Basis (Fin (m + 1)) ℝ (E × F) := (bE.prod bF).reindex (appendSlots hsum)
  set dL : M → N → V := fun x y =>
    extDeriv I (sliceLeft Θ hkl y (show Fin (l + 1) → TangentSpace J y from bF)) x
      (show Fin (k + 1) → TangentSpace I x from bE)
  set γ₁ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin (m + 1)]→L[ℝ] V := fun p =>
    show (E × F) [⋀^Fin (m + 1)]→L[ℝ] V from topFormWith B (dL p.1 p.2)
  set γ₂ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin (m + 1)]→L[ℝ] V := fun p =>
    extDeriv (I.prod J) Θ p - γ₁ p
  -- the first part on vectors of the factors
  have h₁ : ∀ (x : M) (y : N) (v : Fin (k + 1) → TangentSpace I x)
      (w : Fin (l + 1) → TangentSpace J y),
      γ₁ (x, y) (elimVectors hsum v w) = extDeriv I (sliceLeft Θ hkl y w) x v := by
    intro x y v w
    show B.det _ • dL x y = _
    rw [det_reindex_elimVectors hsum bE bF x y v w, sliceLeft_eq_det_smul hkl y bF w, extDeriv_smul]
    show _ = bF.det (show Fin (l + 1) → F from w) •
      extDeriv I (sliceLeft Θ hkl y (show Fin (l + 1) → TangentSpace J y from bF)) x v
    rw [mul_comm, ← smul_smul]
    exact congrArg (bF.det (show Fin (l + 1) → F from w) • ·) (alternatingMap_eq_det_smul bE
      (extDeriv I (sliceLeft Θ hkl y (show Fin (l + 1) → TangentSpace J y from bF)) x
        ).toAlternatingMap v).symm
  have h₂ : ∀ (x : M) (y : N) (v : Fin (k + 1) → TangentSpace I x)
      (w : Fin (l + 1) → TangentSpace J y),
      γ₂ (x, y) (elimVectors hsum v w) =
        (-1 : ℝ) ^ (k + 1) • extDeriv J (sliceRight Θ hlk x v) y w := fun x y v w => by
    show extDeriv (I.prod J) Θ (x, y) _ - γ₁ (x, y) _ = _
    rw [h₁, extDeriv_apply_prod hΘ hsum hkl hlk, add_sub_cancel_left]
  -- continuity
  have hc₁ : ContinuousInCharts (I.prod J) γ₁ := by
    rintro ⟨c, c'⟩ v
    have hsrc : (extChartAt (I.prod J) (c, c')).source =
        (extChartAt I c).source ×ˢ (extChartAt J c').source := by
      rw [extChartAt_prod]; rfl
    rw [hsrc]
    refine ((continuousOn_const (c := B.det v)).smul
      (continuousOn_extDeriv_sliceLeft hΘ hkl c c' bE bF)).congr ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    let T : (E × F) →ₗ[ℝ] (E × F) := tangentCoordChange (I.prod J) (c, c') (x, y) (x, y)
    let g : (E × F) [⋀^Fin (m + 1)]→ₗ[ℝ] V :=
      ((γ₁ (x, y)).toAlternatingMap : (E × F) [⋀^Fin (m + 1)]→ₗ[ℝ] V).compLinearMap T
    refine (alternatingMap_eq_det_smul B g v).trans (congrArg (B.det v • ·) ?_)
    refine Eq.trans ?_ (h₁ x y (fun b => tangentCoordChange I c x x (bE b))
      (fun b => tangentCoordChange J c' y y (bF b)))
    show γ₁ (x, y) _ = γ₁ (x, y) _
    congr 1
    funext n
    show tangentCoordChange (I.prod J) (c, c') (x, y) (x, y) (B n) = _
    rw [tangentCoordChange_prod (p := (c, c')) (q := (x, y)) (z := (x, y))
      ⟨hx, mem_extChartAt_source (I := I) x⟩ ⟨hy, mem_extChartAt_source (I := J) y⟩]
    simp only [B, Basis.reindex_apply, elimVectors]
    rcases (appendSlots hsum).symm n with b | b <;> simp <;> rfl
  have hc₂ : ContinuousInCharts (I.prod J) γ₂ := fun c v =>
    (hΘ.extDeriv.continuousInCharts (I.prod J) c v).sub (hc₁ c v)
  refine ⟨γ₁, γ₂, hc₁, hc₂, funext fun p => ?_, fun x y v w => ⟨h₁ x y v w, h₂ x y v w⟩⟩
  exact (add_sub_cancel (γ₁ p) (extDeriv (I.prod J) Θ p)).symm

/-- Stokes' theorem on a product for a form on whose slices it holds, with boundary integrals over
`P` by `i` and over `Q` by `j`. -/
theorem integral_extDeriv_prod_eq_of_slices [CompleteSpace V] {oM : Orientation I M}
    {oN : Orientation J N} {oP : Orientation I' P} {oQ : Orientation J' Q} {i : P → M}
    (hi : ContMDiff I' I ∞ i) {j : Q → N} (hj : ContMDiff J' J ∞ j)
    (hk : k + 1 = finrank ℝ E) (hl : l + 1 = finrank ℝ F) (hP : k = finrank ℝ E')
    (hQ : l = finrank ℝ F') (hkl : k + (l + 1) = m) (hlk : k + 1 + l = m)
    {Θ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] V}
    (hΘ : IsSmoothForm (I.prod J) Θ)
    (hM : ∀ (y : N) (w : Fin (l + 1) → TangentSpace J y),
      integral I oM (extDeriv I (sliceLeft Θ hkl y w)) =
        integral I' oP (pullback I' I i (sliceLeft Θ hkl y w)))
    (hN : ∀ (x : M) (v : Fin (k + 1) → TangentSpace I x),
      integral J oN (extDeriv J (sliceRight Θ hlk x v)) =
        integral J' oQ (pullback J' J j (sliceRight Θ hlk x v))) :
    integral (I.prod J) (oM.prod oN) (extDeriv (I.prod J) Θ) =
      integral (I'.prod J) (oP.prod oN) (pullback (I'.prod J) (I.prod J) (Prod.map i id) Θ) +
        (-1 : ℝ) ^ (k + 1) • integral (I.prod J') (oM.prod oQ)
          (pullback (I.prod J') (I.prod J) (Prod.map id j) Θ) := by
  have hm : m + 1 = finrank ℝ (E × F) := by rw [finrank_prod, ← hk, ← hl]; omega
  have hsum : k + 1 + (l + 1) = m + 1 := by omega
  have hmP : m = finrank ℝ (E' × F) := by rw [finrank_prod, ← hP, ← hl]; omega
  have hmQ : m = finrank ℝ (E × F') := by rw [finrank_prod, ← hQ, ← hk]; omega
  obtain ⟨γ₁, γ₂, hc₁, hc₂, hadd, hγ⟩ := exists_extDeriv_eq_add hk hl hsum hkl hlk hΘ
  set bE : Basis (Fin (k + 1)) ℝ E := (finBasis ℝ E).reindex (finCongr hk.symm)
  set bF : Basis (Fin (l + 1)) ℝ F := (finBasis ℝ F).reindex (finCongr hl.symm)
  -- the boundary integrals of the slices, as forms
  set α₁ : (y : N) → TangentSpace J y [⋀^Fin (l + 1)]→L[ℝ] V := fun y =>
    show F [⋀^Fin (l + 1)]→L[ℝ] V from topFormWith bF (integral I' oP
      (pullback I' I i (sliceLeft Θ hkl y (show Fin (l + 1) → TangentSpace J y from bF))))
  set α₂ : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] V := fun x =>
    show E [⋀^Fin (k + 1)]→L[ℝ] V from topFormWith bE (integral J' oQ
      (pullback J' J j (sliceRight Θ hlk x (show Fin (k + 1) → TangentSpace I x from bE))))
  have hα₁ : ∀ (y : N) (w : Fin (l + 1) → TangentSpace J y),
      α₁ y w = integral I' oP (pullback I' I i (sliceLeft Θ hkl y w)) := fun y w => by
    rw [sliceLeft_eq_det_smul hkl y bF w, pullback_smul, integral_smul_top oP hP]
    rfl
  have hα₂ : ∀ (x : M) (v : Fin (k + 1) → TangentSpace I x),
      α₂ x v = integral J' oQ (pullback J' J j (sliceRight Θ hlk x v)) := fun x v => by
    rw [sliceRight_eq_det_smul hlk x bE v, pullback_smul, integral_smul_top oQ hQ]
    rfl
  -- Fubini in the two orders
  have e₁ : integral (I.prod J) (oM.prod oN) γ₁ = integral J oN α₁ :=
    integral_prod_eq_integral_integral_swap oM oN hk hl hm hc₁
      (β := fun y w => extDeriv I (sliceLeft Θ hkl y fun b => w (Fin.cast hl b)))
      (fun x y v w => by rw [concatFrame_eq_elimVectors v w hsum hk hl hm, (hγ _ _ _ _).1])
      fun y w => by rw [hα₁, hM]
  have e₂ : integral (I.prod J) (oM.prod oN) γ₂ = (-1 : ℝ) ^ (k + 1) • integral I oM α₂ := by
    rw [← integral_smul_top oM hk]
    refine integral_prod_eq_integral_integral oM oN hk hl hm hc₂
      (β := fun x v => (-1 : ℝ) ^ (k + 1) •
        extDeriv J (sliceRight Θ hlk x fun b => v (Fin.cast hk b)))
      (fun x y v w => by rw [concatFrame_eq_elimVectors v w hsum hk hl hm, (hγ _ _ _ _).2]; rfl)
      fun x v => ?_
    rw [integral_smul_top oN hl, hN]
    show (-1 : ℝ) ^ (k + 1) • α₂ x _ = _
    rw [hα₂]
  have e₁' : integral (I'.prod J) (oP.prod oN)
      (pullback (I'.prod J) (I.prod J) (Prod.map i id) Θ) = integral J oN α₁ :=
    integral_prod_eq_integral_integral_swap oP oN hP hl hmP
      ((hΘ.pullback (hi.prodMap contMDiff_id)).continuousInCharts (I'.prod J))
      (β := fun y w => pullback I' I i (sliceLeft Θ hkl y fun b => w (Fin.cast hl b)))
      (fun p y v w => by
        rw [concatFrame_eq_elimVectors v w hkl hP hl hmP]
        simp only [pullback_apply, sliceLeft_apply]
        congr 1
        funext n
        rw [mfderiv_prodMap ((hi p).mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
        simp only [elimVectors]
        rcases (appendSlots hkl).symm n with b | b
        · exact Prod.ext rfl rfl
        · exact Prod.ext (mfderiv I' I i p).map_zero rfl)
      fun y w => hα₁ y _
  have e₂' : integral (I.prod J') (oM.prod oQ)
      (pullback (I.prod J') (I.prod J) (Prod.map id j) Θ) = integral I oM α₂ :=
    integral_prod_eq_integral_integral oM oQ hk hQ hmQ
      ((hΘ.pullback (contMDiff_id.prodMap hj)).continuousInCharts (I.prod J'))
      (β := fun x v => pullback J' J j (sliceRight Θ hlk x fun b => v (Fin.cast hk b)))
      (fun x p v w => by
        rw [concatFrame_eq_elimVectors v w hlk hk hQ hmQ]
        simp only [pullback_apply, sliceRight_apply]
        congr 1
        funext n
        rw [mfderiv_prodMap mdifferentiableAt_id ((hj p).mdifferentiableAt (by simp)), mfderiv_id]
        simp only [elimVectors]
        rcases (appendSlots hlk).symm n with b | b
        · exact Prod.ext rfl (mfderiv J' J j p).map_zero
        · exact Prod.ext rfl rfl)
      fun x v => hα₂ x _
  rw [e₁', e₂', ← e₁, ← e₂, hadd, integral_add_of_continuousInCharts (I.prod J) _ hc₁ hc₂ hm]

/-- **Stokes' theorem on a product.**  On compact oriented manifolds `M`, `N` with Stokes'
theorem, with boundary integrals over `P` by `i` and over `Q` by `j`, the integral of `dΘ` over
`M × N` is the integral over `P × N` plus `(-1) ^ dim M` times that over `M × Q`. -/
theorem integral_extDeriv_prod_eq [CompleteSpace V] {oM : Orientation I M} {oN : Orientation J N}
    {oP : Orientation I' P} {oQ : Orientation J' Q} {i : P → M} (hi : ContMDiff I' I ∞ i)
    {j : Q → N} (hj : ContMDiff J' J ∞ j)
    (hM : ∀ η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V, IsSmoothForm I η →
      integral I oM (extDeriv I η) = integral I' oP (pullback I' I i η))
    (hN : ∀ η : (y : N) → TangentSpace J y [⋀^Fin l]→L[ℝ] V, IsSmoothForm J η →
      integral J oN (extDeriv J η) = integral J' oQ (pullback J' J j η))
    (hk : k + 1 = finrank ℝ E) (hl : l + 1 = finrank ℝ F) (hP : k = finrank ℝ E')
    (hQ : l = finrank ℝ F') (hm : m + 1 = finrank ℝ (E × F))
    {Θ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] V}
    (hΘ : IsSmoothForm (I.prod J) Θ) :
    integral (I.prod J) (oM.prod oN) (extDeriv (I.prod J) Θ) =
      integral (I'.prod J) (oP.prod oN) (pullback (I'.prod J) (I.prod J) (Prod.map i id) Θ) +
        (-1 : ℝ) ^ (k + 1) • integral (I.prod J') (oM.prod oQ)
          (pullback (I.prod J') (I.prod J) (Prod.map id j) Θ) := by
  have hm' : k + 1 + (l + 1) = m + 1 := by rw [hm, finrank_prod, hk, hl]
  exact integral_extDeriv_prod_eq_of_slices hi hj hk hl hP hQ (by omega) (by omega) hΘ
    (fun y w => hM _ (isSmoothForm_sliceLeft hΘ _ y w))
    fun x v => hN _ (isSmoothForm_sliceRight hΘ _ x v)

/-- **Stokes' theorem on a product with a closed factor.**  If exact forms of top degree on `M`
integrate to zero, for instance if `M` is closed of any dimension `a`, then the integral of `dΘ`
over `M × N` is `(-1) ^ a` times the integral over `M × Q` of the pull-back of `Θ`. -/
theorem integral_extDeriv_prod_eq_right [CompleteSpace V] {oM : Orientation I M}
    {oN : Orientation J N} {oQ : Orientation J' Q} {j : Q → N} (hj : ContMDiff J' J ∞ j) {a : ℕ}
    (hM : ∀ k, k + 1 = a → ∀ η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V, IsSmoothForm I η →
      integral I oM (extDeriv I η) = 0)
    (hN : ∀ η : (y : N) → TangentSpace J y [⋀^Fin l]→L[ℝ] V, IsSmoothForm J η →
      integral J oN (extDeriv J η) = integral J' oQ (pullback J' J j η))
    (ha : a = finrank ℝ E) (hl : l + 1 = finrank ℝ F) (hQ : l = finrank ℝ F')
    (hm : m + 1 = finrank ℝ (E × F))
    {Θ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] V}
    (hΘ : IsSmoothForm (I.prod J) Θ) :
    integral (I.prod J) (oM.prod oN) (extDeriv (I.prod J) Θ) =
      (-1 : ℝ) ^ a •
        integral (I.prod J') (oM.prod oQ) (pullback (I.prod J') (I.prod J) (Prod.map id j) Θ) := by
  have hsum : a + (l + 1) = m + 1 := by rw [hm, finrank_prod, ha, hl]
  have hlk : a + l = m := by omega
  have hmQ : m = finrank ℝ (E × F') := by rw [finrank_prod, ← hQ, ← ha]; omega
  set bE : Basis (Fin a) ℝ E := (finBasis ℝ E).reindex (finCongr ha.symm)
  set α : (x : M) → TangentSpace I x [⋀^Fin a]→L[ℝ] V := fun x =>
    show E [⋀^Fin a]→L[ℝ] V from topFormWith bE (integral J' oQ
      (pullback J' J j (sliceRight Θ hlk x (show Fin a → TangentSpace I x from bE))))
  have hα : ∀ (x : M) (v : Fin a → TangentSpace I x),
      α x v = integral J' oQ (pullback J' J j (sliceRight Θ hlk x v)) := fun x v => by
    rw [sliceRight_eq_det_smul hlk x bE v, pullback_smul, integral_smul_top oQ hQ]
    rfl
  have key : ∀ γ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin (m + 1)]→L[ℝ] V,
      ContinuousInCharts (I.prod J) γ → (∀ (x : M) (y : N) (v : Fin a → TangentSpace I x)
        (w : Fin (l + 1) → TangentSpace J y), γ (x, y) (elimVectors hsum v w) =
          (-1 : ℝ) ^ a • extDeriv J (sliceRight Θ hlk x v) y w) →
      integral (I.prod J) (oM.prod oN) γ = (-1 : ℝ) ^ a • integral I oM α := by
    intro γ hγc hγ
    rw [← integral_smul_top oM ha]
    refine integral_prod_eq_integral_integral oM oN ha hl hm hγc
      (β := fun x v => (-1 : ℝ) ^ a •
        extDeriv J (sliceRight Θ hlk x fun b => v (Fin.cast ha b)))
      (fun x y v w => by rw [concatFrame_eq_elimVectors v w hsum ha hl hm, hγ]; rfl) fun x v => ?_
    rw [integral_smul_top oN hl, hN _ (isSmoothForm_sliceRight hΘ hlk x _)]
    show (-1 : ℝ) ^ a • α x _ = _
    rw [hα]
  have e : integral (I.prod J') (oM.prod oQ)
      (pullback (I.prod J') (I.prod J) (Prod.map id j) Θ) = integral I oM α :=
    integral_prod_eq_integral_integral oM oQ ha hQ hmQ
      ((hΘ.pullback (contMDiff_id.prodMap hj)).continuousInCharts (I.prod J'))
      (β := fun x v => pullback J' J j (sliceRight Θ hlk x fun b => v (Fin.cast ha b)))
      (fun x p v w => by
        rw [concatFrame_eq_elimVectors v w hlk ha hQ hmQ]
        simp only [pullback_apply, sliceRight_apply]
        congr 1
        funext n
        rw [mfderiv_prodMap mdifferentiableAt_id ((hj p).mdifferentiableAt (by simp)), mfderiv_id]
        simp only [elimVectors]
        rcases (appendSlots hlk).symm n with b | b
        · exact Prod.ext rfl (mfderiv J' J j p).map_zero
        · exact Prod.ext rfl rfl)
      fun x v => hα x _
  rw [e]
  rcases a with _ | k
  · exact key _ (hΘ.extDeriv.continuousInCharts (I.prod J)) fun x y v w => by
      rw [extDeriv_apply_prod_zero hΘ hsum hlk, pow_zero, one_smul]
  · have hkl : k + (l + 1) = m := by omega
    obtain ⟨γ₁, γ₂, hc₁, hc₂, hadd, hγ⟩ := exists_extDeriv_eq_add ha hl hsum hkl hlk hΘ
    rw [hadd, integral_add_of_continuousInCharts (I.prod J) _ hc₁ hc₂ hm,
      key γ₂ hc₂ fun x y v w => (hγ x y v w).2]
    have h0 : integral (I.prod J) (oM.prod oN) γ₁ =
        integral J oN (0 : (y : N) → TangentSpace J y [⋀^Fin (l + 1)]→L[ℝ] V) :=
      integral_prod_eq_integral_integral_swap oM oN ha hl hm hc₁
        (β := fun y w => extDeriv I (sliceLeft Θ hkl y fun b => w (Fin.cast hl b)))
        (fun x y v w => by rw [concatFrame_eq_elimVectors v w hsum ha hl hm, (hγ _ _ _ _).1])
        fun y w => (hM k rfl _ (isSmoothForm_sliceLeft hΘ hkl y _)).symm
    have h00 := integral_smul_top oN hl 0
      (0 : (y : N) → TangentSpace J y [⋀^Fin (l + 1)]→L[ℝ] V)
    rw [zero_smul, zero_smul] at h00
    rw [h0, h00, zero_add]

end Manifold
