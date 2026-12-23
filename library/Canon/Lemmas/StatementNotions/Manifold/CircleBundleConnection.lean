/-
The Hermitian line bundles with connection of a circle bundle.
-/
import Canon.Geometry.Manifold.HermitianLineConnection
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.SubmersionSection
import Canon.Lemmas.StatementNotions.Manifold.CircleAngle
import Canon.Lemmas.StatementNotions.Manifold.CovectorForm
import Canon.QuantumRep.SUn.Prequantum

/-!
# The line bundles of a circle bundle with connection

Let `π : P → M` be a principal circle bundle with a connection form.  For every `r` the functions
`s` on `P` with `s (c • p) = c ^ (-r) * s p` are the sections of a Hermitian line bundle with
connection over `M`.  Its frames are those of the local sections of `π`.
-/

open Set Filter Function QuantumRep.SUn
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace StatementNotions

/-- The inner product of the unit vectors of two points of one orbit. -/
theorem inner_pow_circle {X : Type*} [MulAction Circle X] {u : X → Circle}
    (hu : ∀ (c : Circle) p, u (c • p) = c * u p) (r : ℕ) (c : Circle) (p : X) :
    inner ℂ ((u p : ℂ) ^ r) ((u (c • p) : ℂ) ^ r) = (c : ℂ) ^ r := by
  rw [RCLike.inner_apply, hu, Circle.coe_mul, mul_pow, map_pow, mul_assoc, ← mul_pow,
    Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, one_pow, mul_one]

/-- An inner product of numbers through a third number of norm one. -/
theorem inner_eq_mul_circle (a z : ℂ) (c : Circle) (r : ℕ) :
    inner ℂ a z = inner ℂ ((c : ℂ) ^ r) z * inner ℂ a ((c : ℂ) ^ r) := by
  have h1 : (c : ℂ) ^ r * conj ((c : ℂ) ^ r) = 1 := by
    rw [Complex.mul_conj, map_pow, Circle.normSq_coe, one_pow, Complex.ofReal_one]
  simp only [RCLike.inner_apply]
  linear_combination (-(z * conj a)) * h1

section Ratio

variable {E H F K M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [J.Boundaryless] [TopologicalSpace P] [ChartedSpace K P] [IsManifold J ∞ P] [T2Space P]
  [MulAction Circle P] (hfree : ∀ (c : Circle) (p : P), c • p = p → c = 1)
  (hrot : ContMDiff (𝓘(ℝ).prod J) J ∞ fun q : ℝ × P => Circle.exp q.1 • q.2)
  {θ : Π p : P, TangentSpace J p →L[ℝ] ℝ}
  (hvert : ∀ p, θ p (mfderiv 𝓘(ℝ) J (fun t : ℝ => Circle.exp t • p) 0 (1 : ℝ) : F) = 1)
  (hinv : ∀ (c : Circle) (p : P) (v : TangentSpace J p),
    θ (c • p) (mfderiv J J (fun q => c • q) p v) = θ p v)
  {u : P → Circle} (hu : ∀ (c : Circle) p, u (c • p) = c * u p) (r : ℕ)
  {σ τ : M → P} {x₀ : M} (hσ : ContMDiffAt I J ∞ σ x₀) (hτ : ContMDiffAt I J ∞ τ x₀)
  (h : ∀ᶠ x in 𝓝 x₀, ∃ c : Circle, c • σ x = τ x)
include hfree hrot hvert hinv hu hσ hτ h

/-- The inner product of the unit vectors of two smooth maps with values in the same orbits is
smooth, and the connection form gives its derivative. -/
theorem contMDiffAt_inner_pow_circle :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => inner ℂ ((u (σ x) : ℂ) ^ r) ((u (τ x) : ℂ) ^ r)) x₀ ∧
      ∀ v : TangentSpace I x₀, (id (mfderiv I 𝓘(ℝ, ℂ)
        (fun x => inner ℂ ((u (σ x) : ℂ) ^ r) ((u (τ x) : ℂ) ^ r)) x₀ v) : ℂ) =
          Complex.I * ((r * (θ (τ x₀) (mfderiv I J τ x₀ v) -
              θ (σ x₀) (mfderiv I J σ x₀ v)) : ℝ) : ℂ) *
            inner ℂ ((u (σ x₀) : ℂ) ^ r) ((u (τ x₀) : ℂ) ^ r) := by
  obtain ⟨s, hs, hsτ⟩ := exists_contMDiffAt_angle hrot hfree (fun p h0 => one_ne_zero
    ((hvert p).symm.trans ((congrArg (θ p : F →L[ℝ] ℝ) h0).trans (map_zero _)))) hσ hτ h
  have h1 : (fun x => inner ℂ ((u (σ x) : ℂ) ^ r) ((u (τ x) : ℂ) ^ r)) =ᶠ[𝓝 x₀]
      (fun t : ℝ => Complex.exp (r * t * Complex.I)) ∘ s := hsτ.mono fun x hx => by
    change inner ℂ ((u (σ x) : ℂ) ^ r) ((u (τ x) : ℂ) ^ r) = Complex.exp (r * s x * Complex.I)
    rw [← hx, inner_pow_circle hu, Circle.coe_exp, ← Complex.exp_nat_mul, mul_assoc]
  have h2 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (r * t * Complex.I) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  refine ⟨(h2.contMDiff.contMDiffAt.comp x₀ hs).congr_of_eventuallyEq h1, fun v => ?_⟩
  have h3 : HasFDerivAt (fun t : ℝ => Complex.exp (r * t * Complex.I))
      (ContinuousLinearMap.toSpanSingleton ℝ (Complex.exp (r * s x₀ * Complex.I) *
        (r * Complex.I))) (s x₀) := by
    have h4 : HasDerivAt (fun t : ℝ => (r * t * Complex.I : ℂ)) (r * Complex.I) (s x₀) := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s x₀)).const_mul (r : ℂ)).mul_const Complex.I
    exact h4.cexp.hasFDerivAt
  have h5 := ((h3.hasMFDerivAt.comp x₀
    (hs.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq h1).mfderiv
  have h6 := form_mfderiv_of_angle hrot hvert hinv (hs.mdifferentiableAt (by simp))
    (hσ.mdifferentiableAt (by simp)) hsτ v
  have h7 : inner ℂ ((u (σ x₀) : ℂ) ^ r) ((u (τ x₀) : ℂ) ^ r) =
      Complex.exp (r * s x₀ * Complex.I) := h1.self_of_nhds
  rw [h7, h6, add_sub_cancel_right]
  refine (congrArg (fun T : E →L[ℝ] ℂ => T v) h5).trans ?_
  change (id (mfderiv I 𝓘(ℝ) s x₀ v) : ℝ) • (Complex.exp (r * s x₀ * Complex.I) *
    (r * Complex.I)) = _
  rw [Complex.real_smul]
  push_cast
  ring

end Ratio

variable {E H F K M P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] [TopologicalSpace P]
  [ChartedSpace K P] [IsManifold J ∞ P] [T2Space P] [MulAction Circle P]
  (hfree : ∀ (c : Circle) (p : P), c • p = p → c = 1)
  (hrot : ContMDiff (𝓘(ℝ).prod J) J ∞ fun q : ℝ × P => Circle.exp q.1 • q.2)
  {π : P → M} (hπs : Surjective π) (hfib : ∀ p q, π p = π q ↔ ∃ c : Circle, c • p = q)
  (hπ : ContMDiff J I ∞ π) (hπd : ∀ p, Surjective (mfderiv J I π p))
  {θ : Π p : P, TangentSpace J p →L[ℝ] ℝ}
  (hθ : ∀ X : Π p : P, TangentSpace J p,
    ContMDiff J J.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle J P)) →
      ContMDiff J 𝓘(ℝ) ∞ fun p => θ p (X p))
  (hvert : ∀ p, θ p (mfderiv 𝓘(ℝ) J (fun t : ℝ => Circle.exp t • p) 0 (1 : ℝ) : F) = 1)
  (hinv : ∀ (c : Circle) (p : P) (v : TangentSpace J p),
    θ (c • p) (mfderiv J J (fun q => c • q) p v) = θ p v)

omit [TopologicalSpace P] [T2Space P] [TopologicalSpace M] in
include hfree hπs hfib in
/-- The points of the fibres can be measured by elements of the circle. -/
theorem exists_equivariant_unit : ∃ u : P → Circle, ∀ (c : Circle) p, u (c • p) = c * u p := by
  choose b hb using hπs
  choose u hu using fun p => (hfib (b (π p)) p).1 (hb _)
  refine ⟨u, fun c p => ?_⟩
  have h1 : u (c • p) • b (π p) = (c * u p) • b (π p) := by
    have h2 := hu (c • p)
    rw [← (hfib p (c • p)).2 ⟨c, rfl⟩] at h2
    rw [h2, mul_smul, hu]
  exact (inv_mul_eq_one.1 (hfree ((c * u p)⁻¹ * u (c • p)) (b (π p)) (by
    rw [mul_smul, h1, inv_smul_smul]))).symm

include hfree hrot hπs hfib hπ hπd hθ hvert hinv

/-- **The line bundle of a circle bundle with connection.**  The functions `s` on the circle bundle
with `s (c • p) = c ^ (-r) * s p` are the sections of a Hermitian line bundle with connection, whose
curvature is the multiple `r` of that of the circle bundle. -/
theorem exists_hermitianLineConnection {r : ℕ} (hr : r ≠ 0)
    {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hw : HasCurvatureForm J θ fun p v v' =>
      w (π p) ![mfderiv J I π p v, mfderiv J I π p v'] / r) :
    ∃ (B : Manifold.HermitianLineConnection I M) (e : ∀ p, B.Line (π p)),
      B.HasCurvature w ∧ (∀ p, ‖e p‖ = 1) ∧
      (∀ s : P → ℂ, (ContMDiff J 𝓘(ℝ, ℂ) ∞ s ∧ ∀ (c : Circle) p, s (c • p) * (c : ℂ) ^ r = s p) ↔
        ∃ S : ∀ x, B.Line x, (∀ i, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => inner ℂ (B.frame i x) (S x))
          (B.domain i)) ∧ ∀ p, s p = inner ℂ (e p) (S (π p))) ∧
      ∀ (S : ∀ x, B.Line x) (i : B.Index) (p : P) (v : TangentSpace J p), π p ∈ B.domain i →
        MDifferentiableAt I 𝓘(ℝ, ℂ) (fun x => inner ℂ (B.frame i x) (S x)) (π p) →
        covDeriv J θ r (fun q => inner ℂ (e q) (S (π q))) p v =
          ((id (mfderiv I 𝓘(ℝ, ℂ) (fun x => inner ℂ (B.frame i x) (S x)) (π p)
              (mfderiv J I π p v)) : ℂ) +
            Complex.I * (B.form i (π p) ![mfderiv J I π p v] : ℝ) *
              inner ℂ (B.frame i (π p)) (S (π p))) * inner ℂ (e p) (B.frame i (π p)) := by
  obtain ⟨u, hu⟩ := exists_equivariant_unit hfree hπs hfib
  choose σ hσp hσ hσπ using fun p => Manifold.exists_contMDiffAt_section_of_finiteDimensional hπ
    (hπd p)
  have hdom : ∀ p x, x ∈ interior {x | ContMDiffAt I J ∞ (σ p) x ∧ π (σ p x) = x} →
      ∀ᶠ y in 𝓝 x, ContMDiffAt I J ∞ (σ p) y ∧ π (σ p y) = y := fun p x hx =>
    mem_interior_iff_mem_nhds.1 hx
  have horb : ∀ {x : M} {p q : P}, π p = x → π q = x → ∃ c : Circle, c • p = q := fun hp hq =>
    (hfib _ _).1 (hp.trans hq.symm)
  have hform : ∀ p x, x ∈ interior {x | ContMDiffAt I J ∞ (σ p) x ∧ π (σ p x) = x} →
      ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x
        (Manifold.pullback I J (σ p) ((r : ℝ) • covectorForm θ))) (range I) (extChartAt I x x) :=
    fun p x hx => Manifold.contDiffWithinAt_formInChart_pullback ((hdom p x hx).mono fun _ h => h.1)
      (((isSmoothForm_covectorForm hθ).const_smul r).contDiffWithinAt _)
  have hinner : ∀ p q x, x ∈ interior {x | ContMDiffAt I J ∞ (σ p) x ∧ π (σ p x) = x} →
      x ∈ interior {x | ContMDiffAt I J ∞ (σ q) x ∧ π (σ q x) = x} → _ := fun p q x hp hq =>
    contMDiffAt_inner_pow_circle hfree hrot hvert hinv hu r (hdom p x hp).self_of_nhds.1
      (hdom q x hq).self_of_nhds.1 ((hdom p x hp).mp ((hdom q x hq).mono fun y hy hy' =>
        horb hy'.2 hy.2))
  let B : Manifold.HermitianLineConnection I M :=
    { Line := fun _ => ℂ
      finrank_line := fun _ => Module.finrank_self ℂ
      Index := P
      domain := fun p => interior {x | ContMDiffAt I J ∞ (σ p) x ∧ π (σ p x) = x}
      isOpen_domain := fun _ => isOpen_interior
      exists_mem_domain := fun x => by
        obtain ⟨p, rfl⟩ := hπs x
        exact ⟨p, mem_interior_iff_mem_nhds.2 ((hσ p).and (hσπ p))⟩
      frame := fun p x => (u (σ p x) : ℂ) ^ r
      norm_frame := fun p x _ => by rw [norm_pow, Circle.norm_coe, one_pow]
      contMDiffOn_transition := fun p q x hx => (hinner p q x hx.1 hx.2).1.contMDiffWithinAt
      form := fun p => Manifold.pullback I J (σ p) ((r : ℝ) • covectorForm θ)
      contDiffOn_form := fun p x₀ z hz =>
        (Manifold.contDiffWithinAt_formInChart x₀ hz.1 (hform p _ hz.2)).mono
          (inter_subset_left.trans (extChartAt_target_subset_range x₀))
      mfderiv_transition := fun p q x hx v => ((hinner p q x hx.1 hx.2).2 v).trans <| by
        rw [mul_sub]
        rfl }
  have hπσ : ∀ i p, π p ∈ B.domain i → ContMDiffAt J J ∞ (fun q => σ i (π q)) p := fun i p hp =>
    (hdom i _ hp).self_of_nhds.1.comp p hπ.contMDiffAt
  have hR : ∀ i p, π p ∈ B.domain i → _ := fun i p hp =>
    contMDiffAt_inner_pow_circle (σ := fun q => q) (τ := fun q => σ i (π q)) hfree hrot hvert hinv
      hu r contMDiffAt_id (hπσ i p hp) ((hπ.continuous.continuousAt.eventually (hdom i _ hp)).mono
        fun q hq => horb rfl hq.2)
  refine ⟨B, fun p => (u p : ℂ) ^ r, fun p x hx => ?_, fun p => ?_, fun s => ⟨fun hs => ?_, ?_⟩,
    fun S i p v hp hS => ?_⟩
  · have h1 := Manifold.extDeriv_pullback_apply ((hdom p x hx).mono fun _ h => h.1)
      (((isSmoothForm_covectorForm hθ).const_smul r).differentiableWithinAt (σ p x))
    refine h1.trans ?_
    have h2 : ∀ v : E, (mfderiv J I π (σ p x) (mfderiv I J (σ p) x v) : E) = v := fun v => by
      have h3 := (hπ.mdifferentiableAt (x := σ p x) (by simp)).hasMFDerivAt.comp x
        ((hdom p x hx).self_of_nhds.1.mdifferentiableAt (by simp)).hasMFDerivAt
      have h4 : π ∘ σ p =ᶠ[𝓝 x] id := (hdom p x hx).mono fun _ h => h.2
      exact congrArg (fun T : E →L[ℝ] E => T v)
        (h3.mfderiv.symm.trans (h4.mfderiv_eq.trans mfderiv_id))
    have h3 : ∀ y, y = x → ∀ a b : E, (w y : E [⋀^Fin 2]→L[ℝ] ℝ) ![a, b] = w x ![a, b] := by
      rintro _ rfl a b
      rfl
    ext v
    rw [Manifold.pullback_apply, Manifold.extDeriv_smul]
    refine (congrArg ((r : ℝ) * ·) (extDeriv_covectorForm hθ hw (σ p x)
      fun i => mfderiv I J (σ p) x (v i))).trans ?_
    have h4 := (h3 _ (hdom p x hx).self_of_nhds.2
      (mfderiv J I π (σ p x) (mfderiv I J (σ p) x (v 0)))
      (mfderiv J I π (σ p x) (mfderiv I J (σ p) x (v 1)))).trans
        (congrArg₂ (fun a b : E => w x ![a, b]) (h2 (v 0)) (h2 (v 1)))
    have h5 : (w x ![v 0, v 1] : ℝ) = w x v :=
      congrArg (w x) (funext fun i => by fin_cases i <;> rfl)
    have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr
    refine (congrArg (fun y : ℝ => (r : ℝ) * (-(2 * Real.pi) * (y / r))) (h4.trans h5)).trans ?_
    change (r : ℝ) * (-(2 * Real.pi) * (w x v / r)) = -((2 * Real.pi) * w x v)
    field_simp
  · exact (norm_pow _ _).trans (by rw [Circle.norm_coe, one_pow])
  · obtain ⟨b, hb⟩ := hπs.hasRightInverse
    have h1 : ∀ p q, π p = π q → inner ℂ ((u p : ℂ) ^ r) (s q * (u q : ℂ) ^ r) = s p := by
      intro p q hpq
      obtain ⟨c, rfl⟩ := (hfib p q).1 hpq
      have h2 := inner_pow_circle hu r c p
      rw [RCLike.inner_apply] at h2 ⊢
      rw [mul_assoc, h2, hs.2]
    refine ⟨fun x => s (b x) * (u (b x) : ℂ) ^ r, fun i x hx => ?_,
      fun p => (h1 p _ (hb _).symm).symm⟩
    have h2 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => s (σ i x)) x :=
      hs.1.contMDiffAt.comp x (hdom i x hx).self_of_nhds.1
    exact (h2.congr_of_eventuallyEq ((hdom i x hx).mono fun y hy =>
      h1 _ _ (hy.2.trans (hb y).symm))).contMDiffWithinAt
  · rintro ⟨S, hS, hsS⟩
    refine ⟨fun p => ?_, fun c p => ?_⟩
    · obtain ⟨i, hi⟩ := B.exists_mem_domain (π p)
      have h1 : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun q => inner ℂ (B.frame i (π q)) (S (π q))) p :=
        ((hS i).contMDiffAt ((B.isOpen_domain i).mem_nhds hi)).comp p hπ.contMDiffAt
      refine ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp p
        (h1.prodMk_space (hR i p hi).1)).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      exact (hsS q).trans (inner_eq_mul_circle _ _ _ r)
    · let S' (x : M) : ℂ := S x
      have h1 : ∀ p, s p = inner ℂ ((u p : ℂ) ^ r) (S' (π p)) := hsS
      have h2 : (c : ℂ) ^ r * conj (c : ℂ) ^ r = 1 := by
        rw [← mul_pow, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, one_pow]
      rw [h1, h1, ← (hfib p (c • p)).2 ⟨c, rfl⟩, hu]
      simp only [RCLike.inner_apply, Circle.coe_mul, map_pow, map_mul, mul_pow]
      linear_combination (S' (π p) * conj (u p : ℂ) ^ r) * h2
  · let g (q : P) : ℂ := inner ℂ (B.frame i (π q)) (S (π q))
    let R (q : P) : ℂ := inner ℂ ((u q : ℂ) ^ r) ((u (σ i (π q)) : ℂ) ^ r)
    have h1 : (fun q => inner ℂ ((u q : ℂ) ^ r) (S (π q))) = fun q => g q * R q := funext fun q =>
      inner_eq_mul_circle _ _ _ r
    have hg : HasMFDerivAt J 𝓘(ℝ, ℂ) g p _ :=
      hS.hasMFDerivAt.comp p (hπ.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
    have hRd : HasMFDerivAt J 𝓘(ℝ, ℂ) R p _ :=
      ((hR i p hp).1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := congrArg (fun T : F →L[ℝ] ℂ => T v) (hg.mul hRd).mfderiv
    have h3 := (hR i p hp).2 v
    have h4 : (mfderiv J J (fun q => σ i (π q)) p v : F) =
        mfderiv I J (σ i) (π p) (mfderiv J I π p v) :=
      congrArg (fun T : F →L[ℝ] F => T v) (((hdom i _ hp).self_of_nhds.1.mdifferentiableAt
        (by simp)).hasMFDerivAt.comp p
          (hπ.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt).mfderiv
    have h5 : (mfderiv J J (fun q : P => q) p v : F) = v :=
      congrArg (fun T : F →L[ℝ] F => T v) mfderiv_id
    let a : ℂ := mfderiv I 𝓘(ℝ, ℂ) (fun x => inner ℂ (B.frame i x) (S x)) (π p) (mfderiv J I π p v)
    let T : ℝ := θ (σ i (π p)) (mfderiv I J (σ i) (π p) (mfderiv J I π p v))
    have h6 : (θ (σ i (π p)) (mfderiv J J (fun q => σ i (π q)) p v) : ℝ) = T :=
      congrArg (θ (σ i (π p)) : F →L[ℝ] ℝ) h4
    have h7 : (θ p (mfderiv J J (fun q : P => q) p v) : ℝ) = θ p v :=
      congrArg (θ p : F →L[ℝ] ℝ) h5
    rw [h6, h7] at h3
    have h8 : (id (mfderiv J 𝓘(ℝ, ℂ) (fun q => inner ℂ ((u q : ℂ) ^ r) (S (π q))) p v) : ℂ) =
        g p * (Complex.I * ((r * (T - θ p v) : ℝ) : ℂ) * R p) + R p * a := by
      rw [h1]
      exact h2.trans (congrArg (fun z : ℂ => g p * z + R p * a) h3)
    have h9 : inner ℂ ((u p : ℂ) ^ r) (S (π p)) = g p * R p := congrFun h1 p
    change (id (mfderiv J 𝓘(ℝ, ℂ) (fun q => inner ℂ ((u q : ℂ) ^ r) (S (π q))) p v) : ℂ) +
      (r * θ p v : ℝ) * Complex.I * inner ℂ ((u p : ℂ) ^ r) (S (π p)) =
        (a + Complex.I * ((r * T : ℝ) : ℂ) * g p) * R p
    rw [h8, h9]
    push_cast
    ring

end StatementNotions

end
