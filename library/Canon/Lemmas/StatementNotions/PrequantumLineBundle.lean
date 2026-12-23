/-
Prequantum line bundles as circle bundles and as vector bundles.
-/
import Canon.Lemmas.Manifold.HermitianLineConnection.OfVectorBundle
import Canon.Lemmas.Manifold.HermitianLineConnection.UnitBundle.Sections
import Canon.Lemmas.Manifold.HermitianLineConnection.VectorBundle
import Canon.Lemmas.StatementNotions.Manifold.CircleBundleConnection
import Canon.StatementNotions.PublishedConnection

/-!
# Prequantum line bundles

A prequantum line bundle is a Hermitian line bundle with a compatible connection of the curvature
`-√-1 ω`, here a `Manifold.PrequantumConnection` in a complex vector bundle.  The circle bundles
`StatementNotions.PrequantumCircleBundle` are those of the unit vectors of these line bundles.

## Main results

* `StatementNotions.PrequantumCircleBundle.IsUnitBundle.existsUnique`: all unit vectors occur, once.
* `StatementNotions.PrequantumCircleBundle.exists_lineBundle`: each comes from a line bundle.
* `StatementNotions.PrequantumCircleBundle.exists_of_lineBundle`: each line bundle gives one.
-/

open Bundle Manifold QuantumRep.SUn Set
open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.PrequantumCircleBundle

variable {E H E' H' M P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]

/-- The form of a prequantum circle bundle is alternating. -/
theorem form_swap [FiniteDimensional ℝ E'] [T2Space P] (L : PrequantumCircleBundle I M I' P) (x : M)
    (u v : TangentSpace I x) : L.form x u v = -L.form x v u := by
  obtain ⟨p, rfl⟩ := L.surjective_proj x
  obtain ⟨u, rfl⟩ := L.surjective_mfderiv_proj p u
  obtain ⟨v, rfl⟩ := L.surjective_mfderiv_proj p v
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_vectorField_eq I' u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_vectorField_eq I' v
  have h1 := L.curvature X Y hX hY p
  have h2 := L.curvature Y X hY hX p
  rw [VectorField.mlieBracket_swap, Pi.neg_apply, map_neg] at h2
  have h3 : -(2 * Real.pi) * (L.form (L.proj p) (mfderiv I' I L.proj p (X p))
      (mfderiv I' I L.proj p (Y p)) / (2 * Real.pi)) = -(-(2 * Real.pi) * (L.form (L.proj p)
        (mfderiv I' I L.proj p (Y p)) (mfderiv I' I L.proj p (X p)) / (2 * Real.pi))) := by
    rw [← h1, ← h2]
    ring
  have := Real.pi_ne_zero
  field_simp at h3
  linarith

/-- The form of a prequantum circle bundle, divided by `2π`, as a differential form. -/
theorem exists_twoForm [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space P]
    (L : PrequantumCircleBundle I M I' P) : ∃ w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ x u v, w x ![u, v] = L.form x u v / (2 * Real.pi) := by
  refine ⟨fun x => (4 * Real.pi)⁻¹ • ChernWeil.alternateForm (E := E) (L.form x).toLinearMap₁₂,
    fun x u v => ?_⟩
  have h1 : ((4 * Real.pi)⁻¹ • ChernWeil.alternateForm (E := E) (L.form x).toLinearMap₁₂) ![u, v] =
      (4 * Real.pi)⁻¹ * (L.form x u v - L.form x v u) := rfl
  refine h1.trans ?_
  rw [L.form_swap x v u]
  have := Real.pi_ne_zero
  field_simp
  ring

variable [IsManifold I ∞ M]

/-- `L` is the bundle of the unit vectors `e p` of the Hermitian line bundle `V` with the connection
`D`: the sections `σ` of `V` are the sections `⟪e, σ⟫` of `L`, with the same covariant
derivatives. -/
structure IsUnitBundle (L : PrequantumCircleBundle I M I' P) {V : M → Type}
    [TopologicalSpace (TotalSpace ℂ V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]
    [ContMDiffVectorBundle ∞ ℂ V I] {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (D : PrequantumConnection I V Ω) (e : Π p, V (L.proj p)) : Prop where
  norm_eq_one : ∀ p, ‖e p‖ = 1
  isSmoothSection_iff : ∀ s : P → ℂ, L.IsSmoothSection 1 s ↔ ∃ σ : Π x, V x,
    (ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x)) ∧
      ∀ p, s p = ⟪e p, σ (L.proj p)⟫_ℂ
  cov_eq : ∀ σ : Π x, V x, (ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x)) →
    ∀ p v, L.cov 1 (fun q => ⟪e q, σ (L.proj q)⟫_ℂ) p v =
      ⟪e p, D.cov σ (L.proj p) (L.dproj p v)⟫_ℂ

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

omit [I.Boundaryless] in
/-- The circle bundle consists of all unit vectors, each counted once. -/
theorem IsUnitBundle.existsUnique {L : PrequantumCircleBundle I M I' P} {V : M → Type}
    [TopologicalSpace (TotalSpace ℂ V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]
    [ContMDiffVectorBundle ∞ ℂ V I] {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {D : PrequantumConnection I V Ω} {e : Π p, V (L.proj p)} (h : L.IsUnitBundle D e) {x : M}
    {u : V x} (hu : ‖u‖ = 1) :
    ∃! p, TotalSpace.mk' ℂ (L.proj p) (e p) = TotalSpace.mk' ℂ x u := by
  let := L.action
  obtain ⟨τ, hτ, h1⟩ := D.exists_section_norm_eq_one x
  have hc (p : P) (c : Circle) :
      ⟪e (c • p), τ (L.proj (c • p))⟫_ℂ * c = ⟪e p, τ (L.proj p)⟫_ℂ := by
    simpa using ((h.isSmoothSection_iff _).2 ⟨τ, hτ, fun _ => rfl⟩).2 c p
  have hn {v : V x} (hv : ‖v‖ = 1) : ‖⟪v, τ x⟫_ℂ‖ = 1 := by
    have h2 := congrArg norm (inner_smul_eq_of_finrank_eq_one (D.finrank_eq_one x)
      h1.self_of_nhds v)
    rwa [norm_smul, h1.self_of_nhds, mul_one, norm_inner_symm, hv] at h2
  have hi (q : P) : TotalSpace.mk' ℂ (L.proj q) (e q) = TotalSpace.mk' ℂ x u ↔
      L.proj q = x ∧ ⟪e q, τ (L.proj q)⟫_ℂ = ⟪u, τ x⟫_ℂ := by
    refine ⟨fun h2 => ⟨congrArg TotalSpace.proj h2,
      congrArg (fun t : TotalSpace ℂ V => ⟪t.2, τ t.1⟫_ℂ) h2⟩, ?_⟩
    rintro ⟨rfl, h2⟩
    rw [← inner_smul_eq_of_finrank_eq_one (D.finrank_eq_one _) h1.self_of_nhds (e q),
      ← inner_smul_eq_of_finrank_eq_one (D.finrank_eq_one _) h1.self_of_nhds u,
      ← inner_conj_symm, h2, inner_conj_symm]
  obtain ⟨p, rfl⟩ := L.surjective_proj x
  have hw0 : ⟪u, τ (L.proj p)⟫_ℂ ≠ 0 := norm_ne_zero_iff.1 (by rw [hn hu]; exact one_ne_zero)
  obtain ⟨c, h2⟩ : ∃ c : Circle, (c : ℂ) = ⟪e p, τ (L.proj p)⟫_ℂ / ⟪u, τ (L.proj p)⟫_ℂ :=
    ⟨⟨_, mem_sphere_zero_iff_norm.2 (by rw [norm_div, hn (h.norm_eq_one p), hn hu, div_one])⟩, rfl⟩
  rw [eq_div_iff hw0] at h2
  refine ⟨c • p, (hi _).2 ⟨((L.proj_eq_iff _ _).2 ⟨c, rfl⟩).symm, mul_right_cancel₀ c.coe_ne_zero
    ((hc p c).trans (h2.symm.trans (mul_comm _ _)))⟩, fun q hq => ?_⟩
  obtain ⟨h3, h4⟩ := (hi q).1 hq
  obtain ⟨d, rfl⟩ := (L.proj_eq_iff _ _).1 h3.symm
  exact congrArg (· • p) (Circle.ext (mul_right_cancel₀ hw0
    (by rw [h2, ← hc p d, h4, mul_comm])))

/-- **Every prequantum circle bundle is that of a prequantum line bundle.** -/
theorem exists_lineBundle [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space P]
    (L : PrequantumCircleBundle I M I' P) :
    ∃ (V : M → Type) (_ : TopologicalSpace (TotalSpace ℂ V)) (_ : ∀ x, NormedAddCommGroup (V x))
      (_ : ∀ x, InnerProductSpace ℂ (V x)) (_ : FiberBundle ℂ V) (_ : VectorBundle ℝ ℂ V)
      (_ : ContMDiffVectorBundle ∞ ℂ V I) (D : PrequantumConnection I V L.form)
      (e : Π p, V (L.proj p)), L.IsUnitBundle D e := by
  let := L.action
  obtain ⟨w, hΩ⟩ := L.exists_twoForm
  have hw : HasCurvatureForm I' L.θ fun p v v' => w (L.proj p)
      ![mfderiv I' I L.proj p v, mfderiv I' I L.proj p v'] / (1 : ℕ) := by
    simpa only [hΩ, Nat.cast_one, div_one] using L.curvature
  obtain ⟨B, e, hB, he, hs, hc⟩ := exists_hermitianLineConnection L.free L.contMDiff_rotation
    L.surjective_proj L.proj_eq_iff L.contMDiff_proj L.surjective_mfderiv_proj L.contMDiff_θ
    L.θ_vertical L.θ_invariant one_ne_zero hw
  let f (x : M) : B.Line x := B.frame (B.core.indexAt x) x
  have hf (x : M) : ‖f x‖ = 1 := B.norm_frame _ x (B.core.mem_baseSet_at x)
  have hfu (x : M) (u : B.Line x) : ⟪f x, u⟫_ℂ • f x = u :=
    inner_smul_eq_of_finrank_eq_one (B.finrank_line x) (hf x) u
  let S (σ : Π x, B.HermitianFiber x) (x : M) : B.Line x := (show ℂ from σ x) • f x
  have hS (σ : Π x, B.HermitianFiber x) (i : B.Index) (x : M) :
      ⟪B.frame i x, S σ x⟫_ℂ = HermitianLineConnection.coordinate (B := B) i σ x :=
    (inner_smul_right _ _ _).trans (mul_comm _ _)
  have hSe (σ : Π x, B.HermitianFiber x) (p : P) :
      ⟪e p, S σ (L.proj p)⟫_ℂ = inner ℂ ⟪f (L.proj p), e p⟫_ℂ (show ℂ from σ (L.proj p)) := by
    rw [RCLike.inner_apply, inner_conj_symm]
    exact inner_smul_right _ _ _
  refine ⟨B.HermitianFiber, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, HermitianLineConnection.prequantumConnection hB hΩ,
    fun p => (⟪f (L.proj p), e p⟫_ℂ : ℂ), fun p => ?_, fun s => (hs s).trans ⟨?_, ?_⟩,
    fun σ hσ p v => ?_⟩
  · have h1 := congrArg norm (hfu (L.proj p) (e p))
    rwa [norm_smul, hf, mul_one, he] at h1
  · rintro ⟨S', hS', hsS⟩
    obtain ⟨σ, rfl⟩ : ∃ σ, S σ = S' := ⟨fun x => ⟪f x, S' x⟫_ℂ, funext fun x => hfu x (S' x)⟩
    exact ⟨σ, HermitianLineConnection.contMDiff_iff_coordinate.2 fun i =>
      (hS' i).congr fun x _ => (hS σ i x).symm, fun p => (hsS p).trans (hSe σ p)⟩
  · rintro ⟨σ, hσ, hsσ⟩
    exact ⟨S σ, fun i => (HermitianLineConnection.contMDiff_iff_coordinate.1 hσ i).congr
      fun x _ => hS σ i x, fun p => (hsσ p).trans (hSe σ p).symm⟩
  · have hi : L.proj p ∈ B.domain (B.core.indexAt (L.proj p)) := B.core.mem_baseSet_at (L.proj p)
    set i := B.core.indexAt (L.proj p)
    have h1 : (fun x => ⟪B.frame i x, S σ x⟫_ℂ) = HermitianLineConnection.coordinate (B := B) i σ :=
      funext fun x => hS σ i x
    have h2 := hc (S σ) i p v hi (by
      rw [h1]
      exact HermitianLineConnection.mdifferentiableAt_coordinate
        ((hσ (L.proj p)).mdifferentiableAt (by simp)) hi)
    have h3 : (fun q => ⟪e q, S σ (L.proj q)⟫_ℂ) =
      fun q => inner ℂ ⟪f (L.proj q), e q⟫_ℂ (show ℂ from σ (L.proj q)) := funext fun q => hSe σ q
    rw [h3, h1] at h2
    refine h2.trans ?_
    change _ = inner ℂ ⟪f (L.proj p), e p⟫_ℂ (HermitianLineConnection.localDeriv (B := B) i σ
      (L.proj p) (mfderiv I' I L.proj p v))
    rw [RCLike.inner_apply, inner_conj_symm, hS]
    have h4 := HermitianLineConnection.localDeriv_apply (B := B) (i := i) (σ := σ)
      (mfderiv I' I L.proj p v)
    rw [HermitianLineConnection.linearForm_apply, mul_comm] at h4
    exact congrArg (fun z => z * ⟪e p, f (L.proj p)⟫_ℂ) h4.symm

variable {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- The circle bundle of a Hermitian line bundle with connection forms. -/
def ofLineConnection {B : HermitianLineConnection I M}
    {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hw : B.HasCurvature w)
    (hΩ : ∀ x u v, w x ![u, v] = Ω x u v / (2 * Real.pi)) :
    PrequantumCircleBundle I M (I.prod (𝓡 1)) B.UnitBundle where
  form := Ω
  free c p h := by
    have h1 := congrArg (HermitianLineConnection.unitCoordinate (B.core.indexAt p.proj)) h
    rwa [HermitianLineConnection.unitCoordinate_smul, mul_eq_right] at h1
  contMDiff_rotation := HermitianLineConnection.contMDiff_rotation
  proj := TotalSpace.proj
  surjective_proj x := ⟨B.ofUnitCoordinate (B.core.indexAt x) (x, 1), rfl⟩
  proj_eq_iff p q := by
    refine ⟨fun h => ?_, by rintro ⟨c, rfl⟩; rfl⟩
    obtain ⟨x, a⟩ := p
    obtain ⟨y, b⟩ := q
    obtain rfl : x = y := h
    let c : Circle := a
    let d : Circle := b
    exact ⟨d * c⁻¹, Bundle.TotalSpace.ext rfl (heq_of_eq (inv_mul_cancel_right d c))⟩
  contMDiff_proj := HermitianLineConnection.contMDiff_proj_unitBundle
  surjective_mfderiv_proj := HermitianLineConnection.surjective_mfderiv_proj_unitBundle
  θ := B.unitCovector
  contMDiff_θ _ := HermitianLineConnection.contMDiff_unitCovector
  θ_vertical p := by
    have h : ∀ q : B.UnitBundle, q = p → ∀ v : E × EuclideanSpace ℝ (Fin 1),
        B.unitForm q ![v] = 1 → B.unitCovector p v = 1 := by
      rintro _ rfl v h
      exact (HermitianLineConnection.unitCovector_apply _ v).trans h
    exact h _ (by rw [Circle.exp_zero, one_smul]) _ (HermitianLineConnection.unitForm_rotation p)
  θ_invariant c p v := by
    rw [HermitianLineConnection.unitCovector_apply, HermitianLineConnection.unitCovector_apply,
      HermitianLineConnection.unitForm_smul]
  curvature := by
    simpa only [hΩ] using HermitianLineConnection.hasCurvatureForm_unitCovector hw

/-- The circle bundle of the unit vectors of a prequantum line bundle. -/
theorem isUnitBundle_ofLineConnection {V : M → Type} [TopologicalSpace (TotalSpace ℂ V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle ℂ V]
    [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I] (D : PrequantumConnection I V Ω)
    {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hw : D.lineConnection.HasCurvature w)
    (hΩ : ∀ x u v, w x ![u, v] = Ω x u v / (2 * Real.pi)) :
    (ofLineConnection hw hΩ).IsUnitBundle D HermitianLineConnection.unitVector := by
  refine ⟨HermitianLineConnection.norm_unitVector, fun s => ⟨fun hs => ?_, ?_⟩, fun σ hσ p v => ?_⟩
  · obtain ⟨σ, hσ⟩ := HermitianLineConnection.exists_inner_unitVector (s := s) fun c p =>
      (congrArg (s (c • p) * ·) (pow_one (c : ℂ)).symm).trans (hs.2 c p)
    obtain rfl := funext hσ
    exact ⟨σ, D.contMDiff_section_iff.2
      (HermitianLineConnection.contMDiff_inner_unitVector.1 hs.1), fun _ => rfl⟩
  · rintro ⟨σ, hσ, hsσ⟩
    obtain rfl := funext hsσ
    exact ⟨HermitianLineConnection.contMDiff_inner_unitVector.2 (D.contMDiff_section_iff.1 hσ),
      fun c p => (congrArg _ (pow_one (c : ℂ))).trans
        (HermitianLineConnection.inner_unitVector_smul (B := D.lineConnection) c p σ)⟩
  · obtain ⟨τ, hτ, h1⟩ := D.exists_section_norm_eq_one p.proj
    have hi : p.proj ∈ D.lineConnection.domain ⟨τ, hτ⟩ := mem_interior_iff_mem_nhds.2 h1
    refine (HermitianLineConnection.covDeriv_inner_unitVector (S := σ) hi
      ((D.contMDiff_inner τ σ hτ hσ _).mdifferentiableAt (by simp)) v).trans ?_
    have h2 := D.inner_cov_eq hσ hτ h1 (mfderiv (I.prod (𝓡 1)) I
      (TotalSpace.proj : D.lineConnection.UnitBundle → M) p v)
    let u : V p.proj := HermitianLineConnection.unitVector p
    have h3 := congrArg (fun z => ⟪u, z⟫_ℂ) (inner_smul_eq_of_finrank_eq_one
      (D.finrank_eq_one p.proj) h1.self_of_nhds (D.cov σ p.proj (mfderiv (I.prod (𝓡 1)) I
        (TotalSpace.proj : D.lineConnection.UnitBundle → M) p v)))
    rw [inner_smul_right, h2] at h3
    exact h3

/-- **Every prequantum line bundle has a prequantum circle bundle.** -/
theorem exists_of_lineBundle {V : M → Type} [TopologicalSpace (TotalSpace ℂ V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle ℂ V]
    [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I] (D : PrequantumConnection I V Ω) :
    ∃ (P : Type) (_ : TopologicalSpace P)
      (_ : ChartedSpace (ModelProd H (EuclideanSpace ℝ (Fin 1))) P)
      (_ : IsManifold (I.prod (𝓡 1)) ∞ P) (L : PrequantumCircleBundle I M (I.prod (𝓡 1)) P)
      (e : Π p, V (L.proj p)), L.form = Ω ∧ L.IsUnitBundle D e := by
  obtain ⟨w, hw, hΩ⟩ := D.exists_hasCurvature_lineConnection
  exact ⟨D.lineConnection.UnitBundle, inferInstance, inferInstance, inferInstance,
    ofLineConnection hw hΩ, HermitianLineConnection.unitVector, rfl,
    isUnitBundle_ofLineConnection D hw hΩ⟩

end StatementNotions.PrequantumCircleBundle
