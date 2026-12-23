import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Pullback

/-!
# Pullbacks of gauge transformations

Pullbacks of forms compose, commute with gauge transformations and keep flatness.

## Main statements

* `Canon.MatrixOneForm.comap_comap`, `Canon.MatrixOneForm.comap_gaugeTransform`
* `Canon.IsFlatConnection.comap`
-/

noncomputable section

open Set Filter Matrix
open scoped Manifold Topology ContDiff

namespace Canon

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' H'' N' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace N'] [ChartedSpace H'' N']

/-- A form read through a map composed with a change of coordinates. -/
theorem MatrixOneForm.pullback_comp (A : MatrixOneForm I M n) {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : W → M} {φ : V → W} {z : V} (hF : MDifferentiableAt 𝓘(ℝ, W) I F (φ z))
    (hφ : DifferentiableAt ℝ φ z) (v : V) :
    A.pullback (F ∘ φ) z v = A.pullback F (φ z) (fderiv ℝ φ z v) := by
  show A (F (φ z)) _ = A (F (φ z)) _
  rw [mfderiv_comp z hF hφ.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- Pullbacks compose. -/
theorem MatrixOneForm.comap_comap (A : MatrixOneForm I M n) {p : N → M} {q : N' → N}
    (hp : MDifferentiable I' I p) (hq : MDifferentiable I'' I' q) :
    (A.comap I' p).comap I'' q = A.comap I'' (p ∘ q) := by
  funext x
  ext v : 1
  simp only [MatrixOneForm.comap_apply, mfderiv_comp x (hp (q x)) (hq x)]
  rfl

/-- The differential of a matrix-valued function composed with a map. -/
theorem matrixDifferential_comp {g : M → Matrix (Fin n) (Fin n) ℂ} {p : N → M} {x : N}
    (hg : ∀ i j, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ g y i j) (p x))
    (hp : MDifferentiableAt I' I p x) (v : TangentSpace I' x) :
    matrixDifferential I' (fun y ↦ g (p y)) x v =
      matrixDifferential I g (p x) (mfderiv I' I p x v) := by
  ext i j
  exact (congrArg (fun L ↦ L v) (mfderiv_comp x (hg i j) hp) :)

/-- Pullbacks commute with gauge transformations. -/
theorem MatrixOneForm.comap_gaugeTransform (A : MatrixOneForm I M n)
    {g : M → Matrix (Fin n) (Fin n) ℂ} {p : N → M}
    (hg : ∀ i j, MDifferentiable I 𝓘(ℝ, ℂ) fun y ↦ g y i j) (hp : MDifferentiable I' I p) :
    (gaugeTransform g A).comap I' p = gaugeTransform (fun y ↦ g (p y)) (A.comap I' p) := by
  funext x
  ext v : 1
  rw [MatrixOneForm.comap_apply, gaugeTransform_apply, gaugeTransform_apply,
    matrixDifferential_comp (fun i j ↦ hg i j _) (hp x), MatrixOneForm.comap_apply]

variable [IsManifold I ∞ M] [IsManifold I' ∞ N]

/-- A gauge transformation composed with a smooth map is one. -/
theorem IsGaugeTransformation.comp {g : M → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsGaugeTransformation I g) {p : N → M} (hp : ContMDiff I' I ∞ p) :
    IsGaugeTransformation I' fun y ↦ g (p y) :=
  ⟨fun y ↦ hg.mem (p y), fun i j ↦ (hg.smooth i j).comp hp⟩

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [FiniteDimensional ℝ E']
  [BoundarylessManifold I' N] {A : MatrixOneForm I M n}

/-- The pullback of a flat connection along a smooth map is flat. -/
theorem IsFlatConnection.comap (hA : IsFlatConnection A) (hsu : IsSUConnection A) {p : N → M}
    (hp : ContMDiff I' I ∞ p) : IsFlatConnection (A.comap I' p) := by
  refine ⟨(hsu.comap hp).contDiffOn, fun x y hy u v ↦ ?_⟩
  have hn := (isOpen_extChartAt_target_of_boundaryless (I := I') x).mem_nhds hy
  have hs : ∀ z ∈ (extChartAt I' x).target,
      ContMDiffAt 𝓘(ℝ, E') I' ∞ (extChartAt I' x).symm z := fun z hz ↦
    (contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless (I := I') x).mem_nhds hz)
  have he : ∀ᶠ z in 𝓝 y, (A.comap I' p).pullback (extChartAt I' x).symm z =
      A.pullback (p ∘ (extChartAt I' x).symm) z :=
    eventually_of_mem hn fun z hz ↦ funext fun w ↦ MatrixOneForm.pullback_comap
      ((hp _).mdifferentiableAt (by simp)) ((hs z hz).mdifferentiableAt (by simp)) w
  have hd : ∀ u v, directionalDerivative ((A.comap I' p).pullback (extChartAt I' x).symm) y u v =
      directionalDerivative (A.pullback (p ∘ (extChartAt I' x).symm)) y u v := fun u v ↦ by
    ext i j
    simp only [directionalDerivative, Matrix.of_apply]
    rw [Filter.EventuallyEq.fderiv_eq (he.mono fun z hz ↦ by rw [hz])]
  have h := hA.curvature_pullback ((hp _).comp y (hs y hy)) u v
  rw [curvature] at h
  rw [curvature, hd, hd, he.self_of_nhds]
  exact h

end Canon

end
