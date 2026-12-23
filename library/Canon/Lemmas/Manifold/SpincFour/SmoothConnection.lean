/-
The spin connection as a function of the point: formula in a frame and smoothness.
-/
import Canon.Lemmas.LinearAlgebra.CliffordFrameSum
import Canon.Lemmas.Manifold.LeviCivitaSmooth
import Canon.Lemmas.Manifold.MatrixEntries
import Canon.Lemmas.Manifold.SpincFour.SpinConnection
import Canon.Lemmas.Riemannian.OrthonormalFields

/-!
# The spin connection depends smoothly on the point

Let `e` be an orthonormal frame of fields near `x` and `R a = γ (∇_v (e a)) - v (γ (e a))`.  Then
the spin connection of `A` is `ω⁺ v = ½ (i θ v + trace (γ (e 0)ᴴ R 0)) - ¼ ∑ γ (e a)ᴴ R a` and
`ω⁻ v = (R 0 + γ (e 0) ω⁺ v) γ (e 0)ᴴ`, so it is smooth.

## Main definitions and results

* `Manifold.SpincStructureFour.DeterminantConnection.spinConnection`, with its halves `spinPlus`,
  `spinMinus`: the spin connection
  in each frame at each of its points.
* `isSpinConnectionAt_spin`, `IsSpinConnectionAt.eq_spin`: it is the spin connection.
* `contMDiffAt_spinPlus`, `contMDiffAt_spinMinus`: it is smooth.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold.SpincStructureFour

/-- The model space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- An orthonormal family of four tangent vectors gives unitary matrices. -/
theorem conjTranspose_clifford_mul_of_orthonormal {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    {f : Fin 4 → TangentSpace (𝓡 4) x}
    (hf : ∀ a b, g.inner x (f a) (f b) = if a = b then 1 else 0) (a : Fin 4) :
    (S.clifford i x (f a))ᴴ * S.clifford i x (f a) = 1 := by
  rw [S.conjTranspose_clifford_mul i x hx, hf, if_pos rfl]
  simp

/-- Over an orthonormal family the conjugates of a matrix add up to twice its trace. -/
theorem sum_conjTranspose_clifford_mul_mul {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    {f : Fin 4 → TangentSpace (𝓡 4) x}
    (hf : ∀ a b, g.inner x (f a) (f b) = if a = b then 1 else 0)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a, (S.clifford i x (f a))ᴴ * X * S.clifford i x (f a) = (2 * X.trace) • 1 := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  have h4 : finrank ℝ (TangentSpace (𝓡 4) x) = 4 := finrank_euclideanSpace_fin
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ E4)
  let ox : _root_.Orientation ℝ (TangentSpace (𝓡 4) x) (Fin 4) :=
    _root_.Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin) (o.toFun x)
  let e := ox.finOrthonormalBasis (by norm_num) h4
  have hon : ∀ k l, g.inner x (e k) (e l) = if k = l then 1 else 0 := fun k l =>
    orthonormal_iff_ite.1 e.orthonormal k l
  have hpos : (e.toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      o.toFun x := by
    rw [Basis.orientation_reindex, Orientation.finOrthonormalBasis_orientation]
    exact (_root_.Orientation.reindex ℝ _
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)))).symm_apply_apply (o.toFun x)
  have hP : Matrix.IsCliffordFrameFour fun k => S.clifford i x (e k) := by
    refine ⟨fun k l => ?_, ?_⟩
    · rw [S.conjTranspose_clifford_mul_add hx, hon]
      split_ifs <;> simp [two_smul, one_add_one_eq_two]
    · simpa using S.clifford_orientation i x hx e.toBasis (by simpa using hon) hpos
  have horth : Orthonormal ℝ f := orthonormal_iff_ite.2 hf
  let f' : OrthonormalBasis (Fin 4) ℝ (TangentSpace (𝓡 4) x) :=
    OrthonormalBasis.mk horth
      (le_of_eq (horth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [h4])).symm)
  let B : TangentSpace (𝓡 4) x →ₗ[ℝ] TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.mk₂ ℝ (fun u w => (S.clifford i x u)ᴴ * X * S.clifford i x w)
      (fun u u' w => by simp [Matrix.add_mul])
      (fun c u w => by simp [conjTranspose_smul])
      (fun u w w' => by simp [Matrix.mul_add])
      (fun c u w => by simp)
  rw [← hP.sum_conjTranspose_mul_mul X]
  have h := InnerProductSpace.sum_apply₂_orthonormalBasis_eq B f' e
  simpa [B, f', OrthonormalBasis.coe_mk] using h

/-- The value `γ (∇_v Y) - v (γ Y)` in the frame `i`. -/
def frameRHS (i : S.Index) (Y : Π y : M, TangentSpace (𝓡 4) y) (x : M)
    (v : TangentSpace (𝓡 4) x) : Matrix (Fin 2) (Fin 2) ℂ :=
  S.clifford i x (leviCivita g Y x v) -
    Matrix.of fun a b => (show ℂ from
      mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => S.clifford i y (Y y) a b) x v)

/-- The value `γ (∇_V Y) - V (γ Y)` is smooth for smooth fields. -/
theorem contMDiffAt_frameRHS {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    {Y V : Π y : M, TangentSpace (𝓡 4) y} {O : Set M} (hO : IsOpen O) (hxO : x ∈ O)
    (hY : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 4) M)) O)
    (hV : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)) x)
    (a b : Fin 2) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => S.frameRHS i Y y (V y) a b) x := by
  have hW : IsOpen (S.baseSet i ∩ O) := (S.isOpen_baseSet i).inter hO
  refine (S.contMDiffAt_clifford_apply hx (leviCivita.contMDiffAt_apply hO hxO hY hV) a b).sub
    (contMDiffAt_mfderiv_section hW ⟨hx, hxO⟩ (fun y hy => ?_) hV)
  exact (S.contMDiffAt_clifford_apply hy.1
    (hY.contMDiffAt (hO.mem_nhds hy.2)) a b).contMDiffWithinAt

namespace DeterminantConnection

variable {S} (A : DeterminantConnection S)

/-- The matrices on `S⁺` and on `S⁻` of the spin connection in the frame `i`. -/
def spinConnection (i : S.Index) (x : M) :
    (TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
      (TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :=
  open Classical in
  if hx : x ∈ S.baseSet i then (A.existsUnique_isSpinConnectionAt hx).choose else 0

/-- The matrices of the spin connection on `S⁺` in the frame `i`; zero off the frame. -/
def spinPlus (i : S.Index) (x : M) : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (A.spinConnection i x).1

/-- The matrices of the spin connection on `S⁻` in the frame `i`; zero off the frame. -/
def spinMinus (i : S.Index) (x : M) : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (A.spinConnection i x).2

/-- On the domain of the frame the spin connection is one. -/
theorem isSpinConnectionAt_spinConnection {i : S.Index} {x : M} (hx : x ∈ S.baseSet i) :
    A.IsSpinConnectionAt i x (A.spinConnection i x).1 (A.spinConnection i x).2 := by
  rw [spinConnection, dif_pos hx]
  exact (A.existsUnique_isSpinConnectionAt hx).choose_spec.1

/-- The halves are the spin connection. -/
theorem isSpinConnectionAt_spin {i : S.Index} {x : M} (hx : x ∈ S.baseSet i) :
    A.IsSpinConnectionAt i x (A.spinPlus i x) (A.spinMinus i x) :=
  A.isSpinConnectionAt_spinConnection hx

variable {A}

/-- Every spin connection at a point of a frame is the chosen one. -/
theorem IsSpinConnectionAt.eq_spin {i : S.Index} {x : M}
    {ωp ωm : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (h : A.IsSpinConnectionAt i x ωp ωm) (hx : x ∈ S.baseSet i) :
    ωp = A.spinPlus i x ∧ ωm = A.spinMinus i x :=
  Prod.ext_iff.1 ((A.existsUnique_isSpinConnectionAt hx).unique (y₁ := (ωp, ωm))
    (y₂ := (A.spinPlus i x, A.spinMinus i x)) h (A.isSpinConnectionAt_spin hx))

/-- **The spin connection in an orthonormal frame of fields.** -/
theorem IsSpinConnectionAt.eq_formula {i : S.Index} {x : M}
    {ωp ωm : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (h : A.IsSpinConnectionAt i x ωp ωm) (hx : x ∈ S.baseSet i)
    {e : Fin 4 → Π y : M, TangentSpace (𝓡 4) y}
    (he : ∀ a, ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, e a y⟩ : TangentBundle (𝓡 4) M)) x)
    (hon : ∀ a b, g.inner x (e a x) (e b x) = if a = b then 1 else 0)
    (v : TangentSpace (𝓡 4) x) :
    ωp v = (1 / 2 * (Complex.I * (A.form i x ![v] : ℂ) +
          ((S.clifford i x (e 0 x))ᴴ * S.frameRHS i (e 0) x v).trace) : ℂ) • 1 -
        (1 / 4 : ℂ) • ∑ a, (S.clifford i x (e a x))ᴴ * S.frameRHS i (e a) x v ∧
      ωm v = (S.frameRHS i (e 0) x v + S.clifford i x (e 0 x) * ωp v) *
        (S.clifford i x (e 0 x))ᴴ := by
  have hR : ∀ a, ωm v * S.clifford i x (e a x) - S.clifford i x (e a x) * ωp v =
      S.frameRHS i (e a) x v := fun a => by
    ext r s
    have h2 := h.2 (e a) (he a) v r s
    simp only [frameRHS, Matrix.sub_apply] at h2 ⊢
    rw [← h2]
    exact (add_sub_cancel_left _ _).symm
  have h3 := Matrix.eq_of_sum_conjTranspose_mul_mul
    (P := fun a => S.clifford i x (e a x)) (R := fun a => S.frameRHS i (e a) x v)
    (fun a => S.conjTranspose_clifford_mul_of_orthonormal hx hon a)
    (fun X => S.sum_conjTranspose_clifford_mul_mul hx hon X) hR
  rw [(h.1 v).2.2] at h3
  exact h3

variable (A)

/-- The form of the connection on a smooth field is smooth. -/
theorem contMDiffAt_form_apply {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    {V : Π y : M, TangentSpace (𝓡 4) y}
    (hV : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)) x) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun y => A.form i y ![V y]) x :=
  contMDiffAt_form_section (S.isOpen_baseSet i) hx (A.contDiffOn_form i x) hV

/-- **The spin connection on `S⁺` is smooth.** -/
theorem contMDiffAt_spinPlus {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    {V : Π y : M, TangentSpace (𝓡 4) y}
    (hV : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)) x)
    (a b : Fin 2) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => A.spinPlus i y (V y) a b) x := by
  obtain ⟨O, e, hO, hxO, he, hon⟩ := Riemannian.exists_orthonormal_fields g x
  have hP : ∀ c r s, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => S.clifford i y (e c y) r s) x :=
    fun c => S.contMDiffAt_clifford_apply hx ((he c).contMDiffAt (hO.mem_nhds hxO))
  have hPR : ∀ c r s, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y => ((S.clifford i y (e c y))ᴴ * S.frameRHS i (e c) y (V y)) r s) x := fun c =>
    contMDiffAt_matrix_mul (contMDiffAt_matrix_conjTranspose (hP c))
      (S.contMDiffAt_frameRHS hx hO hxO (he c) hV)
  have hθ : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => (A.form i y ![V y] : ℂ)) x :=
    Complex.ofRealCLM.contMDiff.contMDiffAt.comp x (A.contMDiffAt_form_apply hx hV)
  have hc : ∀ c : ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => c * z := fun c =>
    (contDiff_const.mul contDiff_id).contMDiff
  have key : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y =>
      (1 / 2 : ℂ) * (Complex.I * (A.form i y ![V y] : ℂ) +
          ∑ r, ((S.clifford i y (e 0 y))ᴴ * S.frameRHS i (e 0) y (V y)) r r) *
        (1 : Matrix (Fin 2) (Fin 2) ℂ) a b -
      (1 / 4 : ℂ) * ∑ c, ((S.clifford i y (e c y))ᴴ * S.frameRHS i (e c) y (V y)) a b) x := by
    refine ContMDiffAt.sub ?_ ((hc _).contMDiffAt.comp x (ContMDiffAt.sum fun c _ => hPR c a b))
    refine (contDiff_id.mul contDiff_const).contMDiff.contMDiffAt.comp x
      ((hc _).contMDiffAt.comp x ?_)
    exact ((hc _).contMDiffAt.comp x hθ).add (ContMDiffAt.sum fun r _ => hPR 0 r r)
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [(S.isOpen_baseSet i).mem_nhds hx, hO.mem_nhds hxO] with y hy hyO
  rw [((A.isSpinConnectionAt_spin hy).eq_formula hy
    (fun c => (he c).contMDiffAt (hO.mem_nhds hyO)) (hon y hyO) (V y)).1]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag]

/-- **The spin connection on `S⁻` is smooth.** -/
theorem contMDiffAt_spinMinus {i : S.Index} {x : M} (hx : x ∈ S.baseSet i)
    {V : Π y : M, TangentSpace (𝓡 4) y}
    (hV : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)) x)
    (a b : Fin 2) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => A.spinMinus i y (V y) a b) x := by
  obtain ⟨O, e, hO, hxO, he, hon⟩ := Riemannian.exists_orthonormal_fields g x
  have hP : ∀ r s, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => S.clifford i y (e 0 y) r s) x :=
    S.contMDiffAt_clifford_apply hx ((he 0).contMDiffAt (hO.mem_nhds hxO))
  have hsum : ∀ r s, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y =>
      (S.frameRHS i (e 0) y (V y) + S.clifford i y (e 0 y) * A.spinPlus i y (V y)) r s) x :=
    fun r s => (S.contMDiffAt_frameRHS hx hO hxO (he 0) hV r s).add
      (contMDiffAt_matrix_mul hP (A.contMDiffAt_spinPlus hx hV) r s)
  refine (contMDiffAt_matrix_mul hsum (contMDiffAt_matrix_conjTranspose hP) a
    b).congr_of_eventuallyEq ?_
  filter_upwards [(S.isOpen_baseSet i).mem_nhds hx, hO.mem_nhds hxO] with y hy hyO
  rw [((A.isSpinConnectionAt_spin hy).eq_formula hy
    (fun c => (he c).contMDiffAt (hO.mem_nhds hyO)) (hon y hyO) (V y)).2]

end DeterminantConnection

end Manifold.SpincStructureFour
