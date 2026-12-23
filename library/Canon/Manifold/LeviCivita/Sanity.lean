/-
Tests for the Levi-Civita covariant derivative.
-/
import Canon.Lemmas.Checks.SeibergWitten.LeviCivita
import Canon.Lemmas.Manifold.LeviCivita
import Canon.Lemmas.Manifold.LeviCivitaChart
import Canon.Lemmas.Manifold.LeviCivita.ModelSpace
import Canon.Lemmas.Manifold.CoordinateMetric
import Canon.Lemmas.Riemannian.Warped
import Canon.Manifold.FrameCalculus
import Canon.Manifold.LeviCivita
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Tests for the Levi-Civita connection

* it is metric, has no torsion, is linear in the direction and obeys the Leibniz rule in the
  field;
* so it is a covariant derivative in Mathlib's sense, and the only one that is metric and has no
  torsion;
* it does not depend on the chart: in any chart around the point it reads `D_v Y + Γ(v, Y)`;
* on Euclidean space it is the directional derivative of the components;
* for `exp (2 t) dt²` on the line `∇_{∂t} ∂t = ∂t`, so it is not the directional derivative;
* in an orthonormal frame it has the coefficients of the Koszul formula.
-/

namespace Manifold.LeviCivitaTests

open Bundle Module Set Filter
open scoped Manifold ContDiff Topology

section Symbols

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Christoffel symbols are additive in the first vector. -/
theorem christoffel_add_left (G : E → E →L[ℝ] E →L[ℝ] ℝ) (y a b w : E) :
    Riemannian.christoffel G y (a + b) w =
      Riemannian.christoffel G y a w + Riemannian.christoffel G y b w := by
  have h : Riemannian.christoffelLower G y (a + b) w =
      Riemannian.christoffelLower G y a w + Riemannian.christoffelLower G y b w := by
    ext c
    simp only [Riemannian.christoffelLower_eq, map_add, add_apply]
    ring
  simp only [Riemannian.christoffel, h, map_add]

/-- Christoffel symbols are additive in the second vector. -/
theorem christoffel_add_right (G : E → E →L[ℝ] E →L[ℝ] ℝ) (y a b w : E) :
    Riemannian.christoffel G y w (a + b) =
      Riemannian.christoffel G y w a + Riemannian.christoffel G y w b := by
  have h : Riemannian.christoffelLower G y w (a + b) =
      Riemannian.christoffelLower G y w a + Riemannian.christoffelLower G y w b := by
    ext c
    simp only [Riemannian.christoffelLower_eq, map_add, add_apply]
    ring
  simp only [Riemannian.christoffel, h, map_add]

/-- Christoffel symbols are homogeneous in the first vector. -/
theorem christoffel_smul_left (G : E → E →L[ℝ] E →L[ℝ] ℝ) (y a w : E) (c : ℝ) :
    Riemannian.christoffel G y (c • a) w = c • Riemannian.christoffel G y a w := by
  have h : Riemannian.christoffelLower G y (c • a) w =
      c • Riemannian.christoffelLower G y a w := by
    ext d
    simp only [Riemannian.christoffelLower_eq, map_smul, smul_apply, smul_eq_mul]
    ring
  simp only [Riemannian.christoffel, h, map_smul]

/-- Christoffel symbols are homogeneous in the second vector. -/
theorem christoffel_smul_right (G : E → E →L[ℝ] E →L[ℝ] ℝ) (y a w : E) (c : ℝ) :
    Riemannian.christoffel G y a (c • w) = c • Riemannian.christoffel G y a w := by
  have h : Riemannian.christoffelLower G y a (c • w) =
      c • Riemannian.christoffelLower G y a w := by
    ext d
    simp only [Riemannian.christoffelLower_eq, map_smul, smul_apply, smul_eq_mul]
    ring
  simp only [Riemannian.christoffel, h, map_smul]

end Symbols

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- Compatibility with the metric: `d g(Y, Z) v = g(∇_v Y, Z) + g(Y, ∇_v Z)`. -/
theorem leviCivita_metric {Y Z : (x : M) → TangentSpace (𝓡 n) x} {x : M}
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x)
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) x)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => g.inner y (Y y) (Z y)) x)
    (v : TangentSpace (𝓡 n) x) :
    (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => g.inner y (Y y) (Z y)) x v) =
      g.inner x (leviCivita g Y x v) (Z x) + g.inner x (Y x) (leviCivita g Z x v) :=
  mfderiv_inner_eq_leviCivita g hY hZ hf v

/-- No torsion: `∇_Y Z - ∇_Z Y = [Y, Z]`. -/
theorem leviCivita_torsion_free (Y Z : (x : M) → TangentSpace (𝓡 n) x) (x : M) :
    leviCivita g Z x (Y x) - leviCivita g Y x (Z x) = VectorField.mlieBracket (𝓡 n) Y Z x :=
  leviCivita_sub_leviCivita g Y Z x

/-- The derivative is additive in the direction. -/
theorem leviCivita_add_direction (Y : (x : M) → TangentSpace (𝓡 n) x) (x : M)
    (v w : TangentSpace (𝓡 n) x) :
    leviCivita g Y x (v + w) = leviCivita g Y x v + leviCivita g Y x w := by
  have key : ∀ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) G
      (y a b c : EuclideanSpace ℝ (Fin n)), L (a + b) + Riemannian.christoffel G y (a + b) c =
        (L a + Riemannian.christoffel G y a c) + (L b + Riemannian.christoffel G y b c) :=
    fun L G y a b c => by rw [christoffel_add_left, map_add, add_add_add_comm]
  exact key _ _ _ v w (Y x)

/-- The derivative is homogeneous in the direction. -/
theorem leviCivita_smul_direction (Y : (x : M) → TangentSpace (𝓡 n) x) (x : M) (c : ℝ)
    (v : TangentSpace (𝓡 n) x) :
    leviCivita g Y x (c • v) = c • leviCivita g Y x v := by
  have key : ∀ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) G
      (y a b : EuclideanSpace ℝ (Fin n)), L (c • a) + Riemannian.christoffel G y (c • a) b =
        c • (L a + Riemannian.christoffel G y a b) :=
    fun L G y a b => by rw [christoffel_smul_left, map_smul, smul_add]
  exact key _ _ _ v (Y x)

/-- The Leibniz rule `∇_v (f Y) = df(v) Y + f ∇_v Y`. -/
theorem leviCivita_smul_field {f : M → ℝ} {Y : (x : M) → TangentSpace (𝓡 n) x} {x : M}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x)
    (v : TangentSpace (𝓡 n) x) :
    leviCivita g (fun y => f y • Y y) x v =
      (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v) • Y x + f x • leviCivita g Y x v := by
  have h1 : leviCivita.chartField (fun y => f y • Y y) x =
      fun z => f ((extChartAt (𝓡 n) x).symm z) • leviCivita.chartField Y x z :=
    funext fun z => map_smul _ _ _
  have hfd : DifferentiableAt ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z))
      (extChartAt (𝓡 n) x x) := by
    have h := hf
    rw [mdifferentiableAt_iff] at h
    simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq,
      differentiableWithinAt_univ] using h.2
  have hm : (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v) =
      fderiv ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z)) (extChartAt (𝓡 n) x x) v := by
    rw [hf.mfderiv]
    simp [writtenInExtChartAt, Function.comp_def]
    rfl
  set z₀ := extChartAt (𝓡 n) x x
  set u : EuclideanSpace ℝ (Fin n) := v
  set a : EuclideanSpace ℝ (Fin n) := Y x
  have h2 : fderiv ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z) • leviCivita.chartField Y x z) z₀ u =
      f x • fderiv ℝ (leviCivita.chartField Y x) z₀ u +
        fderiv ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z)) z₀ u • a := by
    rw [fderiv_fun_smul hfd (leviCivita.differentiableAt_chartField hY)]
    simp only [z₀, a, leviCivita.chartField_self, extChartAt_to_inv, add_apply,
      smul_apply]
    rfl
  rw [hm]
  show fderiv ℝ (leviCivita.chartField (fun y => f y • Y y) x) z₀ u +
      Riemannian.christoffel (leviCivita.chartMetric g x) z₀ u (f x • a) =
    fderiv ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z)) z₀ u • a + f x •
      (fderiv ℝ (leviCivita.chartField Y x) z₀ u +
        Riemannian.christoffel (leviCivita.chartMetric g x) z₀ u a)
  rw [h1, h2, christoffel_smul_right]
  module

/-- The derivative is additive in the field. -/
theorem leviCivita_add_field {Y Z : (x : M) → TangentSpace (𝓡 n) x} {x : M}
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x)
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) x)
    (v : TangentSpace (𝓡 n) x) :
    leviCivita g (Y + Z) x v = leviCivita g Y x v + leviCivita g Z x v := by
  have h1 : leviCivita.chartField (Y + Z) x =
      leviCivita.chartField Y x + leviCivita.chartField Z x :=
    funext fun z => map_add _ _ _
  set u : EuclideanSpace ℝ (Fin n) := v
  set a : EuclideanSpace ℝ (Fin n) := Y x
  set b : EuclideanSpace ℝ (Fin n) := Z x
  show fderiv ℝ (leviCivita.chartField (Y + Z) x) (extChartAt (𝓡 n) x x) u +
      Riemannian.christoffel (leviCivita.chartMetric g x) (extChartAt (𝓡 n) x x) u (a + b) =
    (fderiv ℝ (leviCivita.chartField Y x) (extChartAt (𝓡 n) x x) u +
        Riemannian.christoffel (leviCivita.chartMetric g x) (extChartAt (𝓡 n) x x) u a) +
      (fderiv ℝ (leviCivita.chartField Z x) (extChartAt (𝓡 n) x x) u +
        Riemannian.christoffel (leviCivita.chartMetric g x) (extChartAt (𝓡 n) x x) u b)
  rw [h1, fderiv_add (leviCivita.differentiableAt_chartField hY)
    (leviCivita.differentiableAt_chartField hZ), christoffel_add_right, add_apply,
    add_add_add_comm]

/-- The derivative is a covariant derivative in Mathlib's sense, without torsion. -/
theorem exists_covariantDerivative :
    ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _),
      cov.torsion = 0 ∧ ∀ Y x v, cov Y x v = leviCivita g Y x v := by
  let l (Y : (x : M) → TangentSpace (𝓡 n) x) (x : M) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := leviCivita g Y x
      map_add' := leviCivita_add_direction g Y x
      map_smul' := leviCivita_smul_direction g Y x }
  let L (Y : (x : M) → TangentSpace (𝓡 n) x) (x : M) :
      TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x :=
    (l Y x).toContinuousLinearMap
  have hL : ∀ Y x v, L Y x v = leviCivita g Y x v := fun Y x v => rfl
  refine ⟨⟨L, ⟨fun hY hZ _ => ?_, fun hY hf _ => ?_⟩⟩, ?_, hL⟩
  · ext1 v
    exact leviCivita_add_field g hY hZ v
  · ext1 v
    rw [hL]
    exact (leviCivita_smul_field g hf hY v).trans (add_comm _ _)
  · rw [CovariantDerivative.torsion_eq_zero_iff]
    intro X Y x _ _
    exact leviCivita_torsion_free g X Y x

/-- The derivative is the only covariant derivative without torsion that is compatible with the
metric. -/
theorem eq_leviCivita
    {cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _)}
    (ht : cov.torsion = 0)
    (hg : ∀ (Y Z : (x : M) → TangentSpace (𝓡 n) x) (x : M) (v : TangentSpace (𝓡 n) x),
      MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x →
      MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) x →
      (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => g.inner y (Y y) (Z y)) x v) =
        g.inner x (cov Y x v) (Z x) + g.inner x (Y x) (cov Z x v))
    {Y : (x : M) → TangentSpace (𝓡 n) x} {x : M}
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x)
    (v : TangentSpace (𝓡 n) x) :
    cov Y x v = leviCivita g Y x v := by
  obtain ⟨lc, -, hlc⟩ := exists_covariantDerivative g
  set D := IsCovariantDerivativeOn.difference cov.isCovariantDerivativeOnUniv
    lc.isCovariantDerivativeOnUniv x
  have hD : ∀ {Y : (x : M) → TangentSpace (𝓡 n) x},
      MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x →
      ∀ v, D (Y x) v = cov Y x v - leviCivita g Y x v := fun {Y} hY v => by
    rw [← hlc]
    exact congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x => L v)
      (IsCovariantDerivativeOn.difference_apply _ _ (mem_univ x) hY)
  have hext : ∀ a : TangentSpace (𝓡 n) x, ∃ A : (x : M) → TangentSpace (𝓡 n) x, A x = a ∧
      MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, A y⟩ : TangentBundle (𝓡 n) M)) x :=
    fun a => ⟨FiberBundle.extend (EuclideanSpace ℝ (Fin n)) a, FiberBundle.extend_apply_self _ a,
      FiberBundle.mdifferentiableAt_extend _ _ a⟩
  have hsymm : ∀ a b, D a b = D b a := by
    intro a b
    obtain ⟨A, rfl, hA⟩ := hext a
    obtain ⟨B, rfl, hB⟩ := hext b
    have h1 := cov.torsion_eq_zero_iff.1 ht hA hB
    rw [← leviCivita_torsion_free g A B x] at h1
    rw [hD hA, hD hB, sub_eq_sub_iff_sub_eq_sub, ← neg_sub, h1, neg_sub]
  have hskew : ∀ a b c, g.inner x (D a b) c = - g.inner x (D c b) a := by
    intro a b c
    obtain ⟨A, rfl, hA⟩ := hext a
    obtain ⟨C, rfl, hC⟩ := hext c
    let : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    have h1 := (hg A C x b hA hC).symm.trans (leviCivita_metric g hA hC (hA.inner_bundle hC) b)
    rw [hD hA, hD hC, map_sub, map_sub, sub_apply, sub_apply, g.symm x (cov C x b),
      g.symm x (leviCivita g C x b)]
    linarith
  have hzero : ∀ a b c, g.inner x (D a b) c = 0 := fun a b c => by
    have e1 := hskew a b c
    have e2 := hskew b c a
    have e3 := hskew c a b
    rw [hsymm c b] at e1
    rw [hsymm a c] at e2
    rw [hsymm b a] at e3
    linarith
  refine sub_eq_zero.1 ((hD hY v).symm.trans ?_)
  by_contra h
  exact (g.pos x _ h).ne' (hzero _ _ _)

/-- The derivative does not depend on the chart: carried to the chart at `p` it is `D_v Y + Γ(v, Y)`
of that chart, for every `p` whose chart contains the point. -/
theorem leviCivita_chart_independent {Y : (x : M) → TangentSpace (𝓡 n) x} {p x : M}
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source)
    (hY : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x)
    (v : EuclideanSpace ℝ (Fin n)) :
    tangentCoordChange (𝓡 n) x p x (leviCivita g Y x v) =
      fderiv ℝ (leviCivita.chartField Y p) (chartAt (EuclideanSpace ℝ (Fin n)) p x)
          (tangentCoordChange (𝓡 n) x p x v) +
        Riemannian.christoffel (leviCivita.chartMetric g p)
          (chartAt (EuclideanSpace ℝ (Fin n)) p x)
          (tangentCoordChange (𝓡 n) x p x v) (tangentCoordChange (𝓡 n) x p x (Y x)) :=
  leviCivita.chartField_apply_leviCivita hx hY v

/-- For the Euclidean metric the derivative is the directional derivative of the components. -/
theorem leviCivita_euclidean (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) :
    leviCivita (Riemannian.flatMetric (EuclideanSpace ℝ (Fin n))) f x v = fderiv ℝ f x v := by
  have hx : extChartAt (𝓡 n) x x = x := by simp [chartAt_self_eq]
  show fderiv ℝ (leviCivita.chartField f x) (extChartAt (𝓡 n) x x) v +
    Riemannian.christoffel (leviCivita.chartMetric _ x) (extChartAt (𝓡 n) x x) v (f x) = _
  rw [leviCivita.chartField_modelSpace, leviCivita.chartMetric_modelSpace, hx]
  exact (congrArg (fderiv ℝ f x v + ·) (christoffel_constForm _ x v (f x))).trans
    (add_zero _)

/-- For `exp (2 t) dt²` on the line the unit field has derivative the unit vector along itself. -/
theorem leviCivita_expLine (x : EuclideanSpace ℝ (Fin 1)) :
    leviCivita expLineMetric (fun _ => EuclideanSpace.single 0 1) x (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1 := by
  refine (leviCivita_coordinateMetric _ _ _ _ x _).trans ?_
  rw [christoffel_expLineForm]
  simp
  rfl

/-- For `exp (2 t) dt²` on the line the derivative is not the directional derivative. -/
theorem leviCivita_expLine_ne :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (x v : EuclideanSpace ℝ (Fin 1)),
      leviCivita expLineMetric f x v ≠ fderiv ℝ f x v := by
  refine ⟨fun _ => EuclideanSpace.single 0 1, 0, EuclideanSpace.single 0 1, fun h => ?_⟩
  have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0)
    ((leviCivita_expLine 0).symm.trans h)
  simp at h2

/-- In a frame that is orthonormal for the metric, `∇_{e i} e j = ∑ k, Γ i j k • e k` with the
coefficients `Manifold.frameLeviCivitaCoeff`, which only see the brackets of the frame. -/
theorem leviCivita_orthonormalFrame {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → (x : M) → TangentSpace (𝓡 n) x}
    (he : IsLocalFrameOn (𝓡 n) (EuclideanSpace ℝ (Fin n)) ∞ e univ)
    (ho : ∀ i j x, g.inner x (e i x) (e j x) = if i = j then 1 else 0) (i j : ι) (x : M) :
    leviCivita g (e j) x (e i x) = ∑ k, frameLeviCivitaCoeff he i j k x • e k x := by
  -- the coefficient of a vector at `e k` is its product with `e k`
  have hc : ∀ (Y : (y : M) → TangentSpace (𝓡 n) y) k,
      he.coeff k x (Y x) = g.inner x (Y x) (e k x) := fun Y k => by
    conv_rhs => rw [he.coeff_sum_eq Y (mem_univ x)]
    simp [ho]
  let q (a b c : ι) : ℝ := g.inner x (leviCivita g (e b) x (e a x)) (e c x)
  have hbracket : ∀ a b c, structureFunction he a b c x = q a b c - q b a c := fun a b c => by
    rw [structureFunction, hc (VectorField.mlieBracket (𝓡 n) (e a) (e b)),
      ← leviCivita_torsion_free g (e a) (e b) x, map_sub, sub_apply]
  have hskew : ∀ a b c, q a c b = -q a b c := fun a b c => by
    have hs : ∀ k, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
        (fun y => (⟨y, e k y⟩ : TangentBundle (𝓡 n) M)) x := fun k =>
      (he.contMDiffAt isOpen_univ (mem_univ x) k).mdifferentiableAt (by simp)
    have hconst : (fun y => g.inner y (e b y) (e c y)) = fun _ => if b = c then 1 else 0 :=
      funext fun y => ho b c y
    have h := leviCivita_metric g (hs b) (hs c) (hconst ▸ mdifferentiableAt_const) (e a x)
    rw [hconst, mfderiv_const] at h
    exact (g.symm x _ _).trans (neg_eq_of_add_eq_zero_right h.symm).symm
  refine (he.coeff_sum_eq (fun y => leviCivita g (e j) y (e i y)) (mem_univ x)).trans
    (Finset.sum_congr rfl fun k _ => congrArg (· • e k x) ?_)
  rw [hc fun y => leviCivita g (e j) y (e i y)]
  change q i j k = _
  rw [frameLeviCivitaCoeff, hbracket, hbracket, hbracket]
  linarith [hskew i j k, hskew j i k, hskew k i j]

end Manifold.LeviCivitaTests
