import Canon.AlgebraicGeometry.Group.Algebraic.LieAlgebra.Commutator
import Canon.Models.DiagonalTorusGL

universe u

noncomputable section

namespace LieAlgebraGL2

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints
open scoped DiagonalTorusGL TensorProduct
open AlgebraicGeometry.AffineGroupScheme.LieBracket

variable (K : Type) [Field K]

/-- The group functor `GL_{K²}`. -/
abbrev GL2 : CommAlgCat.{0} K ⥤ GrpCat.{0} := Module.generalLinearGroupFunctor K (Fin 2 → K)

/-- The identity of an affine group functor is a closed embedding: its comorphism is the
identity. -/
theorem isClosedEmbedding_id (G : CommAlgCat.{0} K ⥤ GrpCat.{0})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (𝟙 G) := by
  have h : comorphism (Functor.whiskerRight (𝟙 G) (forget GrpCat)) = 𝟙 _ :=
    (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm_apply_apply (𝟙 _)
  intro b
  exact ⟨b, by rw [h]; rfl⟩

/-- `GL_{K²}` is linear: its identity representation on `K²` is faithful. -/
theorem isLinear_GL2 : IsLinear (GL2 K) :=
  ⟨Fin 2 → K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    𝟙 _, isClosedEmbedding_id K _⟩

/-- `GL_{K²}` is an object of `LAG_K`. -/
def gl2Obj : LinearAlgebraicGroupCat K := ⟨GL2 K, ⟨inferInstance, isLinear_GL2 K⟩⟩

/-- The built bracket of `GL_{K²}` is the commutator bracket `glBracket` of endomorphisms. -/
theorem bracket_GL2 : bracket (GL2 K) = glBracket :=
  (eq_bracket_of_isCommutatorBracket (GL2 K) isCommutatorBracket_gl).symm

/-- The matrix unit `E₀₁`: `v ↦ (v 1, 0)`. -/
def e01 : Module.End K (Fin 2 → K) := LinearMap.single K (fun _ => K) 0 ∘ₗ LinearMap.proj 1

/-- The matrix unit `E₁₀`: `v ↦ (0, v 0)`. -/
def e10 : Module.End K (Fin 2 → K) := LinearMap.single K (fun _ => K) 1 ∘ₗ LinearMap.proj 0

/-- `[E₀₁, E₁₀] ≠ 0`: its value at `(1, 0)` has first coordinate `1`. -/
theorem lie_e01_e10_ne_zero : ⁅e01 K, e10 K⁆ ≠ 0 := by
  intro h
  have h1 := congrFun (LinearMap.congr_fun h (Pi.single 0 1)) 0
  simp [e01, e10, Ring.lie_def] at h1

/-- The bracket of `GL_{K²}` is not zero: `[1 + εE₀₁, 1 + εE₁₀] ≠ 1` in `Lie(GL_{K²})`. -/
theorem bracket_GL2_ne_one : bracket (GL2 K) (glMk (e01 K)) (glMk (e10 K)) ≠ 1 := by
  intro h
  rw [bracket_GL2] at h
  have h1 := congrArg (Representation.lieAlgebraToEnd (𝟙 (GL2 K))) h
  rw [lieAlgebraToEnd_id_glBracket, lieAlgebraToEnd_one, lieAlgebraToEnd_eq, lieAlgebraToEnd_eq,
    NatTrans.id_app] at h1
  exact lie_e01_e10_ne_zero K (by simpa [tangentEnd_glMk] using h1)

/-- `E₀₁ E₀₁ = 0`. -/
theorem e01_mul_self : e01 K * e01 K = 0 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp [e01]

/-- `(c E₀₁)(c' E₀₁) = 0` for base-changed endomorphisms of `R ⊗ K²`. -/
theorem smul_e01_mul_smul_e01 {R : Type} [CommRing R] [Algebra K R] (c c' : R) :
    (c • (e01 K).baseChange R) * (c' • (e01 K).baseChange R) = 0 := by
  rw [smul_mul_smul_baseChange, e01_mul_self, LinearMap.baseChange_zero, smul_zero]

/-- The unipotent point `g = 1 + E₀₁ = [[1, 1], [0, 1]]` of `GL_{K²}(K)`, with inverse
`1 - E₀₁`. -/
def unipotent : (GL2 K).obj (.of K K) :=
  ⟨1 + (1 : K) • (e01 K).baseChange K, 1 - (1 : K) • (e01 K).baseChange K,
    one_add_mul_one_sub (A := Module.End K (K ⊗[K] (Fin 2 → K))) _
      (smul_e01_mul_smul_e01 K 1 1),
    one_sub_mul_one_add (A := Module.End K (K ⊗[K] (Fin 2 → K))) _
      (smul_e01_mul_smul_e01 K 1 1)⟩

/-- The image of `g = 1 + E₀₁` in `GL_{K²}(K[ε])` is `1 + E₀₁`. -/
theorem unipotent_dualNumber_val :
    Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K)))
      (((GL2 K).map (CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)))).hom (unipotent K)) =
      1 + (1 : DualNumber K) • (e01 K).baseChange (DualNumber K) := by
  change Module.End.baseChangeAlgHom (Algebra.ofId K (DualNumber K))
    (1 + (1 : K) • (e01 K).baseChange K) = _
  rw [baseChangeAlgHom_oneAdd, map_one]

/-- `Ad g` at `g = 1 + E₀₁` moves `1 + εE₁₀`: were it fixed, `1 + E₀₁` would commute with
`1 + εE₁₀` in `GL_{K²}(K[ε])`, so `E₀₁ E₁₀ = E₁₀ E₀₁`, against `[E₀₁, E₁₀] ≠ 0`. -/
theorem adjoint_unipotent_glMk_e10 :
    adjoint (GL2 K) (unipotent K) (glMk (e10 K)) ≠ glMk (e10 K) := by
  intro h
  set u := ((GL2 K).map (CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)))).hom (unipotent K)
  have hc : u * (glMk (e10 K)).1 = (glMk (e10 K)).1 * u := by
    have h1 : u * (glMk (e10 K)).1 * u⁻¹ = (glMk (e10 K)).1 := congrArg Subtype.val h
    exact (inv_mul_cancel_right (u * (glMk (e10 K)).1) u).symm.trans (congrArg (· * u) h1)
  have hu : Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K))) u =
      1 + (1 : DualNumber K) • (e01 K).baseChange (DualNumber K) :=
    unipotent_dualNumber_val K
  have hx : Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K)))
      (glMk (e10 K)).1 =
      1 + (DualNumber.eps : DualNumber K) • (e10 K).baseChange (DualNumber K) := rfl
  have hv : Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K))) u *
      Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K)))
        (glMk (e10 K)).1 =
      Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K)))
        (glMk (e10 K)).1 *
      Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K))) u :=
    congrArg (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K)))) hc
  rw [hu, hx] at hv
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_baseChange] at hv
  have hs : (DualNumber.eps : DualNumber K) • (e01 K * e10 K).baseChange (DualNumber K) =
      (DualNumber.eps : DualNumber K) • (e10 K * e01 K).baseChange (DualNumber K) :=
    sub_eq_zero.mp (Eq.trans (by abel) (sub_eq_zero.mpr hv))
  have ht := congrArg (fun F => tangentEnd (1 + F :
    Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K)))) hs
  simp only [tangentEnd_one_add_smul, DualNumber.snd_eps, one_smul] at ht
  exact lie_e01_e10_ne_zero K (by rw [Ring.lie_def, ht, sub_self])

/-- The differential of the inner automorphism `Int_g` of an affine group functor is `Ad g`:
both are conjugation by the image of `g` in `G(K[ε])`. -/
theorem differential_innerAut {L : Type} [Field L] (G : CommAlgCat.{0} L ⥤ GrpCat.{0})
    (g : G.obj (.of L L)) (x : lieAlgebra G) :
    differential (innerAut G g) x = adjoint G g x :=
  rfl

end LieAlgebraGL2
