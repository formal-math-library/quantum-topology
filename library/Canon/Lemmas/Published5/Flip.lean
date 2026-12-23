import Canon.Lemmas.Published5.ConnectionStrings

/-!
# The open strings of the contragredient connection are the conjugate ones
-/

open Filter Topology UniformSpace
open scoped ComplexConjugate InnerProductSpace Matrix

noncomputable section

namespace Published5.Connection

open PointedGraph PathSystem

variable {K L : PointedGraph} {α : Connection K L}

theorem eventually_embed (x : L.paths.intertwiners α.paths) :
    ∀ᶠ n in atTop, x.1 (n + 1) = embed n (x.1 n) :=
  x.2.mono fun _ h => funext fun w => (Matrix.mul_one _).symm.trans (h w)

/-- The flip of a combination of open strings. -/
def flipMatrix (x : L.paths.intertwiners α.paths) : K.paths.intertwiners α.contragredient.paths :=
  ⟨fun n => flip (x.1 n), (eventually_embed x).mono fun n h v => (Matrix.mul_one _).trans
    (congrFun ((congrArg flip h).trans (flip_embed (x.1 n))) v)⟩

theorem flipMatrix_surjective : Function.Surjective (flipMatrix (α := α)) := fun y =>
  ⟨⟨fun n => unflip (y.1 n), (eventually_embed y).mono fun n h w => (Matrix.mul_one _).trans
    (congrFun ((congrArg unflip h).trans (unflip_embed (y.1 n))) w)⟩,
    Subtype.ext (funext fun n => flip_unflip (y.1 n))⟩

theorem norm_flipMatrix (x : L.paths.intertwiners α.paths) :
    ‖vector (flipMatrix x)‖ = ‖vector x‖ := by
  obtain ⟨n, h1, h2⟩ := ((norm_vector_sq x).and (norm_vector_sq (flipMatrix x))).exists
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h2.trans (Eq.trans ?_ h1.symm))
  exact congrArg Complex.re (stringTrace_flip (x.1 n) (x.1 n))

/-- Flipping as a semilinear map. -/
def flipUnion : α.paths.OpenStrings →ₛₗ[starRingEnd ℂ] α.contragredient.paths.OpenStrings where
  toFun := flipMatrix
  map_add' x y := Subtype.ext <| funext fun n => funext fun v => by
    ext p ξ
    show (√(L.weight p.1 / K.weight v) : ℂ) * conj (x.1 n p.1 ⟨v, ξ, p.2.2⟩ p.2.1 +
      y.1 n p.1 ⟨v, ξ, p.2.2⟩ p.2.1) = _
    rw [map_add, mul_add]
    rfl
  map_smul' c x := Subtype.ext <| funext fun n => funext fun v => by
    ext p ξ
    show (√(L.weight p.1 / K.weight v) : ℂ) * conj (c * x.1 n p.1 ⟨v, ξ, p.2.2⟩ p.2.1) = _
    rw [map_mul, mul_left_comm]
    rfl

variable (α) in
/-- The completed flip as a bounded map. -/
def flipCLM : α.paths.Space →SL[starRingEnd ℂ] α.contragredient.paths.Space :=
  ((flipUnion (α := α)).mkContinuous 1 fun x => by
    rw [one_mul, ← Completion.norm_coe, ← Completion.norm_coe x]
    exact (norm_flipMatrix x).le).completion

theorem flipCLM_vector (x : L.paths.intertwiners α.paths) :
    flipCLM α (vector x) = vector (flipMatrix x) :=
  ContinuousLinearMap.completion_apply_coe _ _

theorem norm_flipCLM (v : α.paths.Space) : ‖flipCLM α v‖ = ‖v‖ :=
  Completion.induction_on v (isClosed_eq (flipCLM α).continuous.norm continuous_norm) fun x =>
    (congrArg (‖·‖) (flipCLM_vector x)).trans (norm_flipMatrix x)

theorem flipCLM_surjective : Function.Surjective (flipCLM α) := by
  have h1 : IsClosed (Set.range (flipCLM α)) :=
    (AddMonoidHomClass.isometry_of_norm (flipCLM α) norm_flipCLM).isClosedEmbedding.isClosed_range
  have h2 : Dense (Set.range (flipCLM α)) := by
    refine (dense_range_vector α.contragredient.paths).mono ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := flipMatrix_surjective y
    exact ⟨vector x, flipCLM_vector x⟩
  exact Set.range_eq_univ.1 (h1.closure_eq.symm.trans h2.closure_eq)

variable (α) in
/-- The completed flip, an antiunitary map. -/
def flipEquiv : α.paths.Space ≃ₗᵢ⋆[ℂ] α.contragredient.paths.Space :=
  .ofSurjective ⟨(flipCLM α).toLinearMap, norm_flipCLM⟩ flipCLM_surjective

end Published5.Connection
