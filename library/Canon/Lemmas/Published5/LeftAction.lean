import Canon.Lemmas.Published5.AntiunitaryTransport
import Canon.Lemmas.Published5.Flip
import Canon.Lemmas.Published5.RightAction
import Canon.Lemmas.VonNeumann.AdjunctionExpectation

/-!
# The actions of string algebras on the open strings of a connection
-/

open Filter Topology UniformSpace
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

noncomputable section

namespace Published5.Connection

open PointedGraph PathSystem VonNeumannAlgebra

variable {K L : PointedGraph}

/-- An operator that respects the strings respects the string algebra. -/
theorem comp_eq_comp_of_strings {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {f : K.stringAlgebra.toStarSubalgebra →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {g : K.stringAlgebra.toStarSubalgebra →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} (hf : IsNormalMap fun k => f k)
    (hg : IsNormalMap fun k => g k) {T : H₁ →L[ℂ] H₂}
    (h : ∀ a : K.Strings, T ∘L f ⟨toCLM a, toCLM_mem a⟩ = g ⟨toCLM a, toCLM_mem a⟩ ∘L T)
    (k : K.stringAlgebra.toStarSubalgebra) : T ∘L f k = g k ∘L T := by
  refine IsNormalMap.comp_eq_comp_of_generators (Q := K.stringAlgebra) le_rfl f g hf hg T ?_ k
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨toCLM a, toCLM_mem a⟩, rfl, h a, by rw [star_toCLM, h]⟩

variable (α : Connection K L)

/-- Paths that end with a vertical edge have the same ends as paths in the lower graph. -/
theorem exists_nonempty_path : ∃ n, ∀ w, α.paths.path n w → Nonempty (L.paths.path n w) := by
  obtain ⟨n, hn⟩ := L.eventually_nonempty_path.exists
  exact ⟨n, fun w ⟨v, p, m⟩ => hn w ((α.odd_of_edge m).trans (PointedGraph.odd_eq_bodd p))⟩

theorem flipEquiv_vector (x : L.paths.intertwiners α.paths) :
    flipEquiv α (vector x) = vector (flipMatrix x) :=
  flipCLM_vector x

theorem flipMatrix_leftMul (a : K.Strings) (x : L.paths.intertwiners α.paths) :
    flipMatrix (comp (α.leftMul a) x) = comp (flipMatrix x) (dagger a) :=
  Subtype.ext (funext fun n => funext fun v => flip_mul (a.1 n) (x.1 n) v)

/-- The action of strings on the open strings from the left extends to exactly one normal action of
the string algebra of the upper graph. -/
theorem existsUnique_left_action :
    ∃! f : K.stringAlgebra.toStarSubalgebra →⋆ₐ[ℂ] (α.paths.Space →L[ℂ] α.paths.Space),
      IsNormalMap (fun k => f k) ∧ ∀ a : K.Strings, f ⟨toCLM a, toCLM_mem a⟩ =
      toCLM (α.leftMul a) := by
  obtain ⟨g, hg, h⟩ := exists_right_extension α.contragredient.exists_nonempty_path
  obtain ⟨f, hf, h2⟩ := exists_left_of_right g hg (flipEquiv α)
  refine existsUnique_of_exists_of_unique ⟨f, hf, fun a => ext_vector fun x =>
    (flipEquiv α).injective ((h2 _ _).trans ?_)⟩ fun f f' hf hf' => DFunLike.ext _ _ fun k =>
      comp_eq_comp_of_strings (T := .id ℂ _) hf.1 hf'.1 (fun a => (hf.2 a).trans (hf'.2 a).symm) k
  rw [star_toCLM, flipEquiv_vector, toCLM_vector, flipEquiv_vector, flipMatrix_leftMul,
    ← toCLM_rightMul_vacuum, ← toCLM_vacuum]
  exact DFunLike.congr_fun (h _ _) K.vacuum

variable {α} in
/-- The strings determine a normal right action of the string algebra. -/
theorem right_action_ext
    {f g : L.stringAlgebra.toStarSubalgebra →⋆ₐ[ℂ] (α.paths.Space →L[ℂ] α.paths.Space)ᵐᵒᵖ}
    (hf : IsNormalMap fun y => (f y).unop) (hg : IsNormalMap fun y => (g y).unop)
    (h : ∀ b : L.Strings, f ⟨toCLM b, toCLM_mem b⟩ = g ⟨toCLM b, toCLM_mem b⟩) : f = g := by
  obtain ⟨f', hf', h1⟩ := exists_left_of_right f hf (flipEquiv α).symm
  obtain ⟨g', hg', h2⟩ := exists_left_of_right g hg (flipEquiv α).symm
  have h3 := comp_eq_comp_of_strings (T := .id ℂ _) hf' hg' fun b =>
    ContinuousLinearMap.ext fun v =>
    (flipEquiv α).symm.injective <| (h1 _ v).trans <| Eq.trans (by rw [star_toCLM, h]) (h2 _ v).symm
  refine DFunLike.ext _ _ fun y => MulOpposite.unop_injective <| ContinuousLinearMap.ext fun v => ?_
  have h4 := congrArg (flipEquiv α).symm (DFunLike.congr_fun (h3 (star y)) (flipEquiv α v))
  refine Eq.trans ?_ ((h1 _ _).symm.trans (h4.trans ((h2 _ _).trans ?_))) <;>
    rw [star_star, LinearIsometryEquiv.symm_apply_apply]

/-- The action of strings on the open strings from the right extends to exactly one normal action of
the string algebra of the lower graph. -/
theorem existsUnique_right_action :
    ∃! f : L.stringAlgebra.toStarSubalgebra →⋆ₐ[ℂ] (α.paths.Space →L[ℂ] α.paths.Space)ᵐᵒᵖ,
      IsNormalMap (fun y => (f y).unop) ∧ ∀ (b : L.Strings) (x : L.paths.intertwiners α.paths),
        (f ⟨toCLM b, toCLM_mem b⟩).unop (vector x) = vector (comp x b) := by
  obtain ⟨f, hf, h⟩ := exists_right_extension α.exists_nonempty_path
  exact existsUnique_of_exists_of_unique ⟨f, hf, right_extension_vector h⟩ fun f f' hf hf' =>
    right_action_ext hf.1 hf'.1 fun b => MulOpposite.unop_injective <| ext_vector fun x =>
      (hf.2 b x).trans (hf'.2 b x).symm

end Published5.Connection
