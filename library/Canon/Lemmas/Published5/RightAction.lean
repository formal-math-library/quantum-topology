import Canon.Lemmas.Published5.Transfer
import Canon.Published5.StringAlgebra.StandardForm

/-!
# The right action of a string algebra on open strings
-/

open Filter Topology UniformSpace
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

noncomputable section

namespace Published5.PathSystem

open PointedGraph VonNeumannAlgebra

variable {L : PointedGraph} {R R' : PathSystem L}

/-- Open strings of one length over which all paths of the system are summed. -/
theorem exists_level_basis {n : ℕ} (h : ∀ w, R.path n w → R'.path n w) :
    ∃ x : ((w : L.Vertex) × R.path n w) → ∀ w, Matrix (R.path n w) (R'.path n w) ℂ,
      ∀ w, ∑ j, x j w * (x j w)ᴴ = 1 := by
  refine ⟨fun j w => Matrix.of fun ρ η => if (⟨w, ρ⟩ : (w : L.Vertex) × R.path n w) = j ∧ h w ρ = η
    then 1 else 0, fun w => ?_⟩
  ext ρ ρ'
  rw [Matrix.sum_apply, Matrix.one_apply, Finset.sum_eq_single ⟨w, ρ⟩]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (h w ρ)]
    · by_cases hρ : ρ = ρ'
      · simp [hρ]
      · have h1 : ¬ (⟨w, ρ'⟩ : (w : L.Vertex) × R.path n w) = ⟨w, ρ⟩ :=
          fun h' => hρ (eq_of_heq (Sigma.mk.inj h').2).symm
        simp only [Matrix.of_apply, Matrix.conjTranspose_apply, h1, false_and, if_false, star_zero,
          mul_zero, hρ]
    · intro η _ hη
      simp [hη.symm]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · intro j _ hj
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun η _ => ?_
    simp [hj.symm]
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- Finitely many open strings over which all longer paths of the system are summed. -/
theorem exists_basis (h : ∃ n, ∀ w, R.path n w → Nonempty (L.paths.path n w)) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → L.paths.intertwiners R),
      ∀ᶠ n in atTop, ∀ w, ∑ j, (x j).1 n w * ((x j).1 n w)ᴴ = 1 := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨x, hx⟩ := exists_level_basis (R' := L.paths) fun w ρ => (hN w ρ).some
  choose T hTN hT using fun j => exists_intertwiner N (x j)
  refine ⟨_, inferInstance, T, eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
  induction n, hn using Nat.le_induction with
  | base => simpa only [hTN] using hx
  | succ n hn ih =>
    intro w
    have h2 : ∀ j, (T j).1 (n + 1) w * ((T j).1 (n + 1) w)ᴴ = R.rewrite n w *
        amplify L.Edge (fun w => (T j).1 n w * ((T j).1 n w)ᴴ) w * (R.rewrite n w)ᴴ :=
      fun j => by
        have h3 : (T j).1 (n + 1) w * ((T j).1 (n + 1) w)ᴴ =
            (T j).1 (n + 1) w * L.paths.rewrite n w *
            ((T j).1 (n + 1) w * L.paths.rewrite n w)ᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (L.paths.rewrite n w),
            L.paths.rewrite_mul_conjTranspose, Matrix.one_mul]
        rw [h3, hT j n hn, Matrix.conjTranspose_mul, amplify_mul, ← amplify_conjTranspose]
        simp only [Matrix.mul_assoc]
    have h4 : (∑ j, fun w => (T j).1 n w * ((T j).1 n w)ᴴ) =
        fun w => (1 : Matrix (R.path n w) (R.path n w) ℂ) :=
      funext fun w => (Finset.sum_apply w _ _).trans (ih w)
    simp only [h2]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← amplify_sum, h4, amplify_one, Matrix.mul_one,
      R.rewrite_mul_conjTranspose]

theorem transfer_toCLM_one {ι : Type} [Fintype ι] {x : ι → R'.intertwiners R}
    (h : ∀ᶠ n in atTop, ∀ w, ∑ j, (x j).1 n w * ((x j).1 n w)ᴴ = 1) :
    transfer (fun j => toCLM (x j)) 1 = 1 := by
  have h2 : transfer (fun j => toCLM (x j)) 1 = toCLM (∑ j, comp (x j) (dagger (x j))) := by
    rw [transfer, map_sum]
    exact Finset.sum_congr rfl fun j _ => (congrArg (toCLM (x j) ∘L ·) (adjoint_toCLM (x j))).trans
      (toCLM_comp _ _).symm
  rw [h2]
  refine toCLM_eq_one (h.mono fun n hn => funext fun w => ?_)
  refine Eq.trans ?_ (hn w)
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
  rfl

/-- Multiplication of strings from the right. -/
def rightMul (y : L.stringAlgebra.toStarSubalgebra) : L.paths.Space →L[ℂ] L.paths.Space :=
  (L.standardForm.right y).unop

theorem rightMul_comp_toCLM (y : L.stringAlgebra.toStarSubalgebra) (a : L.Strings) :
    rightMul y ∘L toCLM a = toCLM a ∘L rightMul y :=
  ((L.standardForm.mem_commutant _).2 ⟨y, rfl⟩ (toCLM a) ⟨⟨toCLM a, toCLM_mem a⟩, rfl⟩).symm

theorem rightMul_comp_adjoint (y : L.stringAlgebra.toStarSubalgebra)
    (S T : L.paths.intertwiners R) :
    rightMul y ∘L ContinuousLinearMap.adjoint (toCLM S) ∘L toCLM T =
      ContinuousLinearMap.adjoint (toCLM S) ∘L toCLM T ∘L rightMul y := by
  rw [adjoint_toCLM_comp_toCLM, rightMul_comp_toCLM, ← adjoint_toCLM_comp_toCLM,
    ContinuousLinearMap.comp_assoc]

theorem rightMul_vector (y : L.stringAlgebra.toStarSubalgebra) (a : L.Strings) :
    rightMul y (vector a) = toCLM a (y.1 L.vacuum) := by
  rw [← toCLM_vacuum, rightMul]
  exact (congrArg (fun f => (f y).unop (toCLM a L.vacuum)) L.rightAction_eq).trans
    (L.isCyclicSeparating.right_apply_of_trace inner_vacuum_apply_comm y (toCLM_mem a))

theorem rightMul_vacuum (y : L.stringAlgebra.toStarSubalgebra) :
    rightMul y L.vacuum = y.1 L.vacuum := by
  refine (rightMul_vector y (PathSystem.id L.paths)).trans ?_
  rw [toCLM_id]
  rfl

theorem toCLM_rightMul_vacuum (x : L.paths.intertwiners R) (b : L.Strings) :
    toCLM x (rightMul ⟨toCLM b, toCLM_mem b⟩ L.vacuum) = vector (comp x b) := by
  rw [rightMul_vacuum, toCLM_vacuum, toCLM_vector]

/-- The right action of the string algebra on its standard form extends to the open strings. -/
theorem exists_right_extension (h : ∃ n, ∀ w, R.path n w → Nonempty (L.paths.path n w)) :
    ∃ f : L.stringAlgebra.toStarSubalgebra →⋆ₐ[ℂ] (R.Space →L[ℂ] R.Space)ᵐᵒᵖ,
      IsNormalMap (fun y => (f y).unop) ∧
        ∀ y (x : L.paths.intertwiners R), (f y).unop ∘L toCLM x = toCLM x ∘L rightMul y := by
  obtain ⟨ι, _, T, hT⟩ := exists_basis h
  replace hT := transfer_toCLM_one hT
  have hstar : ∀ y, star (rightMul (L := L) y) = rightMul (star y) := fun y => by
    rw [rightMul, rightMul, map_star, MulOpposite.unop_star]
    rfl
  have hc : ∀ y, CommutesWith (fun j => toCLM (T j)) (rightMul y) := fun y i j =>
    rightMul_comp_adjoint y (T i) (T j)
  let f : L.stringAlgebra.toStarSubalgebra →⋆ₐ[ℂ] (R.Space →L[ℂ] R.Space)ᵐᵒᵖ :=
    { toFun y := MulOpposite.op (transfer (fun j => toCLM (T j)) (rightMul y))
      map_one' := MulOpposite.unop_injective
        ((congrArg (transfer _ ∘ MulOpposite.unop) (map_one L.standardForm.right)).trans hT)
      map_mul' y z := MulOpposite.unop_injective
        ((congrArg (transfer _ ∘ MulOpposite.unop) (map_mul L.standardForm.right y z)).trans
          (transfer_mul hT (hc z) (rightMul y)))
      map_zero' := MulOpposite.unop_injective
        ((congrArg (transfer _ ∘ MulOpposite.unop) (map_zero L.standardForm.right)).trans
          transfer_zero)
      map_add' y z := MulOpposite.unop_injective
        ((congrArg (transfer _ ∘ MulOpposite.unop) (map_add L.standardForm.right y z)).trans
          (transfer_add (rightMul y) (rightMul z)))
      commutes' r := MulOpposite.unop_injective
        ((congrArg (transfer _ ∘ MulOpposite.unop)
        (AlgHomClass.commutes L.standardForm.right r)).trans
          ((transfer_smul r 1).trans (congrArg (r • ·) hT)))
      map_star' y := MulOpposite.unop_injective
        ((congrArg (transfer _ ∘ MulOpposite.unop) (map_star L.standardForm.right y)).trans
          (transfer_star (rightMul y))) }
  refine ⟨f, ?_, ?_⟩
  · exact isNormalMap_transfer hT L.standardForm.right_normal fun y => by
      rw [hstar]
      exact hc _
  · exact fun y x => transfer_comp hT fun j => rightMul_comp_adjoint y (T j) x

theorem right_extension_vector
    {f : L.stringAlgebra.toStarSubalgebra →⋆ₐ[ℂ] (R.Space →L[ℂ] R.Space)ᵐᵒᵖ}
    (h : ∀ y (x : L.paths.intertwiners R), (f y).unop ∘L toCLM x = toCLM x ∘L rightMul y)
    (b : L.Strings) (x : L.paths.intertwiners R) :
    (f ⟨toCLM b, toCLM_mem b⟩).unop (vector x) = vector (comp x b) := by
  rw [← toCLM_rightMul_vacuum, ← toCLM_vacuum]
  exact DFunLike.congr_fun (h _ _) L.vacuum

end Published5.PathSystem
