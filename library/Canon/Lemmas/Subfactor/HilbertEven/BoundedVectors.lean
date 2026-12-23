import Canon.Lemmas.Subfactor.HilbertGraph.Model

/-!
# The algebraic bimodule of bounded vectors

Let `S` be a standard form of the von Neumann algebra `N` and `Y` an `M`-`N` bimodule of Hilbert
spaces. The bounded vectors of `Y` are the bounded operators `L²(N) ⟶ Y` that commute with the right
actions of `N`. They form an algebraic bimodule over `M` and `N`.

## Main definitions

* `VonNeumannAlgebra.Bimodule.vecBimod f g S Y`: this algebraic bimodule, over algebras that act
  through `f` and `g`.
* `VonNeumannAlgebra.Bimodule.HasFrame S Y`: the identity of `Y` is a finite sum `∑ ξ ∘ η⋆`.
-/

universe u

open CategoryTheory TensorProduct MulOpposite

noncomputable section

namespace VonNeumannAlgebra.Bimodule

open StandardForm Subfactor

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

variable {A B : Type u} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
  (f : A →ₐ[ℂ] M.toStarSubalgebra) (g : B →ₐ[ℂ] N.toStarSubalgebra) (S : StandardForm N)
  (Y : Bimodule M N)

/-- The left action on bounded vectors. -/
def leftVec : A →ₐ[ℂ] Module.End ℂ (S.boundedVectors Y) :=
  AlgHom.ofLinearMap
    { toFun := fun a => S.boundedVectorsComp (Y.left (f a)) fun y => Y.left_right_comm (f a) y
      map_add' := fun a b => LinearMap.ext fun ξ => Subtype.ext <| by
        simp only [map_add, coe_boundedVectorsComp, ContinuousLinearMap.add_comp]
        rfl
      map_smul' := fun c a => LinearMap.ext fun ξ => Subtype.ext <| by
        simp only [map_smul, coe_boundedVectorsComp, ContinuousLinearMap.smul_comp]
        rfl }
    (LinearMap.ext fun ξ => Subtype.ext <| by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, coe_boundedVectorsComp]
      rfl)
    fun a b => LinearMap.ext fun ξ => Subtype.ext <| by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, coe_boundedVectorsComp]
      rfl

/-- The right action on bounded vectors. -/
def rightVec : Bᵐᵒᵖ →ₐ[ℂ] Module.End ℂ (S.boundedVectors Y) :=
  AlgHom.ofLinearMap
    { toFun := fun b =>
        { toFun := fun ξ => ⟨ξ.1 ∘L S.rep (g b.unop), mem_boundedVectors.2 fun y => by
            rw [ContinuousLinearMap.comp_assoc, show S.rep (g b.unop) ∘L (S.right y).unop =
              (S.right y).unop ∘L S.rep (g b.unop) from S.toBimodule.left_right_comm _ y,
              ← ContinuousLinearMap.comp_assoc, mem_boundedVectors.1 ξ.2 y]
            rfl⟩
          map_add' := fun ξ η => Subtype.ext (ContinuousLinearMap.add_comp ξ.1 η.1 _)
          map_smul' := fun c ξ => Subtype.ext (ContinuousLinearMap.smul_comp c ξ.1 _) }
      map_add' := fun a b => LinearMap.ext fun ξ => Subtype.ext <| by
        simp only [unop_add, map_add, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_add]
        rfl
      map_smul' := fun c a => LinearMap.ext fun ξ => Subtype.ext <| by
        simp only [unop_smul, map_smul, LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.comp_smul]
        rfl }
    (LinearMap.ext fun ξ => Subtype.ext <| by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, unop_one, map_one]
      rfl)
    fun a b => LinearMap.ext fun ξ => Subtype.ext <| by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, unop_mul, map_mul]
      rfl

/-- The two actions on bounded vectors commute. -/
theorem commute_leftVec_rightVec (a : A) (b : Bᵐᵒᵖ) :
    Commute (leftVec f S Y a) (rightVec g S Y b) :=
  LinearMap.ext fun _ => rfl

/-- The action of `A ⊗ Bᵐᵒᵖ` on bounded vectors. -/
def actVec : A ⊗[ℂ] Bᵐᵒᵖ →ₐ[ℂ] Module.End ℂ (S.boundedVectors Y) :=
  Algebra.TensorProduct.lift (leftVec f S Y) (rightVec g S Y) (commute_leftVec_rightVec f g S Y)

/-- The action of a pure tensor. -/
theorem coe_actVec_tmul (a : A) (b : B) (ξ : S.boundedVectors Y) :
    (actVec f g S Y (a ⊗ₜ[ℂ] op b) ξ).1 = Y.left (f a) ∘L ξ.1 ∘L S.rep (g b) := by
  rw [actVec, Algebra.TensorProduct.lift_tmul]
  rfl

/-- The bounded vectors of `Y`, as a copy on which `A ⊗ Bᵐᵒᵖ` acts. -/
def Vec (_f : A →ₐ[ℂ] M.toStarSubalgebra) (_g : B →ₐ[ℂ] N.toStarSubalgebra) : Type u :=
  S.boundedVectors Y

instance : AddCommGroup (Vec S Y f g) :=
  inferInstanceAs (AddCommGroup (S.boundedVectors Y))

instance : Module (A ⊗[ℂ] Bᵐᵒᵖ) (Vec S Y f g) :=
  Module.compHom (S.boundedVectors Y) (actVec f g S Y).toRingHom

/-- **The algebraic bimodule of the bounded vectors** of `Y`, on which `A` and `B` act through
`f : A → M` and `g : B → N`. -/
def vecBimod : ModuleCat.{u} (A ⊗[ℂ] Bᵐᵒᵖ) :=
  ModuleCat.of _ (Vec S Y f g)

/-- The identity of `Y` is a finite sum `∑ ξ ∘ η⋆` of bounded vectors. -/
def HasFrame : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (ξ η : κ → S.boundedVectors Y),
    ∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (η k).1 = 1

variable {S Y} in
/-- The algebraic bimodule of the bounded vectors. -/
def HasFrame.model (h : HasFrame S Y) : Model f g S (vecBimod f g S Y) Y where
  vec := AddEquiv.refl _
  vec_smul := coe_actVec_tmul f g S Y
  exists_frame := h

end VonNeumannAlgebra.Bimodule
