/-
Hamiltonian algebras with one copy of the group acting through an endomorphism.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism
import Canon.Lemmas.StatementNotions.CompositeTransport
import Canon.StatementNotions.ChevalleyTwist

/-!
# Acting through an endomorphism

Endomorphisms compose, and an inner automorphism changes a Hamiltonian algebra only up to
isomorphism.  An involution can be moved from one side of a gluing to the other.

## Main results

* `StatementNotions.isomorphic_actThrough_actThrough`: composition.
* `StatementNotions.isomorphic_actThrough_inner`: inner automorphisms.
* `StatementNotions.isGluingAlong_actThrough_iff`: involutions and gluing.
-/

noncomputable section

open HopfAlgebra HamiltonianAlgebra GarsideBaxter.MooreTachikawa WithConv

namespace StatementNotions

variable {G : ComplexAlgebraicGroup} {α β γ : Type} [DecidableEq α] [DecidableEq β]

section Action

variable (θ : G.functions →ₐc[ℂ] G.functions) (X : HamiltonianAlgebra fun _ : α ↦ G) (i : α)

/-- The other factors are unchanged. -/
theorem actThrough_action_of_ne {a : α} (h : a ≠ i) : (actThrough θ X i).action a = X.action a :=
  Function.update_of_ne h ..

/-- The chosen factor. -/
theorem actThrough_action_self : (actThrough θ X i).action i = throughAction θ (X.action i) :=
  Function.update_self ..

/-- The points of the other factors act as before. -/
theorem act_actThrough_of_ne {a : α} (h : a ≠ i) (g : G.Point) :
    ((actThrough θ X i).action a).act g = (X.action a).act g :=
  congrArg (HamiltonianAction.act · g) (actThrough_action_of_ne θ X i h)

/-- The comoment maps of the other factors are unchanged. -/
theorem comoment_actThrough_of_ne {a : α} (h : a ≠ i) (ξ : G.LieAlg) :
    ((actThrough θ X i).action a).comoment ξ = (X.action a).comoment ξ :=
  congrArg (HamiltonianAction.comoment · ξ) (actThrough_action_of_ne θ X i h)

/-- A point of the chosen factor acts as its image. -/
theorem act_actThrough_self (g : G.Point) : ((actThrough θ X i).action i).act g =
    (X.action i).act (g.comp (θ : G.functions →ₐ[ℂ] G.functions)) :=
  (congrArg (HamiltonianAction.act · g) (actThrough_action_self θ X i)).trans
    (act_throughAction ..)

/-- The comoment of an element of the Lie algebra of the chosen factor is that of its image. -/
theorem comoment_actThrough_self (ξ : G.LieAlg) : ((actThrough θ X i).action i).comoment ξ =
    (X.action i).comoment (PointDerivation.map θ ξ) :=
  congrArg (HamiltonianAction.comoment · ξ) (actThrough_action_self θ X i)

variable {θ X i}

/-- An isomorphism onto an algebra with one copy of the group acting through an endomorphism. -/
theorem isomorphic_actThrough_iff {Y : HamiltonianAlgebra fun _ : α ↦ G} :
    Y.Isomorphic (actThrough θ X i) ↔ ∃ e : Y.carrier ≃ₐ[ℂ] X.carrier,
      (∀ a b, e (Y.poisson.bracket a b) = X.poisson.bracket (e a) (e b)) ∧
      (∀ a ≠ i, ∀ g x, e ((Y.action a).act g x) = (X.action a).act g (e x)) ∧
      (∀ g x, e ((Y.action i).act g x) =
        (X.action i).act (g.comp (θ : G.functions →ₐ[ℂ] G.functions)) (e x)) ∧
      (∀ a ≠ i, ∀ ξ, e ((Y.action a).comoment ξ) = (X.action a).comoment ξ) ∧
      ∀ ξ, e ((Y.action i).comoment ξ) = (X.action i).comoment (PointDerivation.map θ ξ) := by
  rw [isomorphic_iff]
  refine exists_congr fun e ↦ and_congr_right fun _ ↦
    ⟨fun ⟨h, h'⟩ ↦ ⟨fun a ha g x ↦ ?_, fun g x ↦ ?_, fun a ha ξ ↦ ?_, fun ξ ↦ ?_⟩,
      fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨fun a g x ↦ ?_, fun a ξ ↦ ?_⟩⟩
  · exact (h a g x).trans (DFunLike.congr_fun (act_actThrough_of_ne θ X i ha g) (e x))
  · exact (h i g x).trans (DFunLike.congr_fun (act_actThrough_self θ X i g) (e x))
  · exact (h' a ξ).trans (comoment_actThrough_of_ne θ X i ha ξ)
  · exact (h' i ξ).trans (comoment_actThrough_self θ X i ξ)
  · by_cases ha : a = i
    · subst ha
      exact (h₂ g x).trans (DFunLike.congr_fun (act_actThrough_self θ X a g) (e x)).symm
    · exact (h₁ a ha g x).trans (DFunLike.congr_fun (act_actThrough_of_ne θ X i ha g) (e x)).symm
  · by_cases ha : a = i
    · subst ha
      exact (h₄ ξ).trans (comoment_actThrough_self θ X a ξ).symm
    · exact (h₃ a ha ξ).trans (comoment_actThrough_of_ne θ X i ha ξ).symm

end Action

variable {θ θ' : G.functions →ₐc[ℂ] G.functions} {X X' : HamiltonianAlgebra fun _ : α ↦ G}
  {Y : HamiltonianAlgebra fun _ : β ↦ G} {Z : HamiltonianAlgebra fun _ : γ ↦ G} {i : α} {j : β}
  {ε : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ}

/-- Isomorphic algebras stay isomorphic. -/
theorem isomorphic_actThrough (h : X.Isomorphic X') :
    (actThrough θ X i).Isomorphic (actThrough θ X' i) := by
  obtain ⟨e, he, h, h'⟩ := isomorphic_iff.1 h
  exact isomorphic_actThrough_iff.2 ⟨e, he,
    fun a ha g x ↦
      (congrArg e (DFunLike.congr_fun (act_actThrough_of_ne θ X i ha g) x)).trans (h a g x),
    fun g x ↦ (congrArg e (DFunLike.congr_fun (act_actThrough_self θ X i g) x)).trans (h i _ x),
    fun a ha ξ ↦ (congrArg e (comoment_actThrough_of_ne θ X i ha ξ)).trans (h' a ξ),
    fun ξ ↦ (congrArg e (comoment_actThrough_self θ X i ξ)).trans (h' i _)⟩

/-- Acting through two endomorphisms in turn is acting through their composite. -/
theorem isomorphic_actThrough_actThrough :
    (actThrough θ (actThrough θ' X i) i).Isomorphic (actThrough (θ.comp θ') X i) :=
  isomorphic_actThrough_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl,
    fun _ ha g x ↦ DFunLike.congr_fun ((act_actThrough_of_ne θ _ i ha g).trans
      (act_actThrough_of_ne θ' X i ha g)) x,
    fun g x ↦ DFunLike.congr_fun ((act_actThrough_self θ _ i g).trans
      (act_actThrough_self θ' X i _)) x,
    fun _ ha ξ ↦
      (comoment_actThrough_of_ne θ _ i ha ξ).trans (comoment_actThrough_of_ne θ' X i ha ξ),
    fun ξ ↦ (comoment_actThrough_self θ _ i ξ).trans (comoment_actThrough_self θ' X i _)⟩

/-- Acting through the identity changes nothing. -/
theorem isomorphic_actThrough_id : X.Isomorphic (actThrough (BialgHom.id ℂ G.functions) X i) :=
  isomorphic_actThrough_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Acting through an involution twice changes nothing. -/
theorem isomorphic_actThrough_of_involutive (hθ : Function.Involutive θ) :
    X.Isomorphic (actThrough θ (actThrough θ X i) i) := by
  have h : θ.comp θ = BialgHom.id ℂ G.functions := BialgHom.ext hθ
  exact isomorphic_trans (h ▸ isomorphic_actThrough_id)
    (isomorphic_symm isomorphic_actThrough_actThrough)

/-- Acting through an inner automorphism changes an algebra only up to isomorphism. -/
theorem isomorphic_actThrough_inner (h : G.Point) :
    X.Isomorphic (actThrough (pointConjugationHom h) X i) := by
  have hinv : pointInv (pointInv h) = h := ofConv_injective.eq_iff.2 (inv_inv (toConv h))
  have hg : ∀ g : G.Point, g.comp (pointConjugationHom h : G.functions →ₐ[ℂ] G.functions) =
      (toConv h * toConv g * toConv (pointInv h)).ofConv := fun g ↦ AlgHom.ext fun f ↦ by
    refine (HopfAlgebra.apply_pointConjugation h (toConv g.toLinearMap) f).trans ?_
    rw [toConv_toLinearMap_mul, toConv_toLinearMap_mul]
    rfl
  have hξ : ∀ ξ, PointDerivation.map (pointConjugationHom h) ξ = PointDerivation.adjoint h ξ :=
    map_pointConjugationEquiv h
  let e : X.carrier ≃ₐ[ℂ] X.carrier := AlgEquiv.ofAlgHom ((X.action i).act h)
    ((X.action i).act (pointInv h)) (AlgHom.ext fun x ↦ (X.action i).act_act_pointInv h x)
    (AlgHom.ext fun x ↦ by
      have := (X.action i).act_act_pointInv (pointInv h) x
      rwa [hinv] at this)
  refine isomorphic_actThrough_iff.2 ⟨e, fun a b ↦ ?_, fun a ha g x ↦ X.act_comm _ _ ha.symm _ _ _,
    fun g x ↦ ?_, fun a ha ξ ↦ X.act_comoment _ _ ha.symm _ _, fun ξ ↦ ?_⟩
  · show (X.action i).act h _ = X.poisson.bracket ((X.action i).act h a) ((X.action i).act h b)
    simp only [HamiltonianAction.act_apply]
    exact (X.action i).act_bracket h a b
  · show (X.action i).act h _ = (X.action i).act _ ((X.action i).act h x)
    rw [hg, HamiltonianAction.act_act, HamiltonianAction.act_act]
    refine congrArg (fun p ↦ (X.action i).act (ofConv p) x) ?_
    rw [toConv_ofConv, toConv_pointInv, inv_mul_cancel_right]
  · rw [hξ]
    exact ((X.action i).act_apply h _).trans ((X.action i).comoment_adjoint h ξ)

/-- An involution may be moved from one side of a gluing to the other. -/
theorem isGluingAlong_actThrough_iff (hθ : Function.Involutive θ) :
    (actThrough θ X i).IsGluingAlong Y Z i j ε ↔ X.IsGluingAlong (actThrough θ Y j) Z i j ε := by
  have hg : ∀ g : G.Point, (g.comp (θ : G.functions →ₐ[ℂ] G.functions)).comp
      (θ : G.functions →ₐ[ℂ] G.functions) = g := fun g ↦ AlgHom.ext fun f ↦ congrArg g (hθ f)
  have hξ : ∀ ξ, PointDerivation.map θ (PointDerivation.map θ ξ) = ξ := fun ξ ↦
    PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ G.functions ξ) (hθ f)
  have hl : ∀ {δ : Type} [DecidableEq δ] (W : HamiltonianAlgebra fun _ : δ ↦ G) (k : δ)
      (g : G.Point) (u : W.carrier), ((actThrough θ W k).action k).act
        (g.comp (θ : G.functions →ₐ[ℂ] G.functions)) u = (W.action k).act g u := fun W k g u ↦
    (DFunLike.congr_fun (act_actThrough_self θ W k _) u).trans (by rw [hg]; rfl)
  have hm : ∀ {δ : Type} [DecidableEq δ] (W : HamiltonianAlgebra fun _ : δ ↦ G) (k : δ)
      (ξ : G.LieAlg), ((actThrough θ W k).action k).comoment (PointDerivation.map θ ξ) =
        (W.action k).comoment ξ := fun W k ξ ↦
    (comoment_actThrough_self θ W k _).trans (congrArg (W.action k).comoment (hξ ξ))
  constructor <;> intro h
  · exact h.of_equiv (fun g ↦ ⟨_, hg g⟩) (fun ξ ↦ ⟨_, hξ ξ⟩) AlgEquiv.refl (fun _ _ ↦ rfl)
      (fun _ ha g ↦ DFunLike.congr_fun (act_actThrough_of_ne θ X i ha g)) (hl X i)
      (fun _ ha ↦ comoment_actThrough_of_ne θ X i ha) (hm X i)
      AlgEquiv.refl (fun _ _ ↦ rfl)
      (fun _ ha g u ↦ (DFunLike.congr_fun (act_actThrough_of_ne θ Y j ha g) u).symm)
      (fun g u ↦ (DFunLike.congr_fun (act_actThrough_self θ Y j g) u).symm)
      (fun _ ha ξ ↦ (comoment_actThrough_of_ne θ Y j ha ξ).symm)
      (fun ξ ↦ (comoment_actThrough_self θ Y j ξ).symm)
  · exact h.of_equiv (fun g ↦ ⟨_, hg g⟩) (fun ξ ↦ ⟨_, hξ ξ⟩) AlgEquiv.refl (fun _ _ ↦ rfl)
      (fun _ ha g u ↦ (DFunLike.congr_fun (act_actThrough_of_ne θ X i ha g) u).symm)
      (fun g u ↦ (DFunLike.congr_fun (act_actThrough_self θ X i g) u).symm)
      (fun _ ha ξ ↦ (comoment_actThrough_of_ne θ X i ha ξ).symm)
      (fun ξ ↦ (comoment_actThrough_self θ X i ξ).symm)
      AlgEquiv.refl (fun _ _ ↦ rfl)
      (fun _ ha g ↦ DFunLike.congr_fun (act_actThrough_of_ne θ Y j ha g)) (hl Y j)
      (fun _ ha ↦ comoment_actThrough_of_ne θ Y j ha) (hm Y j)

end StatementNotions
