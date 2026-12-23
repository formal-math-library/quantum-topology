/-
The symmetry of the cotangent bundle of a group with one copy of the group acting through an
involution.
-/
import Canon.Lemmas.StatementNotions.ActThrough
import Canon.Lemmas.StatementNotions.CotangentPoints
import Canon.StatementNotions.CotangentExchange

/-!
# The symmetry of the twisted cotangent bundle

Let `θ` be an involution of the group `G`, and let one copy of `G` act on `T*G` through `θ`.  Then
the map induced by `g ↦ θ(g)⁻¹` exchanges the copies.

## Main results

* `StatementNotions.exists_isSymmetry`: the symmetry that it gives.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup HamiltonianAlgebra

namespace StatementNotions

variable {G : ComplexAlgebraicGroup} {θ : G.functions →ₐc[ℂ] G.functions}

/-- An involution that exchanges two copies of the group gives a symmetry. -/
theorem exists_isSymmetry_of_involutive {X : HamiltonianAlgebra fun _ : Fin 2 ↦ G}
    {κ : X.carrier ≃ₐ[ℂ] X.carrier} (hκ : ∀ x, κ (κ x) = x)
    (hbr : ∀ a b, κ (X.poisson.bracket a b) = X.poisson.bracket (κ a) (κ b))
    (hact : ∀ i (g : G.Point) a,
      κ ((X.action i).act g a) = (X.action (Equiv.swap 0 1 i)).act g (κ a))
    (hcom : ∀ i (ξ : G.LieAlg),
      κ ((X.action i).comoment ξ) = (X.action (Equiv.swap 0 1 i)).comoment ξ) :
    ∃ σ, IsSymmetry X σ ∧ σ (Equiv.swap 0 1) = κ := by
  have hperm : ∀ p : Equiv.Perm (Fin 2), p = 1 ∨ p = Equiv.swap 0 1 := by decide
  have hne : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ≠ 1 := by decide
  let σ₀ : Equiv.Perm (Fin 2) → (X.carrier ≃ₐ[ℂ] X.carrier) := fun p ↦ if p = 1 then 1 else κ
  have hσ : ∀ p q, σ₀ (p * q) = σ₀ p * σ₀ q := fun p q ↦ by
    rcases hperm p with rfl | rfl <;> rcases hperm q with rfl | rfl <;>
      simp only [σ₀, if_pos, if_neg hne, one_mul, mul_one, Equiv.swap_mul_self]
    exact (AlgEquiv.ext fun x ↦ hκ x : κ * κ = 1).symm
  let σ : Equiv.Perm (Fin 2) →* (X.carrier ≃ₐ[ℂ] X.carrier) :=
    { toFun := σ₀, map_one' := if_pos rfl, map_mul' := hσ }
  have h1 : σ 1 = 1 := map_one σ
  have h2 : σ (Equiv.swap 0 1) = κ := show σ₀ _ = κ from if_neg hne
  refine ⟨σ, ⟨fun p a b ↦ ?_, fun p j g a ↦ ?_, fun p j ξ ↦ ?_⟩, h2⟩
  · rcases hperm p with rfl | rfl
    · rw [h1]; rfl
    · rw [h2]; exact hbr a b
  · rcases hperm p with rfl | rfl
    · rw [h1]; rfl
    · rw [h2]; exact hact j g a
  · rcases hperm p with rfl | rfl
    · rw [h1]; rfl
    · rw [h2]; exact hcom j ξ

/-- If the cotangent bundle of `G` is a Hamiltonian algebra `X` of `G × G`, one copy acting through
the involution `θ`, then `X` has a symmetry that is induced by `g ↦ θ(g)⁻¹`. -/
theorem exists_isSymmetry [Algebra.Smooth ℂ G.functions] (hθ : Function.Involutive θ)
    {X : HamiltonianAlgebra fun _ : Fin 2 ↦ G} {i : Fin 2} {u : Unit ⊕ Unit ≃ Fin 2}
    (h : (actThrough θ X i).IsCotangentAlong u) :
    ∃ σ, IsSymmetry X σ ∧ IsCotangentThrough θ X σ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨ι, hι, hbr, hL, hR, hLc, hRc, hval⟩ := exists_exchange hθ he
  let Y := actThrough θ X i
  let t : G.Point → G.Point := fun g ↦ g.comp (θ : G.functions →ₐ[ℂ] G.functions)
  have ht : ∀ g, t (t g) = g := fun g ↦ AlgHom.ext fun f ↦ congrArg g (hθ f)
  have hmap : ∀ ξ, PointDerivation.map θ (PointDerivation.map θ ξ) = ξ := fun ξ ↦
    PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ G.functions ξ) (hθ f)
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hs : ∀ j k : Fin 2, j ≠ k → s j = k := by decide
  have hsne : ∀ j : Fin 2, s j ≠ j := by decide
  have hu : u (.inl ()) ≠ u (.inr ()) := u.injective.ne Sum.inl_ne_inr
  let κ : X.carrier ≃ₐ[ℂ] X.carrier := ι
  have hY : ∀ j (g : G.Point) x,
      κ ((Y.action j).act g x) = (Y.action (s j)).act (t g) (κ x) := fun j g x ↦ by
    obtain ⟨⟨⟩ | ⟨⟩, rfl⟩ := u.surjective j
    · rw [hs _ _ hu]
      exact hL g x
    · rw [hs _ _ hu.symm]
      exact hR g x
  have hYc : ∀ j (ξ : G.LieAlg), κ ((Y.action j).comoment ξ) =
      (Y.action (s j)).comoment (PointDerivation.map θ ξ) := fun j ξ ↦ by
    obtain ⟨⟨⟩ | ⟨⟩, rfl⟩ := u.surjective j
    · rw [hs _ _ hu]
      exact hLc ξ
    · rw [hs _ _ hu.symm]
      exact hRc ξ
  have hX : ∀ (g : G.Point) x, (X.action i).act g x = (Y.action i).act (t g) x := fun g x ↦
    (by rw [ht] : _ = (X.action i).act (t (t g)) x).trans
      (DFunLike.congr_fun (act_actThrough_self θ X i (t g)) x).symm
  have hXc : ∀ ξ, (X.action i).comoment ξ = (Y.action i).comoment (PointDerivation.map θ ξ) :=
    fun ξ ↦ (by rw [hmap] : _ = (X.action i).comoment (PointDerivation.map θ _)).trans
      (comoment_actThrough_self θ X i _).symm
  have hact : ∀ j (g : G.Point) x, κ ((X.action j).act g x) = (X.action (s j)).act g (κ x) :=
    fun j g x ↦ by
      by_cases hj : j = i
      · subst hj
        refine (congrArg κ (hX g x)).trans ((hY j (t g) x).trans ?_)
        rw [ht]
        exact DFunLike.congr_fun (act_actThrough_of_ne θ X j (hsne j) g) (κ x)
      · refine (congrArg κ (DFunLike.congr_fun (act_actThrough_of_ne θ X i hj g) x).symm).trans
          ((hY j g x).trans ?_)
        rw [hs j i hj]
        exact (hX g (κ x)).symm
  have hcom : ∀ j ξ, κ ((X.action j).comoment ξ) = (X.action (s j)).comoment ξ := fun j ξ ↦ by
    by_cases hj : j = i
    · subst hj
      refine (congrArg κ (hXc ξ)).trans ((hYc j _).trans ?_)
      rw [hmap]
      exact comoment_actThrough_of_ne θ X j (hsne j) ξ
    · refine (congrArg κ (comoment_actThrough_of_ne θ X i hj ξ).symm).trans ((hYc j ξ).trans ?_)
      rw [hs j i hj]
      exact (hXc ξ).symm
  obtain ⟨σ, hσ, hσs⟩ := exists_isSymmetry_of_involutive (X := X) (κ := κ) hι hbr hact hcom
  refine ⟨σ, hσ, hθ, i, u, e, he, fun g ν x ↦ ?_⟩
  rw [hσs]
  exact (hval g ν (e x)).trans (congrArg _ (e.symm_apply_apply x))

end StatementNotions
