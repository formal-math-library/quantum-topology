/-
The invariant of a framed link in the Kirby colour of a level, as a sum over colourings.
-/
import Canon.Bridge.Proofs.QuantumLie.Value
import Canon.Lemmas.Export.Invariant.LinkValueLaurent
import Canon.QuantumInvariant.WRT.Level

/-!
# The Kirby colour of a level as a sum over colourings

The number `F (L; Ω)` of a level (`WRT.Lie.IsLevelValue.linkValue`) is the state sum of a closed
braid with coefficients in the rational functions, evaluated at the root of the level.  It is the
sum over the colourings of the components by weights of the level of the product of the quantum
dimensions with the invariant of the coloured link, all evaluated at that root.

## Main result

* `WRT.Lie.IsLevelValue.linkValue_eq_sum`
-/

noncomputable section

open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue

namespace WRT.Lie.IsLevelValue

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}
  {L : AddSubgroup (I → ℤ)} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I}

/-- **The Kirby colour of a level is a sum over colourings**: the value of a closed braid in the
colour of the level is the sum over the colourings of its components by the weights of the level in
the lattice. -/
theorem linkValue_eq_sum (hmod : IsModule C k ρ col w₀) {J : Type*} [Fintype J]
    (e : J ≃ {μ : I → ℤ // μ ∈ C.levelWeights k ∧ μ ∈ L}) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    linkValue C k L ρ col (braiding C ratParam ρ ρ w₀) w =
      ∑ G : ReshetikhinTuraev.Component w → J,
        (∏ c, RatFunc.eval (RingHom.id ℂ) (param C k)
          (IsStrongKirbyLevel.quantumDim C ratParam ρ col (e (G c)))) *
          RatFunc.eval (RingHom.id ℂ) (param C k)
            (braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w fun c μ =>
              if (e (G c) : I → ℤ) = μ then 1 else 0) := by
  classical
  have hs : param C k ≠ 0 := Complex.exp_ne_zero _
  have hinj : Function.Injective fun j => (e j : I → ℤ) :=
    Subtype.val_injective.comp e.injective
  have hdim : ∀ μ, IsStrongKirbyLevel.quantumDim C ratParam ρ col μ ∈ laurentRing ℂ := fun μ => by
    rw [quantumDim_eq_braidValue_nil C ratParam ρ (braiding C ratParam ρ ρ w₀)]
    exact Export.LinkValueLaurent.braidValue_mem_laurentRing hmod.1 hmod.2.1 _ _ fun k μ => by
      split_ifs
      exacts [one_mem _, zero_mem _]
  have hcol : ∀ j, colour C k L ρ col (e j) =
      IsStrongKirbyLevel.quantumDim C ratParam ρ col (e j) := fun j => if_pos (e j).2
  rw [linkValue, braidValue_eq_sum_piFinset w ρ col _
    (fun _ => Finset.univ.image fun j => (e j : I → ℤ)) _ fun _ μ hμ => ?_]
  swap
  · have hμ' : μ ∈ C.levelWeights k ∧ μ ∈ L := by
      by_contra h
      exact hμ (if_neg h)
    exact Finset.mem_image.2 ⟨e.symm ⟨μ, hμ'⟩, Finset.mem_univ _, by simp⟩
  rw [Fintype.piFinset_image, Finset.sum_image fun a _ b _ h => funext fun c =>
    hinj (congrFun h c), Fintype.piFinset_univ]
  have hmem : ∀ G : ReshetikhinTuraev.Component w → J,
      braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
        (fun c μ => if (e (G c) : I → ℤ) = μ then 1 else 0) ∈ laurentRing ℂ := fun G =>
    Export.LinkValueLaurent.braidValue_mem_laurentRing hmod.1 hmod.2.1 _ _ fun k μ => by
      split_ifs
      exacts [one_mem _, zero_mem _]
  have h := map_sum (laurentEval (param C k) hs) (fun G : ReshetikhinTuraev.Component w → J =>
    (∏ c, ⟨_, hdim (e (G c))⟩) * (⟨_, hmem G⟩ : laurentRing ℂ)) Finset.univ
  simp only [map_mul, map_prod, laurentEval_apply] at h
  rw [← h]
  simp [hcol]

end WRT.Lie.IsLevelValue

end
