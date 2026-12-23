/-
The retraction to the chains on a union of components.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Parts

/-!
# Retractions to the chains on a union of components

A map of oriented simplicial sets that identifies its source with a union of components of its
target has a retraction on chains, which sends the simplices of the other components to zero.

## Main definitions

* `StatementNotions.OpenModuli.OrientedSimplicialSet.Part.IsImage`: the part is the image of an
  injective map.
* `StatementNotions.OpenModuli.OrientedSimplicialSet.Part.IsImage.retraction`: the retraction.
-/

open CategoryTheory Simplicial

universe u

noncomputable section

namespace StatementNotions.OpenModuli.OrientedSimplicialSet.Part

variable {X Y Z X' Y' Z' : OrientedSimplicialSet.{u}} {K : Type u} [CommRing K] {d : ℤ}

/-- A pairing that respects parts and their complements respects the projections. -/
theorem proj_cross_of_iff {A : X.Part} {B : Y.Part} {C : Z.Part} (P : OrientedPairing X Y Z)
    (h : ∀ {n : ℕ} (a : X.simplices _⦋n⦌) (b : Y.simplices _⦋n⦌),
      C.mem (P.toFun n a b) ↔ A.mem a ∧ B.mem b) (x : X.Chains K d) (y : Y.Chains K d) :
    C.proj K d (P.cross K d x y) = P.cross K d (A.proj K d x) (B.proj K d y) := by
  refine LinearMap.congr_fun₂ (f := (P.cross K d).compr₂ (C.proj K d))
    (g := (P.cross K d).compl₁₂ (A.proj K d) (B.proj K d))
    (chains_ext fun {p} a => chains_ext fun {q} b => ?_) x y
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, P.cross_chain, OrientedPairing.shuffle,
    map_smul, map_sum]
  have hS (S : Finset ℕ) : C.mem (P.term (p + q) a b S) ↔ A.mem a ∧ B.mem b :=
    (h _ _).trans (and_congr (A.mem_map_iff _ _) (B.mem_map_iff _ _))
  by_cases ha : A.mem a ∧ B.mem b
  · rw [proj_chain ha.1, proj_chain ha.2, P.cross_chain, OrientedPairing.shuffle]
    exact congrArg _ (Finset.sum_congr rfl fun S _ => by rw [map_smul, proj_chain ((hS S).2 ha)])
  · rw [Finset.sum_eq_zero fun S _ => by
      rw [map_smul, proj_chain_of_not (mt (hS S).1 ha), smul_zero], smul_zero]
    rcases not_and_or.1 ha with ha | hb
    · rw [proj_chain_of_not ha, map_zero, LinearMap.zero_apply]
    · rw [proj_chain_of_not hb, map_zero]

/-- The part is the image of the injective map `φ`. -/
def IsImage (A : Y.Part) (φ : X.Hom Y) : Prop :=
  (∀ n, Function.Injective (φ.toFun n)) ∧
    ∀ {n : ℕ} (σ : Y.simplices _⦋n⦌), A.mem σ ↔ ∃ a, φ.toFun n a = σ

namespace IsImage

variable {A : Y.Part} {φ : X.Hom Y} (h : A.IsImage φ)

include h

theorem mem_toFun {n : ℕ} (a : X.simplices _⦋n⦌) : A.mem (φ.toFun n a) := (h.2 _).2 ⟨a, rfl⟩

open scoped Classical in
/-- The chains on the source of `φ`, as a quotient of the chains on its target. -/
def retraction (K : Type u) [CommRing K] (d : ℤ) : Y.Chains K d →ₗ[K] X.Chains K d :=
  lift (fun _ σ => if hσ : A.mem σ then chain K d ((h.2 σ).1 hσ).choose else 0)
    (fun n σ => by
      by_cases hσ : A.mem σ
      · rw [dif_pos hσ, dif_pos ((A.mem_reverse_iff σ).2 hσ), ← chain_reverse]
        refine congrArg (chain K d) (h.1 n ?_)
        rw [((h.2 _).1 ((A.mem_reverse_iff σ).2 hσ)).choose_spec, ← φ.reverse_toFun,
          ((h.2 _).1 hσ).choose_spec]
      · rw [dif_neg hσ, dif_neg (mt (A.mem_reverse_iff σ).1 hσ), smul_zero])
    fun n σ hd => by
      split_ifs with hσ
      · refine chain_degenerate ?_
        obtain ⟨m, hm, θ, τ, hτ⟩ := hd
        have hσ' := ((h.2 σ).1 hσ).choose_spec
        have hτ' : A.mem τ := (A.mem_map_iff θ τ).1 (by
          have : Y.simplices.map θ.op τ = σ := hτ
          rwa [this])
        obtain ⟨b, rfl⟩ := (h.2 τ).1 hτ'
        refine ⟨m, hm, θ, b, h.1 n ?_⟩
        rw [hσ', ← hτ]
        exact (φ.map_toFun θ b).symm
      · rfl

theorem retraction_chain {n : ℕ} (a : X.simplices _⦋n⦌) :
    h.retraction K d (chain K d (φ.toFun n a)) = chain K d a := by
  rw [retraction, lift_chain, dif_pos (h.mem_toFun a)]
  exact congrArg (chain K d) (h.1 n ((h.2 _).1 (h.mem_toFun a)).choose_spec)

theorem retraction_mapChains (x : X.Chains K d) :
    h.retraction K d (φ.mapChains K d x) = x :=
  LinearMap.congr_fun (f := h.retraction K d ∘ₗ φ.mapChains K d) (g := .id) (chains_ext fun σ => by
    rw [LinearMap.comp_apply, φ.mapChains_chain, h.retraction_chain, LinearMap.id_apply]) x

theorem mapChains_injective : Function.Injective (φ.mapChains K d) :=
  Function.LeftInverse.injective h.retraction_mapChains

theorem mapChains_retraction (y : Y.Chains K d) :
    φ.mapChains K d (h.retraction K d y) = A.proj K d y :=
  LinearMap.congr_fun (f := φ.mapChains K d ∘ₗ h.retraction K d) (chains_ext fun σ => by
    rw [LinearMap.comp_apply]
    by_cases hσ : A.mem σ
    · obtain ⟨a, rfl⟩ := (h.2 σ).1 hσ
      rw [h.retraction_chain, φ.mapChains_chain, proj_chain hσ]
    · rw [retraction, lift_chain, dif_neg hσ, map_zero, proj_chain_of_not hσ]) y

end IsImage

end StatementNotions.OpenModuli.OrientedSimplicialSet.Part

end
