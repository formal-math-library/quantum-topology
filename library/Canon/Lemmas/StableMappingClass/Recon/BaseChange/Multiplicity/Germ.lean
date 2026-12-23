/-
Cocycles near a closed set supported near one of its points.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.Cup

/-!
# Germs supported near a point

A cocycle vanishing off a set `Z`, pulled back along a map `q` of an open set `U`, gives a cocycle
on `U ∪ Kᶜ` vanishing off `K`, when `q` goes to `Z` only inside `K`.  The product of a cocycle
vanishing off `S` with a cocycle defined near `S` is, near `S`, the restriction of a cocycle of
the whole space vanishing off `S`.

## Main results

* `StableMappingClass.Recon.exists_cocycle_off`: the germ.
* `StableMappingClass.Recon.exists_extension_cup`: the extension of the product.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u v

noncomputable section

namespace StableMappingClass.Recon

variable {W : Type u} [TopologicalSpace W]

/-- **A cocycle vanishing off a set**, pulled back, extends by zero off `K`. -/
theorem exists_cocycle_off {U K : Set W} (hU : IsOpen U) (hK : IsClosed K) {B : Type v}
    [TopologicalSpace B] {Z : Set B} (q : C(U, B)) (hq : ∀ x : U, (x : W) ∉ K → q x ∉ Z) {k : ℕ}
    {τ : singularCochain B ℂ k} (hτ : IsRelCocycleOn Z univ τ) :
    ∃ d : singularCochain W ℂ k, IsRelCocycleOn univ (U ∪ Kᶜ) d ∧ IsVanishingOn d Kᶜ ∧
      singularCochainMap ℂ ℂ k (subsetInclusion U) d = singularCochainTransport ℂ q k τ := by
  set t := singularCochainTransport ℂ q k τ
  set c : singularCochain W ℂ k := extendByZero U t
  have hc : singularCochainMap ℂ ℂ k (subsetInclusion U) c = t :=
    funext fun σ => extendByZero_singularSimplexMap t σ
  have hdc : IsVanishingOn (singularCoboundary ℂ W ℂ k c) U := by
    refine (isVanishingOn_iff_comp_singularSimplexMap _).2 fun σ => ?_
    refine (?_ : singularCochainMap ℂ ℂ (k + 1) (subsetInclusion U)
      (singularCoboundary ℂ W ℂ k c) σ = 0)
    rw [singularCochainMap_singularCoboundary, hc, ← singularCochainTransport_singularCoboundary]
    exact hτ.2 _ fun _ => mem_univ _
  have hcK : IsVanishingOn c (U ∩ Kᶜ) := fun σ hσ => by
    rw [show c σ = t (restrictSimplex σ fun s => (hσ s).1) from
      extendByZero_apply_of_mem t σ fun s => (hσ s).1]
    refine hτ.1 _ fun s => ⟨mem_univ _, ?_⟩
    rw [SingularSimplex.toMap_ofMap]
    refine hq _ ?_
    rw [toMap_restrictSimplex]
    exact (hσ s).2
  obtain ⟨d, hd, hd₁, hd₂⟩ := exists_glue_of_eq hU hK.isOpen_compl hdc (c' := 0)
    (by rw [map_zero]; exact isVanishingOn_zero _ _) (by rwa [sub_zero])
  refine ⟨d, isRelCocycleOn_univ_iff.2 hd, sub_zero d ▸ hd₂, funext fun σ => ?_⟩
  have h := (isVanishingOn_iff_comp_singularSimplexMap _).1 hd₁ σ
  rw [Pi.sub_apply, sub_eq_zero] at h
  exact h.trans (congrFun hc σ)

/-- **The extension of a product**: a cocycle vanishing off `S` times one defined near `S` extends
by zero, and vanishes on every open set on which the second factor does. -/
theorem exists_extension_cup {S N : Set W} (hS : IsClosed S) (hN : IsOpen N) (hSN : S ⊆ N)
    {s j n : ℕ} (hn : s + j = n) (hs : Even s) {u : singularCochain W ℂ s}
    (hu : IsRelCocycleOn S univ u) {d : singularCochain W ℂ j} (hd : IsRelCocycleOn univ N d) :
    ∃ v : singularCochain W ℂ n, singularCoboundary ℂ W ℂ n v = 0 ∧ IsVanishingOn v Sᶜ ∧
      IsVanishingOn (v - cochainCupAux (LinearMap.mul ℂ ℂ) s j n u d) N ∧
      ∀ O ⊆ N, IsVanishingOn d O → IsVanishingOn v O := by
  subst hn
  set c := cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) u d
  have hu0 : IsVanishingOn u Sᶜ := hu.1.mono fun x hx => ⟨mem_univ x, hx⟩
  have hcS : IsVanishingOn c Sᶜ := hu0.cochainCupAux_left (LinearMap.mul ℂ ℂ) j (s + j) d
  have hdc : IsVanishingOn (singularCoboundary ℂ W ℂ (s + j) c) N := by
    have hcup := isVanishingOn_coboundary_cup hs (hu.2.mono (subset_univ N)) d
    have h0 := hd.2.cochainCupAux_right (LinearMap.mul ℂ ℂ) s (s + (j + 1)) u
    have := h0.sub hcup
    rwa [sub_sub_cancel] at this
  obtain ⟨v, hv, hvN, hvS⟩ := exists_glue_of_eq hN hS.isOpen_compl hdc (c' := 0)
    (by rw [map_zero]; exact isVanishingOn_zero _ _)
    (by rw [sub_zero]; exact hcS.mono inter_subset_right)
  refine ⟨v, funext fun σ => hv σ fun t => ?_, sub_zero v ▸ hvS, hvN, fun O hON hO => ?_⟩
  · exact (em (SingularSimplex.toMap σ t ∈ S)).imp (fun h => hSN h) id
  · have := (hvN.mono hON).add (hO.cochainCupAux_right (LinearMap.mul ℂ ℂ) s (s + j) u)
    rwa [sub_add_cancel] at this

end StableMappingClass.Recon
