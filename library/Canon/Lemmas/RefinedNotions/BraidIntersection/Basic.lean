/-
The linking number of the ends of two surfaces in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.PushedEnds

/-!
# The linking number of the ends of two surfaces

Near its punctures a surface in a symplectisation is a union of closed braids about closed orbits.
A trivialisation of the contact planes over an orbit identifies a neighbourhood of the orbit with a
solid torus, so that disjoint braids there have a linking number.

## Main definitions

* `RefinedNotions.IsFramedTube α ψ γ T Ψ`: the solid torus about a closed orbit.
* `RefinedNotions.HasLinkingNumber f g a b l`: the linking number of two closed braids.
* `RefinedNotions.HasEndLinking α ψ u v p p' l`: the linking number of two ends.
* `RefinedNotions.HasTotalLinking α ψ u v l`: the linking number of the ends at plus infinity, less
  that of the ends at minus infinity.

## Main results

* `RefinedNotions.hasLinkingNumber_exp`: a strand that turns round the core.
-/

open Complex EmbeddedContact Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace RefinedNotions

/-- A braid end depends on the surface near the puncture only. -/
theorem exists_isBraidEnd_of_eventually_eq {M D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    {T : ℝ} {Ψ : ℝ × ℂ → M} {σ : ℤˣ} {G G' : D → ℝ × M} {p : D} {m : ℕ} {x₀ : ℝ} {R : ℂ → D}
    {g : ℂ → ℂ} (h : IsBraidEnd T Ψ σ G p m x₀ R g) (hG : ∀ᶠ z in 𝓝[≠] p, G' z = G z) :
    ∃ x₁, IsBraidEnd T Ψ σ G' p m x₁ R g := by
  obtain ⟨x₁, hx, h1⟩ := ((eventually_ge_atTop x₀).and (eventually_forall_ge_atTop.2
    (eventually_comap.1 (h.isEndCover.tendsto.eventually (eventually_nhdsWithin_iff.1 hG))))).exists
  have h2 := h.mono hx
  exact ⟨x₁, h2.isEndCover, fun {b} hb =>
    (h1 b.re hb.le b rfl (h2.isEndCover.ne hb)).trans (h2.map_eq hb), h2.contDiffAt, h2.periodic,
      h2.tendsto⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (ψ : (x : M) → TangentSpace (𝓡 3) x)

/-- The map `Ψ` identifies a neighbourhood of the closed orbit `γ` of period `T` with a solid torus
as the trivialisation of `ker α` by `ψ` does: on the orbit, which is the core, `ψ` is the first
normal direction. -/
structure IsFramedTube (γ : ℝ → M) (T : ℝ) (Ψ : ℝ × ℂ → M) : Prop where
  isReebOrbit : IsReebOrbit α γ T
  isOrbitTube : IsOrbitTube α γ T Ψ
  exists_smul (θ : ℝ) : ∃ c : ℝ, 0 < c ∧ Ends.modelDeriv Ψ (θ, 0) (0, 1) = c • ψ (γ (T * θ))

/-- The closed braids with `a` and `b` strands which the functions `f` and `g` of the angle give in
the solid torus are disjoint, and `l` is their *linking number*: so often do the strands of one turn
round those of the other, all pairs together, while the angle runs once round the torus. -/
def HasLinkingNumber (f g : ℝ → ℂ) (a b : ℕ) (l : ℤ) : Prop :=
  Ends.HasWinding (fun θ => ∏ k : Fin a × Fin b, (f (θ + (k.1 : ℕ)) - g (θ + (k.2 : ℕ)))) 1 l

/-- A strand that turns `k` times round the core has the linking number `k` with it. -/
theorem hasLinkingNumber_exp {c : ℂ} (hc : c ≠ 0) (k : ℤ) :
    HasLinkingNumber (fun θ => c * exp (2 * Real.pi * (k * θ : ℝ) * I)) (fun _ => 0) 1 1 k := by
  have h1 : Ends.HasWinding (fun θ : ℝ => exp (2 * Real.pi * (k * θ : ℝ) * I)) 1 k := by
    refine ⟨fun θ => exp_ne_zero _, fun θ => k * θ, by fun_prop, fun θ => ?_, by simp⟩
    have h2 : (2 * Real.pi * (k * θ : ℝ) : ℂ) = (2 * Real.pi * (k * θ) : ℝ) := by push_cast; ring
    beta_reduce
    rw [h2, norm_exp_ofReal_mul_I, ofReal_one, one_mul]
  simpa [HasLinkingNumber, Fintype.prod_prod_type] using h1.const_mul hc

variable (u v : Parametrisation M)

/-- Near the punctures `p` and `p'`, ends of sign `σ` at the `a`-fold and at the `b`-fold cover of
the orbit `C`, the surfaces `u` and `v` are disjoint closed braids about `C` with the linking number
`l`, traversed in the direction of the orbit. -/
def HasEndLinking (p : u.Domain) (p' : v.Domain) (σ : ℤˣ) (C : Set M) (a b : ℕ) (l : ℤ) : Prop :=
  ∃ (γ : ℝ → M) (T : ℝ) (Ψ : ℝ × ℂ → M) (x₀ : ℝ) (R : ℂ → u.Domain) (R' : ℂ → v.Domain)
    (h h' : ℂ → ℂ), range γ = C ∧ IsFramedTube α ψ γ T Ψ ∧ IsBraidEnd T Ψ σ u.map p a x₀ R h ∧
      IsBraidEnd T Ψ σ v.map p' b x₀ R' h' ∧
      ∀ᶠ x : ℝ in atTop, HasLinkingNumber (fun θ => h (x + (σ : ℤ) * θ * I))
        (fun θ => h' (x + (σ : ℤ) * θ * I)) a b l

/-- The ends of `u` and `v` at common orbits are disjoint closed braids, and `l` is the sum of the
linking numbers of the ends at plus infinity, less the sum of those at minus infinity, in the frame
`ψ`. -/
def HasTotalLinking (l : ℤ) : Prop :=
  ∃ k : u.Domain → v.Domain → ℤ,
    (∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, ∀ σ C a σ' C' b, u.IsEnd α p σ C a →
      v.IsEnd α p' σ' C' b → (σ = σ' ∧ C = C' → HasEndLinking α ψ u v p p' σ C a b (σ * k p p')) ∧
        (¬(σ = σ' ∧ C = C') → k p p' = 0)) ∧
    l = ∑ p ∈ u.punctures, ∑ p' ∈ v.punctures, k p p'

end RefinedNotions
