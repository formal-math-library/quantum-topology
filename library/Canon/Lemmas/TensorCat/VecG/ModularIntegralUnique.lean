import Canon.Lemmas.TensorCat.VecG.ModularIntegral

/-!
# The modular integrals of graded vector spaces are multiples of the sum of the basis

In the image of graded vector spaces under a fully faithful additive monoidal functor the
multiplication and the counit of the coend are the transported ones and a two-sided integral is
`c ∑ e_g`.  For a nondegenerate pairing the pairs `(μ, λ)` are thus the `(c ∑ e_g, λ)` that
satisfy the two Gauss sum equations.

* `TensorCat.VecG.eq_map_coendCounit`: the counit is determined.
* `TensorCat.VecG.exists_eq_map_coendUniform`: the integrals.
* `TensorCat.VecG.isModularIntegral_nondegenerate_iff`: the pairs `(μ, λ)`.
-/

open CategoryTheory MonoidalCategory Limits groupCohomology

namespace TensorCat

namespace VecG

section Structure

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ} {D : Type*} [Category D] [Preadditive D] [MonoidalCategory D]
  (Φ : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤ D) [Φ.Additive] [Φ.Monoidal]
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

include h1

/-- The transported counit is the only one. -/
theorem eq_map_coendCounit
    {ε : Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⟶ 𝟙_ D}
    (hε : IsCoendCounit Φ (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun L => Φ.map (coendι L)) ε) :
    ε = Φ.map (coendCounit k ζ) ≫ Functor.OplaxMonoidal.η Φ :=
  hε.1.hom_ext fun L => (hε.2 L).trans ((isCoendCounit_map Φ h1).2 L).symm

omit [Φ.Additive] in
/-- A two-sided integral of the image of the coend is `c ∑ e_g`. -/
theorem exists_eq_map_coendUniform [Φ.Full] [Φ.Faithful]
    {σ : 𝟙_ D ⟶ Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ))}
    (h : IsTwoSidedIntegral (Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (coendMul k ζ))
      (Φ.map (coendCounit k ζ) ≫ Functor.OplaxMonoidal.η Φ) σ) :
    ∃ c : k, σ = Functor.LaxMonoidal.ε Φ ≫ Φ.map (coendUniform ζ c) :=
  exists_eq_map_coendUniform_of_left Φ h1 h.1

end Structure

section Integral

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ} {D : Type*} [Category D] [Abelian D] [MonoidalCategory D]
  (Φ : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤ D) [Φ.Additive] [Φ.Monoidal]
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

include h1

/-- For a nondegenerate pairing the pairs `(μ, λ)` are `(c ∑ e_g, λ)` with the two twisted
sums of the pairing equal to `λ θ⁻¹` and `λ⁻¹ θ`. -/
theorem isModularIntegral_nondegenerate_iff [Φ.Full] [Φ.Faithful] (hι : IsCocompletion Φ)
    (hC : IsNoetherianAbelianRibbon k (twist ζ))
    (hnd : ∀ v : G → k, (∀ h, ∑ g : G, v g * (pairingScalar ζ g h : k) = 0) → v = 0)
    (μ' : 𝟙_ D ⟶ Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ))) (l : kˣ) :
    IsModularIntegral k Φ (twist ζ) (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
        (fun L => Φ.map (coendι L)) (imagePairing Φ)
        (Φ.map (𝟙 (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))) μ' l ↔
      ∃ c : k, μ' = Functor.LaxMonoidal.ε Φ ≫ Φ.map (coendUniform ζ c) ∧
        (∀ h, ∑ g, c * (ζ.1.2 g g : k) * (pairingScalar ζ g h : k) =
          l * ((ζ.1.2 h h)⁻¹ : kˣ)) ∧
        ∀ h, ∑ g, c * ((ζ.1.2 g g)⁻¹ : kˣ) * (pairingScalar ζ g h : k) =
          ((l⁻¹ : kˣ) : k) * ζ.1.2 h h := by
  constructor
  · rintro ⟨-, hF, m, mf, ε, εf, N, T, hm, hmf, hε, hεf, hμ, hN, hNT, hX⟩
    rw [Φ.map_id, id_tensorHom_id, Category.id_comp, Category.comp_id] at hmf
    rw [Φ.map_id, Category.id_comp] at hεf
    rw [Φ.map_id, Category.id_comp, Category.comp_id] at hNT
    rw [hmf, hεf] at hμ
    refine twisted_sums_of_loops Φ h1 hm hε.2 hμ.1 hN hNT.symm fun X => ?_
    obtain ⟨Ω, e, hΩ, he, hl, hli⟩ := hX X
    rw [Φ.map_id, id_whiskerRight, Category.id_comp] at he
    exact ⟨Ω, e, hΩ, he, hl, hli⟩
  · rintro ⟨c, rfl, hp, hm⟩
    exact isModularIntegral_nondegenerate Φ h1 hι hC hnd c l hp hm

end Integral

end VecG

end TensorCat
