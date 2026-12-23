import Canon.Lemmas.MainEquivalence.Chart.WeightZero

/-!
# The weights of vertical derivations of induced torsors

Let a torsor of a reductive group be induced from a torsor of a maximal torus, and let the
multiplicative group act on it through a cocharacter. The weights of the vertical derivations other
than zero are the values of the cocharacter on roots.

## Main results

* `SatakeTheory.CoarseFunctor.weightDerivations_eq_bot`
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra
open LanglandsSpectral (HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H B : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing B] [Algebra k B]
  {T : AffineTorsor k H B} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **The weights of vertical derivations** of a torsor induced from a torus come from roots. -/
theorem weightDerivations_eq_bot (hG : IsReductive k H) (P : BorelTorus k H Λ)
    {F : AffineTorsor k (AddMonoidAlgebra k Λ) B} (r : HomAlong P.torus (AlgHom.id k B) T F)
    {ν : Λ →+ ℤ} {e : Module.End k T} (he : e ∈ verticalDerivations T)
    (her : ∀ a χ, F.coaction.coact (r.toAlgHom a) = r.toAlgHom a ⊗ₜ .single χ 1 →
      r.toAlgHom (e a) = (ν χ : k) • r.toAlgHom a) {m : ℤ} (hm₀ : m ≠ 0)
    (hm : ∀ α ∈ P.roots, m + ν α ≠ 0) : weightDerivations T e m = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun η hη ↦ ?_
  obtain ⟨n, b, d, χ, hd, hπ, hχ⟩ := exists_adjointMatrix_torus hG P
  obtain ⟨v, hv⟩ := (adjointDerivation T hd).surjective ⟨η, hη.1⟩
  obtain rfl : (adjointDerivation T hd v).1 = η := congrArg Subtype.val hv
  have he' : IsTorsorDerivation (AffineTorsor.Hom.id T) 0 e := he
  have hev : he'.mapRows v = (m : k) • v := (adjointDerivation T hd).injective <| Subtype.ext <| by
    rw [adjointDerivation_mapRows, map_smul]
    exact LinearMap.ext hη.2
  have hl (j : Fin n) : r.toAlgHom ((v : Fin n → T) j) = 0 := by
    have h₁ := her ((v : Fin n → T) j) (-χ j) <| by
      rw [r.coact_apply, (mem_equivariantRows _ _).1 v.2 j, map_sum, Finset.sum_eq_single j]
      · simp [LanglandsSpectral.map_antipode, hπ, AddMonoidAlgebra.antipode_single]
      · intro i _ hi
        simp [LanglandsSpectral.map_antipode, hπ, hi.symm]
      · simp
    rw [show e ((v : Fin n → T) j) = (m : k) • (v : Fin n → T) j from
      congrFun (congrArg Subtype.val hev) j, map_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero,
      ← Int.cast_sub, Int.cast_eq_zero, map_neg, sub_neg_eq_add] at h₁
    refine h₁.resolve_left ?_
    obtain h | ⟨h, -⟩ := hχ j
    · exact hm _ h
    · simpa [h] using hm₀
  have h (z : T ⊗[k] H) : r.toAlgHom (formPairing (formOfRow b (v : Fin n → T)) z) = 0 := by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | tmul x f => simp [formOfRow_apply, hl]
  have h₁ : r.toAlgHom.toLinearMap ∘ₗ (adjointDerivation T hd v).1 = 0 :=
    LinearMap.ext fun a ↦ (congrArg r.toAlgHom (adjointDerivation_apply hd v a)).trans (h _)
  refine LinearMap.ext fun a ↦ r.injective_shearHom ?_
  rw [r.shearHom_apply, ← hη.1.isEquivariant.apply, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp, h₁, LinearMap.rTensor_zero, LinearMap.zero_apply,
    LinearMap.zero_apply, map_zero]

end SatakeTheory.CoarseFunctor
