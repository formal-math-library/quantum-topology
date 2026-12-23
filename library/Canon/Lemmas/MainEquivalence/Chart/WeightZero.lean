import Canon.Lemmas.MainEquivalence.Chart.Grading
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.AdjointWeights

/-!
# Vertical derivations of weight zero

Let a torsor of a reductive group be induced from a torsor of a maximal torus, and let the
multiplicative group act on it through a regular cocharacter. The vertical derivations that commute
with this action restrict to the torsor of the torus.

## Main results

* `LanglandsSpectral.HomAlong.surjective_toAlgHom`: reductions to closed subgroups are closed.
* `SatakeTheory.CoarseFunctor.exists_restrict`: derivations that restrict to a reduction.
* `SatakeTheory.CoarseFunctor.exists_derivation_torus`: those of weight zero restrict to the torus.
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra
open LanglandsSpectral (HomAlong)

universe u

variable {k H H' B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing B] [Algebra k B] {π : H →ₐc[k] H'} {T : AffineTorsor k H B}

/-- A reduction of a torsor to a closed subgroup is closed in the torsor. -/
theorem LanglandsSpectral.HomAlong.surjective_toAlgHom [Algebra.FiniteType k H]
    {F : AffineTorsor k H' B} (r : HomAlong π (AlgHom.id k B) T F) (hπ : Function.Surjective π) :
    Function.Surjective r.toAlgHom := by
  obtain ⟨n, c, hc, htop⟩ := HopfAlgebra.exists_comatrix_adjoin_eq_top k H
  have htop' : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ π (c p.1 p.2)) = ⊤ := by
    have h := AlgHom.map_adjoin (π : H →ₐ[k] H') (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2)
    rw [htop, Algebra.map_top, (AlgHom.range_eq_top _).2 hπ, ← Set.range_comp] at h
    exact h.symm
  have h : (⊤ : Subalgebra B F) ≤ r.toBaseAlgHom.range := by
    rw [← F.isTorsor.adjoin_entries_eq_top (LanglandsSpectral.isComatrix_comp π hc) htop',
      Algebra.adjoin_le_iff]
    rintro _ ⟨v, hv, j, rfl⟩
    obtain ⟨w, hw⟩ := (r.bijective_mapRows hc).2 ⟨v, hv⟩
    exact ⟨(w : Fin n → T) j, congrFun (congrArg Subtype.val hw) j⟩
  exact fun x ↦ h (x := x) trivial

namespace SatakeTheory.CoarseFunctor

/-- A vertical derivation that preserves the ideal of a reduction restricts to it. -/
theorem exists_restrict {F : AffineTorsor k H' B} {r : HomAlong π (AlgHom.id k B) T F}
    (hr : Function.Surjective r.toAlgHom) {η : Module.End k T} (hη : η ∈ verticalDerivations T)
    (h : ∀ a, r.toAlgHom a = 0 → r.toAlgHom (η a) = 0) :
    ∃ δ ∈ verticalDerivations F, ∀ a, r.toAlgHom (η a) = δ (r.toAlgHom a) := by
  obtain ⟨s, hs⟩ := r.toAlgHom.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hr)
  let δ : Module.End k F := r.toAlgHom.toLinearMap ∘ₗ η ∘ₗ s
  have hδ (a : T) : r.toAlgHom (η a) = δ (r.toAlgHom a) := by
    refine sub_eq_zero.1 ?_
    have := h (a - s (r.toAlgHom a)) (by
      rw [map_sub, sub_eq_zero]; exact (LinearMap.congr_fun hs _).symm)
    rwa [map_sub, map_sub] at this
  refine ⟨δ, ⟨fun a b ↦ ?_, LinearMap.ext fun a ↦ ?_, fun b ↦ ?_⟩, hδ⟩
  · obtain ⟨a, rfl⟩ := hr a
    obtain ⟨b, rfl⟩ := hr b
    rw [← map_mul, ← hδ, ← hδ, ← hδ, hη.leibniz]
    simp
  · obtain ⟨a, rfl⟩ := hr a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hδ, r.coact_apply, r.coact_apply,
      ← hη.isEquivariant.apply]
    induction T.coaction.coact a with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x f => simp [hδ]
  · rw [← AlgHom.id_apply (R := k) b, ← r.map_algebraMap, ← hδ, hη.apply_algebraMap]
    simp

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- A matrix of the adjoint representation that is diagonal on a maximal torus. -/
theorem exists_adjointMatrix_torus (hG : IsReductive k H) (P : BorelTorus k H Λ) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k (PointDerivation k H)) (d : Fin n → Fin n → H)
      (χ : Fin n → Λ), (∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) ∧
        (∀ i j, P.torus (d i j) = if i = j then .single (χ j) 1 else 0) ∧
          ∀ j, χ j ∈ P.roots ∨ χ j = 0 ∧ ∃ l, b j = torusLie P.torus l := by
  classical
  obtain ⟨n, b, χ, -, hb, -⟩ := exists_basis_weightSpace_adjointComodule hG P 0
  refine ⟨n, b, FDComod.coeff (adjointComodule k H) b, χ,
    FDComod.coact_basis (adjointComodule k H) b, fun i j ↦ ?_, fun j ↦ ?_⟩
  · have h := congrArg (FDComod.coordTensor b _ i) (FDComod.mem_weightSpace.1 (hb j))
    rw [FDComod.coact_basis, map_sum] at h
    exact (by simpa [FDComod.coordTensor_basis_tmul] using h : P.torus.toCoalgHom _ = _)
  · have h := mem_weightSpace_adjointComodule_iff.1 (hb j)
    refine or_iff_not_imp_right.2 fun h₀ ↦ ⟨fun h₁ ↦ h₀ ⟨h₁, ?_⟩, fun h₁ ↦ b.ne_zero j ?_⟩
    · obtain ⟨l, hl⟩ := hG.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective
        P.isMaximalTorus fun l ↦ (h l).trans (by rw [h₁, map_zero]; exact zero_smul k _)
      exact ⟨l, hl.symm⟩
    · exact (Submodule.eq_bot_iff _).1 h₁ _ (P.mem_weightSpace_iff_forall_lie.2 h)

/-- **Vertical derivations of weight zero restrict to the torus.** -/
theorem exists_derivation_torus (hG : IsReductive k H) (P : BorelTorus k H Λ)
    {F : AffineTorsor k (AddMonoidAlgebra k Λ) B} (r : HomAlong P.torus (AlgHom.id k B) T F)
    {ν : Λ →+ ℤ} (hν : ∀ α ∈ P.roots, ν α ≠ 0) {e : Module.End k T}
    (he : e ∈ verticalDerivations T)
    (her : ∀ a χ, F.coaction.coact (r.toAlgHom a) = r.toAlgHom a ⊗ₜ .single χ 1 →
      r.toAlgHom (e a) = (ν χ : k) • r.toAlgHom a) {η : Module.End k T}
    (hη : η ∈ weightDerivations T e 0) :
    ∃ δ ∈ verticalDerivations F, ∀ a, r.toAlgHom (η a) = δ (r.toAlgHom a) := by
  obtain ⟨n, b, d, χ, hd, hπ, hχ⟩ := exists_adjointMatrix_torus hG P
  obtain ⟨v, hv⟩ := (adjointDerivation T hd).surjective ⟨η, hη.1⟩
  obtain rfl : (adjointDerivation T hd v).1 = η := congrArg Subtype.val hv
  have he' : IsTorsorDerivation (AffineTorsor.Hom.id T) 0 e := he
  have hev : he'.mapRows v = 0 := (adjointDerivation T hd).injective <| Subtype.ext <| by
    rw [adjointDerivation_mapRows, map_zero]
    exact LinearMap.ext fun a ↦ (hη.2 a).trans (by simp)
  have hl (j : Fin n) : ∃ l : Λ →+ k, ∀ f, PointDerivation.toForm k H (b j) f •
      r.toAlgHom ((v : Fin n → T) j) = characterForm l (P.torus f) •
        r.toAlgHom ((v : Fin n → T) j) := by
    obtain h | ⟨-, l, h⟩ := hχ j
    · have h₁ := her ((v : Fin n → T) j) (-χ j) <| by
        rw [r.coact_apply, (mem_equivariantRows _ _).1 v.2 j, map_sum, Finset.sum_eq_single j]
        · simp [LanglandsSpectral.map_antipode, hπ, AddMonoidAlgebra.antipode_single]
        · intro i _ hi
          simp [LanglandsSpectral.map_antipode, hπ, hi.symm]
        · simp
      rw [show e ((v : Fin n → T) j) = 0 from congrFun (congrArg Subtype.val hev) j, map_zero,
        eq_comm, smul_eq_zero, map_neg, Int.cast_eq_zero, neg_eq_zero] at h₁
      exact ⟨0, fun f ↦ by simp [h₁.resolve_left (hν _ h)]⟩
    · exact ⟨l, fun f ↦ by rw [h, toForm_torusLie]⟩
  choose l hl using hl
  refine exists_restrict (r.surjective_toAlgHom P.torus_surjective) hη.1 fun a ha ↦ ?_
  have h (z : T ⊗[k] H) : r.toAlgHom (formPairing (formOfRow b (v : Fin n → T)) z) =
      formPairing (∑ j, (characterForm (l j)).smulRight (r.toAlgHom ((v : Fin n → T) j)))
        (Algebra.TensorProduct.map r.toAlgHom (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) z) := by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x f => simp [formOfRow_apply, hl]
  rw [adjointDerivation_apply, h, ← r.coact_apply, ha, map_zero, map_zero]

end SatakeTheory.CoarseFunctor
