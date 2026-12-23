/-
A second root of unity for a commuting pair, with a regular block.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.MapExists
import Canon.Lemmas.StatementNotions.GenusOne.AuxiliaryOrder
import Canon.Lemmas.StatementNotions.GenusOne.BlockRepresentatives
import Canon.Lemmas.StatementNotions.GenusOne.FixedRegularRoot

/-!
# A second order with a regular block

Let an element `v` of the Weyl group of a reductive group fix a point of the torus and regular
points near it. There is a root of unity of large prime order for which the standing assumption
holds and one block over the point is regular and fixed by `v`.

## Main results

* `StatementNotions.GenusOne.FixesRegular.exists_second_order`
-/

open ChainFactorization ClassicalCharacterVariety Multiplicative QuantumGroup
open FurtherNotions.QuantumGroup.ReductiveDatum ShortProofs

namespace StatementNotions.GenusOne

/-- **The second order**: a root of unity of large prime order, with representatives of the blocks
over the point of the torus of a covering group. One of them is regular and fixed by `v`, and one
is the central character of a character `b` of small defect. -/
theorem FixesRegular.exists_second_order {I : Type} [Fintype I] [DecidableEq I] {Λ M : Type}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M} {f : Λ →+ M}
    (hC : G'.cartan = G.cartan) (hf : Function.Injective f)
    (hroot : ∀ i, f (G.root i) = G'.root i) (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)
    (hG' : ∀ μ : I → ℤ, ∃ x, ∀ i, G'.coroot i x = μ i) {q : ℂˣ} {D : RibbonDatum G ℂ q}
    (hGq : SatisfiesRootOfUnityAssumption G q) (hD : IsFactorisableBraiding D) {N : ℕ} (hN : 0 < N)
    (hM : ∀ y, N • y ∈ f.range) {s : Multiplicative M →* ℂˣ} {v : Λ ≃ₗ[ℤ] Λ}
    (hv : FixesRegular G (s.comp (AddMonoidHom.toMultiplicative f)) v) {W : Subgroup (M ≃ₗ[ℤ] M)}
    (hW : W = Subgroup.closure (Set.range (rootDatum G').reflection)) {v' : M ≃ₗ[ℤ] M}
    (hv' : ∀ x, v' (f x) = f (v x))
    {t : Multiplicative M →* ℂˣ} (hts : ∀ x, (t x ^ 2)⁻¹ = s x) {μ : Λ} (hμ : v μ = μ)
    (hμ0 : ∀ i, 0 ≤ G.coroot i μ)
    (hμs : ∀ β, s (.ofAdd (f ((rootDatum G).root β))) = 1 → (rootDatum G).coroot' β μ ≠ 0) (B : ℕ) :
    ∃ (q' : ℂˣ) (D' : RibbonDatum G ℂ q')
      (Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D' 1),
      (orderOf q').Prime ∧ B < orderOf q' ∧ N.Coprime (orderOf q') ∧
      SatisfiesRootOfUnityAssumption G q' ∧ IsFactorisableBraiding D' ∧ IsFrobeniusMap D' 1 Fr ∧
      ∃ (ι : Type) (_ : Finite ι) (c : ι → Multiplicative M →* ℂˣ), (∀ i, c i ^ orderOf q' = s) ∧
        (∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j) ∧
        (∀ d, d ^ orderOf q' = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d) ∧
        (∀ i, ∀ u ∈ pointStabiliser W s,
          (∀ x, movePoint (v' * u) (c i) (.ofAdd (f x)) = c i (.ofAdd (f x))) →
            ∀ x, c i (.ofAdd (f (v x))) = c i (.ofAdd (f x))) ∧
        (∃ (i : ι) (b : Multiplicative M →* ℂˣ), (∀ x, b x ^ orderOf q' = t x) ∧
          HasSmallDefect G'.cartan q' (orderOf q')
            (fun ν => (b (.ofAdd (Uq.rootSum G'.weightDatum ν)) : ℂ)) ∧
          (∀ x, c i x = (b x ^ 2 * q' ^ G'.twoRhoCoweight x.toAdd)⁻¹) ∧
          ∀ x, c i (.ofAdd (f (v x))) = c i (.ofAdd (f x))) ∧
        ∃ i, pointStabiliser W (c i) = ⊥ ∧ ∀ x, c i (.ofAdd (f (v x))) = c i (.ofAdd (f x)) := by
  obtain ⟨B', hB'⟩ := hv.exists_regular_root hGq
  obtain ⟨q', D', hp, hB, hGq', -, -, hD'⟩ := exists_prime_order hGq hD (B + B' + N)
  have hNq' : N.Coprime (orderOf q') :=
    (hp.coprime_iff_not_dvd.2 fun h => absurd (Nat.le_of_dvd hN h) (by omega)).symm
  obtain ⟨Fr, hFr, -⟩ := exists_isFrobeniusMap_range_le_center_of_bicharacter (D := D') (g := 1)
    hGq'.isFrobeniusOrder (hD'.bicharacter_nsmul_left hGq'.isFrobeniusOrder)
  obtain ⟨ι, hι, c, hc, hinj, hsurj, hfix, hdef, hroots⟩ :=
    hv.exists_representatives hC hf hroot hcoroot hG' hGq' hNq' hM hW hv' hts hμ hμ0 hμs
  obtain ⟨c', hc'v, hc', hreg⟩ := hB' _ hp (by omega)
  obtain ⟨i, g, hg, hi⟩ := hroots c' fun x => hc' _
  refine ⟨q', D', Fr, hp, by omega, hNq', hGq', hD', hFr, ι, hι, c, hc, hinj, hsurj, hfix, hdef, i,
    ?_, ?_⟩
  · rw [hW, pointStabiliser_eq_pointWeylGroup hG', pointWeylGroup, Subgroup.closure_eq_bot_iff]
    rintro _ ⟨β', hβ', rfl⟩
    obtain ⟨e, he⟩ := exists_equiv_forall_root_eq hC hroot hcoroot
    obtain ⟨β, rfl⟩ := e.surjective β'
    obtain ⟨γ, hγ, -⟩ := exists_root_eq_and_coroot'_eq
      (Subgroup.closure_mono (Set.image_subset_range _ _) hg) β
    rw [Set.mem_ofPred_eq, (he β).1, hi, ← hγ] at hβ'
    exact (hreg γ hβ').elim
  · have hu := mul_mem (conj_mem_pointWeylGroup (inv_mem hv.mem) (fun x =>
      (hv.apply_point (v⁻¹ x)).symm.trans (congrArg (fun y => s (.ofAdd (f y)))
        (v.apply_symm_apply x))) (inv_mem hg)) hg
    obtain ⟨u, hu, h1⟩ := exists_covering_forall_apply_eq hC hroot hcoroot hu
    refine hfix i u ((hW ▸ pointStabiliser_eq_pointWeylGroup hG' s).ge hu) fun x => ?_
    obtain ⟨y, rfl⟩ := (v * (v⁻¹ * g⁻¹ * v⁻¹⁻¹ * g)).surjective x
    have h2 : (v' * u).symm (f ((v * (v⁻¹ * g⁻¹ * v⁻¹⁻¹ * g)) y)) = f y :=
      (v' * u).symm_apply_eq.2 ((congrArg v' (h1 y)).trans (hv' _)).symm
    rw [movePoint_apply, toAdd_ofAdd, h2, hi, hi, ← hc'v]
    exact congrArg (fun w : Λ ≃ₗ[ℤ] Λ => c' (.ofAdd (w y)))
      (by group : v * g = g * (v * (v⁻¹ * g⁻¹ * v⁻¹⁻¹ * g)))

end StatementNotions.GenusOne
