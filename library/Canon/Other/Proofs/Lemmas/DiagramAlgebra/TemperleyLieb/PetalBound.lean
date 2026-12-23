import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.LoopValue
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalCount

/-!
# A lower bound from a pairing of rows of petals

A space with vectors for the morphisms into rows of petals and functionals for the morphisms out of
them, paired by the closure trace through the bands, has at least the dimension of the sum of the
vacuum multiplicities of the colourings: behind the idempotents the bands separate the colourings,
and each colouring pairs with the rank of its multiplicity.

## Main results

* `Canon.TL.sum_petalMultiplicity_le_finrank`
* `Canon.TL.sum_petalMultiplicity_le_finrank_of_isPrimitiveRoot`
-/

noncomputable section

universe u

namespace Canon.TL

open CategoryTheory CategoryTheory.Idempotents Module Polynomial
open PlanarMatching (petalSize)

variable {K : Type u} [Field K] {δ : K} {k g : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
  [Module.Finite K V]

/-- Vectors and functionals on rows of petals paired by the closure trace through the bands bound
the dimension below by the sum of the vacuum multiplicities. -/
theorem sum_petalMultiplicity_le_finrank
    (hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Chebyshev.S K j).eval δ ≠ 0)
    (h0 : (Chebyshev.S K (k + 1 : ℕ)).eval δ = 0) (hk : 1 ≤ k)
    (hG : ∀ n ≤ 2 * k, IsUnit (gramMatrix δ n).det) {ι : Type*} [Fintype ι] (a : ι → Fin g → ℕ)
    (ha : ∀ i j, a i j ≤ k) (hinj : Function.Injective a)
    (v : ∀ i, (TLCat.of δ 0 ⟶ TLCat.of δ (petalSize (a i))) →ₗ[K] V)
    (φ : ∀ i, (TLCat.of δ (petalSize (a i)) ⟶ TLCat.of δ 0) → Dual K V)
    (h : ∀ i j x y, φ j y (v i x) = closureTrace (x ≫ petalBand δ (a i) (a j) ≫ y)) :
    ∑ i, petalMultiplicity k (a i) 0 ≤ finrank K V := by
  classical
  let P : ℕ → Karoubi (TLCat δ) := fun j =>
    if hj : j ≤ k + 1 then idempotentObj (jonesWenzl δ j)
      (isJonesWenzl_jonesWenzl_of_le hu hj).isIdempotentElem
    else (toKaroubi (TLCat δ)).obj (TLCat.of δ 0)
  have hP : ∀ (j : ℕ) (hj : j ≤ k + 1), P j = idempotentObj (jonesWenzl δ j)
      (isJonesWenzl_jonesWenzl_of_le hu hj).isIdempotentElem := fun j hj => dif_pos hj
  have hP0 : P 0 = (toKaroubi (TLCat δ)).obj (TLCat.of δ 0) := (hP 0 (by omega)).trans rfl
  choose x hx using fun i => exists_linearIndependent_closureTrace (petalIdem δ (a i))
    (petalIdem_comp_self hu (ha i))
  have hcard : ∀ i, finrank K ((imageFunctor δ).obj ((toKaroubi (TLCat δ)).obj (TLCat.of δ 0)) ⟶
      (imageFunctor δ).obj ⟨TLCat.of δ (petalSize (a i)), petalIdem δ (a i),
        petalIdem_comp_self hu (ha i)⟩) = petalMultiplicity k (a i) 0 := fun i => by
    rw [← hP0]
    exact finrank_hom_petalIdem hu h0 hP hk (ha i) (Nat.zero_le k)
  let w : (Σ i, Fin (finrank K ((imageFunctor δ).obj ((toKaroubi (TLCat δ)).obj (TLCat.of δ 0)) ⟶
      (imageFunctor δ).obj ⟨TLCat.of δ (petalSize (a i)), petalIdem δ (a i),
        petalIdem_comp_self hu (ha i)⟩))) → V := fun z =>
    v z.1 (x z.1 z.2 ≫ petalIdem δ (a z.1))
  suffices hw : LinearIndependent K w by
    have := hw.fintype_card_le_finrank
    simpa only [Fintype.card_sigma, Fintype.card_fin, hcard] using this
  have hpair : ∀ i j y l, φ j (petalIdem δ (a j) ≫ y) (v i (x i l ≫ petalIdem δ (a i))) =
      closureTrace (x i l ≫ (petalIdem δ (a i) ≫ petalBand δ (a i) (a j) ≫ petalIdem δ (a j)) ≫
        y) := fun i j y l => by
    rw [h]
    simp only [Category.assoc]
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  rintro ⟨j, l₀⟩
  set cj := ∏ s, (closureTrace (jonesWenzl δ (a j s)).asHom)⁻¹ with hcj
  have hne : cj ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => inv_ne_zero fun e => by
    have := closureTrace_jonesWenzl_mul_gramMatrix_inv
      (isJonesWenzl_jonesWenzl_of_le hu (show a j s ≤ k + 1 by have := ha j s; omega))
      (hG _ (by have := ha j s; omega))
    rw [e, zero_mul] at this
    exact zero_ne_one this
  refine (mul_eq_zero.1 ?_).resolve_left hne
  refine Fintype.linearIndependent_iff.1 (hx j) (fun l => cj * c ⟨j, l⟩) (funext fun y => ?_) l₀
  have h1 := congrArg (φ j (petalIdem δ (a j) ≫ y)) hc
  rw [map_sum, map_zero, Fintype.sum_sigma, Finset.sum_eq_single j] at h1
  · simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans h1
    rw [map_smul, hpair, petalIdem_comp_petalBand_comp hu (ha j) (ha j) hG, dif_pos rfl,
      eqToHom_refl, Category.comp_id, Linear.smul_comp, Linear.comp_smul, map_smul, smul_eq_mul,
      smul_eq_mul, hcj]
    ring
  · exact fun i _ hij => Finset.sum_eq_zero fun l _ => by
      rw [map_smul, hpair, petalIdem_comp_petalBand_comp hu (ha i) (ha j) hG,
        dif_neg fun e => hij (hinj e), Limits.zero_comp, Limits.comp_zero, map_zero, smul_zero]
  · exact fun hj => absurd (Finset.mem_univ j) hj

/-- At a loop value `q + q⁻¹` with `q ^ 2` a primitive root of order `r`, such a pairing over
colourings below `m ≤ r - 1` bounds the dimension below by their vacuum multiplicities at level
`r - 2`. -/
theorem sum_petalMultiplicity_le_finrank_of_isPrimitiveRoot [CharZero K] {r m : ℕ} (hr : 3 ≤ r)
    (hmr : m < r) {q : Kˣ} (hq : IsPrimitiveRoot ((q : K) ^ 2) r)
    (hδ : δ = (q : K) + ((q⁻¹ : Kˣ) : K))
    (v : ∀ a : Fin g → Fin m,
      (TLCat.of δ 0 ⟶ TLCat.of δ (petalSize fun j => (a j : ℕ))) →ₗ[K] V)
    (φ : ∀ a : Fin g → Fin m,
      (TLCat.of δ (petalSize fun j => (a j : ℕ)) ⟶ TLCat.of δ 0) → Dual K V)
    (h : ∀ a b x y, φ b y (v a x) =
      closureTrace (x ≫ petalBand δ (fun j => (a j : ℕ)) (fun j => (b j : ℕ)) ≫ y)) :
    ∑ a : Fin g → Fin m, petalMultiplicity (r - 2) (fun j => (a j : ℕ)) 0 ≤ finrank K V := by
  refine sum_petalMultiplicity_le_finrank (k := r - 2) (fun j _ hj => ?_) ?_ (by omega)
    (fun n hn => isUnit_det_gramMatrix_of_isPrimitiveRoot_sq (by omega) hq hδ (by omega))
    (fun a j => (a j : ℕ)) (fun a j => by have := (a j).isLt; omega)
    (fun a b e => funext fun j => Fin.ext (congrFun e j)) v φ h
  · rw [hδ]
    exact chebyshevS_ne_zero_of_isPrimitiveRoot_sq hq (by omega)
  · rw [hδ, show r - 2 + 1 = r - 1 by omega]
    exact chebyshevS_eq_zero_of_isPrimitiveRoot_sq (by omega) hq

end Canon.TL

end
