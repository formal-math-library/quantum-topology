/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.KoszulForms
import Canon.Lemmas.OblomkovRozansky.KoszulQuotient
import Canon.Lemmas.OblomkovRozansky.Markov.ThinSpace
import Canon.Lemmas.RingTheory.MvPolynomial.Triangular
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The wedge with the coordinates of the fibres of the thin space

Multiplication by `∑_c w_c θ_c` on `θ^A ⊗ V`, with `w_c` the coordinates of the fibres of the
column section over the thin space, is up to signs the contraction on the complementary monomials.
The coordinates are the variables of a polynomial ring, so it is exact, but for the constants in
top degree.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.wedgeWith r`: multiplication by `∑_c r_c θ_c`.

## Main results

* `OblomkovRozansky.Markov.exists_rowWedge_eq`: exactness.
-/

noncomputable section

open MvPolynomial MatrixFactorization MatrixFactorization.BorelSpace
open MatrixFactorization.KoszulForms (contraction insertSign)

namespace OblomkovRozansky.Markov

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Multiplication by `∑_c r_c θ_c`, on the coefficients of the monomials. -/
def wedgeWith (r : Fin n → ℂ) (g : Finset (Fin n) → V) (A : Finset (Fin n)) : V :=
  ∑ c ∈ A, insertSign c (A.erase c) • r c • g (A.erase c)

theorem wedgeWith_smul (r : Fin n → ℂ) (a : ℂ) (g : Finset (Fin n) → V) (A : Finset (Fin n)) :
    wedgeWith r (a • g) A = a • wedgeWith r g A := by
  simp only [wedgeWith, Finset.smul_sum, Pi.smul_apply]
  exact Finset.sum_congr rfl fun c _ => by
    rw [smul_comm (r c) a, smul_comm (insertSign c _) a]

theorem wedgeWith_sub (r : Fin n → ℂ) (g g' : Finset (Fin n) → V) (A : Finset (Fin n)) :
    wedgeWith r (g - g') A = wedgeWith r g A - wedgeWith r g' A := by
  simp only [wedgeWith, ← Finset.sum_sub_distrib, Pi.sub_apply, smul_sub]

/-- Where all the coefficients vanish there is no value. -/
theorem wedgeWith_eq_zero (r : Fin n → ℂ) {g : Finset (Fin n) → V} {A : Finset (Fin n)}
    (h : ∀ c ∈ A, r c = 0 ∨ g (A.erase c) = 0) : wedgeWith r g A = 0 :=
  Finset.sum_eq_zero fun c hc => by rcases h c hc with h | h <;> simp [h]

/-- The sign of passing to the complementary monomials. -/
def complementSign (C : Finset (Fin n)) : ℤ :=
  ∏ c ∈ C, (-1) ^ (c : ℕ)

theorem complementSign_mul_self (C : Finset (Fin n)) :
    complementSign C * complementSign C = 1 := by
  rw [complementSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun c _ => by rw [← mul_pow]; simp

theorem insertSign_mul_complement (a : Fin n) (B : Finset (Fin n)) :
    insertSign a B * insertSign a (Bᶜ.erase a) = (-1) ^ (a : ℕ) := by
  rw [KoszulForms.insertSign, KoszulForms.insertSign, ← pow_add,
    ← Finset.card_union_of_disjoint]
  · congr 1
    rw [← Fin.card_Iio a]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_compl,
      Finset.mem_Iio]
    refine ⟨fun h => h.elim (·.2) (·.2), fun h => ?_⟩
    by_cases hx : x ∈ B
    exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨⟨h.ne, hx⟩, h⟩]
  · exact Finset.disjoint_filter_filter
      (disjoint_compl_right.mono_right (Finset.erase_subset a Bᶜ))

/-- The wedge is the contraction on the complements. -/
theorem wedgeWith_compl (r : Fin n → ℂ) (g : Finset (Fin n) → V) (B : Finset (Fin n)) :
    wedgeWith r g Bᶜ = complementSign B •
      contraction r Finset.univ (fun C => complementSign C • g Cᶜ) B := by
  rw [KoszulForms.contraction_apply, Finset.smul_sum, wedgeWith, Finset.compl_eq_univ_sdiff]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haB : a ∉ B := (Finset.mem_sdiff.1 ha).2
  rw [← Finset.compl_eq_univ_sdiff, Finset.compl_insert, smul_comm (r a) (complementSign _),
    smul_smul, smul_smul]
  congr 1
  rw [show complementSign (insert a B) = (-1) ^ (a : ℕ) * complementSign B from
    Finset.prod_insert haB, ← insertSign_mul_complement a B]
  linear_combination -insertSign a (Bᶜ.erase a) * complementSign B * complementSign B *
    KoszulForms.insertSign_mul_self a B - insertSign a (Bᶜ.erase a) * complementSign_mul_self B

/-- The Koszul complex of the variables is exact, but for the constants. -/
theorem exists_variableContraction_eq {R : Type*} [CommRing R] {j : ℕ}
    {q : Finset (Fin n) → MvPolynomial (Fin n) R}
    (hq : ∀ B, B.card ≠ j → q B = 0) (hq0 : j = 0 → constantCoeff (q ∅) = 0)
    (hdq : contraction (fun c => (MvPolynomial.X c : MvPolynomial (Fin n) R)) Finset.univ q = 0) :
    ∃ y, (∀ B, B.card ≠ j + 1 → y B = 0) ∧
      contraction (fun c => (MvPolynomial.X c : MvPolynomial (Fin n) R)) Finset.univ y = q := by
  set row : Fin n → MvPolynomial (Fin n) R := fun c => MvPolynomial.X c
  set l := List.finRange n
  have hl : l.toFinset = Finset.univ := List.toFinset_finRange n
  have hsupp : KoszulForms.IsSupported l.toFinset j q := fun B hB =>
    hq B fun hc => hB ⟨hl ▸ Finset.subset_univ B, hc⟩
  rcases eq_or_ne j 0 with rfl | hj
  · have hmem : q ∅ ∈ Ideal.ofList (l.map row) • (⊤ : Submodule (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) := by
      rw [smul_eq_mul, Ideal.mul_top, Ideal.ofList]
      rw [show {r | r ∈ l.map row} = MvPolynomial.X '' Set.univ by ext; simp [row, l]]
      refine mem_ideal_span_X_image.2 fun d hd => ?_
      by_contra hne
      rw [show d = 0 from Finsupp.ext fun i => by
        by_contra hi
        exact hne ⟨i, Set.mem_univ i, hi⟩] at hd
      exact mem_support_iff.1 hd (hq0 rfl)
    obtain ⟨y, hy, e⟩ := KoszulForms.exists_eq_contraction_empty row l hmem
    rw [hl] at hy e hsupp
    refine ⟨y, fun B hB => hy.eq_zero fun _ => hB, funext fun B => ?_⟩
    by_cases hB : B = ∅
    · rw [hB, e]
    · rw [(hy.contraction row).eq_zero fun _ h => hB (Finset.card_eq_zero.1 h),
        hsupp.eq_zero fun _ h => hB (Finset.card_eq_zero.1 h)]
  · have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) R) (l.map row) := by
      have h := isWeaklyRegular_ofFn_triangular (R := R) (id : Fin n → Fin n) Function.injective_id
        (fun _ => 0) fun _ => zero_mem _
      rwa [show (fun a : Fin n => MvPolynomial.X (R := R) (id a) - 0) = row from
        funext fun a => sub_zero _, List.ofFn_eq_map] at h
    obtain ⟨y, hy, e⟩ := KoszulForms.exists_contraction_eq row (List.nodup_finRange n) hreg hj hsupp
      (hl.symm ▸ hdq)
    exact ⟨y, fun B hB => hy.eq_zero fun _ => hB, hl ▸ e⟩

theorem thinPolynomial_constantCoeff (p : MvPolynomial (Fin n) (thinRing n)) (z : ThinPoint n) :
    (thinPolynomial n p).1 (liftPoint z 0) = (constantCoeff p).1 z := by
  rw [thinPolynomial_apply, thinPoint_liftPoint, rowDifference_liftPoint, eval₂_zero_apply]
  rfl

theorem thinRingEquiv_symm_apply (a : (columnSection n).ring) :
    thinPolynomial n ((thinRingEquiv n).symm a) = a :=
  (thinRingEquiv n).apply_symm_apply a

/-- **The wedge with the coordinates is exact, but for the constants in top degree.** -/
theorem exists_rowWedge_eq (g : Finset (Fin n) → (columnSection n).Point → V)
    (hg : ∀ A, g A ∈ regularMaps (columnSection n).ring V) {k : ℤ}
    (hsupp : ∀ A, (A.card : ℤ) ≠ k → g A = 0) (hbot : ∀ z, g Finset.univ (liftPoint z 0) = 0)
    (hcyc : ∀ y A, wedgeWith (rowDifference y) (fun A => g A y) A = 0) :
    ∃ h : Finset (Fin n) → (columnSection n).Point → V,
      (∀ A, h A ∈ regularMaps (columnSection n).ring V) ∧
        (∀ A, (A.card : ℤ) + 1 ≠ k → h A = 0) ∧
          ∀ y A, wedgeWith (rowDifference y) (fun A => h A y) A = g A y := by
  classical
  by_cases hk : 0 ≤ k ∧ k ≤ n
  swap
  · refine ⟨0, fun A => zero_mem _, fun A _ => rfl, fun y A => ?_⟩
    have := A.card_le_univ
    rw [Fintype.card_fin] at this
    rw [hsupp A (by omega)]
    exact wedgeWith_eq_zero _ fun c _ => Or.inr rfl
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = n - k := ⟨(n - k).toNat, by omega⟩
  have hcard : ∀ B : Finset (Fin n), (Bᶜ.card : ℤ) = n - B.card := fun B => by
    have := B.card_le_univ
    rw [Finset.card_compl, Fintype.card_fin] at *
    omega
  let b := Module.Free.chooseBasis ℂ V
  choose K hK using fun A => exists_support_of_mem_regularMaps b (hg A)
  choose a ha using fun k A =>
    show ∃ a : (columnSection n).ring,
        (a : (columnSection n).Point → ℂ) = fun y => b.coord k (g A y) from
      ⟨⟨_, regularMaps_complex.1 (linearMap_comp_mem_regularMaps (b.coord k) (hg A))⟩, rfl⟩
  let q : _ → Finset (Fin n) → MvPolynomial (Fin n) (thinRing n) := fun k B =>
    complementSign B • (thinRingEquiv n).symm (a k Bᶜ)
  have hq : ∀ k B y, (thinPolynomial n (q k B)).1 y = b.coord k (complementSign B • g Bᶜ y) :=
    fun k B y => by
      simp only [q, map_zsmul, thinRingEquiv_symm_apply, AddSubgroupClass.coe_zsmul, Pi.smul_apply,
        ha]
  have hev : ∀ (p : Finset (Fin n) → MvPolynomial (Fin n) (thinRing n)) B y,
      (thinPolynomial n (contraction (fun c => (MvPolynomial.X c :
          MvPolynomial (Fin n) (thinRing n))) Finset.univ p B)).1 y =
        contraction (rowDifference y) Finset.univ (fun C => (thinPolynomial n (p C)).1 y) B :=
    fun p B y => by
      simp only [KoszulForms.contraction_apply, map_sum, map_zsmul, smul_eq_mul, map_mul,
        thinPolynomial_X, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
        AddSubgroupClass.coe_zsmul, Pi.smul_apply, Subalgebra.coe_mul, Pi.mul_apply,
        rowCoordinate_apply]
  have hsol := fun i => exists_variableContraction_eq (j := j) (q := q i)
    (fun B hB => by
      have h0 : a i Bᶜ = 0 := Subtype.ext <| by
        rw [ha, hsupp _ (by rw [hcard]; omega)]
        funext y
        simp
      simp only [q, h0, map_zero, smul_zero])
    (fun _ => Subtype.ext <| funext fun z => by
      rw [← thinPolynomial_constantCoeff, hq, Finset.compl_empty, hbot, smul_zero, map_zero]
      rfl)
    (funext fun B => thinPolynomial_injective <| Subtype.ext <| funext fun y => by
      rw [hev, Pi.zero_apply, map_zero]
      simp only [hq, ← KoszulAugmentation.map_contraction]
      have h := hcyc y Bᶜ
      rw [wedgeWith_compl] at h
      have h' := congrArg (complementSign B • ·) h
      simp only [smul_smul, complementSign_mul_self, one_smul, smul_zero] at h'
      rw [h', map_zero]
      rfl)
  choose Y hY hY' using hsol
  let K₀ := Finset.univ.biUnion K
  refine ⟨fun A => complementSign Aᶜ • ∑ i ∈ K₀, fun y => (thinPolynomial n (Y i Aᶜ)).1 y • b i,
    fun A => zsmul_mem (Submodule.sum_mem _ fun i _ =>
      smul_vec_mem_regularMaps (thinPolynomial n (Y i Aᶜ)).2 _) _,
    fun A hA => ?_, fun y A => b.ext_elem fun i => ?_⟩
  · dsimp only
    rw [Finset.sum_eq_zero fun i _ => ?_, smul_zero]
    rw [hY i Aᶜ (by
      intro h
      have := hcard A
      omega)]
    funext y
    simp
  · rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply]
    obtain ⟨B, rfl⟩ : ∃ B, Bᶜ = A := ⟨Aᶜ, compl_compl A⟩
    rw [wedgeWith_compl, map_zsmul, KoszulAugmentation.map_contraction]
    have hcoord : ∀ C, b.coord i (complementSign C • (complementSign Cᶜᶜ •
        ∑ l ∈ K₀, fun y => (thinPolynomial n (Y l Cᶜᶜ)).1 y • b l) y) =
        if i ∈ K₀ then (thinPolynomial n (Y i C)).1 y else 0 := fun C => by
      rw [compl_compl, Pi.smul_apply, smul_smul, complementSign_mul_self, one_smul]
      simp [Finset.sum_apply, Finsupp.single_apply]
    simp only [hcoord]
    by_cases hi : i ∈ K₀
    · simp only [if_pos hi]
      rw [← hev, hY', hq, map_zsmul, smul_smul, complementSign_mul_self, one_smul]
    · simp only [if_neg hi]
      rw [Module.Basis.coord_apply, ← Module.Basis.coord_apply,
        hK Bᶜ y i fun h => hi (Finset.mem_biUnion.2 ⟨Bᶜ, Finset.mem_univ _, h⟩)]
      simp [KoszulForms.contraction_apply]

end OblomkovRozansky.Markov
