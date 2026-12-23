/-
The images of the generators of `B_{c,s}` under the braid automorphisms of `w_X` and `w₀`.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.CoidealBar
import Canon.Lemmas.QuantumGroup.KMatrix.DiagramBraid
import Canon.Lemmas.QuantumGroup.SymmetricPair.LongestWord
import Canon.Lemmas.QuantumGroup.LusztigPBW.BraidInverse
import Canon.Lemmas.QuantumGroup.LusztigBridge.Braid

/-!
# `T_(w_X)⁻¹ T_(w₀)⁻¹` on the generators of `B_{c,s}`

Let `τ₀` be a diagram automorphism preserving `X`, commuting with `τ`, with
`T_(w₀) E_j = -F_(τ₀ j) K_(τ₀ j)`, `T_(w₀) F_j = -K_(τ₀ j)⁻¹ E_(τ₀ j)` and commuting with
`T_(w_X)`.  Then `T_(w_X)⁻¹ T_(w₀)⁻¹` carries the generators of `B_{c,s}` to those of the other
side of a quasi-K-matrix, with the indices moved by `φ = τ₀ τ`, up to a torus factor.

## Main results

* `Uq.braidWord_symm_apply`: `T_w⁻¹ = σ T_(reverse w) σ`.
* `Uq.twist_symm_E_F_of_mem`, `Uq.twist_symm_K`, `Uq.twist_symm_F`,
  `Uq.twist_symm_braidImageE`: the values.
-/

namespace QuantumGroup.Uq

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

variable (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- `T_w⁻¹ = σ T_(reverse w) σ`. -/
theorem braidWord_symm_apply (w : List I) (x : Uq k q (RootDatum.rootLattice C)) :
    (braidWord k q hC hq w).symm x =
      sigma k q _ (braidWord k q hC hq w.reverse (sigma k q _ x)) := by
  induction w generalizing x with
  | nil => rw [List.reverse_nil, braidWord_nil, sigma_sigma]; rfl
  | cons i w ih =>
    rw [AlgEquiv.symm_apply_eq, braidWord_cons, List.reverse_cons, braidWord_append,
      braidWord_cons, braidWord_nil]
    have h1 := braid_symm_apply hC hq i x
    have h2 := ih ((braid k q hC hq i).symm x)
    rw [AlgEquiv.symm_apply_eq, h1, sigma_sigma] at h2
    rw [← h2, ← braid_symm_apply, AlgEquiv.apply_symm_apply]

omit [Fintype I] [DecidableEq I] in
/-- If an automorphism sends `E_j`, `F_j`, `K_μ` to `-F_j' K_j'`, `-K_j'⁻¹ E_j'`, `K_(W μ)` for
`j' = π j`, `π² = 1`, on a set of indices where `W α_j = -α_(π j)`, its inverse has the values
`-K_j'⁻¹ F_j'` and `-E_j' K_j'`. -/
theorem symm_E_F_of_values
    {A : Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C)} {Y : Set I}
    {π : I → I}
    {W : (I →₀ ℤ) →+ (I →₀ ℤ)} (hπ : ∀ j ∈ Y, π j ∈ Y ∧ π (π j) = j)
    (hE : ∀ j ∈ Y, A (E k q _ j) = -(F k q _ (π j) * K k q _ (single (π j) 1)))
    (hF : ∀ j ∈ Y, A (F k q _ j) = -(K k q _ (single (π j) (-1)) * E k q _ (π j)))
    (hK : ∀ μ, A (K k q _ μ) = K k q _ (W μ)) (hW : ∀ j ∈ Y, W (single j 1) = -single (π j) 1)
    {j : I} (hj : j ∈ Y) :
    A.symm (E k q _ j) = -(K k q _ (single (π j) (-1)) * F k q _ (π j)) ∧
      A.symm (F k q _ j) = -(E k q _ (π j) * K k q _ (single (π j) 1)) := by
  obtain ⟨h1, h2⟩ := hπ j hj
  have hW' : W (single (π j) (-1)) = single j 1 := by
    rw [single_neg, map_neg, hW _ h1, neg_neg, h2]
  have hW'' : W (single (π j) 1) = single j (-1) := by rw [hW _ h1, h2, single_neg]
  constructor <;> rw [AlgEquiv.symm_apply_eq, map_neg, map_mul, hK]
  · rw [hW', hF _ h1, h2, mul_neg, neg_neg, ← mul_assoc, K_mul_K, ← single_add, add_neg_cancel,
      single_zero, K_zero, one_mul]
  · rw [hW'', hE _ h1, h2, neg_mul, neg_neg, mul_assoc, K_mul_K, ← single_add, add_neg_cancel,
      single_zero, K_zero, mul_one]

omit [Fintype I] [DecidableEq I] in
/-- `K E K` as a multiple of `E K²`. -/
theorem K_mul_E_mul_K (i : I) (n : ℤ) :
    K k q (RootDatum.rootLattice C) (single i n) * (E k q _ i * K k q _ (single i n)) =
      ((q ^ (n * (RootDatum.rootLattice C).pairing i (single i 1)) : kˣ) : k) •
        (E k q _ i * K k q _ (single i n + single i n)) := by
  rw [← mul_assoc, K_mul_E, smul_mul_assoc, mul_assoc, K_mul_K,
    show (single i n : I →₀ ℤ) = n • single i 1 by rw [smul_single, smul_eq_mul, mul_one],
    map_zsmul, smul_eq_mul]

omit [Fintype I] [DecidableEq I] in
/-- `K F` as a multiple of `F K`. -/
theorem K_single_mul_F' (i : I) (n : ℤ) :
    K k q (RootDatum.rootLattice C) (single i n) * F k q _ i =
      ((q ^ (-(n * (RootDatum.rootLattice C).pairing i (single i 1))) : kˣ) : k) •
        (F k q _ i * K k q _ (single i n)) := by
  rw [K_mul_F, show (single i n : I →₀ ℤ) = n • single i 1 by
    rw [smul_single, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul]

omit [Fintype I] [DecidableEq I] in
/-- A permutation of the simple roots commutes with negation. -/
theorem mapDomain_neg_eq (f : I → I) (ν : I →₀ ℤ) :
    (-ν).mapDomain f = -ν.mapDomain f :=
  map_neg (mapDomain.addMonoidHom (M := ℤ) f) ν

section Values

variable {X : Set I} {τ τ₀ : Equiv.Perm I} {w w₀ : List I} {σ' : RatFunc ℚ →+* k}
  (hσ' : σ' RatFunc.X = q) (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
  (hinv : Function.Involutive τ₀)
  (hX : ∀ i, τ₀ i ∈ X ↔ i ∈ X) (hcomm : ∀ i, τ₀ (τ i) = τ (τ₀ i))
  (hneg : ∀ i, C.wordProd w₀ (single i 1) = -single (τ₀ i) 1)
  (hE : ∀ j, braidWord k q hC hq w₀ (E k q (RootDatum.rootLattice C) j) =
    -(F k q (RootDatum.rootLattice C) (τ₀ j) *
      K k q (RootDatum.rootLattice C) (single (τ₀ j) 1)))
  (hF : ∀ j, braidWord k q hC hq w₀ (F k q (RootDatum.rootLattice C) j) =
    -(K k q (RootDatum.rootLattice C) (single (τ₀ j) (-1)) *
      E k q (RootDatum.rootLattice C) (τ₀ j)))

omit [Fintype I] [DecidableEq I] in
include hneg in
/-- `w₀ μ = -τ₀ μ`. -/
theorem wordProd_longest_apply (μ : I →₀ ℤ) :
    C.wordProd w₀ μ = -μ.mapDomain τ₀ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, mapDomain_add, neg_add]
  | single i n =>
    rw [show (single i n : I →₀ ℤ) = n • single i 1 by rw [smul_single, smul_eq_mul, mul_one],
      map_zsmul, hneg, smul_single, smul_eq_mul, mul_one, mapDomain_single, smul_neg,
      smul_single, smul_eq_mul, mul_one]

include hadm hw hneg hinv in
/-- The torus under `T_(w_X)⁻¹ T_(w₀)⁻¹`: `K_μ ↦ K_(Θ φ μ)`. -/
theorem twist_symm_K (μ : I →₀ ℤ) :
    (braidWord k q hC hq w).symm ((braidWord k q hC hq w₀).symm (K k q _ μ)) =
      K k q _ (C.thetaWord τ w (μ.mapDomain (τ₀.trans τ))) := by
  have h0 : (braidWord k q hC hq w₀).symm (K k q _ μ) = K k q _ (-μ.mapDomain τ₀) := by
    rw [AlgEquiv.symm_apply_eq, braidWord_K, wordProd_longest_apply hneg, mapDomain_neg_eq,
      neg_neg, ← mapDomain_comp, hinv.comp_self, mapDomain_id]
  rw [h0, AlgEquiv.symm_apply_eq, braidWord_K, C.thetaWord_apply, Equiv.coe_trans,
    ← mapDomain_comp, ← Function.comp_assoc, hadm.involutive.comp_self, Function.id_comp,
    map_neg, hw.wordProd_wordProd]

include hσ' hadm hw hinv hneg hE hF in
/-- The generators of `X` under `T_(w_X)⁻¹ T_(w₀)⁻¹`. -/
theorem twist_symm_E_F_of_mem (hX : ∀ i, τ₀ i ∈ X ↔ i ∈ X) {j : I} (hj : j ∈ X) :
    (braidWord k q hC hq w).symm ((braidWord k q hC hq w₀).symm (E k q _ j)) =
        ((q ^ (RootDatum.rootLattice C).pairing (τ (τ₀ j)) (single (τ (τ₀ j)) 1) : kˣ) : k) •
          (E k q _ (τ (τ₀ j)) * K k q _ (single (τ (τ₀ j)) 1 + single (τ (τ₀ j)) 1)) ∧
      (braidWord k q hC hq w).symm ((braidWord k q hC hq w₀).symm (F k q _ j)) =
        ((q ^ (RootDatum.rootLattice C).pairing (τ (τ₀ j)) (single (τ (τ₀ j)) 1) : kˣ) : k) •
          (F k q _ (τ (τ₀ j)) * K k q _ (single (τ (τ₀ j)) (-1) + single (τ (τ₀ j)) (-1))) := by
  have h0 := symm_E_F_of_values (A := braidWord k q hC hq w₀) (Y := Set.univ) (π := τ₀)
    (W := C.wordProd w₀)
    (fun j _ => ⟨trivial, hinv j⟩) (fun j _ => hE j) (fun j _ => hF j)
    (braidWord_K hC hq w₀) (fun j _ => hneg j) (Set.mem_univ j)
  have h1 := symm_E_F_of_values (A := braidWord k q hC hq w) (Y := X) (π := τ) (W := C.wordProd w)
    (fun j hj => ⟨(hadm.apply_mem_iff j).2 hj, hadm.involutive j⟩)
    (fun j hj => braidWord_E_of_mem hσ' hC hq hadm hw hj)
    (fun j hj => braidWord_F_of_mem hσ' hC hq hadm hw hj)
    (braidWord_K hC hq w) (fun j hj => hadm.wordProd_single w hw j hj) ((hX j).2 hj)
  have hKt : ∀ n : ℤ, (braidWord k q hC hq w).symm (K k q _ (single (τ₀ j) n)) =
      K k q _ (single (τ (τ₀ j)) (-n)) :=
    fun n => by
      rw [AlgEquiv.symm_apply_eq, braidWord_K,
        show (single (τ (τ₀ j)) (-n) : I →₀ ℤ) = (-n) • single (τ (τ₀ j)) 1 by
          rw [smul_single, smul_eq_mul, mul_one],
        map_zsmul, hadm.wordProd_single w hw _ ((hadm.apply_mem_iff _).2 ((hX j).2 hj)),
        hadm.involutive, smul_neg, neg_smul, neg_neg, smul_single, smul_eq_mul, mul_one]
  constructor
  · rw [h0.1, map_neg, map_mul, h1.2, hKt, neg_neg, mul_neg, neg_neg, K_mul_E_mul_K, one_mul]
  · rw [h0.2, map_neg, map_mul, h1.1, hKt, neg_mul, neg_neg, K_single_mul_F', smul_mul_assoc,
      mul_assoc, K_mul_K, neg_one_mul, neg_neg]

include hadm hneg hE hF hinv in
/-- `F_i` under `T_(w_X)⁻¹ T_(w₀)⁻¹`, with `Y_m` for `m = φ i`. -/
theorem twist_symm_F (hw : C.IsLongestWordIn X w) (i : I) :
    (braidWord k q hC hq w).symm ((braidWord k q hC hq w₀).symm (F k q _ i)) =
      -(coidealBarRoot k q C τ w (τ (τ₀ i)) *
        K k q _ (-C.thetaWord τ w (single (τ (τ₀ i)) 1))) := by
  have h0 := symm_E_F_of_values (A := braidWord k q hC hq w₀) (Y := Set.univ) (π := τ₀)
    (W := C.wordProd w₀)
    (fun j _ => ⟨trivial, hinv j⟩) (fun j _ => hE j) (fun j _ => hF j)
    (braidWord_K hC hq w₀) (fun j _ => hneg j) (Set.mem_univ i)
  have hY : (braidWord k q hC hq w).symm (E k q _ (τ₀ i)) =
      coidealBarRoot k q C τ w (τ (τ₀ i)) := by
    rw [braidWord_symm_apply, sigma_E, coidealBarRoot, hadm.involutive,
      braidImageE_eq_braidWord hC hq]
  have hK' : (braidWord k q hC hq w).symm (K k q _ (single (τ₀ i) 1)) =
      K k q _ (-C.thetaWord τ w (single (τ (τ₀ i)) 1)) := by
    rw [AlgEquiv.symm_apply_eq, braidWord_K, C.thetaWord_apply, neg_neg, mapDomain_single,
      hadm.involutive, hw.wordProd_wordProd]
  rw [h0.2, map_neg, map_mul, hY, hK']

include hinv hneg hE hF hcomm in
/-- `T_(w_X) E_(τ i)` under `T_(w_X)⁻¹ T_(w₀)⁻¹`. -/
theorem twist_symm_braidImageE
    (h : ∀ x, braidWord k q hC hq w₀ (braidWord k q hC hq w x) =
      braidWord k q hC hq w (braidWord k q hC hq w₀ x))
    (i : I) :
    (braidWord k q hC hq w).symm ((braidWord k q hC hq w₀).symm (braidImageE k q C w (τ i))) =
      -(K k q _ (single (τ (τ₀ i)) (-1)) * F k q _ (τ (τ₀ i))) := by
  have h0 := symm_E_F_of_values (A := braidWord k q hC hq w₀) (Y := Set.univ) (π := τ₀)
    (W := C.wordProd w₀)
    (fun j _ => ⟨trivial, hinv j⟩) (fun j _ => hE j) (fun j _ => hF j)
    (braidWord_K hC hq w₀) (fun j _ => hneg j) (Set.mem_univ (τ i))
  rw [← hcomm, AlgEquiv.symm_apply_eq, AlgEquiv.symm_apply_eq, h, ← h0.1,
    AlgEquiv.apply_symm_apply, braidImageE_eq_braidWord hC hq]

end Values

end QuantumGroup.Uq
