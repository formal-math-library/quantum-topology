import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Halves
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Nondegenerate
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The quasi-R-matrix on a pair of weight representations

Over a field in which the parameter is no root of unity the canonical elements of the pairing,
reversed in the first leg and scaled degree by degree, act on a tensor product of two weight
representations by an operator that intertwines the coproduct with its conjugate by the Cartan
part. It is the value of every canonical series.

## Main definitions

* `Canon.WeightRepresentation.quasiPart`: the part of one degree.
* `Canon.WeightRepresentation.quasiOperator`: the sum of the parts.

## Main results

* `Canon.WeightRepresentation.quasiOperator_mul_E`, `quasiOperator_mul_F`: the intertwining.
* `Canon.CartanDatum.IsCanonicalSeries.quasiOperator_eq`: its expansion by a canonical series.
-/

noncomputable section

open Finsupp TensorProduct

namespace Canon

open RootDatum.TriangularModel

universe u v w

variable {I : Type w} {D : CartanDatum I} {K : Type u} [Field K] {q : Kˣ}

namespace CartanDatum

variable (D q) in
/-- The scalar of degree `β` of the series. -/
def degreeScalar (β : I →₀ ℤ) : K :=
  (β.prod fun i n => (((q ^ D.d i : Kˣ) : K) - ((q ^ D.d i : Kˣ)⁻¹ : Kˣ)) ^ n) *
    ((q ^ D.seriesExponent β : Kˣ) : K)

/-- The exponent grows by the form with the degree. -/
lemma seriesExponent_add_single (β : I →₀ ℤ) (i : I) :
    D.seriesExponent (β + single i 1) = D.seriesExponent β + D.form (single i 1) β := by
  have e : D.form (β + single i 1) (β + single i 1) -
      2 * (β + single i 1).sum (fun j n => (D.d j : ℤ) * n) =
      (D.form β β - 2 * β.sum fun j n => (D.d j : ℤ) * n) + 2 * D.form (single i 1) β := by
    rw [Finsupp.sum_add_index' (fun j => mul_zero _) (fun j m n => mul_add _ m n),
      Finsupp.sum_single_index (mul_zero _)]
    simp only [map_add, LinearMap.add_apply, form_single, CartanDatum.dot_self, D.form_comm β]
    ring
  rw [seriesExponent, e, Int.add_mul_ediv_left _ _ two_ne_zero, seriesExponent]

/-- The scalar of degree zero is one. -/
lemma degreeScalar_zero : D.degreeScalar q 0 = 1 := by simp [degreeScalar, seriesExponent]

/-- The recursion of the scalar of a degree. -/
lemma degreeScalar_add_single (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (β : I →₀ ℤ) (i : I) :
    D.degreeScalar q (β + single i 1) = D.degreeScalar q β *
      (((q ^ D.d i : Kˣ) : K) - ((q ^ D.d i : Kˣ)⁻¹ : Kˣ)) *
        ((q ^ D.form (single i 1) β : Kˣ) : K) := by
  classical
  have hne := fun j : I => QuantumGroup.qi_sub_inv_ne_zero D hq j
  rw [degreeScalar, seriesExponent_add_single, zpow_add, Units.val_mul,
    Finsupp.prod_add_index (fun j _ => zpow_zero _) (fun j _ m n => zpow_add₀ (hne j) m n),
    Finsupp.prod_single_index (zpow_zero _), zpow_one, degreeScalar]
  ring

/-- The scalar of a word is that of its degree. -/
lemma degreeScalar_wordDegree (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (a : List I) :
    D.degreeScalar q (Pos.wordDegree a) = D.wordScalar q a := by
  classical
  rw [degreeScalar, wordScalar]
  congr 1
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [Pos.wordDegree_cons, Finsupp.prod_add_index (fun j _ => zpow_zero _)
      (fun j _ m n => zpow_add₀ (QuantumGroup.qi_sub_inv_ne_zero D hq j) m n),
      Finsupp.prod_single_index (zpow_zero _), zpow_one, ih, List.map_cons, List.prod_cons]

end CartanDatum

namespace WeightRepresentation

variable {X : Type v} [AddCommGroup X] {R : RootDatum D X} (V W : WeightRepresentation R q)

/-- The bilinear map `x, y ↦ (rev x)⁺ ⊗ y⁻`. -/
def halvesMap : Pos D q →ₗ[K] Pos D q →ₗ[K] Module.End K (V.space ⊗[K] W.space) :=
  (TensorProduct.mapBilinear (RingHom.id K) V.space W.space V.space W.space).compl₁₂
    (V.posAct.toLinearMap ∘ₗ Pos.rev D q) W.negAct.toLinearMap

/-- The value of the map of the two halves. -/
@[simp] lemma halvesMap_apply (x y : Pos D q) :
    V.halvesMap W x y = TensorProduct.map (V.posAct (Pos.rev D q x)) (W.negAct y) := rfl

/-- The part of degree `β` of the quasi-R-matrix on `V ⊗ W`. -/
def quasiPart (β : I →₀ ℤ) : Module.End K (V.space ⊗[K] W.space) :=
  D.degreeScalar q β • Pos.canonicalSum D q β (V.halvesMap W)

/-- The quasi-R-matrix on `V ⊗ W`. -/
def quasiOperator : Module.End K (V.space ⊗[K] W.space) := ∑ᶠ β, V.quasiPart W β

/-- A part vanishes if its degree acts by zero. -/
lemma quasiPart_eq_zero {β : I →₀ ℤ} (h : ∀ y ∈ Pos.degreePart D q β, V.posAct y = 0) :
    V.quasiPart W β = 0 := by
  rw [quasiPart, Pos.canonicalSum, Finset.sum_eq_zero, smul_zero]
  intro b _
  rw [halvesMap_apply, h _ (Pos.rev_mem (Pos.partBasis D q β b).2), TensorProduct.map_zero_left]

/-- Only finitely many parts act on a pair of representations. -/
lemma finite_support_quasiPart (hinj : Function.Injective R.rootHom) :
    (Function.support (V.quasiPart W)).Finite :=
  (V.finite_posAct_support hinj).subset fun β hβ => by
    by_contra h
    exact hβ (V.quasiPart_eq_zero W fun y hy => by
      by_contra hne
      exact h ⟨y, hy, hne⟩)

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hq

/-- The commutator of a part with `1 ⊗ E i`, through the part one degree below. -/
theorem quasiPart_commutator_E (i : I) (η : I →₀ ℤ) :
    TensorProduct.map 1 (W.E i) * V.quasiPart W (η + single i 1) -
        V.quasiPart W (η + single i 1) * TensorProduct.map 1 (W.E i) =
      V.quasiPart W η * TensorProduct.map (V.E i) (W.K i) -
        TensorProduct.map (V.E i) (W.Kinv i) * V.quasiPart W η := by
  set t := (((q ^ D.d i : Kˣ) : K) - ((q ^ D.d i : Kˣ)⁻¹ : Kˣ)) with ht
  set ε := ((q ^ D.form (single i 1) η : Kˣ) : K) with hε
  set B := V.halvesMap W with hB
  set M : Module.End K (V.space ⊗[K] W.space) :=
    TensorProduct.map (1 : Module.End K V.space) (W.E i) with hM
  set C := Pos.canonicalSum D q η B with hC
  have hN := fun ν => QuantumGroup.isNondegenerateAt (D := D) hq ν
  have hterm : ∀ x y : Pos D q, M * B x y - B x y * M = t⁻¹ •
      (TensorProduct.map 1 (W.K i) * (B.compl₂ (Pos.leftDeriv D q i)) x y -
        (B.compl₂ (Pos.rightDeriv D q i)) x y * TensorProduct.map 1 (W.Kinv i)) := fun x y => by
    simp only [hB, hM, LinearMap.compl₂_apply, halvesMap_apply, ← TensorProduct.map_mul, one_mul,
      mul_one]
    rw [W.E_mul_negAct hq i y, ← TensorProduct.mapBilinear_apply,
      ← TensorProduct.mapBilinear_apply, ← TensorProduct.mapBilinear_apply,
      ← TensorProduct.mapBilinear_apply, map_add, map_smul, map_sub, add_sub_cancel_left]
  have hleft : Pos.canonicalSum D q (η + single i 1) (B.compl₂ (Pos.leftDeriv D q i)) =
      C * TensorProduct.map (V.E i) 1 := by
    refine (Pos.canonicalSum_map_right (η := η) (M := LinearMap.mulLeft K (theta D q i))
      (fun x hx => by simpa using Pos.leftDeriv_mem hx i)
      (fun x hx => by
        simpa [add_comm] using Pos.mul_mem_degreePart (Pos.theta_mem_degreePart i) hx)
      (hN _) (hN _) (fun x y => (Pos.pairing_theta_mul i y x).symm) _).trans ?_
    simp [hC, hB, Pos.canonicalSum, Finset.sum_mul, ← TensorProduct.map_mul]
  have hright : Pos.canonicalSum D q (η + single i 1) (B.compl₂ (Pos.rightDeriv D q i)) =
      TensorProduct.map (V.E i) 1 * C := by
    refine (Pos.canonicalSum_map_right (η := η) (M := LinearMap.mulRight K (theta D q i))
      (fun x hx => by simpa using Pos.rightDeriv_mem hx i)
      (fun x hx => by simpa using Pos.mul_mem_degreePart hx (Pos.theta_mem_degreePart i))
      (hN _) (hN _) (fun x y => (Pos.pairing_mul_theta i y x).symm) _).trans ?_
    simp [hC, hB, Pos.canonicalSum, Finset.mul_sum, ← TensorProduct.map_mul]
  have hK : ε • (TensorProduct.map 1 (W.K i) * C) = C * TensorProduct.map 1 (W.K i) := by
    simp only [hC, Pos.canonicalSum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hB, halvesMap_apply, ← TensorProduct.map_mul, one_mul, mul_one, K_mul_negAct,
      Pos.twist_of_mem (Pos.dualVec D q η b).2, map_smul, smul_mul_assoc,
      TensorProduct.map_smul_right, smul_smul, hε, ← Units.val_mul, ← zpow_add, map_neg,
      LinearMap.neg_apply, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  have hKinv : ε • (C * TensorProduct.map 1 (W.Kinv i)) = TensorProduct.map 1 (W.Kinv i) * C := by
    simp only [hC, Pos.canonicalSum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hB, halvesMap_apply, ← TensorProduct.map_mul, one_mul, mul_one, Kinv_mul_negAct,
      Pos.twist_of_mem (Pos.dualVec D q η b).2, map_smul, smul_mul_assoc,
      TensorProduct.map_smul_right, hε]
  have hcomm : M * Pos.canonicalSum D q (η + single i 1) B -
      Pos.canonicalSum D q (η + single i 1) B * M = t⁻¹ •
        (TensorProduct.map 1 (W.K i) * (C * TensorProduct.map (V.E i) 1) -
          TensorProduct.map (V.E i) 1 * C * TensorProduct.map 1 (W.Kinv i)) := by
    rw [← hleft, ← hright]
    simp only [Pos.canonicalSum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => hterm _ _
  have key : (t * ε) • (M * Pos.canonicalSum D q (η + single i 1) B -
      Pos.canonicalSum D q (η + single i 1) B * M) =
      C * TensorProduct.map (V.E i) (W.K i) - TensorProduct.map (V.E i) (W.Kinv i) * C := by
    rw [hcomm, smul_smul, show t * ε * t⁻¹ = ε by
        rw [mul_comm t, mul_assoc, mul_inv_cancel₀ (QuantumGroup.qi_sub_inv_ne_zero D hq i),
          mul_one], smul_sub, ← mul_assoc, ← smul_mul_assoc, hK, mul_assoc,
      mul_assoc (TensorProduct.map (V.E i) (1 : Module.End K W.space)), ← mul_smul_comm, hKinv,
      ← mul_assoc, mul_assoc C, ← TensorProduct.map_mul, ← mul_assoc, ← TensorProduct.map_mul,
      one_mul, mul_one, mul_one, one_mul]
  rw [quasiPart, quasiPart, ← hC, ← hB, CartanDatum.degreeScalar_add_single hq, ← ht, ← hε]
  simpa only [mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_assoc] using
    congrArg (D.degreeScalar q η • ·) key

/-- The commutator of a part with `F i ⊗ 1`, through the part one degree below. -/
theorem quasiPart_commutator_F (i : I) (η : I →₀ ℤ) :
    TensorProduct.map (V.F i) 1 * V.quasiPart W (η + single i 1) -
        V.quasiPart W (η + single i 1) * TensorProduct.map (V.F i) 1 =
      V.quasiPart W η * TensorProduct.map (V.Kinv i) (W.F i) -
        TensorProduct.map (V.K i) (W.F i) * V.quasiPart W η := by
  set t := (((q ^ D.d i : Kˣ) : K) - ((q ^ D.d i : Kˣ)⁻¹ : Kˣ)) with ht
  set ε := ((q ^ D.form (single i 1) η : Kˣ) : K) with hε
  set B := V.halvesMap W with hB
  set M : Module.End K (V.space ⊗[K] W.space) :=
    TensorProduct.map (V.F i) (1 : Module.End K W.space) with hM
  set C := Pos.canonicalSum D q η B with hC
  have hN := fun ν => QuantumGroup.isNondegenerateAt (D := D) hq ν
  have hterm : ∀ x y : Pos D q, M * B x y - B x y * M = t⁻¹ •
      (TensorProduct.map (V.Kinv i) 1 * (B ∘ₗ Pos.rightDeriv D q i) x y -
        (B ∘ₗ Pos.leftDeriv D q i) x y * TensorProduct.map (V.K i) 1) := fun x y => by
    simp only [hB, hM, LinearMap.comp_apply, halvesMap_apply, ← TensorProduct.map_mul, one_mul,
      mul_one]
    rw [V.F_mul_posAct hq i, ← TensorProduct.mapBilinear_apply,
      ← TensorProduct.mapBilinear_apply, ← TensorProduct.mapBilinear_apply,
      ← TensorProduct.mapBilinear_apply, map_add, map_smul, map_sub, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, add_sub_cancel_left]
    simp [Pos.rightDeriv, ht]
  have hright : Pos.canonicalSum D q (η + single i 1) (B ∘ₗ Pos.rightDeriv D q i) =
      C * TensorProduct.map 1 (W.F i) := by
    refine (Pos.canonicalSum_map_left (η := η) (M := LinearMap.mulRight K (theta D q i))
      (fun x hx => by simpa using Pos.rightDeriv_mem hx i)
      (fun x hx => by simpa using Pos.mul_mem_degreePart hx (Pos.theta_mem_degreePart i))
      (hN _) (hN _) (fun x y => (Pos.pairing_mul_theta_right x y i).symm) _).trans ?_
    simp [hC, hB, Pos.canonicalSum, Finset.sum_mul, ← TensorProduct.map_mul]
  have hleft : Pos.canonicalSum D q (η + single i 1) (B ∘ₗ Pos.leftDeriv D q i) =
      TensorProduct.map 1 (W.F i) * C := by
    refine (Pos.canonicalSum_map_left (η := η) (M := LinearMap.mulLeft K (theta D q i))
      (fun x hx => by simpa using Pos.leftDeriv_mem hx i)
      (fun x hx => by
        simpa [add_comm] using Pos.mul_mem_degreePart (Pos.theta_mem_degreePart i) hx)
      (hN _) (hN _) (fun x y => (Pos.pairing_theta_mul_right x y i).symm) _).trans ?_
    simp [hC, hB, Pos.canonicalSum, Finset.mul_sum, ← TensorProduct.map_mul]
  have hKinv : ε • (TensorProduct.map (V.Kinv i) 1 * C) =
      C * TensorProduct.map (V.Kinv i) 1 := by
    simp only [hC, Pos.canonicalSum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hB, halvesMap_apply, ← TensorProduct.map_mul, one_mul, mul_one, Kinv_mul_posAct,
      Pos.twist_of_mem (Pos.rev_mem (Pos.partBasis D q η b).2), map_smul, smul_mul_assoc,
      TensorProduct.map_smul_left, smul_smul, hε, ← Units.val_mul, ← zpow_add, map_neg,
      LinearMap.neg_apply, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  have hK : ε • (C * TensorProduct.map (V.K i) 1) = TensorProduct.map (V.K i) 1 * C := by
    simp only [hC, Pos.canonicalSum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hB, halvesMap_apply, ← TensorProduct.map_mul, one_mul, mul_one, K_mul_posAct,
      Pos.twist_of_mem (Pos.rev_mem (Pos.partBasis D q η b).2), map_smul, smul_mul_assoc,
      TensorProduct.map_smul_left, hε]
  have hcomm : M * Pos.canonicalSum D q (η + single i 1) B -
      Pos.canonicalSum D q (η + single i 1) B * M = t⁻¹ •
        (TensorProduct.map (V.Kinv i) 1 * (C * TensorProduct.map 1 (W.F i)) -
          TensorProduct.map 1 (W.F i) * C * TensorProduct.map (V.K i) 1) := by
    rw [← hleft, ← hright]
    simp only [Pos.canonicalSum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => hterm _ _
  have key : (t * ε) • (M * Pos.canonicalSum D q (η + single i 1) B -
      Pos.canonicalSum D q (η + single i 1) B * M) =
      C * TensorProduct.map (V.Kinv i) (W.F i) - TensorProduct.map (V.K i) (W.F i) * C := by
    rw [hcomm, smul_smul, show t * ε * t⁻¹ = ε by
        rw [mul_comm t, mul_assoc, mul_inv_cancel₀ (QuantumGroup.qi_sub_inv_ne_zero D hq i),
          mul_one], smul_sub, ← mul_assoc, ← smul_mul_assoc, hKinv, mul_assoc,
      mul_assoc (TensorProduct.map (1 : Module.End K V.space) (W.F i)), ← mul_smul_comm, hK,
      ← mul_assoc, mul_assoc C, ← TensorProduct.map_mul, ← mul_assoc, ← TensorProduct.map_mul,
      one_mul, mul_one, mul_one, one_mul]
  rw [quasiPart, quasiPart, ← hC, ← hB, CartanDatum.degreeScalar_add_single hq, ← ht, ← hε]
  simpa only [mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_assoc] using
    congrArg (D.degreeScalar q η • ·) key

variable (hinj : Function.Injective R.rootHom)

include hinj

omit hq in
/-- The sum over all degrees of an identity that shifts the degree by a simple root. -/
private lemma finsum_commutator {M A B : Module.End K (V.space ⊗[K] W.space)} {i : I}
    (h : ∀ η, M * V.quasiPart W (η + single i 1) - V.quasiPart W (η + single i 1) * M =
      V.quasiPart W η * A - B * V.quasiPart W η) :
    V.quasiOperator W * (A + M) = (B + M) * V.quasiOperator W := by
  have hfin := V.finite_support_quasiPart W hinj
  have hshift : ∀ g : (I →₀ ℤ) → Module.End K (V.space ⊗[K] W.space),
      ∑ᶠ η, g (η + single i 1) = ∑ᶠ η, g η := fun g =>
    finsum_comp_equiv (Equiv.addRight (single i (1 : ℤ))) (f := g)
  have hm : ∀ Y, ∑ᶠ η, V.quasiPart W η * Y = V.quasiOperator W * Y := fun Y =>
    (finsum_mul' _ Y hfin).symm
  have hm' : ∀ Y, ∑ᶠ η, Y * V.quasiPart W η = Y * V.quasiOperator W := fun Y =>
    (mul_finsum' _ Y hfin).symm
  have e := finsum_congr h
  rw [hshift fun η => M * V.quasiPart W η - V.quasiPart W η * M,
    finsum_sub_distrib (hfin.subset fun η hη hz => hη (by simp [hz]))
      (hfin.subset fun η hη hz => hη (by simp [hz])),
    finsum_sub_distrib (hfin.subset fun η hη hz => hη (by simp [hz]))
      (hfin.subset fun η hη hz => hη (by simp [hz])), hm, hm, hm', hm'] at e
  rw [sub_eq_sub_iff_add_eq_add] at e
  rw [mul_add, add_mul, ← e, add_comm]

/-- The quasi-R-matrix intertwines the coproduct of `E i` with its conjugate. -/
theorem quasiOperator_mul_E (i : I) :
    V.quasiOperator W *
        (TensorProduct.map (V.E i) (W.K i) + TensorProduct.map 1 (W.E i)) =
      (TensorProduct.map (V.E i) (W.Kinv i) + TensorProduct.map 1 (W.E i)) *
        V.quasiOperator W :=
  V.finsum_commutator W hinj fun η => V.quasiPart_commutator_E W hq i η

/-- The quasi-R-matrix intertwines the coproduct of `F i` with its conjugate. -/
theorem quasiOperator_mul_F (i : I) :
    V.quasiOperator W *
        (TensorProduct.map (V.Kinv i) (W.F i) + TensorProduct.map (V.F i) 1) =
      (TensorProduct.map (V.K i) (W.F i) + TensorProduct.map (V.F i) 1) *
        V.quasiOperator W :=
  V.finsum_commutator W hinj fun η => V.quasiPart_commutator_F W hq i η

end WeightRepresentation

namespace CartanDatum.IsCanonicalSeries

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {θ : List I → List I →₀ K}
  (hθ : D.IsCanonicalSeries q θ)

include hq hθ

open scoped Classical in
/-- A canonical series represents the scaled canonical element, reversed in the first leg. -/
theorem sum_eq {N : Type*} [AddCommGroup N] [Module K N] (B : Pos D q →ₗ[K] Pos D q →ₗ[K] N)
    (x : List I) :
    ∑ a ∈ x.permutations.toFinset, (θ a).sum (fun b r =>
        r • B (a.map (theta D q)).prod (b.map (theta D q)).prod) =
      D.degreeScalar q (Pos.wordDegree x) •
        Pos.canonicalSum D q (Pos.wordDegree x) (B ∘ₗ Pos.rev D q) := by
  set β := Pos.wordDegree x with hβ
  set e := Pos.partBasis D q β with he
  set f := Pos.dualVec D q β with hf
  have hN : Pos.IsNondegenerateAt D q β := QuantumGroup.isNondegenerateAt hq β
  have hdeg : ∀ a : List I, x.Perm a → (a.map (theta D q)).prod ∈ Pos.degreePart D q β :=
    fun a h => hβ ▸ (wordDegree_eq_iff_perm.2 h) ▸ Pos.word_mem_degreePart a
  let M : Pos D q →ₗ[K] Pos D q →ₗ[K] K := ∑ a ∈ x.permutations.toFinset,
    (θ a).sum fun b r => (LinearMap.mul K K).compl₁₂
      (r • (Pos.pairing D q).flip (Pos.rev D q (a.map (theta D q)).prod))
      (Pos.pairing D q (b.map (theta D q)).prod)
  have hM : ∀ u v, M u v = ∑ a ∈ x.permutations.toFinset, (θ a).sum fun b r =>
      r * Pos.pairing D q u (Pos.rev D q (a.map (theta D q)).prod) *
        Pos.pairing D q (b.map (theta D q)).prod v := fun u v => by
    simp [M, Finsupp.sum, LinearMap.sum_apply]
  have key : ∀ u ∈ Pos.degreePart D q β, ∀ v ∈ Pos.degreePart D q β,
      M u v = D.degreeScalar q β * Pos.pairing D q u v := by
    intro u hu v hv
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨c, hc, rfl⟩ := hu
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨d, hd, rfl⟩ := hv
        have hcd : c.Perm d := wordDegree_eq_iff_perm.1 (hc.trans hd.symm)
        have hxc : x.Perm c := wordDegree_eq_iff_perm.1 (hβ ▸ hc.symm)
        have h := hθ.sum_pairing c d hcd
        rw [← degreeScalar_wordDegree hq, hc,
          show c.permutations.toFinset = x.permutations.toFinset from
            Finset.ext fun a => by
              simp only [List.mem_toFinset, List.mem_permutations]
              exact ⟨fun h => h.trans hxc.symm, fun h => h.trans hxc⟩] at h
        simp only [hM, Pos.rev_word, Pos.pairing_word]
        exact h
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, mul_add]
      | smul s a _ ha => rw [map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul, mul_left_comm]
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, mul_add]
    | smul s a _ ha =>
      simp only [map_smul, LinearMap.smul_apply, ha, smul_eq_mul, mul_left_comm]
  have hpair : ∀ j l, Pos.pairing D q (f j : Pos D q) (e l : Pos D q) =
      if l = j then 1 else 0 := fun j l => by
    rw [Pos.pairing_comm, hf, Pos.pairing_dualVec hN, ← he, e.repr_self, Finsupp.single_apply]
  have hexp : ∀ a ∈ x.permutations.toFinset, ∀ b ∈ (θ a).support,
      (θ a b) • B (a.map (theta D q)).prod (b.map (theta D q)).prod = ∑ j, ∑ l,
        (θ a b * Pos.pairing D q (f j : Pos D q) (Pos.rev D q (a.map (theta D q)).prod) *
          Pos.pairing D q (b.map (theta D q)).prod (e l : Pos D q)) •
            B (Pos.rev D q (e j : Pos D q)) (f l : Pos D q) := by
    intro a ha b hb
    rw [List.mem_toFinset, List.mem_permutations] at ha
    have h₁ := congrArg (Pos.rev D q)
      (Pos.sum_pairing_smul_basis hN (Pos.rev_mem (hdeg a ha.symm)))
    rw [Pos.rev_rev, map_sum] at h₁
    have h₂ := Pos.sum_pairing_smul_dualVec hN (hdeg b (ha.symm.trans (hθ.perm a b hb)))
    conv_lhs => rw [← h₁, ← h₂]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul, ← hf, ← he]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Pos.pairing_comm (D := D) (q := q) (Pos.rev D q _) (f j : Pos D q),
      Pos.pairing_comm (D := D) (q := q) (e l : Pos D q)]
    congr 1
    ring
  simp only [Finsupp.sum]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (hexp a ha)]
  calc ∑ a ∈ x.permutations.toFinset, ∑ b ∈ (θ a).support, ∑ j, ∑ l,
        (θ a b * Pos.pairing D q (f j : Pos D q) (Pos.rev D q (a.map (theta D q)).prod) *
          Pos.pairing D q (b.map (theta D q)).prod (e l : Pos D q)) •
            B (Pos.rev D q (e j : Pos D q)) (f l : Pos D q)
      = ∑ j, ∑ l, M (f j : Pos D q) (e l : Pos D q) •
          B (Pos.rev D q (e j : Pos D q)) (f l : Pos D q) := by
        simp only [hM, Finsupp.sum, Finset.sum_smul]
        refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
    _ = D.degreeScalar q β • Pos.canonicalSum D q β (B ∘ₗ Pos.rev D q) := by
        rw [Pos.canonicalSum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [key _ (f j).2 _ (e _).2, hpair, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rfl

open scoped Classical in
/-- The quasi-R-matrix is the sum of a canonical series over any finite set of words that contains
all those that act and is closed under permutations. -/
theorem quasiOperator_eq {X : Type v} [AddCommGroup X] {R : RootDatum D X}
    (V W : WeightRepresentation R q) {s : Finset (List I)}
    (hs : ∀ a ∉ s, V.monomialE a = 0) :
    V.quasiOperator W = ∑ a ∈ s, (θ a).sum fun b r =>
      r • TensorProduct.map (V.monomialE a) (W.monomialF b) := by
  let B : Pos D q →ₗ[K] Pos D q →ₗ[K] Module.End K (V.space ⊗[K] W.space) :=
    (TensorProduct.mapBilinear (RingHom.id K) V.space W.space V.space W.space).compl₁₂
      V.posAct.toLinearMap W.negAct.toLinearMap
  have hB : ∀ a b : List I, B (a.map (theta D q)).prod (b.map (theta D q)).prod =
      TensorProduct.map (V.monomialE a) (W.monomialF b) := fun a b => by
    simp [B, WeightRepresentation.posAct_word, WeightRepresentation.negAct_word]
  have hzero : ∀ a ∉ s, ((θ a).sum fun b r =>
      r • TensorProduct.map (V.monomialE a) (W.monomialF b)) = 0 := fun a ha => by
    simp [hs a ha]
  set s' := s.biUnion fun a => a.permutations.toFinset with hs'
  rw [Finset.sum_subset (s₂ := s') (fun a ha => Finset.mem_biUnion.2
    ⟨a, ha, by simp⟩) fun a _ ha => hzero a ha,
    ← Finset.sum_fiberwise_of_maps_to (g := fun a : List I => Pos.wordDegree a)
      (t := s.image fun a : List I => Pos.wordDegree a) (fun a ha => by
        obtain ⟨c, hc, hac⟩ := Finset.mem_biUnion.1 ha
        simp only [List.mem_toFinset, List.mem_permutations] at hac
        exact Finset.mem_image.2 ⟨c, hc, (wordDegree_eq_iff_perm.2 hac).symm⟩),
    WeightRepresentation.quasiOperator,
    finsum_eq_sum_of_support_subset _ (s := s.image fun a : List I => Pos.wordDegree a) ?_]
  · refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hβ
    rw [show s'.filter (fun a => Pos.wordDegree a = Pos.wordDegree x) =
        x.permutations.toFinset from Finset.ext fun a => by
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations,
        wordDegree_eq_iff_perm, hs', Finset.mem_biUnion]
      exact ⟨fun h => h.2, fun h => ⟨⟨x, hx, h⟩, h⟩⟩]
    simp only [← hB]
    rw [hθ.sum_eq hq B x]
    rfl
  · intro β hβ
    by_contra h
    refine hβ (V.quasiPart_eq_zero W fun y hy => ?_)
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl, rfl⟩ := hy
      rw [WeightRepresentation.posAct_word]
      exact hs a fun ha => h (Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, ha, rfl⟩))
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]

end CartanDatum.IsCanonicalSeries

end Canon

end
