/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.GroupTheory.PolyTorsionFreeAbelian
import Canon.Lemmas.TopologicalFour.LTwoSignature.Folner
import Canon.Lemmas.TopologicalFour.LTwoSignature.Strebel
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.OreLocalization.OreSet

/-!
# Group algebras of poly-torsion-free-abelian groups

Such a group has Følner sets, satisfies Strebel's lemma, and has unique products, so that its
group algebra over a field is a domain. Counting on Følner sets shows that over such a domain
more rows than columns are dependent; with two rows this is the Ore condition (Tamari).

## Main results

* `TopologicalFour.augmentationInjective_of_isPolyTorsionFreeAbelian`,
  `TopologicalFour.hasFolnerSets_of_isPolyTorsionFreeAbelian`,
  `TopologicalFour.uniqueProds_of_isPolyTorsionFreeAbelian`.
* `TopologicalFour.exists_vecMul_eq_zero`: more rows than columns are dependent.
* `TopologicalFour.oreSet`: the nonzero elements form an Ore set.
-/

namespace TopologicalFour

open Function
open scoped nonZeroDivisors

variable {G : Type*} [Group G]

/-- Unique products are inherited by extensions. -/
theorem uniqueProds_of_extension {Q : Type*} [Group Q] (f : G →* Q) [UniqueProds Q]
    (hK : UniqueProds f.ker) : UniqueProds G := by
  refine ⟨fun {A B} hA hB => ?_⟩
  classical
  obtain ⟨p, hp, q, hq, huniq⟩ :=
    UniqueProds.uniqueMul_of_nonempty (hA.image f) (hB.image f)
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hq
  let A' := A.preimage (fun n : f.ker => a₀ * n)
    fun _ _ _ _ h => Subtype.ext (mul_left_cancel h)
  let B' := B.preimage (fun n : f.ker => (n : G) * b₀)
    fun _ _ _ _ h => Subtype.ext (mul_right_cancel h)
  obtain ⟨n, hn, m, hm, hnm⟩ := hK.uniqueMul_of_nonempty (A := A') (B := B')
    ⟨1, Finset.mem_preimage.2 (by simpa using ha₀)⟩ ⟨1, Finset.mem_preimage.2 (by simpa using hb₀)⟩
  have hn : a₀ * n ∈ A := Finset.mem_preimage (f := fun n : f.ker => a₀ * n).1 hn
  have hm : m * b₀ ∈ B := Finset.mem_preimage (f := fun n : f.ker => (n : G) * b₀).1 hm
  refine ⟨a₀ * n, hn, m * b₀, hm,
    fun a b ha hb hab => ?_⟩
  obtain ⟨hfa, hfb⟩ := huniq (Finset.mem_image_of_mem f ha) (Finset.mem_image_of_mem f hb) <| by
    simpa [MonoidHom.mem_ker.1 n.2, MonoidHom.mem_ker.1 m.2] using congrArg f hab
  let n' : f.ker := ⟨a₀⁻¹ * a, by simp [MonoidHom.mem_ker, hfa]⟩
  let m' : f.ker := ⟨b * b₀⁻¹, by simp [MonoidHom.mem_ker, hfb]⟩
  obtain ⟨h1, h2⟩ := hnm (a := n') (b := m') (Finset.mem_preimage.2 (by simpa [n'] using ha))
    (Finset.mem_preimage.2 (by simpa [m'] using hb)) <| Subtype.ext <| by
      calc a₀⁻¹ * a * (b * b₀⁻¹) = a₀⁻¹ * (a * b) * b₀⁻¹ := by group
        _ = a₀⁻¹ * (a₀ * n * (m * b₀)) * b₀⁻¹ := by rw [hab]
        _ = n * m := by group
  exact ⟨by rw [← h1]; simp [n'], by rw [← h2]; simp [m']⟩

/-- A group with a subnormal series with torsion-free abelian quotients has unique products. -/
theorem uniqueProds_of_series (N : ℕ) (H : ℕ → Subgroup G) (h0 : H 0 = ⊤) (hN : H N = ⊥)
    (hle : ∀ i < N, H (i + 1) ≤ H i)
    (hnormal : ∀ i < N, ((H (i + 1)).subgroupOf (H i)).Normal)
    (hcomm : ∀ i < N, ∀ a ∈ H i, ∀ b ∈ H i, (a * b)⁻¹ * (b * a) ∈ H (i + 1))
    (htf : ∀ i < N, ∀ a ∈ H i, ∀ d ≠ 0, a ^ d ∈ H (i + 1) → a ∈ H (i + 1)) :
    UniqueProds G := by
  suffices h : ∀ d i, d + i = N → UniqueProds (H i) by
    have := h N 0 (add_zero N)
    rw [h0] at this
    let e := (Subgroup.topEquiv (G := G)).symm
    exact UniqueProds.of_injective_mulHom e.toMonoidHom.toMulHom e.injective this
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = N := by omega
    have : Subsingleton (H i) := by
      rw [hN]
      infer_instance
    exact ⟨fun {A B} ⟨a, ha⟩ ⟨b, hb⟩ =>
      ⟨a, ha, b, hb, fun _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩
  | succ d ih =>
    intro i hi
    have hiN : i < N := by omega
    let K := (H (i + 1)).subgroupOf (H i)
    have := hnormal i hiN
    let : CommGroup (H i ⧸ K) :=
      { (inferInstance : Group (H i ⧸ K)) with
        mul_comm := fun x y => by
          induction x using QuotientGroup.induction_on with
          | H a =>
            induction y using QuotientGroup.induction_on with
            | H b => exact QuotientGroup.eq.2 (hcomm i hiN a a.2 b b.2) }
    have htor : ∀ x : H i ⧸ K, ∀ d ≠ 0, x ^ d = 1 → x = 1 := by
      intro x d hd hx
      induction x using QuotientGroup.induction_on with
      | H a =>
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hx
        exact (QuotientGroup.eq_one_iff _).2 (htf i hiN a a.2 d hd hx)
    have : IsMulTorsionFree (H i ⧸ K) := ⟨fun d hd a b hab =>
      div_eq_one.1 (htor _ d hd (by rw [div_pow, div_eq_one]; exact hab))⟩
    have := twoUniqueProds_of_isMulTorsionFree (H i ⧸ K)
    refine uniqueProds_of_extension (QuotientGroup.mk' K) ?_
    let e := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).trans
      (Subgroup.subgroupOfEquivOfLe (hle i hiN))
    exact UniqueProds.of_injective_mulHom e.toMonoidHom.toMulHom e.injective (ih (i + 1) (by omega))

/-- The series of a poly-torsion-free-abelian group in the form used by the lemmas above. -/
theorem exists_series_of_isPolyTorsionFreeAbelian (h : Group.IsPolyTorsionFreeAbelian G) :
    ∃ (N : ℕ) (H : ℕ → Subgroup G), H 0 = ⊤ ∧ H N = ⊥ ∧ (∀ i < N, H (i + 1) ≤ H i) ∧
      (∀ i < N, ((H (i + 1)).subgroupOf (H i)).Normal) ∧
      (∀ i < N, ∀ a ∈ H i, ∀ b ∈ H i, (a * b)⁻¹ * (b * a) ∈ H (i + 1)) ∧
      ∀ i < N, ∀ a ∈ H i, ∀ d ≠ 0, a ^ d ∈ H (i + 1) → a ∈ H (i + 1) := by
  obtain ⟨N, H, h0, hN, hH⟩ := h
  refine ⟨N, H, h0, hN, fun i hi => (hH i hi).1, fun i hi => ⟨fun y hy x => ?_⟩,
    fun i hi a ha b hb => ?_, fun i hi a ha d hd => (hH i hi).2.2 a ha d (Nat.pos_of_ne_zero hd)⟩
  · rw [Subgroup.mem_subgroupOf] at hy ⊢
    have := mul_mem ((hH i hi).2.1 x x.2 y y.2) hy
    simpa [mul_assoc] using this
  · have := (hH i hi).2.1 b⁻¹ (inv_mem hb) a⁻¹ (inv_mem ha)
    simpa [mul_assoc] using this

/-- A poly-torsion-free-abelian group satisfies Strebel's lemma. -/
theorem augmentationInjective_of_isPolyTorsionFreeAbelian (k : Type*) [Field k]
    (h : Group.IsPolyTorsionFreeAbelian G) : AugmentationInjective k G := by
  obtain ⟨N, H, h0, hN, -, hn, hc, ht⟩ := exists_series_of_isPolyTorsionFreeAbelian h
  exact augmentationInjective_of_series N H h0 hN hn hc ht

/-- A poly-torsion-free-abelian group has Følner sets. -/
theorem hasFolnerSets_of_isPolyTorsionFreeAbelian (h : Group.IsPolyTorsionFreeAbelian G) :
    HasFolnerSets G := by
  obtain ⟨N, H, h0, hN, hle, hn, hc, -⟩ := exists_series_of_isPolyTorsionFreeAbelian h
  exact hasFolnerSets_of_series N H h0 hN hle hn hc

/-- A poly-torsion-free-abelian group has unique products, so its group algebra over a field is a
domain. -/
theorem uniqueProds_of_isPolyTorsionFreeAbelian (h : Group.IsPolyTorsionFreeAbelian G) :
    UniqueProds G := by
  obtain ⟨N, H, h0, hN, hle, hn, hc, ht⟩ := exists_series_of_isPolyTorsionFreeAbelian h
  exact uniqueProds_of_series N H h0 hN hle hn hc ht

variable {k : Type*} [Field k]

open MonoidAlgebra Finset in
/-- Over a group with Følner sets, more rows than columns over `k[G]` are dependent. -/
theorem exists_vecMul_eq_zero (hG : HasFolnerSets G) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card κ < Fintype.card ι) (M : Matrix ι κ (MonoidAlgebra k G)) :
    ∃ x : ι → MonoidAlgebra k G, x ≠ 0 ∧ Matrix.vecMul x M = 0 := by
  classical
  let S : Finset G := univ.biUnion fun ij : ι × κ => (M ij.1 ij.2).coeff.support
  let c := Fintype.card κ
  obtain ⟨F', hF', hbad⟩ := hG (S.image fun g => g⁻¹) (c * S.card + 1)
  let F := F'.image fun g => g⁻¹
  let E := F ∪ S.biUnion fun h => (F.filter fun g => g * h ∉ F).image fun g => g * h
  have hE : ∀ g ∈ F, ∀ h ∈ S, g * h ∈ E := fun g hg h hh => by
    by_cases hgh : g * h ∈ F
    · exact mem_union_left _ hgh
    · exact mem_union_right _ (mem_biUnion.2 ⟨h, hh, mem_image.2
        ⟨g, mem_filter.2 ⟨hg, hgh⟩, rfl⟩⟩)
  let Ψ : (ι × F → k) →ₗ[k] (κ × E → k) :=
    { toFun := fun x je => ∑ i, ∑ g : F, x (i, g) * (M i je.1).coeff ((g : G)⁻¹ * je.2)
      map_add' := fun x y => by ext je; simp [add_mul, sum_add_distrib]
      map_smul' := fun a x => by ext je; simp [mul_sum, mul_assoc] }
  have hlt : Module.finrank k (κ × E → k) < Module.finrank k (ι × F → k) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe]
    have hFcard : F.card = F'.card := card_image_of_injective _ inv_injective
    have hb : (c * S.card + 1) * (S.biUnion fun h =>
        (F.filter fun g => g * h ∉ F).image fun g => g * h).card ≤ S.card * F.card := by
      refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
      rw [mul_sum, hFcard]
      refine (sum_le_sum fun h hh => ?_).trans_eq (by rw [sum_const, smul_eq_mul])
      refine (Nat.mul_le_mul_left _ card_image_le).trans
        (le_of_eq_of_le ?_ (hbad h⁻¹ (mem_image_of_mem _ hh)))
      rw [show F = F'.image fun g => g⁻¹ from rfl, filter_image,
        card_image_of_injective _ inv_injective]
      congr 2
      refine filter_congr fun g _ => ?_
      simp [mem_image, inv_eq_iff_eq_inv]
    have hFpos : 0 < F.card := (hF'.image _).card_pos
    have hEcard : E.card ≤ _ := card_union_le _ _
    set b := (S.biUnion fun h => (F.filter fun g => g * h ∉ F).image fun g => g * h).card
    have h1 : (c + 1) * F.card ≤ Fintype.card ι * F.card := Nat.mul_le_mul_right _ hcard
    have h2 := Nat.mul_le_mul_left c hEcard
    have h3 : c * b < F.card := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_left (c * S.card + 1) h, Nat.mul_le_mul_left c hb]
    nlinarith
  obtain ⟨x, hx, hx0⟩ : ∃ x, Ψ x = 0 ∧ x ≠ 0 := by
    by_contra! h
    exact absurd (LinearMap.finrank_le_finrank_of_injective
      ((injective_iff_map_eq_zero Ψ).2 h)) hlt.not_ge
  let X : ι → MonoidAlgebra k G := fun i => ∑ g : F, MonoidAlgebra.single (g : G) (x (i, g))
  refine ⟨X, fun h => hx0 ?_, ?_⟩
  · funext ⟨i, g⟩
    have := congrArg (fun z => z.coeff (g : G)) (congrFun h i)
    simpa [X, Finsupp.single_apply, Subtype.coe_inj] using this
  · refine funext fun j => coeff_injective (Finsupp.ext fun e => ?_)
    have hcoeff : (Matrix.vecMul X M j).coeff e =
        ∑ i, ∑ g : F, x (i, g) * (M i j).coeff ((g : G)⁻¹ * e) := by
      simp only [Matrix.vecMul, dotProduct, X, sum_mul, coeff_sum, Finsupp.finsetSum_apply,
        coeff_single_mul_apply]
    rw [hcoeff, Pi.zero_apply, coeff_zero, Finsupp.coe_zero]
    by_cases he : e ∈ E
    · exact congrFun hx (j, ⟨e, he⟩)
    · refine sum_eq_zero fun i _ => sum_eq_zero fun g _ => ?_
      rw [Finsupp.notMem_support_iff.1 fun hh => he ?_, mul_zero]
      simpa using hE g g.2 _ (mem_biUnion.2 ⟨(i, j), mem_univ _, hh⟩)

/-- In the group algebra of a group with Følner sets any element and a nonzero one have a common
left multiple, if it is a domain. -/
theorem exists_mul_eq_mul (hG : HasFolnerSets G) [NoZeroDivisors (MonoidAlgebra k G)]
    (r : MonoidAlgebra k G) {s : MonoidAlgebra k G} (hs : s ≠ 0) :
    ∃ a b : MonoidAlgebra k G, b ≠ 0 ∧ b * r = a * s := by
  obtain ⟨x, hx, hx0⟩ := exists_vecMul_eq_zero hG (ι := Fin 2) (κ := Fin 1) (by simp)
    (fun i _ => ![r, s] i)
  have h0 := congrFun hx0 0
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0
  refine ⟨-x 1, x 0, fun h => hx ?_, by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left h0⟩
  rw [h, zero_mul, zero_add] at h0
  funext i
  fin_cases i
  · exact h
  · exact (mul_eq_zero.1 h0).resolve_right hs

/-- The nonzero elements of the group algebra of a group with Følner sets and without zero
divisors form an Ore set. -/
@[implicit_reducible]
noncomputable def oreSet (hG : HasFolnerSets G) [NoZeroDivisors (MonoidAlgebra k G)] :
    OreLocalization.OreSet (MonoidAlgebra k G)⁰ where
  ore_right_cancel r₁ r₂ s h := ⟨1, by
    have h' : (r₁ - r₂) * (s : MonoidAlgebra k G) = 0 := by rw [sub_mul, h, sub_self]
    rw [sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right (nonZeroDivisors.coe_ne_zero s))]⟩
  oreNum r s := (exists_mul_eq_mul hG r (nonZeroDivisors.coe_ne_zero s)).choose
  oreDenom r s := ⟨(exists_mul_eq_mul hG r (nonZeroDivisors.coe_ne_zero s)).choose_spec.choose,
    mem_nonZeroDivisors_of_ne_zero
      (exists_mul_eq_mul hG r (nonZeroDivisors.coe_ne_zero s)).choose_spec.choose_spec.1⟩
  ore_eq r s :=
    (exists_mul_eq_mul hG r (nonZeroDivisors.coe_ne_zero s)).choose_spec.choose_spec.2

end TopologicalFour
