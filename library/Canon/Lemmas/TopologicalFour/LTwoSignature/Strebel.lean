/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Strebel's lemma

A matrix over the group algebra `k[G]` of a group with a finite subnormal series with torsion-free
abelian quotients acts injectively as soon as its augmentation does
(Strebel, *Homological methods applied to the derived series of groups*).

The proof is by induction on the series. Over a torsion-free abelian group the algebra is a
domain and a left inverse of the augmented matrix gives a nonzero determinant. For an extension
of `Q` by `N` the matrix is read over `k[N]` in finitely many cosets of `N`; its augmentation is a
block of the image of the matrix over `k[Q]`.

## Main results

* `TopologicalFour.augmentationInjective_of_series`: Strebel's lemma for a subnormal series with
  torsion-free abelian quotients.
* `TopologicalFour.AugmentationInjective.mulVec_injective`: the form in which it is used.
-/

namespace TopologicalFour

open MonoidAlgebra Function
open Matrix hiding single

variable (k : Type*) [Field k]

/-- Every matrix over `k[G]` with injective augmentation acts injectively on columns. -/
def AugmentationInjective (G : Type*) [Group G] : Prop :=
  ∀ ⦃m n : ℕ⦄ (A : Matrix (Fin m) (Fin n) (MonoidAlgebra k G)),
    (∀ v, A.map (lift k k G 1) *ᵥ v = 0 → v = 0) → ∀ x, A *ᵥ x = 0 → x = 0

variable {k}

theorem AugmentationInjective.eq_zero {G : Type*} [Group G] (h : AugmentationInjective k G)
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n (MonoidAlgebra k G))
    (hA : ∀ v, A.map (lift k k G 1) *ᵥ v = 0 → v = 0) {x : n → MonoidAlgebra k G}
    (hx : A *ᵥ x = 0) : x = 0 := by
  classical
  let em := Fintype.equivFin m
  let en := Fintype.equivFin n
  have key := h (A.submatrix em.symm en.symm) ?_ (x ∘ en.symm) ?_
  · funext j
    simpa using congrFun key (en j)
  · intro v hv
    rw [← submatrix_map, submatrix_mulVec_equiv] at hv
    have hv' : A.map (lift k k G 1) *ᵥ (v ∘ en) = 0 := by
      funext i
      simpa using congrFun hv (em i)
    funext j
    simpa using congrFun (hA _ hv') (en.symm j)
  · rw [submatrix_mulVec_equiv]
    have : (x ∘ en.symm) ∘ en.symm.symm = x := by funext j; simp
    rw [this, hx]
    rfl

/-- A matrix whose augmentation is injective acts injectively. -/
theorem AugmentationInjective.mulVec_injective {G : Type*} [Group G]
    (h : AugmentationInjective k G) {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n (MonoidAlgebra k G)) (hA : Injective (A.map (lift k k G 1)).mulVec) :
    Injective A.mulVec := by
  intro x y hxy
  refine sub_eq_zero.1 (h.eq_zero A (fun v hv => hA ?_) ?_)
  · rw [hv, mulVec_zero]
  · rw [mulVec_sub, hxy, sub_self]

/-- Inversion of the group elements reverses products in `k[G]`. -/
theorem mapDomain_inv_mul {G : Type*} [Group G] (a b : MonoidAlgebra k G) :
    mapDomain (fun g : G => g⁻¹) (a * b) =
      mapDomain (fun g : G => g⁻¹) b * mapDomain (fun g : G => g⁻¹) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [add_mul, mul_add, mapDomain_add, hx, hy]
  | single g c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [add_mul, mul_add, mapDomain_add, hx, hy]
    | single h d => simp [mul_inv_rev, mul_comm c d]

/-- A matrix whose augmentation kills no nonzero row kills none. -/
theorem AugmentationInjective.eq_zero_of_vecMul {G : Type*} [Group G]
    (h : AugmentationInjective k G) {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n (MonoidAlgebra k G)) (hA : ∀ v, v ᵥ* A.map (lift k k G 1) = 0 → v = 0)
    {x : m → MonoidAlgebra k G} (hx : x ᵥ* A = 0) : x = 0 := by
  let ι : MonoidAlgebra k G → MonoidAlgebra k G := mapDomain fun g => g⁻¹
  have hε : ∀ a, lift k k G 1 (ι a) = lift k k G 1 a := fun a => by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp [ι]
    | add x y hx hy => simp only [ι, mapDomain_add, map_add] at hx hy ⊢; rw [hx, hy]
    | single g c => simp [ι]
  have hx' : A.transpose.map ι *ᵥ (ι ∘ x) = 0 := by
    funext j
    have := congrArg ι (congrFun hx j)
    simp only [Pi.zero_apply, ι, mapDomain_zero] at this
    rw [Pi.zero_apply, ← this]
    simp only [vecMul, mulVec, dotProduct, ι, Function.comp_apply, Matrix.map_apply,
      Matrix.transpose_apply, ← mapDomain_inv_mul]
    exact (map_sum (AddMonoidHom.mk' (mapDomain (R := k) fun g : G => g⁻¹) (mapDomain_add _))
      _ _).symm
  have h0 := h.eq_zero (A.transpose.map ι) (fun v hv => hA v ?_) hx'
  · exact funext fun i => mapDomain_injective inv_injective
      ((congrFun h0 i).trans (mapDomain_zero _).symm)
  · funext j
    have := congrFun hv j
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, hε] at this
    simp only [vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply, mul_comm (v _)]
    exact this

/-- A torsion-free commutative group has two unique products. -/
theorem twoUniqueProds_of_isMulTorsionFree (G : Type*) [CommGroup G] [IsMulTorsionFree G] :
    TwoUniqueProds G :=
  have : TwoUniqueSums (Additive G) :=
    TwoUniqueSums.of_injective_addHom (DivisibleHull.coeAddMonoidHom (M := Additive G)).toAddHom
      DivisibleHull.coe_injective inferInstance
  Multiplicative.instTwoUniqueProdsOfTwoUniqueSums (M := Additive G)

/-- Strebel's lemma for a torsion-free abelian group. -/
theorem augmentationInjective_of_commGroup (G : Type*) [CommGroup G] [IsMulTorsionFree G] :
    AugmentationInjective k G := by
  intro m n A hA x hx
  classical
  have := twoUniqueProds_of_isMulTorsionFree G
  let ε : MonoidAlgebra k G →ₐ[k] k := lift k k G 1
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (A.map ε).mulVecLin
    (LinearMap.ker_eq_bot'.2 hA)
  have hL : LinearMap.toMatrix' g * A.map ε = 1 := by
    rw [← LinearMap.toMatrix'_id, ← hg, LinearMap.toMatrix'_comp]
    exact congrArg _ (LinearMap.toMatrix'_toLin' _).symm
  set L := (LinearMap.toMatrix' g).map (algebraMap k (MonoidAlgebra k G)) with hLdef
  have hmap : (L * A).map ε = 1 := by
    rw [Matrix.map_mul, hLdef, Matrix.map_map, ← hL]
    congr 1
    ext i j
    exact ε.commutes _
  have hdet : (L * A).det ≠ 0 := by
    intro h0
    have h1 := AlgHom.map_det ε (L * A)
    rw [h0, map_zero, AlgHom.mapMatrix_apply, hmap, det_one] at h1
    exact zero_ne_one h1
  exact eq_zero_of_mulVec_eq_zero hdet (by rw [← mulVec_mulVec, hx, mulVec_zero])

/-- Strebel's lemma descends along injective homomorphisms. -/
theorem AugmentationInjective.of_injective {G G' : Type*} [Group G] [Group G']
    (φ : G →* G') (hφ : Injective φ) (h : AugmentationInjective k G') :
    AugmentationInjective k G := by
  intro m n A hA x hx
  let Φ := mapDomainRingHom k φ
  have hε : (A.map Φ).map (lift k k G' 1) = A.map (lift k k G 1) := by
    have : (lift k k G' 1).comp (mapDomainAlgHom k k φ) = lift k k G 1 := by
      ext; simp
    rw [Matrix.map_map, ← this]
    rfl
  have := h (A.map Φ) (by rwa [hε]) (Φ ∘ x) (funext fun i => by
    rw [← RingHom.map_mulVec, hx]; simp)
  exact funext fun j => mapDomain_injective hφ ((congrFun this j).trans (map_zero Φ).symm)

section Extension

variable {G Q : Type*} [Group G] [Group Q]

/-- The component of an element of `k[G]` in the coset `g * f.ker`, moved to `k[f.ker]`. -/
private noncomputable def cosetPart (f : G →* Q) (g : G) :
    MonoidAlgebra k G →+ MonoidAlgebra k f.ker :=
  comapDomainAddMonoidHom (fun a : f.ker => g * a)
    fun _ _ hab => Subtype.ext (mul_left_cancel hab)

variable (f : G →* Q)

private theorem cosetPart_single_mem {g h : G} (hgh : f h = f g) (r : k) :
    cosetPart f g (single h r) =
      single (⟨g⁻¹ * h, by simp [MonoidHom.mem_ker, hgh]⟩ : f.ker) r := by
  let a : f.ker := ⟨g⁻¹ * h, by simp [MonoidHom.mem_ker, hgh]⟩
  have hga : g * a = h := mul_inv_cancel_left g h
  have := comapDomain_single_map (fun a : f.ker => g * a)
    (fun _ _ hab => Subtype.ext (mul_left_cancel hab)) a r
  simp only [hga] at this
  exact this

private theorem cosetPart_single_notMem {g h : G} (hgh : f h ≠ f g) (r : k) :
    cosetPart f g (single h r) = 0 := by
  refine comapDomain_single_of_not_mem_range ?_ fun _ _ hab => Subtype.ext (mul_left_cancel hab)
  rintro ⟨a, rfl⟩
  simp [MonoidHom.mem_ker.1 a.2] at hgh

private theorem cosetPart_mul (g : G) (r : MonoidAlgebra k G) (y : MonoidAlgebra k f.ker) :
    cosetPart f g (r * mapDomainRingHom k f.ker.subtype y) = cosetPart f g r * y := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | single h c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [mul_add, map_add, ha, hb]
    | single a d =>
      have hfa : f (h * a) = f h := by simp [MonoidHom.mem_ker.1 a.2]
      rw [mapDomainRingHom_apply, mapDomain_single, Subgroup.coe_subtype, single_mul_single]
      by_cases hgh : f h = f g
      · rw [cosetPart_single_mem f (hfa.trans hgh), cosetPart_single_mem f hgh,
          single_mul_single]
        congr 1
        exact Subtype.ext (by simp [mul_assoc])
      · rw [cosetPart_single_notMem f hgh, cosetPart_single_notMem f (by rwa [hfa]), zero_mul]

private theorem augmentation_cosetPart (g : G) (r : MonoidAlgebra k G) :
    lift k k f.ker 1 (cosetPart f g r) = (mapDomain f r).coeff (f g) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb, mapDomain_add]
  | single h c =>
    by_cases hgh : f h = f g
    · simp [cosetPart_single_mem f hgh, hgh]
    · simp [cosetPart_single_notMem f hgh, Ne.symm hgh]

/-- An element of `k[G]` is the sum of its parts in the cosets that its support meets. -/
private theorem sum_cosetPart {s : Q → G} (hs : ∀ q, f (s q) = q) {S : Finset Q}
    {r : MonoidAlgebra k G} (hS : ∀ h ∈ r.coeff.support, f h ∈ S) :
    ∑ q ∈ S, single (s q) 1 * mapDomainRingHom k f.ker.subtype (cosetPart f (s q) r) = r := by
  classical
  have hsum : r = ∑ h ∈ r.coeff.support, single h (r.coeff h) := (sum_coeff_single r).symm
  conv_rhs => rw [hsum]
  conv_lhs =>
    enter [2, q]
    rw [hsum, map_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.sum_eq_single_of_mem (f h) (hS h hh) fun q _ hq => by
    rw [cosetPart_single_notMem f (by rw [hs]; exact Ne.symm hq), map_zero, mul_zero]]
  rw [cosetPart_single_mem f (hs (f h)).symm, mapDomainRingHom_apply, mapDomain_single,
    single_mul_single]
  simp

/-- Strebel's lemma is inherited by extensions. -/
theorem AugmentationInjective.extension (hf : Surjective f) (hQ : AugmentationInjective k Q)
    (hN : AugmentationInjective k f.ker) : AugmentationInjective k G := by
  intro m n A hA x hx
  classical
  let s := surjInv hf
  have hs : ∀ q, f (s q) = q := surjInv_eq hf
  let Qx : Finset Q := Finset.univ.biUnion fun j => (x j).coeff.support.image f
  let Qy : Finset Q := Finset.univ.biUnion fun ijq : Fin m × Fin n × Qx =>
    (A ijq.1 ijq.2.1 * single (s ijq.2.2) 1).coeff.support.image f
  let B : Matrix (Fin m × Qy) (Fin n × Qx) (MonoidAlgebra k f.ker) :=
    fun ip jq => cosetPart f (s ip.2) (A ip.1 jq.1 * single (s jq.2) 1)
  have hdec : ∀ j, ∑ q : Qx, single (s q) 1 *
      mapDomainRingHom k f.ker.subtype (cosetPart f (s q) (x j)) = x j := fun j => by
    rw [Finset.sum_coe_sort Qx fun q => single (s q) 1 *
      mapDomainRingHom k f.ker.subtype (cosetPart f (s q) (x j))]
    exact sum_cosetPart f hs fun h hh =>
      Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem f hh⟩
  suffices h0 : (fun jq : Fin n × Qx => cosetPart f (s jq.2) (x jq.1)) = 0 by
    funext j
    rw [← hdec j]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [show cosetPart f (s q) (x j) = 0 from congrFun h0 (j, q), map_zero, mul_zero]
  refine hN.eq_zero B ?_ ?_
  · intro v hv
    let u : Fin n → MonoidAlgebra k Q := fun j => ∑ q : Qx, single (q : Q) (v (j, q))
    let F := mapDomainRingHom k f
    have hAF : (A.map F).map (lift k k Q 1) = A.map (lift k k G 1) := by
      have : (lift k k Q 1).comp (mapDomainAlgHom k k f) = lift k k G 1 := by
        ext; simp
      rw [Matrix.map_map, ← this]
      rfl
    have hu : u = 0 := by
      refine hQ (A.map F) (by rwa [hAF]) u (funext fun i => ?_)
      refine coeff_injective (Finsupp.ext fun p => ?_)
      have hval : ∀ j (q : Qx), (F (A i j) * single (q : Q) (v (j, q))).coeff p =
          (mapDomain f (A i j * single (s q) 1)).coeff p * v (j, q) := fun j q => by
        rw [mapDomain_mul, mapDomain_single, hs, coeff_mul_single_apply, coeff_mul_single_apply,
          mul_one]
        rfl
      simp only [mulVec, dotProduct, Matrix.map_apply, u, Finset.mul_sum, coeff_sum,
        Finsupp.finsetSum_apply, hval, Pi.zero_apply, coeff_zero, Finsupp.coe_zero]
      by_cases hp : p ∈ Qy
      · have hB : ∀ j (q : Qx), B.map (lift k k f.ker 1) (i, ⟨p, hp⟩) (j, q) =
            (mapDomain f (A i j * single (s q) 1)).coeff p := fun j q =>
          (augmentation_cosetPart f (s p) _).trans (by rw [hs])
        have := congrFun hv (i, ⟨p, hp⟩)
        simp only [mulVec, dotProduct, Fintype.sum_prod_type, hB] at this
        exact this
      · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun q _ => ?_
        rw [coeff_mapDomain, Finsupp.notMem_support_iff.1 fun hmem => hp (Finset.mem_biUnion.2
          ⟨(i, j, q), Finset.mem_univ _, Finsupp.mapDomain_support hmem⟩), zero_mul]
    funext ⟨j, q⟩
    have := congrArg (fun w => w.coeff (q : Q)) (congrFun hu j)
    simpa [u, Finsupp.single_apply, Subtype.coe_inj] using this
  · funext ⟨i, p⟩
    calc (B *ᵥ fun jq : Fin n × Qx => cosetPart f (s jq.2) (x jq.1)) (i, p)
        = ∑ j, ∑ q : Qx, cosetPart f (s p) (A i j * (single (s q) 1 *
            mapDomainRingHom k f.ker.subtype (cosetPart f (s q) (x j)))) := by
          simp only [mulVec, dotProduct, Fintype.sum_prod_type, B, ← mul_assoc, cosetPart_mul]
      _ = cosetPart f (s p) ((A *ᵥ x) i) := by
          simp only [← map_sum, ← Finset.mul_sum, hdec]
          rfl
      _ = 0 := by rw [hx, Pi.zero_apply, map_zero]

end Extension

/-- **Strebel's lemma**: a group with a finite subnormal series with torsion-free abelian
quotients reflects injectivity of matrices along the augmentation. -/
theorem augmentationInjective_of_series {G : Type*} [Group G] (N : ℕ) (H : ℕ → Subgroup G)
    (h0 : H 0 = ⊤) (hN : H N = ⊥) (hnormal : ∀ i < N, ((H (i + 1)).subgroupOf (H i)).Normal)
    (hcomm : ∀ i < N, ∀ a ∈ H i, ∀ b ∈ H i, (a * b)⁻¹ * (b * a) ∈ H (i + 1))
    (htf : ∀ i < N, ∀ a ∈ H i, ∀ d ≠ 0, a ^ d ∈ H (i + 1) → a ∈ H (i + 1)) :
    AugmentationInjective k G := by
  suffices h : ∀ d i, d + i = N → AugmentationInjective k (H i) by
    refine (h N 0 (add_zero N)).of_injective ((MonoidHom.id G).codRestrict (H 0) ?_) ?_
    · simp [h0]
    · exact fun a b hab => congrArg Subtype.val hab
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = N := by omega
    have : Subsingleton (H i) := by
      rw [hN]
      infer_instance
    let : CommGroup (H i) :=
      { (inferInstance : Group (H i)) with mul_comm := fun _ _ => Subsingleton.elim _ _ }
    exact augmentationInjective_of_commGroup _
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
    refine AugmentationInjective.extension (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
      (augmentationInjective_of_commGroup _) ?_
    have hker : (QuotientGroup.mk' K).ker = K := QuotientGroup.ker_mk' K
    refine (ih (i + 1) (by omega)).of_injective
      (((H i).subtype.comp (QuotientGroup.mk' K).ker.subtype).codRestrict (H (i + 1))
        fun a => ?_) fun a b hab => ?_
    · exact hker.le a.2
    · exact Subtype.ext (Subtype.ext (congrArg Subtype.val hab :))

end TopologicalFour
