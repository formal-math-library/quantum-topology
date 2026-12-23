/-
Extensions of the integers and of the infinite dihedral group by a lattice of rank two.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Code

/-!
# Recognition of Sol groups

An extension of the infinite dihedral group by `ℤ²` without involutions is the group of a code
or has a cyclic normal subgroup in the lattice.  So is an extension of `ℤ` by `ℤ²`, unless its
monodromy has determinant one and trace `-1`, `0` or `1`.

## Main results

* `LowDimensionalTopology.Sol.exists_code_or_normal_or_elliptic_of_int`
* `LowDimensionalTopology.Sol.exists_code_or_normal_of_dihedral`
-/

open Matrix Multiplicative DihedralGroup NormalSurfaces.Conjugacy

namespace LowDimensionalTopology.Sol

variable {G : Type*} [Group G]

/-- **An element kept or inverted by generators spans a normal subgroup.** -/
theorem normal_zpowers_of_closure {S : Set G} (hS : Subgroup.closure S = ⊤) {t : G}
    (h : ∀ s ∈ S, s * t * s⁻¹ = t ∨ s * t * s⁻¹ = t⁻¹) : (Subgroup.zpowers t).Normal := by
  have key : ∀ g : G, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t⁻¹ := fun g => by
    have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs => exact h s hs
    | one => simp
    | mul x y _ _ hx hy =>
      rw [show x * y * t * (x * y)⁻¹ = x * (y * t * y⁻¹) * x⁻¹ by group]
      rcases hy with e | e <;> rw [e]
      · exact hx
      · rw [← conj_inv]
        rcases hx with e' | e' <;> rw [e'] <;> simp
    | inv x _ hx =>
      rcases hx with e | e
      · exact Or.inl (by nth_rw 1 [← e]; group)
      · refine Or.inr (inv_injective ?_)
        nth_rw 2 [inv_inv]
        calc (x⁻¹ * t * x⁻¹⁻¹)⁻¹ = x⁻¹ * t⁻¹ * x := by group
          _ = t := by rw [← e]; group
  refine ⟨fun n ⟨k, hk⟩ g => ?_⟩
  have hk : t ^ k = n := hk
  rw [← hk, ← conj_zpow]
  rcases key g with e | e <;> rw [e]
  · exact ⟨k, rfl⟩
  · exact ⟨-k, by simp⟩

/-- **A map of two extensions by lattices that is invertible on the lattices and the identity on
the quotients is bijective.** -/
theorem bijective_of_extension {G' Q : Type*} [Group G'] [Group Q]
    {ι : Multiplicative Vec →* G} {π : G →* Q} {ι' : Multiplicative Vec →* G'} {π' : G' →* Q}
    (hker : ∀ g, π g = 1 → ∃ v : Vec, ι (ofAdd v) = g) (hsurj : Function.Surjective π)
    (hinj' : Function.Injective ι') (hker' : ∀ g, π' g = 1 → ∃ v : Vec, ι' (ofAdd v) = g)
    (f : G →* G') {M N : Matrix (Fin 2) (Fin 2) ℤ} (hMN : M * N = 1) (hNM : N * M = 1)
    (hf : ∀ v : Vec, f (ι (ofAdd v)) = ι' (ofAdd (M *ᵥ v))) (hπ : π'.comp f = π) :
    Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_one f).2 fun g hg => ?_, fun y => ?_⟩
  · obtain ⟨v, rfl⟩ := hker g (by rw [← hπ, MonoidHom.comp_apply, hg, map_one])
    rw [hf, ← map_one ι', hinj'.eq_iff, ← ofAdd_zero, ofAdd.injective.eq_iff] at hg
    have hv : v = 0 := by
      rw [← one_mulVec v, ← hNM, ← mulVec_mulVec, hg, mulVec_zero]
    rw [hv, ofAdd_zero, map_one]
  · obtain ⟨g, hg⟩ := hsurj (π' y)
    obtain ⟨v, hv⟩ := hker' ((f g)⁻¹ * y) (by
      rw [map_mul, map_inv, ← MonoidHom.comp_apply π' f, hπ, hg, inv_mul_cancel])
    refine ⟨g * ι (ofAdd (N *ᵥ v)), ?_⟩
    rw [map_mul, hf, mulVec_mulVec, hMN, one_mulVec, hv, mul_inv_cancel_left]

section Lattice

variable {Q : Type*} [Group Q] {ι : Multiplicative Vec →* G} {π : G →* Q}
  (hinj : Function.Injective ι) (hex : ∀ g, π g = 1 ↔ ∃ v : Vec, ι (ofAdd v) = g)
include hinj hex

/-- Conjugation of the lattice is linear. -/
theorem exists_conjMatrix (g : G) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
    ∀ v : Vec, g * ι (ofAdd v) * g⁻¹ = ι (ofAdd (M *ᵥ v)) := by
  have h0 : ∀ v : Vec, π (ι (ofAdd v)) = 1 := fun v => (hex _).2 ⟨v, rfl⟩
  choose f hf using fun v : Vec =>
    (hex (g * ι (ofAdd v) * g⁻¹)).1 (by rw [map_mul, map_mul, h0, mul_one, map_inv, mul_inv_cancel])
  let fl : Vec →+ Vec := AddMonoidHom.mk' f fun v w => ofAdd.injective (hinj (by
    rw [hf, ofAdd_add, ofAdd_add, map_mul, map_mul, hf, hf]
    group))
  refine ⟨LinearMap.toMatrix' fl.toIntLinearMap, fun v => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exact (hf v).symm

omit hex in
/-- The conjugations compose. -/
theorem conjMatrix_mul {g k : G} {M N P : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : ∀ v : Vec, g * ι (ofAdd v) * g⁻¹ = ι (ofAdd (M *ᵥ v)))
    (hN : ∀ v : Vec, k * ι (ofAdd v) * k⁻¹ = ι (ofAdd (N *ᵥ v)))
    (hP : ∀ v : Vec, g * k * ι (ofAdd v) * (g * k)⁻¹ = ι (ofAdd (P *ᵥ v))) : M * N = P := by
  refine matrix_eq_of_mulVec fun v => ofAdd.injective (hinj ?_)
  rw [← mulVec_mulVec, ← hM, ← hN, ← hP]
  group

/-- The conjugations are invertible. -/
theorem isUnit_det_conjMatrix {g : G} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : ∀ v : Vec, g * ι (ofAdd v) * g⁻¹ = ι (ofAdd (M *ᵥ v))) : IsUnit M.det := by
  obtain ⟨N, hN⟩ := exists_conjMatrix hinj hex g⁻¹
  have h := conjMatrix_mul hinj hM hN (P := 1) fun v => by simp
  exact IsUnit.of_mul_eq_one N.det (by rw [← det_mul, h, det_one])

omit hinj hex in
/-- A common eigenvector of the conjugations of elements that generate modulo the lattice spans a
normal subgroup. -/
theorem normal_zpowers_of_eigenvector {S : Set G}
    (hS : Subgroup.closure (Set.range ι ∪ S) = ⊤) {v : Vec}
    (h : ∀ s ∈ S, ∃ M : Matrix (Fin 2) (Fin 2) ℤ, (M *ᵥ v = v ∨ M *ᵥ v = -v) ∧
      ∀ w : Vec, s * ι (ofAdd w) * s⁻¹ = ι (ofAdd (M *ᵥ w))) :
    (Subgroup.zpowers (ι (ofAdd v))).Normal := by
  refine normal_zpowers_of_closure hS ?_
  rintro s (⟨w, rfl⟩ | hs)
  · exact Or.inl (by rw [← map_mul, ← map_inv, ← map_mul, mul_comm w, mul_inv_cancel_right])
  · obtain ⟨M, hMv, hM⟩ := h s hs
    rw [hM]
    rcases hMv with e | e <;> rw [e]
    · exact Or.inl rfl
    · exact Or.inr (by rw [ofAdd_neg, map_inv])

omit hinj in
/-- Elements whose images generate the quotient generate together with the lattice. -/
theorem closure_lattice_union {S : Set G} (hS : Subgroup.closure (π '' S) = ⊤) :
    Subgroup.closure (Set.range ι ∪ S) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun g => ?_
  have hg : π g ∈ (Subgroup.closure S).map π := by
    rw [MonoidHom.map_closure, hS]
    exact Subgroup.mem_top _
  obtain ⟨k, hk, e⟩ := hg
  obtain ⟨v, hv⟩ := (hex (k⁻¹ * g)).1 (by rw [map_mul, map_inv, e, inv_mul_cancel])
  rw [show g = k * (k⁻¹ * g) by group, ← hv]
  exact mul_mem (Subgroup.closure_mono Set.subset_union_right hk)
    (Subgroup.subset_closure (Or.inl ⟨_, rfl⟩))

end Lattice

/-- An invertible matrix that is not hyperbolic is elliptic or has an eigenvalue one or minus
one. -/
theorem elliptic_or_eigenvector {a : Quad} (hd : IsUnit (matrixOf a).det)
    (ha : ¬ IsBundleData a) : (matrixOf a).det = 1 ∧ |(matrixOf a).trace| ≤ 1 ∨
      ∃ v : Vec, v ≠ 0 ∧ (matrixOf a *ᵥ v = v ∨ matrixOf a *ᵥ v = -v) := by
  set A := matrixOf a
  simp only [IsBundleData, not_or, not_and, not_lt, not_not] at ha
  have hsub : ∀ s : ℤ, (A - s • (1 : Matrix (Fin 2) (Fin 2) ℤ)).det =
      A.det - s * A.trace + s * s := fun s => by
    simp only [det_fin_two, trace_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      one_apply_eq, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring
  have heig : ∀ s : ℤ, (A - s • 1).det = 0 → ∃ v : Vec, v ≠ 0 ∧ A *ᵥ v = s • v := fun s h => by
    obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.2 h
    exact ⟨v, hv, by rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at e⟩
  have fixed : A.det - A.trace + 1 = 0 →
      ∃ v : Vec, v ≠ 0 ∧ (A *ᵥ v = v ∨ A *ᵥ v = -v) := fun h => by
    obtain ⟨v, hv, e⟩ := heig 1 (by rw [hsub]; linarith)
    exact ⟨v, hv, Or.inl (by rwa [one_smul] at e)⟩
  rcases Int.isUnit_iff.1 hd with hd | hd
  · have ht : -2 ≤ A.trace ∧ A.trace ≤ 2 := abs_le.1 (ha.1 hd)
    obtain ht' | ht' | ht' : A.trace = -2 ∨ A.trace = 2 ∨ -1 ≤ A.trace ∧ A.trace ≤ 1 := by omega
    · right
      obtain ⟨v, hv, e⟩ := heig (-1) (by rw [hsub, ht', hd]; ring)
      exact ⟨v, hv, Or.inr (by rwa [neg_one_smul] at e)⟩
    · exact Or.inr (fixed (by rw [ht', hd]; ring))
    · exact Or.inl ⟨hd, abs_le.2 ht'⟩
  · exact Or.inr (fixed (by rw [ha.2 hd, hd]; ring))

/-- **An extension of `ℤ` by `ℤ²` is the group of a code, has a cyclic normal subgroup in the
lattice, or has an elliptic monodromy.** -/
theorem exists_code_or_normal_or_elliptic_of_int {ι : Multiplicative Vec →* G}
    {π : G →* Multiplicative ℤ} (hinj : Function.Injective ι) (hsurj : Function.Surjective π)
    (hex : ∀ g, π g = 1 ↔ ∃ v : Vec, ι (ofAdd v) = g) :
    (∃ c, isSolCode c = true ∧ Nonempty (listedGroup (solPresentation c) ≃* G)) ∨
      (∃ v : Vec, v ≠ 0 ∧ (Subgroup.zpowers (ι (ofAdd v))).Normal) ∨
      ∃ (t : G) (A : Matrix (Fin 2) (Fin 2) ℤ), π t = ofAdd 1 ∧ A.det = 1 ∧ |A.trace| ≤ 1 ∧
        ∀ v : Vec, t * ι (ofAdd v) * t⁻¹ = ι (ofAdd (A *ᵥ v)) := by
  obtain ⟨t, ht⟩ := hsurj (ofAdd 1)
  obtain ⟨A, hA⟩ := exists_conjMatrix hinj hex t
  have hunit := isUnit_det_conjMatrix hinj hex hA
  obtain ⟨a, rfl⟩ : ∃ a : Quad, matrixOf a = A := ⟨entriesOf A, matrixOf_entriesOf A⟩
  by_cases ha : IsBundleData a
  · left
    refine ⟨(false, a), (isSolCode_iff _).2 (by simpa using ha), ?_⟩
    obtain ⟨ιa, πa, act, h, -, hι0, hι1, hπt⟩ := exists_bundleExtension ha
    obtain ⟨f, hf0, hf1, hf2⟩ := exists_bundleHom (a := a) (x := ι (ofAdd ![1, 0]))
      (y := ι (ofAdd ![0, 1])) (t := t) (by
        obtain ⟨hc0, hc1⟩ := mulVec_basis (matrixOf a)
        refine ⟨(Commute.all _ _).map ι, ?_, ?_⟩
        all_goals rw [hA, lattice_zpow, lattice_zpow, ← map_mul, ← ofAdd_add]
        · rw [hc0, ← vec_eq ![matrixOf a 0 0, matrixOf a 1 0]]; simp
        · rw [hc1, ← vec_eq ![matrixOf a 0 1, matrixOf a 1 1]]; simp)
    have hfι : ∀ v : Vec, f (ιa (ofAdd v)) = ι (ofAdd ((1 : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v)) :=
      fun v => by
        rw [one_mulVec]
        exact DFunLike.congr_fun (latticeMap_ext (φ := f.comp ιa) (ψ := ι) (by simp [hι0, hf0])
          (by simp [hι1, hf1])) (ofAdd v)
    refine ⟨MulEquiv.ofBijective f (bijective_of_extension (fun g => (h.exact g).1) h.surjective
      hinj (fun g => (hex g).1) f (one_mul 1) (one_mul 1) hfι (hom_ext_gen fun k hk => ?_))⟩
    have hk3 : k < 3 := hk
    rw [MonoidHom.comp_apply]
    interval_cases k
    · rw [hf0, (hex _).2 ⟨_, rfl⟩, ← hι0, h.map_lattice]
    · rw [hf1, (hex _).2 ⟨_, rfl⟩, ← hι1, h.map_lattice]
    · rw [hf2, ht, hπt]
  right
  have hgen : Subgroup.closure (π '' {t}) = ⊤ := by
    rw [Set.image_singleton, ht, ← Subgroup.zpowers_eq_closure]
    exact (Subgroup.eq_top_iff' _).2 fun k => ⟨toAdd k, by
      show ofAdd (1 : ℤ) ^ toAdd k = k
      rw [← ofAdd_zsmul]; simp⟩
  have hS := closure_lattice_union hex hgen
  rcases elliptic_or_eigenvector hunit ha with ⟨hd, htr⟩ | ⟨v, hv, hAv⟩
  · exact Or.inr ⟨t, _, ht, hd, htr, hA⟩
  · exact Or.inl ⟨v, hv, normal_zpowers_of_eigenvector hS fun s hs => by
      rw [Set.mem_singleton_iff] at hs
      exact ⟨_, hAv, hs ▸ hA⟩⟩

/-- **An involution with a fixed vector off the doubles is one or is standard in a basis** whose
first vector is a double plus the fixed one. -/
theorem eq_one_or_exists_reflection_basis {R : Matrix (Fin 2) (Fin 2) ℤ} {u : Vec}
    (hR : R * R = 1) (hu : R *ᵥ u = u) (hfree : ∀ v : Vec, v + R *ᵥ v + u ≠ 0) :
    R = 1 ∨ ∃ P : Matrix (Fin 2) (Fin 2) ℤ, P.det = 1 ∧
      R *ᵥ (P *ᵥ ![1, 0]) = P *ᵥ ![1, 0] ∧ R *ᵥ (P *ᵥ ![0, 1]) = -(P *ᵥ ![0, 1]) ∧
      ∃ w : Vec, w + R *ᵥ w + u = P *ᵥ ![1, 0] := by
  by_cases h1 : R = 1
  · exact Or.inl h1
  right
  have e00 := congrFun (congrFun hR 0) 0
  have e01 := congrFun (congrFun hR 0) 1
  have e10 := congrFun (congrFun hR 1) 0
  have e11 := congrFun (congrFun hR 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have htr : R 0 0 + R 1 1 = 0 := by
    by_contra hne
    have hb : R 0 1 = 0 := (mul_eq_zero.1 (show R 0 1 * (R 0 0 + R 1 1) = 0 by
      linear_combination e01)).resolve_right hne
    have hc : R 1 0 = 0 := (mul_eq_zero.1 (show R 1 0 * (R 0 0 + R 1 1) = 0 by
      linear_combination e10)).resolve_right hne
    rw [hb, zero_mul, add_zero] at e00
    rw [hb, mul_zero, zero_add] at e11
    rcases Int.eq_one_or_neg_one_of_mul_eq_one e00 with ha | ha <;>
      rcases Int.eq_one_or_neg_one_of_mul_eq_one e11 with hd | hd
    · exact h1 (by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd])
    · exact hne (by rw [ha, hd]; rfl)
    · exact hne (by rw [ha, hd]; rfl)
    · have hneg : R = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
      refine hfree 0 ?_
      rw [hneg, neg_mulVec, one_mulVec, neg_eq_iff_add_eq_zero] at hu
      have : u = 0 := funext fun i => by
        have := congrFun hu i
        simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
        omega
      simp [this]
  have hfix : (R - 1).det = 0 := by
    simp [det_fin_two]
    linear_combination R 0 0 * htr - e00 - htr
  obtain ⟨z, hz, hRz⟩ := exists_mulVec_eq_zero_iff.2 hfix
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hRz
  obtain ⟨x, y, hco, g, hg0, hgx, hgy⟩ : ∃ x y : ℤ, IsCoprime x y ∧ ∃ g : ℤ, g ≠ 0 ∧
      z 0 = x * g ∧ z 1 = y * g := by
    have hpos : 0 < Int.gcd (z 0) (z 1) := Int.gcd_pos_iff.2 (by
      by_contra! h
      exact hz (funext fun i => by fin_cases i <;> simp [h.1, h.2]))
    obtain ⟨g, x, y, hg, hco, e0, e1⟩ := Int.exists_gcd_one' hpos
    exact ⟨x, y, Int.isCoprime_iff_gcd_eq_one.2 hco, g, by omega, e0, e1⟩
  obtain ⟨s, t, hst⟩ := hco
  have hRf : R *ᵥ ![x, y] = ![x, y] := by
    have e : z = g • ![x, y] := funext fun i => by fin_cases i <;> simp [hgx, hgy, mul_comm]
    rw [e, mulVec_smul] at hRz
    exact smul_right_injective Vec hg0 hRz
  set r := R *ᵥ ![-t, s] with hr
  have hrot : x * r 1 - y * r 0 = -1 := by
    have f0 := congrFun hRf 0
    have f1 := congrFun hRf 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      at f0 f1
    simp [hr, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination -s * f0 - t * f1 + (s * x + t * y) * htr - hst
  obtain ⟨n, hn⟩ : ∃ n : ℤ, r = n • ![x, y] - ![-t, s] := by
    refine ⟨s * r 0 + t * r 1, funext fun i => ?_⟩
    fin_cases i <;> simp
    · linear_combination -r 0 * hst - t * hrot
    · linear_combination -r 1 * hst + s * hrot
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, u = k • ![x, y] := by
    have e : u = (s * u 0 + t * u 1) • ![x, y] + (x * u 1 - y * u 0) • ![-t, s] :=
      funext fun i => by
        fin_cases i <;> simp
        · linear_combination -u 0 * hst
        · linear_combination -u 1 * hst
    have hm : x * u 1 - y * u 0 = 0 := by
      set k₀ := s * u 0 + t * u 1
      set m₀ := x * u 1 - y * u 0
      have e' := hu
      rw [e, mulVec_add, mulVec_smul, mulVec_smul, hRf, ← hr, hn] at e'
      have h0 := congrFun e' 0
      have h1 := congrFun e' 1
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      have : 2 * m₀ = 0 := by linear_combination y * h0 - x * h1 - 2 * m₀ * hst
      omega
    exact ⟨_, by rw [hm, zero_smul, add_zero] at e; exact e⟩
  have key : ∀ i l : ℤ, (i • ![x, y] + l • ![-t, s]) + R *ᵥ (i • ![x, y] + l • ![-t, s]) +
      k • ![x, y] = (2 * i + l * n + k) • ![x, y] := fun i l => by
    rw [mulVec_add, mulVec_smul, mulVec_smul, hRf, ← hr, hn]
    module
  have hne : ∀ i l : ℤ, 2 * i + l * n + k ≠ 0 := fun i l e => hfree _ (by rw [key, e, zero_smul])
  have h₁ := hne (-((n + k) / 2)) 1
  have h₀ := hne (-(k / 2)) 0
  rw [one_mul] at h₁
  rw [zero_mul, add_zero] at h₀
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have hP0 : (!![x, -t - m * x; y, s - m * y] : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = ![x, y] :=
    (mulVec_basis _).1.trans (by simp)
  have hP1 : (!![x, -t - m * x; y, s - m * y] : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1] =
      ![-t, s] - m • ![x, y] := (mulVec_basis _).2.trans (by simp)
  refine ⟨!![x, -t - m * x; y, s - m * y], ?_, by rw [hP0, hRf], ?_,
    (-(k / 2)) • ![x, y] + (0 : ℤ) • ![-t, s], ?_⟩
  · rw [det_fin_two_of]; linear_combination hst
  · rw [hP1, mulVec_sub, mulVec_smul, hRf, ← hr, hn]
    module
  · rw [key, hP0, zero_mul, add_zero]
    conv_rhs => rw [← one_smul ℤ ![x, y]]
    congr 1
    omega

/-- The reflections `sr 0` and `sr 1` generate the infinite dihedral group. -/
theorem closure_reflections :
    Subgroup.closure ({sr 0, sr 1} : Set (DihedralGroup 0)) = ⊤ := by
  set K := Subgroup.closure ({sr 0, sr 1} : Set (DihedralGroup 0))
  have h0 : (sr 0 : DihedralGroup 0) ∈ K := Subgroup.subset_closure (Or.inl rfl)
  have h1 : (sr 1 : DihedralGroup 0) ∈ K := Subgroup.subset_closure (Or.inr rfl)
  have hr : (r 1 : DihedralGroup 0) ∈ K := by
    have := mul_mem h0 h1
    rwa [sr_mul_sr, sub_zero] at this
  have hall : ∀ k : ℤ, (r k : DihedralGroup 0) ∈ K := fun k => by
    have := zpow_mem hr k
    rw [r_one_zpow] at this
    exact this
  refine (Subgroup.eq_top_iff' _).2 ?_
  rintro (i | i)
  · exact hall i
  · have := mul_mem h0 (hall i)
    rwa [sr_mul_r, zero_add] at this

/-- **An extension of the infinite dihedral group by `ℤ²` without involutions is the group of a
code or has a cyclic normal subgroup in the lattice.** -/
theorem exists_code_or_normal_of_dihedral {ι : Multiplicative Vec →* G}
    {π : G →* DihedralGroup 0} (hinj : Function.Injective ι) (hsurj : Function.Surjective π)
    (hex : ∀ g, π g = 1 ↔ ∃ v : Vec, ι (ofAdd v) = g) (hfree : ∀ g : G, g * g = 1 → g = 1) :
    (∃ c, isSolCode c = true ∧ Nonempty (listedGroup (solPresentation c) ≃* G)) ∨
      ∃ v : Vec, v ≠ 0 ∧ (Subgroup.zpowers (ι (ofAdd v))).Normal := by
  have hπι : ∀ v : Vec, π (ι (ofAdd v)) = 1 := fun v => (hex _).2 ⟨v, rfl⟩
  have side : ∀ q : DihedralGroup 0, q * q = 1 → q ≠ 1 →
      ∃ (a : G) (R P : Matrix (Fin 2) (Fin 2) ℤ), π a = q ∧
        (∀ v : Vec, a * ι (ofAdd v) * a⁻¹ = ι (ofAdd (R *ᵥ v))) ∧
        (R = 1 ∨ P.det = 1 ∧ a * a = ι (ofAdd (P *ᵥ ![1, 0])) ∧
          R *ᵥ (P *ᵥ ![1, 0]) = P *ᵥ ![1, 0] ∧ R *ᵥ (P *ᵥ ![0, 1]) = -(P *ᵥ ![0, 1])) := by
    intro q hqq hq
    obtain ⟨a, ha⟩ := hsurj q
    obtain ⟨R, hR⟩ := exists_conjMatrix hinj hex a
    obtain ⟨u, hu⟩ := (hex (a * a)).1 (by rw [map_mul, ha, hqq])
    have hRR : R * R = 1 := conjMatrix_mul hinj hR hR fun v => by
      rw [← hu, ← map_mul, ← map_inv, ← map_mul, mul_inv_cancel_comm, one_mulVec]
    have hRu : R *ᵥ u = u := ofAdd.injective (hinj (by rw [← hR, hu]; group))
    have hsq : ∀ v : Vec, ι (ofAdd v) * a * (ι (ofAdd v) * a) =
        ι (ofAdd (v + R *ᵥ v + u)) := fun v => by
      rw [ofAdd_add, ofAdd_add, map_mul, map_mul, ← hR, hu]
      group
    have hno : ∀ v : Vec, v + R *ᵥ v + u ≠ 0 := fun v e => by
      have h := congrArg π (hfree (ι (ofAdd v) * a) (by rw [hsq, e, ofAdd_zero, map_one]))
      rw [map_mul, hπι, one_mul, ha, map_one] at h
      exact hq h
    rcases eq_one_or_exists_reflection_basis hRR hRu hno with h | ⟨P, hP, h0, h1, w, hw⟩
    · exact ⟨a, R, 1, ha, hR, Or.inl h⟩
    · refine ⟨ι (ofAdd w) * a, R, P, by rw [map_mul, hπι, one_mul, ha], fun v => ?_,
        Or.inr ⟨hP, by rw [hsq, hw], h0, h1⟩⟩
      rw [show ι (ofAdd w) * a * ι (ofAdd v) * (ι (ofAdd w) * a)⁻¹ =
        ι (ofAdd w) * (a * ι (ofAdd v) * a⁻¹) * (ι (ofAdd w))⁻¹ by group, hR, ← map_mul,
        ← map_inv, ← map_mul, mul_inv_cancel_comm]
  obtain ⟨a, R, P, ha, hR, hRcase⟩ :=
    side (sr 0) (sr_mul_self 0) (by rw [← r_zero]; nofun)
  obtain ⟨b, S, P', hb, hS, hScase⟩ :=
    side (sr 1) (sr_mul_self 1) (by rw [← r_zero]; nofun)
  have hgen : Subgroup.closure (π '' {a, b}) = ⊤ := by
    rw [Set.image_pair, ha, hb, closure_reflections]
  have hS' := closure_lattice_union hex hgen
  have hnormal : ∀ v : Vec, v ≠ 0 → (R *ᵥ v = v ∨ R *ᵥ v = -v) → (S *ᵥ v = v ∨ S *ᵥ v = -v) →
      ∃ v : Vec, v ≠ 0 ∧ (Subgroup.zpowers (ι (ofAdd v))).Normal := fun v hv h₀ h₁ =>
    ⟨v, hv, normal_zpowers_of_eigenvector hS' fun s hs => by
      rcases hs with rfl | hs
      · exact ⟨R, h₀, hR⟩
      · exact ⟨S, h₁, hs ▸ hS⟩⟩
  have hne : ∀ (M : Matrix (Fin 2) (Fin 2) ℤ) (v : Vec), M.det = 1 → v ≠ 0 → M *ᵥ v ≠ 0 :=
    fun M v hM hv e => one_ne_zero (hM ▸ exists_mulVec_eq_zero_iff.1 ⟨v, hv, e⟩)
  rcases hRcase with rfl | ⟨hP, haa, hR0, hR1⟩
  · right
    rcases hScase with rfl | ⟨hP', -, hS0, -⟩
    · exact hnormal ![1, 0] (by simp) (Or.inl (one_mulVec _)) (Or.inl (one_mulVec _))
    · exact hnormal _ (hne _ _ hP' (by simp)) (Or.inl (one_mulVec _)) (Or.inl hS0)
  rcases hScase with rfl | ⟨hP', hbb, hS0, hS1⟩
  · exact Or.inr (hnormal _ (hne _ _ hP (by simp)) (Or.inl hR0) (Or.inl (one_mulVec _)))
  obtain ⟨φ, hφ, hdet⟩ : ∃ φ : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ v : Vec, P *ᵥ (φ *ᵥ v) = P' *ᵥ v) ∧ φ.det = 1 :=
    ⟨P.adjugate * P', fun v => by rw [mulVec_mulVec, ← mul_assoc, mul_adjugate, hP, one_smul,
      one_mul], by rw [det_mul, det_adjugate, hP, hP']; simp⟩
  obtain ⟨hc0, hc1⟩ := mulVec_basis φ
  by_cases hz : φ 0 0 ≠ 0 ∧ φ 0 1 ≠ 0 ∧ φ 1 0 ≠ 0 ∧ φ 1 1 ≠ 0
  · left
    obtain ⟨c, rfl⟩ : ∃ c : Quad, matrixOf c = φ := ⟨entriesOf φ, matrixOf_entriesOf φ⟩
    have hc : IsSemiData c := ⟨Or.inl hdet, by simpa [matrixOf] using hz⟩
    refine ⟨(true, c), (isSolCode_iff _).2 (by simpa using hc), ?_⟩
    obtain ⟨ιc, πc, act, h, -, -, hι0, hι1, hπ0, hπ2⟩ := exists_semiExtension hc
    obtain ⟨hl, hr', hsq, hside⟩ := semiRelations_gen (a := c)
    have hcomb : ∀ v : Vec, (a * a) ^ v 0 * ι (ofAdd (P *ᵥ ![0, 1])) ^ v 1 =
        ι (ofAdd (P *ᵥ v)) := fun v => by
      rw [haa, lattice_zpow, lattice_zpow, ← map_mul, ← ofAdd_add, ← mulVec_smul, ← mulVec_smul,
        ← mulVec_add, vec_eq]
    obtain ⟨f, hf0, hf1, hf2, hf3⟩ := exists_semiHom (a := c) (x := a)
      (y := ι (ofAdd (P *ᵥ ![0, 1]))) (u := b) (w := ι (ofAdd (P' *ᵥ ![0, 1]))) (by
        refine ⟨by rw [hR, hR1, ofAdd_neg, map_inv], by rw [hS, hS1, ofAdd_neg, map_inv], ?_, ?_⟩
        · rw [hbb, ← hφ, hc0]; exact (hcomb ![_, _]).symm
        · rw [← hφ, hc1]; exact (hcomb ![_, _]).symm)
    have hfι : ∀ v : Vec, f (ιc (ofAdd v)) = ι (ofAdd (P *ᵥ v)) := fun v =>
      DFunLike.congr_fun (latticeMap_ext (φ := f.comp ιc) (ψ := ι.comp (mulVecHom P))
        (by simp [hι0, hf0, haa]) (by simp [hι1, hf1])) (ofAdd v)
    have h1 : πc (gen (semiPresentation c) 1) = 1 := by rw [← hι1, h.map_lattice]
    have h3 : πc (gen (semiPresentation c) 3) = 1 := by
      rw [hside, map_mul, map_zpow, map_zpow, map_mul, hπ0, sr_mul_self, h1]
      simp
    refine ⟨MulEquiv.ofBijective f (bijective_of_extension (fun g => (h.exact g).1) h.surjective
      hinj (fun g => (hex g).1) f (N := P.adjugate) (by rw [mul_adjugate, hP, one_smul])
      (by rw [adjugate_mul, hP, one_smul]) hfι (hom_ext_gen fun k hk => ?_))⟩
    have hk4 : k < 4 := hk
    rw [MonoidHom.comp_apply]
    interval_cases k
    · rw [hf0, ha, hπ0]
    · rw [hf1, hπι, h1]
    · rw [hf2, hb, hπ2]
    · rw [hf3, hπι, h3]
  right
  rw [det_fin_two] at hdet
  have one_side : ∀ x : ℤ, x = 1 ∨ x = -1 → ∀ w p : Vec, w = x • p → S *ᵥ w = w ∨ S *ᵥ w = -w →
      S *ᵥ p = p ∨ S *ᵥ p = -p := by
    intro x hx w p e he
    have e' : p = x • w := by rcases hx with rfl | rfl <;> simp [e]
    subst e'
    rw [mulVec_smul]
    rcases he with he | he <;> rw [he] <;> simp
  have unit_of : ∀ x y : ℤ, x * y = 1 ∨ x * y = -1 → x = 1 ∨ x = -1 := fun x y h =>
    Int.isUnit_iff.1 (isUnit_of_mul_isUnit_left (Int.isUnit_iff.2 h))
  have hP'0 : P' *ᵥ ![1, 0] = φ 0 0 • (P *ᵥ ![1, 0]) + φ 1 0 • (P *ᵥ ![0, 1]) := by
    rw [← hφ, hc0, ← mulVec_smul, ← mulVec_smul, ← mulVec_add]; simp
  have hP'1 : P' *ᵥ ![0, 1] = φ 0 1 • (P *ᵥ ![1, 0]) + φ 1 1 • (P *ᵥ ![0, 1]) := by
    rw [← hφ, hc1, ← mulVec_smul, ← mulVec_smul, ← mulVec_add]; simp
  simp only [not_and_or, not_not] at hz
  have hp := hne P ![1, 0] hP (by simp)
  have hq := hne P ![0, 1] hP (by simp)
  rcases hz with e | e | e | e
  · rw [e, zero_smul, zero_add] at hP'0
    refine hnormal _ hq (Or.inr hR1)
      (one_side (φ 1 0) (unit_of _ (φ 0 1) (Or.inr ?_)) _ _ hP'0 (Or.inl hS0))
    linear_combination -hdet + φ 1 1 * e
  · rw [e, zero_smul, zero_add] at hP'1
    refine hnormal _ hq (Or.inr hR1)
      (one_side (φ 1 1) (unit_of _ (φ 0 0) (Or.inl ?_)) _ _ hP'1 (Or.inr hS1))
    linear_combination hdet + φ 1 0 * e
  · rw [e, zero_smul, add_zero] at hP'0
    refine hnormal _ hp (Or.inl hR0)
      (one_side (φ 0 0) (unit_of _ (φ 1 1) (Or.inl ?_)) _ _ hP'0 (Or.inl hS0))
    linear_combination hdet + φ 0 1 * e
  · rw [e, zero_smul, add_zero] at hP'1
    refine hnormal _ hp (Or.inl hR0)
      (one_side (φ 0 1) (unit_of _ (φ 1 0) (Or.inr ?_)) _ _ hP'1 (Or.inr hS1))
    linear_combination -hdet + φ 0 0 * e

end LowDimensionalTopology.Sol
