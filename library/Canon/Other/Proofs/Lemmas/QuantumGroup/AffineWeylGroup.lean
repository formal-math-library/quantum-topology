import Canon.Other.Proofs.QuantumGroup.AffineWeylGroup
import Canon.Other.Proofs.QuantumGroup.WeylCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightForm

/-!
# Structure of the affine Weyl group

The affine Weyl group is the semidirect product of the Weyl group with the lattice of
translations: an affine transformation lies in it exactly when its linear part lies in the Weyl
group and its value at the origin is a translation.

## Main results

* `Canon.CartanDatum.mem_affineWeylGroup_iff`
* `Canon.CartanDatum.map_mem_affineTranslations`: the lattice of translations is invariant under
  the Weyl group.
-/

noncomputable section

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I) {l : ℕ}

/-- The symmetriser over the gcd of all of them is positive. -/
theorem div_symmetriserGcd_pos (i : I) : 0 < D.d i / D.symmetriserGcd :=
  Nat.div_pos (Nat.le_of_dvd (D.d_pos i) (D.symmetriserGcd_dvd i))
    (Nat.pos_of_dvd_of_pos (D.symmetriserGcd_dvd i) (D.d_pos i))

/-- The symmetrisers over their gcd symmetrise the Cartan matrix. -/
theorem div_symmetriserGcd_symmetrizable (i j : I) :
    ((D.d i / D.symmetriserGcd : ℕ) : ℤ) * D.a i j =
      ((D.d j / D.symmetriserGcd : ℕ) : ℤ) * D.a j i := by
  have hg : (D.symmetriserGcd : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.2 (Nat.pos_of_dvd_of_pos (D.symmetriserGcd_dvd i) (D.d_pos i)).ne'
  refine mul_left_cancel₀ hg ?_
  rw [← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
    Nat.mul_div_cancel' (D.symmetriserGcd_dvd i), Nat.mul_div_cancel' (D.symmetriserGcd_dvd j)]
  exact D.symmetrizable i j

/-- The number `l'_i = l' / gcd(l', d_i)` is the least `n` with `l' ∣ n d_i`. -/
theorem translationMultiple_dvd {i : I} {m : ℤ}
    (h : (reducedOrder l : ℤ) ∣ m * (D.d i / D.symmetriserGcd : ℕ)) :
    (D.translationMultiple l i : ℤ) ∣ m := by
  have h' : reducedOrder l ∣ m.natAbs * (D.d i / D.symmetriserGcd) := by
    have h'' := Int.natCast_dvd.1 h
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h''
  refine Int.natCast_dvd.2 ((Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _)
    (Nat.gcd_pos_of_pos_right _ (D.div_symmetriserGcd_pos i))).2 ?_)
  rw [mul_comm, ← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_left _ _) h'

/-- When some symmetriser is one, `l'_i` is `l'` over its greatest common divisor with `d_i`. -/
theorem translationMultiple_of_d_eq_one {j : I} (hj : D.d j = 1) (l : ℕ) (i : I) :
    D.translationMultiple l i = reducedOrder l / Nat.gcd (reducedOrder l) (D.d i) := by
  rw [translationMultiple, symmetriserGcd_eq_one j hj, Nat.div_one]

/-- In type `A` every `l'_i` is `l'`. -/
@[simp]
theorem translationMultiple_typeA (n l : ℕ) (i : Fin n) :
    (typeA n).translationMultiple l i = reducedOrder l := by
  rw [translationMultiple_of_d_eq_one _ (j := i) rfl, show (typeA n).d i = 1 from rfl,
    Nat.gcd_one_right, Nat.div_one]

/-- `l'` divides `l'_i d_i`. -/
theorem dvd_translationMultiple_mul (i : I) :
    (reducedOrder l : ℤ) ∣
      (D.translationMultiple l i : ℤ) * (D.d i / D.symmetriserGcd : ℕ) := by
  obtain ⟨y, hy⟩ := Nat.gcd_dvd_right (reducedOrder l) (D.d i / D.symmetriserGcd)
  refine Int.natCast_dvd_natCast.2 ⟨y, ?_⟩
  calc D.translationMultiple l i * (D.d i / D.symmetriserGcd)
      = D.translationMultiple l i *
          Nat.gcd (reducedOrder l) (D.d i / D.symmetriserGcd) * y := by rw [mul_assoc, ← hy]
    _ = reducedOrder l * y := by
      rw [translationMultiple, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

/-- The lattice of translations is invariant under the Weyl group. -/
theorem map_mem_affineTranslations {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hg : g ∈ D.weightLattice.weylGroup) {t : I → ℤ} (ht : t ∈ D.affineTranslations l) :
    g t ∈ D.affineTranslations l := by
  have hs : ∀ j, ∀ u ∈ D.affineTranslations l,
      D.weightLattice.reflection j u ∈ D.affineTranslations l := by
    intro j u hu
    induction hu using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [RootDatum.reflection_apply, map_zsmul, D.weightLattice.coroot_root]
      refine sub_mem (AddSubgroup.subset_closure ⟨i, rfl⟩) ?_
      obtain ⟨q, hq⟩ := D.translationMultiple_dvd (l := l) (i := j)
        (m := (D.translationMultiple l i : ℤ) * D.a j i) (by
          rw [mul_assoc, mul_comm (D.a j i), D.div_symmetriserGcd_symmetrizable j i, ← mul_assoc]
          exact (D.dvd_translationMultiple_mul i).mul_right _)
      rw [smul_eq_mul, hq, mul_comm, mul_smul]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self j)) q
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | neg x _ hx => simpa using neg_mem hx
  suffices h : ∀ u ∈ D.affineTranslations l,
      g u ∈ D.affineTranslations l ∧ g⁻¹ u ∈ D.affineTranslations l from (h t ht).1
  clear ht
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨j, rfl⟩ := h
    intro u hu
    refine ⟨hs j u hu, ?_⟩
    rw [show (D.weightLattice.reflection j)⁻¹ = D.weightLattice.reflection j from rfl]
    exact hs j u hu
  | one => exact fun u hu => ⟨hu, hu⟩
  | mul a b _ _ ha hb =>
    intro u hu
    rw [mul_inv_rev]
    exact ⟨(ha _ (hb u hu).1).1, (hb _ (ha u hu).2).2⟩
  | inv a _ ha =>
    intro u hu
    rw [inv_inv]
    exact ⟨(ha u hu).2, (ha u hu).1⟩

omit [Fintype I] in
theorem affineSimpleReflection_apply (i : I) (c : ℤ) (x : I → ℤ) :
    D.affineSimpleReflection i c x = x - (x i - c) • D.weightLattice.root i := by
  simp [affineSimpleReflection, RootDatum.reflection_apply, weightLattice, sub_smul]
  abel

omit [Fintype I] in
@[simp]
theorem affineSimpleReflection_linear (i : I) (c : ℤ) :
    (D.affineSimpleReflection i c).linear = D.weightLattice.reflection i :=
  LinearEquiv.ext fun _ => rfl

omit [Fintype I] in
/-- The simple reflections of the lattice belong to the affine Weyl group. -/
theorem affineSimpleReflection_zero (i : I) :
    D.affineSimpleReflection i 0 = (D.weightLattice.reflection i).toAffineEquiv :=
  AffineEquiv.ext fun x => by simp [affineSimpleReflection]

/-- The translations belong to the affine Weyl group. -/
theorem constVAdd_mem_affineWeylGroup {t : I → ℤ} (ht : t ∈ D.affineTranslations l) :
    AffineEquiv.constVAdd ℤ (I → ℤ) t ∈ D.affineWeylGroup l := by
  induction ht using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    set n : ℤ := (D.translationMultiple l i : ℤ)
    have h : ∀ k : ℤ, D.affineSimpleReflection i (k * n) ∈ D.affineWeylGroup l := fun k =>
      Subgroup.subset_closure ⟨(i, k), rfl⟩
    convert mul_mem (h 1) (h 0) using 1
    refine AffineEquiv.ext fun x => ?_
    funext j
    simp only [n, affineSimpleReflection_apply, AffineEquiv.coe_mul, Function.comp_apply,
      AffineEquiv.constVAdd_apply, vadd_eq_add, weightLattice, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, D.a_self]
    ring
  | zero => rw [AffineEquiv.constVAdd_zero, ← AffineEquiv.one_def]; exact one_mem _
  | add x y _ _ hx hy =>
    have := mul_mem hx hy
    rwa [AffineEquiv.mul_def, ← AffineEquiv.constVAdd_add] at this
  | neg x _ hx =>
    have := inv_mem hx
    rwa [AffineEquiv.inv_def, AffineEquiv.constVAdd_symm] at this

/-- An element of the Weyl group belongs to the affine Weyl group. -/
theorem toAffineEquiv_mem_affineWeylGroup {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hg : g ∈ D.weightLattice.weylGroup) : g.toAffineEquiv ∈ D.affineWeylGroup l := by
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨i, rfl⟩ := h
    rw [← affineSimpleReflection_zero]
    exact Subgroup.subset_closure ⟨(i, 0), by simp⟩
  | one => exact one_mem (D.affineWeylGroup l)
  | mul a b _ _ ha hb => exact mul_mem ha hb
  | inv a _ ha => exact inv_mem ha

/-- Lemma 1 of Sawin: the affine Weyl group is the semidirect product of the Weyl group with the
lattice of translations. -/
theorem mem_affineWeylGroup_iff {g : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)} :
    g ∈ D.affineWeylGroup l ↔
      g.linear ∈ D.weightLattice.weylGroup ∧ g 0 ∈ D.affineTranslations l := by
  have happ : ∀ (e : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) (v : I → ℤ), e v = e.linear v + e 0 := fun e v => by
    simpa using e.map_vadd 0 v
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨⟨i, k⟩, rfl⟩ := h
      refine ⟨by rw [affineSimpleReflection_linear]; exact Subgroup.subset_closure ⟨i, rfl⟩, ?_⟩
      rw [affineSimpleReflection_apply]
      simp only [Pi.zero_apply, zero_sub, neg_smul, sub_neg_eq_add, zero_add, mul_smul]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) k
    | one => exact ⟨one_mem _, by simp⟩
    | mul a b _ _ ha hb =>
      refine ⟨mul_mem ha.1 hb.1, ?_⟩
      rw [AffineEquiv.coe_mul, Function.comp_apply, happ]
      exact add_mem (D.map_mem_affineTranslations ha.1 hb.2) ha.2
    | inv a _ ha =>
      refine ⟨inv_mem ha.1, ?_⟩
      have h0 : a⁻¹ 0 = -(a.linear⁻¹ (a 0)) := by
        apply a.injective
        rw [happ a (-_), map_neg]
        simp [AffineEquiv.inv_def]
      rw [h0]
      exact neg_mem (D.map_mem_affineTranslations (inv_mem ha.1) ha.2)
  · rintro ⟨hl, ht⟩
    convert mul_mem (D.constVAdd_mem_affineWeylGroup ht)
      (D.toAffineEquiv_mem_affineWeylGroup hl) using 1
    refine AffineEquiv.ext fun x => ?_
    simp [happ g x, add_comm]

end Canon.CartanDatum
