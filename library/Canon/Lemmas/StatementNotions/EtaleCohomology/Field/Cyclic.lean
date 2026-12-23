/-
Étale cohomology of units: cyclic extensions of fields.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Field.ExactPair
import Canon.Lemmas.StatementNotions.EtaleCohomology.Field.Galois
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Cyclic extensions and the cohomology of units

Let `M / F` be a finite cyclic extension of fields with surjective norm. If the cohomology of the
units of `M` vanishes in the positive degrees up to `n`, then a class of degree `n + 1` of `F` that
dies in `M` is `0`.

## Main results

* `EtaleCohomology.exists_mul_eq_of_norm_eq_one`: Hilbert's Theorem 90, in every universe.
* `EtaleCohomology.UnitsResolution.exists_d_eq_of_zpowers`.
-/

universe u

open Function

namespace StatementNotions.EtaleCohomology

/-- **Hilbert's Theorem 90** for a finite cyclic extension: an element of norm `1` is a quotient
`y / g y`. -/
theorem exists_mul_eq_of_norm_eq_one {F M : Type*} [Field F] [Field M] [Algebra F M]
    [FiniteDimensional F M] [IsGalois F M] {g : Gal(M/F)} (hg : ∀ σ, σ ∈ Subgroup.zpowers g) {x : M}
    (hx : Algebra.norm F x = 1) : ∃ y ≠ 0, x * g y = y := by
  let A : ℕ → M := fun i => ∏ j ∈ Finset.range i, (g ^ j) x
  have hA : ∀ i, x * g (A i) = A (i + 1) := fun i => by
    simp only [A, Finset.prod_range_succ', map_prod, pow_succ', AlgEquiv.mul_apply, pow_zero,
      AlgEquiv.one_apply, mul_comm]
  have hA0 : A (orderOf g) = A 0 := by
    have h1 := Algebra.norm_eq_prod_automorphisms F x
    have h2 := sum_eq_sum_range (M := Additive M) hg fun σ => .ofMul (σ x)
    rw [← ofMul_prod, ← ofMul_prod] at h2
    rw [hx, map_one] at h1
    exact (Additive.ofMul.injective h2).symm.trans (h1.symm.trans (Finset.prod_range_zero _).symm)
  by_contra! hne
  have hli := (linearIndependent_monoidHom M M).comp (fun i : Fin (orderOf g) =>
    ((g ^ (i : ℕ) : Gal(M/F)) : M →* M)) fun i j hij =>
      Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 (AlgEquiv.ext fun z => DFunLike.congr_fun hij z))
  have h := Fintype.linearIndependent_iff.1 hli (fun i => A i) (funext fun z => ?_)
    ⟨0, orderOf_pos g⟩
  · simp [A] at h
  · have h1 : (∑ i : Fin (orderOf g), A i • ((fun f : M →* M => (f : M → M)) ∘
        fun i : Fin (orderOf g) => ((g ^ (i : ℕ) : Gal(M/F)) : M →* M)) i) z =
        ∑ i ∈ Finset.range (orderOf g), A i * (g ^ i) z := by
      rw [Finset.sum_range]
      simp
    refine h1.trans (by_contra fun hz => hne _ hz ?_)
    have h2 := (Finset.sum_range_succ' (fun i => A i * (g ^ i) z) (orderOf g)).symm.trans
      (Finset.sum_range_succ (fun i => A i * (g ^ i) z) (orderOf g))
    rw [hA0, pow_orderOf_eq_one, pow_zero, add_left_inj] at h2
    rw [map_sum, Finset.mul_sum, ← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← mul_assoc, hA, pow_succ']
    rfl

namespace UnitsResolution

variable {k : Type u} [CommRing k] (J : UnitsResolution k) {F M : Type u} [Field F] [Field M]
  [Algebra k F] [Algebra k M] [Algebra F M] [IsScalarTower k F M]

/-- The action of the Galois group on units. -/
theorem galoisAction_ε (σ : Gal(M/F)) (a : Mˣ) : J.galoisAction 0 F M σ (J.ε M (.ofMul a)) =
    J.ε M (.ofMul (Units.map (σ : M →* M) a)) :=
  J.map_ε _ a

variable [FiniteDimensional F M] [IsGalois F M]

/-- The trace of a unit is its norm. -/
theorem sum_galoisAction_ε (a : Mˣ) :
    (∑ σ, J.galoisAction 0 F M σ : AddMonoid.End _) (J.ε M (.ofMul a)) =
      J.ε M (.ofMul (Units.map (algebraMap F M : F →* M) (Units.map (Algebra.norm F) a))) := by
  have h : ∀ σ : Gal(M/F), J.galoisAction 0 F M σ (J.ε M (.ofMul a)) =
      J.ε M (.ofMul (Units.map (σ : M →* M) a)) := fun σ => J.galoisAction_ε σ a
  refine (AddMonoidHom.finsetSum_apply _ _ _).trans ((Finset.sum_congr rfl fun σ _ => h σ).trans ?_)
  rw [← map_sum, ← ofMul_prod]
  congr 2
  ext
  simp [Algebra.norm_eq_prod_automorphisms]

/-- A class that dies in a cyclic extension with surjective norm vanishes. -/
theorem exists_d_eq_of_zpowers {g : Gal(M/F)} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)
    (hN : Surjective (Algebra.norm F : M → F)) {n : ℕ}
    (hM : ∀ i < n, ∀ x : J.obj (i + 1) M, J.d (i + 1) M x = 0 → ∃ y, J.d i M y = x)
    {x : J.obj (n + 1) F} {y : J.obj n M}
    (hy : J.d n M y = J.map (n + 1) (IsScalarTower.toAlgHom k F M) x) : ∃ y, J.d n F y = x := by
  have := etale_of_isSeparable F M
  have hx : J.galoisAction (n + 1) F M g (J.map (n + 1) (IsScalarTower.toAlgHom k F M) x) =
      J.map (n + 1) (IsScalarTower.toAlgHom k F M) x := by
    rw [FlasqueComplex.galoisAction_apply, ← J.map_comp]
    congr 2
    exact AlgHom.ext fun a => g.commutes a
  have hθ := fun i => J.exists_sum_galoisAction_eq i F M
  choose θ hθ using hθ
  let u : ∀ i, AddMonoid.End (J.obj i M) := fun i => J.galoisAction i F M g - 1
  let v : ∀ i, AddMonoid.End (J.obj i M) := fun i => ∑ σ, J.galoisAction i F M σ
  have hdu : ∀ i x, J.d i M (u i x) = u (i + 1) (J.d i M x) := fun i x =>
    (map_sub (J.d i M) _ _).trans (congrArg (· - J.d i M x) (J.d_galoisAction i g x))
  have hdv : ∀ i x, J.d i M (v i x) = v (i + 1) (J.d i M x) := fun i x =>
    (congrArg _ (AddMonoidHom.finsetSum_apply _ _ _)).trans ((map_sum _ _ _).trans
      ((Finset.sum_congr rfl fun σ _ => J.d_galoisAction i σ x).trans
        (AddMonoidHom.finsetSum_apply _ _ _).symm))
  have huv := fun i => exact_sub_sum hg (hθ i)
  have hu0 : ∀ x, u 0 x = J.galoisAction 0 F M g x - x := fun x => rfl
  have hu : ∀ x, J.d 0 M x = 0 → v 0 x = 0 → ∃ y, J.d 0 M y = 0 ∧ u 0 y = x := fun x hx hvx => by
    obtain ⟨a, rfl⟩ := (J.d_eq_zero_iff x).1 hx
    have h1 := J.ε_injective M (((J.sum_galoisAction_ε a.toMul).symm.trans hvx).trans
      (map_zero _).symm)
    have h2 : Algebra.norm F (a.toMul : M) = 1 := (algebraMap F M).injective
      ((congrArg Units.val (congrArg Additive.toMul h1)).trans (map_one _).symm)
    obtain ⟨y, hy, hxy⟩ := exists_mul_eq_of_norm_eq_one hg h2
    refine ⟨J.ε M (.ofMul (Units.mk0 y hy)⁻¹), (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, ?_⟩
    rw [hu0, J.galoisAction_ε, ← map_sub, ← ofMul_div]
    refine congrArg _ (congrArg Additive.ofMul (Units.ext ?_ : _ = a.toMul))
    have hgy : g y ≠ 0 := (map_ne_zero g).2 hy
    rw [map_inv, div_inv_eq_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    change (g y)⁻¹ * y = _
    rw [inv_mul_eq_iff_eq_mul₀ hgy, mul_comm, hxy]
  have hv : ∀ x, J.d 0 M x = 0 → u 0 x = 0 → ∃ y, J.d 0 M y = 0 ∧ v 0 y = x := fun x hx hux => by
    obtain ⟨a, rfl⟩ := (J.d_eq_zero_iff x).1 hx
    have h1 : ∀ σ : Gal(M/F), σ (a.toMul : M) = a.toMul := fun σ => congrArg Units.val
      (congrArg Additive.toMul (J.ε_injective M ((J.galoisAction_ε σ a.toMul).symm.trans
        (apply_eq_of_mem_zpowers hg (sub_eq_zero.1 hux) σ))))
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).2 h1
    obtain ⟨y, rfl⟩ := hN c
    have hy : y ≠ 0 := fun h => a.toMul.ne_zero (by rw [← hc, h, Algebra.norm_zero, map_zero])
    refine ⟨J.ε M (.ofMul (Units.mk0 y hy)), (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, ?_⟩
    refine (J.sum_galoisAction_ε (F := F) (Units.mk0 y hy)).trans ?_
    exact congrArg _ (congrArg Additive.ofMul (Units.ext hc : _ = a.toMul))
  obtain ⟨c, hc, hcy⟩ := exists_cocycle_of_exact hdu hdv huv (fun i => exact_sum_sub hg (hθ i))
    hu hv (n := n) (fun i hi x => ⟨fun hx => hM i hi x hx, by rintro ⟨y, rfl⟩; exact J.d_d i y⟩)
    (u n y) (by rw [hdu, hy]; exact sub_eq_zero.2 hx) ((huv n _).2 ⟨y, rfl⟩)
  obtain ⟨z, hz⟩ := J.exists_map_eq_of_galoisAction (F := F) n (x := y - c)
    (apply_eq_of_mem_zpowers hg (by
      have : u n (y - c) = 0 := by rw [map_sub, hcy, sub_self]
      exact sub_eq_zero.1 this))
  refine ⟨z, J.map_algebraMap_injective (n + 1) (S := M) ?_⟩
  rw [← J.d_map, hz, map_sub, hc, sub_zero, hy]

end UnitsResolution

end StatementNotions.EtaleCohomology
